open import Level

open import Data.Nat as ℕ hiding (_⊔_)
open import Data.Product
open import Categories.Category using (_[_,_])
open import Categories.Category.Core
open import Categories.Functor.Core
open import Relation.Binary.PropositionalEquality -- using (_≡_; sym; refl)
open import Categories.Category.SubCategory
open import Categories.Category.Instance.Sets
open import Data.Sum
open import Relation.Binary.Definitions using (tri<; tri≈; tri>)
open import Relation.Binary.PropositionalEquality.Core using (cong; cong₂)
open import Data.Sum as ⊎
open import Data.Product.Base
open import Data.Product.Base as Σ
open import Function.Base renaming (_∘_ to _∘a_)
open import Data.Nat.Properties using (≤-reflexive; ≤-trans; <⇒≤)

open import ByForgetful

module NatLearn (ℓ ℓr : Level) (bound : ℕ → ℕ) where
-- a toy example for the game of guessing naturla numbers

private
  Set' = Set ℓ

record NatQuery (X : Set') : Set' where
  constructor natQuery
  field
    hypothesis : ℕ
    step-bound : ℕ
    if-lower : X
    if-higher : X

data LearnNat (X : Set') : Set' where
  guess : NatQuery X → LearnNat X

LearnNat-map : {X Y : Set'} → (X → Y) → (LearnNat X → LearnNat Y)
LearnNat-map f (guess (natQuery h b < >)) = guess (natQuery h b (f <) (f >))

ℕ-Pred : Set' → Set (ℓ ⊔ Level.suc ℓr)
ℕ-Pred X = X → ℕ → Set ℓr

record IsStepped (X : Set') : Set (ℓ ⊔ Level.suc ℓr) where
  field
    possible : ℕ-Pred X -- those natural numbers that are still possible
    steps : X → ℕ -- number of steps taken already
    in-time : ∀ x k → possible x k → steps x ≤ bound k
  _⊧_ = possible
  [_∋_]⊧_ = possible

record SteppedSet : Set (Level.suc ℓ ⊔ Level.suc ℓr) where
  field
    carrier : Set'
    is-stepped : IsStepped carrier
  open IsStepped is-stepped public


record IsSteppedMap (X Y : Set') (X-stepped : IsStepped X) (Y-stepped : IsStepped Y) (f : X → Y) : Set (ℓ ⊔ ℓr) where
  private
    module X = IsStepped X-stepped
    module Y = IsStepped Y-stepped
  field
    pred-⊆ : ∀ {x} {n} →  x X.⊧ n → (f x) Y.⊧ n
    steps-≤ : ∀ x → X.steps x ≤ Y.steps (f x)

record SteppedMap (X Y : SteppedSet) : Set (ℓ ⊔ ℓr) where
  private
    module X = SteppedSet X
    module Y = SteppedSet Y
  field
    to : X.carrier → Y.carrier
    is-stepped-map : IsSteppedMap X.carrier Y.carrier X.is-stepped Y.is-stepped to
  open IsSteppedMap is-stepped-map public

SteppedSets : Category _ _ _
SteppedSets =
  SubCategory' (Sets ℓ)
  (record
  { subcat = record
    { U = SteppedSet.carrier
    ; R = λ {A} {B} → IsSteppedMap
        (SteppedSet.carrier A) (SteppedSet.carrier B)
        (SteppedSet.is-stepped A) (SteppedSet.is-stepped B)
    ; Rid = record
            { pred-⊆ = λ x∋k → x∋k
            ; steps-≤ = λ _ → ≤-reflexive refl
            }
    ; _∘R_ = λ {_} {_} {_} {f} {g[_]} f g →
            let open IsSteppedMap in
            record
            { pred-⊆ = λ x∋k → pred-⊆ f (pred-⊆ g x∋k)
            ; steps-≤ = λ x → ≤-trans (steps-≤ g x) (steps-≤ f (g[ x ]))
            }
    }
  ; Hom = SteppedMap
  ; U₁ = SteppedMap.to
  ; R-U₁ = SteppedMap.is-stepped-map
  ; mkHom = λ f f-prop →
          (record { to = f ; is-stepped-map = f-prop }) , refl })

module SteppedSets = Category SteppedSets

module _ (X : Set') (is-stepped : IsStepped X) where
  -- given a set of states X with stepping information and a query with target
  -- states in X.
  -- Then, this is the predicate on queries:
  record NatQueryPred (q : NatQuery X) (n : ℕ) : Set (ℓr) where
    open IsStepped is-stepped
    private
        module q = NatQuery q
    field
      if-lower-pred : n < q.hypothesis → q.if-lower ⊧ n
      if-lower-steps : n < q.hypothesis → q.step-bound < steps q.if-lower
      if-equal-steps : n ≡ q.hypothesis → q.step-bound ≤ bound n
      if-higher-pred : n > q.hypothesis → q.if-higher ⊧ n
      if-higher-steps : n > q.hypothesis → q.step-bound < steps q.if-higher

  LearnNat-LiftStepped : IsStepped (LearnNat X)
  LearnNat-LiftStepped = record
    { possible = λ { (guess q) n → NatQueryPred q n }
    ; steps = λ { (guess q) → NatQuery.step-bound q }
    ; in-time = λ { (guess q) n qpred →
        let
          module q = NatQuery q
          open NatQueryPred qpred
          open ≤-Reasoning
        in
        case <-cmp n q.hypothesis of λ
        { (tri< n<hyp _ _) →
           begin
           q.step-bound     <⟨ if-lower-steps n<hyp ⟩
           steps q.if-lower ≤⟨ in-time q.if-lower n (if-lower-pred n<hyp) ⟩
           bound n
           ∎
        ; (tri≈ _ n=hyp _) → if-equal-steps n=hyp
        ; (tri> _ _ n>hyp) →
           begin
           q.step-bound     <⟨ if-higher-steps n>hyp ⟩
           steps q.if-higher ≤⟨ in-time q.if-higher n (if-higher-pred n>hyp) ⟩
           bound n
           ∎
        }
      }
    }
    where
      open IsStepped is-stepped
      open Data.Nat.Properties

LearnF : Functor SteppedSets SteppedSets
LearnF = record
  { F₀ = λ X → record
               { carrier = LearnNat (carrier X)
               ; is-stepped = LearnNat-LiftStepped (carrier X) (is-stepped X)
               }
  ; F₁ = λ {A} {B} f →
       let open SteppedMap f renaming (to to f₀) in
       record
       { to = LearnNat-map f₀
       ; is-stepped-map = record
         { pred-⊆ = λ { {guess (natQuery hyp b if-< if->)} {n} q⊧n →
           let open NatQueryPred q⊧n in
           record
            { if-lower-pred = λ n<hyp → pred-⊆ (if-lower-pred n<hyp)
            ; if-lower-steps = λ n<hyp → ≤-trans (if-lower-steps n<hyp) (steps-≤ _)
            ; if-equal-steps = λ n≡hyp → if-equal-steps n≡hyp
            ; if-higher-pred = λ n>hyp → pred-⊆ (if-higher-pred n>hyp)
            ; if-higher-steps = λ n>hyp → ≤-trans (if-higher-steps n>hyp) (steps-≤ _)
            }
           }
         ; steps-≤ = λ { (guess q) → let open NatQuery q in ≤-reflexive refl }
         }
       }
  ; identity = λ { {a} {guess q} → refl } -- cong₂ (λ x₁ x₂ → {!guess (natQuery x₁ x₂)!}) {!!} {!!}
  ; homomorphism = λ { {X} {Y} {Z} {f} {g} {guess q} → refl }
  ; F-resp-≈ = λ { {X} {Y} {f} {g} f≈g {guess (natQuery h b < >)} →
             cong₂ (λ x y → guess (natQuery h b x y)) f≈g  f≈g }
  }
  where
    open SteppedSet
