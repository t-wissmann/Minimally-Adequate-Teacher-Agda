open import Level

open import Data.Nat as ℕ hiding (_⊔_)
open import Data.Product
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

ℕ-Pred : Set' → Set (ℓ ⊔ Level.suc ℓr)
ℕ-Pred X = X → ℕ → Set ℓr

record IsStepped (X : Set') : Set (ℓ ⊔ Level.suc ℓr) where
  field
    possible : ℕ-Pred X -- those natural numbers that are still possible
    steps : X → ℕ -- number of steps taken already
    in-time : ∀ x k → possible x k → steps x ≤ bound k
  _⊧_ = possible

record SteppedSet : Set (Level.suc ℓ ⊔ Level.suc ℓr) where
  field
    carrier : Set'
    is-stepped : IsStepped carrier
  open IsStepped is-stepped public
  _⊢_∋_ = possible

module _ (X : Set') (is-stepped : IsStepped X) (q : NatQuery X) where
  -- given a set of states X with stepping information and a query with target
  -- states in X.
  -- Then, this is the predicate on queries:
  private
    module q = NatQuery q
  record NatQueryPred (n : ℕ) : Set (ℓ ⊔ ℓr) where
    open IsStepped is-stepped
    field
      if-lower-pred : n < q.hypothesis → q.if-lower ⊧ n
      if-lower-steps : n < q.hypothesis → q.step-bound < steps q.if-lower
      if-equal : n ≡ q.hypothesis → q.step-bound ≤ bound n
      if-higher-pred : n > q.hypothesis → q.if-higher ⊧ n
      if-higher-steps : n > q.hypothesis → q.step-bound < steps q.if-higher

LearnNat-LiftStepped : ∀ X → IsStepped X → IsStepped (LearnNat X)
LearnNat-LiftStepped X is-stepped = record
  { possible = λ { (guess (natQuery hyp b if-lower if-higher)) n →
      (n < hyp → (b < steps if-lower) × possible if-lower n)
      × (n ≡ hyp → b ≤ bound n)
      × (n > hyp → (b < steps if-higher) × possible if-higher n)
    }
  ; steps = λ { (guess q) → NatQuery.step-bound q }
  ; in-time = λ { (guess q) n (p< , p≡ , p>) →
      let module q = NatQuery q in
      case <-cmp n q.hypothesis of λ
      { (tri< n<hyp _ _) →
          let open ≤-Reasoning in
          begin
          q.step-bound     <⟨ proj₁ (p< n<hyp) ⟩
          steps q.if-lower ≤⟨ in-time q.if-lower n (proj₂ (p< n<hyp)) ⟩
          bound n
          ∎
      ; (tri≈ _ n=hyp _) → p≡ n=hyp
      ; (tri> _ _ n>hyp) →
          let open ≤-Reasoning in
          begin
          q.step-bound     <⟨ proj₁ (p> n>hyp) ⟩
          steps q.if-higher ≤⟨ in-time q.if-higher n (proj₂ (p> n>hyp)) ⟩
          bound n
          ∎
      }
    }
  }
  where
    open IsStepped is-stepped
    open Data.Nat.Properties

-- SteppedSets : Category _ _ _
-- SteppedSets = SubCategory (Sets ℓ) (record
--   { U = SteppedSet.carrier
--   ; R = λ {X} {Y} f → ∀ {x} →
--     (steps X x ≤ steps Y (f x))
--     × (∀ {n} → X ⊢ x ∋ n → Y ⊢ (f x) ∋ n)
--   ; Rid = λ {X} {x} → ≤-reflexive refl , (λ x∋n → x∋n)
--   ; _∘R_ = λ { {g = g} f-prop  g-prop {x} →
--          let
--            g-step , g-⊆ = g-prop {x}
--            f-step , f-⊆ = f-prop {g x}
--          in
--          ≤-trans g-step f-step , λ x∋n → f-⊆ (g-⊆ x∋n)
--         }
--   })
--   where
--     open SteppedSet
--
--
-- LearnF : Functor SteppedSets SteppedSets
-- LearnF = record
--   { F₀ = λ X →
--     -- let open Set→2^ℕ X in
--     record
--     { carrier = LearnNat (carrier X)
--     ; possible = λ { (guess (natQuery hyp if-lower if-higher)) n →
--         -- steps X (if-lower )
--         (n < hyp → (steps X if-lower > 0) × (X ⊢ if-lower ∋ n))
--         × (n > hyp → (steps X if-higher > 0) × (X ⊢ if-higher ∋ n))
--         }
--     ; steps = {!!}
--     ; in-time = {!!}
--     }
--   ; F₁ = {!!}
--   ; identity = {!!}
--   ; homomorphism = {!!}
--   ; F-resp-≈ = {!!}
--   }
--   -- { F₀ = λ X → record
--   --      { carrier = LearnNat (carrier X)
--   --      ; possible = {!!} -- LearnNat-Lift (carrier X) (possible X)
--   --      ; steps = λ { x → {!!} }
--   --      ; in-time = {!!}
--   --      }
--   -- ; F₁ = λ f → (λ { (guess g1) → guess (record
--   --      { hypothesis = hypothesis g1
--   --      ; if-lower = Σ.proj₁ f (if-lower g1)
--   --      ; if-higher = Σ.proj₁ f (if-higher g1)
--   --      })}) , λ { {guess _} {_} →
--   --        λ { (lift-lower , lift-higher) →
--   --              Σ.proj₂ f ∘a lift-lower
--   --              , Σ.proj₂ f ∘a lift-higher
--   --          }
--   --        }
--   -- ; identity = λ { {X} {guess x} → refl }
--   -- ; homomorphism = λ { {X} {Y} {Z} {f} {g} {guess x} → refl }
--   -- ; F-resp-≈ = λ { {X} {Y} {f , f-⊆} {g , g-⊆} f≈g {guess x} →
--   --            let
--   --              open NatQuery x
--   --            in
--   --            cong guess (cong₂ (natQuery (hypothesis x)) f≈g f≈g)
--   --            }
--   -- }
--   where
--     open SteppedSet
--     open NatQuery
