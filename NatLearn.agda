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
  -- let open SteppedMap in
  -- record
  -- { Obj = SteppedSet
  -- ; _⇒_ = SteppedMap
  -- ; _≈_ = λ f g → ∀ x → SteppedMap.to f x ≡ SteppedMap.to g x
  -- ; id = record
  --   { to = λ x → x
  --   ; is-stepped-map = record
  --     { pred-⊆ = λ x∋k → x∋k
  --     ; steps-≤ = λ _ → ≤-reflexive refl
  --     }
  --   }
  -- ; _∘_ = λ f g → record
  --       { to = λ x → to f (to g x)
  --       ; is-stepped-map = record
  --         { pred-⊆ = λ x∋k → pred-⊆ f (pred-⊆ g x∋k)
  --         ; steps-≤ = λ x → ≤-trans (steps-≤ g x) (steps-≤ f (to g x ))
  --         }
  --       } -- Category._∘_ (Sets ℓ)
  -- ; assoc = λ x → refl
  -- ; sym-assoc = λ x → refl
  -- ; identityˡ = λ x → refl
  -- ; identityʳ = λ x → refl
  -- ; identity² = λ x → refl
  -- ; equiv = record
  --   { refl = λ x → refl
  --   ; sym = λ f≈g x → sym (f≈g x)
  --   ; trans = λ f≈g g≈h x → trans (f≈g x) (g≈h x)
  --   }
  -- ; ∘-resp-≈ = λ f≈h g≈i x → {!!}
  -- }

-- SteppedSets : Category _ _ _
-- SteppedSets = SubCategory (Sets ℓ) (record
--   { U = SteppedSet.carrier
--   ; R = λ {X} {Y} f →
--     IsSteppedMap (carrier X) (carrier Y) (is-stepped X) (is-stepped Y) f
--   ; Rid = record
--     { pred-⊆ = λ x∋n → x∋n
--     ; steps-≤ = λ x → ≤-reflexive refl
--     }
--   ; _∘R_ =
--     λ { {g = g[_]} f g →
--       record
--       { pred-⊆ = λ x∋n → pred-⊆ f (pred-⊆ g x∋n)
--       ; steps-≤ = λ x → ≤-trans (steps-≤ g x) (steps-≤ f g[ x ])
--       }
--       }
--   })
--   where
--     open SteppedSet
--     open IsSteppedMap

-- module SteppedSets = Category SteppedSets

-- module _ (X : Set') (is-stepped : IsStepped X) where
--   -- given a set of states X with stepping information and a query with target
--   -- states in X.
--   -- Then, this is the predicate on queries:
--   record NatQueryPred (q : NatQuery X) (n : ℕ) : Set (ℓr) where
--     open IsStepped is-stepped
--     private
--         module q = NatQuery q
--     field
--       if-lower-pred : n < q.hypothesis → q.if-lower ⊧ n
--       if-lower-steps : n < q.hypothesis → q.step-bound < steps q.if-lower
--       if-equal-steps : n ≡ q.hypothesis → q.step-bound ≤ bound n
--       if-higher-pred : n > q.hypothesis → q.if-higher ⊧ n
--       if-higher-steps : n > q.hypothesis → q.step-bound < steps q.if-higher
--
--   LearnNat-LiftStepped : IsStepped (LearnNat X)
--   LearnNat-LiftStepped = record
--     { possible = λ { (guess q) n → NatQueryPred q n }
--     ; steps = λ { (guess q) → NatQuery.step-bound q }
--     ; in-time = λ { (guess q) n qpred →
--         let
--           module q = NatQuery q
--           open NatQueryPred qpred
--           open ≤-Reasoning
--         in
--         case <-cmp n q.hypothesis of λ
--         { (tri< n<hyp _ _) →
--            begin
--            q.step-bound     <⟨ if-lower-steps n<hyp ⟩
--            steps q.if-lower ≤⟨ in-time q.if-lower n (if-lower-pred n<hyp) ⟩
--            bound n
--            ∎
--         ; (tri≈ _ n=hyp _) → if-equal-steps n=hyp
--         ; (tri> _ _ n>hyp) →
--            begin
--            q.step-bound     <⟨ if-higher-steps n>hyp ⟩
--            steps q.if-higher ≤⟨ in-time q.if-higher n (if-higher-pred n>hyp) ⟩
--            bound n
--            ∎
--         }
--       }
--     }
--     where
--       open IsStepped is-stepped
--       open Data.Nat.Properties


-- module LearnF-obj (X : SteppedSet) where
--   F₀ : SteppedSet
--   F₀ = let open SteppedSet X in record
--        { carrier = LearnNat carrier
--        ; is-stepped = LearnNat-LiftStepped carrier is-stepped
--        }
--
--
-- module LearnF-morph (X : SteppedSet) (Y : SteppedSet)  where
--   open LearnF-obj
--   module X = SteppedSet X
--   module Y = SteppedSet Y
--   F₁ : X SteppedSets.⇒ Y → F₀ X SteppedSets.⇒ F₀ Y
--   F₁ (f , f-prop) =
--     (λ { (guess q) → guess (SteppedMap.NatQuery-map _ _ f q) })
--     , record
--       { pred-⊆ = λ { {guess q} {n} q⊧n →
--             let
--               module q⊧n = NatQueryPred q⊧n
--               module f-prop = SteppedMap.IsSteppedMap f-prop
--               open NatQuery q
--             in
--             record
--              { if-lower-pred = λ n<hyp → f-prop.pred-⊆ (q⊧n.if-lower-pred n<hyp)
--              ; if-lower-steps = λ n<hyp → {!f-prop.steps-≤!}
--              ; if-equal-steps = {!!}
--              ; if-higher-pred = {!!}
--              ; if-higher-steps = {!!}
--              }
--         }
--       ; steps-≤ = λ x → {!!}
--       }
--     where open SteppedMap.IsSteppedMap f-prop
--
-- LearnF : Functor SteppedSets SteppedSets
-- LearnF = record
--   { F₀ = LearnF-obj.F₀
--   ; F₁ = LearnF-morph.F₁ _ _
--   ; identity = {!!}
--   ; homomorphism = {!!}
--   ; F-resp-≈ = {!!}
--   }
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
