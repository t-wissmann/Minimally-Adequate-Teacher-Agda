{-# OPTIONS --safe #-}

open import Level

open import Data.Nat as ℕ hiding (_⊔_)
open import Data.Nat.Properties as ℕ
open import Data.Product
open import Relation.Binary.PropositionalEquality -- using (_≡_; sym; refl)
open import Data.Sum
open import Relation.Binary.Definitions using (tri<; tri≈; tri>)
open import Relation.Binary.PropositionalEquality.Core using (cong; cong₂)
open import Data.Sum as ⊎
open import Data.Product.Base
open import Relation.Binary.Definitions
open import Data.Product.Base as Σ
open import Function.Base renaming (_∘_ to _∘a_)
open import Data.Nat.Properties using (≤-reflexive; ≤-trans; <⇒≤)
open import Relation.Unary as Unary

open import Categories.Category using (_[_,_])
open import Categories.Category.Core
open import Categories.Category.SubCategory
open import Categories.Category.Instance.Sets

open import ByForgetful

module NatLearn (bound : ℕ → ℕ) where
-- a toy example for the game of guessing natural numbers


private
  Set' = Set 0ℓ


record Metadata : Set₁ where
  field
    steps : ℕ -- number of steps taken already
    possible : ℕ → Set 0ℓ -- those natural numbers that are potentially the actual hidden number
    -- we can reach all potential truths in time
    in-time : ∀ k → possible k → steps ≤ bound k

record Metadata⊧ (m : Metadata) (steps : ℕ) (truth : ℕ) : Set where
  module m = Metadata m
  field
    step-bound : steps ≤ m.steps
    is-possible : m.possible truth


-- the response from the teacher if the guessed number is wrong:
data WrongNat : Set where
  too-high : WrongNat -- the learner's guess was too high
  too-low : WrongNat -- the learner's guess was too low

record LearnNat {ℓ : Level} (X : Set ℓ) : Set ℓ where
  constructor bisect
  field
    steps : ℕ -- number of steps performed so far
    hypothesis : ℕ -- the number that is guessed
    hypothesis-in-time : steps ≤ bound hypothesis
    if-wrong : WrongNat → X -- next state if the hypothesis was wrong

map-LearnNat : {ℓ ℓ' : Level} {X : Set ℓ} {Y : Set ℓ'} (f : X → Y) → LearnNat X → LearnNat Y
map-LearnNat f (bisect steps hyp hyp-time next) =
  bisect steps hyp hyp-time λ r → f (next r)

⟦WrongNat⟧ : WrongNat → ℕ → ℕ → Set
⟦WrongNat⟧ too-low hyp truth = hyp < truth
⟦WrongNat⟧ too-high hyp truth = hyp > truth


_⊑_ : Metadata → Metadata → Set
m₁ ⊑ m₂ = ∀ truth → m₁.possible truth → Metadata⊧ m₂ m₁.steps truth
  where
    module m₁ = Metadata m₁

⊑-reflexive : Reflexive _⊑_
⊑-reflexive truth truth-possible =
  record
  { step-bound = ≤-reflexive refl
  ; is-possible = truth-possible
  }

⊑-transitive : Transitive _⊑_
⊑-transitive m₁⊑m₂ m₂⊑m₃ truth ⊧truth =
  record
  { step-bound =
        ≤-trans
        (Metadata⊧.step-bound (m₁⊑m₂ truth ⊧truth))
        (Metadata⊧.step-bound (m₂⊑m₃ truth (Metadata⊧.is-possible (m₁⊑m₂ truth ⊧truth))))
  ; is-possible = Metadata⊧.is-possible (m₂⊑m₃ truth (Metadata⊧.is-possible (m₁⊑m₂ truth ⊧truth)))
  }

LearnNat-Algebra : (LearnNat Metadata → Metadata)
LearnNat-Algebra query =
  record
  { steps = query.steps
  ; possible = λ truth →
      -- ^- assume that we know what the true hidden number is.
      ∀ resp →
        -- ^- for every response by the teacher
        ⟦WrongNat⟧ resp query.hypothesis truth →
        -- ^- which is correct,
        Metadata⊧ (query.if-wrong resp) (1 + query.steps) truth
        -- ^- then the according successor state must make the 'truth' possible
        -- and must have an increased step counter
  ; in-time = λ truth next-prop  →
    let
        next-in-time : ∀  resp → 
                       ⟦WrongNat⟧ resp query.hypothesis truth →
                       query.steps ≤ bound truth
        next-in-time resp resp-correct =
          let
            open ≤-Reasoning
            next-correct : Metadata⊧ (query.if-wrong resp) (1 + query.steps) truth
            next-correct = next-prop resp resp-correct 
            next-state = query.if-wrong resp
          in
          begin
          query.steps     <⟨ Metadata⊧.step-bound next-correct ⟩
          Metadata.steps next-state ≤⟨ Metadata.in-time next-state truth (Metadata⊧.is-possible next-correct) ⟩
          bound truth
          ∎
    in
    case <-cmp query.hypothesis truth of λ
    { (tri≈ _ hyp≡truth _) →
       subst (λ - → query.steps ≤ bound -) hyp≡truth query.hypothesis-in-time
    ; (tri< hyp<truth _ _) → next-in-time too-low hyp<truth
    ; (tri> _ _ hyp>truth) → next-in-time too-high hyp>truth
    }
  }
  where
    module query = LearnNat query


LiftMetadata : ∀ {ℓ} (X : Set ℓ) → (X → Metadata) → (LearnNat X → Metadata)
LiftMetadata X m query = LearnNat-Algebra (map-LearnNat m query) 

record SteppedSet : Set (Level.suc 0ℓ) where
  field
    carrier : Set'
    is-stepped : carrier → Metadata
 
 
IsSteppedMap : ∀ {ℓ} {ℓ'} {X : Set ℓ} {Y : Set ℓ'} (X-stepped : X → Metadata) (Y-stepped : Y → Metadata) (f : X → Y)  → Set ℓ
IsSteppedMap m-X m-Y f = ∀ x → m-X x ⊑ m-Y (f x)

record SteppedMap (X Y : SteppedSet) : Set where
  field
    to : (SteppedSet.carrier X) → (SteppedSet.carrier Y)
    is-stepped-map : IsSteppedMap (SteppedSet.is-stepped X) (SteppedSet.is-stepped Y) to

SteppedSets : Category _ _ _
SteppedSets =
  SubCategory' (Sets 0ℓ)
  (record
  { subcat = record
    { U = SteppedSet.carrier
    ; R = λ {A} {B} → IsSteppedMap (SteppedSet.is-stepped A) (SteppedSet.is-stepped B)
    ; Rid = λ {X} x → ⊑-reflexive {SteppedSet.is-stepped X x}
    ; _∘R_ = λ {X} {_} {_} {f[_]} {g[_]} f-⊑ g-⊑ x →
            ⊑-transitive {SteppedSet.is-stepped X x} (g-⊑ x) (f-⊑ g[ x ])
    }
  ; Hom = SteppedMap
  ; U₁ = SteppedMap.to
  ; R-U₁ = SteppedMap.is-stepped-map
  ; mkHom = λ f f-prop → record { to = f ; is-stepped-map = f-prop } , λ _ → refl
  })

LearnNatF₀ : SteppedSet → SteppedSet
LearnNatF₀ X = record
  { carrier = LearnNat (SteppedSet.carrier X)
  ; is-stepped = LiftMetadata _ (SteppedSet.is-stepped X)
  }

Coalgebra-Learner : (X : SteppedSet) → Set 0ℓ
Coalgebra-Learner X = SteppedMap X (LearnNatF₀ X)

is-coalgebra-learner : {ℓ : Level} → (X : Set ℓ)  → (X → Metadata) → (X → LearnNat X) → Set ℓ
is-coalgebra-learner X m coalg = IsSteppedMap {X = X} m (LiftMetadata X m) coalg
