{-# OPTIONS --safe  #-}

open import Level
open import Data.Nat
open import Data.Maybe
open import Data.Sum
open import Relation.Unary
open import Function.Base
open import Data.Product
open import Agda.Builtin.Equality
open import Relation.Binary.PropositionalEquality.Core
open import Data.Maybe.Relation.Unary.Any

module Learner.Enumerator {ℓ : Level} (I O M R : Set ℓ) (⟦_⟧ : M → (I → O)) where

-- The 'enumerator' Learner returns the index of the SUL as 'R'
open import Learning-Types I O M (Lift ℓ ℕ) ⟦_⟧

open EQ
open HasLangPred {{...}} public

record Enumerable {a} (A : Set a) : Set a where
  field
    by-index : ℕ → A
    index-of : A → ℕ
    split-epi : ∀ (x : A) → (x ≡ by-index (index-of x))

-- The state of the enumerator only consists of the index
-- of the machine M which will be asked for next.
record NthModel : Set ℓ where
  constructor nth-model
  field
    idx : ℕ

-- A given state 'idx' admits all languages that have not been
-- excluded by all the equivalence queries k < idx before:
LPred-NthModel : {{Enumerable M}} → LPred NthModel
LPred-NthModel {{enum-M}} (nth-model idx) L =
    ∀ k → k < idx →
      ∃[ i ]( L i ≢ ⟦ by-index enum-M k ⟧ i )
    where
      open Enumerable

instance
  HasLangPred-NthModel : {{_ : Enumerable M}} → HasLangPred NthModel
  _⊧_ {{HasLangPred-NthModel}} = LPred-NthModel

-- A helper lemma which we need in the proof that 'enumerator' is a Learner
≤-lower-or-equal : ∀ {k n : ℕ} → k ≤ n → (k < n) ⊎ (k ≡ n)
≤-lower-or-equal {.ℕ.zero} {ℕ.zero} z≤n = inj₂ refl
≤-lower-or-equal {.ℕ.zero} {ℕ.suc n} z≤n = inj₁ (s≤s z≤n)
≤-lower-or-equal {ℕ.suc k} {ℕ.suc n} (s≤s k≤n) with (≤-lower-or-equal {k} {n} k≤n)
... | (inj₁ k<n) = inj₁ (s≤s k<n)
... | (inj₂ k≡n) rewrite k≡n = inj₂ refl

-- The 'enumerator' Learner returns the index of the SUL as 'R'
enumerator : {{_ : Enumerable M}} → Learner-on NthModel
enumerator {{enum-M}} = record
  { lifted-coalg = record
    { coalg = λ { (nth-model k) →
        -- in state 'k', we ask the equivalence query for the k'th machine:
        lqEquiv (make-EQ
          (Enumerable.by-index enum-M k)
          -- if we're right, we return the index of this machine:
          (lift k)
          -- and regardless of the counter example, we continue in state k+1:
          λ _ → just (nth-model (ℕ.suc k)))
      }
    ; preserves-predicate = λ { (nth-model k) {L} k⊧L i Li≢⟦k⟧i →
         just λ { n (s≤s n≤k) →
                  case (≤-lower-or-equal n≤k) of λ
                  { (inj₁ n<k) → k⊧L n n<k
                  ; (inj₂ n≡k) → i , subst _ (sym n≡k) Li≢⟦k⟧i
                  }
                }
      }
    }
  ; initial = nth-model ℕ.zero
  ; initial-admits-all = λ { L k () }
  }
