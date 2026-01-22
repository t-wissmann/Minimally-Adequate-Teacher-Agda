{-# OPTIONS --safe  #-}

open import Level
open import Data.Nat
open import Data.Nat.Properties using (m≤n⇒m<n∨m≡n)
open import Data.Maybe
open import Data.Sum
open import Relation.Unary
open import Function.Base
open import Data.Product
open import Agda.Builtin.Equality
open import Relation.Binary.PropositionalEquality.Core
open import Data.Maybe.Relation.Unary.Any

open import Auxiliary-Definitions

module Learner.Enumerator {ℓ : Level} (I O M : Set ℓ) (M[_] : ℕ → M) (⟦_⟧ : M → (I → O)) where
-- Given a sequence of machines M[_], the 'enumerator' Learner returns the index
-- of the SUL as 'R':
open import Learning-Types I O M (Lift ℓ ℕ) ⟦_⟧

open EQ
open HasLangPred {{...}} public

-- The state of the enumerator only consists of the index
-- of the machine M which will be asked for next.
record NthModel : Set ℓ where
  constructor nth-model
  field
    idx : ℕ

-- A given state 'idx' admits all languages that have not been
-- excluded by all the equivalence queries k < idx before:
LPred-NthModel : LPred NthModel
LPred-NthModel (nth-model idx) L =
    ∀ k → k < idx →
      ∃[ i ]( L i ≢ ⟦ M[ k ] ⟧ i )

instance
  HasLangPred-NthModel : HasLangPred NthModel
  _⊧_ {{HasLangPred-NthModel}} = LPred-NthModel

-- The 'enumerator' Learner returns the index of the SUL as 'R'
enumerator : Learner-on NthModel
enumerator = record
  { lifted-coalg = record
    { coalg = λ { (nth-model k) →
        -- in state 'k', we ask the equivalence query for the k'th machine:
        lqEquiv (make-EQ
          M[ k ]
          -- if we're right, we return the index of this machine:
          (lift k)
          -- and regardless of the counter example, we continue in state k+1:
          λ _ → just (nth-model (ℕ.suc k)))
      }
    ; preserves-predicate = λ { (nth-model k) {L} k⊧L i Li≢⟦k⟧i →
         just λ { n (s≤s n≤k) →
                  case (m≤n⇒m<n∨m≡n n≤k) of λ
                  { (inj₁ n<k) → k⊧L n n<k
                  ; (inj₂ n≡k) → i , subst _ (sym n≡k) Li≢⟦k⟧i
                  }
                }
      }
    }
  ; initial = nth-model ℕ.zero
  ; initial-admits-all = λ { L k () }
  }
