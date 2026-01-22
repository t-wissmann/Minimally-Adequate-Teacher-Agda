{-# OPTIONS --safe  #-}

open import Level
open import Data.Nat
open import Data.List
open import Data.List.Relation.Unary.All
open import Data.Product
open import Data.Maybe
open import Relation.Unary
open import Agda.Builtin.Equality
open import Data.Maybe.Relation.Unary.Any

open import Auxiliary-Definitions

module Learner.Observer {ℓ : Level} (I O M R : Set ℓ) (I[_] : ℕ → I) (⟦_⟧ : M → (I → O)) where

-- The 'observer' Learner only collects observations without ever constructing
-- a hypothesis. Thus R can be any (even the empty) type here:
open import Learning-Types I O M R ⟦_⟧

open EQ
open HasLangPred {{...}} public

-- The state of the enumerator only consists of the index
-- of the next input word to query and all the observations
-- before:
record NthInput : Set ℓ where
  constructor nth-input
  field
    idx : ℕ
    obs : List (ℕ × O)

-- A given state 'idx' admits all languages that have not been
-- excluded by the previous 'idx' many observations:
LPred-NthInput : LPred NthInput
LPred-NthInput (nth-input _ obs) L =
  All (λ (k , o) → L I[ k ] ≡ o) obs

instance
  HasLangPred-NthInput : HasLangPred NthInput
  _⊧_ {{HasLangPred-NthInput}} = LPred-NthInput

coalgebra : NthInput → OQ NthInput
coalgebra (nth-input idx obs) =
  make-OQ I[ idx ] λ o →
    -- query the output of I[ idx ] and add it to
    -- the list of observations:
    just (nth-input (ℕ.suc idx) ((idx , o ) ∷ obs))

coalgebra-lifts : ∀ q →  LPred-NthInput q  ⊆  LPred-OQ LPred-NthInput (coalgebra q)
coalgebra-lifts q {L} = λ q⊧L → just (refl ∷ q⊧L)

observe-only : Learner-on NthInput
observe-only = record
  { lifted-coalg = record
      { coalg = λ st → lqOutput (coalgebra st)
      ; preserves-predicate = coalgebra-lifts
      }
  ; initial = nth-input 0 []
  ; initial-admits-all = λ L → []
  }
