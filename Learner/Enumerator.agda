{-# OPTIONS --safe  #-}

open import Level
open import Data.Nat
open import Data.Product
open import Agda.Builtin.Equality

module Learner.Enumerator {ℓ : Level} (I O M R : Set ℓ) (⟦_⟧ : M → (I → O)) where

open import Learning-Types I O M R ⟦_⟧

record Enumerable {a} (A : Set a) : Set a where
  field
    by-index : ℕ → A
    index-of : A → ℕ
    split-epi : ∀ (x : A) → (x ≡ by-index (index-of x))

record NthModel : Set ℓ where
  constructor nth-model
  field
    idx : ℕ

LPred-NthModel : {{Enumerable M}} → LPred NthModel
LPred-NthModel {{enum-M}} (nth-model idx) L =
    ∀ k → k < idx →
      ∃[ i ]( L i ≢ ⟦ by-index enum-M k ⟧ i )
    where
      open Enumerable

instance
  HasLangPred-NthModel : {{_ : Enumerable M}} → HasLangPred NthModel
  _⊧_ {{HasLangPred-NthModel}} = LPred-NthModel

enumerator : {{_ : Enumerable M}} → Learner-on NthModel
enumerator = record
  { lifted-coalg = {!!}
  ; initial = {!!}
  ; initial-admits-all = {!!}
  }
