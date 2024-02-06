{-# OPTIONS --safe  #-}

open import Level
open import Data.Maybe
open import Agda.Builtin.Equality
open import Data.Nat using (ℕ)

module Auxiliary-Definitions where

infix -5 _⇀_
-- Shorter notation for partial maps: X → Maybe Y
_⇀_ : {a b : Level} → Set a → Set b → Set (a ⊔ b)
_⇀_ X Y = X → Maybe Y


record Enumerable {a} (A : Set a) : Set a where
  field
    by-index : ℕ → A
    index-of : A → ℕ
    split-epi : ∀ (x : A) → (x ≡ by-index (index-of x))
