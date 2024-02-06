{-# OPTIONS --safe  #-}

open import Level
open import Data.Nat
open import Data.Fin
open import Data.Maybe
open import Data.Sum
open import Data.List
open import Function.Base
open import Data.Product

open import Auxiliary-Definitions

module Mealy {ℓ : Level} (I O : Set ℓ) where

record Mealy-Machine : Set ℓ where
  field
    states : ℕ

  Q : Set
  Q = Fin states

  field
    initial : Q
    δ : Q → I → O × Q

  ⟦_/_⟧ : Q → List I → List O
  ⟦ q / [] ⟧ = []
  ⟦ q / (x ∷ w) ⟧ =
    let o , q' = δ q x in
    o ∷ ⟦ q' / w ⟧

  ⟦_⟧₀ : List I → List O
  ⟦_⟧₀ w = ⟦ initial / w ⟧
