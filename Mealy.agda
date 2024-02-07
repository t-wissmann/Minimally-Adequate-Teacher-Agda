{-# OPTIONS --safe  #-}

open import Level
open import Data.Nat hiding (_/_)
open import Data.Fin
open import Data.Maybe
open import Data.Sum
open import Data.List
open import Data.List.NonEmpty
open import Data.List.NonEmpty.Base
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
    out : Q → I → O  -- (λ is a reserved keyword)
    δ : Q → I → Q

  δ* : Q → List I → Q
  δ* q [] = q
  δ* q (x ∷ w) = δ* (δ q x) w

  ⟦_/_⟧* : Q → List I → List O
  ⟦ q / [] ⟧* = []
  ⟦ q / (x ∷ w) ⟧* =
    (out q x) ∷ ⟦ δ q x / w ⟧*

  ⟦_⟧+ : List⁺ I → O
  ⟦_⟧+ w with snocView w
  ... | (v ∷ʳ′ i) = out (δ* initial v) i

  ⟦_⟧* : List I → List O
  ⟦_⟧* w = ⟦ initial / w ⟧*
