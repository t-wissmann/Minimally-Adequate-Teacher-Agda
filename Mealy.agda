{-# OPTIONS --safe  #-}

open import Level
open import Data.Nat using (ℕ)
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

record Mealy-Machine-on {qℓ} (Q : Set qℓ) : Set (qℓ ⊔ ℓ) where
  -- Given a set of states Q
  -- a Mealy-Graph is what remains for an entire Mealy machine
  field
    q₀ : Q
    δ : Q → I → Q
    out : Q → I → O
    -- (λ is a reserved keyword, so we use a different name than in the L# paper)

  δ* : Q → List I → Q
  δ* q [] = q
  δ* q (x ∷ w) = δ* (δ q x) w

  δ₀* : List I → Q
  δ₀* = δ* q₀

  ⟦_/_⟧* : Q → List I → List O
  ⟦ q / [] ⟧* = []
  ⟦ q / (x ∷ w) ⟧* =
    (out q x) ∷ ⟦ δ q x / w ⟧*

  ⟦_⟧+ : List⁺ I → O
  ⟦_⟧+ w with snocView w
  ... | (v ∷ʳ′ i) = out (δ* q₀ v) i

  ⟦_⟧* : List I → List O
  ⟦_⟧* w = ⟦ q₀ / w ⟧*

record Mealy-Machine : Set ℓ where
  field
    states : ℕ
    structure : Mealy-Machine-on (Fin states)

  open Mealy-Machine-on structure public
