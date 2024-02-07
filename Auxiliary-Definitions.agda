{-# OPTIONS --safe  #-}

open import Level
open import Data.Maybe using (Maybe)
open import Data.List
open import Data.Fin
open import Data.Product using (_×_)
open import Data.Sum hiding (map)
open import Agda.Builtin.Equality
open import Data.Nat using (ℕ)
open import Data.List.Membership.Propositional
open import Data.List.Membership.Propositional.Properties
-- open import Data.List.Membership.Setoid.Properties
-- open import Data.List.Relation.Unary.Any.Properties as Any
open import Data.List.Relation.Unary.Any hiding (map)
open import Relation.Nullary
import Data.List.Relation.Unary.Any as Any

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


list-fin : (n : ℕ) → List (Fin n)
list-fin ℕ.zero = []
list-fin (ℕ.suc n) = Fin.zero ∷ map Fin.suc (list-fin n)

list-fin-any : ∀ (n : ℕ) (k : Fin n) → k ∈ list-fin n
list-fin-any (ℕ.suc n) Fin.zero = here refl
list-fin-any (ℕ.suc n) (Fin.suc k) = there ( ∈-map⁺ Fin.suc (list-fin-any n k) )

dec-to-sum : ∀ {p} {P : Set p} → Dec P → P ⊎ (¬ P)
dec-to-sum (yes P) = inj₁ P
dec-to-sum (no P) = inj₂ P

infix -6 _↔_
_↔_ : ∀ {a} {b} (A : Set a) (B : Set b) → Set (a ⊔ b)
_↔_ A B = (A → B) × (B → A)


_contains_ : {a p : Level} → {A : Set a} → (List A) → (P : A → Set p) → Set (a ⊔ p)
_contains_ l pred = Any pred l
