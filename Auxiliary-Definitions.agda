{-# OPTIONS --safe  #-}

open import Level
open import Data.Maybe using (Maybe; Is-just; nothing)
open import Data.Empty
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
open import Data.List.Relation.Unary.All hiding (map)
open import Relation.Nullary
import Data.List.Relation.Unary.Any as Any

module Auxiliary-Definitions where

infix -5 _⇀_
-- Shorter notation for partial maps: X → Maybe Y
_⇀_ : {a b : Level} → Set a → Set b → Set (a ⊔ b)
_⇀_ X Y = X → Maybe Y


module _ {a b : Level} {A : Set a} {B : Set b} (f : A ⇀ B) where
  -- A function has a finite domain if it is only defined for A elements from the given list.
  -- We do not need the converse direction, because for every element in the list,
  -- one can simply check whether the partial function is defined.
  HasFiniteDomain : (dom : List A) → Set (a ⊔ b)
  HasFiniteDomain dom = ∀ x → Is-just (f x) → x ∈ dom

  omit-nothing-from-domain : ∀ {u} {l} → HasFiniteDomain (u ∷ l) → f u ≡ nothing → HasFiniteDomain l
  omit-nothing-from-domain {u} has-dom eq x just-fx with (has-dom x just-fx)
  ... | there t = t
  ... | here x≡u rewrite x≡u rewrite eq with just-fx
  ...                                   | ()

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

list-All⇒∀ : {a p : Level} → {A : Set a} {P : A → Set p} → {l : List A} → All P l → ∀ e → e ∈ l → P e
list-All⇒∀ (px ∷ _) e (here e-hd) rewrite e-hd = px
list-All⇒∀ (_ ∷ all-p-l) e (there e∈l) = list-All⇒∀ all-p-l e e∈l

list-∀⇒All : {a p : Level} → {A : Set a} {P : A → Set p} → {l : List A} → (∀ e → e ∈ l → P e) → All P l
list-∀⇒All {l = []} prop = []
list-∀⇒All {l = x ∷ l} prop = (prop x (here refl)) ∷ (list-∀⇒All {l = l} λ e e∈l → prop e (there e∈l))
