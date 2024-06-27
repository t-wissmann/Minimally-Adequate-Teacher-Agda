{-# OPTIONS --safe  #-}

open import Level
open import Data.Fin
open import Data.List
open import Data.List.Relation.Unary.Any using (index)
import Data.List.Relation.Unary.Any as Any
open import Data.List.Relation.Unary.Any.Properties using (lookup-index)
open import Data.List.Membership.Propositional
open import Data.List.Membership.Propositional.Properties using (∈-map⁺)
open import Relation.Unary using (Pred)

open import Relation.Binary.PropositionalEquality.Core using (_≡_; sym; refl)

module Finite where


record FiniteType {ℓ : Level} (X : Set ℓ) : Set ℓ where
  -- the property of a type X being finite
  field
    elements : List X
    all-enumerated : ∀ (x : X) → x ∈ elements

  to-index : X → Fin (length elements)
  to-index x = index (all-enumerated x)

  from-index : Fin (length elements) → X
  from-index k = lookup elements k

  to-index-split : ∀ x → from-index (to-index x) ≡ x
  to-index-split x = sym (lookup-index (all-enumerated x))


-- Example of a finite type: Elements of a List:
record Element {a} {A : Set a} (l : List A) : Set a where
  -- The type compromised by the elements of a given list.
  constructor _∈⊣_ -- the first argument is for the 'l'
  field
    val : A
    contained : val ∈ l

pattern _∈' val = val ∈⊣ _

module _ {a : Level} {A : Set a} where

  Element-∷ : ∀ {l : List A} {x} → Element l → Element (x ∷ l)
  Element-∷ (e ∈⊣ w) = e ∈⊣ Any.there w

  list-elements : ∀ (l : List A) → List (Element l)
  list-elements [] = []
  list-elements (x ∷ l) = (x ∈⊣ Any.here refl) ∷ map Element-∷ (list-elements l)


  double-elem : ∀ (l : List A) → (e : Element l) → e ∈ list-elements l
  double-elem .(_ ∷ _) (x ∈⊣ Any.here refl) = Any.here refl
  double-elem (_ ∷ l) (x ∈⊣ Any.there w) = Any.there (∈-map⁺ Element-∷ zzz) -- there {!!}
    where
      zzz : (x ∈⊣ w) ∈ list-elements l
      zzz = double-elem l (x ∈⊣ w) -- (x ∈⊣ w) l

  Element-Finite : ∀ {l : List A} → FiniteType (Element l)
  Element-Finite {l} =
    record
    { elements = list-elements l
    ; all-enumerated = double-elem l
    }

-- record FinitePred {a b : Level} {X : Set a} (P : Pred X b) : Set (a ⊔ b) where
--   -- the property of a predicate P holding for only finitely many
--   -- values
--   field
--     elements : List X
--     all-enumerated : ∀ (x : X) → P x → x ∈ elements
