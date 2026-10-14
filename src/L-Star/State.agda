{-# OPTIONS --safe #-}

open import Level
open import Data.Empty using (⊥)
open import Data.Maybe hiding (_>>=_)
open import Data.Nat
open import Data.Nat.Logarithm using (⌈log₂_⌉)
import Data.Nat.ListAction as ℕ
open import Data.Product hiding (_<*>_)
open import Data.Sum
open import Data.List
open import Data.List as L
open import Data.List.Relation.Unary.Any as L
import Data.List.Properties as L
import Data.List.Effectful as L
open import Effect.Applicative using (RawApplicative)
open import Data.List.NonEmpty as L⁺
open import Data.List.Membership.Propositional
import Data.List.Membership.Propositional.Properties as L
open import Data.List.Relation.Unary.AllPairs
import Data.List.Relation.Unary.AllPairs as AllPairs
open import Relation.Binary using (DecidableEquality)
open import Relation.Nullary using (yes; no; Dec)
open import Relation.Binary.PropositionalEquality
open import Function.Definitions using (Injective)
open import Function.Base using (case_of_)
open import Finite

module L-Star.State (I O : Set)
                    (_≟_ : DecidableEquality I)
                    (_≟o_ : DecidableEquality O)
                    (fin-I : FiniteType I)
                    where
open import Moore I O
open import Data.List.Properties using (≡-dec)
open import Data.List.Membership.DecPropositional (≡-dec _≟_) using (_∈?_)
open import Dec2
open import PrefixClosed
open import Auxiliary-Definitions using (AllPairs⇒∀≢; val-injective)


k : ℕ
k = FiniteType.size fin-I

-- We define a type class of types 'X' whose elements can be turned into I lists.
-- This type class includes I (resulting in singleton words) and is closed under
-- (co)product.
record ToWord (X : Set) : Set 0ℓ where
  field
    to-w : X → List I

open ToWord {{...}} public
instance
  ToWord-I : ToWord I
  to-w {{ToWord-I}} i = (i ∷ [])

  ToWord-ListList : {l : List (List I)} → ToWord (Element l)
  to-w {{ToWord-ListList}} elem = Element.val elem

  ToWord-Product : {A B : Set} {{_ : ToWord A}} {{_ : ToWord B}} → ToWord (A × B)
  to-w {{ToWord-Product}} (a , b) = (to-w a) ++ (to-w b)

  ToWord-Sum : {A B : Set} {{_ : ToWord A}} {{_ : ToWord B}} → ToWord (A ⊎ B)
  to-w {{ToWord-Sum}} (inj₁ a) = (to-w a)
  to-w {{ToWord-Sum}} (inj₂ b) = (to-w b)

extend-Element-map : ∀ {xs : List (List I)}
                   → (Element xs → O)
                   → {w : List I} → O
                   → (Element (w ∷ xs) → O)
extend-Element-map f o (val ∈⊣ here _) = o
extend-Element-map f o (val ∈⊣ there t) = f (val ∈⊣ t)

record Observations : Set where
  field
    dom : List (List I)
    observe : Element dom → O

  is-defined? : (w : List I) → Dec (w ∈ dom)
  is-defined? = _∈? dom

  extend : List I → O → Observations
  extend w o = record
    { dom = w ∷ dom
    ; observe = extend-Element-map observe o
    }

module Observations-Properties (observations : Observations) where
  open Observations observations
  extend-compatible : ∀ {w : List I} {o : O}
                    → (w ∉ dom)
                    → ∀ (x : Element dom)
                    → observe x ≡ (Observations.observe (extend w o) (_ ∈⊣ (there (Element.contained x))))
  extend-compatible w x = refl

record Partial-Table : Set where
  -- An observation table in which some cells might be missing
  field
    𝒯 : Observations
    -- the basis is a prefix-closed set of words:
    S-elems : List (List I) -- rows
    E-elems : List (List I) -- columns
    -- length of the longest counterexample processed so far
    m : ℕ

  open Observations 𝒯 public

  S = Element S-elems
  E = Element E-elems

  S·I = S × I
  S+S·I = S ⊎ S·I

  n : ℕ
  n = L.length S-elems

  δₚ : S+S·I → E → Maybe O
  δₚ s e = case (to-w s ++ to-w e) ∈? dom of λ
        { (yes se∈dom) → just (observe (_ ∈⊣ se∈dom))
        ; (no _) → nothing }

  Cells-Filled = ∀ (s : S ⊎ S·I) (e : E) → to-w s ++ to-w e ∈ dom
  Cells-Missing = Σ[ s ∈ S ⊎ S·I ] Σ[ e ∈ E ] (to-w s ++ to-w e ∉ dom)

  dec-Cells : Cells-Missing ⊎ Cells-Filled
  dec-Cells =
    let open dec²-do in
    do
    Data.Sum.swap
    dec²-∀⊎
      (do
      s ← foreach-finite Element-Finite
      e ← foreach-finite Element-Finite
      dec² (_ ∈? dom)
      )
      (do
      dec²-∀×
      s ← foreach-finite Element-Finite
      i ← foreach-finite fin-I
      e ← foreach-finite Element-Finite
      dec² (_ ∈? dom)
      )


record Filled-Table : Set where
  -- An observation table in which all cells are filled
  field
    partial-table : Partial-Table
  open Partial-Table partial-table
  field
    table-filled : Cells-Filled

  -- since all cells are filled, we can strengthen δₚ to a total map:
  δ : S+S·I → E → O
  δ s e = observe ((to-w s ++ to-w e) ∈⊣ table-filled s e)

  row : S+S·I → List O
  row s = Data.List.map (λ e → δ s e) (list-elements E-elems)

  _·_ : S → I → S+S·I
  s · i = inj₂ (s , i)

  _∼_ : S+S·I → S+S·I → Set
  _∼_ v w = ∀ e → δ v e ≡ δ w e

  Consistent = ∀ (v w : S)
               → (inj₁ v) ∼ (inj₁ w)
               → ∀ i → (v · i) ∼ (w · i)
  Inconsistent = ∃[ v ] ∃[ w ]
                 (inj₁ v) ∼ (inj₁ w)
                 × ∃[ i ] ∃[ e ] δ (v · i) e ≢ δ (w · i) e

  dec-concsistent : Consistent ⊎ Inconsistent
  dec-concsistent = let open dec²-do in do
    v ← foreach-finite Element-Finite
    w ← foreach-finite Element-Finite
    →-dec² (do
      -- decide whether: (inj₁ v) ∼ (inj₁ w)
      -- e ← foreach-finite Element-Finite
      {!!}
      )
    {!→-dec² ? ?!}



