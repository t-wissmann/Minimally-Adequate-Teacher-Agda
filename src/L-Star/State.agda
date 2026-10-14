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
import Data.List.Relation.Unary.All as All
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
open import SuffixClosed
open import Auxiliary-Definitions using (AllPairs⇒∀≢; val-injective)

open import Moore-CE-Size-Learning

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

-- The cells of an observation table with rows S ∪ S·I and columns E are
-- the words s·e:
Is-Cell : (S-elems E-elems : List (List I)) → List I → Set
Is-Cell S-elems E-elems w =
  Σ[ s ∈ Element S-elems ⊎ (Element S-elems × I) ] Σ[ e ∈ Element E-elems ]
    w ≡ to-w s ++ to-w e

record Partial-Table : Set where
  -- An observation table in which some cells might be missing
  field
    𝒯 : Observations
    -- the basis is a prefix-closed set of words:
    S-elems : List (List I) -- rows
    E-elems : List (List I) -- columns
    -- length of the longest counterexample processed so far
    m : ℕ
    -- number of equivalence queries posed so far
    #EQ : ℕ

    S-prefix-closed : PrefixClosed S-elems
    E-suffix-closed : SuffixClosed E-elems
    -- rows and columns are listed without duplicates:
    S-distinct : AllPairs _≢_ S-elems
    E-distinct : AllPairs _≢_ E-elems
    -- every observation is made for a cell of the table, and no word
    -- is observed twice (the learner only queries missing cells):
    dom-distinct : AllPairs _≢_ (Observations.dom 𝒯)
    dom-cells : ∀ {w} → w ∈ Observations.dom 𝒯 → Is-Cell S-elems E-elems w

  open Observations 𝒯 public

  -- number of membership queries posed so far
  #MQ : ℕ
  #MQ = L.length dom

  S = Element S-elems
  E = Element E-elems

  fin-S : FiniteType S
  fin-S = Element-Finite

  fin-E : FiniteType E
  fin-E = Element-Finite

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

  dec-Cells : Cells-Missing ⊍ Cells-Filled
  dec-Cells =
    let open dec²-do in
    do
    ⊍-swap
    s ← foreach-finite (fin-S ⊎[FiniteType] (fin-S ×[FiniteType] fin-I))
    e ← foreach-finite fin-E
    dec² (_ ∈? dom)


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

  dec-consistent : Consistent ⊍ Inconsistent
  dec-consistent = let open dec²-do in do
    v ← foreach-finite fin-S
    w ← foreach-finite fin-S
    →-dec² (⊍-proj₁ (do -- decide δ v e ≡ δ w e:
           e ← foreach-finite Element-Finite
           dec² (δ (inj₁ v) e ≟o δ (inj₁ w) e)))
    i ← foreach-finite fin-I
    e ← foreach-finite Element-Finite
    dec² (δ (v · i) e ≟o δ (w · i) e)

  Closed = ∀ (v : S·I) → Σ[ w ∈ S ] (inj₂ v) ∼ (inj₁ w)
  NotClosed = Σ[ v ∈ S·I ] ∀ ( w : S ) →
    Σ[ e ∈ E ] δ (inj₂ v) e ≢ δ (inj₁ w) e

  dec-closed : Closed ⊍ NotClosed
  dec-closed = let open dec²-do in do
    v ← foreach-finite (fin-S ×[FiniteType] fin-I)
    ⊍-swap
    w ← foreach-finite fin-S
    ⊍-swap
    e ← foreach-finite fin-E
    dec² (δ (inj₂ v) e ≟o δ (inj₁ w) e)



data L*-State : Set where
  Fill-Necessary : (t : Partial-Table) → Partial-Table.Cells-Missing t → L*-State
  Full-Table : Filled-Table → L*-State

-- Whenever we construct a L*-State, we decide whether
-- any cells of the table still need filling
check-missing-cells : Partial-Table → L*-State
check-missing-cells t with (Partial-Table.dec-Cells t)
... | inj₁ cell-missing _ = Fill-Necessary t cell-missing
... | inj₂ table-filled _ = Full-Table (record { partial-table = t ; table-filled = table-filled })

-- Initially, S = E = { ε }
init-table : Partial-Table
init-table = record
    { 𝒯 = record { dom = [] ; observe = λ () }
    ; S-elems = [] ∷ []
    ; E-elems = [] ∷ [] -- for Moore automata, E = { ε } suffices
                        -- (for Mealy machines one would start with E = I)
    ; m = 0
    ; #EQ = 0
    ; S-prefix-closed = [[]]
    ; E-suffix-closed = [[]]
    ; S-distinct = All.[] AllPairs.∷ AllPairs.[]
    ; E-distinct = All.[] AllPairs.∷ AllPairs.[]
    ; dom-distinct = AllPairs.[]
    ; dom-cells = λ ()
    }

init-L*-State : L*-State
init-L*-State = check-missing-cells init-table
