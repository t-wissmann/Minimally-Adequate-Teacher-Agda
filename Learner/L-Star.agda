{-# OPTIONS --safe  #-}

open import Level
open import Data.Maybe hiding (_>>=_)
open import Data.Nat using (ℕ)
open import Data.Fin.Properties
open import Data.List
import Data.List as L
import Data.List.Properties as L
open import Data.Sum
import Data.Sum as Sum
open import Agda.Builtin.Unit
open import Data.List.Properties as List
open import Data.List.Relation.Unary.All as List
import Data.List.Relation.Unary.Any as List
import Data.List.Relation.Unary.All.Properties as List
open import Data.List.Effectful as ListM
open import Data.List.Membership.Propositional
open import Data.List.Membership.Propositional.Properties
open import Function.Base
open import Effect.Monad using (RawMonad)
open import Data.Product
open import Agda.Builtin.Equality
open import Relation.Binary
open import Relation.Nullary
open import Relation.Binary.PropositionalEquality.Core
open import Relation.Binary.PropositionalEquality
open import Relation.Binary as Binary
import Relation.Unary as Unary
open import Data.Maybe.Relation.Unary.Any
import Data.Maybe.Relation.Unary.All as Maybe
import Data.Maybe.Relation.Unary.Any as Maybe
open import Data.List.Relation.Binary.Prefix.Heterogeneous using (Prefix)
import Data.List.Relation.Binary.Prefix.Heterogeneous as Pref
import Data.List.Relation.Binary.Prefix.Heterogeneous.Properties as Pref

open import Partial-Map
open import Finite
open import Auxiliary-Definitions

module Learner.L-Star (I : Set) (O : Set) (_≟o_ : DecidableEquality O)
                      (_≟_ : DecidableEquality I)
                      (list-I : List I)
                      (list-I-complete : ∀ i → i ∈ list-I) where

open import Moore I O
open import Learning-Types (List I) O Moore-Automaton Moore-Automaton Moore-Automaton.⟦_⟧₀

_≟l_ : DecidableEquality (List I)
_≟l_ = ≡-dec _≟_

Observations : Set
Observations = List I ⇀ O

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

_≤_ : REL (List I) (List I) 0ℓ
_≤_ = Pref.Prefix _≡_

add-observation : List I → O → Observations → Observations
add-observation i o tree = λ x →
    case (i ≟l x) of λ
    { (yes _) → just o
    ; (no _) → tree x
    }

Prefix-Closed : List (List I) → Set 0ℓ
Prefix-Closed l = flip All l λ w → ∀ v → v ≤ w → v ∈ l

record Observation-Table (observe : List I → Maybe O) : Set where
  field
    S-elems : List (List I) -- rows
    E-elems : List (List I) -- columns

  -- the observations define the predicate that admit all
  -- languages that are not in contradiction to any of the observations
  lpred : (L : List I → O) → Set
  lpred L = ∀ w → Maybe.All (_≡_ (L w)) (observe w)

  S = Element S-elems
  E = Element E-elems

  S·I = S × I
  S+S·I = S ⊎ S·I

  open Element using (val) public
  _⟦_⟧p : List I → E → Maybe O
  w ⟦ e ⟧p = observe (w ++ val e)

  _↑_ : List I → E → Set
  w ↑ e = Is-nothing (w ⟦ e ⟧p)
  _↓_ : List I → E → Set
  w ↓ e = Is-just (w ⟦ e ⟧p)

  Cells-Filled = ∀ (s : S ⊎ S·I) (e : E) → (to-w s) ↓ e
  Cells-Missing = Σ[ s ∈ S ⊎ S·I ] Σ[ e ∈ E ] (to-w s) ↑ e
  dec-Cells : Cells-Filled ⊎ Cells-Missing
  dec-Cells =
    let open dec²M in
    dec²-∀⊎
      (do
      s ← dec²-Element
      e ← dec²-Element
      dec²-Maybe $ (to-w s ⟦ e ⟧p))
      (do
      dec²-∀×
      s ← dec²-Element
      i ← dec²-finite list-I-complete
      e ← dec²-Element
      dec²-Maybe $ (to-w (s , i) ⟦ e ⟧p))


record Filled-Observation-Table (partial-observe : List I → Maybe O) : Set where
  field
    obs : Observation-Table partial-observe

  open Observation-Table obs public

  field
    cells-filled : Cells-Filled

  output : (S+S·I) → E → O
  output s e = proj₁ (is-just-⇒-ret-just (cells-filled s e))

  output-correct : ∀ (s : S+S·I) (e : E) → (just (output s e) ≡ partial-observe (to-w s ++ to-w e))
  output-correct s e = sym (proj₂ (is-just-⇒-ret-just (cells-filled s e)))

  row : S+S·I → List O
  row s = L.map (λ e → output s e) (list-elements E-elems)

  _∼_ : S+S·I → S+S·I → Set
  _∼_ v w = row v ≡ row w

  ∼-dec² : ∀ v w → (v ∼ w) ⊎ ∃[ e ] output v e ≢ output w e
  ∼-dec² v w =
    case tmp of λ
    { (inj₁ all-same) → inj₁ (map-cong all-same (list-elements E-elems))
    ; (inj₂ diff) → inj₂ diff
    }
    where
      open dec²M
      tmp : (∀ e → output v e ≡ output w e) ⊎ ∃[ e ] output v e ≢ output w e
      tmp = do
        e ← dec²-Element
        dec² ((output v e) ≟o (output w e))

  Consistent = ∀ (v w : S) → (inj₁ v) ∼ (inj₁ w) → ∀ i → (inj₂ (v , i)) ∼ (inj₂ (w , i))
  Inconsistent = ∃[ v ] ∃[ w ] (inj₁ v) ∼ (inj₁ w) × ∃[ i ] ∃[ e ] output (inj₂ (v , i)) e ≢ output (inj₂ (w , i)) e
  -- dec²-consistency : Consistent ⊎ Inconsistent
  -- dec²-consistency =
  --   let open dec²M in
  --   do
  --   v ← dec²-Element
  --   w ← dec²-Element
  --   {!!}

-- L*-pred : LPred Observation-Table
-- L*-pred = Observation-Table.lpred

-- data L*-State : Set where
--   -- L* is in one or two states:
--   L*-full-table : ∀ (table : Observation-Table)
--                     → Observation-Table.table-is-filled table
--                     → L*-State
--   L*-gap-in-table : ∀ (table : Observation-Table)
--                     → List I
--                     → O
--                     → L*-State


  -- is-closed : ∀ t a → (t ∷ʳ a) ∈ S →
