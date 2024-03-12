{-# OPTIONS --safe  #-}

open import Level
open import Data.Maybe hiding (_>>=_)
open import Data.Nat using (ℕ)
open import Data.Fin
open import Data.Fin.Properties
open import Data.List
open import Data.Sum
import Data.Sum as Sum
open import Agda.Builtin.Unit
open import Data.List.Properties as List
open import Data.List.Relation.Unary.All as List
import Data.List.Relation.Unary.Any as List
import Data.List.Relation.Unary.All.Properties as List
open import Data.List.Effectful as ListM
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

open import Partial-Map
open import Auxiliary-Definitions

module Learner.L-Star (I-size : ℕ) (O : Set) (_≟o_ : DecidableEquality O) where

I : Set
I = Fin I-size

open import Moore I O
open import Learning-Types (List I) O Moore-Automaton Moore-Automaton Moore-Automaton.⟦_⟧₀

_≟l_ : DecidableEquality (List I)
_≟l_ = ≡-dec _≟_

open import Data.List.Membership.DecPropositional _≟l_
open import Data.List.Membership.DecPropositional (_≟_ {n = I-size}) renaming (_∈_ to _∈i_)

Observations : Set
Observations = List I ⇀ O

I-list : List I
I-list = list-fin I-size


I-full : ∀ (i : I) → i ∈i I-list
I-full = list-fin-any I-size

add-observation : List I → O → Observations → Observations
add-observation i o tree = λ x →
    case (i ≟l x) of λ
    { (yes _) → just o
    ; (no _) → tree x
    }


record Observation-Table : Set where
  field
    S : List (List I) -- rows
    E : List (List I) -- columns
    observations : Observations

  -- the observations define the predicate that admit all
  -- languages that are not in contradiction to any of the observations
  lpred : (L : List I → O) → Set
  lpred L = ∀ w → Maybe.All (_≡_ (L w)) (observations w)

  S·I : List (List I)
  S·I = (cartesianProductWith _∷ʳ_ S I-list)

  cell-ids : List (List I)
  cell-ids =
    (cartesianProductWith _++_ S E)
    ++ (cartesianProductWith _++_ S·I E)

  upper-half-included : ∀ s e → (s ∈ S) → (e ∈ E) → (s ++ e ∈ cell-ids)
  upper-half-included s e s∈S e∈E = ∈-++⁺ˡ (∈-cartesianProductWith⁺ _++_ s∈S e∈E)

  lower-half-included : ∀ s i e → (s ∈ S) → (e ∈ E) → ((s ∷ʳ i) ++ e ∈ cell-ids)
  lower-half-included s i e s∈S e∈E =
    ∈-++⁺ʳ (cartesianProductWith _++_ S E)
      (∈-cartesianProductWith⁺ _++_ (∈-cartesianProductWith⁺ _∷ʳ_ s∈S (I-full i)) e∈E)

  upper-half-is-filled : Set
  upper-half-is-filled = ∀ s e → (s ∈ S) → (e ∈ E) → Is-just (observations (s ++ e))

  lower-half-is-filled : Set
  lower-half-is-filled = ∀ s (a : I) e → (s ∈ S) → (e ∈ E) → Is-just (observations (s ++ a ∷ e))

  table-is-filled : Set
  table-is-filled = List.All (λ w → Is-just (observations w)) cell-ids

  is-just-dec : Unary.Decidable (λ w → Is-just (observations w))
  is-just-dec w with (observations w)
  ... | (just x) = yes (just tt)
  ... | nothing = no λ ()

  table-filled-or-not : table-is-filled ⊎ ¬ table-is-filled
  table-filled-or-not = dec-to-sum (List.all? is-just-dec cell-ids)

  decide-table-full : table-is-filled ⊎ List.Any (λ w → ¬ Is-just (observations w)) cell-ids
  decide-table-full =
    (Sum.map₂ (List.¬All⇒Any¬ is-just-dec cell-ids) table-filled-or-not)


record Filled-Observation-Table : Set where
  field
    table : Observation-Table
    full : Observation-Table.table-is-filled table

  open Observation-Table table public
  output : (i : List I) → i ∈ cell-ids → O
  output i i∈cells = to-witness (list-All⇒∀ full i i∈cells)

  output-S·E : (s : List I) → (s ∈ S) → (e : List I) → (e ∈ E) → O
  output-S·E s s∈S e e∈E = output (s ++ e) (upper-half-included s e s∈S e∈E)
  output-S·I·E : (s : List I) → (s ∈ S) → I → (e : List I) → (e ∈ E) → O
  output-S·I·E s s∈S i e e∈E = output (s ∷ʳ i ++ e) (lower-half-included s i e s∈S e∈E)

  Row : Set
  Row = ∀ (e : List I) → (e ∈ E) → O

  same-Row : Row → Row → Set
  same-Row r1 r2 = ∀ (e : List I) → (e∈E : e ∈ E) → (r1 e e∈E) ≡ (r2 e e∈E)

  row-of-S : (s : List I) → s ∈ S → Row
  row-of-S = output-S·E

  row-of-S·I : (s : List I) → s ∈ S → I → Row
  row-of-S·I = output-S·I·E

  -- same-row : (i i' : List I) → (i ∈ S) → (i' ∈ S) → Set
  -- same-row i i' i∈S i'∈S = ∀ e → (e∈E : e ∈ E) → (output (i ++ w) ≟o (i' ++ w))

  -- decide-table-is-closed : table-is-filled ⊎ List.Any (λ w → ¬ Is-just (observations w)) cell-ids

L*-pred : LPred Observation-Table
L*-pred = Observation-Table.lpred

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
