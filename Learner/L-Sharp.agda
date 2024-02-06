{-# OPTIONS --safe  #-}

open import Level
open import Data.Nat
open import Data.Maybe
open import Data.Sum
open import Data.List
open import Data.List.Properties as List
open import Function.Base
open import Data.Product
open import Agda.Builtin.Equality
open import Relation.Binary
open import Relation.Nullary
open import Relation.Binary.PropositionalEquality.Core
open import Relation.Binary.PropositionalEquality
open import Data.List.Relation.Binary.Prefix.Heterogeneous
open import Data.List.Membership.Propositional
open import Data.List.Membership.Propositional.Properties
open import Data.List.Relation.Unary.All as List
open import Data.List.Relation.Unary.Any as List

open import Auxiliary-Definitions

module Learner.L-Sharp {ℓ : Level} (I O : Set ℓ) (_≟_ : DecidableEquality I) (enum-I : Enumerable I) where

open import Mealy I O
open import Learning-Types (List I) (List O) Mealy-Machine Mealy-Machine Mealy-Machine.⟦_⟧₀

ObsTree : Set ℓ
ObsTree = List I ⇀ List O

_≟l_ : DecidableEquality (List I)
_≟l_ = ≡-dec _≟_

add-observation : List I → List O → ObsTree → ObsTree
add-observation i o tree = λ x →
    case (i ≟l x) of λ
    { (yes _) → just o
    ; (no _) → tree x
    }

record L#-State : Set ℓ where
  field
    obs-tree : ObsTree
    base : List (List I)
    prefix-closed : All (λ w → ∀ v → Prefix _≡_ v w → v ∈ base) base


init-L# : L#-State
init-L# = record
  { obs-tree = add-observation [] [] (λ x → nothing)
  ; base = [] ∷ []
  ; prefix-closed = (λ {[] Prefix.[] → here refl } ) ∷ []
  }

-- L#-coalgebra : L#-State → LearnQuery L#-State
-- L#-coalgebra st = {!!}
