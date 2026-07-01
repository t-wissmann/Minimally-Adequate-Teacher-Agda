
open import Level
open import Data.List
open import Data.Product
open import Data.List.Membership.Propositional
open import Data.List.Relation.Unary.Any using (Any; here; there)
open import Relation.Binary.PropositionalEquality hiding ([_])
open import Relation.Unary using (_≐_)
open import Data.List.Relation.Binary.Prefix.Heterogeneous  using (Prefix)

module L-Sharp.PrefixClosed {ℓ : Level} {I : Set ℓ} where

-- an inductive definition of prefix closedness, where
-- we consider [] not as prefix closed but only [ [] ]

data PrefixClosed : List (List I) → Set ℓ where
  [[]] : PrefixClosed [ [] ]
  [_++_∷_] : ∀ {w} {xs} → w ∈ xs → (i : I) → PrefixClosed xs → PrefixClosed ((w ∷ʳ i) ∷ xs)

-- definition as a predicate:
infix 4 _⊑_
_⊑_ : List I → List I → Set ℓ
_⊑_ = Prefix _≡_

PrefixClosed′ : List (List I) → Set ℓ
PrefixClosed′ xs = [] ∈ xs × ∀ {w} {v} → w ∈ xs → v ⊑ w → v ∈ xs

-- equivalence

[]∈PrefixClosed : ∀ {xs} → PrefixClosed xs → [] ∈ xs
[]∈PrefixClosed [[]] = here refl
[]∈PrefixClosed [ w∈xs ++ i ∷ xs ] = there ([]∈PrefixClosed xs)

PrefixClosed-Pref : ∀ {xs} {w} {v} → PrefixClosed xs → (w ∈ xs) → v ⊑ w → v ∈ xs
PrefixClosed-Pref pc cont v⊑w = {!cont!}

PrefixClosed-equiv : PrefixClosed ≐ PrefixClosed′
PrefixClosed-equiv = {!!}
