{-# OPTIONS --safe #-}

open import Level
open import Data.List
open import Data.Sum using (_⊎_; inj₁; inj₂)
open import Data.Product
open import Data.List.Membership.Propositional
open import Data.List.Relation.Unary.Any using (Any; here; there)
open import Relation.Binary.PropositionalEquality hiding ([_])
open import Relation.Unary using (_≐_)
open import Data.List.Relation.Binary.Prefix.Heterogeneous  using (Prefix)

module PrefixClosed {ℓ : Level} {I : Set ℓ} where

-- an inductive definition of prefix closedness, where
-- we consider [] not as prefix closed but only [ [] ].
-- Moreover the definition enforces that the list of words is
-- ordered by inverse prefix order: We can only something to the list if all its
-- prefixed are in the list already.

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

-- a prefix of  w ∷ʳ i  is either  w ∷ʳ i  itself or already a prefix of  w
open Prefix
⊑-∷ʳ : ∀ {w} {v} {i : I} → v ⊑ (w ∷ʳ i) → (v ≡ w ∷ʳ i) ⊎ (v ⊑ w)
⊑-∷ʳ {[]} [] = inj₂ []
⊑-∷ʳ {[]} (refl ∷ []) = inj₁ refl
⊑-∷ʳ {a ∷ w} [] = inj₂ []
⊑-∷ʳ {a ∷ w} (refl ∷ p) with ⊑-∷ʳ p
... | inj₁ refl = inj₁ refl
... | inj₂ q = inj₂ (refl ∷ q)

PrefixClosed-Pref : ∀ {xs} {w} {v} → PrefixClosed xs → (w ∈ xs) → v ⊑ w → v ∈ xs
PrefixClosed-Pref [[]] (here refl) [] = here refl
PrefixClosed-Pref [ w∈xs ++ i ∷ pc ] (here refl) v⊑w with ⊑-∷ʳ v⊑w
... | inj₁ refl = here refl
... | inj₂ v⊑w′ = there (PrefixClosed-Pref pc w∈xs v⊑w′)
PrefixClosed-Pref [ w∈xs ++ i ∷ pc ] (there w∈xs′) v⊑w =
  there (PrefixClosed-Pref pc w∈xs′ v⊑w)

-- PrefixClosed-equiv : PrefixClosed ≐ PrefixClosed′
-- PrefixClosed-equiv = {!!}
