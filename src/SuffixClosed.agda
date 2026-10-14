{-# OPTIONS --safe #-}

open import Level
open import Data.List
open import Data.Sum using (_⊎_; inj₁; inj₂)
open import Data.Product
open import Data.List.Membership.Propositional
open import Data.List.Relation.Unary.Any using (Any; here; there)
open import Relation.Binary.PropositionalEquality hiding ([_])
open import Relation.Unary using (_≐_)
open import Data.List.Relation.Binary.Pointwise using (Pointwise-≡⇒≡) renaming ([] to []ᵖ)
open import Data.List.Relation.Binary.Suffix.Heterogeneous using (Suffix)

module SuffixClosed {ℓ : Level} {I : Set ℓ} where

-- an inductive definition of suffix closedness, mirroring PrefixClosed:
-- we consider [] not as suffix closed but only [ [] ].
-- Moreover the definition enforces that the list of words is
-- ordered by inverse suffix order: We can only add something to the list if
-- all its suffixes are in the list already.

data SuffixClosed : List (List I) → Set ℓ where
  [[]] : SuffixClosed [ [] ]
  [_∷_∷_] : ∀ {w} {xs} → (i : I) → w ∈ xs → SuffixClosed xs → SuffixClosed ((i ∷ w) ∷ xs)

-- definition as a predicate:
infix 4 _⊑ˢ_
_⊑ˢ_ : List I → List I → Set ℓ
_⊑ˢ_ = Suffix _≡_

SuffixClosed′ : List (List I) → Set ℓ
SuffixClosed′ xs = [] ∈ xs × ∀ {w} {v} → w ∈ xs → v ⊑ˢ w → v ∈ xs

-- equivalence

[]∈SuffixClosed : ∀ {xs} → SuffixClosed xs → [] ∈ xs
[]∈SuffixClosed [[]] = here refl
[]∈SuffixClosed [ i ∷ w∈xs ∷ xs ] = there ([]∈SuffixClosed xs)

-- a suffix of  i ∷ w  is either  i ∷ w  itself or already a suffix of  w
⊑ˢ-∷ : ∀ {w} {v} {i : I} → v ⊑ˢ (i ∷ w) → (v ≡ i ∷ w) ⊎ (v ⊑ˢ w)
⊑ˢ-∷ (Suffix.here p) = inj₁ (Pointwise-≡⇒≡ p)
⊑ˢ-∷ (Suffix.there p) = inj₂ p

SuffixClosed-Suff : ∀ {xs} {w} {v} → SuffixClosed xs → (w ∈ xs) → v ⊑ˢ w → v ∈ xs
SuffixClosed-Suff [[]] (here refl) (Suffix.here []ᵖ) = here refl
SuffixClosed-Suff [ i ∷ w∈xs ∷ sc ] (here refl) v⊑w with ⊑ˢ-∷ v⊑w
... | inj₁ refl = here refl
... | inj₂ v⊑w′ = there (SuffixClosed-Suff sc w∈xs v⊑w′)
SuffixClosed-Suff [ i ∷ w∈xs ∷ sc ] (there w∈xs′) v⊑w =
  there (SuffixClosed-Suff sc w∈xs′ v⊑w)

-- SuffixClosed-equiv : SuffixClosed ≐ SuffixClosed′
-- SuffixClosed-equiv = {!!}
