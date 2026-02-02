{-# OPTIONS --safe #-}

open import Level

open import Data.Product
open import Relation.Binary.PropositionalEquality

module Game-Definitions {ℓr : Level} (R : Set ℓr) {ℓd : Level} (𝔻 : Set ℓd) where
-- Games for learning something from the set 𝔻
-- for which games have the outcome R

GameType : Setω
GameType = {ℓ : Level} → Set ℓ → Set (ℓ ⊔ ℓr)

record GameSemantics (F : GameType) : Setω where
  field
    -- The datatype F allows the map operations of functors:
    F-map : {ℓ ℓ'  : Level} {X : Set ℓ} {Y : Set ℓ'} → (f : X → Y) → F X → F Y

    -- The semantics of a query 'F X' annotates each successor state in X
    -- with a predicate on ℕ reporting the information obtained from the query.
    -- This means that in the respective successor state after a query, we can assume
    -- that the secret from the learning domain 𝔻 satisfies the predicate.
    ⟦F_⟧ : {ℓ : Level} {X : Set ℓ} → F X → F ((𝔻 → Set) × X)

    -- If we project away the predicate of the semantics, we obtain the original query:
    proj₂∘⟦F⟧ : ∀ {ℓ : Level} {X : Set ℓ} {query : F X} → F-map proj₂ (⟦F query ⟧) ≡ query

    -- The following is a property stating every successor state in a query satisfies the
    -- predicate P. In other words, _⊧F∀_ lifts the predicate from 'successors' of type X
    -- to 'queries' of type F X:
    _⊧F∀_ : {ℓ ℓ' : Level} {X : Set ℓ} → F X → (P : X → Set ℓ') → Set ℓ'

    -- If every successor state satisfies P, then we can pull this predicate into the query:
    F∀-elim : {ℓ ℓ' : Level} {X : Set ℓ} → (query : F X) → {P : X → Set ℓ'} → query ⊧F∀ P → F (Σ X P)

    -- And if we project the predicate away, we again reobtain the original query:
    proj₁∘F∀elim : {ℓ ℓ' : Level} {X : Set ℓ} → {query : F X} → {P : X → Set ℓ'} → (res : query ⊧F∀ P) → F-map proj₁ (F∀-elim query res) ≡ query

