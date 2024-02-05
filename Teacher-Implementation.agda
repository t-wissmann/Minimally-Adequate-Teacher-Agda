{-# OPTIONS --safe --guardedness #-}
open import Level
open import Data.Empty
open import Data.Nat.Base using (ℕ)
open import Agda.Builtin.Unit
open import Agda.Builtin.Equality
open import Relation.Binary.PropositionalEquality.Core using (_≢_)
-- open import Relation.Binary.Construct.Intersection using (_∩_)
open import Data.Product
open import Relation.Unary
open import Relation.Nullary
open import Data.Maybe.Relation.Unary.Any
open import Data.Maybe
open import Data.Sum


module Teacher-Implementation {ℓ : Level} (I O M R : Set ℓ) (⟦_⟧ : M → (I → O)) where

open import Learning-Types I O M R ⟦_⟧

private
  Set' = Set ℓ
  variable
    a b : Level
    A : Set a
    B : Set b

open LearnQuery

-- a general implementation for output queries:
answer-OQ-total : (L : I → O) → {C : Set'} → {{_ : HasLangPred C}} → (term : OQ C) → (term ⊧ L) → Σ[ q ∈ C ](q ⊧ L)
answer-OQ-total L {C} (make-OQ i δ) δi⊧L with (δ (L i))
answer-OQ-total L {C} (make-OQ i δ) (Any.just q⊧L) | (just q) = q , q⊧L

-- 't' for total
module _ (C : Set') (coalg : lifted-OQ-coalgebra-on C) where
  private
    module coalg = lifted-OQ-coalgebra-on coalg
    c = coalg.c

  -- a helper lemma
  answer-OQt-term : (L : I → O) → (term : OQ C) → L ∈ LPred-OQ coalg.p term → Is-just (OQ.next term (L (OQ.input term)))
  answer-OQt-term L (make-OQ i δ) tmp with (δ (L i))
  answer-OQt-term L (make-OQ i δ) (Any.just q⊧L) | just q = just tt

  -- if a state admits a language L, then its successor is defined for the outputs of L
  answer-OQ-is-just : (L : I → O) → (q : C) → L ∈ coalg.p q → Is-just (OQ.next (c q) (L (OQ.input (c q))))
  answer-OQ-is-just L q L-in-q = answer-OQt-term L (c q) L-in-cq
    where
      L-in-cq : L ∈ LPred-OQ coalg.p (c q)
      L-in-cq = coalg.c-preserves-p q L-in-q

-- decision procedures for machines of type M
decide-language-equiv : Set ℓ
decide-language-equiv = ∀ (m₁ m₂ : M) → (∀ i → ⟦ m₁ ⟧ i ≡ ⟦ m₂ ⟧ i) ⊎ (∃[ i ] ⟦ m₁ ⟧ i ≢ ⟦ m₂ ⟧ i)

module Teacher-Implementation (decide-M : decide-language-equiv) where
  answer-EQ-total : (m : M) → {C : Set'} → {{_ : HasLangPred C}} → (term : EQ C) → (term ⊧ ⟦ m ⟧) → Σ[ q ∈ R ⊎ C ](q ⊧ ⟦ m ⟧)
  answer-EQ-total m (make-EQ hyp res δ) query⊧m with (decide-M m hyp)
  ... | (inj₁ same-semantics) = -- Since we assume the teacher to be the opponent,
                                -- we do not use the 'same-semantics' property here.
                                inj₁ res , lift tt
  ... | (inj₂ (i , m-i-≢-hyp-i)) with δ (i , ⟦ m ⟧ i) | (query⊧m i m-i-≢-hyp-i)
  ...                            | just q'            | (Any.just q'⊧m) = (inj₂ q') , q'⊧m

  teacher : Teacher
  teacher m X (lqOutput oq) oq⊧m =
    let st , st⊧m = answer-OQ-total ⟦ m ⟧ oq oq⊧m in
    (inj₂ st) , st⊧m
  teacher m X (lqEquiv equiv-query) query⊧m =
    answer-EQ-total m equiv-query query⊧m
