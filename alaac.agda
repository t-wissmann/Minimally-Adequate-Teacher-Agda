open import Level
open import Data.Empty
open import Agda.Builtin.Unit
open import Agda.Builtin.Equality
-- open import Relation.Binary.Construct.Intersection using (_∩_)
open import Data.Product
open import Relation.Unary
open import Relation.Nullary
open import Data.Maybe.Relation.Unary.Any
open import Data.Maybe
open import Data.Sum


module alaac {ℓ : Level} (I O M R : Set ℓ) (⟦_⟧ : M → (I → O)) where

private
  Set' = Set ℓ
  variable
    a b : Level
    A : Set a
    B : Set b

infix -5 _⇀_
-- Shorter notation for partial maps: X → Maybe Y
_⇀_ : {a b : Level} → Set a → Set b → Set (a ⊔ b)
_⇀_ X Y = X → Maybe Y

_and_ : {a b : Level} → Set a → Set b → Set (a ⊔ b)
_and_ X Y = X × Y

record OQ (X : Set') : Set' where
  constructor make-OQ
  field
    input : I
    next : O ⇀ X

record EQ (X : Set') : Set' where
  constructor make-EQ
  field
    hyp : M
    res : R
    next : I × O ⇀ X

data LearnQuery (X : Set') : Set' where
  lqOutput : OQ X → LearnQuery X
  lqEquiv : EQ X → LearnQuery X

-- We an indexed predicate.
record LanguagePred (X : Set') : Set (suc ℓ) where
  field
    admits-language : X → (I → O) → Set ℓ

_⊧_ : ∀  {X : Set'} {{_ : LanguagePred X}} → X → (I → O) → Set ℓ
_⊧_ {{lpred}} = LanguagePred.admits-language lpred

LPred : (X : Set') → Set (suc ℓ)
LPred X = X → (L : I → O) → Set ℓ

maybe-prop : {p : Level} → (A → Set p) → Maybe A → Set p
maybe-prop {p = p} f ma = maybe′ f (Lift p ⊥) ma

syntax maybe-prop (λ x → B) ma = partial ma returns x and B

Pred-OQ : {X : Set'} → LPred X → LPred (OQ X)
Pred-OQ pX (make-OQ i δ) L =
    partial δ (L i) returns x and (L ∈ pX x)

Pred-EQ : {X : Set'} → LPred X → LPred (EQ X)
Pred-EQ pX (make-EQ m r δ) L =
    -- there is some input
    ∃[ i ] (
      -- for which L and the hypothesis m differ
      ¬ (L i ≡ ⟦ m ⟧ i )
      -- and for which the next state of the learner satisfies L
      × partial δ (i , L i) returns x and (L ∈ pX x)
    )

-- Lift Pred to R+X, where R satisfies all predicates
Pred-Result : {X : Set'} → LPred X → LPred (R ⊎ X)
Pred-Result pX (inj₁ r) L = Lift ℓ ⊤
Pred-Result pX (inj₂ x) = pX x

Pred-LearnQuery : {X : Set'} → LPred X → LPred (LearnQuery X)
Pred-LearnQuery pX (lqOutput qu) = Pred-OQ pX qu
Pred-LearnQuery pX (lqEquiv qu) = Pred-EQ pX qu

open LanguagePred {{...}} public
instance
  lpred-learnquery : {X : Set'} → {{_ : LanguagePred X}} → LanguagePred (LearnQuery X)
  admits-language {{lpred-learnquery}} qu = Pred-LearnQuery admits-language qu

  lpred-R+X : {X : Set'} → {{_ : LanguagePred X}} → LanguagePred (R ⊎ X)
  admits-language {{lpred-R+X}} qu = Pred-Result admits-language qu

record lifted-OQ-coalgebra-on (C : Set') : Set (suc ℓ) where
  field
    c : C → OQ C
    p : LPred C
    -- c-preserves-p : ∀ (q : C) (L : I → O) → L ∈ p q → L ∈ Pred-OQ p (c q)
    c-preserves-p : ∀ (q : C) →   p q  ⊆  Pred-OQ p (c q)


-- 'p' for partial
Answer-OQp : Set (suc ℓ)
Answer-OQp = ∀ (X : Set') → OQ X ⇀ X

answer-OQp : M → Answer-OQp
answer-OQp m X (make-OQ input next) = next (⟦ m ⟧ input)

Answer-EQp : Set (suc ℓ)
Answer-EQp = ∀ (X : Set') → EQ X ⇀ R ⊎ X

Teacher : Set (suc ℓ)
Teacher = ∀ (m : M) (X : Set') {{_ : LanguagePred X}}
          -- ^- given a machine m and a set of states equipped with a predicate
          → (query : LearnQuery X)
          -- ^- given a query by the learner
          → (query ⊧ ⟦ m ⟧)
          -- ^- which admits m
          → Σ[ r+x ∈ R ⊎ X ]
          -- ^- then the teacher returns something in R+X
            r+x ⊧ ⟦ m ⟧
            -- ^- that again admits m

-- 't' for total
module _ (C : Set') (coalg : lifted-OQ-coalgebra-on C) where
  private
    module coalg = lifted-OQ-coalgebra-on coalg
    c = coalg.c

  -- a helper lemma
  answer-OQt-term : (L : I → O) → (term : OQ C) → L ∈ Pred-OQ coalg.p term → Is-just (OQ.next term (L (OQ.input term)))
  answer-OQt-term L (make-OQ i δ) L-in-pred with (δ (L i))
  answer-OQt-term L (make-OQ i δ) (lift ()) | nothing
  answer-OQt-term L (make-OQ i δ) delta | (just x) = just tt

  -- if a state admits a language L, then its successor is defined for the outputs of L
  answer-OQt : (L : I → O) → (q : C) → L ∈ coalg.p q → Is-just (OQ.next (c q) (L (OQ.input (c q))))
  answer-OQt L q L-in-q = answer-OQt-term L (c q) L-in-cq
    where
      L-in-cq : L ∈ Pred-OQ coalg.p (c q)
      L-in-cq = coalg.c-preserves-p q L-in-q

-- module Teacher-Implementation (decide-M : ∀ (m₁ m₂ : M) → (∀ i → ⟦ m₁ ⟧ i ≡ ⟦ m₂ ⟧ i) ⊎ (∃[ i ] ⟦ m₁ ⟧ i ≡ ⟦ m₂ ⟧ i)) where
--   teacher : Teacher
--   teacher m X q q⊧m = {!!}

-- codata LearnStream : Set ℓ where
--   lsEnd : R → LearnStream
--   lsQuery : X → LearnStream → LearnStream
