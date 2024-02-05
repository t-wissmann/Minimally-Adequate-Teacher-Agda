{-# OPTIONS --safe  #-}
open import Level
open import Data.Empty
open import Data.Nat.Base using (ℕ)
open import Agda.Builtin.Unit
open import Agda.Builtin.Equality
-- open import Relation.Binary.Construct.Intersection using (_∩_)
open import Data.Product
open import Relation.Unary
open import Relation.Nullary
open import Data.Maybe.Relation.Unary.Any
open import Data.Maybe
open import Data.Sum


module Learning-Types {ℓ : Level} (I O M R : Set ℓ) (⟦_⟧ : M → (I → O)) where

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

-- We consider a set of predicates, indexed by all languages L : I → O.
LPred : (X : Set') → Set (suc ℓ)
LPred X = X → (L : I → O) → Set ℓ

-- To avoid writing effort, we use type classes and the ⊧ notation:
record HasLangPred (X : Set') : Set (suc ℓ) where
  field
    _⊧_ : LPred X
    -- ^- intuitively, q ⊧ L means that the state q in X admits
    --    a language L

-- For the predicate lifting for OQ, we use the following helper definition on
-- Maybe: Given a `predicate` on A, then we lift it to a predicate to 'Maybe A'
-- satisfied by 'just x' where 'x' satisfies the original predicate.
-- is-just-and : {p : Level} → (A → Set p) → Maybe A → Set p
-- is-just-and {p = p} predicate ma = maybe′ predicate (Lift p ⊥) ma
partial-returns-helper : {a : Level} {p : Level} {A : Set a} → (P : Pred A p) → Pred (Maybe A) (a ⊔ p)
partial-returns-helper {A = A} P = Any {A = A} P
syntax partial-returns-helper (λ x → B) ma = partial ma returns x and B

LPred-OQ : {X : Set'} → LPred X → LPred (OQ X)
LPred-OQ pX (make-OQ i δ) L =
    partial δ (L i) returns x and (L ∈ pX x)

LPred-EQ : {X : Set'} → LPred X → LPred (EQ X)
LPred-EQ pX (make-EQ m r δ) L =
    -- there is some input
    ∃[ i ] (
      -- for which L and the hypothesis m differ
      ¬ (L i ≡ ⟦ m ⟧ i )
      -- and for which the next state of the learner satisfies L
      × partial δ (i , L i) returns x and (L ∈ pX x)
    )

-- Lift LPred to R+X, where R satisfies all predicates
LPred-Result : {X : Set'} → LPred X → LPred (R ⊎ X)
LPred-Result pX (inj₁ r) L = Lift ℓ ⊤
LPred-Result pX (inj₂ x) = pX x

LPred-LearnQuery : {X : Set'} → LPred X → LPred (LearnQuery X)
LPred-LearnQuery pX (lqOutput qu) = LPred-OQ pX qu
LPred-LearnQuery pX (lqEquiv qu) = LPred-EQ pX qu

record lifted-OQ-coalgebra-on (C : Set') : Set (suc ℓ) where
  field
    c : C → OQ C
    p : LPred C
    c-preserves-p : ∀ (q : C) →   p q  ⊆  LPred-OQ p (c q)
    -- ^-- spelled out: ∀ (q : C) (L : I → O)
    --                        → L ∈ p q
    --                        → L ∈ LPred-OQ p (c q)

open HasLangPred {{...}} public
instance
  HasLangPred-OQ : {X : Set'} → {{_ : HasLangPred X}} → HasLangPred (OQ X)
  _⊧_ {{HasLangPred-OQ}} qu = LPred-OQ _⊧_ qu

  HasLangPred-EQ : {X : Set'} → {{_ : HasLangPred X}} → HasLangPred (EQ X)
  _⊧_ {{HasLangPred-EQ}} qu = LPred-EQ _⊧_ qu

  HasLangPred-learnquery : {X : Set'} → {{_ : HasLangPred X}} → HasLangPred (LearnQuery X)
  _⊧_ {{HasLangPred-learnquery}} qu = LPred-LearnQuery _⊧_ qu

  HasLangPred-R+X : {X : Set'} → {{_ : HasLangPred X}} → HasLangPred (R ⊎ X)
  _⊧_ {{HasLangPred-R+X}} qu = LPred-Result _⊧_ qu


-- 'p' for partial
Answer-OQp : Set (suc ℓ)
Answer-OQp = ∀ (X : Set') → OQ X ⇀ X

answer-OQp : M → Answer-OQp
answer-OQp m X (make-OQ input next) = next (⟦ m ⟧ input)

Answer-EQp : Set (suc ℓ)
Answer-EQp = ∀ (X : Set') → EQ X ⇀ R ⊎ X

Teacher : Set (suc ℓ)
Teacher = ∀ (m : M) (X : Set') {{_ : HasLangPred X}}
          -- ^- given a machine m and a set of states equipped with a predicate
          → (query : LearnQuery X)
          -- ^- given a query by the learner
          → (query ⊧ ⟦ m ⟧)
          -- ^- which admits m
          → Σ[ r+x ∈ R ⊎ X ]
          -- ^- then the teacher returns something in R+X
            r+x ⊧ ⟦ m ⟧
            -- ^- that again admits m


record Lifted-Coalgebra-on (C : Set') {{_ : HasLangPred C}} : Set (suc ℓ) where
  field
    -- a coalgebra structure:
    coalg : C → LearnQuery C
    -- preserving the language predicates:
    preserves-predicate : ∀ (q : C) →   _⊧_ q   ⊆   _⊧_ (coalg q)

record Learner-on (C : Set') {{_ : HasLangPred C}} : Set (suc ℓ) where
  -- a Learner on a set C of (algorithm) states with a language predicate
  -- consists of:
  field
    lifted-coalg : Lifted-Coalgebra-on C
    -- and an initial state
    initial : C
    -- admitting all languages:
    initial-admits-all : ∀ (L : I → O) → initial ⊧ L

  open Lifted-Coalgebra-on lifted-coalg public

