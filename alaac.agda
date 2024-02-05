{-# OPTIONS --safe --guardedness #-}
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


answer-OQ-total-total : (L : I → O) → {C : Set'} → {{_ : HasLangPred C}} → (term : OQ C) → (term ⊧ L) → Σ[ q ∈ C ](q ⊧ L)
answer-OQ-total-total L {C} (make-OQ i δ) δi⊧L with (δ (L i))
answer-OQ-total-total L {C} (make-OQ i δ) (Any.just q⊧L) | (just q) = q , q⊧L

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


-- module Teacher-Implementation (decide-M : ∀ (m₁ m₂ : M) → (∀ i → ⟦ m₁ ⟧ i ≡ ⟦ m₂ ⟧ i) ⊎ (∃[ i ] ⟦ m₁ ⟧ i ≡ ⟦ m₂ ⟧ i)) where
--   teacher : Teacher
--   teacher m X q q⊧m = {!!}

runLearnerStep : ∀ (m : M) (C : Set') {{_ : HasLangPred C }}
           → (c : Lifted-Coalgebra-on C)
           → (q : C)
           → Teacher
           → q ⊧ ⟦ m ⟧
           → Σ[ r ∈ R ⊎ C ]( r ⊧ ⟦ m ⟧ )
runLearnerStep m C c q teacher q⊧m = teacher m C (coalg q) (preserves-predicate q q⊧m)
  where open Lifted-Coalgebra-on c

record repeat-until {p} (A : Set a) (pred : A → Set p) (B : Set b) : Set (a ⊔ b ⊔ p) where
  -- we have a non-empty, possiblity infinite sequence from A
  -- which all satisfy the given predicate
  -- until something of type B shows up.
  coinductive
  field
    head : A
    sat-pred : pred head
    next : B ⊎ repeat-until A pred B

runLearnerStream : ∀ (m : M) (C : Set') {{_ : HasLangPred C }}
           → (c : Lifted-Coalgebra-on C)
           → (q : C)
           → Teacher
           → q ⊧ ⟦ m ⟧
           → repeat-until C (λ c → c ⊧ ⟦ m ⟧) R
repeat-until.head (runLearnerStream m C c q teacher q⊧m) = q
repeat-until.sat-pred (runLearnerStream m C c q teacher q⊧m) = q⊧m
repeat-until.next (runLearnerStream m C c q teacher q⊧m) with (runLearnerStep m C c q teacher q⊧m)
... | (inj₁ r , _) = inj₁ r
... | (inj₂ q' , q'⊧m) = inj₂ (runLearnerStream m C c q' teacher q'⊧m)

-- where open Lifted-Coalgebra-on c
runLearner : ∀ (m : M) (C : Set') {{_ : HasLangPred C }}
           → Learner-on C
           → Teacher
           → repeat-until C (λ c → c ⊧ ⟦ m ⟧) R
runLearner m C learner teacher =
  runLearnerStream m C learner.lifted-coalg learner.initial teacher (learner.initial-admits-all ⟦ m ⟧)
  where
    module learner = Learner-on learner
