open import Level
open import Data.Empty
-- open import Relation.Binary.Construct.Intersection using (_∩_)
open import Data.Product
open import Relation.Unary
open import Data.Maybe
open import Data.Sum


module alaac {ℓ : Level} (I O M R : Set ℓ) (⟦_⟧ : M → (I → O)) where

private
  Set' = Set ℓ
  variable
    a b c : Level
    A : Set a
    B : Set b
    C : Set c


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

-- We don't call it 'Pred' because actually, we have an indexed predicate.
LPred : (X : Set') → Set (suc ℓ)
LPred X = ∀ (x : X) → (L : I → O) → Set ℓ


maybe-prop : {p : Level} → (A → Set p) → Maybe A → Set p
maybe-prop {p = p} f ma = maybe f (Lift p ⊥) ma

syntax maybe-prop (λ x → B) ma = partial ma returns x and B

Pred-OQ : {X : Set'} → LPred X → LPred (OQ X)
Pred-OQ pX = λ { (make-OQ i δ) L →
    partial δ (L i) returns x and (L ∈ pX x)
  }

Answer-OQ : Set (suc ℓ)
Answer-OQ = ∀ (X : Set') → OQ X ⇀ X

answer-OQ : M → Answer-OQ
answer-OQ m X (make-OQ input next) = next (⟦ m ⟧ input)

Answer-EQ : Set (suc ℓ)
Answer-EQ = ∀ (X : Set') → EQ X ⇀ R ⊎ X

Teacher : Set (suc ℓ)
Teacher = ∀ (X : Set') → LearnQuery X → R ⊎ X
