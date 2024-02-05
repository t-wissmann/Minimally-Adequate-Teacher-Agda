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


module Runner {ℓ : Level} (I O M R : Set ℓ) (⟦_⟧ : M → (I → O)) where

open import Learning-Types I O M R ⟦_⟧

private
  Set' = Set ℓ
  variable
    a b : Level
    A : Set a
    B : Set b

runLearnerStep : ∀ (m : M) (C : Set') {{_ : HasLangPred C }}
           → (c : Lifted-Coalgebra-on C)
           → (q : C)
           → Teacher
           → q ⊧ ⟦ m ⟧
           → Σ[ r ∈ R ⊎ C ]( r ⊧ ⟦ m ⟧ )
runLearnerStep m C c q teacher q⊧m = teacher m C (coalg q) (preserves-predicate q q⊧m)
  where open Lifted-Coalgebra-on c

record repeat-until (A : Set a) (B : Set b) : Set (a ⊔ b) where
  -- we have a non-empty, possiblity infinite sequence from A
  -- until something of type B shows up.
  coinductive
  field
    head : A
    next : B ⊎ repeat-until A B

runLearnerStream : ∀ (m : M) (C : Set') {{_ : HasLangPred C }}
           → (c : Lifted-Coalgebra-on C)
           → (q : C)
           → Teacher
           → q ⊧ ⟦ m ⟧
           → repeat-until (Σ[ x ∈ C ](x ⊧ ⟦ m ⟧)) R
repeat-until.head (runLearnerStream m C c q teacher q⊧m) = q , q⊧m
repeat-until.next (runLearnerStream m C c q teacher q⊧m) with (runLearnerStep m C c q teacher q⊧m)
... | (inj₁ r , _) = inj₁ r
... | (inj₂ q' , q'⊧m) = inj₂ (runLearnerStream m C c q' teacher q'⊧m)

-- Given a machine m, a learner, and the teacher, the learning game
-- produces a stream of learner states:
runLearner : ∀ (m : M) (C : Set') {{_ : HasLangPred C }}
           → Learner-on C
           → Teacher
           → repeat-until (Σ[ x ∈ C ](x ⊧ ⟦ m ⟧)) R
runLearner m C learner teacher =
  runLearnerStream m C learner.lifted-coalg learner.initial teacher (learner.initial-admits-all ⟦ m ⟧)
  where
    module learner = Learner-on learner
