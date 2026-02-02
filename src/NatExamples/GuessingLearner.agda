{-# OPTIONS --safe #-}
import Level as L
open import Level using (Level)

open import Data.Empty
open import Data.Nat as ℕ hiding (_⊔_)
open import Data.Nat.Properties as ℕ
open import Data.Nat
open import Data.Nat.Logarithm
open import Data.Maybe using (Maybe; just; nothing)
import Data.Maybe as Maybe
open import Data.Product as Σ
open import Data.Sum as ⊎
open import Data.Unit
open import Function.Base
open import Relation.Binary.PropositionalEquality
open import Relation.Binary.Definitions
open import Relation.Unary
open import Relation.Nullary
open import Utils

module NatExamples.GuessingLearner {ℓr : Level} (R : Set ℓr) (ret : ℕ → R) where
open import NatLearning
open import Game-Definitions ℕ F
open TeacherNaturality F-map


learner : Learnerδ R ℕ
learner n = guess n (ret n) λ _ → n

module StatelessTeacher (teacher : Teacherδ ⊤) where
    -- open Game teacher learner
    -- Theorem: if there is a single query for which
    -- the teacher answers something different than 'too-low',
    -- then there is a learner that immediately guesses
    -- the secret right away.

