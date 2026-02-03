{-# OPTIONS --safe #-}
open import Level hiding (suc)
import Level as L

open import Data.Empty
open import Data.Nat as ℕ hiding (_⊔_)
open import Data.Nat.Properties as ℕ
open import Data.Nat
open import Data.Nat.Logarithm
open import Data.Maybe using (Maybe; just; nothing; map)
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


learnerδ : Learnerδ R (Lift ℓr ℕ)
learnerδ (lift n) = guess n (ret n) λ
  { too-high → lift (pred n)
  ; too-low → lift (suc n)
  }

lucky-first-guess : ℕ → Learner ℓr
lucky-first-guess init = record
  { C = Lift ℓr ℕ
  ; R = R
  ; learner-on = record
    { q₀ = lift init
    ; δ = learnerδ
    }
  }


-- A set X is (at most) singleton, if all its elements are equal
IsSingleton : ∀ {ℓ} (X : Set ℓ) → Set ℓ
IsSingleton X = ∀ (x x' : X) → x ≡ x'

module StatelessTeacher {ℓt} (teacher : NatTeacher ℓt) (singleton : IsSingleton (NatTeacher.T teacher)) where
    -- open Game teacher learner
    module teacher = NatTeacher teacher
    open Game NatLearning-Semantics (mkTeacherδ teacher.δ) learnerδ

    -- If the teacher answers 'nothing', the learner wins:
    case-nothing : (n : ℕ) (st : teacher.T) → teacher.δ st n ≡ nothing
          → (learner (st , lift n) guesses n within 2 rounds)
    case-nothing n st eq rewrite eq = tt


    -- Some special cases where the teacher
    -- gives contradictory answers:
    -- The number 0 can't be too high:
    case-zero-too-high : (st : teacher.T)
                         → ∃[ st' ] teacher.δ st 0 ≡ just (too-high , st')
                         → learner (st , lift 0) guesses 0 within 2 rounds
    case-zero-too-high st (st' , eq) rewrite eq =
      λ 1≤0 → case 1≤0 of λ ()

    -- If there is a number that is too high and its predecessor is too low,
    -- then this is a contradiction, so the learner wins:
    case-<> : (n : ℕ) (st : teacher.T)
            → ∃[ st' ] ∃[ st'' ] teacher.δ st (suc n) ≡ just (too-high , st')
                             × teacher.δ st' n ≡ just (too-low , st'')
            → learner (st , lift (suc n)) guesses (suc n) within 2 rounds
    case-<> n st (st' , st'' , eq1 , eq2) rewrite eq1 rewrite eq2 =
        λ { (s≤s 1+n≤n) _ → <-irrefl refl 1+n≤n }
        -- for 0 instead of suc n, the proof is:
        --  1≤suc[n] → λ suc[n]≤0 → case suc[n]≤0 of λ ()

    case-too-high : (n : ℕ) (st : teacher.T) → (∃[ st' ] teacher.δ st n ≡ just (too-high , st'))
          → ∃[ m ] (learner (st , lift m) guesses m within 2 rounds)
    case-too-high ℕ.zero st (st' , eq) = 0 , case-zero-too-high st (st' , eq)
    case-too-high (suc n) st (st' , eq) with (teacher.δ st' n) in eq'
    ... | nothing rewrite (singleton st st') = n , case-nothing n st' eq'
    ... | just (too-high , st'') rewrite (singleton st st') = case-too-high n st' (st'' , eq')
    ... | just (too-low , st'') = suc n , case-<> n st (st' , st'' , eq , eq')

    thm-in-module : ∃[ query ] Maybe.map proj₁ (teacher.δ teacher.st₀ query) ≢ just too-low
          → ∃[ learner ] (∃[ secret ] learner learns secret from teacher within 2 rounds)
    thm-in-module (n , δ[n]≢too-low) with (teacher.δ teacher.st₀ n) in eq
    ... | just (too-low , _) = ⊥-elim (δ[n]≢too-low refl)
    ... | nothing = lucky-first-guess n , n , (case-nothing n teacher.st₀ eq)
    ... | just (too-high , st') =
        let
          m , learner-guesses-m = case-too-high n teacher.st₀ (st' , eq)
        in
        lucky-first-guess m , m , learner-guesses-m


-- for every teacher:
module _ {ℓt} (teacher : NatTeacher ℓt) where
  -- Theorem: if there is a single query for which
  -- the teacher answers something different than 'too-low',
  -- then there is a learner that immediately guesses
  -- the secret right away.
  module teacher = NatTeacher teacher
  stateless-teacher-loses-within-2-rounds :
    IsSingleton (NatTeacher.T teacher)
    → ∃[ query ] Maybe.map proj₁ (teacher.δ teacher.st₀ query) ≢ just too-low
    → ∃[ learner ] (∃[ secret ] learner learns secret from teacher within 2 rounds)
  stateless-teacher-loses-within-2-rounds singl query = StatelessTeacher.thm-in-module teacher singl query

