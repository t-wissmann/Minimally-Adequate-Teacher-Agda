{-# OPTIONS --safe #-}

open import Data.Empty
open import Data.Product
open import Data.Nat as ℕ hiding (_⊔_)
import Data.Nat.Properties as ℕ
open import Relation.Binary.PropositionalEquality.Core

open import NatLearnNew ℕ

module NatExamples.LinearLearner where

record LinearLearner : Set where
  constructor lower-bound
  field
    lower-bound : ℕ

-- the state means that the learner knows that the
-- hidden number is greater or equal 'lower-bound'
P : LinearLearner → ℕ → Set
P (lower-bound b) = b ≤_

δ : LinearLearner → F LinearLearner 
δ (lower-bound b) =
  bisect b b λ
  { too-high → lower-bound b -- contradiction! so anything is OK
  ; too-low → lower-bound (ℕ.suc b) -- increase lower bound by 1
  }

q₀ : LinearLearner
q₀ = lower-bound 0

linearLearnCorrect : Learner-Correct δ q₀ (λ n → 1 + n)
linearLearnCorrect =
  record
  { ticks = LinearLearner.lower-bound
  ; allows = P
  ; q₀-correct = λ n → z≤n
  ; ticks-below-bound = λ { (lower-bound b) n b≤n → s≤s b≤n }
  ; preserve = λ
    { (lower-bound b) n b≤n too-high n<b → ⊥-elim (ℕ.<⇒≱ n<b b≤n)
    ; (lower-bound b) n b≤n too-low b<n → b<n , s≤s (ℕ.≤-reflexive refl)
    }
  }
