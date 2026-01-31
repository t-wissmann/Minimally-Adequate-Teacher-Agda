{-# OPTIONS --safe #-}

open import Data.Empty
open import Data.Unit
open import Data.Product
open import Data.Nat as ℕ hiding (_⊔_)
open import Data.Nat.Properties
open import Data.Nat.Logarithm
import Data.Nat.Properties as ℕ
open import Relation.Binary.PropositionalEquality.Core

open import NatLearning ℕ
open import NatLearnerCorrectness ℕ

open import Utils

module NatExamples.LogLearner where

-- A learner that guesses a secret k within 2 + 2 * log(k) steps.

bound : ℕ → ℕ
bound sec = 2 + 2 * ⌊log₂ sec ⌋

data LogLearner : Set where
  0≤ : LogLearner
  2^_< : (k : ℕ) → LogLearner
  [_,+2^_at_] : ℕ → ℕ → ℕ → LogLearner

-- instead of commenting on the semantics of above constructors,
-- we directly *define* the semantics:
_⊧_ : LogLearner → ℕ → Set
-- Case 1: the secret is greater or equal than 0 (we know nothing)
_⊧_ 0≤ sec = ⊤
-- Case 2: the secret is greater than 2 ^ k
_⊧_ 2^ k < sec = 2 ^ k < sec
-- Case 3: the secret is greater or equal b, but less than 2 ^ e steps away from b.
-- Here, we could also give a tighter bound, but this interval
-- is simpler and still achieves the logarithmic runtime.
-- For the run-time complexity, we also maintain the number of queries before.
_⊧_ [ b ,+2^ e at _ ] sec = b ≤ sec × sec < b + 2 ^ e

-- Initially, we only know that the secret is ≥ 0
q₀ : LogLearner
q₀ = 0≤

δ : LogLearner → F LogLearner 
δ 0≤ = bisect 1 1 λ
  { too-high → [ 0 ,+2^ 0 at 1 ] -- the secret must be 0, i.e. < 0 + 2^0
  ; too-low → 2^ 0 < -- the secret is greater than 1=2^0
  }
δ 2^ k < = bisect (2 ^ suc k) (2 ^ suc k) λ
  -- if 2 ^ (1 + k) is too high, then the secret is within
  --  [1 + 2 ^ k , 2 ^ (k + 1) - 1]
  { too-high → [ (2 ^ k) ,+2^ (2 ^ k) at k ]
  ; too-low → 2^ (suc k) <
  }
δ [ b ,+2^ zero at steps ] =
  -- the secret is greater/equal b but must be < b + 2^0.
  -- So it is necessarily b and the 'next' state does
  -- not matter, because it can't be reached anyway.
  bisect b b (λ _ → q₀)
δ [ b ,+2^ suc e at steps ] =
  -- divide the interval [ b , b + 2^(1+e) ) by two:
  bisect (b + 2 ^ e) (b + 2 ^ e) λ
  -- and in the next state, enter either the left
  -- or the right half
  { too-high → [ b ,+2^ e at steps ]
  ; too-low → [ b + 2 ^ e ,+2^ e at steps ]
  }

ticks : LogLearner → ℕ
ticks 0≤ = 0
ticks 2^ k < = k + 1
ticks [ b ,+2^ e at steps ] = steps + (steps ∸ e)

-- in-time : ∀ q sec → q ⊧ sec → ticks q < bound sec
-- in-time 0≤ sec tt = s≤s z≤n
-- in-time 2^ k < (suc sec) (s≤s 2^k≤n) = +-monoʳ-≤ 1 (begin
--   ticks (2^ k <)    ≡⟨⟩
--   k + 1             ≡⟨ +-comm k 1 ⟩
--   1 + k             ≤⟨ +-monoʳ-≤ 1 (2^⇒⌊log₂n⌋ k (sec) 2^k≤n ) ⟩
--   1 + ⌊log₂ sec ⌋ ≤⟨ +-monoʳ-≤ 1 (⌊log₂⌋-mono-≤ (m≤n+m sec 1)) ⟩
--   1 + ⌊log₂ suc sec ⌋ ≤⟨ +-monoʳ-≤ 1 (m≤n*m _ 2) ⟩
--   1 + 2 * ⌊log₂ suc sec ⌋
--   ∎)
--   where
--     open ≤-Reasoning
--     instance
--       sec-nonzero : NonZero sec
--       sec-nonzero = >m-nonZero (2^k≤m⇒0<m {k} {_} 2^k≤n)
-- 
-- in-time [ b ,+2^ 0 at steps ] sec (b≤sec , sec<b+2^e) = +-monoʳ-≤ 1 (begin
--   steps + (steps ∸ 0)  ≡⟨⟩
--   steps + steps  ≡⟨ 2*n≡n+n steps ⟨
--   2 * steps  ≤⟨ {!!} ⟩
--   1 + 2 * ⌊log₂ sec ⌋
--   ∎)
--   where open ≤-Reasoning
-- in-time [ b ,+2^ (suc e) at steps ] sec (b≤sec , sec<b+2^e) = +-monoʳ-≤ 1 (begin
--   ticks [ b ,+2^ (suc e) at steps ] ≡⟨⟩
--   steps + (steps ∸ (suc e))  ≤⟨ {!!} ⟩
--   1 + 2 * ⌊log₂ sec ⌋
--   ∎)
--   where open ≤-Reasoning

-- linearLearnCorrect : Learner-Correct δ q₀ (λ n → 1 + n)
-- linearLearnCorrect =
--   record
--   { ticks = LinearLearner.lower-bound
--   ; allows = P
--   ; q₀-correct = λ n → z≤n
--   ; ticks-below-bound = λ { (lower-bound b) n b≤n → s≤s b≤n }
--   ; preserve = λ
--     { {lower-bound b} b≤n too-high b>n → ⊥-elim (ℕ.<⇒≱ b>n b≤n)
--     ; {lower-bound b} b≤n too-low b<n → b<n , s≤s (ℕ.≤-reflexive refl)
--     }
--   }
