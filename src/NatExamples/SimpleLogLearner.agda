{-# OPTIONS --safe #-}

open import Data.Empty
open import Data.Unit
open import Data.Product
open import Data.Nat as ℕ hiding (_⊔_)
open import Data.Nat.Properties
open import Data.Nat.Logarithm
import Data.Nat.Properties as ℕ
open import Relation.Binary.PropositionalEquality.Core

open import NatLearning
open import Learner-Correctness ℕ F NatLearning-Semantics

open import Utils

module NatExamples.SimpleLogLearner where

-- A learner that guesses a secret k within 2 + 2 * log(k) steps.

bound : ℕ → ℕ
bound sec = 3 + ⌊log₂ sec ⌋ + ⌊log₂ sec ⌋

data SimpleLogLearner : Set where
  [_,∞] : (n : ℕ) → SimpleLogLearner
  [_,_] : (n : ℕ) → (m : ℕ)  → SimpleLogLearner

-- instead of commenting on the semantics of above constructors,
-- we directly *define* the semantics:
_⊧_ : SimpleLogLearner → ℕ → Set
-- Case 1: the secret is greater or equal than 0 (we know nothing)
_⊧_ [ n ,∞] secret = n ≤ secret
_⊧_ [ n , m ] secret = n ≤ secret × secret ≤ m

-- -- Initially, we only know that the secret is ≥ 0
q₀ : SimpleLogLearner
q₀ = [ 0 ,∞]

mid : ℕ → ℕ → ℕ
mid n m = ⌊ n + m /2⌋

δ : SimpleLogLearner → F ℕ SimpleLogLearner 
δ [ n ,∞] = guess (1 + 2 * n) (1 + 2 * n) (λ
  { too-low → [ (2 * (suc n)) ,∞]
  ; too-high → [ n , (2 * n) ]
  })
δ [ n , m ] = guess (mid n m) (mid n m) λ
  { too-low → [ suc (mid n m) , m ]
  ; too-high → [ n , pred (mid n m) ]
  }

-- ticks : LogLearner → ℕ
-- ticks 0≤ = 0
-- ticks 2^ k < = 1 + k
-- ticks [ b ,+2^ e , _ ] = 2 + ⌊log₂ b ⌋ + (⌊log₂ b ⌋ ∸ e)
-- 
-- in-time : ∀ q sec → q ⊧ sec → ticks q < bound sec
-- in-time 0≤ sec tt = s≤s z≤n
-- in-time 2^ k < (suc sec) (s≤s 2^k≤n) = (begin -- +-monoʳ-≤ 1 
--   1 + ticks (2^ k <)    ≡⟨⟩
--   2 + k             ≤⟨ +-monoʳ-≤ 2 (2^⇒⌊log₂n⌋ k (sec) 2^k≤n ) ⟩
--   2 + ⌊log₂ sec ⌋ ≤⟨ +-monoʳ-≤ 2 (⌊log₂⌋-mono-≤ (m≤n+m sec 1)) ⟩
--   2 + ⌊log₂ suc sec ⌋ ≤⟨ +-monoʳ-≤ 2 (m≤n+m _ (1 + ⌊log₂ suc sec ⌋)) ⟩
--   3 + ⌊log₂ suc sec ⌋ + ⌊log₂ suc sec ⌋
--   ∎)
--   where
--     open ≤-Reasoning
--     instance
--       sec-nonzero : NonZero sec
--       sec-nonzero = >m-nonZero (2^k≤m⇒0<m {k} {_} 2^k≤n)
-- 
-- in-time [ b ,+2^ e , _ ] sec (b≤sec , sec<b+2^e) = +-monoʳ-≤ 3 (begin
--   ⌊log₂ b ⌋ + (⌊log₂ b ⌋ ∸ e)  ≤⟨ +-monoʳ-≤ ⌊log₂ b ⌋ (m∸n≤m _ e) ⟩
--   ⌊log₂ b ⌋ + ⌊log₂ b ⌋  ≤⟨ +-mono-≤ (⌊log₂⌋-mono-≤ b≤sec) (⌊log₂⌋-mono-≤ b≤sec) ⟩
--   ⌊log₂ sec ⌋ + ⌊log₂ sec ⌋
--   ∎)
--   where open ≤-Reasoning
-- 
-- δ-preserves-⊧ : ∀ {q} {sec} → q ⊧ sec → ⟦F δ q ⟧ ⊧F∀ λ {(_∈resp , q') → sec ∈resp → q' ⊧ sec × ticks q < ticks q'}
-- δ-preserves-⊧ {0≤} {sec} 0≤sec = λ
--   { too-high sec<1 → (z≤n , sec<1) , s≤s z≤n
--   ; too-low 1<sec → 1<sec , s≤s z≤n
--   }
-- δ-preserves-⊧ {2^ k <} {sec} 2^k<sec = λ
--   { too-high sec<2^suc[k] →
--              (<⇒≤ 2^k<sec , subst (sec <_) (2*n≡n+n (2 ^ k)) sec<2^suc[k])
--              , s≤s (s≤s (begin
--                k ≡⟨ ⌊log₂[2^n]⌋≡n k ⟨
--                ⌊log₂ 2 ^ k ⌋ ≤⟨ m≤m+n ⌊log₂ 2 ^ k ⌋ _ ⟩
--                ⌊log₂ 2 ^ k ⌋ + (⌊log₂ 2 ^ k ⌋ ∸ k)
--                ∎))
--   ; too-low 2^suc[k]<sec → 2^suc[k]<sec , s≤s (s≤s ≤-refl)
--   }
--   where open ≤-Reasoning
-- 
-- δ-preserves-⊧ {[ b ,+2^ zero , x ]} {sec} (b≤sec , sec<b+1) =
--   let
--     b≡sec : b ≡ sec
--     b≡sec = ≤-antisym b≤sec (≤-pred (subst (_<_ sec) (+-comm b 1) sec<b+1))
--   in
--   λ
--   { too-high b>sec → ⊥-elim (<⇒≢ b>sec (sym b≡sec))
--   ; too-low b<sec → ⊥-elim (<⇒≢ b<sec b≡sec)
--   }
-- δ-preserves-⊧ {[ b ,+2^ suc e , ineq-1+e≤⌊log₂b⌋ ]} {sec} (b≤sec , sec<2^suc[e]) =
--   let
--     tick-decreases = begin
--       suc (2 + ⌊log₂ b ⌋ + (⌊log₂ b ⌋ ∸ suc e)) ≡⟨⟩
--       (3 + ⌊log₂ b ⌋ + (⌊log₂ b ⌋ ∸ suc e)) ≡⟨ cong (2 +_) (+-suc _ _) ⟨
--       (2 + ⌊log₂ b ⌋ + suc (⌊log₂ b ⌋ ∸ suc e)) ≤⟨ +-monoʳ-≤ (2 + ⌊log₂ b ⌋) (∸-monoʳ-< (≤-reflexive refl) ineq-1+e≤⌊log₂b⌋) ⟩
--       -- ^--- this is the only argument in the entire file where we use the inequality ineq-1+e≤⌊log₂b⌋
--       2 + ⌊log₂ b ⌋ + (⌊log₂ b ⌋ ∸ e)
--       ∎
--   in
--   λ
--   { too-high sec<b+2^e → (b≤sec , sec<b+2^e)
--     , tick-decreases
--   ; too-low b+2^e<sec → (<⇒≤ b+2^e<sec , (begin
--         suc sec ≤⟨ sec<2^suc[e] ⟩
--         b + 2 ^ (1 + e)  ≡⟨ cong (b +_) (2*n≡n+n (2 ^ e)) ⟩
--         b + (2 ^ e + 2 ^ e) ≡⟨ +-assoc b _ _ ⟨
--         (b + 2 ^ e) + 2 ^ e
--         ∎)
--     ) , (begin
--       suc (2 + ⌊log₂ b ⌋ + (⌊log₂ b ⌋ ∸ suc e)) ≤⟨ tick-decreases ⟩
--       2 + ⌊log₂ b ⌋ + (⌊log₂ b ⌋ ∸ e) ≤⟨ +-monoʳ-≤ 2 (+-mono-≤ (⌊log₂⌋-mono-≤ (m≤m+n b _)) (∸-monoˡ-≤ e (⌊log₂⌋-mono-≤ (m≤m+n b _)))) ⟩
--       2 + ⌊log₂ b + 2 ^ e ⌋ + (⌊log₂ b + 2 ^ e ⌋ ∸ e)
--       ∎)
--   }
--   where open ≤-Reasoning
-- 
-- logLearnCorrect : Learner-Correct δ q₀ bound
-- logLearnCorrect = record
--   { ticks = ticks
--   ; allows = _⊧_
--   ; q₀-correct = λ sec → tt
--   ; ticks-below-bound = in-time
--   ; preserve = δ-preserves-⊧
--   }
