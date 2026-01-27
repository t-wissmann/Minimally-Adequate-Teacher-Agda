{-# OPTIONS --safe #-}
open import Level

open import Data.Empty
open import Data.Nat as ℕ hiding (_⊔_)
open import Data.Nat.Properties as ℕ
open import Data.Nat
open import Data.Maybe using (Maybe; just; nothing)
open import Data.Product as Σ
open import Data.Sum as ⊎
open import Data.Unit
open import Function.Base
open import Relation.Binary.PropositionalEquality
open import Relation.Binary.Definitions
open import Relation.Nullary
open import Utils

module NatExamples.AdversarialTeacher {ℓr : Level} (R : Set ℓr) where
open import NatLearning R

record AdversarialTeacher : Set where
  -- the adversarial teacher that has some number
  -- between low and high (= low + len) (inclusive)
  constructor adv-teacher
  field
    {low} : ℕ
    {high} : ℕ
    low≤high : low ≤ high
  -- high : ℕ
  -- high = low + len

--δ : AdversarialTeacher → ℕ → Maybe (WrongNat × AdversarialTeacher)
--δ st hyp = do
--  yes low≤hyp ← low ≤? hyp
--    -- if hyp is below low, 
--    where no _ → just (too-low , st)
--  yes hyp≤high ← hyp ≤? high
--    where no _ → just (too-low , st)
--  -- from now on, we know that hyp is in the interval [low, high]
--  no low≠high ← low ℕ.≟ high
--    -- if low=high and if hyp is in [low, high],
--    -- then the hypothesis is correct
--    where yes low≡high → nothing
--  let m , low+m≡hyp = m≤n⇒m+k≡n low≤hyp
--  let k , hyp+k≡high = m≤n⇒m+k≡n  hyp≤high
--  just (case <-cmp m k of λ
--    { (tri< m<k _ _) →
--         too-low , adv-teacher (begin
--         1 + hyp ≤⟨ +-mono-≤ (s≤s z≤n) ((≤-reflexive refl)) ⟩
--         (1 + m) + hyp ≤⟨ +-mono-≤ m<k (≤-reflexive refl) ⟩
--         k + hyp ≡⟨ +-comm k hyp ⟩
--         hyp + k ≡⟨ hyp+k≡high ⟩
--         high
--         ∎)
--    ; (tri≈ _ m≡k _) → {!!}
--    ; (tri> _ _ k<m) →
--         too-high , adv-teacher (begin
--         low ≤⟨ {!!} ⟩
--         hyp ∸ 1
--         ∎)
--    })
--  where
--    open AdversarialTeacher st
--    _>>=_ : ∀ {ℓ} {X : Set ℓ} → X → ∀ {ℓ'} {Y : Set ℓ'} → (X → Y) → Y
--    x >>= f = f x
--    open ≤-Reasoning
