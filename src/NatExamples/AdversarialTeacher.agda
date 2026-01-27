{-# OPTIONS --safe #-}
open import Level

open import Data.Empty
open import Data.Nat as ℕ hiding (_⊔_)
open import Data.Nat.Properties as ℕ
open import Data.Nat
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
  constructor [_]
  field
    {low} : ℕ
    {high} : ℕ
    low≤high : low ≤′ high
  -- high : ℕ
  -- high = low + len

-- δ : Teacherδ AdversarialTeacher 
-- δ (bisect hyp ret next) t = do
--   yes low≤hyp ← low ≤′? hyp
--     where no _ → inj₂ (t , (next too-low))
--   yes hyp≤high ← hyp ≤′? high
--     where no _ → inj₂ (t , (next too-low))
--   ≤′-step low≤high-1  ← low≤high
--     where ≤′-reflexive refl → inj₁ ret
--   -- if len is 0, then we can't bisect anymore
--   let m , low+m≡hyp = m≤n⇒m+k≡n (≤′⇒≤ low≤hyp)
--   let k , hyp+k≡high = m≤n⇒m+k≡n (≤′⇒≤ hyp≤high)
--   case m ≤? k of λ
--     { (yes _) → -- k is bigger, go to [hyp,high]
--            {!inj₂ ([ 1 + hyp ,+ ] , next )!}
--     ; (no _) → {!!}
--     }
--   where
--     open AdversarialTeacher t
--     _>>=_ : ∀ {ℓ} {X : Set ℓ} → X → ∀ {ℓ'} {Y : Set ℓ'} → (X → Y) → Y
--     x >>= f = f x
