{-# OPTIONS --safe #-}
open import Level

open import Data.Empty
open import Data.Nat as ℕ hiding (_⊔_)
open import Data.Nat.Properties as ℕ
open import Data.Nat
open import Data.Nat.Logarithm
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
  -- in the half-open interval [low, high)
  constructor adv-teacher
  field
    {low} : ℕ
    {high} : ℕ
    low<high : low < high

-- create an adversarial teacher with
-- a lower bound 'low' and 'options' many possible numbers
adv-teacher-+ : ℕ → ℕ → AdversarialTeacher
adv-teacher-+ low options = adv-teacher {low} {1 + low + options} (s≤s (m≤m+n _ _))

δ₀ : AdversarialTeacher → ℕ → Maybe (WrongNat × Σ[ t ∈ AdversarialTeacher]  )
δ₀ st hyp = do
  yes low≤hyp ← low ≤? hyp
      where no _ → just (too-low , st) -- if hyp is below low, 

  yes hyp<high ← hyp <? high
      where no _ → just (too-high , st)

  -- from now on, we know that hyp is in the interval [low, high)
  let m , low+m≡hyp = m≤n⇒m+k≡n low≤hyp
  let k , 1+hyp+k≡high = m≤n⇒m+k≡n  hyp<high
  case ≤-<-connex m k of λ
    { (inj₁ m≤k) →
        do
        yes 0<k ← 0 <? k
            -- if k is 0, then m 0 and so
            -- low + 1 ≡ high and so the only consistent answer
            -- is accepting the hypothesis:
            where no k≡0 → nothing
        just (too-low , adv-teacher {1 + hyp} {high} (begin
          still-≡ (1 + hyp) ≡⟨ +-identityʳ _ ⟨
          still-≡ (1 + hyp + 0) ≤⟨ +-mono-≤-< (≤-reflexive refl ) 0<k ⟩
          1 + hyp + k ≡⟨ 1+hyp+k≡high ⟩
          high
          ∎))
    ; (inj₂ k<m) →
        just (too-high , adv-teacher {low} {hyp}
          (begin
          still-≡ low ≡⟨ +-identityʳ _ ⟨
          still-≡ (low + 0) ≤⟨ +-mono-≤-< (≤-reflexive refl) (m<n⇒0<n k<m) ⟩
          low + m ≡⟨ low+m≡hyp ⟩
          hyp
          ∎)
          )
    }
  where
    open AdversarialTeacher st
    _>>=_ : ∀ {ℓ} {X : Set ℓ} → X → ∀ {ℓ'} {Y : Set ℓ'} → (X → Y) → Y
    x >>= f = f x
    open ≤-Reasoning
    still-≡ = ℕ.suc -- a helper notation to prove < using ≤-Reasoning

δ-nat : Teacherδ AdversarialTeacher
δ-nat = mkTeacherδ δ₀

-- module Properties {ℓc : Level} (C : Set ℓc) (learner : Learnerδ C) where
--   open Game AdversarialTeacher C δ-nat learner
-- 
--   -- The adv-teacher-+ low len has the property that for every learner
--   -- there is always some number still possible after log(len) rounds
--   game-lower-bound : ∀ low len c →
--                        ∃[ sec ]
--                         low ≤ sec
--                         × sec ≤ low + len
--                         × still-possible (adv-teacher-+ low len , c) ⌊log₂ len ⌋ sec 
--   game-lower-bound low ℕ.zero c = low , ≤-reflexive refl , m≤m+n _ _ , tt
--   game-lower-bound low (ℕ.suc ℕ.zero) c = low , ≤-reflexive refl , m≤m+n _ _ , tt
--   game-lower-bound low (ℕ.suc (ℕ.suc len)) c =
--     {!!}

