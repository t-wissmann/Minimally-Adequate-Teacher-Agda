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

record AdversarialTeacher (bound : ℕ) : Set where
  -- the adversarial teacher that has some number
  -- in the interval [low .. low + len + 1]
  constructor adv-teacher
  field
    low : ℕ
    len : ℕ
    len≤bound : bound ≤ len
  high = 1 + low + len

-- create an adversarial teacher with
-- a lower bound 'low' and 'options' many possible numbers
-- adv-teacher-+ : ℕ → ℕ → AdversarialTeacher
-- adv-teacher-+ low options = adv-teacher {low} {1 + low + options} (s≤s (m≤m+n _ _))

_+?≡_ : ∀ n m → (∃[ k ] n + k ≡ m) ⊎ m < n
_+?≡_ n m with (n ≤? m)
... | yes n≤m = inj₁ (m≤n⇒m+k≡n n≤m)
... | no n≰m = inj₂ (≰⇒> n≰m)

-- having n options on the left and m options
-- on the right, the an inhabitant of Go-Bigger n m
-- shows the side on which there are more options:
data Go-Bigger : ℕ → ℕ → Set where
  go-left : ∀ {m} {k} → (m>k : m > k) → Go-Bigger m k
  go-right : ∀ {m} {k} → (m<k : m < k) → Go-Bigger m k
  go-either : ∀ {m} → Go-Bigger (1 + m) (1 + m)
  go-nowhere : Go-Bigger 0 0

bisect-cases : ∀ n m → Go-Bigger n m
bisect-cases n m with (<-cmp n m)
bisect-cases n m | tri< n<m _ _ = go-right n<m
bisect-cases n m | tri> _ _ n>m = go-left n>m
bisect-cases ℕ.zero _ | tri≈ _ refl _ = go-nowhere
bisect-cases (ℕ.suc n) _ | tri≈ _ refl _ = go-either

-- The adjunction:
⌊_/2⌋-adj : ∀ {b} {m} → b ≤ m + m → ⌊ b /2⌋ ≤ m
⌊_/2⌋-adj {b} {m} b≤m = begin
  ⌊ b /2⌋ ≤⟨ ⌊n/2⌋-mono b≤m ⟩
  ⌊ m + m /2⌋ ≡⟨ n≡⌊n+n/2⌋ m ⟨
  m
  ∎
  where open ≤-Reasoning

δ₀ : ∀ {b} → AdversarialTeacher b → ℕ → Maybe (WrongNat × (AdversarialTeacher ⌊ b /2⌋))
δ₀ (adv-teacher low len b≤l) hyp with (low +?≡ hyp)
... | inj₂ hyp<low = just (too-low , (adv-teacher low len (≤-trans (⌊n/2⌋≤n _) b≤l)))
... | inj₁ (m , refl) with (m +?≡ len)
...   | inj₂ len<m = just (too-high , (adv-teacher low len (≤-trans (⌊n/2⌋≤n _) b≤l)))
...   | inj₁ (k , refl) with bisect-cases m k
...     | go-nowhere = nothing
...     | go-left m>k =
           just
             (too-high
             , adv-teacher low m ⌊ ≤-trans b≤l (+-monoʳ-≤ m (<⇒≤ m>k)) /2⌋-adj)
...     | go-either =
           just
             (too-high
             , adv-teacher low m ⌊ b≤l /2⌋-adj)
...     | go-right m<k = just (too-low
             , adv-teacher ((1 + m) + low) k ⌊ ≤-trans b≤l (+-monoˡ-≤ k (<⇒≤ m<k)) /2⌋-adj)
  -- case ≤-<-connex m k of λ
  -- { (inj₂ k<m) → just (too-high , adv-teacher low {!!} {!!})
  -- ; (inj₁ m≤k) → {!!}
  -- }
  -- = do
  -- yes low≤hyp ← low ≤? hyp
  --     where no _ → just (too-low , st) -- if hyp is below low, 

  -- yes hyp≤low+len ← hyp ≤? (low + len)
  --     where no _ → just (too-high , st)

  -- {!!}
  -- from now on, we know that hyp is in the interval [low, high)
  -- let m , low+m≡hyp = m≤n⇒m+k≡n low≤hyp
  -- let k , 1+hyp+k≡high = m≤n⇒m+k≡n hyp<high
  -- case ≤-<-connex m k of λ
  --   { (inj₁ m≤k) →
  --       do
  --       yes 0<k ← 0 <? k
  --           -- if k is 0, then m 0 and so
  --           -- low + 1 ≡ high and so the only consistent answer
  --           -- is accepting the hypothesis:
  --           where no k≡0 → nothing
  --       just (too-low , {!!}
  --         -- adv-teacher {1 + hyp} {high} (begin
  --         -- still-≡ (1 + hyp) ≡⟨ +-identityʳ _ ⟨
  --         -- still-≡ (1 + hyp + 0) ≤⟨ +-mono-≤-< (≤-reflexive refl ) 0<k ⟩
  --         -- 1 + hyp + k ≡⟨ 1+hyp+k≡high ⟩
  --         -- high
  --         -- ∎
  --         )
  --   ; (inj₂ k<m) →
  --       just (too-high , {!!}
  --         -- adv-teacher {low} {hyp}
  --         -- (begin
  --         -- still-≡ low ≡⟨ +-identityʳ _ ⟨
  --         -- still-≡ (low + 0) ≤⟨ +-mono-≤-< (≤-reflexive refl) (m<n⇒0<n k<m) ⟩
  --         -- low + m ≡⟨ low+m≡hyp ⟩
  --         -- hyp
  --         -- ∎)
  --         )
  --   }
  -- where
  --   open AdversarialTeacher st
  --   _>>=_ : ∀ {ℓ} {X : Set ℓ} → X → ∀ {ℓ'} {Y : Set ℓ'} → (X → Y) → Y
  --   x >>= f = f x
  --   open ≤-Reasoning
  --   still-≡ = ℕ.suc -- a helper notation to prove < using ≤-Reasoning

-- δ-nat : ∀ {b} → Teacherδ (AdversarialTeacher b)
-- δ-nat {b} = mkTeacherδ (δ₀ {b})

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

