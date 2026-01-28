{-# OPTIONS --safe #-}
open import Level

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
open import Relation.Nullary
open import Utils

module NatExamples.AdversarialTeacher {ℓr : Level} (R : Set ℓr) where
open import NatLearning R

record Interval : Set where
  constructor [_,+_]
  field
    low : ℕ
    len : ℕ

_⊧_ : Interval → ℕ → Set
[ low ,+ len ] ⊧ k = low ≤ k × k ≤ low + len

_≤len_ : ℕ → Interval → Set
b ≤len [ _ ,+ len ] = b ≤ len 

record AdvTeacher (counter : ℕ) : Set where
  -- the adversarial teacher that has some number
  -- in the interval [low .. low + len + 1]
  constructor adv-teacher
  field
    interval : Interval
  open Interval interval public
  field
    counter≤log : counter ≤ ⌊log₂ len ⌋ 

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


δ-intval : ∀ {b} → (iv : Interval) → b ≤len iv → ℕ → Maybe (WrongNat × Σ[ iv' ∈ Interval ] ⌊ b /2⌋ ≤len iv')
δ-intval [ low ,+ len ] b≤l hyp with (low +?≡ hyp)
... | inj₂ hyp<low = just (too-low , [ low ,+ len ] , (≤-trans (⌊n/2⌋≤n _) b≤l))
... | inj₁ (m , refl) with (m +?≡ len)
...   | inj₂ len<m = just (too-high , [ low ,+ len ] , (≤-trans (⌊n/2⌋≤n _) b≤l))
...   | inj₁ (k , refl) with bisect-cases m k
...     | go-nowhere = nothing
...     | go-left m>k =
           just
             (too-high
             , [ low ,+ m ]
             , ⌊ ≤-trans b≤l (+-monoʳ-≤ m (<⇒≤ m>k)) /2⌋-adj)
...     | go-either =
           just
             (too-high
             , [ low ,+ m ]
             , ⌊ b≤l /2⌋-adj)
...     | go-right m<k = just (too-low
             , [ (1 + m) + low ,+ k ]
             , ⌊ ≤-trans b≤l (+-monoˡ-≤ k (<⇒≤ m<k)) /2⌋-adj)

module δ {cnt} (t : AdvTeacher (ℕ.suc cnt)) (hyp : ℕ) where
  open AdvTeacher t
  δ : Maybe (WrongNat × AdvTeacher cnt)
  δ  =
    case δ-intval {2 ^ (1 + cnt)} interval 2^cnt≤intval hyp of λ
    { nothing → nothing
    ; (just (wn , intval , b/2≤len)) →
            just (wn , adv-teacher intval (begin
            cnt                          ≡⟨ ⌊log₂[2^n]⌋≡n cnt ⟨
            ⌊log₂ 2 ^ cnt  ⌋                  ≡⟨ cong ⌊log₂_⌋ (n≡⌊n+n/2⌋ (2 ^ cnt)) ⟩
            ⌊log₂ ⌊ 2 ^ cnt + 2 ^ cnt /2⌋ ⌋ ≡⟨ cong (λ - → ⌊log₂ ⌊ 2 ^ cnt + - /2⌋ ⌋) (+-identityʳ _)  ⟨
            ⌊log₂ ⌊ 2 ^ cnt + (2 ^ cnt + ℕ.zero) /2⌋ ⌋ ≤⟨ ⌊log₂⌋-mono-≤ b/2≤len ⟩
            ⌊log₂ Interval.len intval ⌋
            ∎) -- (subst (λ - → ⌊log₂ - {!!} ⌋ ≤ {! !}) {!!}  b/2≤len)
            )
    }
    where
      open ≤-Reasoning
      2^cnt≤intval : (2 ^ (1 + cnt)) ≤len interval
      2^cnt≤intval with len with counter≤log
      2^cnt≤intval | len@(ℕ.suc _) | c≤l =
        begin
        2 ^ (1 + cnt) ≤⟨ ^-monoʳ-≤ 2 c≤l ⟩
        (2 ^ ⌊log₂ len ⌋) ≤⟨ 2^⌊log₂n⌋≤n len ⟩
        len 
        ∎


-- δ-nat : Teacherδ Interval
-- δ-nat = mkTeacherδ λ intval hyp → Maybe.map (Σ.map₂ proj₁) (δ₀ intval {!!} {!!})

-- module Properties {ℓc : Level} (C : Set ℓc) (learner : Learnerδ C) where
--   open Game AdversarialTeacher C δ-nat learner
-- 
--   -- The adv-teacher-+ low len has the property that for every learner
--   -- there is always some number still possible after log(len) rounds
--   game-lower-bound : ∀ intval c →
--                        ∃[ sec ]
--                          intval ⊧ sec
--                         × still-possible (adv-teacher-+  , c) ⌊log₂ len ⌋ sec 
--   game-lower-bound low ℕ.zero c = low , ≤-reflexive refl , m≤m+n _ _ , tt
--   game-lower-bound low (ℕ.suc ℕ.zero) c = low , ≤-reflexive refl , m≤m+n _ _ , tt
--   game-lower-bound low (ℕ.suc (ℕ.suc len)) c =
--     {!!}

