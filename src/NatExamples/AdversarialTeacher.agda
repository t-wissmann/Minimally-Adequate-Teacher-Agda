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
  -- closed intervals on natural numbers.
  -- Hence, they are always non-empty
  constructor [_,+_]
  field
    low : ℕ
    len : ℕ
  high : ℕ
  high = low + len


_⊧_ : Interval → ℕ → Set
[ low ,+ len ] ⊧ k = low ≤ k × k ≤ low + len

record Subinterval (iv : Interval) : Set where
  -- a section of a given interval that is at
  -- least half the size of the parent interval
  field
    iv' : Interval
  module iv = Interval iv
  module iv' = Interval iv'
  field
    low≤ : iv.low ≤ iv'.low
    high≤ : iv'.high ≤ iv.high
    1+2*len≥ : 1 + 2 * iv'.len ≥ iv.len



_≤len_ : ℕ → Interval → Set
b ≤len [ _ ,+ len ] = b ≤ len 

record AdvTeacher (counter : ℕ) : Set where
  -- the adversarial teacher that has some number
  -- in the interval and can 'defend' for 'counter'
  -- many rounds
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


δ-intval : ∀ {b} → (iv : Interval) → 2 ≤ b → b ≤len iv → ℕ → WrongNat × Σ[ iv' ∈ Interval ] ⌊ b /2⌋ ≤len iv'
δ-intval [ low ,+ len ] 2≤b b≤l hyp with (low +?≡ hyp)
... | inj₂ hyp<low = (too-low , [ low ,+ len ] , (≤-trans (⌊n/2⌋≤n _) b≤l))
... | inj₁ (m , refl) with (m +?≡ len)
...   | inj₂ len<m = (too-high , [ low ,+ len ] , (≤-trans (⌊n/2⌋≤n _) b≤l))
...   | inj₁ (k , refl) with bisect-cases m k
...     | go-nowhere = ⊥-elim (case (≤-trans 2≤b b≤l) of λ ())
...     | go-left m>k =
             (too-high
             , [ low ,+ m ]
             , ⌊ ≤-trans b≤l (+-monoʳ-≤ m (<⇒≤ m>k)) /2⌋-adj)
...     | go-either =
             (too-high
             , [ low ,+ m ]
             , ⌊ b≤l /2⌋-adj)
...     | go-right m<k = (too-low
             , [ (1 + m) + low ,+ k ]
             , ⌊ ≤-trans b≤l (+-monoˡ-≤ k (<⇒≤ m<k)) /2⌋-adj)

-- if we have a teacher who can defend for (ℕ.suc cnt) many rounds,
-- this implies that the δ function is always 'just' and never 'nothing':
δ : (cnt : ℕ) (t : AdvTeacher (ℕ.suc cnt)) (hyp : ℕ) → (WrongNat × AdvTeacher cnt)
δ  cnt t hyp =
    let (wn , intval , b/2≤len) = δ-intval {2 ^ (1 + cnt)} interval (^-monoʳ-≤ 2 (m≤m+n 1 cnt)) 2^cnt≤intval hyp
    in
    (wn , adv-teacher intval (begin
    cnt                          ≡⟨ ⌊log₂[2^n]⌋≡n cnt ⟨
    ⌊log₂ 2 ^ cnt  ⌋                  ≡⟨ cong ⌊log₂_⌋ (n≡⌊n+n/2⌋ (2 ^ cnt)) ⟩
    ⌊log₂ ⌊ 2 ^ cnt + 2 ^ cnt /2⌋ ⌋ ≡⟨ cong (λ - → ⌊log₂ ⌊ 2 ^ cnt + - /2⌋ ⌋) (+-identityʳ _)  ⟨
    ⌊log₂ ⌊ 2 ^ cnt + (2 ^ cnt + ℕ.zero) /2⌋ ⌋ ≤⟨ ⌊log₂⌋-mono-≤ b/2≤len ⟩
    ⌊log₂ Interval.len intval ⌋
    ∎) -- (subst (λ - → ⌊log₂ - {!!} ⌋ ≤ {! !}) {!!}  b/2≤len)
    )
    where
      open AdvTeacher t
      open ≤-Reasoning
      2^cnt≤intval : (2 ^ (1 + cnt)) ≤len interval
      2^cnt≤intval with len with counter≤log
      2^cnt≤intval | len@(ℕ.suc _) | c≤l =
        begin
        2 ^ (1 + cnt) ≤⟨ ^-monoʳ-≤ 2 c≤l ⟩
        (2 ^ ⌊log₂ len ⌋) ≤⟨ 2^⌊log₂n⌋≤n len ⟩
        len 
        ∎

ΣAdvTeacher : Set
ΣAdvTeacher = (Σ[ cnt ∈ ℕ ] (AdvTeacher cnt))

intval2teacher : (iv : Interval) → ΣAdvTeacher
intval2teacher iv = ⌊log₂ (Interval.len iv) ⌋ , adv-teacher iv (≤-reflexive refl)

δ-nat : Teacherδ ΣAdvTeacher
δ-nat = mkTeacherδ λ
  { (ℕ.zero , t) hyp → nothing
  ; (ℕ.suc cnt-1 , t) hyp →
    let
      wn , t' = δ cnt-1 t hyp
    in
    just (wn , (cnt-1 , t'))
  }

module Properties {ℓc : Level} (C : Set ℓc) (learner : Learnerδ C) where
  open Game ΣAdvTeacher C δ-nat learner

  -- for every interval of length m, we can construct a teacher,
  -- such that no client can win the learning game
  -- within ⌊log₂ m ⌋ rounds.
  -- Concretely, this means that for every client, all guesses
  -- within ⌊log₂ m ⌋ were wrong and there is still some
  -- number (in the interval) that is consistent with all
  -- the answers by the teacher
  -- game-lower-bound : ∀ interval →
  --                      ∃[ teacher ]
  --                      ∀ c → ∃[ sec ]
  --                        interval ⊧ sec
  --                        × still-possible (teacher , c) ⌊log₂ (Interval.len interval) ⌋ sec 
  -- game-lower-bound [ low ,+ len ] = {!!}
  -- game-lower-bound : ∀ r (t : AdvTeacher r) c →
  --                      ∃[ sec ]
  --                        (AdvTeacher.interval t) ⊧ sec
  --                        × still-possible ((r , t) , c) r sec 
  -- game-lower-bound ℕ.zero (adv-teacher [ low ,+ len ] _) c =
  --   low
  --   , (≤-reflexive refl , m≤m+n _ _)
  --   , tt
  -- game-lower-bound (ℕ.suc r) t c = {!!}
  --   where
  --     sec , iv⊧sec , still-poss = game-lower-bound r t' c'

