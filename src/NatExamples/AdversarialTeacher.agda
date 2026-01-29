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


-- _⊧_ : Interval → ℕ → Set
-- [ low ,+ len ] ⊧ k = low ≤ k × k ≤ low + len

_⊧_ : Interval → ℕ → Set
[ low ,+ len ] ⊧ h = ∃[ m ] ∃[ k ] (low + m ≡ h) × (m + k ≡ len)

record Subinterval (iv : Interval) : Set where
  -- a section of a given interval that is at
  -- least half the size of the parent interval
  field
    iv' : Interval
  module iv = Interval iv
  module iv' = Interval iv'
  open Interval iv' public
  field
    low≤ : iv.low ≤ iv'.low
    high≤ : iv'.high ≤ iv.high
    1+2*len≥ : 1 + 2 * iv'.len ≥ iv.len

  2*len+1≥ : 2 * iv'.len + 1 ≥ iv.len
  2*len+1≥ = ≤-trans 1+2*len≥ (≤-reflexive (+-comm 1 (2 * iv'.len)))

full-Subinterval : ∀ iv → Subinterval iv
full-Subinterval [ low ,+ len ] =
  record
  { iv' = [ low ,+ len ]
  ; low≤ = ≤-reflexive refl
  ; high≤ = ≤-reflexive refl
  ; 1+2*len≥ = begin
    len ≤⟨ m≤n*m len 2 ⟩
    2 * len ≤⟨ m≤n+m _ 1 ⟩
    1 + 2 * len
    ∎
  }
  where open ≤-Reasoning

_⊧'_ : ∀ {iv} → Subinterval iv → ℕ → Set
_⊧'_ iv' k = Subinterval.iv' iv' ⊧ k 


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
⌊_/2⌋-adj : ∀ {b} {m} → b ≤ 2 * m + 1 → ⌊ b /2⌋ ≤ m
⌊_/2⌋-adj {b} {m} b≤m = begin
  ⌊ b /2⌋ ≤⟨ ⌊n/2⌋-mono b≤m ⟩
  ⌊ 2 * m + 1 /2⌋ ≡⟨ ⌊2*n+1/2⌋≡⌊2*n/2⌋ m ⟩
  ⌊ 2 * m /2⌋ ≡⟨ cong ⌊_/2⌋ (2*n≡n+n m) ⟩
  ⌊ m + m /2⌋ ≡⟨ n≡⌊n+n/2⌋ m ⟨
  m
  ∎
  where open ≤-Reasoning

δ-intval : ∀ {b} → (iv : Interval) → 2 ≤ b → b ≤len iv → (hyp : ℕ) → iv ⊧ hyp → WrongNat × Subinterval iv
δ-intval [ low ,+ len ] 2≤b b≤l hyp (m , k , refl , refl) with bisect-cases m k
...     | go-nowhere = ⊥-elim (case (≤-trans 2≤b b≤l) of λ ())
...     | go-left m>k =
             (too-high
             , record
               { iv' = [ low ,+ m ]
               ; low≤ = ≤-reflexive refl
               ; high≤ = +-monoʳ-≤ low (m≤m+n m k)
               ; 1+2*len≥ = begin
                 m + k <⟨ +-monoʳ-< m m>k ⟩
                 m + m ≡⟨ cong (m +_) (+-identityʳ m) ⟨
                 m + (m + 0) ≤⟨ m≤n+m _ 1 ⟩
                 ℕ.suc (m + (m + 0))
                 ∎
               }
             ) --  m , (0 , (refl , +-identityʳ m))) -- [ low ,+ m ] , ⌊ ≤-trans b≤l (+-monoʳ-≤ m (<⇒≤ m>k)) /2⌋-adj)
        where open ≤-Reasoning
...     | go-either =
             (too-high
             , record
               { iv' = [ low ,+ m ]
               ; low≤ = ≤-reflexive refl
               ; high≤ = +-monoʳ-≤ low (m≤m+n m k)
               ; 1+2*len≥ = begin
                 m + k ≡⟨⟩
                 m + m ≡⟨ cong (m +_) (+-identityʳ m) ⟨
                 m + (m + 0) ≤⟨ m≤n+m _ 1 ⟩
                 ℕ.suc (m + (m + 0))
                 ∎
               }
             ) -- , m , (0 , (refl , +-identityʳ m))) -- [ low ,+ m ] , ⌊ ≤-trans b≤l (+-monoʳ-≤ m (<⇒≤ m>k)) /2⌋-adj)
             -- [ low ,+ m ] , ⌊ b≤l /2⌋-adj)
        where open ≤-Reasoning
...     | go-right m<k = (too-low
             , record
               { iv' = [ (low + (1 + m)) ,+ k ∸ 1 ]
               ; low≤ = m≤m+n low _
               ; high≤ = begin
                 low + ℕ.suc m + (k ∸ 1) ≡⟨ +-assoc low (ℕ.suc m) (k ∸ 1) ⟩
                 low + ((ℕ.suc m) + (k ∸ 1)) ≡⟨ cong (low +_) (+-∸-assoc (1 + m) {k} {1} 1≤k) ⟨
                 low + (((ℕ.suc m) + k) ∸ 1) ≡⟨⟩
                 low + (m + k)
                 ∎
               ; 1+2*len≥ = begin
                 m + k ≡⟨⟩
                 m + ((1 + k) ∸ 1) ≡⟨ cong (m +_) (+-∸-assoc 1 {k} {1} 1≤k) ⟩
                 m + (1 + (k ∸ 1)) ≡⟨ +-suc m (k ∸ 1) ⟩
                 (1 + m) + (k ∸ 1) ≤⟨ +-monoˡ-≤ (k ∸ 1) m<k ⟩
                 k + (k ∸ 1) ≡⟨ cong (_+ (k ∸ 1)) (+-∸-assoc 1 {k} {1} 1≤k) ⟩
                 (1 + (k ∸ 1)) + (k ∸ 1) ≡⟨ cong (1 +_) (2*n≡n+n (k ∸ 1)) ⟨
                 1 + 2 * (k ∸ 1)
                 ∎
               }
             ) -- , {!!} -- {!!} , {!!} , {!!} , {!!}
             -- [ (1 + m) + low ,+ k ] , ⌊ ≤-trans b≤l (+-monoˡ-≤ k (<⇒≤ m<k)) /2⌋-adj
        where
          1≤k : 1 ≤ k
          1≤k = (≤-trans (m≤m+n 1 m) m<k)
          open ≤-Reasoning


δ-intval' : ∀ {b} → (iv : Interval) → 2 ≤ b → b ≤len iv → (hyp : ℕ) → WrongNat × Subinterval iv
δ-intval' [ low ,+ len ] 2≤b b≤l hyp with (low +?≡ hyp)
... | inj₂ hyp<low = (too-low , full-Subinterval _)
... | inj₁ (m , refl) with (m +?≡ len)
...   | inj₂ len<m = (too-high , full-Subinterval _)
...   | inj₁ (k , refl) = δ-intval [ low ,+ m + k ] 2≤b b≤l hyp (m , k , (refl , refl))

-- if we have a teacher who can defend for (ℕ.suc cnt) many rounds,
-- this implies that the δ function is always 'just' and never 'nothing':
δ : (cnt : ℕ) (t : AdvTeacher (ℕ.suc cnt)) (hyp : ℕ) → (WrongNat × AdvTeacher cnt)
δ  cnt t hyp =
    let
      (wn , iv') = δ-intval' {2 ^ (1 + cnt)} interval (^-monoʳ-≤ 2 (m≤m+n 1 cnt)) 2^cnt≤intval hyp
      module iv' = Subinterval iv'
    in
    wn , adv-teacher iv'.iv' (begin
       cnt                          ≡⟨ ⌊log₂[2^n]⌋≡n cnt ⟨
       ⌊log₂ 2 ^ cnt  ⌋                  ≡⟨ cong ⌊log₂_⌋ (n≡⌊n+n/2⌋ (2 ^ cnt)) ⟩
       ⌊log₂ ⌊ 2 ^ cnt + 2 ^ cnt /2⌋ ⌋ ≡⟨ cong (λ - → ⌊log₂ ⌊ 2 ^ cnt + - /2⌋ ⌋) (+-identityʳ _)  ⟨
       ⌊log₂ ⌊ 2 ^ cnt + (2 ^ cnt + ℕ.zero) /2⌋ ⌋ ≡⟨⟩
       ⌊log₂ ⌊ (2 ^ (ℕ.suc cnt)) /2⌋ ⌋ ≤⟨ ⌊log₂⌋-mono-≤ (⌊n/2⌋-mono 2^cnt≤intval) ⟩
       ⌊log₂ ⌊ len /2⌋ ⌋ ≤⟨ ⌊log₂⌋-mono-≤ (⌊_/2⌋-adj {len} {iv'.len}  iv'.2*len+1≥) ⟩
       ⌊log₂ iv'.iv'.len ⌋
       ∎)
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

