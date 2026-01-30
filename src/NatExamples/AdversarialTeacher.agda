{-# OPTIONS --safe #-}
import Level as L
open import Level using (Level)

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
open import Relation.Unary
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

⟦_⟧ : Interval → ℕ → Set
⟦ [ low ,+ len ] ⟧ x = low ≤ x × x ≤ low + len

-- _⊧_ : Interval → ℕ → Set
-- [ low ,+ len ] ⊧ k = low ≤ k × k ≤ low + len

-- _⊧_ : Interval → ℕ → Set
-- [ low ,+ len ] ⊧ h = ∃[ m ] ∃[ k ] (low + m ≡ h) × (m + k ≡ len)

record _⊧_ (iv : Interval) (h : ℕ) : Set where
  constructor mk⊧
  module iv = Interval iv
  field
    m : ℕ
    k : ℕ
    low≤h : iv.low + m ≡ h
    h≤high : m + k ≡ iv.len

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

_≤len'_ : {iv : Interval} → ℕ → Subinterval iv → Set
b ≤len' sub = b ≤len (Subinterval.iv' sub)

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

record AT (counter : ℕ) : Set where
  -- the adversarial teacher that has some number
  -- in the interval and can 'defend' for 'counter'
  -- many rounds
  constructor adv-teacher
  field
    interval : Interval
  open Interval interval public
  field
    -- if the teacher wants to answer
    -- 'wrong' for 'counter' many times,
    -- then the interval must contain
    -- at least 2 ^ counter many elements,
    -- which is 1 + len
    2^cnt≤len : 2 ^ counter ≤ 1 + len

forget-AT : ∀ {cnt} → AT (suc cnt) → AT cnt
forget-AT {cnt} (adv-teacher iv 2^suc[cnt]≤len) =
  adv-teacher iv (≤-trans (^-monoʳ-≤ 2 (m≤n+m cnt 1)) 2^suc[cnt]≤len)

record _⊆iv_ (iv' : Interval) (iv : Interval) : Set where
  module iv = Interval iv
  module iv' = Interval iv'
  open Interval iv' public
  field
    low≤ : iv.low ≤ iv'.low
    high≤ : iv'.high ≤ iv.high

⊆iv-reflexive : ∀ {iv} → iv ⊆iv iv
⊆iv-reflexive {iv} = record { low≤ = ≤-reflexive refl ; high≤ = ≤-reflexive refl }

_⊆t_ : ∀ {k' k} → AT k' → AT k → Set
_⊆t_ t' t = AT.interval t' ⊆iv AT.interval t

-- ⊆iv-preserve-⊧ : ∀ {iv} {iv'} → iv ⊆iv iv' → {k : ℕ} → iv ⊧ k → iv' ⊧ k
-- ⊆iv-preserve-⊧ = {!!}

mkTooLow : ∀ {iv : Interval} {hyp : ℕ} → hyp < Interval.low iv → ⟦ iv ⟧ ⊆ ⟦WrongNat too-low ⟧ hyp
mkTooLow hyp<low {x} (low≤x , _) = ≤-trans hyp<low low≤x

mkTooHigh : ∀ {iv : Interval} {hyp : ℕ} → hyp > Interval.high iv → ⟦ iv ⟧ ⊆ ⟦WrongNat too-high ⟧ hyp
mkTooHigh hyp>high {x} (_ , x≤high) = ≤-trans (s≤s x≤high) hyp>high

δ-prop : ∀ {cnt} → (t : AT (suc cnt)) → (hyp : ℕ) → Σ[ (wn , t') ∈ WrongNat × AT cnt ] (⟦ AT.interval t' ⟧ ⊆ ⟦WrongNat wn ⟧ hyp × t' ⊆t t)
δ-prop {cnt} t@(adv-teacher [ low ,+ len ] 2^cnt≤len) hyp with (low +?≡ hyp)
... | inj₂ hyp<low = (too-low , forget-AT t) , mkTooLow hyp<low , ⊆iv-reflexive
... | inj₁ (m , refl) with (m +?≡ len)
...   | inj₂ len<m = (too-high , forget-AT t) , mkTooHigh (+-monoʳ-< low len<m) , ⊆iv-reflexive
...   | inj₁ (k , refl) with bisect-cases m k
...      | go-nowhere = ⊥-elim (≤⇒≯ 2^cnt≤len (begin
                          2 ≡⟨⟩
                          2 * 1 ≤⟨ *-monoʳ-≤ 2 (m^n>0 2 cnt) ⟩
                          2 * (2 ^ cnt) ≡⟨⟩
                          2 ^ cnt + (2 ^ cnt + 0)
                        ∎))
                        where open ≤-Reasoning
...      | go-left m>k =
           let
             instance
               m-nz : NonZero m
               m-nz = >m-nonZero m>k
           in
           (too-high , adv-teacher [ low ,+ pred m ] (begin
                       2 ^ cnt ≤⟨ bisect-sum {cnt} (≤-trans 2^cnt≤len (≤-reflexive (sym (+-suc m k)))) m>k ⟩
                       m ≡⟨ suc-pred m ⟨
                       suc (pred m)
                       ∎))
           , mkTooHigh (begin
                        suc (low + pred m) ≡⟨ +-suc low _ ⟨
                        low + suc (pred m) ≡⟨ cong (low +_) (suc-pred m) ⟩
                        low + m
                        ∎)
           , record
             { low≤ = ≤-reflexive refl
             ; high≤ = +-monoʳ-≤ low (≤-trans pred-≤ (m≤m+n m k))
             }
           where open ≤-Reasoning
...      | go-right m<k =
           let
             instance
               k-nz : NonZero k
               k-nz = >m-nonZero m<k
           in
           (too-low , adv-teacher [ (low + (1 + m)) ,+ pred k ] (begin
                       2 ^ cnt ≤⟨ bisect-sum {cnt} (≤-trans 2^cnt≤len (≤-reflexive (+-comm (suc m) k))) m<k ⟩
                       k ≡⟨ suc-pred k ⟨
                       suc (pred k)
                       ∎))
           , mkTooLow (≤-reflexive (sym (+-suc low m)))
           , record
             { low≤ = m≤m+n low _
             ; high≤ = begin
                     low + suc m + (k ∸ 1) ≡⟨ +-assoc low _ _ ⟩
                     low + (suc m + (k ∸ 1)) ≡⟨ cong (low +_) (+-suc m _) ⟨
                     low + (m + suc (k ∸ 1)) ≡⟨ cong (λ - → low + (m + -)) (suc-pred k) ⟩
                     low + (m + k)
                     ∎
             }
           where open ≤-Reasoning
...      | go-either {m'} =
           let
             2m1m : ∀ {m} → 2+ (m + suc m) ≤ 1 + 2 * (suc m)
             2m1m {m} = begin
               1 + (suc (m + suc m)) ≡⟨⟩
               1 + (suc m + suc m) ≡⟨ cong suc (2*n≡n+n (suc m)) ⟨
               1 + 2 * suc m
               ∎

             tmp : 2 ^ (suc cnt) ≤ 1 + 2 * (suc m')
             tmp = begin
               2 ^ (suc cnt) ≤⟨ 2^cnt≤len ⟩ -- 2^cnt≤len ⟩
               2+ (m' + suc m') ≤⟨ 2m1m ⟩
               1 + 2 * (suc m')
               ∎
           in
           (too-high , adv-teacher [ low ,+ pred m ] (2*n≤2*k+1⇒n≤k (2 ^ cnt) m (subst (λ - → 2 ^ (suc cnt) ≤ suc -) (sym (2*n≡n+n m)) 2^cnt≤len))) -- (2^c≤1+k cnt m tmp ))
           , (mkTooHigh (≤-reflexive (sym (+-suc low m')))
           , record
             { low≤ = ≤-reflexive refl
             ; high≤ = +-monoʳ-≤ low (≤-trans (m≤m+n m' m) pred-≤)
             })
           where open ≤-Reasoning

δ-intval : ∀ {b} → (iv : Interval) → 2 ≤ b → b ≤len iv → (hyp : ℕ) → iv ⊧ hyp → WrongNat × Subinterval iv
δ-intval [ low ,+ len ] 2≤b b≤l hyp (mk⊧ m k refl refl) with bisect-cases m k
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
...   | inj₁ (k , refl) = δ-intval [ low ,+ m + k ] 2≤b b≤l hyp (mk⊧ m k refl refl)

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

ΣAT : Set
ΣAT = (Σ[ cnt ∈ ℕ ] (AT cnt))

δ-f : ΣAT → ℕ → Maybe (WrongNat × ΣAT)
δ-f (zero , t) hyp = nothing
δ-f (suc n , t) hyp = just
    (proj₁ (proj₁ (δ-prop t hyp)) , (n , proj₂ (proj₁ (δ-prop t hyp))))

δ-nat : Teacherδ ΣAT
δ-nat (bisect hyp ret next) (zero , t) = inj₁ ret
δ-nat (bisect hyp ret next) (suc r , t) = inj₂ ((r , proj₂ (proj₁ (δ-prop t hyp))) , next (proj₁ (proj₁ (δ-prop t hyp))))

module Properties {ℓc : Level} (C : Set ℓc) (learner : Learnerδ C) where
  open Game ΣAT C δ-nat learner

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
  -- game-lower-bound : ∀ r (t : AT r) c →
  --                      ∃[ sec ]
  --                        (AT.interval t) ⊧ sec
  --                        × still-possible ((r , t) , c) r sec 
  -- game-lower-bound ℕ.zero (adv-teacher [ low ,+ len ] _) c =
  --   low , (mk⊧ 0 len (+-identityʳ _) refl) , tt
  -- game-lower-bound (ℕ.suc r) t c with (⟦F learner c ⟧)
  -- ... | bisect hyp ret next with (δ-prop t hyp)
  -- ... | (wn , t') , ⟦t'⟧⊆⟦wn⟧ , t'⊆t =
  --   let
  --     sec , t'⊧sec , still-poss = game-lower-bound r t' (proj₂ (next wn))
  --   in
  --   sec , {!t'⊆t!} , {!!}
  --   where
  --     
  --     -- assert : δ-nat (bisect hyp ret next) (suc r , t) ≡ inj₂ ((r , t') , next wn) 
  --     -- assert = {!inj₂ ((r , t') , next wn) !}
  --     -- (wn , t') , ⟦t'⟧⊆⟦wn⟧ , t'⊆t : Σ[ (wn , t') ∈ WrongNat × AT cnt ] (⟦ AT.interval t' ⟧ ⊆ ⟦WrongNat wn ⟧ hyp × t' ⊆t t)
  --     -- (wn , t') , ⟦t'⟧⊆⟦wn⟧ , t'⊆t = 
  --     -- rrr = δ-prop t hyp
  --     -- helper : δ-f (suc r , t) hyp ≡
  --     -- helper = ?
  --     query : F ((ℕ → Set) × C)
  --     query = ⟦F learner c ⟧


