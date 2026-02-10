{-# OPTIONS --safe  #-}

open import Level
import DFA as D
open import Data.Bool hiding (_<_; _≤_)
open import Data.Nat
open import Data.Sum
open import Data.Fin using (Fin; fromℕ)
import Data.Fin as Fin
open import Data.Empty
open import Data.List
open import Data.Maybe using (Maybe; just)
open import Data.List.Membership.Propositional
open import Data.List.Relation.Unary.All
open import Relation.Nullary.Decidable
import Data.Vec as V
open import Data.Vec using (Vec)
import Data.Nat.Properties as ℕ
open import Data.Product
open import Function.Base
open import Data.Nat.Logarithm
open import Relation.Binary.PropositionalEquality
open import Utils

module DFA-Examples.DFA-Restricted-Bound (k : ℕ) (k≥2 : k ≥ 2) where

A : Set 0ℓ
A = Fin k

instance
  k-nonZero : NonZero k
  k-nonZero = >-nonZero (ℕ.≤-trans (s≤s z≤n) k≥2)

open import DFA A
open import DFA-Restricted-Learning A

-- Representation of polynomials in reverse coefficient order: 
Polynomial : Set
Polynomial = List (ℕ × ℕ)

⟦poly_⟧[_] : Polynomial → ℕ → ℕ
⟦poly [] ⟧[ x ] = 0
⟦poly (coeff , power) ∷ p ⟧[ x ] = coeff * x ^ power + ⟦poly p ⟧[ x ]

-- -- Examples / sanity checks:
poly-example1 : ∀ x → ⟦poly (4 , 0) ∷ [] ⟧[ x ] ≡ 4
poly-example1 x = refl

poly-example2 : ∀ x → ⟦poly (5 , 2) ∷ (3 , 2) ∷ (4 , 0) ∷ [] ⟧[ x ] ≡ 5 * x ^ 2 + (3 * x ^ 2 + 4)
poly-example2 x = refl

n<2^n : ∀ n → n < 2 ^ n
n<2^n ℕ.zero = s≤s z≤n
n<2^n (ℕ.suc ℕ.zero) = s≤s (s≤s z≤n)
n<2^n (2+ n) = begin
  2 + (ℕ.suc n) ≤⟨ ℕ.+-monoʳ-≤ 2 (n<2^n n) ⟩
  2 + 2 ^ n ≡⟨ cong (2 +_) (ℕ.*-identityˡ (2 ^ n)) ⟨
  2 * 1 + 1 * 2 ^ n ≤⟨ ℕ.+-mono-≤ (ℕ.*-monoʳ-≤ 2 (ℕ.m^n>0 2 n)) (ℕ.*-monoˡ-≤ (2 ^ n) ((1 ≤ 2) ∋ s≤s z≤n)) ⟩
  2 * 2 ^ n + 2 * 2 ^ n ≡⟨ 2*n≡n+n (2 * 2 ^ n) ⟨
  2 * (2 * 2 ^ n) ≡⟨⟩
  2 ^ 2+ n
  ∎
  where open ℕ.≤-Reasoning

n<k^n : ∀ n → n < k ^ n
n<k^n n = ℕ.<-≤-trans (n<2^n n) (ℕ.^-monoˡ-≤ n k≥2)

2^n-faster : ∀ (b : ℕ) → ∃[ n ] n ^ b < 2 ^ n
2^n-faster ℕ.zero = 1 , s≤s (s≤s z≤n)
2^n-faster b@(suc _ ) = n , (begin
  ℕ.suc (n ^ b) ≡⟨⟩
  ℕ.suc (n ^ b) ≤⟨ ℕ.^-monoˡ-< b n<2^2m ⟩
  (2 ^ (2 * m)) ^ b ≡⟨ ℕ.^-*-assoc 2 (2 * m) b ⟩
  2 ^ (2 * m * b) ≡⟨  cong (2 ^_) n≡2mb ⟨
  2 ^ (2 * b * m) ≡⟨⟩
  2 ^ n
  ∎)
  where
    m : ℕ
    m = ⌈log₂ 2 * b ⌉
    n : ℕ
    n = 2 * b * m

    n≡2mb : n ≡ 2 * m * b
    n≡2mb = begin
      2 * b * m ≡⟨ ℕ.*-assoc 2 b m ⟩
      2 * (b * m) ≡⟨ cong (2 *_) (ℕ.*-comm b m) ⟩
      2 * (m * b) ≡⟨ ℕ.*-assoc 2 m b ⟨
      2 * m * b
      ∎
      where open ≡-Reasoning

    open ℕ.≤-Reasoning

    2b<2^m : 2 * b ≤ 2 ^ m
    2b<2^m = n≤2^⌈log₂n⌉ (2 * b)

    m<2^m : m < 2 ^ m
    m<2^m = n<2^n m
    -- Reasoning under the b'th root:
    n<2^2m : n < 2 ^ (2 * m)
    n<2^2m = begin
      ℕ.suc n ≡⟨⟩
      ℕ.suc (2 * b * m) ≤⟨ ℕ.*-monoʳ-< (2 * b) m<2^m ⟩
      (2 * b) * 2 ^ m ≤⟨ ℕ.*-monoˡ-≤ (2 ^ m) 2b<2^m ⟩
      2 ^ m * 2 ^ m ≡⟨ ℕ.^-distribˡ-+-* 2 m m ⟨
      2 ^ (m + m) ≡⟨ cong (2 ^_) (2*n≡n+n m) ⟨
      2 ^ (2 * m)
      ∎

k^n-faster : ∀ (b : ℕ) → ∃[ n ] n ^ b < k ^ n
k^n-faster b =
  let
    n , n^b<2^n = 2^n-faster b
  in
  n , ℕ.<-≤-trans (n^b<2^n) (ℕ.^-monoˡ-≤ n k≥2)

dec-Fin : ∀ {k} {P Q : Fin k → Set} → (f : ∀ i → P i ⊎ Q i) → ∃[ i ] (P i) ⊎ ∀ i → Q i
dec-Fin {ℕ.zero} f = inj₂ λ ()
dec-Fin {ℕ.suc k} f with (f Fin.zero)
... | inj₁ P0 = inj₁ (Fin.zero , P0)
... | inj₂ Q0 with (dec-Fin (λ i → f (Fin.suc i)))
...         | inj₁ (i , fi≡true) = inj₁ ((Fin.suc i) , fi≡true)
...         | inj₂ (all-i-≡false) = inj₂ λ
                   { Fin.zero → Q0
                   ; (Fin.suc i) → all-i-≡false i
                   }

dec-Vec : ∀ n → (f : Vec A n → Bool) → ∃[ w ] f w ≡ true ⊎ ∀ w → f w ≡ false
dec-Vec ℕ.zero f with (f V.[]) in eq
... | true = inj₁ (V.[] , eq)
... | false = inj₂ λ { V.[] → eq }
dec-Vec (ℕ.suc n) f = case res of λ
  { (inj₁ (hd , tl , eq)) → inj₁ ((hd V.∷ tl) , eq)
  ; (inj₂ all-false) → inj₂ (λ { (hd V.∷ tl) → all-false hd tl })
  }
  where
    g : (i : Fin k) → (∃[ tl ] f (i V.∷ tl) ≡ true) ⊎ ∀ tl → f (i V.∷ tl) ≡ false
    g hd = dec-Vec n λ tl → f(hd V.∷ tl)
    res : ∃[ hd ] ∃[ tl ] f (hd V.∷ tl) ≡ true ⊎ ∀ hd tl → f (hd V.∷ tl) ≡ false
    res = dec-Fin g


record AT (n : ℕ) : Set where
  -- an adversarial teacher who keeps track of
  -- words of length n
  constructor adv-teacher
  field
    words : List (V.Vec A n)

-- the property that a DFA is consistent with all answers
-- given by the teacher so far.
_⊧_ : ∀ {n} → AT n → DFA → Set
_⊧_ t dfa = All (λ w → ⟦DFA dfa ⟧ (V.toList w) ≡ false) (t .AT.words)

-- The transition function of a password dfa
--   states:
--   0 is the first state
--   1+n is the sink state
accepting : ∀ {n} → Fin (2 + n) → Bool
accepting {ℕ.zero} Fin.zero = true
accepting {ℕ.zero} (Fin.suc Fin.zero) = false
accepting {ℕ.suc n} Fin.zero = false
accepting {ℕ.suc n} (Fin.suc x) = accepting {n} x

password-dfa-δ : ∀ {n} → Vec A n → Fin (2 + n) → A → Fin (1 + n)
password-dfa-δ {0} V.[] _ _ = Fin.zero
password-dfa-δ {ℕ.suc n} (a V.∷ w) (Fin.suc x) i =
  Fin.suc (password-dfa-δ w x i)
password-dfa-δ {ℕ.suc n} (a V.∷ w) Fin.zero i =
  case (a Fin.≟ i) of λ
  { (yes _) → Fin.zero
  ; (no _) → fromℕ (ℕ.suc n) -- sink state
  }

-- password-dfa : ∀ {n} → Vec A n → DFA
-- password-dfa {n} w = record
--   -- states: 0 is the accepting
--   -- state suc k accepts 'take k w'
--   -- state suc suc k accepts 'take k w'
--   --
--   --  -> n -> n-1 -> ... -> 2 → 1
--   --  with sink state 0
--   { states = ℕ.suc (ℕ.suc n)
--   ; q₀ = fromℕ (ℕ.suc n)
--   ; δ = λ
--     { Fin.zero a → Fin.zero
--     ; (Fin.suc Fin.zero) a → Fin.zero
--     ; (Fin.suc (Fin.suc q)) a →
--             case (a Fin.≟ V.lookup w {!!}) of
--             {! Fin._-_ (fromℕ n) !}
--     }
--   ; accepts = λ
--     { Fin.zero → false
--     ; (Fin.suc Fin.zero) → true
--     ; (Fin.suc (Fin.suc x)) → false
--     }
--   }
    
module for-bound (bound : ℕ → ℕ) (n : ℕ) (bound-small : bound n < k ^ n) where
  open AT


  teacher : DFATeacher 0ℓ
  teacher = record
    { T = AT n
    ; st₀ = record
      { words = []
      }
    ; answer-member = λ st w → false ,
        (case (length w ℕ.≟ n) of λ
        { (no _) → st
        ; (yes refl) →
          adv-teacher (V.fromList w ∷ st .words)
        })
    ; answer-equiv = λ st dfa → just
        -- if there is some word of length n accepted by the DFA
        -- then save it in our list
        (case (dec-Vec n (λ w → ⟦DFA dfa ⟧ (V.toList w))) of λ
        { (inj₁ (w , _)) → adv-teacher (w ∷ st .words)
        ; (inj₂ _) → st
        })
    }
  -- game-lower-bound : ∀ r (t : AT n) c →
  --                      ∃[ w ]
  --                        DFA.states dfa ≡ n
  --                        × t ⊧ dfa
  --                        × still-possible ((r , t) , c) r dfa 
  -- game-lower-bound = ?
