{-# OPTIONS --safe  #-}

open import Level
import DFA as D
open import Data.Nat
open import Data.Sum
open import Data.Fin using (Fin)
open import Data.Empty
open import Data.List
import Data.Nat.Properties as ℕ
open import Data.Product
open import Function.Base
open import Data.Nat.Logarithm
open import Relation.Binary.PropositionalEquality
open import Utils

module DFA-Examples.DFA-Restricted-Bound (k : ℕ) (k≥2 : k ≥ 2) where

A : Set 0ℓ
A = Fin k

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

--   -- let
--   --   n , k^n>n^b = exponential-faster b
--   -- in
--   -- 2 * n , {!!}
  
