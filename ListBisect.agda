open import Level

open import Data.Nat
open import Data.Product
open import Function.Base
open import Data.Unit
open import Data.Empty
open import Data.Nat.Properties
open import Agda.Builtin.Equality
open import Data.List
open import Data.List.Properties
open import Relation.Binary.PropositionalEquality.Core
open import Relation.Binary.PropositionalEquality.Properties

module ListBisect {a : Level} {A : Set a} where

record List≤2^ (n : ℕ) : Set a where
  field
    toList : List A
    len≤2^ : length toList ≤ 2 ^ n

2^n+1 : ∀ n → 2 ^ (1 + n) ≡ 2 ^ n + 2 ^ n
2^n+1 n = begin
  2 ^ (ℕ.suc n) ≡⟨⟩
  2 * (2 ^ n) ≡⟨⟩
  2 ^ n + (2 ^ n + 0) ≡⟨ cong (λ - → 2 ^ n + -) (+-identityʳ _) ⟩
  2 ^ n + 2 ^ n
  ∎
  where open ≡-Reasoning

IsNonEmpty : List A → Set 0ℓ
IsNonEmpty [] = ⊥
IsNonEmpty (_ ∷ _) = ⊤

record Bisected (n : ℕ) (l : List≤2^ (1 + n)) : Set a where
  field
    first : List≤2^ n
    second : List≤2^ n

  module l = List≤2^ l
  module first = List≤2^ first
  module second = List≤2^ second

  field
    concatted : l.toList ≡ first.toList ++ second.toList
    non-empty : IsNonEmpty l.toList → IsNonEmpty first.toList

n⊓m≤n : ∀ m n → n ⊓ m ≤ n
n⊓m≤n ℕ.zero ℕ.zero = z≤n
n⊓m≤n (ℕ.suc _) ℕ.zero = z≤n
n⊓m≤n ℕ.zero (ℕ.suc _) = z≤n
n⊓m≤n (ℕ.suc n) (ℕ.suc m) = s≤s (n⊓m≤n n m)

2^n≥1 : ∀ n → ∃[ m ] (2 ^ n ≡ 1 + m)
2^n≥1 ℕ.zero = 0 , refl
2^n≥1 (ℕ.suc n) rewrite (2^n+1 n) =
  let m , 2^n≡1+m = 2^n≥1 n in
  (m + 2 ^ n) , (begin
  2 ^ n + 2 ^ n ≡⟨ cong (λ - → 2 ^ n + -) 2^n≡1+m ⟩
  2 ^ n + (1 + m) ≡⟨ +-comm (2 ^ n) (1 + m) ⟩
  1 + m + 2 ^ n ≡⟨ +-assoc 1 m (2 ^ n) ⟩
  ℕ.suc (m + 2 ^ n)
  ∎)
  where
    open ≡-Reasoning

cut-in-halves : ∀ n (l : List≤2^ (1 + n)) → Bisected n l
cut-in-halves n l = record
  { first = record
    { toList = first
    ; len≤2^ =
      let open ≤-Reasoning in
      begin
      length first ≡⟨ length-take 2^n l.toList ⟩
      2 ^ n ⊓ length l.toList ≤⟨ n⊓m≤n _ _ ⟩
      2 ^ n
      ∎
    }
  ; second = record
    { toList = drop 2^n l.toList
    ; len≤2^ =
      let open ≤-Reasoning in
      begin
      length (drop 2^n l.toList) ≡⟨ length-drop 2^n _ ⟩
      length l.toList ∸ 2^n ≤⟨ ∸-monoˡ-≤ 2^n l.len≤2^ ⟩
      2 ^ (1 + n) ∸ 2^n ≡⟨ cong (λ - → - ∸ 2 ^ n) (2^n+1 n) ⟩
      2 ^ n + 2 ^ n ∸ (2 ^ n) ≡⟨ m+n∸n≡m 2^n 2^n ⟩
      2 ^ n
      ∎
    }
  ; concatted = sym (take++drop≡id (2 ^ n) _)
  ; non-empty = non-empty
  }
  where
    module l = List≤2^ l
    -- this would be nicer:
    -- first , second = splitAt (2 ^ n) l.toList
    -- but it is just easier to work with take/drop separately...
    2^n = 2 ^ n
    first = take 2^n l.toList

    non-empty : IsNonEmpty l.toList → IsNonEmpty first
    non-empty x with l.toList
    non-empty _ | _ ∷ _ rewrite (proj₂ (2^n≥1 n)) = tt
