{-# OPTIONS --safe  #-}

open import Level hiding (_⊔_)
import DFA as D
open import Data.Bool hiding (_<_; _≤_)
open import Data.Nat as ℕ
open import Data.Sum
open import Data.Fin using (Fin; fromℕ)
import Data.Fin as Fin
open import Data.Empty
open import Data.List
open import Data.Unit
open import Data.Maybe using (Maybe; just)
open import Data.List.Membership.Propositional
open import Data.List.Relation.Unary.All
open import Data.List.Relation.Unary.Any
open import Relation.Nullary.Decidable
import Data.Vec as V
import Data.Vec.Properties as V
open import Data.Vec using (Vec)
import Data.Nat.Properties as ℕ
open import Data.Product
open import Function.Base
open import Data.Nat.Logarithm
open import Relation.Binary.PropositionalEquality
open import Data.Vec.Relation.Binary.Equality.Cast using (≈-cong′; module CastReasoning)
open import Relation.Nullary.Negation.Core using (contraposition)
open import Utils
open import Auxiliary-Definitions
open import Finite

module DFA-Examples.DFA-Restricted-Bound (k : ℕ) (k≥2 : k ≥ 2) where

A : Set 0ℓ
A = Fin k

instance
  k-nonZero : NonZero k
  k-nonZero = >-nonZero (ℕ.≤-trans (s≤s z≤n) k≥2)

open import DFA A
open import DFA-Restricted-Learning A
open import Game-Definitions DFA F
open import Fin-Pigeonhole-Principle

-- Representation of polynomials as a list of
-- pairs of coefficient and exponent:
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

ℓ*m*n≡ℓ*n*m : ∀ ℓ m n → ℓ * m * n ≡ ℓ * n * m
ℓ*m*n≡ℓ*n*m ℓ m n = begin
  ℓ * m * n ≡⟨ ℕ.*-assoc ℓ m n ⟩
  ℓ * (m * n) ≡⟨ cong (ℓ *_) (ℕ.*-comm m n) ⟩
  ℓ * (n * m) ≡⟨ ℕ.*-assoc ℓ n m ⟨
  ℓ * n * m
  ∎
  where open ≡-Reasoning

n^b<2^n : ∀ (b : ℕ) → ∃[ n ] (n ≥ 2) × (n ^ b) < 2 ^ n
n^b<2^n ℕ.zero = 2 , (s≤s (s≤s z≤n) , s≤s (s≤s z≤n)) -- 1 , s≤s (s≤s z≤n)
n^b<2^n b@(suc _ ) = n , n≥2 , (begin
  ℕ.suc (n ^ b) ≡⟨⟩
  ℕ.suc (n ^ b) ≤⟨ ℕ.^-monoˡ-< b n<2^2m ⟩
  (2 ^ (2 * m)) ^ b ≡⟨ ℕ.^-*-assoc 2 (2 * m) b ⟩
  2 ^ (2 * m * b) ≡⟨  cong (2 ^_) (ℓ*m*n≡ℓ*n*m 2 m b) ⟩
  2 ^ (2 * b * m) ≡⟨⟩
  2 ^ n
  ∎)
  where
    m : ℕ
    m = ⌈log₂ 2 * b ⌉
    n : ℕ
    n = 2 * b * m

    open ℕ.≤-Reasoning

    2≤2b : 2 ≤ 2 * b
    2≤2b = (2 * 1 ≤ 2 * b) ∋  ℕ.*-monoʳ-≤ 2 ((1 ≤ b) ∋ s≤s z≤n)

    n≥2 : n ≥ 2
    n≥2 = begin
      2 ≡⟨⟩
      2 * ⌈log₂ 2 ⌉ ≤⟨ ℕ.*-mono-≤ 2≤2b (⌈log₂⌉-mono-≤ 2≤2b) ⟩
      2 * b * ⌈log₂ 2 * b ⌉
      ∎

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

cn^b<2^n : ∀ (c b : ℕ) → ∃[ n ] (n ≥ 2) × c * (n ^ b) < 2 ^ n
cn^b<2^n c b = n , (n≥2 , (begin
  ℕ.suc (c * n ^ b) ≤⟨ ℕ.+-monoʳ-≤ 1 cn^b≡n^blog ⟩
  ℕ.suc (n ^ (b + ⌈log₂ c ⌉)) ≤⟨ n^blog<2^n ⟩
  2 ^ n
  ∎
  ))
  where
    n,n^blog<2^n : ∃[ n ] (n ≥ 2) × (n ^ (b + ⌈log₂ c ⌉)) < 2 ^ n
    n,n^blog<2^n = n^b<2^n (b + ⌈log₂ c ⌉)

    n : ℕ
    n = proj₁ n,n^blog<2^n

    n≥2 : n ≥ 2
    n≥2 = proj₁ (proj₂ n,n^blog<2^n)

    n^blog<2^n : n ^ (b + ⌈log₂ c ⌉) < 2 ^ n
    n^blog<2^n = proj₂ (proj₂ n,n^blog<2^n)

    open ℕ.≤-Reasoning

    cn^b≡n^blog : c * n ^ b ≤ n ^ (b + ⌈log₂ c ⌉)
    cn^b≡n^blog = begin
      c * (n ^ b) ≡⟨ ℕ.*-comm c (n ^ b) ⟩
      (n ^ b) * c ≤⟨ ℕ.*-monoʳ-≤ (n ^ b) (n≤2^⌈log₂n⌉ c) ⟩
      (n ^ b) * 2 ^ ⌈log₂ c ⌉ ≤⟨ ℕ.*-monoʳ-≤ (n ^ b) (ℕ.^-monoˡ-≤ ⌈log₂ c ⌉ n≥2 ) ⟩ --- ℕ.*-monoʳ-≤ {!n ^ b!} {!!} ⟩
      (n ^ b) * n ^ ⌈log₂ c ⌉ ≡⟨ ℕ.^-distribˡ-+-* n b _ ⟨
      n ^ (b + ⌈log₂ c ⌉)
      ∎

c2+n^b<2^n : ∀ (c b : ℕ) → ∃[ n ] c * ((2 + n) ^ b) < 2 ^ n
c2+n^b<2^n c b with (cn^b<2^n (4 * c) b)
... | ℕ.suc ℕ.zero , s≤s () , _
... | (2+ n) , _ , ineq = n , ℕ.*-cancelˡ-< 4 _ _ (begin
  ℕ.suc (4 * (c * (2 + n) ^ b)) ≡⟨ cong ℕ.suc (ℕ.*-assoc 4 c _) ⟨
  ℕ.suc ((4 * c) * (2 + n) ^ b) ≤⟨ ineq ⟩
  2 ^ (2 + n) ≡⟨⟩
  2 * (2 * 2 ^ n) ≡⟨ ℕ.*-assoc 2 2 (2 ^ n) ⟨
  4 * 2 ^ n
  ∎)
  where
    open ℕ.≤-Reasoning

poly≤cn^b : ∀ P → ∃[ c ] ∃[ b ] ∀ n → .⦃ _ : NonZero n ⦄ → ⟦poly P ⟧[ n ] ≤ c * (n ^ b)
poly≤cn^b [] = 0 , (0 , λ n → z≤n)
poly≤cn^b ((c' , b') ∷ P) =
  let c , b , P≤cn^b = poly≤cn^b P in
  (c' + c) , b' ℕ.⊔ b , λ n →
    begin
    c' * n ^ b' + ⟦poly P ⟧[ n ] ≤⟨ ℕ.+-monoʳ-≤ _ (P≤cn^b n) ⟩
    c' * n ^ b' + c * n ^ b ≤⟨ ℕ.+-mono-≤ (ℕ.*-monoʳ-≤ c' (ℕ.^-monoʳ-≤ n (ℕ.m≤m⊔n b' b))) (ℕ.*-monoʳ-≤ c (ℕ.^-monoʳ-≤ n (ℕ.m≤n⊔m b' b))) ⟩
    c' * n ^ (b' ℕ.⊔ b) + c * n ^ (b' ℕ.⊔ b) ≡⟨ ℕ.*-distribʳ-+ _ c' c  ⟨
    (c' + c) * n ^ (b' ℕ.⊔ b)
    ∎
  where
    open ℕ.≤-Reasoning


k^n-faster : ∀ P → ∃[ n ] ⟦poly P ⟧[ 2 + n ] < k ^ n
k^n-faster P =
  let
    c , b , P≤cn^b = poly≤cn^b P
    n , c2n^b<2^n = c2+n^b<2^n c b
  in
  n , (begin
  ℕ.suc ⟦poly P ⟧[ 2 + n ] ≤⟨ ℕ.+-monoʳ-≤ 1 (P≤cn^b (2 + n)) ⟩
  ℕ.suc (c * (2 + n) ^ b) ≤⟨ c2n^b<2^n ⟩
  2 ^ n ≤⟨ ℕ.^-monoˡ-≤ n k≥2 ⟩
  k ^ n
  ∎)
  where
    open ℕ.≤-Reasoning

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

sink : ∀ {n} → Fin (2 + n)
sink {n} = (fromℕ (ℕ.suc n))
-- The transition function of a password dfa
--   states:
--   0 is the first state
--   1+n (Fin.suc (fromℕ (ℕ.suc n))) is the sink state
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
  ; (no _) → sink -- fromℕ (ℕ.suc n) -- sink state
  }

password-dfa-δ-suc : ∀ {n} → (a : A) → (w : Vec A n) → ∀ q i
                   → password-dfa-δ (a V.∷ w) (Fin.suc q) i ≡ Fin.suc (password-dfa-δ w q i)
password-dfa-δ-suc a V.[] q i = refl
password-dfa-δ-suc a (x V.∷ w) (Fin.suc q) i = refl
password-dfa-δ-suc a (x V.∷ w) Fin.zero i = refl

password-dfa : ∀ {n} → Vec A n → DFA
password-dfa {n} w = record
   --  states = elements of Fin (2 + n):
   -- 0 -> 1 -> ... -> n → 1+n
   { states = ℕ.suc (ℕ.suc n)
   ; q₀ = Fin.zero
   ; δ = λ q a → Fin.suc (password-dfa-δ w q a)
   ; accepts = accepting
   }

open DFA using (δ*; accepts) renaming (⟦Q_⟧ to L[_/_])

password-dfa-∷-δ* : ∀ {n} → (a : A) → (w : Vec A n) → ∀ q v
               → δ* (password-dfa (a V.∷ w)) (Fin.suc q) v ≡ Fin.suc (δ* (password-dfa w) q v)
password-dfa-∷-δ* a w _ [] = refl
password-dfa-∷-δ* a w q (i ∷ v) rewrite (password-dfa-δ-suc a w q i) = password-dfa-∷-δ* a w q' v
  where q' = Fin.suc (password-dfa-δ w q i)

L[password-dfa-∷] : ∀ {n} → (a : A) → (w : Vec A n) → ∀ q
               → L[ password-dfa (a V.∷ w) / (Fin.suc q) ] ≗ L[ password-dfa w / q ]
L[password-dfa-∷] a w q v = begin
  L[ [a∷w] / Fin.suc q ] v ≡⟨ DFA.⟦Q⟧-δ* [a∷w] (Fin.suc q) v ⟩
  accepts [a∷w] (δ* [a∷w] (Fin.suc q) v) ≡⟨ cong (accepts [a∷w]) (password-dfa-∷-δ* a w q v) ⟩
  accepts [a∷w] (Fin.suc (δ* [w] q v)) ≡⟨⟩
  accepts [w] (δ* [w] q v) ≡⟨ DFA.⟦Q⟧-δ* [w] q v ⟨
  L[ password-dfa w / q ] v
  ∎
  where
    [a∷w] = password-dfa (a V.∷ w)
    [w] = password-dfa (w)
    open ≡-Reasoning

password-dfa-sink : ∀ {n} → (w : Vec A n) → ∀ v → L[ password-dfa w / sink ] v ≡ false
password-dfa-sink V.[] [] = refl
password-dfa-sink V.[] (x ∷ v) = password-dfa-sink V.[] v
password-dfa-sink (a V.∷ w) v rewrite (L[password-dfa-∷] a w sink v) = password-dfa-sink w v

password-dfa-accepts-w : ∀ {n} → (w : Vec A n) → ⟦DFA password-dfa w ⟧ (V.toList w) ≡ true
password-dfa-accepts-w V.[] = refl
password-dfa-accepts-w (a V.∷ w) with (a Fin.≟ a)
... | (no a≢a) = ⊥-elim (a≢a refl)
... | (yes refl) =
      subst (_≡ true)
            (sym (L[password-dfa-∷] a w Fin.zero (V.toList w)))
            (password-dfa-accepts-w w)

password-dfa-accepts-only-w : ∀ {n} → (w : Vec A n) → ∀ v → ⟦DFA password-dfa w ⟧ v ≡ true → V.toList w ≡ v
password-dfa-accepts-only-w V.[] [] v∈L = refl
password-dfa-accepts-only-w V.[] (x ∷ v) xv∈L rewrite (password-dfa-sink V.[] v) = case xv∈L of λ ()
password-dfa-accepts-only-w (_ V.∷ w) [] ()
password-dfa-accepts-only-w (a V.∷ w) (i ∷ v) iv∈L with (a Fin.≟ i)
... | (no a≢i) =
      -- then we transition to sink state. so acceptance is a
      -- contradiction
      case subst (_≡ true) (password-dfa-sink (a V.∷ w) v) iv∈L of λ ()
... | (yes refl) = cong (a ∷_) (password-dfa-accepts-only-w w v v∈L)
  where
    v∈L : ⟦DFA password-dfa w ⟧ v ≡ true
    v∈L = subst (_≡ true) (L[password-dfa-∷] a w Fin.zero v) iv∈L

password-dfa-rejects-everything-else : ∀ {n} → (w : Vec A n) → ∀ v → V.toList w ≢ v → ⟦DFA password-dfa w ⟧ v ≡ false
password-dfa-rejects-everything-else w v w≢v with (⟦DFA password-dfa w ⟧ v) in eq
... | false = refl
... | true = ⊥-elim (w≢v (password-dfa-accepts-only-w w v eq))

password-dfa-rejects-other-lengths : ∀ {n} → (w : Vec A n) → ∀ v → length v ≢ n → ⟦DFA password-dfa w ⟧ v ≡ false
password-dfa-rejects-other-lengths {n} w v len[v]≢n with (⟦DFA password-dfa w ⟧ v) in eq
... | false = refl
... | true = ⊥-elim (len[v]≢n (subst (λ - → length - ≡ n) w≡v (V.length-toList w)))
  where
    w≡v : V.toList w ≡ v
    w≡v = password-dfa-accepts-only-w w v eq


record AT (n : ℕ) : Set where
  -- an adversarial teacher who keeps track of
  -- words of length n and can still defend
  -- for another r rounds
  constructor adv-teacher
  field
    words : List (V.Vec A n)

  len : ℕ
  len = length words

≢-cotrans : ∀ {b b' : Bool} → b ≡ false → b' ≡ true → b ≢ b'
≢-cotrans refl refl ()


module for-length (n : ℕ) where
  open AT

  -- teacher-correct : ∀ {ℓr : Level} {R : Set ℓr} {ℓ : Level} {X : Set ℓ} →
  mem-query : (st : AT n) → List A → Bool × AT n
  mem-query st w with (length w ℕ.≟ n)
  ... | yes refl  = false , adv-teacher (V.fromList w ∷ st .words)
  ... | no _  = false , adv-teacher (st .words)
  equiv-query : AT n → DFA → Maybe (AT n)
  equiv-query st dfa with dec-Vec n (λ w → ⟦DFA dfa ⟧ (V.toList w))
        -- if there is some word of length n accepted by the DFA
        -- then save it in our list
  ... | inj₁ (w , _) = just (adv-teacher (w ∷ st .words))
  ... | inj₂ _ = just st
  teacher : DFATeacher 0ℓ
  teacher = record
    { T = AT n
    ; st₀ = record
      { words = []
      }
    ; answer-member = mem-query
    ; answer-equiv = equiv-query
    }
  teacher-nat : Teacherδ (AT n)
  teacher-nat = Teacher.δ (DFATeacher⇒Teacher teacher)

  module with-learner {ℓr : Level} {R : Set ℓr} {ℓc : Level} {C : Set ℓc} (c : Learnerδ R C) where
    open Game DFALearning-Semantics teacher-nat c
    len[∷]<k^n : ∀ r (ℓ : List (Vec A n)) → (1 + r) + length ℓ < k ^ n
                                          → r + (1 + length ℓ) < k ^ n
    len[∷]<k^n r ℓ ineq =
                    (begin
                    ℕ.suc (r + (1 + length (ℓ))) ≡⟨ cong ℕ.suc (ℕ.+-suc r _) ⟩
                    ℕ.suc ((1 + r) + length (ℓ)) ≤⟨ ineq ⟩
                    k ^ n
                    ∎)
                    where open ℕ.≤-Reasoning

    game-lower-bound : ∀ r (t : AT n) (q : C)
                       → r + AT.len t < k ^ n
                       → Σ[ w ∈ Vec A n ] w ∉ AT.words t × still-possible (t , q) r (password-dfa w) 
    game-lower-bound ℕ.zero t q len[t]<k^n = w , w∉t , tt
      where
        w : Vec A n
        w = proj₁ (find-missing (AT.words t) len[t]<k^n)
        dfa[w] : DFA
        dfa[w] = password-dfa w
        w∉t : w ∉ (AT.words t)
        w∉t = proj₂ (find-missing (AT.words t) len[t]<k^n)
    game-lower-bound (ℕ.suc r) t q 1+r+t<k^n with (c q)
    ... | membership v next with (length v ℕ.≟ n)
    ...     | (no neq-len) =
              let
                w , w∉t , still-poss = game-lower-bound r t (next false) (ℕ.≤-<-trans (ℕ.m≤n+m _ 1) 1+r+t<k^n)
              in
              w , w∉t , password-dfa-rejects-other-lengths w v neq-len , still-poss
    ...     | (yes refl) =
              w , (λ w∈t → w∉v∷t (there w∈t))
                , password-dfa-rejects-everything-else w v w≢v
                , proj₂ (proj₂ IH)
              where
                t' = (adv-teacher (V.fromList v ∷ t .words))
                q' = next false
                opaque
                  IH : Σ[ w ∈ Vec A n ] w ∉ AT.words t' × still-possible (t' , q') r (password-dfa w)
                  IH = game-lower-bound r t' q' (len[∷]<k^n r (t .words) 1+r+t<k^n)

                w : Vec A n
                w = proj₁ IH
                w∉v∷t = proj₁ (proj₂ IH)
                w≢v : (V.toList w ≡ v) → ⊥
                w≢v toList[w]≡v = w∉v∷t (here (begin
                  w ≡⟨ V.fromList∘toList w ⟨
                  V.cast (V.length-toList w) (V.fromList (V.toList w))
                    ≡⟨ V.cast-fromList toList[w]≡v ⟩
                  V.fromList v
                  ∎))
                  where open ≡-Reasoning
    game-lower-bound (ℕ.suc r) t q 1+r+t<k^n | equivalence hyp ret q'
                     with dec-Vec n (λ w → ⟦DFA hyp ⟧ (V.toList w))
    ... | (inj₁ (v , v∈L[hyp])) =
          -- if the hypothesis accepts a word v of length n,
          -- then v distinguishes the hypothesis from our password dfa:
          w , ((λ w∈t → w∉v∷t (there w∈t))
            , (V.toList v , ≢-cotrans v∉L[pwdfa] v∈L[hyp]) , proj₂ (proj₂ IH))
          where
            t' = (adv-teacher (v ∷ t .words))
            opaque
              IH : Σ[ w ∈ Vec A n ] w ∉ AT.words t' × still-possible (t' , q') r (password-dfa w)
              IH = game-lower-bound r t' q' (len[∷]<k^n r (t .words) 1+r+t<k^n)
            w : Vec A n
            w = proj₁ IH
            w∉v∷t = proj₁ (proj₂ IH)
            w≢v : w ≢ v
            w≢v w≡v = w∉v∷t (here w≡v)
            toList[w]≢toList[v] : V.toList w ≢ V.toList v
            toList[w]≢toList[v] toL[w]≡toL[v] = w≢v (begin
              w ≡⟨ V.toList-injective refl v w (sym toL[w]≡toL[v]) ⟨
              V.cast refl v ≡⟨ V.cast-is-id refl v ⟩
              v
              ∎)
              where open ≡-Reasoning

            v∉L[pwdfa] : ⟦DFA password-dfa w ⟧ (V.toList v) ≡ false
            v∉L[pwdfa] =
              password-dfa-rejects-everything-else w (V.toList v) toList[w]≢toList[v]
    ... | (inj₂ ∀v→v∉L[hyp]) =
          -- if the hypothesis rejects any word of length n
          -- then w is the distinguishing word
          w , w∉t
            , (V.toList w , ≢-sym (≢-cotrans (∀v→v∉L[hyp] w) (password-dfa-accepts-w w)))
            , proj₂ (proj₂ IH)
          where
            t' = adv-teacher (t .words)
            opaque
              IH : Σ[ w ∈ Vec A n ] w ∉ AT.words t' × still-possible (t' , q') r (password-dfa w)
              IH = game-lower-bound r t' q' (ℕ.≤-<-trans (ℕ.m≤n+m _ 1) 1+r+t<k^n)
            w : Vec A n
            w = proj₁ IH
            w∉t = proj₁ (proj₂ IH)
      

-- Main theorem:
--
-- originally proven in Section 2.3 of:
-- Dana Angluin. Queries and concept learning.
-- Mach. Learn., 2(4):319–342, 1987. doi: 10.1007/BF00116828.
--
-- We show that for every polynomial P, there is a teacher
-- such that no learner can win the learning game with bound P.
-- Concretely: for every learner, there is some dfa (namely a password-dfa)
-- such that all answers by the teacher are consistent with this dfa.
--
-- The dfa has n + 2 states, where n is the length of the password
-- and any learner fails to learn the password dfa within P(n + 2)
-- queries.
thm-adversarial-teacher : ∀ {ℓc : Level} (P : Polynomial) →
   ∃[ teacher ] ∀ (learner : Learner ℓc)
    → ∃[ dfa ] learner can't-learn dfa from teacher within ⟦poly P ⟧[ DFA.states dfa ] rounds
thm-adversarial-teacher P =
  teacher , λ learner →
    let w , _ , still-poss =
          with-learner.game-lower-bound
            (Learner.δ learner)
            P[ 2 + n ]
            st₀
            (Learner.q₀ learner)
            P[2+n]<k^n
    in
    (password-dfa w) , still-poss
  where
    opaque
        bound : ∃[ n ] ⟦poly P ⟧[ 2 + n ] < k ^ n
        bound = k^n-faster P
    n : ℕ
    n = proj₁ bound
    P[_] = ⟦poly P ⟧[_]
    P[2+n]<k^n : P[ 2 + n ] + 0 < k ^ n
    P[2+n]<k^n = begin
      ℕ.suc (P[ 2 + n ] + 0) ≡⟨ cong ℕ.suc (ℕ.+-identityʳ _) ⟩
      ℕ.suc (P[ 2 + n ]) ≤⟨ proj₂ bound ⟩
      k ^ n
      ∎
      where open ℕ.≤-Reasoning
    st₀ : AT n
    st₀ = adv-teacher []
    0<k^n : 0 < k ^ n
    0<k^n = ℕ.m^n>0 k n
    open for-length n
