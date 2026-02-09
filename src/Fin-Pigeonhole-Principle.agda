{-# OPTIONS --safe  #-}

open import Level using (Level; 0ℓ)
import Level as Level
open import Data.Nat
open import Data.Sum
open import Data.Fin as Fin using (Fin)
open import Data.Empty
open import Data.List
open import Data.Vec as V using (Vec)
import Data.Vec.Properties as V
open import Data.List as L
import Data.Nat.Properties as ℕ
open import Data.Product
open import Function.Base
open import Relation.Binary.PropositionalEquality
open import Data.List.Relation.Unary.Any using (Any)
open import Relation.Nullary.Decidable

open import Data.List.Membership.Propositional

module Fin-Pigeonhole-Principle  where

private
  variable
    ℓ : Level
    A : Set ℓ

VΣ : { k : ℕ } → (A → ℕ) →  Vec A k → ℕ
VΣ A→ℕ vec = V.sum (V.map A→ℕ vec)

VΣ-suc : { k : ℕ } → (f : A → ℕ) → (cons : A → A) → (cons+1 : ∀ {a} → f (cons a) ≡ suc (f a)) → (list : Vec A k) (i : Fin k) → VΣ f (list V.[ i ]%= cons) ≡ suc (VΣ f list)
VΣ-suc f cons cons+1 (x V.∷ list) (Fin.zero) = cong₂ _+_ cons+1 refl
VΣ-suc f cons cons+1 (x V.∷ list) (Fin.suc i) =
  begin
  VΣ f ((x V.∷ list) V.[ Fin.suc i ]%= cons) ≡⟨⟩
  f x + (VΣ f (list V.[ i ]%= cons)) ≡⟨ cong (_ +_) (VΣ-suc f cons cons+1 (list) _) ⟩
  f x + suc (VΣ f list) ≡⟨ ℕ.+-suc (f x) _ ⟩
  suc (VΣ f (x V.∷ list))
  ∎
  where
    open ≡-Reasoning

split-buckets : {k : ℕ} → List ((Fin k) × A) → Vec (List A) k
split-buckets [] = V.replicate _ []
split-buckets ((hd , tl) ∷ xs) = V.updateAt (split-buckets xs) hd (tl L.∷_)

split-buckets-∈ : {k : ℕ} → (list : List ((Fin k) × A)) → {h : Fin k} {t : A} → (h , t) ∈ list → t ∈ V.lookup (split-buckets list) h
split-buckets-∈ [] ()
split-buckets-∈ ((h , t) ∷ xs) {_} {_} (Any.here refl) = subst (t ∈_) (sym (V.lookup∘updateAt h {t ∷_} (split-buckets xs)))
                                                          (Any.here refl)
split-buckets-∈ ((x , tl) ∷ xs) {h} {t} (Any.there h,t∈xs) with (h Fin.≟ x)
... | no h≢x = subst (t ∈_) (sym (V.lookup∘updateAt′ h x h≢x (split-buckets xs))) (split-buckets-∈ xs h,t∈xs)
... | yes refl = subst (t ∈_) (sym (V.lookup∘updateAt h (split-buckets xs))) (Any.there (split-buckets-∈ xs h,t∈xs))

split-buckets-length : {k : ℕ} → {list : List ((Fin k) × A)} → VΣ L.length (split-buckets list) ≡ L.length list
split-buckets-length {k = zero} {list = []} = refl
split-buckets-length {k = suc k} {list = []} = split-buckets-length {k = k} {list = []}
split-buckets-length {k = k} {list = (hd , tl) ∷ xs} =
  begin
  VΣ length (split-buckets ((hd , tl) ∷ xs)) ≡⟨⟩
  VΣ length ((split-buckets xs) V.[ hd ]%= (tl L.∷_)) ≡⟨ VΣ-suc L.length ((tl ∷_)) refl (split-buckets xs) hd ⟩
  1 + (VΣ length (split-buckets xs)) ≡⟨ cong suc (split-buckets-length {list = xs}) ⟩
  1 + length xs
  ∎
  where
    open ≡-Reasoning

-- find-missing : {k n : ℕ} → (list : List (Vec (Fin k) n)) → length list < k ^ n → ∃[ w ] w ∉ list
-- find-missing {n = zero} [] len<k^n = V.[] , λ ()
-- find-missing {n = zero} (x ∷ xs) (s≤s ())
-- find-missing {n = suc n} xs len<k^n = {!!}
