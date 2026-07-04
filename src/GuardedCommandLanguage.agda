{-# OPTIONS --safe #-}
open import Level using (Level; Setω)
open import Data.Sum
open import Function.Base using (id)
open import Relation.Nullary using (¬_)

module GuardedCommandLanguage where

private
  variable
    a b c d ¬d : Level
    A : Set a
    B : Set b
    C : Set c
    D : Set d
    ¬D : Set ¬d

data Guard : (A : Set a) (B : Set b) (C : Set c) → Setω where
  add-guard : (D ⊎ ¬D) → (D → C) → Guard A B C → Guard (¬D → A) B C
  final-guard : B → Guard C B C

syntax add-guard dec-A (λ x → on-A) remaining = x ← dec-A ⇒ on-A ▯ remaining

otherwise-syntax : (¬D → B) → (¬D → B)
otherwise-syntax f = f

syntax otherwise-syntax (λ ¬x → catch-¬x) = ¬x ⇒ catch-¬x
syntax final-guard f = otherwise f end-guard

eval-guard : Guard A B C → (B → A) → C
eval-guard (final-guard x) b2a = b2a x
eval-guard (add-guard (inj₁ d) on-D g) _ = on-D d
eval-guard (add-guard (inj₂ ¬d) _ g) b2a = eval-guard g (λ b → b2a b ¬d)

begin-guard : Guard B B C → C
begin-guard g = eval-guard g id

syntax begin-guard g = do-guard ▯ g

module guard-test (R : Set)
                  (A' : Set)
                  (B' : Set)
                  (C' : Set)
                  (A? : A' ⊎ ¬ A')
                  (B? : B' ⊎ ¬ B')
                  (C? : C' ⊎ ¬ C')
                  (on-A : A' → R)
                  (on-B : B' → R)
                  (on-C : C' → R)
                  (fallback : ¬ A' → ¬ B' → ¬ C' → R)
                  where
    guard : R
    guard =
      do-guard
      ▯ pa ← A? ⇒ on-A pa
      ▯ pb ← B? ⇒ on-B pb
      ▯ pc ← C? ⇒ on-C pc
      ▯ otherwise ¬a ⇒ ¬b ⇒ ¬c ⇒
        fallback ¬a ¬b ¬c
      end-guard

