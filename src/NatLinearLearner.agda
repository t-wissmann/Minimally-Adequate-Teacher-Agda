{-# OPTIONS --safe #-}

open import Level

open import Data.Nat as ℕ hiding (_⊔_)
open import Data.Nat.Properties as ℕ
open import Data.Product
open import Data.Empty
open import Relation.Binary.PropositionalEquality -- using (_≡_; sym; refl)
open import Data.Sum
open import Relation.Binary.PropositionalEquality.Core using (cong; cong₂)
open import Data.Sum as ⊎
open import Data.Product.Base
open import Data.Product.Base as Σ
open import Function.Base renaming (_∘_ to _∘a_)
open import Data.Nat.Properties using (≤-reflexive; ≤-trans; <⇒≤)
open import Relation.Unary as Unary

open import Categories.Category using (_[_,_])

module NatLinearLearner  where

open import NatLearn (λ t → t)

record LinearLearner : Set where
  constructor lower-bound
  field
    lower-bound : ℕ

LinearLearnerProp : LinearLearner → Metadata
LinearLearnerProp (lower-bound l) =
  record
  { possible = λ truth → l ≤ truth
  ; steps = l
  ; in-time = λ truth l≤truth → l≤truth
  }

linearLearn : LinearLearner → LearnNat LinearLearner
linearLearn (lower-bound l) =
  bisect l l (≤-reflexive refl) λ
  { too-high → lower-bound 0 -- a contradiction anyway
  ; too-low → lower-bound (1 + l)
  }

linearLearn-correct : is-coalgebra-learner LinearLearner LinearLearnerProp linearLearn
linearLearn-correct (lower-bound l) truth l≤truth =
  record
  { step-bound = ≤-reflexive refl
  ; is-possible = λ
    { too-high l>truth → ⊥-elim (<⇒≱ l>truth l≤truth)
    ; too-low l<truth →
        record
        { step-bound = s≤s (≤-reflexive refl)
        ; is-possible = l<truth
        }
    }
  }
