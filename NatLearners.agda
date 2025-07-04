open import Level

open import Data.Nat hiding (_⊔_)
open import Data.Nat.Properties
open import Data.Product
open import Data.Empty
open import Categories.Category
open import Categories.Functor
open import Categories.Functor.Coalgebra
open import Agda.Builtin.Equality

module NatLearners where

𝒪[n] : ℕ → ℕ
𝒪[n] n = n

open import NatLearn 0ℓ 0ℓ 𝒪[n]

-- open Category (SteppedSets 𝒪[n])

record LinearLearner₀ : Set where
  field
    lower-bound : ℕ

LinearLearner : SteppedSet
LinearLearner = record
  { carrier = ℕ -- just remember the currently minimal possible value
  ; is-stepped = record
    { possible = λ min candidate → min ≤ candidate
    ; steps = λ min → min
    ; in-time = λ b k b≤k → b≤k
    }
  }

linear-learn : F-Coalgebra LearnF
linear-learn = record
  { A = LinearLearner
  ; α = record
    { to = λ cur-min → guess (natQuery cur-min cur-min ℕ.zero (ℕ.suc cur-min))
    ; is-stepped-map = record
      { pred-⊆ = λ {min} {n} (m≤n : min ≤ n) →
        record
        { if-lower-pred = λ n<hyp → ⊥-elim (<⇒≱ n<hyp m≤n)
        ; if-lower-steps = λ n<hyp → ⊥-elim (<⇒≱ n<hyp m≤n)
        ; if-equal-steps = λ { refl  → ≤-reflexive  refl }
        ; if-higher-pred = λ n>hyp → n>hyp
        ; if-higher-steps = λ n>hyp → s≤s (≤-reflexive refl)
        }
      ; steps-≤ = λ min → ≤-reflexive refl
      }
   }
  }

-- -- linear-learn : LinearLearner → LearnNat LinearLearner
-- -- linear-learn record { lower-bound = lb } = guess (
-- --     record {
-- --       guess = lb ;
-- --       if-lower = lb+1 ;
-- --       if-higher = lb+1 })
-- --   where
-- --     lb+1 : LinearLearner
-- --     lb+1 = record { lower-bound = ℕ.suc lb }
--
--
-- -- the linear learner only maintains
-- -- a lower bound, which means that the
-- -- unknown number cannot be below this bound.
-- linear-learn : F-Coalgebra LearnF
-- linear-learn = record {
--   A = record
--     {carrier = ℕ
--     ; _⊢_∋_ = _≤_ -- λ min n → min ≤ n
--     }
--   ; α = (λ hyp → guess (natQuery hyp ℕ.zero (ℕ.suc hyp)))
--         ,
--         λ {hyp} {n} hyp≤n → (λ hyp<n → ⊥-elim (≤⇒≯ hyp≤n hyp<n)) , λ n>hyp → n>hyp
--   }
--   where open NatQuery
