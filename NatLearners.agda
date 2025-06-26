open import Level

open import Data.Nat hiding (_⊔_)
open import Data.Nat.Properties
open import Data.Product
open import Data.Empty
open import NatLearn 0ℓ 0ℓ
open import Categories.Category
open import Categories.Functor
open import Categories.Functor.Coalgebra

module NatLearners where

-- open LearnNat
-- open NatQuery
open Category Sets/2^ℕ

record LinearLearner : Set where
  field
    lower-bound : ℕ

-- linear-learn : LinearLearner → LearnNat LinearLearner
-- linear-learn record { lower-bound = lb } = guess (
--     record {
--       guess = lb ;
--       if-lower = lb+1 ;
--       if-higher = lb+1 })
--   where
--     lb+1 : LinearLearner
--     lb+1 = record { lower-bound = ℕ.suc lb }


-- the linear learner only maintains
-- a lower bound, which means that the
-- unknown number cannot be below this bound.
linear-learn : F-Coalgebra LearnF
linear-learn = record {
  A = record
    {carrier = ℕ
    ; _⊢_∋_ = _≤_ -- λ min n → min ≤ n
    }
  ; α = (λ hyp → guess (natQuery hyp ℕ.zero (ℕ.suc hyp)))
        ,
        λ {hyp} {n} hyp≤n → (λ hyp<n → ⊥-elim (≤⇒≯ hyp≤n hyp<n)) , λ n>hyp → n>hyp
  }
  where open NatQuery
