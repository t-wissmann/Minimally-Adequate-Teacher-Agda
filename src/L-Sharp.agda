{-# OPTIONS --safe #-}

open import Level using (0ℓ)
open import Relation.Binary using (DecidableEquality)
open import Relation.Binary.PropositionalEquality

open import Finite

module L-Sharp (I O : Set)
                         (_≟_ : DecidableEquality I)
                         (_≟o_ : DecidableEquality O)
                         (fin-I : FiniteType I)
                         where

-- L#'s internal state:
open import L-Sharp.State I O _≟_ _≟o_ fin-I public

-- Main loop of the algorithm
open import L-Sharp.Algorithm I O _≟_ _≟o_ fin-I public

-- Hypothesis construction
open import L-Sharp.Hypothesis I O _≟_ _≟o_ fin-I public

-- Correctness: interplay between possible hidden Mealy machines
-- and the time bound
open import L-Sharp.Correctness I O _≟_ _≟o_ fin-I public

-- Proof that the algorithm's step preserve the time bound
open import L-Sharp.Stepping I O _≟_ _≟o_ fin-I public
