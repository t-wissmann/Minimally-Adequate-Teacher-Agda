{-# OPTIONS --safe #-}

-- Counter structure for counting queries
-- in the MAT framework for automata (Mealy, Moore, DFA)
open import Level
open import Data.Nat
open import Game-Basics

module MAT-Query-Counter where

record MAT-Counter : Set where
  field
    -- number of membership/output queries
    #MQ : ℕ
    -- number of equivalence queries
    #EQ : ℕ

#MQ++ : MAT-Counter
#MQ++ = record { #MQ = 1 ; #EQ = 0 }

#EQ++ : MAT-Counter
#EQ++ = record { #MQ = 0 ; #EQ = 1 }

_+mat_ : MAT-Counter → MAT-Counter → MAT-Counter
_+mat_ c1 c2 =
  let h f = (f c1) + (f c2) in
  MAT-Counter.constructor (h MAT-Counter.#MQ) (h MAT-Counter.#EQ)

mkMAT-Counter : ∀ {F : Game-Type}
                → ({ℓr : Level} {R : Set ℓr} {ℓ : Level} {X : Set ℓ} → F R X → MAT-Counter)
                → Query-Counter F
mkMAT-Counter #F = record
  { Counter = MAT-Counter
  ; _+ᶜ_ = _+mat_
  ; #F = #F
  ; 0ᶜ = record { #MQ = 0 ; #EQ = 0 }
  }

-- record Query-Counter (F : Game-Type) : Setω where
