{-# OPTIONS --safe #-}

open import Level as L

open import Data.List
open import Data.Product hiding (map)
open import Function.Base

open import Game-Basics

module Teacher-Characterization
       (F : Game-Type)
       (TeacherType : ∀ ℓ → Set (suc ℓ))
       (T : ∀ {ℓ} → TeacherType ℓ → Set ℓ)
       where

_==>_ : ∀ {ℓ} → List Set → (Y : Set ℓ) → Set ℓ
[] ==> Y = Y
(X ∷ cs) ==> Y = X → cs ==> Y

_[×]_ : ∀ {ℓ} → List Set → (Y : Set ℓ) → Set ℓ
[] [×] Y = Y
(x ∷ xs) [×] Y = x × (xs [×] Y)


record QuerySignature {ℓa} (Arg : Set ℓa) : Set (suc ℓa) where
  field
    inputs : List Arg
    outputs : List Arg

  -- type of constructors for 'total' queries
  TConstr : (Arg → Set) → Setω
  TConstr P =
    ∀ {ℓr : Level} {R : Set ℓr} {ℓ : Level} {X : Set ℓ} → 
      map P inputs ==> ((map P outputs ==> X) → F R X)
  -- type of projects for 'total' queries
  TProj : (Arg → Set) → Setω
  TProj P = ∀ {ℓ} (t : TeacherType ℓ) → (T t) → map P inputs ==> (map P outputs [×] T t)

data QueryType : Setω where
  total : (q : QuerySignature Set)
          → QuerySignature.TConstr q id
          → QuerySignature.TProj q id
          → QueryType

private
  Teacherδ : ∀ {ℓt : Level} (T : Set ℓt) → Setω
  Teacherδ T = ∀ {ℓr : Level} {R : Set ℓr} {ℓ : Level} {X : Set ℓ} → F R X → M R T X

-- translateTotalForward : (q : QuerySignature Set)
--                       -- → ∀ {ℓ} (T : Set ℓ)
--                       → QuerySignature.TConstr q id
--                       -- → Teacherδ T
--                       → QuerySignature.TProj q id
-- translateTotalForward q constr T s₀ = {!!}
