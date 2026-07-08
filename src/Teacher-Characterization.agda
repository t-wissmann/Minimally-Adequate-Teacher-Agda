{-# OPTIONS --safe #-}

open import Level as L

open import Data.Empty
open import Data.Unit
open import Data.List
open import Data.Sum hiding (map)
open import Data.Product hiding (map)
open import Function.Base

open import Game-Basics

module Teacher-Characterization
       (F : Game-Type)
       (TeacherType : ∀ ℓ → Set (suc ℓ))
       (projT : ∀ {ℓ} → TeacherType ℓ → Set ℓ)
       where

infix 4 _==>_
_==>_ : ∀ {ℓ} → List Set → (Y : Set ℓ) → Set ℓ
[] ==> Y = Y
(X ∷ cs) ==> Y = X → cs ==> Y

_==>-∘_ : ∀ {ℓ ℓ'} → (args : List Set) → {Y : Set ℓ} {Y' : Set ℓ'} → (Y → Y') → (args ==> Y) → (args ==> Y')
([] ==>-∘ f) g = f g
((X ∷ XS) ==>-∘ f) g = λ (x : X) → (XS ==>-∘ f) (g x)

_[×]_ : ∀ {ℓ} → List Set → (Y : Set ℓ) → Set ℓ
[] [×] Y = Y
(x ∷ xs) [×] Y = x × (xs [×] Y)

[×]-map : ∀ {ℓ} {Y : Set ℓ} {ℓ'} {Y' : Set ℓ'} → {Args : List Set} → (Y → Y') → (Args [×] Y) → (Args [×] Y')
[×]-map {Args = []} f = f
[×]-map {Args = (X ∷ XS)} f (x , xs) = x , [×]-map f xs

-- idₙ-curried : ∀ {ℓ} → (Args : List Set) → (Y : Set ℓ) → (Args ==> (Y → Args [×] Y))
-- idₙ-curried [] Y = λ z → z
-- idₙ-curried (X ∷ XS) Y = λ x → (XS ==>-∘ λ g y → x , g y) (idₙ-curried XS Y)

idₙ-curried : (Args : List Set) → (Args ==> (Args [×] ⊤))
idₙ-curried [] = tt
idₙ-curried (X ∷ XS) = λ x → (XS ==>-∘ (x ,_)) (idₙ-curried XS)

record QueryType {ℓa} (Arg : Set ℓa) : Set (suc ℓa) where
  field
    inputs : List Arg
    outputs : List Arg

  -- type of constructors for 'total' queries
  TConstr : (Arg → Set) → Setω
  TConstr P =
    ∀ {ℓr : Level} {R : Set ℓr} {ℓ : Level} {X : Set ℓ} → 
      map P inputs ==> ((map P outputs ==> X) → F R X)
  -- type of projects for 'total' queries
  TProj : ∀ {ℓ} → Set ℓ → (Arg → Set) → Set ℓ
  TProj T P = T → map P inputs ==> (map P outputs [×] T)

data QuerySignature : Setω where
  total : (q : QueryType Set)
          → QueryType.TConstr q id
          → ∀ {ℓ} (T : Set ℓ) → QueryType.TProj q T id
          → QuerySignature

private
  Teacherδ : ∀ {ℓt : Level} (T : Set ℓt) → Setω
  Teacherδ T = ∀ {ℓr : Level} {R : Set ℓr} {ℓ : Level} {X : Set ℓ} → F R X → M R T X

nat2concrete : ∀ {ℓ} (QT : Set ℓ)
               → Teacherδ QT
               → (q : QueryType Set)
               → QueryType.TConstr q id
               → QueryType.TProj q QT id
nat2concrete {ℓ} QT δ q constr st =
  ((map id inputs) ==>-∘ λ x →
    case δ {R = ⊥} (x (idₙ-curried (map id outputs))) st of λ
    { (inj₂ (st' , o-vec)) → [×]-map {Args = map id outputs} (λ {tt → st'} ) o-vec
    } 
  ) (constr {R = ⊥} {X = map id outputs [×] ⊤})
  where open QueryType q

