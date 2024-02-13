{-# OPTIONS --safe  #-}

open import Level
open import Data.Nat
open import Data.Maybe hiding (_>>=_)
import Data.Maybe as Maybe
import Data.Maybe.Relation.Unary.Any as Maybe-Any
open import Data.Sum
open import Data.List
import Data.List as List
open import Data.List.Properties as List
open import Data.List.NonEmpty
import Data.List.NonEmpty as List⁺
open import Data.List.Base
import Data.List.Base as L
open import Function.Base
open import Data.Product
import Data.Product as Prod
open import Agda.Builtin.Equality
open import Relation.Binary
open import Relation.Nullary
open import Relation.Binary.PropositionalEquality.Core
open import Relation.Binary.PropositionalEquality
open import Data.List.Relation.Binary.Prefix.Heterogeneous using (Prefix)
open import Data.List.Membership.Propositional
import Data.List.Membership.Propositional as ListMem
open import Data.List.Membership.Propositional.Properties
open import Data.List.Relation.Unary.All as List
open import Data.List.Relation.Unary.Any as List
import Relation.Unary as Unary
import Relation.Binary as Binary
open import Relation.Nullary.Decidable.Core

open import Auxiliary-Definitions

module Learner.L-Sharp {ℓ : Level} (I O : Set ℓ)
                       (_≟_ : DecidableEquality I)
                       (_≟o_ : DecidableEquality O)
                       (list-I : List I)
                       (list-I-complete : ∀ i → i ∈ list-I) where

open import Mealy I O
open import Learning-Types (List⁺ I) O Mealy-Machine Mealy-Machine Mealy-Machine.⟦_⟧+

ObsTree : Set ℓ
ObsTree = List I ⇀ O

_≟l_ : DecidableEquality (List I)
_≟l_ = ≡-dec _≟_

add-observation : List I → O → ObsTree → ObsTree
add-observation i o tree = λ x →
    case (i ≟l x) of λ
    { (yes _) → just o
    ; (no _) → tree x
    }

check-entry : (w : List I) → (List I × O) → Set ℓ
check-entry w = λ { (v , o) → w ≡ v }
check-entry-dec : (w : List I) → Unary.Decidable (check-entry w)
check-entry-dec w (v , _) with (w ≟l v)
... | (yes x) rewrite x = yes refl
... | (no x) = no x

ex-degenerate : (w vz wz : List I) → Dec (∃[ z ] z ≡ vz × w ++ z ≡ wz)
ex-degenerate w vz wz with ((w ++ vz) ≟l wz)
... | (yes eq) rewrite eq = yes (vz , (refl , eq))
... | (no ineq) = no (λ { (z , (eq1 , eq2)) → ineq (subst _ eq1 eq2) })

common-suffix-dec : (v w vz wz : List I) → Dec (∃[ z ] v ++ z ≡ vz × w ++ z ≡ wz)
common-suffix-dec [] [] vz wz with (vz ≟l wz)
... | (yes proof) rewrite proof = yes (wz , refl , refl)
... | (no ineq) = no (λ { (z , (z≡vz , z≡wz)) → ineq (trans (sym z≡vz) z≡wz)})
common-suffix-dec [] w vz wz = ex-degenerate w vz wz
common-suffix-dec v [] vz wz =
  map′ (Prod.map₂ Prod.swap) (Prod.map₂ Prod.swap)
    (ex-degenerate v wz vz)
common-suffix-dec (v1 ∷ v) w [] wz = no (λ ())
common-suffix-dec (v1 ∷ v) w (v2 ∷ vz) wz with (v1 ≟ v2)
... | (yes proof) rewrite proof =
      map′ (Prod.map₂ (Prod.map₁ (cong _)))
           (Prod.map₂ (Prod.map₁ λ { refl → refl }))
           (common-suffix-dec v w vz wz)
... | (no ineq) = no (λ { (z , (refl , _))→ ineq refl})

find-entry : (entries : List (List I × O)) → (w : List I) → Dec (∃[ o ] (w , o) ∈ entries)
find-entry [] w = no (λ ())
find-entry ((w' , o) ∷ entries) w with (check-entry-dec w (w' , o))
... | yes eq rewrite eq = yes (o , (here refl))
... | no hd with (find-entry entries w)
...         | yes (o , bc) = yes (o , (there bc))
...         | no tl = no λ
                      { (_ , here refl) → hd refl
                      ; (o , there tl') → tl (o , tl')
                      }

record L#-State : Set ℓ where
  field
    all-observations : List (List I × O)
    base : List (List I)

  observe : List I → Maybe O
  observe w = case (dec-to-sum (find-entry all-observations w)) of λ
    { (inj₁ (o , _)) → just o
    ; (inj₂ _) → nothing
    }

  -- apartness relation in the observation tree. It is crucial
  -- that the witness is non-empty.
  _⊢_#_ : List⁺ I → List I → List I → Set ℓ
  z ⊢ v # w =
      partial (observe (v ++ List⁺.toList z)) returns vz and
      partial (observe (w ++ List⁺.toList z)) returns wz and
      (vz ≢ wz)

  _#_ : List I → List I → Set ℓ
  v # w = ∃[ z ](z ⊢ v # w)

  field
    prefix-closed : All (λ w → ∀ v → Prefix _≡_ v w → v ∈ base) base
    base-distinct : All (λ w → All (λ v → v ≡ w ⊎ v # w) base) base

module SetM where
  _>>=_ : ∀ {a b c : Level} {A : Set c} → ((A → Set a) → Set b) → (A → Set a) → Set b
  _>>=_ f x = f x


module L#-dec (st : L#-State) where
  open L#-State st

  _#'_ : List I → List I → Set ℓ
  v #' w =
    let open SetM in do
    (vz , o) <- flip Any all-observations
    (wz , o') <- flip Any all-observations
    o ≢ o' × (Σ[ z ∈ List⁺ I ]((v ++ List⁺.toList z ≡ vz) × (w ++ List⁺.toList z ≡ wz)))

  -- #⇒#' : _#_ ⇒ _#'_
  -- #⇒#' {v} {w} (z , prop) = {!!}

  -- #'⇒# : _#'_ ⇒ _#_
  -- #'⇒# {v} {w} (here {vz , o} (here {wz , o'} (o≢o' , (z , (eq-vz , eq-wz) )))) =
  --   subst _ (sym eq-vz)
  --     (subst _ (sym eq-wz) (z , {!!}))
  --   -- subst _ (eq-vz) (z , {!!})
  -- #'⇒# {v} {w} (here (there px)) = {!!}
  -- #'⇒# {v} {w} (there z) = {!!}

  -- #⇒#' : _#_ ⇒ _#'_
  -- #⇒#' {v} {w} (z , prop) = {!List.any? (check-entry-dec w)!}

  -- #'-dec : Binary.Decidable _#'_
  -- #'-dec v w = flip any? all-observations (λ { (vz , o) →
  --              flip any? all-observations (λ { (wz , o') →
  --              ¬? (o ≟o o') ×-dec common-suffix-dec v w vz wz
  --              }) })
  -- is-isolated : List I → I → Set ℓ
  -- is-isolated b i = All (λ b' → (b L.∷ʳ i) #' b') base

  -- is-isolated-dec : Binary.Decidable is-isolated
  -- is-isolated-dec b i = flip all? base (#'-dec (b L.∷ʳ i))

  isolated : Set ℓ
  isolated =
    let open SetM in do
    -- there is an isolated frontier state if there is a basis state
    b <- flip Any base
    -- and an input
    i <- flip Any list-I
    -- such that b ∷ʳ i is apart from all basis states b'
    b' <- flip All base
    ((b L.∷ʳ i) #' b')

  -- -- spelled out explicitly:
  -- isolated' : Set ℓ
  -- isolated' = flip Any base (λ b →
  --            flip Any list-I (λ i →
  --              is-isolated b i
  --            ))
  -- isolated-same : isolated ≡ isolated'
  -- isolated-same = refl

init-L# : L#-State
init-L# = record
  { all-observations = []
  ; base = [] ∷ []
  ; prefix-closed = (λ {[] Prefix.[] → here refl } ) ∷ []
  ; base-distinct = ((inj₁ refl) ∷ []) ∷ []
  }

-- L#-coalgebra : L#-State → LearnQuery L#-State
-- L#-coalgebra st = {!!}
