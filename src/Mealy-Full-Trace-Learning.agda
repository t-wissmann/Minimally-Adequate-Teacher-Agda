{-# OPTIONS --safe #-}

open import Level

open import Data.Empty
open import Data.List as L
open import Data.Nat using (ℕ; _≤_)
open import Data.Bool using (true)
open import Data.Product hiding (map)
open import Data.Maybe hiding (map)
open import Data.Sum hiding (map)
open import Data.Unit
open import Data.Vec using (Vec)
import Data.Vec as V
open import Function.Base using (case_of_; id)
open import Relation.Binary.PropositionalEquality hiding ([_])
open import MAT-Query-Counter
-- 
module Mealy-Full-Trace-Learning (I : Set Level.0ℓ) (O : Set Level.0ℓ)  where

open import Mealy I O

data F {ℓr : Level} (R : Set ℓr) {ℓ : Level} (X : Set ℓ) : Set (ℓ ⊔ ℓr) where
  -- the output query sends an input words to an output word of the same length
  output : ∀ {n} → (w : Vec I n) → (next : Vec O n → X) → F R X
  -- the equivalence query sends a Mealy Machine and a possible outcome R of the
  -- entire and receives a counterexample as an i/o-sequence
  equivalence : Mealy-Machine → (ret : R) → (next : List (I × O) → X) → F R X


-- the concept class consists of Mealy machines and the length
-- of the longest counter-example
𝔻 : Set
𝔻 = Mealy-Machine × ℕ

open import Game-Definitions 𝔻 F

module _ {ℓr : Level} {R : Set ℓr} where
  open Mealy-Machine using (⟦_⟧*; ⟦_⟧ⁿ)
  ⟦F_⟧ : {ℓ : Level} {X : Set ℓ} → F R X → F R ((𝔻 → Set) × X)
  ⟦F output w next ⟧ = output w (λ o → (λ {(M , m) → ⟦ M ⟧ⁿ w ≡ o}) , (next o))
  ⟦F equivalence hyp ret next ⟧ = equivalence hyp ret λ w → (λ { (M , m) →
    -- the hidden Mealy machine matches the i/o sequence
    ⟦ M ⟧* (map proj₁ w) ≡ map proj₂ w
    ×
    -- and the hypothesis mismatches matches the i/o sequence
    ⟦ hyp ⟧* (map proj₁ w) ≢ (map proj₂ w)
    ×
    -- and m is an upper bound for the counter example:
    length w ≤ m
    }), (next w)
  
  -- The datatype F allows the map operations of functors:
  F-map :  {ℓ ℓ'  : Level} {X : Set ℓ} {Y : Set ℓ'} → (f : X → Y) → F R X → F R Y
  F-map f (output w next) = output w (λ x → f (next x))
  F-map f (equivalence hyp ret next) = equivalence hyp ret λ x → f (next x)
 
  -- If we project away the predicate of the semantics, we obtain the original query:
  proj₂∘⟦F⟧ : ∀  {ℓ : Level} {X : Set ℓ} {query : F R X} → F-map proj₂ (⟦F query ⟧) ≡ query
  proj₂∘⟦F⟧ {query = output w next} = refl
  proj₂∘⟦F⟧ {query = equivalence x ret next} = refl
 
  -- The following is a property stating every successor state in a query satisfies the
  -- predicate P:
  _⊧F∀_ : {ℓ ℓ' : Level} {X : Set ℓ} → F R X → (P : X → Set ℓ') → Set ℓ'
  output w next ⊧F∀ P = ∀ b → P (next b)
  equivalence x ret next ⊧F∀ P = ∀ w → P (next w)

  -- If every successor state satisfies P, then we can pull this predicate into the query:
  F∀-elim : {ℓ ℓ' : Level} {X : Set ℓ} → (query : F R X) → {P : X → Set ℓ'} → query ⊧F∀ P → F R (Σ X P)
  F∀-elim (output w next) q⊧P = output w (λ b → next b , q⊧P b)
  F∀-elim (equivalence hyp ret next) q⊧P = equivalence hyp ret λ w → (next w) , (q⊧P w)

  -- And if we project the predicate away, we again obtain the original query:
  proj₁∘F∀elim : {ℓ ℓ' : Level} {X : Set ℓ} → {query : F R X} → {P : X → Set ℓ'} → (res : query ⊧F∀ P) → F-map proj₁ (F∀-elim query res) ≡ query
  proj₁∘F∀elim {query = output w next} _ = refl
  proj₁∘F∀elim {query = equivalence x ret next} _ = refl

open TeacherNaturality F-map


Mealy-Full-Trace-Learning-Semantics : GameSemantics
Mealy-Full-Trace-Learning-Semantics = record
  { F-map = F-map
  ; ⟦F_⟧ = ⟦F_⟧
  ; proj₂∘⟦F⟧ = proj₂∘⟦F⟧
  ; _⊧F∀_ = _⊧F∀_
  ; F∀-elim = F∀-elim
  ; proj₁∘F∀elim = proj₁∘F∀elim
  ; counter = mkMAT-Counter λ { (output w next) → #MQ++ ; (equivalence x ret next) → #EQ++ }
  }

-- The explicit definition of a teacher for the Mealy learning game:
record MealyTeacher (ℓt : Level) : Set (Level.suc ℓt) where
  field
    -- 1. an internal set of states
    T : Set ℓt
    st₀ : T
    answer-output : T → ∀ {n} → Vec I n → Vec O n × T
    answer-equiv : T → Mealy-Machine → Maybe (List (I × O) × T)


module ExplicitConversion where
  Teacher⇒MealyTeacher : ∀ {ℓt} (t : Teacher ℓt) → MealyTeacher ℓt
  Teacher⇒MealyTeacher t = record
    { T = T
    ; st₀ = st₀
    ; answer-output = λ st w →
        case δ {R = ⊥} (output w id) st of λ
        { (inj₂ (st' , w)) → w , st'}
    ; answer-equiv = λ st hyp →
        case δ {R = ⊤} (equivalence hyp tt id) st of λ
        { (inj₁ tt) → nothing
        ; (inj₂ (st' , w)) → just (w , st')
        }
    }
    where open Teacher t

open import Teacher-Characterization F MealyTeacher

-- the query types here:
-- <*MealyIndexedMQ>
MQ = Total+Indexed ([ Vec I ] ==I/O-Spec==> [ Vec O ])
EQ = Partial ([ Mealy-Machine ] ==I/O-Spec==> [ List (I × O) ])
-- </MealyIndexedMQ>

Teacher⇒MealyTeacher : ∀ {ℓt} (t : Teacher ℓt)
                     → MealyTeacher ℓt
Teacher⇒MealyTeacher t = record
  { T = T
  ; st₀ = st₀
  ; answer-output = Yoneda δ MQ output
  ; answer-equiv = Yoneda δ EQ equivalence
  }
  where open Teacher t using (T; st₀; δ)

module Concrete⇒Nat {ℓt} (teacher : MealyTeacher ℓt) where
  open MealyTeacher teacher
  mkTeacherδ : Teacherδ T
  mkTeacherδ (output w next) =
    Yoneda⁻¹ T MQ answer-output w next
  mkTeacherδ (equivalence hyp ret next) =
    Yoneda⁻¹ T EQ answer-equiv hyp ret next

  mkTeacherδ-natural : TeacherIsNatural mkTeacherδ
  mkTeacherδ-natural f (output w next) = λ _  → refl
  mkTeacherδ-natural f (equivalence hyp _ _) st with (answer-equiv st hyp)
  ... | just _ = refl
  ... | nothing = refl

mkTeacher : ∀ {ℓt} (teacher : MealyTeacher ℓt) → Teacher ℓt
mkTeacher t = record
  { T = T
  ; st₀ = st₀
  ; teacher-on = record { δ = mkTeacherδ ; natural = mkTeacherδ-natural }
  }
  where
    open MealyTeacher t
    open Concrete⇒Nat t

open ExplicitWinningConditions Mealy-Full-Trace-Learning-Semantics F-map MealyTeacher mkTeacher public
