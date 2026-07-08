{-# OPTIONS --safe #-}

open import Level as L

open import Data.Empty
open import Data.List.NonEmpty using (List⁺)
open import Data.List using (_∷_; []; [_]; List; map)
import Data.List.NonEmpty as L⁺
open import Data.Nat
open import Data.Bool hiding (T; _≤_)
open import Data.Product hiding (map)
open import Data.Maybe hiding (map)
open import Data.Sum hiding (map)
open import Data.Unit
open import Data.Vec using (Vec)
import Data.Vec as V
open import Function.Base using (case_of_; id; _$_)
open import Relation.Binary.PropositionalEquality hiding ([_])
-- 
module Mealy-Last-CE-Size-Learning (I : Set L.0ℓ) (O : Set L.0ℓ)  where

open import Mealy I O

-- In contrast to the game of MealyLearning/Mealy-CE-Size-Learning, a
-- membership query sends a non-empty input word and receives only the
-- *last* output symbol (not the entire output word):
data F {ℓr : Level} (R : Set ℓr) {ℓ : Level} (X : Set ℓ) : Set (ℓ L.⊔ ℓr) where
  -- the membership query sends a non-empty input word w and receives the
  -- last output symbol of the secret machine's run on w:
  membership : ∀ (w : List⁺ I) → (next : O → X) → F R X
  -- the equivalence query sends a Mealy machine and a possible outcome R
  -- of the entire game and receives a counterexample
  equivalence : Mealy-Machine → (ret : R) → (next : List⁺ I → X) → F R X

-- An element of the concept domain is a mealy machine together
-- with the length m of the longest counter example.
open import Game-Definitions (Mealy-Machine × ℕ) F public

module _ {ℓr : Level} {R : Set ℓr} where
  open Mealy-Machine using (⟦_⟧*; ⟦_⟧+)
  -- The semantics of a query 'F X' annotates each successor state in X
  -- with a predicate on Mealy machines reporting the information obtained from the query.
  -- This means that in the respective successor state after a query, we can assume
  -- that the hidden number satisfies the predicate.
  ⟦F_⟧ : {ℓ : Level} {X : Set ℓ} → F R X → F R ((Mealy-Machine × ℕ → Set) × X)
  -- The semantics of the membership query is: when the query w : List⁺ I
  -- is sent to an output symbol o : O, then o is the output of the last
  -- transition of w
  ⟦F membership w next ⟧ = membership w (λ o → (λ { (M , _) → ⟦ M ⟧+ w ≡ o }) , (next o))
  -- The semantics of the equivalence query: when receiving the
  -- counter example w, it means that the secret machine M sends w
  -- to a different *last* output than the hypothesis 'hyp' and that
  -- w has length of at most m, because m is the length
  -- of the longest counter example
  ⟦F equivalence hyp ret next ⟧ = equivalence hyp ret λ w →
     (λ { (M , m) → ⟦ M ⟧+ w ≢ ⟦ hyp ⟧+ w × L⁺.length w ≤ m})
     , (next w)
  
  -- The datatype F allows the map operations of functors:
  F-map :  {ℓ ℓ'  : Level} {X : Set ℓ} {Y : Set ℓ'} → (f : X → Y) → F R X → F R Y
  F-map f (membership w next) = membership w (λ x → f (next x))
  F-map f (equivalence hyp ret next) = equivalence hyp ret λ x → f (next x)
 
  -- If we project away the predicate of the semantics, we obtain the original query:
  proj₂∘⟦F⟧ : ∀  {ℓ : Level} {X : Set ℓ} {query : F R X} → F-map proj₂ (⟦F query ⟧) ≡ query
  proj₂∘⟦F⟧ {query = membership w next} = refl
  proj₂∘⟦F⟧ {query = equivalence x ret next} = refl
 
  -- The following is a property stating every successor state in a query satisfies the
  -- predicate P:
  _⊧F∀_ : {ℓ ℓ' : Level} {X : Set ℓ} → F R X → (P : X → Set ℓ') → Set ℓ'
  membership w next ⊧F∀ P = ∀ b → P (next b)
  equivalence x ret next ⊧F∀ P = ∀ w → P (next w)

  -- If every successor state satisfies P, then we can pull this predicate into the query:
  F∀-elim : {ℓ ℓ' : Level} {X : Set ℓ} → (query : F R X) → {P : X → Set ℓ'} → query ⊧F∀ P → F R (Σ X P)
  F∀-elim (membership w next) q⊧P = membership w (λ b → next b , q⊧P b)
  F∀-elim (equivalence hyp ret next) q⊧P = equivalence hyp ret λ w → (next w) , (q⊧P w)

  -- And if we project the predicate away, we again obtain the original query:
  proj₁∘F∀elim : {ℓ ℓ' : Level} {X : Set ℓ} → {query : F R X} → {P : X → Set ℓ'} → (res : query ⊧F∀ P) → F-map proj₁ (F∀-elim query res) ≡ query
  proj₁∘F∀elim {query = membership w next} _ = refl
  proj₁∘F∀elim {query = equivalence x ret next} _ = refl

open TeacherNaturality F-map

Mealy-Last-CE-Size-Learning-Semantics : GameSemantics
Mealy-Last-CE-Size-Learning-Semantics = record
  { F-map = F-map
  ; ⟦F_⟧ = ⟦F_⟧
  ; proj₂∘⟦F⟧ = proj₂∘⟦F⟧
  ; _⊧F∀_ = _⊧F∀_
  ; F∀-elim = F∀-elim
  ; proj₁∘F∀elim = proj₁∘F∀elim
  }

-- The explicit definition of a teacher for this game: a membership query
-- is answered by a single output symbol.
record MealyTeacher (ℓt : Level) : Set (L.suc ℓt) where
  field
    -- 1. an internal set of states
    T : Set ℓt
    st₀ : T
    answer-member : T → List⁺ I → O × T
    answer-equiv : T → Mealy-Machine → Maybe (List⁺ I × T)

-- mq : QuerySignature Set
-- mq = record { inputs = List⁺ I ∷ [] ; outputs = O ∷ [] }
--   where open import Data.List

-- q : QueryType
-- q = total mq membership MealyTeacher.answer-member
--

open import Teacher-Characterization F MealyTeacher

MQ = Total ([ List⁺ I ] ==I/O-Spec==> [ O ])
EQ = Partial ([ Mealy-Machine ] ==I/O-Spec==> [ List⁺ I ])

module fromNat {ℓt} (T : Set ℓt) (st₀ : T) (δ : Teacherδ T) where
  toConcrete : MealyTeacher ℓt
  toConcrete = record
    { T = T
    ; st₀ = st₀
    ; answer-member = nat2field MQ membership
    ; answer-equiv = nat2field EQ equivalence
    }
    where open fromNatTransformation T δ

module mkTeacherGen {ℓt} (mt : MealyTeacher ℓt) where
  open import Game-Basics
  open MealyTeacher mt
  private
      QT = MealyTeacher.T mt
  helper : ∀ {ℓr} {R : Set ℓr} {ℓx} {X : Set ℓx}
             (inputs : List Set)
             (outputs : List Set)
             → (QT → outputs [×] QT)
             → (outputs ==> X)
             → M R T X
  helper inputs outputs answer-query next st =
    inj₂ (eval outputs next (answer-query st))

  xhelper : ∀ {ℓr} {R : Set ℓr} {ℓx} {X : Set ℓx}
            (q : QueryType)
            → Proj q QT
            → ConstrF ℓt q R X (M R QT X)
  xhelper (Total q) answer-query =
    (map id inputs ==>-∘ λ T→O×T O→X st →
      inj₂ (eval (map id outputs) O→X (T→O×T st)))
    ((map id inputs) ==>-flip answer-query)
    where open I/O-Spec q
  xhelper (Total+Indexed q) answer-query {idx} =
    (map (_$ idx) inputs ==>-∘ λ T→O×T O→X st →
      inj₂ (eval (map (_$ idx) outputs) O→X (T→O×T st)))
    ((map (_$ idx) inputs) ==>-flip λ - → answer-query - {idx})
    where open I/O-Spec q
  xhelper (Partial q) answer-query =
    (map id inputs ==>-∘ λ T→1+O×T ret O→X st →
      case (T→1+O×T st) of λ
      { nothing → inj₁ ret
      ; (just O,T) → inj₂ (eval (map id outputs) O→X O,T)
      })
    ((map id inputs) ==>-flip answer-query)
    where open I/O-Spec q

  -- helper' : ∀ {ℓr} {R : Set ℓr} {ℓx} {X : Set ℓx}
  --            (inputs : List Set)
  --            (outputs : List Set)
  --            → (QT → Maybe (outputs [×] QT))
  --            → (outputs ==> X)
  --            → M R T X
  -- helper' inputs outputs answer-query next st =
  --   {!!} -- inj₂ (eval outputs next (answer-query st))

  -- test mq eq (equivalence x ret next) st = {!!}
  mkTeacherδ : Teacherδ (MealyTeacher.T mt)
  mkTeacherδ {R = R} {X = X} (membership w next) =
    xhelper MQ answer-member w next
    -- helper [ List⁺ I ] [ O ] (λ - → answer-member - w) next
  mkTeacherδ (equivalence hyp ret next) =
    xhelper EQ answer-equiv hyp ret next
    -- helper' [ Mealy-Machine ] [ List⁺ I ]
    --   (λ - → answer-equiv - x) next

mkTeacherδ : ∀ {ℓt} {T : Set ℓt}
           → (T → List⁺ I → O × T)
           → (T → Mealy-Machine → Maybe (List⁺ I × T))
           → Teacherδ T
mkTeacherδ member equiv (membership w next) st with member st w
... | o , st' = inj₂ (st' , next o)
mkTeacherδ member equiv (equivalence hyp ret next) st with equiv st hyp
... | just (w , st') = inj₂ (st' , next w)
... | nothing        = inj₁ ret

mkTeacherδ-natural : ∀ {ℓt} {T : Set ℓt}
                   → {mq : T → List⁺ I → O × T}
                   → {eq : T → Mealy-Machine → Maybe (List⁺ I × T)}
                   → TeacherIsNatural (mkTeacherδ mq eq)
mkTeacherδ-natural f (membership w next) st = refl
mkTeacherδ-natural {eq = eq} f (equivalence hyp ret next) st with eq st hyp
... | just _  = refl
... | nothing = refl

MealyTeacher⇒Teacher : ∀ {ℓt} → MealyTeacher ℓt → Teacher ℓt
MealyTeacher⇒Teacher teacher = record
  { T = T
  ; st₀ = st₀
  ; teacher-on = record
      { δ       = mkTeacherδ answer-member answer-equiv
      ; natural = mkTeacherδ-natural
      }
  }
  where open MealyTeacher teacher


open ExplicitWinningConditions Mealy-Last-CE-Size-Learning-Semantics F-map
       MealyTeacher MealyTeacher⇒Teacher public
