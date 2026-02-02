{-# OPTIONS --safe #-}

open import Level

open import Data.Empty
open import Data.Nat as ℕ hiding (_⊔_)
open import Data.Nat.Properties as ℕ
open import Data.Product
open import Data.Maybe
open import Data.Product.Base as Σ
open import Data.Sum as ⊎
open import Data.Unit
open import Function.Base using (case_of_)
open import Relation.Binary.Definitions
open import Relation.Binary.PropositionalEquality
open import Relation.Nullary.Negation

open import Utils
open import ByForgetful

module NatLearning {ℓr : Level} (R : Set ℓr) where
open import Game-Definitions R ℕ using (GameType ; GameSemantics)

-- A simple learning interface for the game of guessing natural numbers.
-- Here, there is only one query: the learner guesses a number.
-- Together with the hypothesis, the learner provides a value of type 'R'
-- (intuitively the return type) which is the result of the entire game if
-- the hypothesis is correct.
-- If the guess is wrong, the teacher responds either
-- 'too-low' or 'too-high', which we define first:
data WrongNat : Set where
  too-high : WrongNat -- the learner's guess was too high
  too-low : WrongNat -- the learner's guess was too low

-- With this type, we can define the interface 
data F {ℓ : Level} (X : Set ℓ) : Set (ℓ ⊔ ℓr) where
  -- there is only one kind of query: guessing a number
  guess : (hyp : ℕ) → (ret : R) → (next : WrongNat → X) → F X

-- We can define the semantics of such a query by first defining the
-- semantics of WrongNat:
⟦WrongNat_⟧ : WrongNat → ℕ → ℕ → Set
⟦WrongNat_⟧ too-low hyp truth = hyp < truth
⟦WrongNat_⟧ too-high hyp truth = hyp > truth

-- The semantics of a query 'F X' annotates each successor state in X
-- with a predicate on ℕ reporting the information obtained from the query.
-- This means that in the respective successor state after a query, we can assume
-- that the hidden number satisfies the predicate.
⟦F_⟧ : {ℓ : Level} {X : Set ℓ} → F X → F ((ℕ → Set) × X)
⟦F_⟧ (guess hyp ret next) = guess hyp ret λ wn → ⟦WrongNat wn ⟧ hyp , next wn

-- The datatype F allows the map operations of functors:
F-map : {ℓ ℓ'  : Level} {X : Set ℓ} {Y : Set ℓ'} → (f : X → Y) → F X → F Y
F-map f (guess hyp ret next) = guess hyp ret (λ r → f (next r))

-- If we project away the predicate of the semantics, we obtain the original query:
proj₂∘⟦F⟧ : ∀ {ℓ : Level} {X : Set ℓ} {query : F X} → F-map proj₂ (⟦F query ⟧) ≡ query
proj₂∘⟦F⟧ {query = guess hyp ret next} = refl

-- The following is a property stating every successor state in a query satisfies the
-- predicate P:
_⊧F∀_ : {ℓ ℓ' : Level} {X : Set ℓ} → F X → (P : X → Set ℓ') → Set ℓ'
_⊧F∀_ (guess hyp ret next) P = ∀ resp → P (next resp)

-- If every successor state satisfies P, then we can pull this predicate into the query:
F∀-elim : {ℓ ℓ' : Level} {X : Set ℓ} → (query : F X) → {P : X → Set ℓ'} → query ⊧F∀ P → F (Σ X P)
F∀-elim (guess hyp ret next) prop = guess hyp ret (λ resp → next resp , prop resp)

-- And if we project the predicate away, we again obtain the original query:
proj₁∘F∀elim : {ℓ ℓ' : Level} {X : Set ℓ} → {query : F X} → {P : X → Set ℓ'} → (res : query ⊧F∀ P) → F-map proj₁ (F∀-elim query res) ≡ query
proj₁∘F∀elim {query = guess hyp ret next} _ = refl

-- Above learning game is an instance of the general definition
-- of a type of learning game:
NatLearning-Semantics : GameSemantics F
NatLearning-Semantics = record
  { ⟦F_⟧ = ⟦F_⟧
  ; F-map = F-map
  ; proj₂∘⟦F⟧ = proj₂∘⟦F⟧
  ; _⊧F∀_ = _⊧F∀_
  ; F∀-elim = F∀-elim
  ; proj₁∘F∀elim = proj₁∘F∀elim
  }

-- A student/learner with internal state set C is an F-coalgebra:
-- in each state q in C it determines some query 'F C' with successor
-- states in C, which is then chosen depending on the teacher's response.
Learnerδ : ∀ {ℓc : Level} (C : Set ℓc) → Set (ℓr ⊔ ℓc)
Learnerδ C = C → F C

record Learner-on {ℓ} (C : Set ℓ) : Set (ℓr ⊔ ℓ) where
  -- The 'Learner-on' structure additionally has an initial state q₀
  field
    q₀ : C
    δ : Learnerδ C

record Learner (ℓ : Level) : Setω where
  field
    C : Set ℓ
    learner-on : Learner-on C
  open Learner-on learner-on public

-- When modelling the teacher, we allow the teacher to have the following side-effects:
-- (1) The teacher may have an internal state T
-- (2) The teacher can surrender by throwing an exception of type R
M : ∀ {ℓt ℓ : Level} (T : Set ℓt) → (X : Set ℓ) → Set (ℓ ⊔ ℓt ⊔ ℓr)
M T X = T → (R ⊎ (T × X))

M-map : ∀ {ℓt ℓ : Level} {T : Set ℓt} → {X : Set ℓ} → {ℓ' : Level} → {Y : Set ℓ'} → (X → Y) → (M T X → M T Y)
M-map f MTX t = ⊎.map₂ (Σ.map₂ f) (MTX t)

-- The explicit definition of a teacher with internal states T:
NatTeacher-on : ∀ {ℓt : Level} (T : Set ℓt) → Set ℓt
NatTeacher-on T = (T → ℕ → Maybe (WrongNat × T))

-- The explicit definition of a teacher for the nat learning game:
record NatTeacher (ℓt : Level) : Set (Level.suc ℓt) where
  field
    -- 1. an internal set of states
    T : Set ℓt
    -- 2. a map that answers the only type of query available:
    δ : NatTeacher-on T

-- A teacher with the internal state T:
Teacherδ : ∀ {ℓt : Level} (T : Set ℓt) → Setω
Teacherδ T = ∀ {ℓ : Level} {X : Set ℓ} → F X → M T X

-- In the simple example of NatLearning, a teacher is essentially a map
-- from internal state and hypothesis to either 'nothing' if the hypothesis
-- is correct or a pair of a new successor state and the answer of type WrongNat.
mkTeacherδ : ∀ {ℓt : Level} {T : Set ℓt} → (T → ℕ → Maybe (WrongNat × T) ) → Teacherδ T
mkTeacherδ f (guess hyp ret next) st =
  case (f st hyp) of λ
  { nothing → inj₁ ret
  ; (just (wrong , st')) → inj₂ (st' , next wrong)
  }

-- ^- the teacher is essentially an F-algebra in the kleisli category
--    of the state monad (with state T) extended by the exception monad
--    transformer (R ⊎ (-)). If the teacher returns R, then this
--    means 'surrendering' in the game, or in other words, the hypothesis
--    was correct.

-- The teacher may not interact with X, which means, that δ is natural in X,
-- so the teacher is a natural transformation from F to M T.
-- Naturality is almost enforced by X being an entirely opaque type.

TeacherIsNaturalFor : ∀ {ℓt : Level} {T : Set ℓt} → Teacherδ T → {ℓ1 ℓ2 : Level} → {X : Set ℓ1} → {Y : Set ℓ2} → (f : X → Y) → Set _
TeacherIsNaturalFor {_} {T} δ {X = X} f = ∀ (q : F X) → M-map f (δ q) ≗ δ (F-map f q)

TeacherIsNatural : ∀ {ℓt : Level} {T : Set ℓt} → Teacherδ T → Setω
TeacherIsNatural {_} {T} δ = ∀ {ℓ1 ℓ2 : Level} → {X : Set ℓ1} → {Y : Set ℓ2}
              → (f : X → Y) → TeacherIsNaturalFor δ f

mkTeacherδ-IsNatural : ∀ {ℓt : Level} {T : Set ℓt} → (f : T → ℕ → Maybe (WrongNat × T) ) → TeacherIsNatural (mkTeacherδ f)
mkTeacherδ-IsNatural δ f (guess hyp ret next) st with (δ st hyp)
... | just x = refl
... | nothing = refl

record Teacher-on {ℓ} (T : Set ℓ) : Setω where
  field
    q₀ : T
    δ : Teacherδ T
    -- the teacher may not interact with X, which means, that δ is natural in X:
    natural : TeacherIsNatural δ

record Teacher (ℓ : Level) : Setω where
  field
    T : Set ℓ
    teacher-on : Teacher-on T
  open Teacher-on teacher-on public


module Game {ℓt ℓc : Level} (T : Set ℓt) (C : Set ℓc) (teacher : Teacherδ T) (learner : Learnerδ C) where
  -- The definition of the game: with the teacher and the learner in respective states t and l,
  -- the learner first makes a move to a query that is then responded by the teacher
  game-step : T × C → R ⊎ (T × C)
  game-step (t , l) = teacher (learner l) t

  -- The same as the game step but annotated with the predicate of numbers
  -- that are still possible according to the teacher's current response:
  game-step-prop : T × C → R ⊎ (T × (ℕ → Set) × C)
  game-step-prop (t , l) = teacher ⟦F learner l ⟧ t

  -- We encode the 'potential secret' as a predicat P on natural numbers
  -- meaning:
  --
  --       P holds for k
  --         <===>
  --    we do not know whether k is the secret or not.
  --
  -- So in particular, if the teacher accepts a hypothesis (or if the teacher
  -- simply surrenders), then the predicate is empty, because we then know
  -- for every natural number whether it was the secret or not
  still-possible : T × C → ℕ → (ℕ → Set)
  still-possible q ℕ.zero = λ x → ⊤
  still-possible q (ℕ.suc r) =
    case game-step-prop q of λ
    { (inj₁ ret) → (λ x → ⊥)
    ; (inj₂ (t' , _∈response , l')) →
      λ x → x ∈response × still-possible (t' , l') r x
    }

  -- The following property states that in the state q of the game (i.e. teacher
  -- and learner state), the learner within the next r rounds, if the hidden
  -- number was 'cand'.
  learner_guesses_within_rounds : T × C → ℕ → ℕ → Set
  learner q guesses secret within ℕ.zero rounds = ⊥ -- learner didn't guess n
  learner q guesses secret within ℕ.suc r rounds =
    case game-step-prop q of λ
    { (inj₁ _) → ⊤ -- learner either guessed correctly or teacher surrendered
    ; (inj₂ (t' , _∈response , l')) →
       -- if the teacher's response did not yet refute 'secret'
       secret ∈response
       -- then the learner will guess it within the next r rounds:
       → learner (t' , l') guesses secret within r rounds
    }

  -- when running the game from state q for r rounds,
  -- if the number x is still possible, it indeed means that the learner has not
  -- yet guessed it:
  still-possible⇒¬guess : ∀ q r x → still-possible q r x → ¬ (learner q guesses x within r rounds)
  still-possible⇒¬guess q ℕ.zero x still-poss = λ ()
  still-possible⇒¬guess q (ℕ.suc r) x still-poss with (game-step-prop q)
  still-possible⇒¬guess q (ℕ.suc r) x (x∈resp , x-still-poss) | inj₂ (t' , _∈response , l') =
    λ x∈resp⇒learner-guess → still-possible⇒¬guess (t' , l') r x x-still-poss (x∈resp⇒learner-guess x∈resp)

  -- only a sanity check: if the teacher is natural, then game-step-prop yields same data
  -- as game-step, just with the additional predicate: 
  proj∘game-step-prop : TeacherIsNatural teacher → (q : T × C) → game-step q ≡ ⊎.map₂ (Σ.map₂ proj₂) (game-step-prop q)
  proj∘game-step-prop teacher-natural (t , l) =
    begin
    game-step (t , l)  ≡⟨⟩
    teacher (learner l) t ≡⟨ cong (λ - → teacher - t) proj₂∘⟦F⟧ ⟨
    teacher (F-map proj₂ ⟦F learner l ⟧) t ≡⟨ teacher-natural proj₂ _ t ⟨
    M-map proj₂ (teacher ⟦F learner l ⟧) t   ≡⟨⟩
    ⊎.map₂ (Σ.map₂ proj₂) (game-step-prop (t , l))
    ∎
    where
      open ≡-Reasoning

-- The property that a learner finds a given natural number of a teacher within
_learns_from_within_rounds : ∀ {ℓ} {ℓ'} → Learner ℓ → ℕ → Teacher ℓ' → ℕ → Set
_learns_from_within_rounds learner secret teacher r =
  learner (teacher.q₀ , learner.q₀) guesses secret within r rounds
  where
    module teacher = Teacher teacher
    module learner = Learner learner
    open Game teacher.T learner.C teacher.δ learner.δ

_can't-learn_from_within_rounds : ∀ {ℓ} {ℓ'} → Learner ℓ → ℕ → Teacher ℓ' → ℕ → Set
_can't-learn_from_within_rounds learner secret teacher r =
  still-possible (teacher.q₀ , learner.q₀) secret r
  where
    module teacher = Teacher teacher
    module learner = Learner learner
    open Game teacher.T learner.C teacher.δ learner.δ
