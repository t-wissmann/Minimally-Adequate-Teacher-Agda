{-# OPTIONS --safe #-}

open import Level

open import Data.Unit
open import Data.Empty
open import Data.Nat as ℕ hiding (_⊔_)
open import Data.Nat.Properties as ℕ
open import Data.Product
open import Relation.Binary.PropositionalEquality -- using (_≡_; sym; refl)
open import Data.Sum as ⊎
open import Data.Sum.Properties as ⊎
open import Data.Sum.Relation.Unary.All as ⊎
open import Effect.Monad using (RawMonad)
import Data.Sum.Effectful.Left as Sum
open import Relation.Binary.Definitions using (tri<; tri≈; tri>)
open import Relation.Binary.PropositionalEquality.Core using (cong; cong₂)
open import Relation.Nullary.Negation
open import Data.Sum as ⊎
open import Data.Product.Base
open import Relation.Binary.Definitions
open import Data.Product.Base as Σ
open import Function.Base renaming (_∘_ to _∘a_)
open import Data.Nat.Properties using (≤-reflexive; ≤-trans; <⇒≤)
open import Relation.Unary as Unary

open import Categories.Category using (_[_,_])
open import Categories.Category.Core
open import Categories.Category.SubCategory
open import Categories.Category.Instance.Sets

open import Utils
open import ByForgetful

module NatLearnNew {ℓr : Level} (R : Set ℓr) where
-- a toy example for the game of guessing natural numbers

-- the response from the teacher if the guessed number is wrong:
data WrongNat : Set where
  too-high : WrongNat -- the learner's guess was too high
  too-low : WrongNat -- the learner's guess was too low

⟦WrongNat_⟧ : WrongNat → ℕ → ℕ → Set
⟦WrongNat_⟧ too-low hyp truth = hyp < truth
⟦WrongNat_⟧ too-high hyp truth = hyp > truth

data F {ℓ : Level} (X : Set ℓ) : Set (ℓ ⊔ ℓr) where
  -- there is only one kind of query: guessing a number
  bisect : (hyp : ℕ) → (ret : R) → (next : WrongNat → X) → F X

-- F-map but providing some context:
F-map-context : {ℓ ℓ'  : Level} {X : Set ℓ} {Y : Set ℓ'} → (f : ℕ → WrongNat → X → Y) → F X → F Y
F-map-context f (bisect hyp ret next) = bisect hyp ret λ r → f hyp r (next r)

F-map : {ℓ ℓ'  : Level} {X : Set ℓ} {Y : Set ℓ'} → (f : X → Y) → F X → F Y
F-map f = F-map-context (λ _ _ → f)

-- the semantics of a query 'F X': in the respective successor state,
-- we know that the given predicate holds for the hidden number
⟦F_⟧ : {ℓ : Level} {X : Set ℓ} → F X → F (X × (ℕ → Set))
⟦F_⟧ = F-map-context λ hyp wn x → x , ⟦WrongNat wn ⟧ hyp
  -- (bisect hyp ret next) = bisect hyp ret (λ wn → next wn , ⟦WrongNat wn ⟧ hyp)

proj₁∘⟦F⟧ : ∀ {ℓ : Level} {X : Set ℓ} {query : F X} → F-map proj₁ (⟦F query ⟧) ≡ query
proj₁∘⟦F⟧ {query = bisect hyp ret next} = refl

_⊧F∀_ : {ℓ ℓ' : Level} {X : Set ℓ} → F X → (P : ℕ → WrongNat → X → Set ℓ') → Set ℓ'
_⊧F∀_ (bisect hyp ret next) P = ∀ resp → P hyp resp (next resp)

-- the property that in a query with successor states in X, all
-- sound successor states satisfy property P
_/_⊧-F∀_ : {ℓ ℓ' : Level} {X : Set ℓ} → F X → ℕ → (P : X → Set ℓ') → Set ℓ'
_/_⊧-F∀_ (bisect hyp r next) truth P =
  ∀ resp → ⟦WrongNat resp ⟧ hyp truth → P (next resp)

-- Currently not used:
-- -- an explicit definition of the semantics of queries:
-- ⟦F_⟧ : {ℓ : Level} → F (ℕ → Set ℓ) → (ℕ → Set ℓ)
-- ⟦F_⟧ (bisect hyp r next-learner) truth =
--   ∀ teacher-resp → ⟦WrongNat teacher-resp ⟧ hyp truth → next-learner teacher-resp truth
-- 
-- F-map : {ℓ ℓ' : Level} → {A : Set ℓ} {B : Set ℓ'} → (A → B) → F A → F B
-- F-map f (bisect hyp ret next) = bisect hyp ret (λ r → f (next r))

M : ∀ {ℓt ℓ : Level} (T : Set ℓt) → (X : Set ℓ) → Set (ℓ ⊔ ℓt ⊔ ℓr)
M T X = T → (R ⊎ (T × X))

-- the property that all successors under the monad M satisfy some property
_⊧M∀_ : ∀ {ℓt ℓ p : Level} {T : Set ℓt} → {X : Set ℓ} → M T X → (P : X → Set p) → Set _
_⊧M∀_ {T = T} mtx P = ∀ (t : T) → ⊎.All (λ _ → ⊤) (λ {(_ , x) → P x }) (mtx t)

M-map : ∀ {ℓt ℓ : Level} {T : Set ℓt} → {X : Set ℓ} → {ℓ' : Level} → {Y : Set ℓ'} → (X → Y) → (M T X → M T Y)
M-map f MTX t = ⊎.map₂ (Σ.map₂ f) (MTX t)

iterate-M : ∀ {ℓt ℓ : Level} {T : Set ℓt} → {X : Set ℓ} → ℕ → (X → M T X) → (X → M T X)
iterate-M ℕ.zero _ x t = inj₂ (t , x)
iterate-M {ℓ} (ℕ.suc n) f x t = case (f x t) of λ
  { (inj₁ r) → inj₁ r
  ; (inj₂ (t' , x')) → iterate-M n f x' t'
  }

-- A teacher with the internal state T:
Teacherδ : ∀ {ℓt : Level} (T : Set ℓt) → Setω
Teacherδ T = ∀ {ℓ : Level} {X : Set ℓ} → F X → M T X
-- ^- the teacher is essentially an F-algebra in the kleisli category
--    of the state monad (with state T) extended by the exception monad
--    transformer (R ⊎ (-)). If the teacher returns R, then this
--    means 'surrendering' in the game, or in other words, the hypothesis
--    was correct.

-- A student/learner with internal state set S:
Learnerδ : ∀ {ℓc : Level} (C : Set ℓc) → Set (ℓr ⊔ ℓc)
Learnerδ C = C → F C

record Learner-on {ℓ} (X : Set ℓ) : Set (ℓr ⊔ ℓ) where
  field
    q₀ : X
    δ : Learnerδ X

record Teacher-on {ℓ} (T : Set ℓ) : Setω where
  field
    q₀ : T
    δ : Teacherδ T
    -- the teacher may not interact with X, which means, that δ is natural in X:
    natural : ∀ {ℓ1 ℓ2 : Level} → {X : Set ℓ1} → {Y : Set ℓ2}
              → (f : X → Y) → (q : F X) → (t : T)
              → M-map f (δ q) t ≡ δ (F-map f q) t

record Learner-Correct {ℓc : Level} {C : Set ℓc} (c : Learnerδ C) (q₀ : C) (bound : ℕ → ℕ): Set (Level.suc ℓc ⊔ ℓr) where
  field
    -- the 'bound n' provides the number of queries required by the learner to correctly
    -- guess the number n. So the 'bound n' also counts the final accepting
    -- query to the teacher. E.g.
    -- For example, when playing the number guessing game
    -- on the domain [1,2,3], then the valid bounds for the usual bisecting
    -- learner are:
    -- 
    --    bound(1) = 2
    --    bound(2) = 1
    --    bound(3) = 2
    --
    -- The reason for that is that the learner starts with guessing '2', so
    -- if the hidden number is '2', then it only takes one query. After that
    -- first query, the learner already *knows* the answer ('1' if teacher
    -- responded too-high and '3' if the teacher responded too-low), but it
    -- takes a second query (with precisely that number) to guess the number
    -- correctly; thus, bound(1) = bound(3) = 2.

    -- the state keep track of the time that has passed, that is, the number
    -- of queries performed by the learner so far.
    ticks : C → ℕ
    -- in a state, we only allow some hidden numbers; the other hidden
    -- numbers have been excluded already by the previous queries
    allows : C → (ℕ → Set ℓc)
    q₀-correct : ∀ n → allows q₀ n -- the initial state did not exclude any numbers yet

    -- if a hidden number n is still possible in state q, then the clock is
    -- properly below the claimed time bound. It is a proper '<' because even if
    -- the learner knows that 'n' is correct, it takes one more query to correctly guess it
    ticks-below-bound : ∀ q n → allows q n → ticks q < bound n
    -- if a learner state allows the hidden number n,
    -- then the successor q' (after the teacher's response) of q must still allow n
    -- and must have an increased tick counter
    preserve : ∀ q n → allows q n → (c q) ⊧F∀ (λ hyp resp q' → ⟦WrongNat resp ⟧ hyp n → allows q' n × ticks q < ticks q')


-- the property that the teacher has surrendered, i.e. the property
-- that a value in ⊎ is in the left component
finished : ∀ {ℓ : Level} {X : Set ℓ} → (R ⊎ X) → Set 0ℓ
finished (inj₁ _) = ⊤
finished (inj₂ _) = ⊥

module Game {ℓt ℓc : Level} (T : Set ℓt) (C : Set ℓc) (teacher : Teacherδ T) (learner : Learnerδ C) where
  -- The definition of the game: with the teacher and the learner in respective states t and l,
  -- the learner first makes a move to a query that is then responded by the teacher
  game-step : T × C → R ⊎ (T × C)
  game-step (t , l) = teacher (learner l) t

  game-step' : C → M T C
  game-step' l = teacher (learner l)

  -- the same as the game step but annotated with the predicate of numbers
  -- that are still possible according to the teacher's response:
  game-step-prop : T × C → R ⊎ ((T × C) × (ℕ → Set))
  game-step-prop (t , l) = ⊎.map₂ Σ.assocˡ (teacher ⟦F learner l ⟧ t)

  game-step-prop' : C → M T (C × (ℕ → Set))
  game-step-prop' l = teacher ⟦F learner l ⟧

  -- number_refuted-by_ : ℕ → T × C → Set
  -- number_refuted-by_ n (t , l) =
  --   case game-step-prop' l t of λ
  --   { (inj₁ _) → ⊤ -- the teacher has surrendered
  --   ; (inj₂ (t' , l' , prop)) →
  --          -- the teacher's answer proved that n is not the hidden number:
  --          ¬ (prop n)
  --   }

  -- the property that within the next k rounds (i.e. number of queries),
  -- the game is still running but the given number can't be the hidden number
  number_is-excluded-within_rounds-from_ : ℕ → (rounds : ℕ) → T × C → Set
  number_is-excluded-within_rounds-from_ hid ℕ.zero q = ⊥
  number_is-excluded-within_rounds-from_ hid (ℕ.suc k) q =
    case game-step-prop q of λ
    { (inj₁ _) → ⊥ -- teacher has surrendered
    ; (inj₂ (q' , prop)) →
      -- if the teacher gave an answer:
      ¬ prop hid -- then the given number is not satisfied by the answer
      ⊎  -- or the number is excluded by the next k rounds:
      number hid is-excluded-within k rounds-from q'
    }

  game : ℕ → T × C →  R ⊎ (T × C)
  game n = iterate n game-step

  -- the property that the learner wins the
  -- game within n rounds:
  learner-wins : T × C → ℕ → Set 0ℓ
  learner-wins q n = finished (game n q)
    
module Game-Init {ℓt ℓc : Level} (T : Set ℓt) (C : Set ℓc) (teacher : Teacher-on T) (learner : Learner-on C) where
  private
    module teacher = Teacher-on teacher
    module learner = Learner-on learner

  -- import above Game module for learner's and teacher's transition functions
  open Game T C teacher.δ learner.δ


  -- using teacher's naturality, we can show that game-step-prop is just game-step with additional data:
  proj∘game-step-prop : ∀ (q : T × C) → game-step q ≡ ⊎.map₂ proj₁ (game-step-prop q)
  proj∘game-step-prop (t , l) =
    begin
    game-step (t , l)  ≡⟨⟩
    teacher.δ (learner.δ l) t ≡⟨ cong (λ - → teacher.δ - t) proj₁∘⟦F⟧ ⟨
    teacher.δ (F-map proj₁ ⟦F learner.δ l ⟧) t ≡⟨ teacher.natural proj₁ _ t ⟨
    M-map proj₁ (teacher.δ ⟦F learner.δ l ⟧) t   ≡⟨⟩
    ⊎.map₂ (Σ.map₂ proj₁) Term ≡⟨ map₂-cong (λ _ → refl) Term ⟩
    ⊎.map₂ (proj₁ ∘ Σ.assocˡ) Term ≡⟨ ⊎-map₂∘map₂ _ _ Term ⟨
    ⊎.map₂ proj₁ (⊎.map₂ Σ.assocˡ Term)   ≡⟨⟩
    ⊎.map₂ proj₁ (game-step-prop (t , l))
    ∎
    where
      Term = (teacher.δ ⟦F learner.δ l ⟧ t)
      open ≡-Reasoning
      open Function.Base

  -- learner-correct : (bound : ℕ → ℕ)
  --                  → Learner-Correct learner.δ learner.q₀ bound
  --                  → ∀ n -- for every potential number n after (bound n) rounds
  --                     → -- the learner either wins:
  --                       learner-wins (teacher.q₀ , learner.q₀) (bound n)
  --                       ⊎ -- or
  --                       -- the teacher's answer made 'n' impossible
  --                       number n is-excluded-within (bound n) rounds-from (teacher.q₀ , learner.q₀)
  -- learner-correct bound learner-correct n = {!!}

  module learner-correct-proof-details
         (bound : ℕ → ℕ)
         (correct : Learner-Correct learner.δ learner.q₀ bound)
         (n : ℕ) -- the number of interest
         where
    open Learner-Correct correct
    -- main-induction : (steps-remaining : ℕ) (l : C)
    --                  → (allows l n)
    --                  → bound n ≤ steps-remaining + ticks l -- ticks may grow faster than 1 per query
    --                  → iterate-M steps-remaining game-step' l ⊧M∀ λ l' → allows l' n
    -- main-induction ℕ.zero l n∈l bound≤s+t t = inj₂ n∈l
    -- main-induction (ℕ.suc k) l n∈l bound≤s+t t with (teacher.δ (learner.δ l) t)
    -- ... | inj₁ x = inj₁ tt
    -- ... | inj₂ (t' , l') = main-induction k l' {!!} {!!} t'
    -- main-induction : (steps-remaining : ℕ) (t : T) (l : C)
    --                  → (allows l n)
    --                  → bound n ≤ steps-remaining + ticks l -- ticks may grow faster than 1 per query
    --                  → learner-wins (t , l) steps-remaining
    --                    ⊎ -- or
    --                    number n is-excluded-within steps-remaining rounds-from (t , l)
    -- main-induction ℕ.zero t q q-allows-n bound≤ticks = ⊥-elim (<⇒≱ (ticks-below-bound q n q-allows-n) bound≤ticks)
    -- main-induction (ℕ.suc steps-rem) t l l-allows-n steps≤l  =
    --   {!!}
      -- case (teacher.δ ⟦F learner.δ l ⟧ t) of λ
      -- { (inj₁ x) → inj₁ {!!}
      -- ; (inj₂ y) → {!!}
      -- }

