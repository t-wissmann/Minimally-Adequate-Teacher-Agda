{-# OPTIONS --safe #-}

open import Level

open import Data.Empty
open import Data.Nat as ℕ hiding (_⊔_)
open import Data.Nat.Properties as ℕ
open import Data.Product
open import Data.Product.Base as Σ
open import Data.Sum as ⊎
open import Data.Unit
open import Function.Base using (case_of_)
open import Relation.Binary.Definitions
open import Relation.Binary.PropositionalEquality


open import Utils
open import ByForgetful

module NatLearning {ℓr : Level} (R : Set ℓr) where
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
  bisect : (hyp : ℕ) → (ret : R) → (next : WrongNat → X) → F X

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
⟦F_⟧ (bisect hyp ret next) = bisect hyp ret λ wn → ⟦WrongNat wn ⟧ hyp , next wn

-- The datatype F allows the map operations of functors:
F-map : {ℓ ℓ'  : Level} {X : Set ℓ} {Y : Set ℓ'} → (f : X → Y) → F X → F Y
F-map f (bisect hyp ret next) = bisect hyp ret (λ r → f (next r))

-- If we project away the predicate of the semantics, we obtain the original query:
proj₂∘⟦F⟧ : ∀ {ℓ : Level} {X : Set ℓ} {query : F X} → F-map proj₂ (⟦F query ⟧) ≡ query
proj₂∘⟦F⟧ {query = bisect hyp ret next} = refl

-- The following is a property stating every successor state in a query satisfies the
-- predicate P:
_⊧F∀_ : {ℓ ℓ' : Level} {X : Set ℓ} → F X → (P : X → Set ℓ') → Set ℓ'
_⊧F∀_ (bisect hyp ret next) P = ∀ resp → P (next resp)

-- If every successor state satisfies P, then we can pull this predicate into the query:
F∀-elim : {ℓ ℓ' : Level} {X : Set ℓ} → (query : F X) → {P : X → Set ℓ'} → query ⊧F∀ P → F (Σ X P)
F∀-elim (bisect hyp ret next) prop = bisect hyp ret (λ resp → next resp , prop resp)

-- And if we project the predicate away, we again obtain the original query:
proj₁∘F∀elim : {ℓ ℓ' : Level} {X : Set ℓ} → {query : F X} → {P : X → Set ℓ'} → (res : query ⊧F∀ P) → F-map proj₁ (F∀-elim query res) ≡ query
proj₁∘F∀elim {query = bisect hyp ret next} _ = refl

-- When modelling the teacher, we allow the teacher to have the following side-effects:
-- (1) The teacher may have an internal state T
-- (2) The teacher can surrender by throwing an exception of type R
M : ∀ {ℓt ℓ : Level} (T : Set ℓt) → (X : Set ℓ) → Set (ℓ ⊔ ℓt ⊔ ℓr)
M T X = T → (R ⊎ (T × X))

M-map : ∀ {ℓt ℓ : Level} {T : Set ℓt} → {X : Set ℓ} → {ℓ' : Level} → {Y : Set ℓ'} → (X → Y) → (M T X → M T Y)
M-map f MTX t = ⊎.map₂ (Σ.map₂ f) (MTX t)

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
  -- and if the teacher's response still allows n,
  -- then the successor q' of q must still allow n
  -- and must have an increased tick counter.
  -- we describe it by the followong property

  q'-correct : ℕ → ℕ → (ℕ → Set) × C → Set ℓc
  q'-correct n ticks-q (_∈response , q') = n ∈response → allows q' n × ticks-q < ticks q'
  
  field
    preserve : ∀ {q} {n} → allows q n → ⟦F c q ⟧ ⊧F∀ q'-correct n (ticks q)


module Game {ℓt ℓc : Level} (T : Set ℓt) (C : Set ℓc) (teacher : Teacherδ T) (learner : Learnerδ C) where
  -- The definition of the game: with the teacher and the learner in respective states t and l,
  -- the learner first makes a move to a query that is then responded by the teacher
  game-step : T × C → R ⊎ (T × C)
  game-step (t , l) = teacher (learner l) t

  -- the same as the game step but annotated with the predicate of numbers
  -- that are still possible according to the teacher's current response:
  game-step-prop : T × C → R ⊎ (T × (ℕ → Set) × C)
  game-step-prop (t , l) = teacher ⟦F learner l ⟧ t

  learner_guesses_within_rounds : T × C → ℕ → ℕ → Set
  learner q guesses cand within ℕ.zero rounds = ⊥ -- learner didn't guess n
  learner q guesses cand within ℕ.suc r rounds =
    case game-step-prop q of λ
    { (inj₁ _) → ⊤ -- learner either guessed correctly or teacher surrendered
    ; (inj₂ (t' , _∈response , l')) →
       -- if the teacher's response did not yet refute 'cand'
       cand ∈response
       -- then the learner will guess it within the next r rounds:
       → learner (t' , l') guesses cand within r rounds
    }

module Game-Init {ℓt ℓc : Level} (T : Set ℓt) (C : Set ℓc) (teacher : Teacher-on T) (learner : Learner-on C) where
  private
    module teacher = Teacher-on teacher
    module learner = Learner-on learner

  -- import above Game module for learner's and teacher's transition functions
  open Game T C teacher.δ learner.δ


  -- only a sanity check: game-step-prop yields same data as game-step, just with the additional predicate: 
  proj∘game-step-prop : ∀ (q : T × C) → game-step q ≡ ⊎.map₂ (Σ.map₂ proj₂) (game-step-prop q)
  proj∘game-step-prop (t , l) =
    begin
    game-step (t , l)  ≡⟨⟩
    teacher.δ (learner.δ l) t ≡⟨ cong (λ - → teacher.δ - t) proj₂∘⟦F⟧ ⟨
    teacher.δ (F-map proj₂ ⟦F learner.δ l ⟧) t ≡⟨ teacher.natural proj₂ _ t ⟨
    M-map proj₂ (teacher.δ ⟦F learner.δ l ⟧) t   ≡⟨⟩
    ⊎.map₂ (Σ.map₂ proj₂) (game-step-prop (t , l))
    ∎
    where
      open ≡-Reasoning

  module learner-correct-proof-details
         (bound : ℕ → ℕ)
         (correct : Learner-Correct learner.δ learner.q₀ bound)
         (n : ℕ) -- the number of interest
         where
    open Learner-Correct correct

    game-step-prop' : (l : C) → allows l n → M T (Σ ((ℕ → Set) × C) (q'-correct n (ticks l)))
    game-step-prop' l n∈l = teacher.δ (F∀-elim ⟦F learner.δ l ⟧ (preserve n∈l))

    proj₁∘game-step-prop' : (l : C) → (n∈l : allows l n) → (t : T) → game-step-prop (t , l) ≡ M-map proj₁ (game-step-prop' l n∈l) t
    proj₁∘game-step-prop' l n∈l t =
      begin
      game-step-prop (t , l)  ≡⟨ cong (λ - → teacher.δ - t) (proj₁∘F∀elim (preserve n∈l)) ⟨
      teacher.δ (F-map proj₁ (F∀-elim ⟦F learner.δ l ⟧ (preserve n∈l))) t ≡⟨ teacher.natural proj₁ _ t ⟨
      M-map proj₁ (teacher.δ (F∀-elim ⟦F learner.δ l ⟧ (preserve n∈l))) t
      ∎
      where
        open ≡-Reasoning

    main-induction : (steps-remaining : ℕ) (t : T) (l : C)
                     → (allows l n)
                     → bound n ≤ steps-remaining + ticks l -- ticks may grow faster than 1 per query
                     → learner (t , l) guesses n within steps-remaining rounds
    main-induction ℕ.zero t l n∈l bound≤tick = ⊥-elim (ℕ.<⇒≱ (ticks-below-bound l n n∈l) bound≤tick)
    main-induction (ℕ.suc s) t l n∈l bound≤tick rewrite (proj₁∘game-step-prop' l n∈l t) with (teacher.δ (F∀-elim ⟦F learner.δ l ⟧ (preserve n∈l)) t)
    ... | (inj₁ _) = tt -- teacher surrenders
    ... | (inj₂ (t' , (_∈response , l') , l'-prop )) = λ n∈response →
      let
        n∈l' , ticks-l<ticks-l' = l'-prop n∈response
        open ≤-Reasoning
        bound[n]≤s+ticks-l' : bound n ≤ s + ticks l'
        bound[n]≤s+ticks-l' =
          begin
          bound n ≤⟨ bound≤tick ⟩
          1 + s + ticks l ≡⟨ ℕ.+-suc s _ ⟨
          s + (1 + ticks l) ≤⟨ +-mono-≤ (≤-reflexive refl) ticks-l<ticks-l' ⟩
          s + ticks l'
          ∎
      in
      main-induction s t' l' n∈l' bound[n]≤s+ticks-l'


  -- Main correctness theorem for learners: The properties in above Learner-Correct
  -- are sufficient for the learner to 'win' every learning game for every hidden
  -- number n.
  learner-correct : (bound : ℕ → ℕ)
                   → Learner-Correct learner.δ learner.q₀ bound
                   → ∀ n → learner (teacher.q₀ , learner.q₀) guesses n within (bound n) rounds
  learner-correct bound learner-correct n =
    main-induction (bound n) teacher.q₀ learner.q₀ (q₀-correct n) (m≤m+n (bound n) _)
    where
      open Learner-Correct learner-correct
      open learner-correct-proof-details bound learner-correct n

