{-# OPTIONS --safe  #-}

-- Heterogenous Decidability

open import Level
open import Function.Base
open import Data.Maybe using (Maybe; Is-just; Is-nothing; nothing)
open import Data.Empty
open import Data.Unit
open import Data.List
import Data.List as L
open import Data.Fin
open import Data.Product hiding (map)
open import Data.Sum hiding (map)
import Data.Sum as ⊎
open import Agda.Builtin.Equality
open import Data.Nat using (ℕ)
open import Data.List.Membership.Propositional
open import Data.List.Membership.Propositional.Properties
-- open import Data.List.Membership.Setoid.Properties
-- open import Data.List.Relation.Unary.Any.Properties as Any
open import Data.List.Relation.Unary.Any as Any hiding (map)
open import Data.List.Relation.Unary.All hiding (map)
import Data.List.Relation.Unary.AllPairs as AllPairs
open import Relation.Nullary
import Data.Maybe.Relation.Unary.Any as Maybe-Any
import Data.Maybe.Relation.Unary.All as Maybe-All
import Data.List.Relation.Unary.Any as Any
open import Relation.Unary using (Pred)
import Relation.Unary as Pred
open import Relation.Binary.PropositionalEquality.Core
open import Relation.Binary.Definitions

open import Finite

module Dec2 where

private
  variable
    a ¬a b ¬b ℓ : Level
    A : Set a
    ¬A : Set ¬a
    B : Set b
    ¬B : Set ¬b
    

infixr 1 _⊍_
data _⊍_ (A : Set a) (¬A : Set ¬a) : Set (a ⊔ ¬a) where
  inj₁ : A → (¬ ¬A) → A ⊍ ¬A
  inj₂ : ¬A → (¬ A) → A ⊍ ¬A

to-⊎ : A ⊍ ¬A → A ⊎ ¬A
to-⊎ (inj₁ x _) = inj₁ x
to-⊎ (inj₂ y _) = inj₂ y

⊍-disjoint : A ⊍ ¬A → A → ¬A → ⊥
⊍-disjoint (inj₁ _ ¬y) _ y = ¬y y
⊍-disjoint (inj₂ _ ¬x) x _ = ¬x x

⊍-swap : A ⊍ ¬A → ¬A ⊍ A
⊍-swap (inj₁ x ¬y) = inj₂ x ¬y
⊍-swap (inj₂ y ¬x) = inj₁ y ¬x

⊍-proj₁ : A ⊍ ¬A → Dec A
⊍-proj₁ (inj₁ x _) = yes x
⊍-proj₁ (inj₂ _ x) = no x

⊍-proj₂ : A ⊍ ¬A → Dec ¬A
⊍-proj₂ x = ⊍-proj₁ (⊍-swap x)

⊎-to-⊍ : (A → ¬A → ⊥) → A ⊎ ¬A → A ⊍ ¬A
⊎-to-⊍ disjoint (inj₁ x) = inj₁ x (disjoint x)
⊎-to-⊍ disjoint (inj₂ y) = inj₂ y (λ x → disjoint x y)

dec²-Maybe : ∀ {a} {A : Set a} (m : Maybe A) → Is-just m ⊎ Is-nothing m
dec²-Maybe (Maybe.just x) = inj₁ (Maybe-Any.just tt)
dec²-Maybe nothing = inj₂ Maybe-All.nothing

dec²-Maybe' : ∀ (m : Maybe A) → Is-just m ⊍ Is-nothing m
dec²-Maybe' (Maybe.just x) = inj₁ (Maybe-Any.just tt) λ { (Maybe-All.just ()) }
dec²-Maybe' nothing = inj₂ Maybe-All.nothing λ ()

Is-just¬nothing : ∀ {a} {A : Set a} {m : Maybe A} → (Is-just m) → ¬ Is-nothing m
Is-just¬nothing {m = Maybe.just x} j (Maybe-All.just ())

is-just-⇒-ret-just : ∀ {a} {A : Set a} {j : Maybe A} → Is-just j → ∃[ x ] j ≡ Maybe.just x
is-just-⇒-ret-just {a} {A} {Maybe.just x} (Maybe-Any.just tt) = x , refl

ret-just-⇒-is-just : ∀ {a} {A : Set a} {x : A} {j : Maybe A} → j ≡ Maybe.just x → Is-just j
ret-just-⇒-is-just {a} {A} {j} eq rewrite eq = Maybe-Any.just tt

from-Is-just : ∀ {a} {A : Set a} {m : Maybe A} → (Is-just m) → A
from-Is-just {m = Maybe.just x} _ = x


-- richer decision combinators:
dec² : Dec A → A ⊍ ¬ A
dec² (yes p) = inj₁ p (λ ¬p → ¬p p)
dec² (no ¬p) = inj₂ ¬p ¬p

→-dec²' : ∀ {a} {b} {A : Set a} {B nB : Set b} → Dec A → (B ⊎ nB) → (A → B) ⊎ (A × nB)
→-dec²' (no ¬a) _ = inj₁ (λ a → ⊥-elim (¬a a))
→-dec²' _ (inj₁ b) = inj₁ (λ _ → b)
→-dec²' (yes a) (inj₂ ¬b) = inj₂ (a , ¬b)

→-dec² : Dec A → (B ⊍ ¬B) → (A → B) ⊍ (A × ¬B)
→-dec² (no ¬a) _ = inj₁ (λ a → ⊥-elim (¬a a)) (λ z → ¬a (z .proj₁))
→-dec² _ (inj₁ b b') = inj₁ (λ z → b) (λ z → b' (z .proj₂))
→-dec² (yes a) (inj₂ ¬b ¬b') = inj₂ (a , ¬b) (λ z → ¬b' (z a))

dec²-∀⊎ : ∀ {a b p q : Level} {A : Set a} {B : Set b} {P : A ⊎ B → Set p} {Q : A ⊎ B → Set q}
          → (∀ x → P (inj₁ x)) ⊎ (∃[ x ] Q (inj₁ x))
          → (∀ x → P (inj₂ x)) ⊎ (∃[ x ] Q (inj₂ x))
          → (∀ x → P x) ⊎ (∃[ x ] Q x)
dec²-∀⊎ (inj₁ on-A) (inj₁ on-B) = inj₁ (λ { (inj₁ x) → on-A x ; (inj₂ x) → on-B x })
dec²-∀⊎ (inj₂ (x , Qx)) _ = inj₂ ((inj₁ x) , Qx)
dec²-∀⊎ _ (inj₂ (x , Qx)) = inj₂ ((inj₂ x) , Qx)

dec²-∀× : ∀ {a b p q : Level} {A : Set a} {B : Set b} {P : A × B → Set p} {Q : A × B → Set q}
          → (∀ x → ∀ y → P (x , y)) ⊎ (∃[ x ] ∃[ y ] Q (x , y))
          → (∀ xy → P xy) ⊎ (∃[ xy ] Q xy)
dec²-∀× (inj₁ curried) = inj₁ (λ (x , y) → curried x y)
dec²-∀× (inj₂ (x , y , Qxy)) = inj₂ ((x , y) , Qxy)

module dec²-⊎-do where
  -- do-notation for decision procedures for ⊎
  _>>=_ : ∀ {a ¬a b ¬b ℓ : Level}
            {X : Set ℓ}
            {A : X → Set a} {¬A : X → Set ¬a}
            {B : Set b} {¬B : Set ¬b}
            → ((∀ x → A x ⊎ ¬A x) → B ⊎ ¬B)
            → ((∀ x → A x ⊎ ¬A x) → B ⊎ ¬B)
  _>>=_ f x = f x
  _>>_ : ∀ {a ¬a b ¬b : Level}
            {A : Set a} {¬A : Set ¬a}
            {B : Set b} {¬B : Set ¬b}
            → (A ⊎ ¬A → B ⊎ ¬B)
            → (A ⊎ ¬A → B ⊎ ¬B)
  _>>_ f x = f x

module dec²-do where
  -- do-notation for decision procedures _⊍_
  _>>=_ : ∀ {a ¬a b ¬b ℓ : Level}
            {X : Set ℓ}
            {A : X → Set a} {¬A : X → Set ¬a}
            {B : Set b} {¬B : Set ¬b}
            → ((∀ x → A x ⊍ ¬A x) → B ⊍ ¬B)
            → ((∀ x → A x ⊍ ¬A x) → B ⊍ ¬B)
  _>>=_ f x = f x
  _>>_ : ∀ {a ¬a b ¬b : Level}
            {A : Set a} {¬A : Set ¬a}
            {B : Set b} {¬B : Set ¬b}
            → (A ⊍ ¬A → B ⊍ ¬B)
            → (A ⊍ ¬A → B ⊍ ¬B)
  _>>_ f x = f x

foreach-list : ∀ {a ¬a ℓ : Level}
               {X : Set ℓ}
               {A : X → Set a}
               {¬A : X → Set ¬a}
               → (xs : List X)
               → (∀ x → A x ⊎ ¬A x)
               → ((All A xs) ⊎ (Any ¬A xs))
foreach-list [] _ = inj₁ []
foreach-list {A = A} {¬A = ¬A} (x ∷ xs) decide =
  case decide x of λ
  { (inj₁ Ax) →
    case foreach-list xs decide of λ
    { (inj₁ All-A-xs) → inj₁ (Ax ∷ All-A-xs)
    ; (inj₂ Any-¬A-xs) → inj₂ (there Any-¬A-xs)
    }
  ; (inj₂ ¬Ax) → inj₂ (here ¬Ax)
  }

foreach-finite-⊎ : ∀ {a ¬a ℓ : Level}
                   {X : Set ℓ}
                   {A : X → Set a}
                   {¬A : X → Set ¬a}
                   → FiniteType X
                   → (∀ x → A x ⊎ ¬A x)
                   → ((∀ x → A x) ⊎ (∃[ x ] ¬A x))
foreach-finite-⊎ fin decide =
  ⊎.map
    (FiniteType.All⇒∀ fin)
    Any.satisfied
    (foreach-list (FiniteType.elements fin) decide)

foreach-finite : ∀ {a ¬a ℓ : Level}
                   {X : Set ℓ}
                   {A : X → Set a}
                   {¬A : X → Set ¬a}
                   → FiniteType X
                   → (∀ x → A x ⊍ ¬A x)
                   → ((∀ x → A x) ⊍ (∃[ x ] ¬A x))
foreach-finite {A = A} {¬A = ¬A} fin decide =
  ⊎-to-⊍ disjoint (foreach-finite-⊎ fin (to-⊎ ∘ decide))
  where
    disjoint : (∀ x → A x) → (∃[ x ] ¬A x) → ⊥
    disjoint all (x , ¬Ax) = ⊍-disjoint (decide x) (all x) ¬Ax

empty? : ∀ {a} {A : Set a} → (xs : List A) → (xs ≡ []) ⊍ (∃[ x ] x ∈ xs)
empty? [] = inj₁ refl λ ()
empty? (x ∷ xs) = inj₂ (x , (here refl)) λ ()

data Is-inj₂ {a b} {A : Set a} {B : Set b} : A ⊎ B → Set (a ⊔ b) where
  inj₂ : ∀ x → Is-inj₂ (inj₂ x)

module _ {a b} {A : Set a} {B : Set b} where

  data Is-inj₁ : A ⊎ B → Set (a ⊔ b) where
    inj₁ : ∀ x → Is-inj₁ (inj₁ x)

  elim-Is-inj₁ : ∀ {x : A ⊎ B} → Is-inj₁ x → A
  elim-Is-inj₁ .{inj₁ x} (inj₁ x) = x

  elim-Is-inj₂ : ∀ {x : A ⊎ B} → Is-inj₂ x → B
  elim-Is-inj₂ .{inj₂ x} (inj₂ x) = x

  dec-inj : ∀ (x : A ⊎ B) → Is-inj₁ x ⊎ Is-inj₂ x
  dec-inj (inj₁ x) = inj₁ (inj₁ x)
  dec-inj (inj₂ y) = inj₂ (inj₂ y)

  Is-inj₁? : ∀ (x : A ⊎ B) → Dec (Is-inj₁ x)
  Is-inj₁? (inj₁ x) = yes (inj₁ x)
  Is-inj₁? (inj₂ _) = no (λ ())

  Is-inj₂? : ∀ (x : A ⊎ B) → Dec (Is-inj₂ x)
  Is-inj₂? (inj₁ _) = no (λ ())
  Is-inj₂? (inj₂ x) = yes (inj₂ x)

  -- length≥2? : ∀ (xs : List a) →
  --               (∃[ y ] ∃[ z ] (y ∈ xs) × (z ∈ xs) × y ≢ z)
  --               ⊎ (∀ y z → y ∈ xs → z ∈ xs → y ≡ z)
  -- length≥2? 

