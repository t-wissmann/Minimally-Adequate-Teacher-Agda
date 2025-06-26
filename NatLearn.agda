open import Level

open import Data.Nat hiding (_⊔_)
open import Data.Product
open import Categories.Category.Core
open import Categories.Functor.Core
open import Relation.Binary.PropositionalEquality -- using (_≡_; sym; refl)
open import Categories.Category.SubCategory
open import Categories.Category.Instance.Sets
open import Data.Sum
open import Relation.Binary.PropositionalEquality.Core using (cong; cong₂)
open import Data.Sum as ⊎
open import Data.Product.Base
open import Data.Product.Base as Σ
open import Function.Base renaming (_∘_ to _∘a_)

module NatLearn (ℓ ℓr : Level) where
-- a toy example for the game of guessing naturla numbers

private
  Set' = Set ℓ

record NatQuery (X : Set') : Set' where
  constructor natQuery
  field
    hypothesis : ℕ
    if-lower : X
    if-higher : X

ℕ-Pred : Set' → Set (ℓ ⊔ Level.suc ℓr)
ℕ-Pred X = X → ℕ → Set ℓr

record Set→2^ℕ : Set (Level.suc ℓ ⊔ Level.suc ℓr) where
  field
    carrier : Set'
    _⊢_∋_ : ℕ-Pred carrier

data LearnNat (X : Set') : Set' where
  guess : NatQuery X → LearnNat X

LearnNat-Lift : ∀ X → ℕ-Pred X → ℕ-Pred (LearnNat X)
LearnNat-Lift x _∋_ (guess query) n =
  (n < hypothesis → if-lower ∋ n)
  × (n > hypothesis → if-higher ∋ n)
  where
    open NatQuery query

Sets/2^ℕ : Category _ _ _
Sets/2^ℕ = SubCategory (Sets ℓ) (record
  { U = Set→2^ℕ.carrier
  ; R = λ {X} {Y} f → ∀ {x} {n} → X ⊢ x ∋ n → Y ⊢ (f x) ∋ n
  ; Rid = λ {X} {x} {n} x∋n → x∋n
  ; _∘R_ = λ f-⊆ g-⊆ x∋n → f-⊆ (g-⊆ x∋n)
  })
  where
    open Set→2^ℕ


LearnF : Functor Sets/2^ℕ Sets/2^ℕ
LearnF = record
  { F₀ = λ X → record
       { carrier = LearnNat (carrier X)
       ; _⊢_∋_ = LearnNat-Lift (carrier X) (_⊢_∋_ X) }
  ; F₁ = λ f → (λ { (guess g1) → guess (record
       { hypothesis = hypothesis g1
       ; if-lower = Σ.proj₁ f (if-lower g1)
       ; if-higher = Σ.proj₁ f (if-higher g1)
       })}) , λ { {guess _} {_} →
         λ { (lift-lower , lift-higher) →
               Σ.proj₂ f ∘a lift-lower
               , Σ.proj₂ f ∘a lift-higher
           }
         }
  ; identity = λ { {X} {guess x} → refl }
  ; homomorphism = λ { {X} {Y} {Z} {f} {g} {guess x} → refl }
  ; F-resp-≈ = λ { {X} {Y} {f , f-⊆} {g , g-⊆} f≈g {guess x} →
             let
               open NatQuery x
             in
             cong guess (cong₂ (natQuery (hypothesis x)) f≈g f≈g)
             }
  }
  where
    open Set→2^ℕ
    open NatQuery
