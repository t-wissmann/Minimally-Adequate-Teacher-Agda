{-# OPTIONS --safe #-}
open import Level

open import Categories.Category.Core
open import Categories.Functor.Core
open import Relation.Binary.Definitions using (Substitutive)
open import Data.Product
open import Relation.Binary.PropositionalEquality -- using (_≡_; sym; refl)

module ByForgetful {o ℓ e} (C : Category o ℓ e)  where
-- define a functor via a suggested forgetful functor

open Category C
open import Categories.Category.SubCategory C

private
  variable
    ℓ' ℓ'' i : Level

record Forgetful {i} (I : Set i) {ℓ' ℓ''} : Set (o ⊔ ℓ ⊔ e ⊔ i ⊔ suc ℓ' ⊔ suc ℓ'') where
  field
    -- U₀ : I → Obj
    subcat : SubCat {_} {ℓ'} I
  open SubCat subcat public

  field
    Hom : I → I → Set ℓ''
    U₁ : ∀ {a} {b} → Hom a b → (U a ⇒ U b)
    R-U₁ : ∀ {a} {b} → (f : Hom a b) → R (U₁ f)
    mkHom : ∀ {a} {b} → (f : U a ⇒ U b) → R f → Σ[ f' ∈ Hom a b ] U₁ f' ≈ f
    -- mkHom-prop : ∀ f → (Rf : R f) → U₁ (mkHom f Rf) ≡ f
    -- Hom : I → I → Set ℓ'
    -- U₁ : ∀ {A} {B} → Hom A B → U₀ A ⇒ U₀ B
    -- I-id : ∀ {A} → Hom A A
    -- I-∘ : ∀ {A} {B} {C} → Hom A B → Hom B C → Hom A C
    -- U-id : ∀ A → U₁ I-id ≈ id {U₀ A}
    -- U-∘ : ∀
  _∘'_ : ∀ {A} {B} {C} → Hom B C → Hom A B → Hom A C
  _∘'_ {A} {B} {C} f g = proj₁ (mkHom (U₁ f ∘ U₁ g) (R-U₁ f ∘R R-U₁ g))

  U₁-∘ : ∀ {A} {B} {C} {f : Hom B C} {g : Hom A B} → U₁ (f ∘' g) ≈ U₁ f ∘ U₁ g
  U₁-∘ {f = f} {g = g} = proj₂ (mkHom (U₁ f ∘ U₁ g) (R-U₁ f ∘R R-U₁ g))
  U₁id = λ {A} → proj₂ (mkHom id (Rid {A}))

SubCategory' : {I : Set i} → Forgetful I {ℓ' = ℓ'} {ℓ'' = ℓ''} → Category i ℓ'' e
SubCategory' {I = I} subc = record
  { Obj = I
  ; _⇒_ = Hom
  ; _≈_ = λ f g → U₁ f ≈ U₁ g
  ; id = proj₁ (mkHom id Rid)
  ; _∘_ = _∘'_
  ; assoc = λ {A} {B} {C} {D} {f} {g} {h} →
      begin
      U₁ ((h ∘' g) ∘' f)     ≈⟨ U₁-∘ ⟩
      U₁ (h ∘' g) ∘ U₁ f     ≈⟨  U₁-∘ ⟩∘⟨refl ⟩
      (U₁ h ∘ U₁ g) ∘ U₁ f     ≈⟨ assoc ⟩
      U₁ h ∘ (U₁ g ∘ U₁ f)     ≈⟨ refl⟩∘⟨ U₁-∘ ⟨
      U₁ h ∘ U₁ (g ∘' f)     ≈⟨ U₁-∘ ⟨
      U₁ (h ∘' (g ∘' f))
      ∎
  ; sym-assoc = λ {A} {B} {C} {D} {f} {g} {h} →
      begin
      U₁ (h ∘' (g ∘' f)) ≈⟨ U₁-∘ ⟩
      U₁ h ∘ U₁ (g ∘' f) ≈⟨ refl⟩∘⟨ U₁-∘ ⟩
      U₁ h ∘ (U₁ g ∘ U₁ f) ≈⟨ sym-assoc ⟩
      (U₁ h ∘ U₁ g) ∘ U₁ f ≈⟨  U₁-∘ ⟩∘⟨refl ⟨
      U₁ (h ∘' g) ∘ U₁ f ≈⟨ U₁-∘ ⟨
      U₁ ((h ∘' g) ∘' f)
      ∎
  ; identityˡ = λ {A} {B} {f} →
      begin
      _ ≈⟨ U₁-∘ ⟩
      _ ≈⟨ U₁id  ⟩∘⟨refl ⟩
      _ ≈⟨ identityˡ ⟩
      _ ∎
  ; identityʳ =
      begin
      _ ≈⟨ U₁-∘ ⟩
      _ ≈⟨ refl⟩∘⟨ U₁id ⟩
      _ ≈⟨ identityʳ ⟩
      _ ∎
  ; identity² =
      begin
      _ ≈⟨ U₁-∘ ⟩
      _ ≈⟨ U₁id ⟩∘⟨ U₁id ⟩
      _ ≈⟨ identity² ⟩
      _ ≈⟨ U₁id ⟨
      _ ∎
  ; equiv = record
    { refl = λ {x} → Equiv.refl
    ; sym = Equiv.sym
    ; trans = Equiv.trans
    }
  ; ∘-resp-≈ = λ eq1 eq2 →
      begin
      U₁ (_ ∘' _) ≈⟨ U₁-∘ ⟩
      U₁ _ ∘ U₁ _ ≈⟨ ∘-resp-≈ eq1 eq2 ⟩
      U₁ _ ∘ U₁ _ ≈⟨ U₁-∘ ⟨
      U₁ (_ ∘' _) ∎
  }
  where
    open Forgetful subc
    open HomReasoning

Forget : {ℓ' ℓ'' : Level} {I : Set i} {S : Forgetful I {ℓ' = ℓ'} {ℓ'' = ℓ''}} → Functor (SubCategory' S) C
Forget {S = S} =
  record
  { F₀ = U
  ; F₁ = U₁
  ; identity = U₁id
  ; homomorphism = U₁-∘
  ; F-resp-≈ = λ f≈g → f≈g
  }
  where
    open Forgetful S
