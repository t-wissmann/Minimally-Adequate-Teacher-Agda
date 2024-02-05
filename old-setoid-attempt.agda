open import Level
open import Relation.Binary using (Setoid)
open import Function.Equality hiding (const;setoid)
open import Relation.Unary hiding (_∩_)
open import Relation.Unary.Properties
open import Relation.Binary
import Relation.Binary.Construct.Flip as Flip
import Relation.Binary.Construct.Intersection as Intersection
open import Relation.Binary.Construct.Intersection using (_∩_)
open import Data.Product
open import Categories.Category
open import Categories.Functor
open import Categories.Category.Instance.Setoids
open import Categories.Functor.Construction.LiftSetoids
open import Categories.Category.Construction.Comma
open import Categories.Functor.Construction.Constant
open import Categories.Category.Lift
open import Data.Product.Relation.Binary.Pointwise.NonDependent


module old-setoid-attempt {ℓ : Level} (I O : Setoid ℓ ℓ) where

private
  Setoids' = Setoids ℓ ℓ
  Setoids'' = Setoids (suc ℓ) ℓ
  module Setoids' = Category Setoids'
  Setoid' = Setoid ℓ ℓ
  Set' = Set ℓ

⟦_⟧ : {a b : Level} → Setoid a b → Set a
⟦_⟧ = Setoid.Carrier

-- the property of a predicate being invariant under Setoid equality:
PredIsInvariant : ∀ {p a b : Level} (X : Setoid a b) → Pred ⟦ X ⟧ p → Set _
PredIsInvariant X P = ∀ (x y : Carrier) → x ≈ y → P x → P y
  where open Setoid X

record InvPred {a b : Level} (X : Setoid a b) (p : Level) : Set (suc p ⊔ a ⊔ b) where
  field
    -- a predicate
    P : Pred ⟦ X ⟧ p
    -- the prove that the predicate is invariant under equality in X
    inv : PredIsInvariant X P

_<=>₁_ : {p a : Level} {X : Set a} → Rel (Pred X p) (a ⊔ p)
_<=>₁_ {p} {a} {X} =
  -- equivalence on predicates means: we have inclusions in both directions:
  _⊆_ ∩ _⊇_

<=>₁-Equivalence : {p a : Level} {X : Set a} → IsEquivalence (_<=>₁_ {p = p} {X = X})
<=>₁-Equivalence {p} {a} {X} = record
  { refl = λ {P} → (λ {x} elem → elem) , (λ {x} → λ elem → elem)
  ; sym = λ { (p1 , p2) → p2 , p1 }
  ; trans = Intersection.transitive _⊆_ _⊇_
          ⊆-trans
          λ i⊇j j⊇k → λ elem → i⊇j (j⊇k elem)
  }

IsEquivalence-precompose : {r a b : Level} {X : Set a} {Y : Set b} (R : Rel Y r)
                         → (f : X → Y)
                         → IsEquivalence R
                         → IsEquivalence (λ x1 x2 → R (f x1) (f x2))
IsEquivalence-precompose R f equiv = record
  { refl = λ {x} → refl {f x}
  ; sym = λ rel → sym rel
  ; trans = λ s1 s2 → trans s1 s2 
  }
  where
    open IsEquivalence equiv

Pred≈ : ∀ {a b : Level} → (X : Setoid a b) → Setoid _ _
Pred≈ {a} {b} X = record {
  Carrier = InvPred X (b ⊔ a) ;
  _≈_ = λ P₁ P₂ → (InvPred.P P₁) <=>₁ (InvPred.P P₂) ;
  isEquivalence = IsEquivalence-precompose (_<=>₁_ {a ⊔ b} {a} {⟦ X ⟧}) InvPred.P <=>₁-Equivalence
  }


record OQ (X : Setoid') : Set' where
  field
    input : ⟦ I ⟧
    next : O ⟶ X
  to-× : ⟦ I ⟧ × (O ⟶ X)
  to-× = input , next


OQ-setoid : (X : Setoid') → Setoid'
OQ-setoid X = record
  { Carrier = OQ X
  ; _≈_ = λ q1 q2 →
        Pointwise (Setoid._≈_ I) (Setoid._≈_ (O ⇨ X))
          (OQ.to-× q1) (OQ.to-× q2)
  ; isEquivalence =
    IsEquivalence-precompose (Pointwise (Setoid._≈_ I) (Setoid._≈_ (O ⇨ X)))
      OQ.to-× (×-isEquivalence (Setoid.isEquivalence I) (Setoid.isEquivalence (O ⇨ X)))
  }

HasPoint : ∀ (X : Setoid') → Set (suc ℓ)
HasPoint X = X ⟶ Pred≈ (I ⇨ O)

record PointedSet : Set (suc ℓ) where
  field
    obj : Setoid'
    has-point : HasPoint obj

PreservesPoint : ∀ {X Y : Setoid'} (px : HasPoint X) (py : HasPoint Y) →
                 (f : X ⟶ Y)
                 → Set _
PreservesPoint {X} {Y} px py f = ∀ (x : ⟦ X ⟧) →
  (InvPred.P (px ⟨$⟩ x)) ⊆ (InvPred.P (py ⟨$⟩ (f ⟨$⟩ x)))


record PredicateLifting (F : Endofunctor Setoids') : Set (suc ℓ) where
  private
    module F = Functor F
  field
    pred-lift : ∀ {X} → HasPoint X → HasPoint (F.₀ X)
    preserve-maps : ∀ {X} {Y} (f : X ⟶ Y)
                    → (px : HasPoint X) → (py : HasPoint Y)
                    → PreservesPoint px py f
                    → PreservesPoint (pred-lift px) (pred-lift py) (F.₁ f)

-- OQ-lift-obj : ∀ X → HasPoint X → HasPoint (OQ-setoid X)
-- OQ-lift-obj X X-point = {!!}

-- a category, where the morphisms need to preserve and reflect the predicates
Setoids/IO-strict : Category _ _ _
Setoids/IO-strict = Comma {A = Setoids'} {B = Setoids''} {C = Setoids''}
    (LiftSetoids (suc ℓ) ℓ) (const (Pred≈ (I ⇨ O)))

-- predlift-Functor : (F : Endofunctor Setoids') →
