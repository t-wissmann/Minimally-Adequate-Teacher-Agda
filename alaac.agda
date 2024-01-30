open import Level
open import Relation.Binary using (Setoid)
open import Function.Equality
open import Relation.Unary

module alaac {ℓ : Level} (I O : Setoid ℓ ℓ) where

private
  Setoid' = Setoid ℓ ℓ
  Set' = Set ℓ


⟦_⟧ : {a b : Level} → Setoid a b → Set a
⟦_⟧ = Setoid.Carrier


record OQ (X : Setoid') : Set' where
  field
    input : ⟦ I ⟧
    next : O ⟶ X
  -- lifting: OQ(o,gamma) = { L in M | L ∈ p(gamma(L(input))) }

record Pointed (X : Setoid') : Set (suc ℓ) where
  field
    prop : ⟦ X ⟧ → Pred (I ⟶ O) ℓ
