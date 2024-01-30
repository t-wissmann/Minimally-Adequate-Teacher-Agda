open import Level
open import Relation.Binary using (Setoid)

module alaac {ℓ : Level} (I O : Setoid ℓ ℓ) where

private
  Setoid' = Setoid ℓ ℓ
