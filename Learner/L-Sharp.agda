{-# OPTIONS --safe  #-}

open import Level
open import Data.Empty
open import Data.Unit
open import Data.Maybe hiding (_>>=_)
import Data.Vec as Vec
open import Data.Nat using (ℕ; _+_)
import Data.Maybe as Maybe
import Data.Maybe using (Is-just)
import Data.Maybe.Properties as Maybe
import Data.Maybe.Relation.Unary.Any as Maybe-Any
import Data.Maybe.Relation.Binary.Connected as Maybe
open import Data.Sum
open import Data.List
import Data.List as List
open import Data.List.Properties as List
open import Data.List.NonEmpty using (List⁺)
import Data.List.NonEmpty as List⁺
open import Data.List.Base
import Data.List.Base as L
import Data.List.Reverse as Rev
open import Function.Base
open import Data.Product
import Data.Product as Prod
open import Agda.Builtin.Equality
open import Relation.Binary
open import Relation.Nullary
open import Relation.Binary.PropositionalEquality.Core
open import Relation.Binary.PropositionalEquality
open import Data.List.Relation.Binary.Prefix.Heterogeneous using (Prefix)
import Data.List.Relation.Binary.Prefix.Heterogeneous as Pref
import Data.List.Relation.Binary.Prefix.Heterogeneous.Properties as Pref
open import Data.List.Membership.Propositional
import Data.List.Membership.Propositional as ListMem
import Data.List.Relation.Binary.Pointwise as List
open import Data.List.Membership.Propositional.Properties
open import Data.List.Relation.Unary.All as List
open import Data.List.Relation.Unary.All as List-All
open import Data.List.Relation.Unary.AllPairs
import Data.List.Relation.Unary.AllPairs as AllPairs
open import Data.List.Relation.Unary.All.Properties as List
open import Data.List.Relation.Unary.Any as List
import Relation.Unary as Unary
import Relation.Binary as Binary
open import Relation.Nullary.Decidable.Core

open import Partial-Map
open import Finite
open import Auxiliary-Definitions

module Learner.L-Sharp {ℓ : Level} (I O : Set ℓ)
                       (_≟_ : DecidableEquality I)
                       (_≟o_ : DecidableEquality O)
                       (list-I : List I)
                       (list-I-complete : ∀ i → i ∈ list-I) where

open import Mealy I O
open import Learning-Types (List⁺ I) O Mealy-Machine-Fin Mealy-Machine-Fin Mealy-Machine-Fin.⟦_⟧+

ObsTree : Set ℓ
ObsTree = List I ⇀ O

_≟l_ : DecidableEquality (List I)
_≟l_ = ≡-dec _≟_

check-entry : (w : List I) → (List I × O) → Set ℓ
check-entry w = λ { (v , o) → w ≡ v }
check-entry-dec : (w : List I) → Unary.Decidable (check-entry w)
check-entry-dec w (v , _) with (w ≟l v)
... | (yes x) rewrite x = yes refl
... | (no x) = no x

ex-degenerate : (w vz wz : List I) → Dec (∃[ z ] z ≡ vz × w ++ z ≡ wz)
ex-degenerate w vz wz with ((w ++ vz) ≟l wz)
... | (yes eq) rewrite eq = yes (vz , (refl , eq))
... | (no ineq) = no (λ { (z , (eq1 , eq2)) → ineq (subst _ eq1 eq2) })

common-suffix-dec : (v w vz wz : List I) → Dec (∃[ z ] v ++ z ≡ vz × w ++ z ≡ wz)
common-suffix-dec [] [] vz wz with (vz ≟l wz)
... | (yes proof) rewrite proof = yes (wz , refl , refl)
... | (no ineq) = no (λ { (z , (z≡vz , z≡wz)) → ineq (trans (sym z≡vz) z≡wz)})
common-suffix-dec [] w vz wz = ex-degenerate w vz wz
common-suffix-dec v [] vz wz =
  map′ (Prod.map₂ Prod.swap) (Prod.map₂ Prod.swap)
    (ex-degenerate v wz vz)
common-suffix-dec (v1 ∷ v) w [] wz = no (λ ())
common-suffix-dec (v1 ∷ v) w (v2 ∷ vz) wz with (v1 ≟ v2)
... | (yes proof) rewrite proof =
      map′ (Prod.map₂ (Prod.map₁ (cong _)))
           (Prod.map₂ (Prod.map₁ λ { refl → refl }))
           (common-suffix-dec v w vz wz)
... | (no ineq) = no (λ { (z , (refl , _))→ ineq refl})

find-entry : (entries : List (List I × O)) → (w : List I) → Dec (∃[ o ] (w , o) ∈ entries)
find-entry [] w = no (λ ())
find-entry ((w' , o) ∷ entries) w with (check-entry-dec w (w' , o))
... | yes eq rewrite eq = yes (o , (here refl))
... | no hd with (find-entry entries w)
...         | yes (o , bc) = yes (o , (there bc))
...         | no tl = no λ
                      { (_ , here refl) → hd refl
                      ; (o , there tl') → tl (o , tl')
                      }

find-by-prefix : List I → List (List I) → List (List I)
find-by-prefix prefix = filter (Pref.prefix? _≟_ prefix)

module _ {a b r} {A : Set a} {B : Set b} {R : REL A B r} where
  prefix-view? : Decidable R → Decidable (Pref.PrefixView R)
  prefix-view? dec-R short long = map′ Pref.toView Pref.fromView (Pref.prefix? dec-R short long)

module _ {a} {A : Set a} where
  _≤_ : REL (List A) (List A) a
  _≤_ = Pref.Prefix _≡_

  prefix-unsnoc : ∀ {v} {w} {x} → v ≤ (w ∷ʳ x) → v ≤ w ⊎ v ≡ (w ∷ʳ x)
  prefix-unsnoc {[]} {w} {x} Prefix.[] = inj₁ Prefix.[]
  prefix-unsnoc {y ∷ .[]} {[]} {x} (y≡x Prefix.∷ Prefix.[]) rewrite y≡x = inj₂ refl
  prefix-unsnoc {y ∷ v} {y' ∷ w} {x} (y≡y' Prefix.∷ v≤wx) rewrite y≡y' with (prefix-unsnoc v≤wx)
  ... | inj₁ v≤w = inj₁ (refl Prefix.∷ v≤w)
  ... | inj₂ eq rewrite eq = inj₂ refl

module _ {a} {A : Set a} where
  ProperPrefix : List A → List A → Set a
  ProperPrefix v w = ∃[ z ](v ++ List⁺.toList z ≡ w)

  Proper⇒View : {l₁ l₂ : List A} → ProperPrefix l₁ l₂ → Pref.PrefixView _≡_ l₁ l₂
  Proper⇒View (z , eq) rewrite (sym eq) = Pref._++_ (List.refl refl) (List⁺.toList z)

  pointwise-≡ : {l₁ l₂ : List A} → List.Pointwise _≡_ l₁ l₂ → l₁ ≡ l₂
  pointwise-≡ List.[] = refl
  pointwise-≡ (x∼y List.∷ eq) rewrite x∼y rewrite (pointwise-≡ eq) = refl

  proper-prefix? : Decidable _≡_ → Binary.Decidable ProperPrefix
  proper-prefix? dec-≡ v w with (prefix-view? dec-≡ v w)
  ... | yes (eq Pref.++ x ∷ z) rewrite pointwise-≡ eq = yes ((x List⁺.∷ z) , refl)
  ... | yes (eq Pref.++ [])  rewrite pointwise-≡ eq = no (λ { (z , eq') →
                case (++-cancelˡ _ (List⁺.toList z) [] eq') of λ ()
                })
  ... | no bc = no λ { z → bc (Proper⇒View z) }

Prefix-Closed : List (List I) → Set ℓ
Prefix-Closed l = flip All l λ w → ∀ v → v ≤ w → v ∈ l

Prefix-Closed∈ : List (List I) → Set ℓ
Prefix-Closed∈ l = ∀ w → w ∈ l → ∀ v → v ≤ w → v ∈ l

module Observation-Cache (f : List I ⇀ O) where
  -- apartness relation in the observation tree. It is crucial
  -- that the witness is non-empty. We only add the ε⊢ notation
  -- for readability.
  _ε⊢_#_ : List I → List I → List I → Set ℓ
  z ε⊢ v # w =
      ∃[ o₁ ] ∃[ o₂ ]
      (f (v ++ z) ≡ just o₁)
      × (f (w ++ z) ≡ just o₂)
      × (o₁ ≢ o₂)
  -- I would have prefered to define _ε⊢_#_ as a record with
  -- a constructor named 'conflict', but then the pattern matching
  -- later does not automatically infer some of the equalities
  pattern conflict o₁ o₂ fo₁ fo₂ o₁≢o₂ = o₁ , o₂ , fo₁ , fo₂ , o₁≢o₂

  _⊢_#_ : List⁺ I → List I → List I → Set ℓ
  z ⊢ v # w = (List⁺.toList z) ε⊢ v # w

  _#_ : List I → List I → Set ℓ
  v # w = ∃[ z ](z ⊢ v # w)

  -- Compatibility for maybe-outputs:
  _∼ₒ_ : Maybe O → Maybe O → Set ℓ
  o₁ ∼ₒ o₂ = Maybe.Connected _≡_ o₁ o₂
  -- ¬∼ₒ⇒≢ : ∀ o₁ o₂ → ¬ (o₁ ∼ₒ o₂) → (Is-just o₁ × Is-just o₂ × o₁ ≢ o₂)

  -- Two maybe-outputs are either compatible or they are both 'just' and different:
  ∼ₒ-dec² : ∀ o₁ o₂ → (o₁ ∼ₒ o₂) ⊎ (Is-just o₁ × Is-just o₂ × o₁ ≢ o₂)
  ∼ₒ-dec² o₁ o₂ with (Maybe.connected? _≟o_ o₁ o₂)
  ∼ₒ-dec² o₁ o₂ | yes witness = inj₁ witness
  ∼ₒ-dec² nothing (just _)    | no bc = ⊥-elim (bc Maybe.nothing-just)
  ∼ₒ-dec² nothing nothing     | no bc = ⊥-elim (bc Maybe.nothing)
  ∼ₒ-dec² (just _) nothing    | no bc = ⊥-elim (bc Maybe.just-nothing)
  ∼ₒ-dec² (just o₁) (just o₂) | no bc =
    inj₂ ((Maybe-Any.just tt) , ((Maybe-Any.just tt) , λ { refl → bc (Maybe.just refl)}))

  -- The complement of apartness: uncertain bisimulation ∼.
  -- Again, it is important that the witness 'z' must be non-empty
  _∼_ : List I → List I → Set ℓ
  v ∼ w = ∀ z → f (v ++ List⁺.toList z) ∼ₒ f (w ++ List⁺.toList z)

  #-sym : Symmetric _#_
  #-sym {v} {w} (z , conflict o₁ o₂ fo₁ fo₂ neq) = z , conflict o₂ o₁ fo₂ fo₁ (≢-sym neq)

  #-irreflexive : ∀ {v} → ¬ (v # v)
  #-irreflexive {v} (z , conflict o₁ o₂ fo₁ fo₂ neq) =
    neq (Maybe.just-injective (trans (sym fo₁) fo₂))

  -- # is weakly co-transitive
  #-weakly-cotrans : ∀ {u v w z : List I}
              → (z ε⊢ v # w)
              → Is-just (f (u ++ z))
              → (z ε⊢ u # v) ⊎ (z ε⊢ u # w)
  #-weakly-cotrans {u} {v} {w} {z} (conflict fv fw eq-fvz eq-fwz o-v≢o-w) is-j with (f (u ++ z)) | is-j
  ... | nothing | ()
  ... | (just fu) | _ with (fu ≟o fv) | (fu ≟o fw)
  ...                 | no fu≢fv | _ = inj₁ (conflict fu fv refl eq-fvz fu≢fv)
  ...                 | _ | no fu≢fw = inj₂ (conflict fu fw refl eq-fwz fu≢fw)
  ...                 | yes fu≡fv | yes fu≡fw = ⊥-elim (o-v≢o-w (trans (sym fu≡fv) fu≡fw))

  -- not being apart implies compatiblity
  ¬#-to-∼ : ∀ {v} {w} → ¬ (v # w) → (v ∼ w)
  ¬#-to-∼ {v} {w} ¬# z with (∼ₒ-dec² _ _)
  ... | inj₁ witness = witness
  ... | inj₂ (j-fvz , j-fwz , ineq) =
        let
          o₁ , eq-o₁ = is-just-⇒-ret-just j-fvz -- TODO: turn 'is-just-⇒-ret-just' into a pattern
          o₂ , eq-o₂ = is-just-⇒-ret-just j-fwz
          open ≡-Reasoning
        in
        ⊥-elim (¬# (z , conflict o₁ o₂ eq-o₁ eq-o₂ λ o₁≡o₂ → ineq
          (begin
            f (v ++ _) ≡⟨ eq-o₁ ⟩
            _ ≡⟨ cong just o₁≡o₂ ⟩
            _ ≡⟨  sym eq-o₂ ⟩
            f (w ++ _)
          ∎)))

  ∼-refl : ∀ {v} → (v ∼ v)
  ∼-refl = ¬#-to-∼ #-irreflexive

  -- The converse direction holds, too:
  ∼-to-¬# : ∀ {v} {w} → (v ∼ w) → ¬ (v # w)
  ∼-to-¬# {v} {w} v∼w (z , conflict o₁ o₂ fv fw o₁≢o₂) with (v∼w z)
  ... | o₁∼ₒo₂ rewrite fv rewrite fw with (Maybe.just o₁≡o₂) ← o₁∼ₒo₂ =
    o₁≢o₂ o₁≡o₂


  -- a 'guarded' version:
  _#g_ : List I → List I → Set ℓ
  v #g w = ∃[ u ] (Is-just (f u)) × ∃[ z ] (v ++ List⁺.toList z ≡ u) × (z ⊢ v # w)

  #g⇒# : ∀ {v} {w} → v #g w → v # w
  #g⇒# {v} {w} (u , _ , z , _ , z⊢v#w) = z , z⊢v#w

  #⇒#g : ∀ {v} {w} → v # w → v #g w
  #⇒#g {v} {w} (z , conflict o₁ o₂ fo₁ fo₂ o₁≢o₂) = (v ++ List⁺.toList z) , ret-just-⇒-is-just fo₁ , z , (refl , (conflict o₁ o₂ fo₁ fo₂ o₁≢o₂))

  ⊢#-dec : ∀ z v w → Dec (z ⊢ v # w)
  ⊢#-dec z v w with f (v ++ List⁺.toList z) in fv | f (w ++ List⁺.toList z) in fw
  ... | nothing | _ = no λ { () }
  ... | _ | nothing = no λ { () }
  ... | just o₁ | just o₂ with (o₁ ≟o o₂)
  ...               | yes eq = no λ { (conflict o1' o2' refl refl neq) → neq eq }
  ...               | no neq = yes (conflict o₁ o₂ refl refl neq)

  decide-guarded-part : ∀ v w u → Dec (∃[ z ] (v ++ List⁺.toList z ≡ u) × (z ⊢ v # w))
  decide-guarded-part v w u with (proper-prefix? _≟_ v u)
  ... | no v-not-pref-u = no (λ { (z , pref , _) → v-not-pref-u (z , pref) })
  ... | yes (z , z-prop) with (⊢#-dec z v w)
  ...         | (yes z⊢v#w) = yes (z , (z-prop , z⊢v#w))
  ...         | (no no-⊢#) = no (λ { (z' , refl , z'⊢v#w) →
              let
                z≡z' : List⁺.toList z ≡ List⁺.toList z'
                z≡z' = ++-cancelˡ v _ _ z-prop
                witness : z ⊢ v # w
                witness = subst (λ - → - ε⊢ v # w) (sym z≡z') z'⊢v#w
              in
              no-⊢# witness })

  module Decide-# {l : List (List I)} (dom : HasFiniteDomain f l) where
    #-dec : Binary.Decidable _#_
    #-dec v w = map′ #g⇒# #⇒#g (finite-domain-∃-dec f (decide-guarded-part v w) dom)

    ∼-dec : Binary.Decidable _∼_
    ∼-dec v w = map′ ¬#-to-∼ ∼-to-¬# (¬? (#-dec v w))

    #-dec² : ∀ v w → (v # w) ⊎ (v ∼ w)
    #-dec² v w with (#-dec v w)
    ... | (yes witness) = inj₁ witness
    ... | (no bc) = inj₂ (¬#-to-∼ bc)

module Observation-Cache-With-Explicit-f (f : List I ⇀ O) where
  open Observation-Cache renaming (_ε⊢_#_  to _⊧_ε⊢_#_; _⊢_#_ to _⊧_⊢_#_; _#_ to _⊧_#_) public

module Monotonicity {f g : List I ⇀ O} where
  open Observation-Cache-With-Explicit-f
  open Order⇀

  ε⊢#-monotone : f ⊑ g → ∀ z → _⊧_ε⊢_#_ f z ⇒ _⊧_ε⊢_#_ g z
  ε⊢#-monotone f⊑g z {x} {y} (conflict o-x o-y f-xz f-yz neq) =
    (conflict o-x o-y (⊑-elim f⊑g f-xz) (⊑-elim f⊑g f-yz) neq)

  ⊢#-monotone : f ⊑ g → ∀ z → _⊧_⊢_#_ f z ⇒ _⊧_⊢_#_ g z
  ⊢#-monotone f⊑g z {x} {y} x#y =
    ε⊢#-monotone f⊑g (List⁺.toList z) {x} {y} x#y

  #-monotone : f ⊑ g → _⊧_#_ f ⇒ _⊧_#_ g
  #-monotone f⊑g {x} {y} (z , x#y) =
    (z , ⊢#-monotone f⊑g z {x} {y} x#y)


module Observation-List (all-observations : List (List I × O)) where
  observe : List I ⇀ O
  observe = List-to-⇀ _≟l_ all-observations

  observe-domain : HasFiniteDomain observe (L.map proj₁ all-observations)
  observe-domain = List-to-finite-domain _≟l_ all-observations

  module Basis (basis : List (List I)) where
    open Observation-Cache observe
    open Decide-# observe-domain

    Basis : Set ℓ
    Basis = Element basis

    access : Basis → List I
    access (b ∈') = b

    _≈_ : Basis → Basis → Set ℓ
    _≈_ b₁ b₂ = access b₁ ≡ access b₂

    -- A (frontier-) state is isolated if it is apart from all basis states:
    IsIsolated : Basis → I → Set ℓ
    IsIsolated (b ∈') i = ∀ ((b' ∈') : Basis) → (b L.∷ʳ i) # b'
    -- dec-IsIsolated : Binary.Decidable IsIsolated
    -- dec-IsIsolated b i = all? (#-dec observe-domain _) _

    -- Note that we do not require that b++i is already outside
    -- fine because if b++i happens to be isolated, it must necessarily
    -- be a non-basis state:
    IsIsolated⇒NotInBasis : ∀ (b : Basis) (i : I)
                          → IsIsolated b i
                          → (access b L.∷ʳ i) ∉ basis
    IsIsolated⇒NotInBasis (b ∈⊣ b∈basis) i isol bi∈basis =
      #-irreflexive (isol (_ ∈⊣ bi∈basis))

    -- The opposite of isolated frontier states:
    Identifiable : ∀ (b : Basis) (i : I) → Set ℓ
    Identifiable b i = ∃[ b' ] ((access b L.∷ʳ i) ∼ access b')

    -- Either all frontier states are identifiable or
    -- there is some isolated frontier state:
    dec²-SomeIsolatedState : (∃[ b ] ∃[ i ] IsIsolated b i)
                             ⊎ (∀ b i → Identifiable b i)
    dec²-SomeIsolatedState =
      Data.Sum.swap $
      let open dec²M in do
      b ← dec²-Element
      i ← dec²-finite list-I-complete
      Data.Sum.swap
      b' ← dec²-Element
      #-dec² (access b ∷ʳ i) (access b')

    -- The basis is complete, if we know the output of every basis state for every input
    BasisComplete : Set ℓ
    BasisComplete = ∀ (b : Basis) (i : I) → Is-just (observe (access b L.∷ʳ i))
    LackingFrontier = ∃[ b ] ∃[ i ] Is-nothing (observe (access b L.∷ʳ i))

    -- a direct decision procedure:
    dec²-BasisComplete : BasisComplete ⊎ LackingFrontier
    dec²-BasisComplete =
      let open dec²M in do
      b ← dec²-Element
      i ← dec²-finite list-I-complete
      dec²-Maybe (observe (access b L.∷ʳ i))

    dec²-LackingFrontier : LackingFrontier ⊎ BasisComplete
    dec²-LackingFrontier = Data.Sum.swap dec²-BasisComplete


    -- The property of a frontier state not being identified yet:
    AmbiguousFrontier : Basis → I → Set ℓ
    AmbiguousFrontier b i =
       ∃[ b₁ ] ∃[ b₂ ] -- and two basis states
       (access b ∷ʳ i) ∼ access b₁ -- which are both compatible to b++i
       × (access b ∷ʳ i) ∼ access b₂
       × (access b₁ ≢ access b₂) -- but which are distinct

    -- The property of a frontier state being identified or isolated:
    ≤1-Basis : Basis → I → Set ℓ
    ≤1-Basis b i = ∀ b₁ b₂
        → (access b ∷ʳ i) ∼ access b₁
        → (access b ∷ʳ i) ∼ access b₂
        → access b₁ ≡ access b₂

    dec²-AmbiguousFrontier : (∃[ b ] ∃[ i ] AmbiguousFrontier b i) ⊎ (∀ b i → ≤1-Basis b i)
    dec²-AmbiguousFrontier =
      let open dec²M in do
      Data.Sum.swap
      b ← dec²-Element
      i ← dec²-finite list-I-complete
      b₁ ← dec²-Element
      b₂ ← dec²-Element
      →-dec² $ ∼-dec (access b ∷ʳ i) (access b₁)
      →-dec² $ ∼-dec (access b ∷ʳ i) (access b₂)
      dec² $ access b₁ ≟l access b₂


    module Hypothesis-on-Basis-Defs (M : Mealy-Machine-on Basis) where
      open Mealy-Machine-on M
      AccessBasisGlobal = ∀ (b : Basis) → δ₀* (access b) ≡ b
      AccessBasisLocal = ∀ (b : Basis) (i : I)
                         → (access b ∷ʳ i) ∈ basis
                         → access (δ b i) ≡ access b ∷ʳ i
      Access-Local⇒Global : Prefix-Closed∈ basis
                            → Injective access
                            → access q₀ ≡ []
                            → AccessBasisLocal
                            → AccessBasisGlobal
      Access-Local⇒Global pref-closed inj-acc q₀≡[] local (final-b' ∈⊣ witn)  =
        helper final-b' (Rev.reverseView final-b') witn
        where
          helper : (l : List I) → Rev.Reverse l → (contained : l ∈ basis) → δ₀* (access (l ∈⊣ contained)) ≡ (l ∈⊣ contained)
          helper .[] Rev.[] contained = inj-acc q₀≡[]
          helper .(xs ∷ʳ i) (xs Rev.∶ rl ∶ʳ i) contained rewrite (δ₀*-snoc xs i) = inj-acc goal
            where
              xs∈basis : xs ∈ basis
              xs∈basis = pref-closed (xs ∷ʳ i) contained xs (Pref.fromView (List.refl refl Pref.++ i ∷ []))
              b : Basis
              b = xs ∈⊣ xs∈basis
              rec : δ₀* (access b) ≡ b
              rec = helper xs rl xs∈basis
              goal : access (δ (δ* q₀ xs) i) ≡ xs ∷ʳ i
              goal rewrite rec = local _ _ contained

    record HypothesisOnBasis : Set ℓ where
      -- In the paper, it is called 'hypothesis containing the basis'.
      field
        mealy-machine : Mealy-Machine-on Basis
      open Mealy-Machine-on mealy-machine public
      open Hypothesis-on-Basis-Defs public

      to-Mealy : Mealy-Machine ℓ
      to-Mealy = record { states = Basis ; finite-states = Element-Finite  ; structure = mealy-machine }
      module to-Mealy = Mealy-Machine to-Mealy

      to-Mealy-Fin : Mealy-Machine-Fin
      to-Mealy-Fin = Mealy-Machine.to-Mealy-Machine-Fin to-Mealy
      module to-Mealy-Fin = Mealy-Machine-Fin to-Mealy-Fin

      to-Mealy-Equiv : Equiv.Mealy-Equivalent _≡_ mealy-machine to-Mealy-Fin.structure
      to-Mealy-Equiv = to-Mealy.equivalent-Fin

      field
        -- A hypothesis is a Mealy machine such that:
        access-basis : AccessBasisLocal mealy-machine

    record CounterExample (Hyp : HypothesisOnBasis) : Set ℓ where
      module Hyp = HypothesisOnBasis Hyp
      field
        -- an input sequence leading to a conflict
        w : List I
        z : List⁺ I
        hyp#obs : z ⊢ access (Hyp.δ₀* w) # w


module Observation-List-Extension where
  open Observation-List
  open Order⇀

  extend-observe-⊑ : ∀ x l → Is-nothing (observe l (proj₁ x)) → observe l ⊑ observe (x ∷ l)
  extend-observe-⊑ (i , o) l i∉dom = ⇀-∷-⊑ _≟l_ i o l i∉dom

record L#-State : Set ℓ where
  field
    all-observations : List (List I × O)
    basis : List (List I)

  open Observation-List all-observations public
  open Observation-Cache observe public
  open Decide-# public
  open Basis basis public

  field
    prefix-closed : Prefix-Closed basis
    basis-distinct : AllPairs _#_ basis
    []∈basis : [] ∈ basis

  access-injective : Injective access
  access-injective = val-injective (AllPairs.map (λ { x#x refl → #-irreflexive x#x }) basis-distinct)



module L#-steps (st : L#-State) where
  open L#-State st

  -- Adding a new observation:
  add-observation : (i : List⁺ I) (o : O) → Is-nothing (observe (List⁺.toList i)) → L#-State
  add-observation i o i∉obs = record
      { all-observations = (List⁺.toList i , o) ∷ all-observations
      ; basis = basis
      ; prefix-closed = prefix-closed
      ; basis-distinct = AllPairs.map (#-monotone (extend-observe-⊑ (List⁺.toList i , o) all-observations i∉obs)) basis-distinct
      ; []∈basis = []∈basis
      }
      where
        open Monotonicity
        open Observation-List-Extension

  -- Rule R1: If a frontier state is isolated, then we can extend the basis with it:
  extend-basis : (b : Basis) (i : I) → IsIsolated b i → L#-State
  extend-basis b i isol = record
    { all-observations = all-observations
    ; basis = b++i ∷ basis
    ; prefix-closed = new-prefix-closed
    ; basis-distinct = new-basis-distinct
    ; []∈basis = there []∈basis
    }
    where
      b++i = access b ∷ʳ i

      new-prefix-closed : Prefix-Closed (b++i ∷ basis)
      new-prefix-closed = goal ∷ List-All.map (λ x v x₁ → there (x v x₁)) prefix-closed
        where
          goal : (v : List I) → v ≤ b++i → v ∈ (b++i ∷ basis)
          goal v v≤b++i with prefix-unsnoc v≤b++i
          ... | inj₁ v≤b = there (All⇒∀Element prefix-closed b v v≤b)
          ... | inj₂ eq = here eq

      new-basis-distinct : AllPairs _#_ (b++i ∷ basis)
      new-basis-distinct = ∀Element⇒All (λ b' → isol b') ∷ basis-distinct

  List⁺-comm-∷ʳ : ∀ {a} {A : Set a} (xs : List A) x → List⁺.toList (xs List⁺.∷ʳ x) ≡ xs L.∷ʳ x
  List⁺-comm-∷ʳ [] x = refl
  List⁺-comm-∷ʳ (hd ∷ xs) x rewrite (List⁺-comm-∷ʳ xs x) = refl

  toList-++⁺ : ∀ {a} {A : Set a} (x : List A) (y : List⁺ A) → List⁺.toList (x List⁺.++⁺ y) ≡ (x ++ List⁺.toList y)
  toList-++⁺ [] y = refl
  toList-++⁺ (x ∷ xs) y rewrite (toList-++⁺ xs y) = refl

  -- Rule R2: If a basis state is undefined for some input, run an output query for it:
  extend-frontier : LackingFrontier → LearnQuery* L#-State 1
  extend-frontier (b , i , i∉obs) rewrite (sym (List⁺-comm-∷ʳ (access b) i)) =
    let open LearnQuery*-do in
    do
    let b++i = (access b List⁺.∷ʳ i)
    o <- runOutputQuery b++i
    return {_} {0} $ add-observation b++i o i∉obs

  -- Rule R3: If a frontier state b++i can be identified with more than one
  -- basis state, run an output query to separate it from at least one of the
  -- basis states:
  deambiguate-frontier : ∀ b i → AmbiguousFrontier b i → LearnQuery* L#-State 1
  deambiguate-frontier b i (b₁ , b₂ , f∼b₁ , f∼b₂ , b₁≢b₂) =
    let
      -- the frontier state:
      f = access b ∷ʳ i

      -- the b₁ and b₂ are apart, because they are both in the basis:
      b₁#b₂ : access b₁ # access b₂
      b₁#b₂ = ∇-sym  {R = _#_} #-sym (AllPairs⇒∀≢ basis-distinct (Element.contained b₁) (Element.contained b₂) b₁≢b₂)
      -- the witness:
      z , z⊢b₁#b₂ = b₁#b₂
      -- because of (weak) cotransitivity of #, the state f is undefined
      -- for input z:
      f+z∉dom : Is-nothing (observe (f ++ List⁺.toList z))
      f+z∉dom = ¬Is-just (λ has-output →
        case (#-weakly-cotrans -- {u = f} {v = access b₁} {w = access b₂}
                               {z = List⁺.toList z} z⊢b₁#b₂ has-output) of λ
        { (inj₁ z⊢f#b₁) → ∼-to-¬# f∼b₁ (z , z⊢f#b₁)
        ; (inj₂ z⊢f#b₂) → ∼-to-¬# f∼b₂ (z , z⊢f#b₂)
        })

      -- the same statement as above, but as a non-empty list:
      f+z : List⁺ I
      f+z = f List⁺.++⁺ z
      f+z∉dom' : Is-nothing (observe (List⁺.toList f+z))
      f+z∉dom' = subst (λ - → Is-nothing (observe -)) (sym (toList-++⁺ _ _)) f+z∉dom

      open LearnQuery*-do
    in
    do
    o <- runOutputQuery f+z
    return $ add-observation f+z o f+z∉dom'

  construct-hypothesis : (∀ b i → Identifiable b i)
                       → BasisComplete
                       → (∀ b i → ≤1-Basis b i)
                       → HypothesisOnBasis
  construct-hypothesis all-identifiable basis-complete frontier-unique =
    record
    { mealy-machine = record
      { q₀ = [] ∈⊣ []∈basis
      ; δ = δ
      ; out = out
      }
    ; access-basis = access-basis
    }
    where
      δ : Basis → I → Basis
      δ b i = proj₁ (all-identifiable b i)

      out : Basis → I → O
      out b i = from-Is-just (basis-complete b i)

      access-basis : ∀ (b : Basis) (i : I)
                     → (access b ∷ʳ i) ∈ basis
                     → access (δ b i) ≡ access b ∷ʳ i
      access-basis b i bi∈basis =
        let
          -- This is the basis state we expect δ to return:
          b∷i : Basis
          b∷i = _ ∈⊣ bi∈basis
          b∷i∼δb,i : (access b ∷ʳ i) ∼ access (δ b i)
          b∷i∼δb,i = proj₂ (all-identifiable b i)
        in
        sym (frontier-unique b i b∷i (δ b i) ∼-refl b∷i∼δb,i)

data Guard : {a b c : Level} (A : Set a) (B : Set b) (C : Set c) → Setω where
  add-guard : ∀ {d ¬d a b c : Level} {A : Set a} {B : Set b} {C : Set c} {D : Set d} {¬D : Set ¬d}
              → (D ⊎ ¬D) → (D → C) → Guard A B C → Guard (¬D → A) B C
  final-guard : ∀ {b c : Level} {B : Set b} {C : Set c} → B → Guard C B C

syntax add-guard dec-A (λ x → on-A) remaining = x via dec-A ⇒ on-A ▯ remaining
syntax final-guard catchall = otherwise ⇒ catchall end-guard
--
eval-guard : {a b c : Level} {A : Set a} {B : Set b} {C : Set c} → Guard A B C → (B → A) → C
eval-guard (final-guard x) b2a = b2a x
eval-guard (add-guard (inj₁ d) on-D g) _ = on-D d
eval-guard (add-guard (inj₂ ¬d) _ g) b2a = eval-guard g (λ b → b2a b ¬d)

begin-guard : {b c : Level} {B : Set b} {C : Set c} → Guard B B C → C
begin-guard g = eval-guard g id

syntax begin-guard g = do-guard ▯ g

-- guard : {a ¬a c p : Level} {A : Set a} {¬A : Set ¬a} {P : Set p} {C : Set c} → (A ⊎ ¬A) → (A → C) → (¬A × P → C) → P → C
-- guard (inj₁ case1) on1 on2 p = on1 case1
-- guard (inj₂ case2) on1 on2 p = on2 (case2 , p)
--
-- syntax guard dec-A (λ x → on-A) remaining = x via dec-A ⇒ on-A ▯ remaining
--
-- end-guard : {p c : Level} {P : Set p} {C : Set c} → (P → C) → P → C
-- end-guard f p = f p
--
-- syntax end-guard (λ x → catchall) = x finally ⇒ catchall


L#-coalgebra : L#-State → LearnQuery* L#-State 5
L#-coalgebra st =
  let
    open L#-State st
    open L#-steps st
  in
  do-guard
  ▯ (b , i , b∷i-isolated) via dec²-SomeIsolatedState ⇒
    return $ extend-basis b i b∷i-isolated
    -- return $ extend-basis b i b∷i-isolated
  ▯ (b , i , b∷i↑) via dec²-LackingFrontier ⇒
    LearnQuery-lift-fixed $ extend-frontier (b , i , b∷i↑)
  ▯ (b , i , ambig) via dec²-AmbiguousFrontier ⇒
    LearnQuery-lift-fixed $ deambiguate-frontier b i ambig
  ▯ otherwise ⇒ (λ no-isol basis-complete no-ambig →
    -- construct hypothesis here and then do counter-example processing
    let
      hyp = construct-hypothesis no-isol basis-complete no-ambig
      module hyp = HypothesisOnBasis hyp
      open LearnQuery*-do
    in
    do
    -- TODO: counter example milking
    (w , o) ← runEquivQuery hyp.to-Mealy-Fin hyp.to-Mealy-Fin
    -- we can assert that o differs from what the hypothesis outputs:
    hyp⟦w⟧≢o ← lq-assert-dec (¬? (hyp.⟦ w ⟧+ ≟o o))
    {!!}
    )
  end-guard


init-L# : L#-State
init-L# = record
  { all-observations = []
  ; basis = [] ∷ []
  ; prefix-closed = ((λ { [] Prefix.[] → here refl }) ∷ [])
  ; basis-distinct = [] ∷ []
  ; []∈basis = here refl
  }

-- L#-coalgebra : L#-State → LearnQuery L#-State
-- L#-coalgebra st = {!!}
