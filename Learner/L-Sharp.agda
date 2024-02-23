{-# OPTIONS --safe  #-}

open import Level
open import Data.Empty
open import Data.Unit
open import Data.Nat
open import Data.Maybe hiding (_>>=_)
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
open import Data.List.Relation.Unary.All.Properties as List
open import Data.List.Relation.Unary.Any as List
import Relation.Unary as Unary
import Relation.Binary as Binary
open import Relation.Nullary.Decidable.Core

open import Auxiliary-Definitions

module Learner.L-Sharp {ℓ : Level} (I O : Set ℓ)
                       (_≟_ : DecidableEquality I)
                       (_≟o_ : DecidableEquality O)
                       (list-I : List I)
                       (list-I-complete : ∀ i → i ∈ list-I) where

open import Mealy I O
open import Learning-Types (List⁺ I) O Mealy-Machine Mealy-Machine Mealy-Machine.⟦_⟧+

ObsTree : Set ℓ
ObsTree = List I ⇀ O

_≟l_ : DecidableEquality (List I)
_≟l_ = ≡-dec _≟_

add-observation : List I → O → ObsTree → ObsTree
add-observation i o tree = λ x →
    case (i ≟l x) of λ
    { (yes _) → just o
    ; (no _) → tree x
    }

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

  #-sym : ∀ {v} {w} → v # w → w # v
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

  #-dec : ∀ {l} → HasFiniteDomain f l → Binary.Decidable _#_
  #-dec {l} dom v w = map′ #g⇒# #⇒#g (finite-domain-∃-dec f (decide-guarded-part v w) dom)

  ∼-dec : ∀ {l} → HasFiniteDomain f l → Binary.Decidable _∼_
  ∼-dec {l} dom v w = map′ ¬#-to-∼ ∼-to-¬# (¬? (#-dec {l} dom v w))

  #-dec² : ∀ {l} → HasFiniteDomain f l → ∀ v w → (v # w) ⊎ (v ∼ w)
  #-dec² {l} dom v w with (#-dec {l} dom v w)
  ... | (yes witness) = inj₁ witness
  ... | (no bc) = inj₂ (¬#-to-∼ bc)

module Observation-List (all-observations : List (List I × O)) where
  observe : List I ⇀ O
  observe w with find-entry all-observations w
  ... | yes (o , _) = just o
  ... | no _ = nothing

  observe-domain : HasFiniteDomain observe (L.map proj₁ all-observations)
  observe-domain w just-w with find-entry all-observations w
  observe-domain w just-w | (yes (o , elem)) = ∈-map⁺ proj₁ elem
  observe-domain w () | (no _)

  module Basis (basis : List (List I)) where
    open Observation-Cache observe public
    Basis : Set ℓ
    Basis = Element basis

    access : Basis → List I
    access (b ∈') = b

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
    Identifiable b i = ∃[ b' ] ¬ ((access b L.∷ʳ i) # access b')

    -- Either all frontier states are identifiable or
    -- there is some isolated frontier state:
    dec²-SomeIsolatedState : (∀ b i → Identifiable b i)
                             ⊎ (∃[ b ] ∃[ i ] IsIsolated b i)
    dec²-SomeIsolatedState =
      let open dec²M in do
      b ← dec²-Element
      i ← dec²-finite list-I-complete
      Data.Sum.swap
      b' ← dec²-Element
      dec² (#-dec observe-domain (access b ∷ʳ i) (access b'))

    record HypothesisOnBasis : Set ℓ where
      -- In the paper, it is called 'hypothesis containing the basis'.
      field
        mealy-machine : Mealy-Machine-on Basis
      open Mealy-Machine-on mealy-machine public

      field
        -- Such a hypothesis is a Mealy machine such that:
        access-basis : ∀ (b : Basis) → δ₀* (access b) ≡ b
        -- We can also phrase this condition in a more local fasion:
        -- The initial state must be [] and
        -- δ-basis : ∀ (b : Basis) (i : I)
        --              → (access b ∷ʳ i) ∈ basis
        --              → access (δ b i) ≡ access b ∷ʳ i

    -- The basis is complete, if we know the output of every basis state for every input
    BasisComplete : Set ℓ
    BasisComplete = ∀ (b : Basis) (i : I) → Is-just (observe (access b L.∷ʳ i))
    ¬BasisComplete = ∃[ b ] ∃[ i ] Is-nothing (observe (access b L.∷ʳ i))

    -- a direct decision procedure:
    dec²-BasisComplete : BasisComplete ⊎ ¬BasisComplete
    dec²-BasisComplete =
      let open dec²M in do
      b ← dec²-Element
      i ← dec²-finite list-I-complete
      dec²-Maybe (observe (access b L.∷ʳ i))


    AmbiguousFrontier : Basis → I → Set ℓ
    AmbiguousFrontier b i =
       ∃[ b₁ ] ∃[ b₂ ] -- and two basis states
       (access b ∷ʳ i) ∼ access b₁ -- which are both compatible to b++i
       × (access b ∷ʳ i) ∼ access b₂
       × (access b₁ ≢ access b₂) -- but which are distinct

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
      →-dec² $ ∼-dec observe-domain (access b ∷ʳ i) (access b₁)
      →-dec² $ ∼-dec observe-domain (access b ∷ʳ i) (access b₂)
      dec² $ access b₁ ≟l access b₂


record L#-State : Set ℓ where
  field
    all-observations : List (List I × O)
    basis : List (List I)

  open Observation-List all-observations public
  open Observation-Cache observe hiding (#-dec) public

  #-dec : Binary.Decidable _#_
  #-dec = Observation-Cache.#-dec observe observe-domain


  -- isolated : Set ℓ
  -- isolated =
  --   let open SetM in do
  --   -- there is an isolated frontier state if there is a basis state
  --   b <- flip Any basis
  --   -- and an input
  --   i <- flip Any list-I
  --   -- such that b ∷ʳ i is apart from all basis states b'
  --   b' <- flip All basis
  --   ((b L.∷ʳ i) #' b')

  field
    prefix-closed : All (λ w → ∀ v → Prefix _≡_ v w → v ∈ basis) basis
    basis-distinct : All (λ w → All (λ v → v ≡ w ⊎ v # w) basis) basis



module L#-dec (st : L#-State) where
  open L#-State st

  _#'_ : List I → List I → Set ℓ
  v #' w =
    let open SetM in do
    (vz , o) <- flip Any all-observations
    (wz , o') <- flip Any all-observations
    o ≢ o' × (Σ[ z ∈ List⁺ I ]((v ++ List⁺.toList z ≡ vz) × (w ++ List⁺.toList z ≡ wz)))

  -- #⇒#' : _#_ ⇒ _#'_
  -- #⇒#' {v} {w} (z , prop) = {!!}

  -- #'⇒# : _#'_ ⇒ _#_
  -- #'⇒# {v} {w} (here {vz , o} (here {wz , o'} (o≢o' , (z , (eq-vz , eq-wz) )))) =
  --   subst _ (sym eq-vz)
  --     (subst _ (sym eq-wz) (z , {!!}))
  --   -- subst _ (eq-vz) (z , {!!})
  -- #'⇒# {v} {w} (here (there px)) = {!!}
  -- #'⇒# {v} {w} (there z) = {!!}

  -- #⇒#' : _#_ ⇒ _#'_
  -- #⇒#' {v} {w} (z , prop) = {!List.any? (check-entry-dec w)!}

  -- #'-dec : Binary.Decidable _#'_
  -- #'-dec v w = flip any? all-observations (λ { (vz , o) →
  --              flip any? all-observations (λ { (wz , o') →
  --              ¬? (o ≟o o') ×-dec common-suffix-dec v w vz wz
  --              }) })
  -- is-isolated : List I → I → Set ℓ
  -- is-isolated b i = All (λ b' → (b L.∷ʳ i) #' b') basis

  -- is-isolated-dec : Binary.Decidable is-isolated
  -- is-isolated-dec b i = flip all? basis (#'-dec (b L.∷ʳ i))

  -- -- spelled out explicitly:
  -- isolated' : Set ℓ
  -- isolated' = flip Any basis (λ b →
  --            flip Any list-I (λ i →
  --              is-isolated b i
  --            ))
  -- isolated-same : isolated ≡ isolated'
  -- isolated-same = refl

init-L# : L#-State
init-L# = record
  { all-observations = []
  ; basis = [] ∷ []
  ; prefix-closed = (λ {[] Prefix.[] → here refl } ) ∷ []
  ; basis-distinct = ((inj₁ refl) ∷ []) ∷ []
  }

-- L#-coalgebra : L#-State → LearnQuery L#-State
-- L#-coalgebra st = {!!}
