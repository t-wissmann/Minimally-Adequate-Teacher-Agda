{-# OPTIONS --safe  #-}

open import Level
open import Data.Empty
open import Data.Unit
open import Data.Nat
open import Data.Maybe hiding (_>>=_)
import Data.Maybe as Maybe
import Data.Maybe.Properties as Maybe
import Data.Maybe.Relation.Unary.Any as Maybe-Any
open import Data.Sum
open import Data.List
import Data.List as List
open import Data.List.Properties as List
open import Data.List.NonEmpty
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
  _ε⊢_#_ : List I → List I → List I → Set ℓ
  z ε⊢ v # w =
      ∃[ o₁ ] ∃[ o₂ ]
      (f (v ++ z) ≡ just o₁)
      × (f (w ++ z) ≡ just o₂)
      × (o₁ ≢ o₂)

  _⊢_#_ : List⁺ I → List I → List I → Set ℓ
  z ⊢ v # w = (List⁺.toList z) ε⊢ v # w

  _#_ : List I → List I → Set ℓ
  v # w = ∃[ z ](z ⊢ v # w)


  #-sym : ∀ {v} {w} → v # w → w # v
  #-sym {v} {w} (z , o₁ , o₂ , fo₁ , fo₂ , neq) = z , o₂ , o₁ , fo₂ , fo₁ , λ x → neq (sym x)

  decide-for-z-o₁ : ∀ z o₁ w → Dec (∃[ o₂ ] (f (w ++ z) ≡ just o₂) × (o₁ ≢ o₂))
  decide-for-z-o₁ z o₁ w with (f (w ++ z))
  ... | nothing = no (λ ())
  ... | just o₂ with (o₁ ≟o o₂)
  ...           | (yes eq) = no λ { (o₂' , fo₂' , neq)  → neq (trans eq (Maybe.just-injective fo₂')) }
  ...           | (no neq) = yes (o₂ , refl , neq)

  -- a 'guarded' version:
  _#g_ : List I → List I → Set ℓ
  v #g w = ∃[ u ] (Is-just (f u)) × ∃[ z ] (v ++ List⁺.toList z ≡ u) × (z ⊢ v # w)

  #g⇒# : ∀ {v} {w} → v #g w → v # w
  #g⇒# {v} {w} (u , _ , z , _ , z⊢v#w) = z , z⊢v#w

  #⇒#g : ∀ {v} {w} → v # w → v #g w
  #⇒#g {v} {w} (z , o₁ , o₂ , fo₁ , fo₂ , o₁≢o₂) = (v ++ List⁺.toList z) , ret-just-⇒-is-just fo₁ , z , (refl , (o₁ , o₂ , fo₁ , fo₂ , o₁≢o₂))

  ⊢#-dec : ∀ z v w → Dec (z ⊢ v # w)
  ⊢#-dec z v w with f (v ++ List⁺.toList z) in fv | f (w ++ List⁺.toList z) in fw
  ... | nothing | _ = no λ { () }
  ... | _ | nothing = no λ { () }
  ... | just o₁ | just o₂ with (o₁ ≟o o₂)
  ...               | yes eq = no λ { (o1' , o2' , refl , refl , neq) → neq eq }
  ...               | no neq = yes (o₁ , o₂ , (refl , (refl , neq)))

  decide-guarded-part : ∀ u v w → Dec (∃[ z ] (v ++ List⁺.toList z ≡ u) × (z ⊢ v # w))
  decide-guarded-part u v w with (proper-prefix? _≟_ v u)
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

module Observation-Search where
  open Observation-Cache renaming (_#_ to _⊧_#_; _⊢_#_ to _/_⊢_#_)
  open Order⇀

  _∖_ : ((List I) ⇀ O) → List I → (List I) ⇀ O
  _∖_ f u x with (u ≟l x)
  ... | yes _ = nothing
  ... | no _ = f x

  simpl-∖-≢ : ∀ {f} {u} {x} → (u ≢ x) → (f ∖ u) x ≡ f x
  simpl-∖-≢ {f} {u} {x} u≢x with (u ≟l x)
  ... | yes eq = ⊥-elim (u≢x eq)
  ... | no _ = refl

  ∖-implies-⊑ : ∀ f u → (f ∖ u) ⊑ f
  ∖-implies-⊑ f u x just-fx with (u ≟l x)
  ∖-implies-⊑ f u x () | yes _
  ∖-implies-⊑ f u x xx | no u≢x = refl

  -- tmp1 : ∀ f v w u l
  --       → HasFiniteDomain f (u ∷ l)
  --       → f ⊧ v # w
  --       → ((f ∖ u) ⊧ v # w)
  --         ⊎ ∃[ z ](
  --             (f / z ⊢ v # w)
  --             × ((v ++ List⁺.toList z ≡ u)
  --               ⊎(w ++ List⁺.toList z ≡ u)))
  -- tmp1 f v w u l dom-ul (z , o₁ , o₂ , fo₁ , fo₂ , o₁≢o₂) =
  --   case ((v ++ List⁺.toList z) ≟l u) of λ
  --   { (yes eq) →
  --       case (decide-for-z-o₁ f (List⁺.toList z) o₁ w) of λ
  --       { (yes (o₂' , fo₂' , o₁≢o₂')) → {!!}
  --       ; (no _) → {!!}
  --       }
  --   ; (no neq) → {!!}
  --   }


  -- #-monotone : ∀ {f} {g} {v} {w} → f ⊑ g → (f ⊧ v # w) → (g ⊧ v # w)
  -- #-monotone {f} {g} f⊑g (z , o₁ , o₂ , f↦o₁ , f↦o₂ , o₁≢o₂) =
  --   z , o₁ , o₂ , ⊑-elim f⊑g f↦o₁ , ⊑-elim f⊑g f↦o₂ , o₁≢o₂

  -- dom-∷-∖ : ∀ {f} {u} {l} → HasFiniteDomain f (u ∷ l) → HasFiniteDomain (f ∖ u) l
  -- dom-∷-∖ {f} {u} {l} f-dom x f∖u-just with (u ≟l x)
  -- dom-∷-∖ {f} {u} {l} f-dom x () | yes _
  -- dom-∷-∖ {f} {u} {l} f-dom x f∖u-just | no u≢x with (f-dom x f∖u-just)
  -- ... | there x∈l = x∈l
  -- ... | here x≡u rewrite x≡u = ⊥-elim (u≢x refl)

  -- #-dec-head' : ∀ f v w l z o₁
  --              → HasFiniteDomain f ((v ++ List⁺.toList z) ∷ l)
  --              → f (v ++ List⁺.toList z) ≡ just o₁
  --              → ¬ ((f ∖ (v ++ List⁺.toList z)) ⊧ v # w)
  --              → Dec (f ⊧ v # w)
  -- #-dec-head' f v w l z o₁ dom-f-⊆-ul f↦o₁ ¬rec with decide-for-z-o₁ f (List⁺.toList z) o₁ w
  -- ... | yes (o₂ , fo₂ , neq) = yes (z , o₁ , o₂ , f↦o₁ , fo₂ , neq)
  -- ... | no bc = no (λ { (z' , o₁' , o₂ , fo₁' , fo₂ , o₁'≢o₂) →
  --     let
  --       u = v ++ List⁺.toList z
  --       v++z' = v ++ List⁺.toList z'
  --       w++z' = w ++ List⁺.toList z'
  --       neq1 : u ≢ v++z'
  --       neq1 eq =
  --         let
  --           z≡z' = ++-cancelˡ v _ _ eq
  --           o₁≡o₁' : o₁ ≡ o₁'
  --           o₁≡o₁' = Maybe.just-injective (begin
  --             just o₁ ≡˘⟨ f↦o₁ ⟩
  --             f (v ++ _) ≡⟨ cong (λ - → f (v ++ -)) z≡z' ⟩
  --             f (v ++ List⁺.toList z') ≡⟨ fo₁' ⟩
  --             just o₁'
  --             ∎)
  --         in
  --         bc (o₂ , subst (λ - → f (w ++ -) ≡ just o₂) (sym z≡z') fo₂ , (λ o₁≡o₂ → o₁'≢o₂ (trans (sym o₁≡o₁') o₁≡o₂)))
  --       neq2 : u ≢ w++z'
  --       neq2 eq =
  --         {!!}
  --       f∖u-vz' : (f ∖ u) v++z' ≡ f v++z'
  --       f∖u-vz' = simpl-∖-≢ neq1
  --       f∖u-wz' : (f ∖ u) w++z' ≡ f w++z'
  --       f∖u-wz' = simpl-∖-≢ neq2
  --     in
  --     ¬rec (z' , o₁' , o₂
  --          , subst (λ - → - ≡ just o₁') (sym f∖u-vz') fo₁'
  --          , subst (λ - → - ≡ just o₂) (sym f∖u-wz') fo₂
  --          , o₁'≢o₂)
  --   })
  --   where
  --     open ≡-Reasoning

  -- #-dec-head : ∀ f u v w l z o₁
  --              → HasFiniteDomain f (u ∷ l)
  --              → f u ≡ just o₁
  --              → (v ++ List⁺.toList z) ≡ u
  --              → ¬ ((f ∖ u) ⊧ v # w)
  --              → Dec (f ⊧ v # w)
  -- #-dec-head f u v w l z o₁ dom-f-⊆-ul f↦o₁ v++z≡u ¬rec rewrite (sym v++z≡u) =
  --   #-dec-head' f v w l z o₁ dom-f-⊆-ul f↦o₁ ¬rec

  -- #-dec : ∀ f → ∀ l → HasFiniteDomain f l → Binary.Decidable (_⊧_#_ f)
  -- #-dec f [] dom-f-empty v w = no (λ { (z , o₁ , o₂ , f↦o₁ , f↦o₂ , o₁≢o₂) →
  --   case (dom-f-empty _ (ret-just-⇒-is-just f↦o₁)) of (λ ())
  --   })
  -- #-dec f (u ∷ l) dom-f-⊆-ul v w with (f u) in fu≡?
  -- ... | nothing = #-dec f l dom-f-⊆-l v w
  --     where
  --       dom-f-⊆-l : HasFiniteDomain f l
  --       dom-f-⊆-l = omit-nothing-from-domain f dom-f-⊆-ul fu≡?
  -- ... | just o₁ with (proper-prefix? _≟_ v u) | (proper-prefix? _≟_ w u) | #-dec (f ∖ u) l (dom-∷-∖ dom-f-⊆-ul) v w
  -- ...   | _ | _ | yes v#w =
  --           yes (#-monotone (∖-implies-⊑ f u) v#w)
  -- ...   | yes (z , v++z≡u) | _ | no not-f∖u =
  --             #-dec-head f u v w l z o₁ dom-f-⊆-ul fu≡? v++z≡u not-f∖u
  -- ...   | _ | yes (z , w++z≡u) | no not-f∖u =
  --             map′ (#-sym f) (#-sym f)
  --             (#-dec-head f u w v l z o₁ dom-f-⊆-ul fu≡? w++z≡u λ w#v → not-f∖u (#-sym (f ∖ u) w#v))
  --         -- (#-dec-head f w v l z o₁ dom-f-⊆-ul w++z≡u λ w#v → not-f∖u (#-sym (f ∖ u) w#v))
  --         -- rewrite (sym v++z≡u) =
  --         -- case (decide-for-z-o₁ f (List⁺.toList z) o₁ w) of λ
  --         -- { (yes (o₂ , fo₂ , neq)) → yes (z , o₁ , o₂ , fu≡? , fo₂ , neq)
  --         -- ; (no bc) → {!!}
  --         -- }
  -- ...   | no v-not-pref-of-u | no w-not-pref-of-u | no l⊧v#w =
  --           no (λ (z , o₁ , o₂ , f↦o₁ , f↦o₂ , o₁≢o₂) →
  --               case ((v ++ List⁺.toList z) ≟l u , (w ++ List⁺.toList z) ≟l u) of λ
  --               { (yes vz≡u , _) → v-not-pref-of-u (z , vz≡u)
  --               ; (_ , yes wz≡u) → w-not-pref-of-u (z , wz≡u)
  --               ; (no vz≢u , no wz≢u) →
  --                 let
  --                   eq1 : (f ∖ u) (v ++ List⁺.toList z) ≡ just o₁
  --                   eq1 = trans (simpl-∖-≢ (≢-sym vz≢u)) f↦o₁
  --                   eq2 : (f ∖ u) (w ++ List⁺.toList z) ≡ just o₂
  --                   eq2 = trans (simpl-∖-≢ (≢-sym wz≢u)) f↦o₂
  --                 in
  --                 l⊧v#w (z , o₁ , o₂ , eq1 , eq2 , o₁≢o₂)
  --               }
  --             )
  --   -- case (#-f'-dec v w) of λ
  --   -- { (yes (z , bc)) → {!!}
  --   -- ; (no bc) → {!!}
  --   -- }
  --   where
  --     #-f'-dec : Binary.Decidable (_⊧_#_ (f ∖ u))
  --     #-f'-dec = #-dec (f ∖ u) l (dom-∷-∖ dom-f-⊆-ul)

record L#-State : Set ℓ where
  field
    all-observations : List (List I × O)
    base : List (List I)

  observe : List I → Maybe O
  observe w = case (find-entry all-observations w) of λ
    { (yes (o , _)) → just o
    ; (no _) → nothing
    }

  -- apartness relation in the observation tree. It is crucial
  -- that the witness is non-empty.
  _⊢_#_ : List⁺ I → List I → List I → Set ℓ
  z ⊢ v # w =
      ∃[ o₁ ] ∃[ o₂ ]
      ((v ++ List⁺.toList z) , o₁) ∈ all-observations
      × ((w ++ List⁺.toList z) , o₂) ∈ all-observations
      × o₁ ≢ o₂

  _#_ : List I → List I → Set ℓ
  v # w = ∃[ z ](z ⊢ v # w)

  field
    prefix-closed : All (λ w → ∀ v → Prefix _≡_ v w → v ∈ base) base
    base-distinct : All (λ w → All (λ v → v ≡ w ⊎ v # w) base) base


module SetM where
  _>>=_ : ∀ {a b c : Level} {A : Set c} → ((A → Set a) → Set b) → (A → Set a) → Set b
  _>>=_ f x = f x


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
  -- is-isolated b i = All (λ b' → (b L.∷ʳ i) #' b') base

  -- is-isolated-dec : Binary.Decidable is-isolated
  -- is-isolated-dec b i = flip all? base (#'-dec (b L.∷ʳ i))

  isolated : Set ℓ
  isolated =
    let open SetM in do
    -- there is an isolated frontier state if there is a basis state
    b <- flip Any base
    -- and an input
    i <- flip Any list-I
    -- such that b ∷ʳ i is apart from all basis states b'
    b' <- flip All base
    ((b L.∷ʳ i) #' b')

  -- -- spelled out explicitly:
  -- isolated' : Set ℓ
  -- isolated' = flip Any base (λ b →
  --            flip Any list-I (λ i →
  --              is-isolated b i
  --            ))
  -- isolated-same : isolated ≡ isolated'
  -- isolated-same = refl

init-L# : L#-State
init-L# = record
  { all-observations = []
  ; base = [] ∷ []
  ; prefix-closed = (λ {[] Prefix.[] → here refl } ) ∷ []
  ; base-distinct = ((inj₁ refl) ∷ []) ∷ []
  }

-- L#-coalgebra : L#-State → LearnQuery L#-State
-- L#-coalgebra st = {!!}
