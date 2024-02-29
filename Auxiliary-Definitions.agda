{-# OPTIONS --safe  #-}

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
open import Agda.Builtin.Equality
open import Data.Nat using (ℕ)
open import Data.List.Membership.Propositional
open import Data.List.Membership.Propositional.Properties
-- open import Data.List.Membership.Setoid.Properties
-- open import Data.List.Relation.Unary.Any.Properties as Any
open import Data.List.Relation.Unary.Any hiding (map)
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

module Auxiliary-Definitions where


infix -6 _↔_
_↔_ : ∀ {a} {b} (A : Set a) (B : Set b) → Set (a ⊔ b)
_↔_ A B = (A → B) × (B → A)

infix -5 _⇀_
-- Shorter notation for partial maps: X → Maybe Y
_⇀_ : {a b : Level} → Set a → Set b → Set (a ⊔ b)
_⇀_ X Y = X → Maybe Y


Injective : ∀ {a} {b} {A : Set a} {B : Set b} (f : A → B) → Set _
Injective f = ∀ {x} {y} → f x ≡ f y → x ≡ y

-- a bit like fold of Relation.Binary.Construction.Closure.Symmetric
∇-sym : ∀ {a} {r} {A : Set a} {R : A → A → Set r} → Symmetric R → ∀ {x} {y} → R x y ⊎ R y x → R x y
∇-sym _ (inj₁ Rxy) = Rxy
∇-sym sym (inj₂ Ryx) = sym Ryx

module SetM where
  _>>=_ : ∀ {a b c : Level} {A : Set c} → ((A → Set a) → Set b) → (A → Set a) → Set b
  _>>=_ f x = f x

Is-just-dec : ∀ {a} {A : Set a} {m : Maybe A} → Dec (Is-just m)
Is-just-dec {m = Maybe.just x} = yes (Maybe-Any.just tt)
Is-just-dec {m = nothing} = no (λ ())

dec²-Maybe : ∀ {a} {A : Set a} (m : Maybe A) → Is-just m ⊎ Is-nothing m
dec²-Maybe (Maybe.just x) = inj₁ (Maybe-Any.just tt)
dec²-Maybe nothing = inj₂ Maybe-All.nothing

¬Is-just : ∀ {a} {A : Set a} {m : Maybe A} → ¬ (Is-just m) → Is-nothing m
¬Is-just {m = Maybe.just x} ¬is-just = ⊥-elim (¬is-just (Maybe-Any.just tt))
¬Is-just {m = nothing} _ = Maybe-All.nothing

Is-just¬nothing : ∀ {a} {A : Set a} {m : Maybe A} → (Is-just m) → ¬ Is-nothing m
Is-just¬nothing {m = Maybe.just x} j (Maybe-All.just ())

is-just-⇒-ret-just : ∀ {a} {A : Set a} {j : Maybe A} → Is-just j → ∃[ x ] j ≡ Maybe.just x
is-just-⇒-ret-just {a} {A} {Maybe.just x} (Maybe-Any.just tt) = x , refl

ret-just-⇒-is-just : ∀ {a} {A : Set a} {x : A} {j : Maybe A} → j ≡ Maybe.just x → Is-just j
ret-just-⇒-is-just {a} {A} {j} eq rewrite eq = Maybe-Any.just tt


record Element {a} {A : Set a} (l : List A) : Set a where
  -- The type compromised by the elements of a given list.
  constructor _∈⊣_ -- the first argument is for the 'l'
  field
    val : A
    contained : val ∈ l

pattern _∈' val = val ∈⊣ _

Element-∷ : ∀ {a} {A : Set a} {l : List A} {x} → Element l → Element (x ∷ l)
Element-∷ (e ∈⊣ w) = e ∈⊣ there w


¬¬-dec : ∀ {p} {P : Set p} → Dec P → ¬ ¬ P → P
¬¬-dec (yes w) _ = w
¬¬-dec (no w) ¬¬P = ⊥-elim (¬¬P w)

-- richer decision combinators:
dec² : ∀ {p} {P : Set p} → Dec P → P ⊎ ¬ P
dec² (yes p) = inj₁ p
dec² (no ¬p) = inj₂ ¬p

→-dec² : ∀ {a} {b} {A : Set a} {B nB : Set b} → Dec A → (B ⊎ nB) → (A → B) ⊎ (A × nB)
→-dec² (no ¬a) _ = inj₁ (λ a → ⊥-elim (¬a a))
→-dec² _ (inj₁ b) = inj₁ (λ _ → b)
→-dec² (yes a) (inj₂ ¬b) = inj₂ (a , ¬b)

module dec²M where
  -- do-notation for decision procedures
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

module _ {a b} {A : Set a} {B : Set b} where

  data Is-inj₁ : A ⊎ B → Set (a ⊔ b) where
    inj₁ : ∀ x → Is-inj₁ (inj₁ x)

  data Is-inj₂ {a b} {A : Set a} {B : Set b} : A ⊎ B → Set (a ⊔ b) where
    inj₂ : ∀ x → Is-inj₂ (inj₂ x)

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


module _ {a p : Level} {A : Set a} {P : A → Set p} where
  list-Any⇒∃ : {l : List A} → Any P l → ∃[ x ] (x ∈ l × P x)
  list-Any⇒∃ (here {x} px) = x , ((here refl) , px)
  list-Any⇒∃ (there later) with (x , x∈l , px ) ← list-Any⇒∃ later = x , there x∈l , px

  list-∃⇒Any : {l : List A} → ∃[ x ] (x ∈ l × P x) → Any P l
  list-∃⇒Any (x , here refl , px) = here px
  list-∃⇒Any (x , there el , px) = there (list-∃⇒Any (x , el , px))

  list-All⇒∀ : {l : List A} → All P l → ∀ e → e ∈ l → P e
  list-All⇒∀ (px ∷ _) e (here e-hd) rewrite e-hd = px
  list-All⇒∀ (_ ∷ all-p-l) e (there e∈l) = list-All⇒∀ all-p-l e e∈l

  list-∀⇒All : {l : List A} → (∀ e → e ∈ l → P e) → All P l
  list-∀⇒All {l = []} prop = []
  list-∀⇒All {l = x ∷ l} prop = (prop x (here refl)) ∷ (list-∀⇒All {l = l} λ e e∈l → prop e (there e∈l))

  ∀Element⇒All : {l : List A} → (∀ ((e ∈'): Element l) → P e) → All P l
  ∀Element⇒All all-P = list-∀⇒All (λ e e∈l → all-P (e ∈⊣ e∈l))
  All⇒∀Element : {l : List A} → All P l → (∀ ((e ∈') : Element l) → P e)
  All⇒∀Element all-P (e ∈⊣ elem) = list-All⇒∀ all-P e elem

  ∃Element⇒Any : {l : List A} → (Σ[ e ∈ Element l ] P (Element.val e)) → Any P l
  ∃Element⇒Any ((x ∈⊣ y) , z) = list-∃⇒Any (x , y , z)

  Any⇒∃Element : {l : List A} → Any P l → (Σ[ e ∈ Element l ] P (Element.val e))
  Any⇒∃Element anyPl with (x , y , z) ← list-Any⇒∃ anyPl = (x ∈⊣ y) , z

module _ {a r : Level} {A : Set a} {R : A → A → Set r} where
  AllPairs⇒∀≢ : {l : List A} → AllPairs.AllPairs R l → ∀ {x} {y} → x ∈ l → y ∈ l → x ≢ y → R x y ⊎ R y x
  AllPairs⇒∀≢ {[]} AllPairs.[] () ()
  AllPairs⇒∀≢ {(_ ∷ _)} (x AllPairs.∷ allp) (here refl) (here refl) neq = ⊥-elim (neq refl)
  AllPairs⇒∀≢ {(_ ∷ l)} (Rx AllPairs.∷ allp) (here refl) (there y∈l) _ = inj₁ (list-All⇒∀ Rx _ y∈l)
  AllPairs⇒∀≢ {(_ ∷ l)} (Ry AllPairs.∷ allp) (there x∈l) (here refl) _ = inj₂ (list-All⇒∀ Ry _ x∈l)
  AllPairs⇒∀≢ {(_ ∷ _)} (_ AllPairs.∷ allp) (there x∈l) (there y∈l) neq = AllPairs⇒∀≢ allp x∈l y∈l neq


-- If all elements of the list l are distinct, then the containment-proofs are unique, and so e1 e2 : Element l
-- are identical iff their val fields are identical:
val-injective : ∀ {a} {A : Set a} {l : List A} → AllPairs.AllPairs _≢_ l → Injective (Element.val {l = l})
val-injective {l = .(v ∷ _)} _ {v ∈⊣ here refl} {w ∈⊣ here refl} refl = refl
val-injective {l = .(v ∷ _)} (v≢tail AllPairs.∷ _) {v ∈⊣ here refl} {w ∈⊣ there d} v≡w = ⊥-elim (list-All⇒∀ v≢tail w d v≡w)
val-injective {l = .(_ ∷ _)} (w≢tail AllPairs.∷ _) {v ∈⊣ there c} {w ∈⊣ here refl} v≡w = ⊥-elim (list-All⇒∀ w≢tail v c (sym v≡w))
val-injective {l = .(_ ∷ _)} (_ AllPairs.∷ tail-distinct) {v ∈⊣ there c} {w ∈⊣ there d} v≡w
  with (val-injective tail-distinct {v ∈⊣ c} {w ∈⊣ d} v≡w)
... | refl = refl

module _ {a p : Level} {A : Set a} {l : List A} {P : Element l → Set p} where
  ∃Element-assocr : ∃[ e ] P e → ∃[ x ] (∃[ w ] P (x ∈⊣ w))
  ∃Element-assocr ((x ∈⊣ w) , p) = x , w , p
  ∃Element-assocl : ∃[ x ] (∃[ w ] P (x ∈⊣ w)) → ∃[ e ] P e
  ∃Element-assocl (x , w , p) = ((x ∈⊣ w) , p)

module _ {a : Level} {A : Set a} where
  list-elements : ∀ (l : List A) → List (Element l)
  list-elements [] = []
  list-elements (x ∷ l) = (x ∈⊣ here refl) ∷ map Element-∷ (list-elements l)

  AnyElement⇒∃ : ∀ (l : List A) {p} → {P : Element l → Set p} → Any P (list-elements l) → ∃[ e ] P e
  AnyElement⇒∃ l an = Data.Product.map₂ proj₂ (list-Any⇒∃ an)

  double-elem : ∀ (l : List A) → (e : Element l) → e ∈ list-elements l
  double-elem .(_ ∷ _) (x ∈⊣ here refl) = here refl
  double-elem (_ ∷ l) (x ∈⊣ there w) = there (∈-map⁺ Element-∷ zzz) -- there {!!}
    where
      zzz : (x ∈⊣ w) ∈ list-elements l
      zzz = double-elem l (x ∈⊣ w) -- (x ∈⊣ w) l

  ∃⇒AnyElement : ∀ (l : List A) {p} {P : Element l → Set p} → (∃[ e ] P e) → Any P (list-elements l)
  ∃⇒AnyElement l (e , Pe) = list-∃⇒Any (e , double-elem l e , Pe)

  dec-∃∈ : ∀ (l : List A) {p} {P : Element l → Set p} → Pred.Decidable P → Dec (∃[ e ] P e)
  dec-∃∈ l dec-P = map′ (AnyElement⇒∃ l) (∃⇒AnyElement l) (any? dec-P (list-elements l))

  dec²-Element : ∀ {l : List A} {p} {P Q : Element l → Set p}
             → (∀ x → P x ⊎ Q x)
             → (∀ x → P x) ⊎ (∃[ x ] Q x)
  dec²-Element {l} {p} {P} {Q} dec = goal
    where
      goal : (∀ x → P x) ⊎ (∃[ x ] Q x)
      goal with (dec-∃∈ l λ - → Is-inj₂? (dec -))
      goal | no no-Q = inj₁ (λ x →
        case (dec-inj (dec x)) of λ
        { (inj₁ Px) → elim-Is-inj₁ Px
        ; (inj₂ Qx) → ⊥-elim (no-Q (x , Qx))
        })
      goal | yes (x , Qx) = inj₂ (x , elim-Is-inj₂ Qx)

  -- Special case for finite types A for non-dependent P, Q:
  dec²-finite : ∀ {p} {P Q : A → Set p}
              → {l : List A}
              → (∀ (x : A) → x ∈ l)
              → (∀ x → P x ⊎ Q x)
              → (∀ x → P x) ⊎ (∃[ x ] Q x)
  dec²-finite {p} {P} {Q} {l} full dec =
    Data.Sum.map P'⇒P Q'⇒Q nested
    where
      P' = λ {(x ∈') → P x}
      Q' = λ {(x ∈') → Q x}
      dec' : ∀ (x : Element l) → P' x ⊎ Q' x
      dec' (x ∈') = dec x
      nested = dec²-Element {l} {P = P'} {Q = Q'} dec'
      P'⇒P : (∀ x → P' x) → (∀ x → P x)
      P'⇒P all-P' x = all-P' (x ∈⊣ (full x))
      Q'⇒Q : (∃[ x ] Q' x) → ∃[ x ] Q x
      Q'⇒Q ((x ∈⊣ _), Qx) = x , Qx

  ¬∀Elements⇒∃ : ∀ (l : List A) {p} {P : Element l → Set p} → Pred.Decidable P → (¬ ∀ e → P e) → ∃[ e ] (¬ P e)
  ¬∀Elements⇒∃ l {P = P} dec-P ¬all with (dec-∃∈ l {P = λ - → ¬ (P -)} (λ e → ¬? (dec-P e)))
  ... | yes ∃e = ∃e
  ... | no ¬∃e = ⊥-elim (¬all λ e → ¬¬-dec (dec-P e) λ ¬Pe → ¬∃e (e , ¬Pe))


module _ {a b : Level} {A : Set a} {B : Set b} (f : A ⇀ B) where
  -- A function has a finite domain if it is only defined for A elements from the given list.
  -- We do not need the converse direction, because for every element in the list,
  -- one can simply check whether the partial function is defined.
  HasFiniteDomain : (dom : List A) → Set (a ⊔ b)
  HasFiniteDomain dom = ∀ x → Is-just (f x) → x ∈ dom

  finite-domain-∃-dec : ∀ {p} {P : A → Set p} {l}
                      → Pred.Decidable P
                      → HasFiniteDomain l
                      → Dec (∃[ x ] Is-just (f x) × P x)
  finite-domain-∃-dec {p} {P} {l} dec-P dom =
    case richer-dec of λ
    { (yes (x , x∈l , just-fx , px)) → yes (x , just-fx , px)
    ; (no contra) → no λ { (x , just-fx , px) → contra (x , dom x just-fx , just-fx , px) }
    }
    where
      just×P-dec : ∀ x → Dec (Is-just (f x) × P x)
      just×P-dec x with (f x) | dec-P x
      ... | nothing | _ = no λ { (() , _) }
      ... | _ | no bc = no λ { (_ , hyp) → bc hyp }
      ... | Maybe.just y | yes px = yes (Maybe-Any.just tt , px)
      richer-dec : Dec (∃[ x ] (x ∈ l) × Is-just (f x) × P x)
      richer-dec = map′ list-Any⇒∃ list-∃⇒Any (any? just×P-dec l)


  Domain : Pred A b
  Domain x = Is-just (f x)

  omit-nothing-from-domain : ∀ {u} {l} → HasFiniteDomain (u ∷ l) → f u ≡ nothing → HasFiniteDomain l
  omit-nothing-from-domain {u} has-dom eq x just-fx with (has-dom x just-fx)
  ... | there t = t
  ... | here x≡u rewrite x≡u rewrite eq with just-fx
  ...                                   | ()


module Order⇀ {a b : Level} {A : Set a} {B : Set b} where
  -- Partial order on partial maps:
  _⊑_ : (f f' : A ⇀ B) → Set (a ⊔ b)
  _⊑_ f f' = ∀ x → Is-just (f x) → f x ≡ f' x

  ⊑-elim : ∀ {x} {y} {f g : A ⇀ B} → (f ⊑ g) → (f x ≡ Maybe.just y) → (g x ≡ Maybe.just y)
  ⊑-elim {x = x} f⊑g x↦y rewrite (sym (f⊑g x (ret-just-⇒-is-just x↦y))) = x↦y


module _ {a b : Level} {A : Set a} {B : Set b} (_≟_ : DecidableEquality A) where
  List-to-⇀ : List (A × B) → A ⇀ B
  List-to-⇀ [] i = nothing
  List-to-⇀ ((j , o) ∷ xs) i with (j ≟ i)
  ... | yes _ = Maybe.just o
  ... | no _ = List-to-⇀ xs i

  List-to-finite-domain : ∀ l → HasFiniteDomain (List-to-⇀ l) (L.map proj₁ l)
  List-to-finite-domain ((i , o) ∷ l) j j-is-just with (i ≟ j)
  ... | yes refl = here refl
  List-to-finite-domain ((i , o) ∷ l) j zz | no neq = there (List-to-finite-domain l j zz)

  -- List-to-⇀-dom : ∀ l i → Is-just (List-to-⇀ l i) ↔ ∃[ o ] (i , o) ∈ l
  -- List-to-⇀-dom [] i = (λ ()) , λ ()
  -- List-to-⇀-dom ((j , o) ∷ l) i with (j ≟ i)
  -- ... | yes refl = (λ _ → o , here refl) , λ x → Maybe-Any.just tt
  -- ... | no neq = (λ z → {!!}) , {!!}

  open Order⇀
  ⇀-∷-⊑ : ∀ i o l → Is-nothing (List-to-⇀ l i) → List-to-⇀ l ⊑ List-to-⇀ ((i , o) ∷ l)
  ⇀-∷-⊑ i o l i∉dom j j∈dom with (i ≟ j)
  ... | no neq = refl
  ... | yes refl = ⊥-elim (Is-just¬nothing j∈dom i∉dom) 


record Enumerable {a} (A : Set a) : Set a where
  field
    by-index : ℕ → A
    index-of : A → ℕ
    split-epi : ∀ (x : A) → (x ≡ by-index (index-of x))


list-fin : (n : ℕ) → List (Fin n)
list-fin ℕ.zero = []
list-fin (ℕ.suc n) = Fin.zero ∷ map Fin.suc (list-fin n)

list-fin-any : ∀ (n : ℕ) (k : Fin n) → k ∈ list-fin n
list-fin-any (ℕ.suc n) Fin.zero = here refl
list-fin-any (ℕ.suc n) (Fin.suc k) = there ( ∈-map⁺ Fin.suc (list-fin-any n k) )

dec-to-sum : ∀ {p} {P : Set p} → Dec P → P ⊎ (¬ P)
dec-to-sum (yes P) = inj₁ P
dec-to-sum (no P) = inj₂ P


_contains_ : {a p : Level} → {A : Set a} → (List A) → (P : A → Set p) → Set (a ⊔ p)
_contains_ l pred = Any pred l
