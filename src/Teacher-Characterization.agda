{-# OPTIONS --safe #-}

open import Level as L

open import Data.Empty
open import Data.Unit
open import Data.List
open import Data.Sum hiding (map)
open import Data.Maybe hiding (map)
open import Data.Product hiding (map)
open import Function.Base

open import Game-Basics

module Teacher-Characterization
       (F : Game-Type)
       (TeacherType : ∀ ℓ → Set (suc ℓ))
       where

private
  variable
    ℓr ℓ ℓ' : Level

infix 4 _==>_
_==>_ : ∀ {ℓ} → List Set → (Y : Set ℓ) → Set ℓ
[] ==> Y = Y
(X ∷ cs) ==> Y = X → cs ==> Y

_==>-flip_ : (Args : List Set) → {Y : Set ℓ} → {X : Set ℓ'}
             → (X → Args ==> Y)
             → (Args ==> (X → Y))
_==>-flip_ [] f = f
_==>-flip_ (Z ∷ args) f = λ z → _==>-flip_ args (λ x → f x z)

-- _==>′_ : ∀ {ℓ ℓ'} → List (Set ℓ) → (Y : Set (ℓ ⊔ ℓ')) → Set (ℓ ⊔ ℓ')
-- _==>′_ xs Y = (foldr (λ X Y → X → Y)) Y xs

data Listω  : Setω₁ where
  [] : Listω
  _∷_ : Setω → Listω → Listω

_==>-∘_ : ∀ {ℓ ℓ'} → (args : List Set) → {Y : Set ℓ} {Y' : Set ℓ'} → (Y → Y') → (args ==> Y) → (args ==> Y')
([] ==>-∘ f) g = f g
((X ∷ XS) ==>-∘ f) g = λ (x : X) → (XS ==>-∘ f) (g x)

_[×]_ : ∀ {ℓ} → List Set → (Y : Set ℓ) → Set ℓ
[] [×] Y = Y
(x ∷ xs) [×] Y = x × (xs [×] Y)

[×]-map : ∀ {ℓ} {Y : Set ℓ} {ℓ'} {Y' : Set ℓ'} → {Args : List Set} → (Y → Y') → (Args [×] Y) → (Args [×] Y')
[×]-map {Args = []} f = f
[×]-map {Args = (X ∷ XS)} f (x , xs) = x , [×]-map f xs

-- idₙ-curried : ∀ {ℓ} → (Args : List Set) → (Y : Set ℓ) → (Args ==> (Y → Args [×] Y))
-- idₙ-curried [] Y = λ z → z
-- idₙ-curried (X ∷ XS) Y = λ x → (XS ==>-∘ λ g y → x , g y) (idₙ-curried XS Y)

idₙ-curried : (Args : List Set) → (Args ==> (Args [×] ⊤))
idₙ-curried [] = tt
idₙ-curried (X ∷ XS) = λ x → (XS ==>-∘ (x ,_)) (idₙ-curried XS)

eval : {X : Set ℓ} {Y : Set ℓ'} → (Args : List Set) → (Args ==> X) → (Args [×] Y) → (Y × X)
eval [] f vec = vec , f
eval (X ∷ Args) f (x , vec) = eval Args (f x) vec
{-# INLINE eval #-}

-- An I/O-Specification consists of a list of input types
-- and a list of output types.
-- 'Arg' is either 'Set' or 'ℐ → Set' for some index
-- family ℐ.
-- <*DefIOSpec>
record I/O-Spec
       {ℓa} (Arg : Set ℓa)
       : Set (suc ℓa) where
  constructor
    _==I/O-Spec==>_
  field
    inputs : List Arg
    outputs : List Arg
-- </DefIOSpec>

  -- type of constructors for 'total' queries
  TConstr : (Arg → Set) → Setω
  TConstr P =
    ∀ {ℓr : Level} {R : Set ℓr} {ℓ : Level} {X : Set ℓ} → 
      map P inputs ==> ((map P outputs ==> X) → F R X)
  TConstr' : (Arg → Set) → (Set ℓ) → Set ℓ
  TConstr' P X = map P inputs ==> ((map P outputs ==> X) → X)
  -- type of projections from concrete teachers
  TProj : ∀ {ℓ} → Set ℓ → (Arg → Set) → Set ℓ
  TProj T P = map P inputs ==> (map P outputs [×] T)

  -- type of constructors for queries that can end the game:
  PConstr : (Arg → Set) → Setω
  PConstr P =
    ∀ {ℓr : Level} {R : Set ℓr} {ℓ : Level} {X : Set ℓ} → 
      map P inputs ==> (R → (map P outputs ==> X) → F R X)
  -- 
  -- type of projections from concrete teachers
  PProj : ∀ {ℓ} → Set ℓ → (Arg → Set) → Set ℓ
  PProj T P = map P inputs ==> Maybe (map P outputs [×] T)

-- <*DefQueryType>
data QueryType : Set₂ where
  -- total query: (total = this query can't end the game)
  Total : (q : I/O-Spec Set) → QueryType
  -- total queries parametric in an index set:
  Total+Indexed : {ℐ : Set} → (q : I/O-Spec (ℐ → Set)) → QueryType
  -- partial query is one that can end the learning game
  Partial : (q : I/O-Spec Set) → QueryType
-- </DefQueryType>

-- For each query type, induces constructors of the functor 'F' of certain
-- shape:
Constr : QueryType → Setω
Constr (Total q) = I/O-Spec.TConstr q id
Constr (Total+Indexed {ℐ} q) = ∀ {i : ℐ} → I/O-Spec.TConstr q (_$ i)
Constr (Partial q) = I/O-Spec.PConstr q id

ConstrF : ∀ ℓ' → QueryType → Set ℓr → Set ℓ → Set (ℓ' ⊔ ℓ ⊔ ℓr) → Set (ℓ' ⊔ ℓ ⊔ ℓr)
ConstrF _ (Total q) R X Y =
  mi inputs ==> ((mi outputs ==> X) → Y)
  where open I/O-Spec q
        mi = map id
ConstrF _ (Total+Indexed {ℐ} q) R X Y =
  ∀ {i : ℐ} → map (_$ i) inputs ==> ((map (_$ i) outputs ==> X) → Y)
  where open I/O-Spec q
ConstrF _ (Partial q) R X Y =
  mi inputs ==> (R → ((mi outputs ==> X) → Y))
  where open I/O-Spec q
        mi = map id

-- ConstrF-map : ∀ ℓ' → (q : QueryType)
--               → {R : Set ℓr} → {X : Set ℓ} → {Y : Set (ℓ' ⊔ ℓ ⊔ ℓr)}
--               →
--               → ConstrF ℓ'  bbq
-- ConstrF-map _ (Total q) R X Y =

Proj : QueryType → ∀ {ℓ} → Set ℓ → Set ℓ
Proj (Total q) {ℓ} TQ =
  TQ → I/O-Spec.TProj q {ℓ} TQ id
Proj (Total+Indexed {ℐ} q) {ℓ} TQ =
  TQ → (∀ {x : ℐ} → I/O-Spec.TProj q TQ (_$ x))
Proj (Partial q) {ℓ} TQ =
  TQ → I/O-Spec.PProj q {ℓ} TQ id

private
  Teacherδ : ∀ {ℓt : Level} (T : Set ℓt) → Setω
  Teacherδ T = ∀ {ℓr : Level} {R : Set ℓr} {ℓ : Level} {X : Set ℓ} → F R X → M R T X

-- Conversion functions:
module fromNatTransformation {ℓ} {QT : Set ℓ} (δ : Teacherδ QT) where

  -- nat2query : (q : QueryType) → 
  nat2total : (q : I/O-Spec Set)
              → I/O-Spec.TConstr q id
              → QT → I/O-Spec.TProj q QT id
  nat2total q query st =
    -- we first pass all the inputs to the query constructor,
    -- obtaining query+inputs, which only needs the continuation
    -- as the remaining parameter. We pass the identity
    -- to it and yields something in F R X, which then
    -- can be passed to δ : F R X → M R X
    ((map id inputs) ==>-∘ λ query+inputs →
      case δ {R = ⊥} (query+inputs (idₙ-curried (map id outputs))) st of λ
      { (inj₂ (st' , o-vec)) → [×]-map {Args = map id outputs} (λ {tt → st'} ) o-vec
      } 
    ) (query {R = ⊥} {X = map id outputs [×] ⊤})
    where open I/O-Spec q
  
  nat2partial : (q : I/O-Spec Set)
                → I/O-Spec.PConstr q id
                → QT → I/O-Spec.PProj q QT id
  nat2partial q query st =
    ((map id inputs) ==>-∘ λ query+inputs →
      case δ {R = ⊤} (query+inputs tt (idₙ-curried (map id outputs))) st of λ
      { (inj₁ tt) → nothing 
      ; (inj₂ (st' , o-vec)) → just ([×]-map {Args = map id outputs} (λ {tt → st'} ) o-vec)
      } 
    ) (query {R = ⊤} {X = map id outputs [×] ⊤})
    where open I/O-Spec q

  -- the parametric version of nat2total:
  nat2totalfamily : (X : Set) -- <- the index set
              → (q : I/O-Spec (X → Set))
              → (∀ {x : X} → I/O-Spec.TConstr q (_$ x))
              → QT → (∀ {x : X} → I/O-Spec.TProj q QT (_$ x))
  nat2totalfamily X q query st {x} =
    -- we first pass all the inputs to the query constructor,
    -- obtaining query+inputs, which only needs the continuation
    -- as the remaining parameter. We pass the identity
    -- to it and yields something in F R X, which then
    -- can be passed to δ : F R X → M R X
    ((map (_$ x) inputs) ==>-∘ λ query+inputs →
      case δ {R = ⊥} (query+inputs (idₙ-curried (map (_$ x) outputs))) st of λ
      { (inj₂ (st' , o-vec)) → [×]-map {Args = map (_$ x) outputs} (λ {tt → st'} ) o-vec
      } 
    )
    (query {x} {R = ⊥} {X = map (_$ x) outputs [×] ⊤})
    where
      open I/O-Spec q

-- convert the natural transformation to a record field of the concrete teacher
-- each case uses the Yoneda-idea to inject the identity map as the
-- continuation
Yoneda : ∀ {ℓ} {QT : Set ℓ} (δ : Teacherδ QT) (q : QueryType)
         → Constr q
         → Proj q QT
Yoneda δ (Total q) constr = fromNatTransformation.nat2total δ q constr
Yoneda δ (Total+Indexed {ℐ} q) constr = fromNatTransformation.nat2totalfamily δ ℐ q constr
Yoneda δ (Partial q) constr = fromNatTransformation.nat2partial δ q constr

-- The converse direction: turn fields of the concrete teacher records/structs
-- into natural transformations to `M R QT X`
Yoneda⁻¹ : ∀ {ℓt} (QT : Set ℓt) {ℓr} {R : Set ℓr} {ℓx} {X : Set ℓx}
          (q : QueryType)
          → Proj q QT
          → ConstrF ℓt q R X (M R QT X)
Yoneda⁻¹ QT (Total q) answer-query =
  (map id inputs ==>-∘ λ T→O×T O→X st →
    inj₂ (eval (map id outputs) O→X (T→O×T st)))
  ((map id inputs) ==>-flip answer-query)
  where open I/O-Spec q
Yoneda⁻¹ QT (Total+Indexed q) answer-query {idx} =
  (map (_$ idx) inputs ==>-∘ λ T→O×T O→X st →
    inj₂ (eval (map (_$ idx) outputs) O→X (T→O×T st)))
  ((map (_$ idx) inputs) ==>-flip λ - → answer-query - {idx})
  where open I/O-Spec q
Yoneda⁻¹ QT (Partial q) answer-query =
  (map id inputs ==>-∘ λ T→1+O×T ret O→X st →
    case (T→1+O×T st) of λ
    { nothing → inj₁ ret
    ; (just O,T) → inj₂ (eval (map id outputs) O→X O,T)
    })
  ((map id inputs) ==>-flip answer-query)
  where open I/O-Spec q
