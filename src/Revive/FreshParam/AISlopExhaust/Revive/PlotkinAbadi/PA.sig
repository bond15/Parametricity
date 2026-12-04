-- The Plotkin–Abadi logic for System F with booleans, as a higher-order logic,
-- written as an Autosubst 2 signature.
-- Variable sorts: ty (type variables), tm (program term variables), ltm (logical variables).
-- A variable of base logical type A is a program term variable; variables of the other
-- logical types (Prop, functions) are logical variables.

ty  : Type
tm  : Type
lty : Type
ltm : Type

TBool : ty
TArr  : ty -> ty -> ty
TAll  : (bind ty in ty) -> ty

Lam  : ty -> (bind tm in tm) -> tm
App  : tm -> tm -> tm
TLam : (bind ty in tm) -> tm
TApp : tm -> ty -> tm
Tru  : tm
Fls  : tm
If   : tm -> tm -> tm -> tm

-- logical types:  τ ::= Prop | A → τ | τ → τ
LProp : lty
LArrT : ty -> lty -> lty
LArrL : lty -> lty -> lty

-- logical terms; propositions are logical terms of type Prop
LLamT : ty -> (bind tm in ltm) -> ltm
LAppT : ltm -> tm -> ltm
LLamL : lty -> (bind ltm in ltm) -> ltm
LAppL : ltm -> ltm -> ltm
PEq   : ty -> tm -> tm -> ltm
PImp  : ltm -> ltm -> ltm
PAllV : ty -> (bind tm in ltm) -> ltm
PAllL : lty -> (bind ltm in ltm) -> ltm
PAllT : (bind ty in ltm) -> ltm
