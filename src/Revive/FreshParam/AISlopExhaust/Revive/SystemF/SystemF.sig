-- System F with booleans, as an Autosubst 2 signature.
-- Variable sorts: ty (type variables), tm (term variables).

ty : Type
tm : Type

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
