-- PL syntax as an Autosubst 2 signature.
-- Variable sorts: vty (value type vars), cty (computation type vars), val (term vars).
-- The stack variable is the plain constructor Hole, not a variable sort.

vty  : Type
cty  : Type
val  : Type
comp : Type

TZero : vty
TBool : vty
TNat  : vty
TU    : cty -> vty
TProd : vty -> vty -> vty

TObs  : cty
TArr  : vty -> cty -> cty
TAll  : (bind vty in cty) -> cty
TCAll : (bind cty in cty) -> cty

VTrue  : val
VFalse : val
VZ     : val
VS     : val -> val
Pair   : val -> val -> val
Thunk  : comp -> val

Hole    : comp
Absurd  : cty -> comp
RecBool : val -> comp -> comp -> comp
RecNat  : val -> comp -> (bind val in comp) -> comp
RecProd : val -> (bind val, val in comp) -> comp
Force   : val -> comp
Hault   : val -> comp
Err     : cty -> comp
Lam     : vty -> (bind val in comp) -> comp
App     : comp -> val -> comp
TLam    : (bind vty in comp) -> comp
TApp    : comp -> vty -> comp
CLam    : (bind cty in comp) -> comp
CApp    : comp -> cty -> comp

-- ===== Logic =====
-- Relation variables: value relations (vrel) and computation relations (crel).

vrel : Type
crel : Type
prop : Type

-- (x:A, y:A'). φ
VComp  : vty -> vty -> (bind val, val in prop) -> vrel
-- (x:U B̲, y:U B̲'). φ        R̲(M, N) means φ[thunk M, thunk N]
CComp  : cty -> cty -> (bind val, val in prop) -> crel

PFalse : prop
PAnd   : prop -> prop -> prop
POr    : prop -> prop -> prop
PImp   : prop -> prop -> prop
PEqV   : vty -> val -> val -> prop                          -- V =_A W
PEqC   : cty -> comp -> comp -> prop                        -- M =_B̲ N
PRelV  : vrel -> val -> val -> prop                         -- R(V, W)
PRelC  : crel -> comp -> comp -> prop                       -- R̲(M, N)
PAllV  : vty -> (bind val in prop) -> prop                  -- ∀x:A. φ
PExV   : vty -> (bind val in prop) -> prop
PAllT  : (bind vty in prop) -> prop                         -- ∀X. φ
PExT   : (bind vty in prop) -> prop
PAllCT : (bind cty in prop) -> prop                         -- ∀X̲. φ
PExCT  : (bind cty in prop) -> prop
PAllR  : vty -> vty -> (bind vrel in prop) -> prop          -- ∀R : Rel_v[A,A']. φ
PExR   : vty -> vty -> (bind vrel in prop) -> prop
PAllCR : cty -> cty -> (bind crel in prop) -> prop          -- ∀R̲ : Rel_c[B̲,B̲']. φ
PExCR  : cty -> cty -> (bind crel in prop) -> prop
