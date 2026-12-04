-- Untyped λ-calculus with booleans: the realizers of the model.
-- Variable sort: utm.

utm : Type
ULam : (bind utm in utm) -> utm
UApp : utm -> utm -> utm
UTru : utm
UFls : utm
UIf  : utm -> utm -> utm -> utm
