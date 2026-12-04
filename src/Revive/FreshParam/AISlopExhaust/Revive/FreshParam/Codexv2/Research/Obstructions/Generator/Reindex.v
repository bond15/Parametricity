(* A mark can be weakened under a binder, while keeping the same choices
   of implicit result annotations. There are two contexts for type names:
   the native context and the PL context with the abstract packet carrier. *)
From Stdlib Require Import List Lia.
Require Import Revive.gen.core Revive.gen.unscoped.
From Revive.FreshParam Require Import PLRules Derived.
From Revive.FreshParam.Codex.Bridge Require Import Algebra AbstractAlgebra AlgebraContexts.
From Revive.FreshParam.Codexv2.Research.Parametric Require Import NativeHOL.
From Revive.FreshParam.Codexv2.Research.Obstructions.Generator Require Import Language.

Lemma pack_ren a b g s v :
 ren_vl a b g (pack s v)=pack (ren_vl a b g s) (ren_vl a b g v).
Proof. unfold pack;cbn;rewrite !renRen_vl;repeat first [reflexivity|solve [apply extRen_vty;reflexivity]|solve [apply extRen_cty;reflexivity]|solve [apply extRen_vl;reflexivity]|f_equal]. Qed.
Lemma generate_ren a b g z X B m :
 ren_cm a b g (generate z X B m)=generate (ren_vl a b g z) (ren_vty a b X) (ren_cty a b B) (ren_cm a b (up_ren g) m).
Proof. unfold generate,bind;cbn [ren_cm ren_vl];rewrite methods_ren;reflexivity. Qed.
Lemma dispatch_ren a b g X B s p m n :
 ren_cm a b g (dispatch X B s p m n)=dispatch (ren_vty a b X) (ren_cty a b B)
  (ren_vl a b g s) (ren_vl a b g p) (ren_cm a b (up_ren g) m) (ren_cm a b g n).
Proof.
 unfold dispatch,dispatch0,bind;cbn [ren_cm ren_vl ren_vty ren_cty];rewrite !renRen_vl,!renRen_cm,?renRen_vty,?renRen_cty;
 repeat first [reflexivity|solve [apply extRen_vty;reflexivity]|solve [apply extRen_cty;reflexivity]|solve [apply extRen_vl;reflexivity]|solve [apply extRen_cm;intros [|i];reflexivity]|f_equal].
Qed.

Definition transported α β g e f := allocator f=ren_vl α β g (allocator e) /\
 forall i,token f i=ren_vl α β g (token e i).
Lemma transported_wk α β g e f : transported α β g e f -> transported α β (up_ren g) (wk e) (wk f).
Proof. intros [A T];unfold transported,wk,rename_env;cbn;split;[rewrite A|intro i;rewrite T];
 rewrite !renRen_vl;apply extRen_vl;reflexivity. Qed.
Lemma transported_V α β g e f : transported α β g e f -> transported (up_ren α) β g (polyV e) (polyV f).
Proof. intros [A T];unfold transported,polyV,rename_env;cbn;split;[rewrite A|intro i;rewrite T];
 rewrite !renRen_vl;apply extRen_vl;reflexivity. Qed.
Lemma transported_C α β g e f : transported α β g e f -> transported α (up_ren β) g (polyC e) (polyC f).
Proof. intros [A T];unfold transported,polyC,rename_env;cbn;split;[rewrite A|intro i;rewrite T];
 rewrite !renRen_vl;apply extRen_vl;reflexivity. Qed.

Lemma lower_ren e :
 (forall v w,lowerV e v w -> forall α β g f,transported α β g e f ->
     lowerV f (ren_vl α β g v) (ren_vl α β g w)) /\
 (forall m n,lowerC e m n -> forall α β g f,transported α β g e f ->
     lowerC f (ren_cm α β g m) (ren_cm α β g n)).
Proof.
 apply (lowering_ind (fun e v w _=>forall α β g f,transported α β g e f ->
           lowerV f (ren_vl α β g v) (ren_vl α β g w))
        (fun e m n _=>forall α β g f,transported α β g e f ->
           lowerC f (ren_cm α β g m) (ren_cm α β g n)));
 intros;rewrite ?pack_ren,?generate_ren,?dispatch_ren;
 cbn [ren_cm ren_vl];rewrite <-?(proj1 convert_ren),<-?(proj2 convert_ren);
 try solve [constructor;eauto using transported_wk,transported_V,transported_C].
 - match goal with H:transported _ _ _ _ _ |- _=>rewrite <-(proj2 H) end;constructor.
 - match goal with H:transported _ _ _ _ _ |- _=>rewrite <-(proj1 H) end;constructor;eauto using transported_wk.
Qed.

Definition aligned α β a b (e f:tyenv) := inren f (weaken e a b) α β.
Lemma aligned_V α β a b e f : aligned α β a b e f -> aligned (up_ren α) β (up_ren a) b (liftV e) (liftV f).
Proof.
 intros [T [V C]];unfold aligned,inren,liftV,weaken;cbn in *;split;[rewrite T;rewrite !renRen_vty;apply extRen_vty;reflexivity|].
 split;[intros [|i];[reflexivity|]|intro i];unfold up_vty_vty,up_vty_cty,up_ren,scons,funcomp;cbn;
 rewrite ?V,?C;rewrite ?renRen_vty,?renRen_cty;first [apply extRen_vty|apply extRen_cty];reflexivity.
Qed.
Lemma aligned_C α β a b e f : aligned α β a b e f -> aligned α (up_ren β) a (up_ren b) (liftC e) (liftC f).
Proof.
 intros [T [V C]];unfold aligned,inren,liftC,weaken;cbn in *;split;[rewrite T;rewrite !renRen_vty;apply extRen_vty;reflexivity|].
 split;[intro i|intros [|i];[reflexivity|]];unfold up_cty_vty,up_cty_cty,up_ren,scons,funcomp;cbn;
 rewrite ?V,?C;rewrite ?renRen_vty,?renRen_cty;first [apply extRen_vty|apply extRen_cty];reflexivity.
Qed.
Lemma at_vty α β a b e f A : aligned α β a b e f -> typeV f (ren_vty α β A)=ren_vty a b (typeV e A).
Proof. intro E;rewrite output_renV;apply (proj1 input_ren),E. Qed.
Lemma at_cty α β a b e f B : aligned α β a b e f -> typeC f (ren_cty α β B)=ren_cty a b (typeC e B).
Proof. intro E;rewrite output_renC;apply (proj2 input_ren),E. Qed.
Lemma at_hV α β a b e f A : aligned α β a b e f -> hV f (ren_vty α β A)=ren_vty a b (hV e A).
Proof. unfold hV;rewrite (proj1 convert_ren);apply at_vty. Qed.
Lemma at_hC α β a b e f B : aligned α β a b e f -> hC f (ren_cty α β B)=ren_cty a b (hC e B).
Proof. unfold hC;rewrite (proj2 convert_ren);apply at_cty. Qed.
Lemma at_hL α β a b e f t : aligned α β a b e f -> hL f (ren_lty α β t)=ren_lty a b (hL e t).
Proof. intros E;induction t;cbn;rewrite ?(at_hV _ _ _ _ _ _ _ E),?IHt,?IHt1,?IHt2;reflexivity. Qed.
Lemma at_program :
 (forall v α β a b g e f,aligned α β a b e f -> value f (ren_vl α β g v)=ren_vl a b g (value e v)) /\
 (forall m α β a b g e f,aligned α β a b e f -> comp f (ren_cm α β g m)=ren_cm a b g (comp e m)).
Proof. apply ord_ind;intros;cbn [value comp ren_cm ren_vl];f_equal;eauto using at_vty,at_cty,aligned_V,aligned_C. Qed.

Record placement α β a b g e f G K := {
 placed_types : aligned α β a b e f;
 placed_native : ren_ok α β g G K;
 placed_backend : ren_ok α β g (backend G) (backend K);
 placed_generator : transported α β g (compiler_env G) (compiler_env K)
}.
Lemma place_cons α β a b g e f G K A : placement α β a b g e f G K ->
 placement α β a b (up_ren g) e f (A::G) (ren_vty α β A::K).
Proof.
 intros [E S B C];constructor;[exact E|apply ren_ok_cons,S| |].
 - change (ren_ok α β (up_ren g) (convertV A::backend G) (convertV (ren_vty α β A)::backend K)).
   rewrite (proj1 convert_ren);apply ren_ok_cons,B.
 - rewrite <-!scope_env_wk;apply transported_wk,C.
Qed.
Lemma place_V α β a b g e f G K : placement α β a b g e f G K ->
 placement (up_ren α) β (up_ren a) b g (liftV e) (liftV f) (shiftV G) (shiftV K).
Proof.
 intros [E S B C];constructor;[apply aligned_V,E|apply ren_ok_shiftV,S| |].
 - rewrite <-!backend_V;apply ren_ok_shiftV,B.
 - rewrite <-!scope_env_V;apply transported_V,C.
Qed.
Lemma place_C α β a b g e f G K : placement α β a b g e f G K ->
 placement α (up_ren β) a (up_ren b) g (liftC e) (liftC f) (shiftC G) (shiftC K).
Proof.
 intros [E S B C];constructor;[apply aligned_C,E|apply ren_ok_shiftC,S| |].
 - rewrite <-!backend_C;apply ren_ok_shiftC,B.
 - rewrite <-!scope_env_C;apply transported_C,C.
Qed.
Lemma aligned_id e : aligned id id id id e e.
Proof. unfold aligned,inren,weaken;cbn;split;[symmetry;apply rinstId'_vty|].
 split;intro i;symmetry;first [apply rinstId'_vty|apply rinstId'_cty]. Qed.
Lemma same_scope G : ren_ok id id id G G.
Proof. intro i;change (nth_error G i=option_map (ren_vty id id) (nth_error G i));destruct (nth_error G i);cbn;[rewrite rinstId'_vty|];reflexivity. Qed.
Lemma place_id e G : placement id id id id id e e G G.
Proof. constructor;[apply aligned_id|apply same_scope|apply same_scope|];split;reflexivity. Qed.
Lemma place_wk e G A : placement id id id id shift e e G (A::G).
Proof. constructor;[apply aligned_id|apply same_scope|apply same_scope|];split;reflexivity. Qed.
Lemma place_Vwk e G : placement shift id shift id id e (liftV e) G (shiftV G).
Proof. constructor;[apply shifts|intro i;apply nth_error_map|rewrite <-backend_V;intro i;apply nth_error_map|].
 rewrite <-scope_env_V;split;reflexivity. Qed.
Lemma place_Cwk e G : placement id shift id shift id e (liftC e) G (shiftC G).
Proof. constructor;[apply shifts|intro i;apply nth_error_map|rewrite <-backend_C;intro i;apply nth_error_map|].
 rewrite <-scope_env_C;split;reflexivity. Qed.

Lemma placed_slot α β a b g e f G K A v w :
 placement α β a b g e f G K -> vi G A v w ->
 vi K (ren_vty α β A) (ren_vl α β g v) (ren_vl α β g w).
Proof.
 intros [E S B C] [L T];split;[apply (proj1 (lower_ren _) _ _ L),C|].
 rewrite (proj1 convert_ren);exact (proj1 (typed_ren FPL) _ _ _ _ T _ _ _ _ B).
Qed.
Theorem represented_renaming e G p q : formula e G p q ->
 forall α β a b g l f K, placement α β a b g e f G K ->
 formula f K (ren_ltm α β g l p) (ren_ltm a b g l q).
Proof.
 induction 1;intros α β aa bb g l f K T;destruct T as [E Sh Bk Cam];
 assert (T:placement α β aa bb g e f G K) by (constructor;assumption);
 cbn [ren_ltm];rewrite <-?(at_hV _ _ _ _ _ _ _ E),<-?(at_hC _ _ _ _ _ _ _ E),
 <-?(at_hL _ _ _ _ _ _ _ E),<-?(proj1 at_program _ _ _ _ _ _ _ _ E);
 try solve [econstructor;eauto using placed_slot,place_cons,place_V,place_C].
Qed.

Definition lscope a b l D J := forall i,
 nth_error J (l i)=option_map (ren_lty a b) (nth_error D i).
Lemma lscope_cons a b l D J t : lscope a b l D J -> lscope a b (up_ren l) (t::D) (ren_lty a b t::J).
Proof. intros E [|i];[reflexivity|apply E]. Qed.
Lemma lscope_V a b l D J : lscope a b l D J -> lscope (up_ren a) b l (shiftLV D) (shiftLV J).
Proof. intros E i;unfold shiftLV;rewrite !nth_error_map,E;destruct (nth_error D i);cbn;[|reflexivity];
 f_equal;rewrite !renRen_lty;apply extRen_lty;reflexivity. Qed.
Lemma lscope_C a b l D J : lscope a b l D J -> lscope a (up_ren b) l (shiftLC D) (shiftLC J).
Proof. intros E i;unfold shiftLC;rewrite !nth_error_map,E;destruct (nth_error D i);cbn;[|reflexivity];
 f_equal;rewrite !renRen_lty;apply extRen_lty;reflexivity. Qed.
Lemma lscope_id D : lscope id id id D D.
Proof. intro i;change (nth_error D i=option_map (ren_lty id id) (nth_error D i));destruct (nth_error D i);cbn;[rewrite rinstId'_lty|];reflexivity. Qed.
Lemma lscope_wk D t : lscope id id shift D (t::D).
Proof. apply lscope_id. Qed.
Lemma lscope_Vwk D : lscope shift id id D (shiftLV D).
Proof. intro i;apply nth_error_map. Qed.
Lemma lscope_Cwk D : lscope id shift id D (shiftLC D).
Proof. intro i;apply nth_error_map. Qed.
Lemma ren_value L G v A : L ∣ nil ∣ G ⊢v v:A -> forall a b g K,ren_ok a b g G K ->
 L ∣ nil ∣ K ⊢v ren_vl a b g v:ren_vty a b A.
Proof. intro T;exact (proj1 (typed_ren L) _ _ _ _ T). Qed.
Lemma retype_native G D p t : G ⨾ D ⊢ₗF p:t -> forall a b g l K J,
 ren_ok a b g G K -> lscope a b l D J -> K ⨾ J ⊢ₗF ren_ltm a b g l p:ren_lty a b t.
Proof.
 induction 1;intros;cbn [ren_ltm ren_lty];try solve [econstructor;eauto 5 using ren_value,
  lscope_cons,lscope_V,lscope_C,ren_ok_cons,ren_ok_shiftV,ren_ok_shiftC].
 apply FL_Var. match goal with L:lscope _ _ _ _ _,T:nth_error _ _=Some _ |- _=>rewrite L,T;reflexivity end.
Qed.
Lemma ren_pllogical a b t : plL (ren_lty a b t)=plL t.
Proof. induction t;cbn;rewrite ?(proj1 pl_ren),?IHt,?IHt1,?IHt2;reflexivity. Qed.
Lemma retype_code G D p t : G ⨾ D ⊢ₗ p:t -> forall a b g l K J,
 ren_ok a b g G K -> lscope a b l D J -> K ⨾ J ⊢ₗ ren_ltm a b g l p:ren_lty a b t.
Proof.
 induction 1;intros;cbn [ren_ltm ren_lty];try solve [econstructor;eauto 5 using ren_value,
  lscope_cons,lscope_V,lscope_C,ren_ok_cons,ren_ok_shiftV,ren_ok_shiftC;
  rewrite ?(proj1 pl_ren),?(proj2 pl_ren),?ren_pllogical;assumption].
 apply L_Var. match goal with L:lscope _ _ _ _ _,T:nth_error _ _=Some _ |- _=>rewrite L,T;reflexivity end.
Qed.
Lemma placed_codes α β a b g e f G K : placement α β a b g e f G K ->
 ren_ok a b g (hG e G) (hG f K).
Proof. intros [E T B C] i;unfold hG;rewrite !nth_error_map,B.
 destruct (nth_error (backend G) i);cbn;[f_equal;apply at_vty,E|reflexivity]. Qed.
Lemma placed_predicates α β a b e f l D J : aligned α β a b e f -> lscope α β l D J ->
 lscope a b l (map (hL e) D) (map (hL f) J).
Proof.
 intros E L i;rewrite !nth_error_map,L;destruct (nth_error D i);cbn;
 [f_equal;apply at_hL,E|reflexivity].
Qed.

From Revive.FreshParam.Codexv2.Research.Obstructions.Generator Require Import FreshFormulas Marked.
Definition natural_values (N:vl->vl) := forall a b g v,N (ren_vl a b g v)=ren_vl a b g (N v).
Lemma natural_formula N : natural_values N -> forall p a b g l,
 map_values N (ren_ltm a b g l p)=ren_ltm a b g l (map_values N p).
Proof. intros F p;induction p;intros;cbn [ren_ltm map_values];rewrite ?F,?IHp,?IHp1,?IHp2;reflexivity. Qed.
Definition move {N e G D t} α β a b g l f K J (F:natural_values N)
 (P:placement α β a b g e f G K) (L:lscope α β l D J) (p:expression N e G D t) :
 expression N f K J (ren_lty α β t).
Proof.
 refine {|surface:=ren_ltm α β g l (surface p);code:=ren_ltm a b g l (code p)|}.
 - eapply retype_native;[exact (native_formation p)|exact (placed_native _ _ _ _ _ _ _ _ _ P)|exact L].
 - rewrite (natural_formula _ F);eapply represented_renaming;[apply elaborates|exact P].
 - rewrite (at_hL _ _ _ _ _ _ _ (placed_types _ _ _ _ _ _ _ _ _ P)).
   apply (retype_code _ _ _ _ (code_formation p));[eapply placed_codes,P|eapply placed_predicates;[eapply placed_types,P|exact L]].
Defined.
Definition weaken_value {N e G D} A (F:natural_values N) (p:assertion N e G D) : assertion N e (A::G) D :=
 move id id id id shift id e (A::G) D F (place_wk e G A) (lscope_id D) p.
Definition weaken_logical {N e G D} t (F:natural_values N) (p:assertion N e G D) : assertion N e G (t::D) :=
 move id id id id id shift e G (t::D) F (place_id e G) (lscope_wk D t) p.
Definition weaken_vtype {N e G D} (F:natural_values N) (p:assertion N e G D) : assertion N (liftV e) (shiftV G) (shiftLV D) :=
 move shift id shift id id id (liftV e) (shiftV G) (shiftLV D) F (place_Vwk e G) (lscope_Vwk D) p.
Definition weaken_ctype {N e G D} (F:natural_values N) (p:assertion N e G D) : assertion N (liftC e) (shiftC G) (shiftLC D) :=
 move id shift id shift id id (liftC e) (shiftC G) (shiftLC D) F (place_Cwk e G) (lscope_Cwk D) p.
Lemma under_value {N e G D} A F H (p:assertion N e (A::G) D) E :
 sequent (map (weaken_value A F) H) p -> sequent H (allV A E p).
Proof. apply value_intro;induction H;constructor;auto;split;reflexivity. Qed.
Lemma under_logical {N e G D} t F H (p:assertion N e G (t::D)) E :
 sequent (map (weaken_logical t F) H) p -> sequent H (allL t E p).
Proof. apply logical_intro;induction H;constructor;auto;split;reflexivity. Qed.
Lemma under_vtype {N e G D} F H (p:assertion N (liftV e) (shiftV G) (shiftLV D)) :
 sequent (map (weaken_vtype F) H) p -> sequent H (allTV p).
Proof. apply vtype_intro;induction H;constructor;auto;split;reflexivity. Qed.
Lemma under_ctype {N e G D} F H (p:assertion N (liftC e) (shiftC G) (shiftLC D)) :
 sequent (map (weaken_ctype F) H) p -> sequent H (allTC p).
Proof. apply ctype_intro;induction H;constructor;auto;split;reflexivity. Qed.
Print Assumptions under_vtype.
