(* Under substitution, each allocation retains its selected codec. At run
   time, a name selects the codec of its physical heap entry. Extending
   the heap therefore preserves the encoding of each already typed term. *)
From Stdlib Require Import List Bool Lia PeanoNat.
From Revive.gen Require Import core unscoped.
From Revive.FreshParam Require Import PLRules Derived CtxEquiv Erase.
From Revive.FreshParam.codexClean2.Target Require Import Encoding.
From Revive.FreshParam.codexClean2.Direct.Schemas Require Import Sites Codecs.
Import ListNotations.
Section compiler.
Variable shape:vty->codec.
Variable name : nat -> uv.

Definition value:=Encoding.indexed_value(fun A=>make(shape A)) name.
Definition computation:=Encoding.indexed_computation(fun A=>make(shape A)) name.
Hypothesis closed_names:forall i,Encoding.closedV(name i).
Lemma rename :
 (forall v,safeV shape v->forall a b g,value(ren_vl a b g v)=ren_uv g(value v)) /\
 (forall m,safeC shape m->forall a b g,computation(ren_cm a b g m)=ren_uc g(computation m)).
Proof.
 apply shape_ind;unfold safeV,safeC;intros;cbn [value computation indexed_value indexed_computation ren_vl ren_cm ren_uv ren_uc sitesV sitesC] in *;
 repeat rewrite Forall_app in *;repeat match goal with H:_ /\ _ |- _=>destruct H end;
 repeat match goal with H:Forall _ (_::_) |- _=>inversion H;subst;clear H end;
 rewrite ?(Encoding.fresh_ren _ (make_closed _)),?Encoding.packet_ren,?Encoding.request_ren,?(Encoding.closed_ren _ (closed_names _));
 try rewrite (invariant_ren shape) by assumption;try solve [reflexivity|eauto|f_equal;eauto].
Qed.
Definition represents (g:nat->vl)(σ:nat->uv):=forall i,value(g i)=σ i.
Lemma bind_value g σ :(forall i,safeV shape (g i))->represents g σ->represents(up_vl_vl g)(up_uv_uv σ).
Proof. intros S H [|i];[reflexivity|]. unfold up_vl_vl,up_uv_uv,funcomp,scons;cbn;rewrite(proj1 rename _ (S i)),H;reflexivity. Qed.
Lemma bind_vtype g σ :(forall i,safeV shape (g i))->represents g σ->represents(up_vty_vl g)σ.
Proof. intros S H i;unfold up_vty_vl,funcomp;rewrite(proj1 rename _ (S i)),rinstId'_uv,H;reflexivity. Qed.
Lemma bind_ctype g σ :(forall i,safeV shape (g i))->represents g σ->represents(up_cty_vl g)σ.
Proof. intros S H i;unfold up_cty_vl,funcomp;rewrite(proj1 rename _ (S i)),rinstId'_uv,H;reflexivity. Qed.
Lemma substitute:
 (forall v,safeV shape v->forall a b g σ,(forall i,safeV shape (g i))->represents g σ->value(subst_vl a b g v)=subst_uv σ(value v)) /\
 (forall m,safeC shape m->forall a b g σ,(forall i,safeV shape (g i))->represents g σ->computation(subst_cm a b g m)=subst_uc σ(computation m)).
Proof.
 apply shape_ind;intros;cbn [value computation indexed_value indexed_computation subst_vl subst_cm subst_uv subst_uc];
 unfold safeV,safeC in *;cbn [sitesV sitesC] in *;repeat rewrite Forall_app in *;repeat match goal with H:_ /\ _ |- _=>destruct H end;
 repeat match goal with H:Forall _ (_::_) |- _=>inversion H;subst;clear H end;
 try match goal with C:invariant shape ?A |-context[shape(subst_vty ?a ?b ?A)]=>rewrite(C a b) end;
 rewrite ?(Encoding.fresh_sub _ (make_closed _)),?Encoding.packet_sub,?Encoding.request_sub,?(closed_names _);
 try fold value;try fold computation;
 try solve [reflexivity|solve [apply H]|f_equal;eauto using bind_value,bind_ctype,bind_vtype|
 eauto using bind_value,bind_vtype,bind_ctype].
 all:try f_equal. all:repeat first[assumption|reflexivity|apply under_value|apply under_V|apply under_C|
 eapply bind_value|eapply bind_vtype|eapply bind_ctype|eapply H|eapply H0|eapply H1|eapply H2|eapply H3].
Qed.
Lemma subst_one m v:safeC shape m->safeV shape v->computation(vsubst1 m v)=usubst1(computation m)(value v).
Proof. intros M V;apply(proj2 substitute);[exact M|intros [|i];[exact V|constructor]|intros [|i];reflexivity]. Qed.
Lemma subst_two m v w:safeC shape m->safeV shape v->safeV shape w->computation(vsubst2 m v w)=usubst2(computation m)(value v)(value w).
Proof. intros M V W;apply(proj2 substitute);[exact M|intros [|[|i]];[exact W|exact V|constructor]|intros [|[|i]];reflexivity]. Qed.
Lemma types_erase m a b:safeC shape m->computation(subst_cm a b var_vl m)=computation m.
Proof. intro M;rewrite(proj2 substitute m M a b var_vl var_uv) by (intro;first[reflexivity|constructor]);apply instId'_uc. Qed.
End compiler.
Section typed_names.
Variables (shape:vty->codec)(name name':nat->uv).
Lemma same_names:
 (forall L G v A,FPL ∣ L ∣ G ⊢v v:A->(forall i,i<length L->name i=name' i)->value shape name v=value shape name' v) /\
 (forall L G m B,FPL ∣ L ∣ G ⊢c m:B->(forall i,i<length L->name i=name' i)->computation shape name m=computation shape name' m).
Proof. apply typed_ind;intros;cbn [value computation indexed_value indexed_computation];try solve [reflexivity|eauto|f_equal;eauto].
 all:try solve [apply H;unfold shiftV,shiftC;rewrite length_map;assumption].
 eapply H;eapply nth_error_Some;congruence.
Qed.
End typed_names.
Definition heap_name (shape:vty->codec)(L:list vty) i:=named(shape(nth i L TBool)) i.
Definition V shape L:=value shape(heap_name shape L).
Definition C shape L:=computation shape(heap_name shape L).
Arguments V _ _ _ /.
Arguments C _ _ _ /.
Lemma extend_names shape L A i X:nth_error L i=Some X->heap_name shape (L++[A]) i=heap_name shape L i.
Proof. intro E;unfold heap_name;rewrite app_nth1;[reflexivity|eapply nth_error_Some;congruence]. Qed.
Lemma allocated_name shape L A:heap_name shape (L++[A])(length L)=named(shape A)(length L).
Proof. unfold heap_name;rewrite app_nth2,Nat.sub_diag;[reflexivity|lia]. Qed.
