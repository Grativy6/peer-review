From Stdlib Require Import List Ring Reals Lra.
Require Import Nodes.

Section Tilted.
Variable K : Type.
Variables zero one : K.
Variables add mul sub : K -> K -> K.
Variable neg : K -> K.
Hypothesis laws : ring_theory zero one add mul sub neg eq.
Local Infix "*" := mul.
Hypothesis dom : forall x y, x*y=zero -> x=zero \/ y=zero.
Local Abbreviation obs := (moment K zero one add mul).

Theorem signed (bs:list K) (w h k:K->K) (gain:nat->K)
    (distinct:NoDup bs) (hw:forall b, In b bs -> w b<>zero)
    (hb:forall b, In b bs -> b<>zero) (hg:forall m, m<length bs -> gain m<>zero)
    (observed:forall m, m<length bs ->
      gain m * obs (fun b => w b*b*h b) m bs =
      gain m * obs (fun b => w b*b*k b) m bs) :
    forall b, In b bs -> h b = k b.
Proof.
  apply (band K zero one add mul sub neg laws dom bs
    (fun b => w b*b) h k (fun _ => zero) gain distinct).
  - intros b hmem e. destruct (dom _ _ e) as [f|f].
    + exact (hw b hmem f).
    + exact (hb b hmem f).
  - exact hg.
  - intros m hm. now rewrite (observed m hm).
Qed.
End Tilted.

Open Scope R_scope.
Theorem interiors {I:Type} (floor v:I->R) :
  exists x y:I->R, (forall i, floor i < x i /\ floor i < y i) /\
    forall i, x i-y i=v i.
Proof.
  exists (fun i => floor i+(v i)^2+1+v i), (fun i => floor i+(v i)^2+1).
  split; intros i.
  - pose proof (pow2_ge_0 (v i+1/2)). pose proof (pow2_ge_0 (v i)). split; nra.
  - ring.
Qed.

Theorem readable {I:Type} (floor:I->R) (silent unchanged:(I->R)->Prop) :
  (forall x y:I->R, (forall i, floor i < x i /\ floor i < y i) ->
    silent (fun i => x i-y i) -> unchanged (fun i => x i-y i)) <->
  (forall v, silent v -> unchanged v).
Proof.
  split.
  - intros test v hv. destruct (interiors floor v) as [x [y [hf he]]].
    assert (e:(fun i => x i-y i)=v) by (apply FunctionalExtensionality.functional_extensionality; exact he).
    rewrite <- e in hv |- *. exact (test x y hf hv).
  - intros test x y hf. apply test.
Qed.

Print Assumptions signed.
Print Assumptions interiors.
Print Assumptions readable.
