From Stdlib Require Import List Reals.
Import ListNotations.

(* The two fixed banks are elements of the invertible group K.
   Each pair of a path specifies a transport and the next vertex. *)
Class Group (G:Type) := {
  one : G;
  op : G -> G -> G;
  revg : G -> G;
  assoc : forall a b c, op (op a b) c = op a (op b c);
  left1 : forall a, op one a = a;
  right1 : forall a, op a one = a;
  cancelL : forall a, op (revg a) a = one;
  cancelR : forall a, op a (revg a) = one
}.

Section Travel.
Local Infix "∙" := op (at level 40, left associativity).
Section Basic.
Context {T:Type} {gt:Group T}.
Lemma undoL (a b:T) : revg a ∙ (a ∙ b) = b.
Proof. rewrite <-assoc, cancelL, left1. reflexivity. Qed.
Lemma undoR (a b:T) : a ∙ (revg a ∙ b) = b.
Proof. rewrite <-assoc, cancelR, left1. reflexivity. Qed.
Lemma reciprocal (a b:T) (h:a ∙ b = one) : revg a=b.
Proof. rewrite <- (right1 (revg a)), <-h, undoL. reflexivity. Qed.
Lemma rev_prod (a b:T) : revg (a ∙ b)=revg b ∙ revg a.
Proof. apply reciprocal. rewrite assoc, undoR, cancelR. reflexivity. Qed.
Lemma rev_rev (a:T) : revg (revg a)=a.
Proof. apply reciprocal, cancelL. Qed.
End Basic.

Context {G K V:Type} {gg:Group G} {gk:Group K}.
Variable rho:G -> K.
Hypothesis map_one : rho one = one.
Hypothesis map_mul : forall a b, rho (a ∙ b) = rho a ∙ rho b.
Lemma map_inv (a:G) : rho (revg a) = revg (rho a).
Proof. symmetry. apply reciprocal. rewrite <-map_mul,cancelR,map_one. reflexivity. Qed.
Local Ltac reduce_group :=
  repeat first [rewrite map_mul|rewrite map_inv|rewrite map_one|rewrite rev_prod|rewrite rev_rev];
  repeat rewrite assoc;
  repeat first [rewrite undoL|rewrite undoR|rewrite cancelL|rewrite cancelR|rewrite left1|rewrite right1];
  reflexivity.
Variable A B:K.
Definition record (x:G) := A ∙ rho x ∙ B.
Definition edge (p e q s:G) := record (p ∙ e ∙ s) ∙ revg (record (q ∙ s)).

Theorem decode (p e q s:G) :
  edge p e q s = A ∙ rho (p ∙ e ∙ revg q) ∙ revg A.
Proof. unfold edge,record. reduce_group. Qed.

Theorem reverse_edge (p e q s t:G) :
  edge q (revg e) p t = revg (edge p e q s).
Proof. rewrite !decode. reduce_group. Qed.

Theorem join (p e q f r s t u:G) :
  edge p e q s ∙ edge q f r t = edge p (e ∙ f) r u.
Proof. rewrite !decode. reduce_group. Qed.

Variable P S:V -> G.
Fixpoint finish (x:V) (w:list (G * V)) : V :=
  match w with
  | [] => x
  | (_,y)::rest => finish y rest
  end.
Fixpoint actual (w:list (G * V)) : G :=
  match w with
  | [] => one
  | (e,_)::rest => e ∙ actual rest
  end.
Fixpoint readPath (x:V) (w:list (G * V)) : K :=
  match w with
  | [] => one
  | (e,y)::rest => edge (P x) e (P y) (S y) ∙ readPath y rest
  end.

Theorem telescope (x:V) (w:list (G * V)) :
  readPath x w = A ∙ rho (P x ∙ actual w ∙ revg (P (finish x w))) ∙ revg A.
Proof.
  revert x. induction w as [|[e y] w IH]; intro x; cbn [finish actual readPath].
  - reduce_group.
  - rewrite IH,decode. reduce_group.
Qed.
Theorem closed (x:V) (w:list (G * V)) (loop:finish x w=x) :
  readPath x w = (A ∙ rho (P x)) ∙ rho (actual w) ∙ revg (A ∙ rho (P x)).
Proof. rewrite telescope,loop. reduce_group. Qed.

Theorem read_loop {D:Type} (tr:K -> D)
    (cyclic:forall g h, tr (g ∙ h ∙ revg g) = tr h)
    (x:V) (w:list (G * V)) (loop:finish x w=x) :
  tr (readPath x w) = tr (rho (actual w)).
Proof. rewrite (closed x w loop),cyclic. reflexivity. Qed.
End Travel.

(* Pointwise realization in the real quaternion basis. *)
Open Scope R_scope.
Record Q := q {r:R; i:R; j:R; k:R}.
Definition mul (x y:Q) : Q := q
  (r x*r y-i x*i y-j x*j y-k x*k y)
  (r x*i y+i x*r y+j x*k y-k x*j y)
  (r x*j y-i x*k y+j x*r y+k x*i y)
  (r x*k y+i x*j y-j x*i y+k x*r y).
Definition left (x:Q) := mul x.
Definition trace4 (F:Q->Q) :=
 r (F (q 1 0 0 0)) + i (F (q 0 1 0 0)) + j (F (q 0 0 1 0)) + k (F (q 0 0 0 1)).

Theorem left_action (x y v:Q) : left (mul x y) v = left x (left y v).
Proof. unfold left,mul. cbn. f_equal; ring. Qed.
Theorem left_trace (x:Q) : trace4 (left x) = 4*r x.
Proof. unfold trace4,left,mul. cbn. ring. Qed.

Print Assumptions decode.
Print Assumptions reverse_edge.
Print Assumptions join.
Print Assumptions telescope.
Print Assumptions closed.
Print Assumptions read_loop.
Print Assumptions left_action.
Print Assumptions left_trace.
