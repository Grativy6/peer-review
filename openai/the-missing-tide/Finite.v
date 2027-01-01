From Stdlib Require Import ZArith Lia.
Open Scope Z_scope.

(* Signed Pascal rows restricted to positive nodes. The row of order p
   kills powers 1 through p−1, but keeps the constant and the power p. *)
Fixpoint weight (p i:nat) {struct p} : Z :=
  match p, i with
  | O, O => 1
  | S _, O => 1
  | O, S _ => 0
  | S k, S j => weight k (S j) - weight k j
  end.

Fixpoint samples (p:nat) (f:nat -> Z) (x n:nat) {struct n} : Z :=
  match n with
  | O => 0
  | S k => samples p f x k + weight p (S k) * f (x + S k)%nat
  end.

Fixpoint diff (p:nat) (f:nat -> Z) (x:nat) {struct p} : Z :=
  match p with
  | O => f x
  | S k => diff k f x - diff k f (S x)
  end.

Fixpoint mon (j x:nat) {struct j} : Z :=
  match j with
  | O => 1
  | S k => mon k x * Z.of_nat x
  end.

Local Lemma outside (p i:nat) (h:(p<i)%nat) : weight p i = 0.
Proof.
  revert i h. induction p as [|p ih]; intros [|i] h; try lia.
  - reflexivity.
  - cbn [weight]. rewrite (ih (S i)), (ih i); lia.
Qed.

Local Lemma step (p n:nat) (f:nat->Z) (x:nat) :
  samples (S p) f x (S n) =
  samples p f x (S n) - (f (S x) + samples p f (S x) n).
Proof.
  induction n as [|n ih].
  - cbn [samples weight]. rewrite Nat.add_1_r.
    replace (weight p O) with 1 by (destruct p; reflexivity). ring.
  - change (samples (S p) f x (S n) +
      (weight p (S (S n)) - weight p (S n))*f (x + S (S n))%nat =
      samples p f x (S n) + weight p (S (S n))*f (x + S (S n))%nat -
       (f (S x) + (samples p f (S x) n + weight p (S n)*f (S x + S n)%nat))).
    rewrite ih. replace (x + S (S n))%nat with (S x + S n)%nat by lia. ring.
Qed.

Theorem stencil (p:nat) (f:nat->Z) (x:nat) :
  diff p f x = f x + samples p f x p.
Proof.
  revert x. induction p as [|p ih]; intro x.
  - cbn [diff samples]. ring.
  - cbn [diff]. rewrite !ih, step.
    cbn [samples]. rewrite (outside p (S p) ltac:(lia)). ring.
Qed.

Theorem product_rule (p:nat) (f:nat->Z) (x:nat) :
  diff (S p) (fun i => f i * Z.of_nat i) x =
    diff (S p) f x * Z.of_nat x - diff p f (S x) * (Z.of_nat p+1).
Proof.
  revert x. induction p as [|p ih]; intro x.
  - cbn [diff]. rewrite Nat2Z.inj_succ. change (Z.of_nat O) with 0. ring.
  - change (diff (S p) (fun i => f i * Z.of_nat i) x -
      diff (S p) (fun i => f i * Z.of_nat i) (S x) =
      (diff (S p) f x - diff (S p) f (S x))*Z.of_nat x -
      diff (S p) f (S x)*(Z.of_nat (S p)+1)).
    rewrite !ih, !Nat2Z.inj_succ. cbn [diff]. ring.
Qed.

Theorem vanishes (j p x:nat) (h:(j<p)%nat) : diff p (mon j) x = 0.
Proof.
  revert p x h. induction j as [|j ih].
  - intros p. induction p as [|p hp]; intros x h; [lia|].
    destruct p as [|p]. reflexivity.
    change (diff (S p) (mon O) x - diff (S p) (mon O) (S x) = 0).
    rewrite !hp; lia.
  - intros [|p] x h; [lia|].
    change (diff (S p) (fun i => mon j i * Z.of_nat i) x = 0).
    rewrite product_rule, (ih (S p) x), (ih p (S x)); lia.
Qed.

Theorem total (p:nat) (h:(0<p)%nat) : samples p (mon O) O p = -1.
Proof.
  pose proof (stencil p (mon O) O) as e.
  rewrite (vanishes O p O h) in e. change (mon O O) with 1 in e. lia.
Qed.

Theorem annihilates (p j:nat) (hj:(0<j)%nat) (h:(j<p)%nat) :
  samples p (mon j) O p = 0.
Proof.
  pose proof (stencil p (mon j) O) as e.
  rewrite (vanishes j p O h) in e. destruct j; [lia|].
  change (mon (S j) O) with (mon j O * 0) in e. lia.
Qed.

Local Lemma diagonal (p x:nat) : diff p (mon p) x <> 0.
Proof.
  revert x. induction p as [|p ih]; intro x.
  - change (1<>0). lia.
  - change (diff (S p) (fun i => mon p i * Z.of_nat i) x <> 0).
    rewrite product_rule, (vanishes p (S p) x ltac:(lia)).
    specialize (ih (S x)). nia.
Qed.

Theorem separates (p:nat) (h:(0<p)%nat) : samples p (mon p) O p <> 0.
Proof.
  pose proof (diagonal p O) as e. rewrite stencil in e. destruct p; [lia|].
  change (mon (S p) O) with (mon p O * 0) in e. lia.
Qed.

Print Assumptions stencil.
Print Assumptions product_rule.
Print Assumptions vanishes.
Print Assumptions total.
Print Assumptions annihilates.
Print Assumptions separates.
