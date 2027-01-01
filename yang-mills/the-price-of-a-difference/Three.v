From Stdlib Require Import Reals Lra.
Open Scope R_scope.
Theorem middle (V D B G H U:R)
    (hv : 0 < V) (d0 : 0 <= D) (start : D <= G)
    (cs : G^2 <= V*H) (forget : H <= U) (finish : 2*U <= V+B) :
    (D/V)^2 <= H/V /\ H/V <= (1+B/V)/2.
Proof.
 split.
 - replace ((D/V)^2) with (D^2 / V^2) by (field; lra).
   replace (H/V) with (V*H / V^2) by (field; lra).
   unfold Rdiv. apply Rmult_le_compat_r; [apply Rlt_le, Rinv_0_lt_compat; nra | nra].
 - replace ((1+B/V)/2) with (((V+B)/2) / V) by (field; lra).
   unfold Rdiv. apply Rmult_le_compat_r; [apply Rlt_le, Rinv_0_lt_compat; lra | lra].
Qed.
Theorem pass_back (r h q b:R) (lo:r^2 <= h) (test:h <= q)
    (cap:q <= b^2) (p:0 <= b) : r <= b.
Proof. nra. Qed.
Theorem pass_forward (r h b:R) (hi:h <= (1+r)/2) (cap:r <= b^2) :
    h <= (1+b^2)/2.
Proof. lra. Qed.
Print Assumptions middle.
Print Assumptions pass_back.
Print Assumptions pass_forward.
