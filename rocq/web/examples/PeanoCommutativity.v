(* The PEANO preset interpreted over inductive naturals. *)
Fixpoint plusR (x y : nat) {struct y} : nat :=
  match y with
  | O => x
  | S k => S (plusR x k)
  end.

Lemma law0 : forall X : nat, X = (plusR O X).
Proof.
  intros X; induction X as [|X IH].
  - cbn; reflexivity.
  - cbn; rewrite <- IH; reflexivity.
Qed.

Lemma law13 : forall X Y : nat, (S (plusR X Y)) = (plusR (S X) Y).
Proof.
  intros X Y; induction Y as [|Y IH].
  - cbn; reflexivity.
  - cbn; rewrite <- IH; reflexivity.
Qed.

Lemma law4 : forall X Y : nat, (plusR X Y) = (plusR Y X).
Proof.
  intros X Y; induction Y as [|Y IH].
  - cbn; rewrite <- law0; cbn; reflexivity.
  - cbn; rewrite <- law13; cbn; rewrite <- IH; reflexivity.
Qed.

Print Assumptions law4.
