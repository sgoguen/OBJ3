(* The PEANO preset interpreted over inductive naturals. *)
Fixpoint plusR (x y : nat) {struct y} : nat :=
  match y with
  | O => x
  | S k => S (plusR x k)
  end.

Lemma law29 : forall X Y Z : nat, (plusR X (plusR Y Z)) = (plusR (plusR X Y) Z).
Proof.
  intros X Y Z; induction Z as [|Z IH].
  - cbn; reflexivity.
  - cbn; rewrite <- IH; reflexivity.
Qed.

Lemma law13 : forall X Y : nat, (S (plusR X Y)) = (plusR (S X) Y).
Proof.
  intros X Y; induction Y as [|Y IH].
  - cbn; reflexivity.
  - cbn; rewrite <- IH; reflexivity.
Qed.

Lemma law14 : forall X Y : nat, (plusR X Y) = (plusR O (plusR Y X)).
Proof.
  intros X Y; induction X as [|X IH].
  - cbn; reflexivity.
  - cbn; rewrite <- law13; cbn; rewrite <- IH; reflexivity.
Qed.

Lemma law51 : forall X Y Z : nat, (plusR X (plusR Y Z)) = (plusR (plusR Z Y) X).
Proof.
  intros X Y Z; induction X as [|X IH].
  - cbn; rewrite <- law14; cbn; reflexivity.
  - cbn; rewrite <- law13; cbn; rewrite <- IH; reflexivity.
Qed.

Lemma law56 : forall X Y Z : nat, (plusR (plusR X Y) Z) = (plusR (plusR Z Y) X).
Proof.
  intros X Y Z; transitivity (plusR X (plusR Y Z)).
  - symmetry; exact (law29 X Y Z).
  - exact (law51 X Y Z).
Qed.
Print Assumptions law56.
