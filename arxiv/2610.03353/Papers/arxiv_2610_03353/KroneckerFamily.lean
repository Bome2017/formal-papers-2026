module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Dawid E. Kędzierski, Piotr Krasoń,
"Compatible Bases and Actuator Scheduling", arXiv:2610.03353 (v2),
https://arxiv.org/abs/2610.03353. Original paper copyright (c) 2026 Dawid E. Kędzierski,
Piotr Krasoń, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Papers.arxiv_2610_03353.ActuatorScheduling

/-!
# Kronecker-Product Exponential-Separation Family

This module formalizes the structured Kronecker-product control family and its reachability,
tail-rank, block-quota, trimming, and compatible-schedule structure from Section 10 of
Dawid E. Kędzierski and Piotr Krasoń, *"Compatible Bases and Actuator Scheduling"*
(`arXiv:2610.03353v2`).

Building on the three-dimensional system $(A_0, G_0)$ of Section 9 (`Matrix.threeDimExampleA`,
`Matrix.threeDimExampleG`), for every integer $m \ge 0$ one forms the $3m \times 3m$ matrices
$$A_m = I_m \otimes A_0, \qquad \widetilde{G}_m = I_m \otimes G_0$$
on $V = L^{3m} = V_1 \oplus \cdots \oplus V_m$, and reorders the columns of $\widetilde{G}_m$ by
the actuator-type permutation
$$\pi_m = (1, 4, \ldots, 3m-2,\; 2, 5, \ldots, 3m-1,\; 3, 6, \ldots, 3m)$$
so that all $m$ type-$1$ actuators appear first, followed by all $m$ type-$2$ actuators, and
finally all $m$ type-$3$ actuators. Over horizon $N = 3$ with slot blocks $B_j = A_m^{3-j} G_m$,
we prove:
- **Direct-sum reduction**: column `(t, r)` of $B_j$ equals the embedding into the $r$-th summand
  $V_r = \mathrm{Span}\{e_{r,1}, e_{r,2}, e_{r,3}\}$ of column `t` of the base reachability block
  $A_0^{3-j} G_0$, yielding the explicit summand directions $g_{r,t}$, $A_m g_{r,t}$, and
  $A_m^2 g_{r,t}$ and nonvanishing of every actuator column across all three slots.
- **Tail column spaces, rank profile, quotas, and trimming**: $W_2 = L^{3m}$,
  $W_3 = \mathrm{Span}\{e_{r,1}, e_{r,2} : 1 \le r \le m\} = \{v \in L^{3m} : \forall r,\,
  v_{r,3} = 0\}$, tail rank profile $(w_1, w_2, w_3) = (3m, 3m, 2m)$, full block rank $3m$,
  intrinsic block quotas $(r_1, r_2, r_3) = (0, m, 2m)$, and trimming level $k_0 = 1$ (1-based
  $k_0 = 2$) whenever $m \ge 1$.
- **Canonical compatible schedule**: the type-structured single-use schedule assigning type-$1$ and
  type-$3$ actuators to the final slot and type-$2$ actuators to the middle slot forms a compatible
  basis of representatives and preserves the complete reachability profile for every $m$.

## Main declarations

- `Matrix.expSepBlockLocalEquiv`, `Matrix.expSepTypeBlockEquiv`, `Matrix.expSepColPerm`:
  block-local coordinates `(r, t) ↦ 3 * r + t`, actuator-type coordinates `(t, r) ↦ t * m + r`,
  and the column permutation $\pi_m$ ordering actuators by type.
- `Matrix.expSepBasisVec`, `Matrix.expSepEmbed`, `Matrix.linearIndependent_expSepBasisVec`:
  direct-sum basis vectors $e_{r,t} \in L^{3m}$ and summand embeddings $L^3 \to V_r \le L^{3m}$.
- `Matrix.expSepA`, `Matrix.expSepTildeG`, `Matrix.expSepG`, `Matrix.expSepBlocks`:
  Kronecker state matrix $A_m = I_m \otimes A_0$, unpermuted input matrix
  $\widetilde{G}_m = I_m \otimes G_0$, type-ordered input matrix $G_m$, and horizon-$3$ slot blocks
  $B_j = A_m^{3-j} G_m$.
- `Matrix.expSepA_pow_mul_expSepTildeG`, `Matrix.col_expSepBlocks_typeBlock`:
  Kronecker power-product identity and master reduction of the columns of $B_j$ to the 3D base
  system inside each summand $V_r$.
- `Matrix.tailColSpace_expSepBlocks_one`, `Matrix.tailColSpace_expSepBlocks_two`,
  `Matrix.tailRankProfile_expSepBlocks`, `Matrix.rank_blockConcat_expSepBlocks`,
  `Matrix.blockQuota_expSepBlocks`, `Matrix.trimLevel_expSepBlocks`:
  tail subspaces, tail rank profile $(3m, 3m, 2m)$, block quotas $(0, m, 2m)$, and trimming level.
- `Matrix.expSepScheduleGood`, `Matrix.isCompatibleRepBasis_expSepScheduleGood`,
  `Matrix.isReachabilityProfilePreserving_expSepScheduleGood`:
  canonical compatible and reachability-profile preserving schedule for the Kronecker family.

## Source correspondence

- Section 10 (`\label{sec:exponential-family}`, Proposition 10.1
  `\label{prop:exponential-separation}`, lines 1555–1620):
  - Coordinate indexing and column permutation $\pi_m$ (lines 1563–1571):
    `Matrix.expSepBlockLocalEquiv`, `Matrix.expSepTypeBlockEquiv`, `Matrix.expSepColPerm`,
    `Matrix.expSepColPerm_typeBlock`, `Matrix.expSepColPerm_val`,
    `Matrix.expSepColPerm_phase0`, `Matrix.expSepColPerm_phase1`, `Matrix.expSepColPerm_phase2`.
  - Direct-sum decomposition $V = V_1 \oplus \cdots \oplus V_m$ and Kronecker matrices
    $A_m, \widetilde{G}_m, G_m, B_j$ (lines 1557–1608):
    `Matrix.expSepBasisVec`, `Matrix.linearIndependent_expSepBasisVec`, `Matrix.expSepEmbed`,
    `Matrix.expSepA`, `Matrix.expSepTildeG`, `Matrix.expSepG`, `Matrix.expSepBlocks`,
    `Matrix.expSepA_pow_mul_expSepTildeG`, `Matrix.col_expSepBlocks_typeBlock`,
    `Matrix.col_expSepBlocks_two_type0`, `Matrix.col_expSepBlocks_one_type0`,
    `Matrix.col_expSepBlocks_zero_type0`, `Matrix.col_expSepBlocks_two_type1`,
    `Matrix.col_expSepBlocks_one_type1`, `Matrix.col_expSepBlocks_zero_type1`,
    `Matrix.col_expSepBlocks_two_type2`, `Matrix.col_expSepBlocks_one_type2`,
    `Matrix.col_expSepBlocks_zero_type2`.
  - Tail column spaces, tail rank profile $(3m, 3m, 2m)$, block quotas $(0, m, 2m)$, trimming level
    $k_0 = 2$ (0-based `1`), and compatible schedule (lines 1573–1578, 1610–1620, 1705–1709):
    `Matrix.tailColSpace_expSepBlocks_one`, `Matrix.tailColSpace_expSepBlocks_two`,
    `Matrix.mem_tailColSpace_expSepBlocks_two_iff`, `Matrix.coe_tailColSpace_expSepBlocks_two`,
    `Matrix.tailRankProfile_expSepBlocks`, `Matrix.rank_blockConcat_expSepBlocks`,
    `Matrix.blockQuota_expSepBlocks`, `Matrix.trimLevel_expSepBlocks`,
    `Matrix.expSepScheduleGood`, `Matrix.isCompatibleRepBasis_expSepScheduleGood`,
    `Matrix.isReachabilityProfilePreserving_expSepScheduleGood`.

-/

@[expose] public section

namespace Papers.arxiv_2610_03353

open Matrix

open scoped Kronecker

/-! ### Coordinate equivalences and actuator-type column permutation -/

section Coordinates

/-- Block-local coordinate equivalence `(r, t) ↦ 3 * r + t` identifying `Fin m × Fin 3` with
`Fin (3 * m)` so that the $r$-th three-dimensional summand $V_r$ occupies consecutive coordinates
`3 * r, 3 * r + 1, 3 * r + 2`. -/
def expSepBlockLocalEquiv (m : ℕ) : Fin m × Fin 3 ≃ Fin (3 * m) where
  toFun p := ⟨3 * p.1.val + p.2.val, by omega⟩
  invFun q := (⟨q.val / 3, by omega⟩, ⟨q.val % 3, by omega⟩)
  left_inv := fun ⟨r, t⟩ ↦ by
    ext <;> dsimp <;> omega
  right_inv q := by
    ext
    dsimp
    omega

/-- Definitional characterization of `Matrix.expSepBlockLocalEquiv`. -/
theorem expSepBlockLocalEquiv_def (m : ℕ) :
    expSepBlockLocalEquiv m =
      { toFun := fun p ↦ ⟨3 * p.1.val + p.2.val, by omega⟩
        invFun := fun q ↦ (⟨q.val / 3, by omega⟩, ⟨q.val % 3, by omega⟩)
        left_inv := fun ⟨_, _⟩ ↦ by ext <;> dsimp <;> omega
        right_inv := fun _ ↦ by ext; dsimp; omega } :=
  rfl

/-- Forward evaluation of `Matrix.expSepBlockLocalEquiv`. -/
@[grind =]
theorem expSepBlockLocalEquiv_apply (m : ℕ) (p : Fin m × Fin 3) :
    expSepBlockLocalEquiv m p = ⟨3 * p.1.val + p.2.val, by omega⟩ :=
  rfl

/-- Underlying natural-number value of `Matrix.expSepBlockLocalEquiv m p`. -/
@[simp, grind =]
theorem val_expSepBlockLocalEquiv (m : ℕ) (p : Fin m × Fin 3) :
    (expSepBlockLocalEquiv m p).val = 3 * p.1.val + p.2.val :=
  rfl

/-- Inverse evaluation of `Matrix.expSepBlockLocalEquiv`. -/
@[simp, grind =]
theorem expSepBlockLocalEquiv_symm_apply (m : ℕ) (q : Fin (3 * m)) :
    (expSepBlockLocalEquiv m).symm q = (⟨q.val / 3, by omega⟩, ⟨q.val % 3, by omega⟩) :=
  rfl

/-- Actuator-type coordinate equivalence `(t, r) ↦ t * m + r` identifying `Fin 3 × Fin m` with
`Fin (3 * m)` so that all $m$ actuators of type `0` appear first, followed by type `1`, and finally
type `2`. -/
def expSepTypeBlockEquiv (m : ℕ) : Fin 3 × Fin m ≃ Fin (3 * m) where
  toFun p := ⟨p.1.val * m + p.2.val, by nlinarith [p.1.isLt, p.2.isLt]⟩
  invFun :=
    match m with
    | 0 => fun q ↦ q.elim0
    | m + 1 => fun q ↦
      (⟨q.val / (m + 1), by
          rw [Nat.div_lt_iff_lt_mul (Nat.succ_pos m)]
          simpa [Nat.mul_comm] using q.isLt⟩,
        ⟨q.val % (m + 1), Nat.mod_lt q.val (Nat.succ_pos m)⟩)
  left_inv := by
    cases m with
    | zero =>
      rintro ⟨_, r⟩
      exact r.elim0
    | succ m =>
      rintro ⟨t, r⟩
      have hdiv : (t.val * (m + 1) + r.val) / (m + 1) = t.val := by
        rw [Nat.mul_comm, Nat.mul_add_div (Nat.succ_pos m),
          Nat.div_eq_of_lt r.isLt, Nat.add_zero]
      have hmod : (t.val * (m + 1) + r.val) % (m + 1) = r.val := by
        rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt r.isLt]
      ext
      · exact hdiv
      · exact hmod
  right_inv := by
    cases m with
    | zero =>
      intro q
      exact q.elim0
    | succ m =>
      intro q
      ext
      dsimp
      have hdm := Nat.div_add_mod q.val (m + 1)
      linarith

/-- Definitional characterization of `Matrix.expSepTypeBlockEquiv`. -/
theorem expSepTypeBlockEquiv_def (m : ℕ) (p : Fin 3 × Fin m) :
    expSepTypeBlockEquiv m p = ⟨p.1.val * m + p.2.val, by nlinarith [p.1.isLt, p.2.isLt]⟩ :=
  rfl

/-- Forward evaluation of `Matrix.expSepTypeBlockEquiv`. -/
@[grind =]
theorem expSepTypeBlockEquiv_apply (m : ℕ) (p : Fin 3 × Fin m) :
    expSepTypeBlockEquiv m p = ⟨p.1.val * m + p.2.val, by nlinarith [p.1.isLt, p.2.isLt]⟩ :=
  rfl

/-- Underlying natural-number value of `Matrix.expSepTypeBlockEquiv m p`. -/
@[simp, grind =]
theorem val_expSepTypeBlockEquiv (m : ℕ) (p : Fin 3 × Fin m) :
    (expSepTypeBlockEquiv m p).val = p.1.val * m + p.2.val :=
  rfl

/-- Inverse evaluation of `Matrix.expSepTypeBlockEquiv` when `m ≠ 0`. -/
@[simp, grind =]
theorem expSepTypeBlockEquiv_symm_apply (m : ℕ) [NeZero m] (q : Fin (3 * m)) :
    (expSepTypeBlockEquiv m).symm q =
      (⟨q.val / m, by
          rw [Nat.div_lt_iff_lt_mul (Nat.pos_of_ne_zero (NeZero.ne m))]
          simpa [Nat.mul_comm] using q.isLt⟩,
        ⟨q.val % m, Nat.mod_lt q.val (Nat.pos_of_ne_zero (NeZero.ne m))⟩) := by
  cases m with
  | zero => exact (NeZero.ne 0 rfl).elim
  | succ m => rfl

/-- Phase-0 actuator index: `(0, r)` maps to `r.val` in `Fin (3 * m)`. -/
theorem expSepTypeBlockEquiv_zero {m : ℕ} (r : Fin m) :
    expSepTypeBlockEquiv m (0, r) = ⟨r.val, by omega⟩ := by
  ext
  simp

/-- Phase-1 actuator index: `(1, r)` maps to `m + r.val` in `Fin (3 * m)`. -/
theorem expSepTypeBlockEquiv_one {m : ℕ} (r : Fin m) :
    expSepTypeBlockEquiv m (1, r) = ⟨m + r.val, by omega⟩ := by
  ext
  simp

/-- Phase-2 actuator index: `(2, r)` maps to `2 * m + r.val` in `Fin (3 * m)`. -/
theorem expSepTypeBlockEquiv_two {m : ℕ} (r : Fin m) :
    expSepTypeBlockEquiv m (2, r) = ⟨2 * m + r.val, by omega⟩ := by
  ext
  simp

/-- Column permutation $\pi_m = (1, 4, \ldots, 3m-2,\; 2, 5, \ldots, 3m-1,\; 3, 6, \ldots, 3m)$
translating type-major actuator indices into block-local Kronecker column indices. -/
def expSepColPerm (m : ℕ) : Equiv.Perm (Fin (3 * m)) :=
  (expSepTypeBlockEquiv m).symm.trans
    ((Equiv.prodComm (Fin 3) (Fin m)).trans (expSepBlockLocalEquiv m))

/-- Definitional characterization of `Matrix.expSepColPerm`. -/
theorem expSepColPerm_def (m : ℕ) :
    expSepColPerm m =
      (expSepTypeBlockEquiv m).symm.trans
        ((Equiv.prodComm (Fin 3) (Fin m)).trans (expSepBlockLocalEquiv m)) :=
  rfl

/-- `Matrix.expSepColPerm` maps the `r`-th actuator of type `t` to local coordinate `t` of block
`r`. -/
@[simp, grind =]
theorem expSepColPerm_typeBlock (m : ℕ) (t : Fin 3) (r : Fin m) :
    expSepColPerm m (expSepTypeBlockEquiv m (t, r)) = expSepBlockLocalEquiv m (r, t) := by
  simp [expSepColPerm_def]

/-- Inverse of `Matrix.expSepColPerm` on block-local coordinates. -/
@[simp, grind =]
theorem expSepColPerm_symm_blockLocal (m : ℕ) (r : Fin m) (t : Fin 3) :
    (expSepColPerm m).symm (expSepBlockLocalEquiv m (r, t)) = expSepTypeBlockEquiv m (t, r) := by
  simp [expSepColPerm_def]

/-- Explicit modular-arithmetic formula for `Matrix.expSepColPerm` when `m ≠ 0`. -/
theorem expSepColPerm_val (m : ℕ) [NeZero m] (i : Fin (3 * m)) :
    (expSepColPerm m i).val = 3 * (i.val % m) + i.val / m := by
  simp [expSepColPerm_def]

/-- Evaluation of `Matrix.expSepColPerm` on the first phase `0 ≤ i < m` (type-1 actuators). -/
theorem expSepColPerm_phase0 {m : ℕ} (r : Fin m) :
    expSepColPerm m ⟨r.val, by omega⟩ = ⟨3 * r.val, by omega⟩ := by
  rw [← expSepTypeBlockEquiv_zero r, expSepColPerm_typeBlock, expSepBlockLocalEquiv_apply]
  ext
  simp

/-- Evaluation of `Matrix.expSepColPerm` on the second phase `m ≤ i < 2m` (type-2 actuators). -/
theorem expSepColPerm_phase1 {m : ℕ} (r : Fin m) :
    expSepColPerm m ⟨m + r.val, by omega⟩ = ⟨3 * r.val + 1, by omega⟩ := by
  rw [← expSepTypeBlockEquiv_one r, expSepColPerm_typeBlock, expSepBlockLocalEquiv_apply]
  ext
  simp

/-- Evaluation of `Matrix.expSepColPerm` on the third phase `2m ≤ i < 3m` (type-3 actuators). -/
theorem expSepColPerm_phase2 {m : ℕ} (r : Fin m) :
    expSepColPerm m ⟨2 * m + r.val, by omega⟩ = ⟨3 * r.val + 2, by omega⟩ := by
  rw [← expSepTypeBlockEquiv_two r, expSepColPerm_typeBlock, expSepBlockLocalEquiv_apply]
  ext
  simp

end Coordinates

/-! ### Direct-sum basis vectors, summand embeddings, and Kronecker matrices -/

section KroneckerSystem

/-- Standard direct-sum basis vector $e_{r, t} \in L^{3m}$ supported at block-local coordinate
`expSepBlockLocalEquiv m (r, t)` of the $r$-th three-dimensional summand $V_r$. -/
def expSepBasisVec (L : Type*) [Field L] {m : ℕ} (r : Fin m) (t : Fin 3) : Fin (3 * m) → L :=
  fun q ↦ if q = expSepBlockLocalEquiv m (r, t) then 1 else 0

/-- Definitional characterization of `Matrix.expSepBasisVec`. -/
theorem expSepBasisVec_def (L : Type*) [Field L] {m : ℕ} (r : Fin m) (t : Fin 3) :
    expSepBasisVec L r t = fun q ↦ if q = expSepBlockLocalEquiv m (r, t) then 1 else 0 :=
  rfl

/-- Evaluation of `Matrix.expSepBasisVec` at block-local coordinate `(r', t')`. -/
@[simp, grind =]
theorem expSepBasisVec_apply_blockLocal (L : Type*) [Field L] {m : ℕ} (r r' : Fin m)
    (t t' : Fin 3) :
    expSepBasisVec L r t (expSepBlockLocalEquiv m (r', t')) =
      if r' = r ∧ t' = t then 1 else 0 := by
  rw [expSepBasisVec_def]
  simp only [(expSepBlockLocalEquiv m).injective.eq_iff, Prod.mk.injEq]

/-- The family of all $3m$ vectors $e_{r, t}$ (`(r, t) : Fin m × Fin 3`) is linearly independent
over `L`. -/
theorem linearIndependent_expSepBasisVec (L : Type*) [Field L] (m : ℕ) :
    LinearIndependent L (fun p : Fin m × Fin 3 ↦ expSepBasisVec L p.1 p.2) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc ⟨r, t⟩
  have hval := congrFun hc (expSepBlockLocalEquiv m (r, t))
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, Fintype.sum_prod_type,
    expSepBasisVec_apply_blockLocal] at hval
  have hsum :
      (∑ x : Fin m, ∑ y : Fin 3, c (x, y) * if r = x ∧ t = y then (1 : L) else 0) = c (r, t) := by
    rw [Finset.sum_eq_single r]
    · rw [Finset.sum_eq_single t]
      · simp
      · intro y _ hy
        simp [Ne.symm hy]
      · intro hnot
        exact (hnot (Finset.mem_univ t)).elim
    · intro x _ hx
      refine Finset.sum_eq_zero fun y _ ↦ ?_
      simp [Ne.symm hx]
    · intro hnot
      exact (hnot (Finset.mem_univ r)).elim
  rwa [hsum] at hval

/-- Every direct-sum basis vector `Matrix.expSepBasisVec L r t` is nonzero. -/
theorem expSepBasisVec_ne_zero (L : Type*) [Field L] {m : ℕ} (r : Fin m) (t : Fin 3) :
    expSepBasisVec L r t ≠ 0 :=
  (linearIndependent_expSepBasisVec L m).ne_zero (r, t)

/-- Canonical linear embedding of $L^3$ into the $r$-th three-dimensional summand
$V_r = \mathrm{Span}\{e_{r,1}, e_{r,2}, e_{r,3}\} \le L^{3m}$. -/
def expSepEmbed (L : Type*) [Field L] {m : ℕ} (r : Fin m) (v : Fin 3 → L) : Fin (3 * m) → L :=
  v 0 • expSepBasisVec L r 0 + v 1 • expSepBasisVec L r 1 + v 2 • expSepBasisVec L r 2

/-- Definitional characterization of `Matrix.expSepEmbed`. -/
theorem expSepEmbed_def (L : Type*) [Field L] {m : ℕ} (r : Fin m) (v : Fin 3 → L) :
    expSepEmbed L r v =
      v 0 • expSepBasisVec L r 0 + v 1 • expSepBasisVec L r 1 + v 2 • expSepBasisVec L r 2 :=
  rfl

/-- Evaluation of `Matrix.expSepEmbed` in block-local coordinates. -/
@[simp, grind =]
theorem expSepEmbed_apply_blockLocal (L : Type*) [Field L] {m : ℕ} (r r' : Fin m) (v : Fin 3 → L)
    (t : Fin 3) :
    expSepEmbed L r v (expSepBlockLocalEquiv m (r', t)) = if r' = r then v t else 0 := by
  rw [expSepEmbed_def]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, expSepBasisVec_apply_blockLocal]
  by_cases hr : r' = r <;> fin_cases t <;> simp [hr]

/-- `Matrix.expSepEmbed` maps the zero vector to zero. -/
@[simp, grind =]
theorem expSepEmbed_zero (L : Type*) [Field L] {m : ℕ} (r : Fin m) :
    expSepEmbed L r 0 = 0 := by
  simp [expSepEmbed_def]

/-- `Matrix.expSepEmbed` preserves vector addition. -/
@[simp, grind =]
theorem expSepEmbed_add (L : Type*) [Field L] {m : ℕ} (r : Fin m) (u v : Fin 3 → L) :
    expSepEmbed L r (u + v) = expSepEmbed L r u + expSepEmbed L r v := by
  ext q
  rw [← (expSepBlockLocalEquiv m).apply_symm_apply q]
  rcases (expSepBlockLocalEquiv m).symm q with ⟨r', t⟩
  by_cases hr : r' = r <;> simp [hr]

/-- `Matrix.expSepEmbed` commutes with scalar multiplication. -/
@[simp, grind =]
theorem expSepEmbed_smul (L : Type*) [Field L] {m : ℕ} (r : Fin m) (c : L) (v : Fin 3 → L) :
    expSepEmbed L r (c • v) = c • expSepEmbed L r v := by
  ext q
  rw [← (expSepBlockLocalEquiv m).apply_symm_apply q]
  rcases (expSepBlockLocalEquiv m).symm q with ⟨r', t⟩
  by_cases hr : r' = r <;> simp [hr]

/-- `Matrix.expSepEmbed` commutes with negation. -/
@[simp, grind =]
theorem expSepEmbed_neg (L : Type*) [Field L] {m : ℕ} (r : Fin m) (v : Fin 3 → L) :
    expSepEmbed L r (-v) = -expSepEmbed L r v := by
  ext q
  rw [← (expSepBlockLocalEquiv m).apply_symm_apply q]
  rcases (expSepBlockLocalEquiv m).symm q with ⟨r', t⟩
  by_cases hr : r' = r <;> simp [hr]

/-- `Matrix.expSepEmbed` preserves subtraction. -/
@[simp, grind =]
theorem expSepEmbed_sub (L : Type*) [Field L] {m : ℕ} (r : Fin m) (u v : Fin 3 → L) :
    expSepEmbed L r (u - v) = expSepEmbed L r u - expSepEmbed L r v := by
  rw [sub_eq_add_neg, expSepEmbed_add, expSepEmbed_neg, ← sub_eq_add_neg]

/-- Injectivity of the $r$-th summand embedding `Matrix.expSepEmbed L r`. -/
theorem expSepEmbed_injective (L : Type*) [Field L] {m : ℕ} (r : Fin m) :
    Function.Injective (expSepEmbed L r) := by
  intro u v huv
  ext t
  simpa using congrFun huv (expSepBlockLocalEquiv m (r, t))

/-- `Matrix.expSepEmbed L r v` vanishes if and only if `v = 0`. -/
@[simp, grind =]
theorem expSepEmbed_eq_zero_iff {L : Type*} [Field L] {m : ℕ} {r : Fin m} {v : Fin 3 → L} :
    expSepEmbed L r v = 0 ↔ v = 0 := by
  constructor
  · intro h
    exact expSepEmbed_injective L r (h.trans (expSepEmbed_zero L r).symm)
  · rintro rfl
    exact expSepEmbed_zero L r

/-- Direct-sum decomposition of any vector `w : Fin (3 * m) → L` into its `m` three-dimensional
summand projections. -/
theorem eq_sum_expSepEmbed (L : Type*) [Field L] {m : ℕ} (w : Fin (3 * m) → L) :
    w = ∑ r : Fin m, expSepEmbed L r (fun t ↦ w (expSepBlockLocalEquiv m (r, t))) := by
  ext q
  rw [← (expSepBlockLocalEquiv m).apply_symm_apply q]
  rcases (expSepBlockLocalEquiv m).symm q with ⟨r', t⟩
  simp only [Finset.sum_apply, expSepEmbed_apply_blockLocal]
  rw [Finset.sum_eq_single r']
  · simp
  · intro r _ hr
    simp [Ne.symm hr]
  · intro hnot
    exact (hnot (Finset.mem_univ r')).elim

/-- State transition matrix $A_m = I_m \otimes A_0$ for the $3m$-dimensional Kronecker-product
family, indexed on `Fin (3 * m)` via `Matrix.expSepBlockLocalEquiv`. -/
def expSepA (L : Type*) [Field L] (m : ℕ) : Matrix (Fin (3 * m)) (Fin (3 * m)) L :=
  Matrix.reindex (expSepBlockLocalEquiv m) (expSepBlockLocalEquiv m)
    ((1 : Matrix (Fin m) (Fin m) L) ⊗ₖ threeDimExampleA L)

/-- Definitional characterization of `Matrix.expSepA`. -/
theorem expSepA_def (L : Type*) [Field L] (m : ℕ) :
    expSepA L m =
      Matrix.reindex (expSepBlockLocalEquiv m) (expSepBlockLocalEquiv m)
        ((1 : Matrix (Fin m) (Fin m) L) ⊗ₖ threeDimExampleA L) :=
  rfl

/-- Unpermuted Kronecker actuator matrix $\widetilde{G}_m = I_m \otimes G_0$, indexed on
`Fin (3 * m)` via `Matrix.expSepBlockLocalEquiv`. -/
def expSepTildeG (L : Type*) [Field L] (m : ℕ) : Matrix (Fin (3 * m)) (Fin (3 * m)) L :=
  Matrix.reindex (expSepBlockLocalEquiv m) (expSepBlockLocalEquiv m)
    ((1 : Matrix (Fin m) (Fin m) L) ⊗ₖ threeDimExampleG L)

/-- Definitional characterization of `Matrix.expSepTildeG`. -/
theorem expSepTildeG_def (L : Type*) [Field L] (m : ℕ) :
    expSepTildeG L m =
      Matrix.reindex (expSepBlockLocalEquiv m) (expSepBlockLocalEquiv m)
        ((1 : Matrix (Fin m) (Fin m) L) ⊗ₖ threeDimExampleG L) :=
  rfl

/-- Type-ordered actuator matrix $G_m$ obtained from $\widetilde{G}_m$ by applying the column
permutation `Matrix.expSepColPerm m`. -/
def expSepG (L : Type*) [Field L] (m : ℕ) : Matrix (Fin (3 * m)) (Fin (3 * m)) L :=
  (expSepTildeG L m).submatrix id (expSepColPerm m)

/-- Definitional characterization of `Matrix.expSepG`. -/
theorem expSepG_def (L : Type*) [Field L] (m : ℕ) :
    expSepG L m = (expSepTildeG L m).submatrix id (expSepColPerm m) :=
  rfl

/-- Horizon-$3$ reachability slot blocks $B_j = A_m^{3 - j} G_m$ (0-based $A_m^{2 - j} G_m$,
`j : Fin 3`) for the Kronecker-product family. -/
def expSepBlocks (L : Type*) [Field L] (m : ℕ) :
    Fin 3 → Matrix (Fin (3 * m)) (Fin (3 * m)) L :=
  reachabilitySlotBlock (expSepA L m) (expSepG L m) 3

/-- Definitional characterization of `Matrix.expSepBlocks`. -/
theorem expSepBlocks_def (L : Type*) [Field L] (m : ℕ) :
    expSepBlocks L m = reachabilitySlotBlock (expSepA L m) (expSepG L m) 3 :=
  rfl

/-- Kronecker power identity $A_m^s = I_m \otimes A_0^s$ under `Matrix.expSepBlockLocalEquiv`. -/
theorem expSepA_pow (L : Type*) [Field L] (m s : ℕ) :
    expSepA L m ^ s =
      Matrix.reindex (expSepBlockLocalEquiv m) (expSepBlockLocalEquiv m)
        ((1 : Matrix (Fin m) (Fin m) L) ⊗ₖ (threeDimExampleA L ^ s)) := by
  induction s with
  | zero =>
    simp only [pow_zero, Matrix.one_kronecker_one, Matrix.reindex_apply, Matrix.submatrix_one_equiv]
  | succ s ih =>
    rw [pow_succ, ih, expSepA_def, Matrix.reindex_apply, Matrix.reindex_apply, Matrix.reindex_apply,
      Matrix.submatrix_mul_equiv, ← Matrix.mul_kronecker_mul, one_mul, ← pow_succ]

/-- Kronecker power-product identity $A_m^s \widetilde{G}_m = I_m \otimes (A_0^s G_0)$ under
`Matrix.expSepBlockLocalEquiv`. -/
theorem expSepA_pow_mul_expSepTildeG (L : Type*) [Field L] (m s : ℕ) :
    expSepA L m ^ s * expSepTildeG L m =
      Matrix.reindex (expSepBlockLocalEquiv m) (expSepBlockLocalEquiv m)
        ((1 : Matrix (Fin m) (Fin m) L) ⊗ₖ (threeDimExampleA L ^ s * threeDimExampleG L)) := by
  rw [expSepA_pow, expSepTildeG_def, Matrix.reindex_apply, Matrix.reindex_apply,
    Matrix.reindex_apply, Matrix.submatrix_mul_equiv, ← Matrix.mul_kronecker_mul, one_mul]

/-- Master column reduction: for every slot `j : Fin 3`, actuator type `t : Fin 3`, and summand
`r : Fin m`, column `(t, r)` of `Matrix.expSepBlocks L m j` is the $r$-th summand embedding of
column `t` of the base 3D reachability block. -/
@[simp, grind =]
theorem col_expSepBlocks_typeBlock (L : Type*) [Field L] {m : ℕ} (j : Fin 3) (t : Fin 3)
    (r : Fin m) :
    (expSepBlocks L m j).col (expSepTypeBlockEquiv m (t, r)) =
      expSepEmbed L r
        ((reachabilitySlotBlock (threeDimExampleA L) (threeDimExampleG L) 3 j).col t) := by
  ext q
  rw [← (expSepBlockLocalEquiv m).apply_symm_apply q]
  rcases (expSepBlockLocalEquiv m).symm q with ⟨r', t'⟩
  have hmul :
      (expSepBlocks L m j).col (expSepTypeBlockEquiv m (t, r))
          (expSepBlockLocalEquiv m (r', t')) =
        (expSepA L m ^ (3 - 1 - j.val) * expSepTildeG L m)
          (expSepBlockLocalEquiv m (r', t')) (expSepBlockLocalEquiv m (r, t)) := by
    rw [expSepBlocks_def, Matrix.col_apply, reachabilitySlotBlock_apply, expSepG_def]
    simp [Matrix.mul_apply]
  rw [hmul, expSepA_pow_mul_expSepTildeG, expSepEmbed_apply_blockLocal]
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply,
    Matrix.kroneckerMap_apply, Matrix.one_apply, Matrix.col_apply, reachabilitySlotBlock_apply]
  by_cases hr : r' = r <;> simp [hr]

/-- Type-1 actuator column in block `2` (1-based block $3$): $g_{r,1} = e_{r,1}$. -/
theorem col_expSepBlocks_two_type0 (L : Type*) [Field L] {m : ℕ} (r : Fin m) :
    (expSepBlocks L m 2).col (expSepTypeBlockEquiv m (0, r)) = expSepBasisVec L r 0 := by
  rw [col_expSepBlocks_typeBlock, expSepEmbed_def]
  simp

/-- Type-1 actuator column in block `1` (1-based block $2$): $A_m g_{r,1} = -e_{r,3}$. -/
theorem col_expSepBlocks_one_type0 (L : Type*) [Field L] {m : ℕ} (r : Fin m) :
    (expSepBlocks L m 1).col (expSepTypeBlockEquiv m (0, r)) = -expSepBasisVec L r 2 := by
  rw [col_expSepBlocks_typeBlock, expSepEmbed_def]
  simp

/-- Type-1 actuator column in block `0` (1-based block $1$): $A_m^2 g_{r,1} = -e_{r,2}$. -/
theorem col_expSepBlocks_zero_type0 (L : Type*) [Field L] {m : ℕ} (r : Fin m) :
    (expSepBlocks L m 0).col (expSepTypeBlockEquiv m (0, r)) = -expSepBasisVec L r 1 := by
  rw [col_expSepBlocks_typeBlock, expSepEmbed_def]
  simp

/-- Type-2 actuator column in block `2` (1-based block $3$): $g_{r,2} = e_{r,2}$. -/
theorem col_expSepBlocks_two_type1 (L : Type*) [Field L] {m : ℕ} (r : Fin m) :
    (expSepBlocks L m 2).col (expSepTypeBlockEquiv m (1, r)) = expSepBasisVec L r 1 := by
  rw [col_expSepBlocks_typeBlock, expSepEmbed_def]
  simp

/-- Type-2 actuator column in block `1` (1-based block $2$):
$A_m g_{r,2} = e_{r,1} + e_{r,3}$. -/
theorem col_expSepBlocks_one_type1 (L : Type*) [Field L] {m : ℕ} (r : Fin m) :
    (expSepBlocks L m 1).col (expSepTypeBlockEquiv m (1, r)) =
      expSepBasisVec L r 0 + expSepBasisVec L r 2 := by
  rw [col_expSepBlocks_typeBlock, expSepEmbed_def]
  simp

/-- Type-2 actuator column in block `0` (1-based block $1$):
$A_m^2 g_{r,2} = e_{r,2} - e_{r,3}$. -/
theorem col_expSepBlocks_zero_type1 (L : Type*) [Field L] {m : ℕ} (r : Fin m) :
    (expSepBlocks L m 0).col (expSepTypeBlockEquiv m (1, r)) =
      expSepBasisVec L r 1 - expSepBasisVec L r 2 := by
  rw [col_expSepBlocks_typeBlock, expSepEmbed_def]
  simp [sub_eq_add_neg]

/-- Type-3 actuator column in block `2` (1-based block $3$):
$g_{r,3} = e_{r,1} + e_{r,2}$. -/
theorem col_expSepBlocks_two_type2 (L : Type*) [Field L] {m : ℕ} (r : Fin m) :
    (expSepBlocks L m 2).col (expSepTypeBlockEquiv m (2, r)) =
      expSepBasisVec L r 0 + expSepBasisVec L r 1 := by
  rw [col_expSepBlocks_typeBlock, expSepEmbed_def]
  simp

/-- Type-3 actuator column in block `1` (1-based block $2$): $A_m g_{r,3} = e_{r,1}$. -/
theorem col_expSepBlocks_one_type2 (L : Type*) [Field L] {m : ℕ} (r : Fin m) :
    (expSepBlocks L m 1).col (expSepTypeBlockEquiv m (2, r)) = expSepBasisVec L r 0 := by
  rw [col_expSepBlocks_typeBlock, expSepEmbed_def]
  simp

/-- Type-3 actuator column in block `0` (1-based block $1$): $A_m^2 g_{r,3} = -e_{r,3}$. -/
theorem col_expSepBlocks_zero_type2 (L : Type*) [Field L] {m : ℕ} (r : Fin m) :
    (expSepBlocks L m 0).col (expSepTypeBlockEquiv m (2, r)) = -expSepBasisVec L r 2 := by
  rw [col_expSepBlocks_typeBlock, expSepEmbed_def]
  simp

/-- Every actuator column across all three control slots of `Matrix.expSepBlocks` is nonzero. -/
theorem col_expSepBlocks_ne_zero (L : Type*) [Field L] {m : ℕ} (j : Fin 3) (i : Fin (3 * m)) :
    (expSepBlocks L m j).col i ≠ 0 := by
  rw [← (expSepTypeBlockEquiv m).apply_symm_apply i]
  rcases (expSepTypeBlockEquiv m).symm i with ⟨t, r⟩
  rw [col_expSepBlocks_typeBlock, ne_eq, expSepEmbed_eq_zero_iff]
  intro hcol
  fin_cases j <;> fin_cases t
  · simpa using congrFun hcol 1
  · simpa using congrFun hcol 1
  · simpa using congrFun hcol 2
  · simpa using congrFun hcol 2
  · simpa using congrFun hcol 0
  · simpa using congrFun hcol 0
  · simpa using congrFun hcol 0
  · simpa using congrFun hcol 1
  · simpa using congrFun hcol 0

/-- Nonvanishing of every actuator column in slot `0` ($B_1 = A_m^2 G_m$). -/
theorem col_expSepBlocks_zero_ne_zero (L : Type*) [Field L] {m : ℕ} (i : Fin (3 * m)) :
    (expSepBlocks L m 0).col i ≠ 0 :=
  col_expSepBlocks_ne_zero L 0 i

/-- Nonvanishing of every actuator column in slot `1` ($B_2 = A_m G_m$). -/
theorem col_expSepBlocks_one_ne_zero (L : Type*) [Field L] {m : ℕ} (i : Fin (3 * m)) :
    (expSepBlocks L m 1).col i ≠ 0 :=
  col_expSepBlocks_ne_zero L 1 i

/-- Nonvanishing of every actuator column in slot `2` ($B_3 = G_m$). -/
theorem col_expSepBlocks_two_ne_zero (L : Type*) [Field L] {m : ℕ} (i : Fin (3 * m)) :
    (expSepBlocks L m 2).col i ≠ 0 :=
  col_expSepBlocks_ne_zero L 2 i

end KroneckerSystem

/-! ### Tail column spaces, rank profile, quotas, trimming level, and good schedule -/

section ProfileAndSchedule

/-- At level `1` (1-based tail $W_2 = \mathrm{Col}[B_2 \mid B_3]$), the tail column space of
`Matrix.expSepBlocks L m` spans the entire state space $L^{3m}$. -/
theorem tailColSpace_expSepBlocks_one (L : Type*) [Field L] (m : ℕ) :
    tailColSpace (expSepBlocks L m) 1 = ⊤ := by
  rw [eq_top_iff]
  intro w _
  have he0 : ∀ r : Fin m, expSepBasisVec L r 0 ∈ tailColSpace (expSepBlocks L m) 1 := by
    intro r
    rw [← col_expSepBlocks_two_type0 L r]
    exact col_mem_tailColSpace (k := 1) (j := 2) (by decide)
  have he1 : ∀ r : Fin m, expSepBasisVec L r 1 ∈ tailColSpace (expSepBlocks L m) 1 := by
    intro r
    rw [← col_expSepBlocks_two_type1 L r]
    exact col_mem_tailColSpace (k := 1) (j := 2) (by decide)
  have he2 : ∀ r : Fin m, expSepBasisVec L r 2 ∈ tailColSpace (expSepBlocks L m) 1 := by
    intro r
    have hneg : -expSepBasisVec L r 2 ∈ tailColSpace (expSepBlocks L m) 1 := by
      rw [← col_expSepBlocks_one_type0 L r]
      exact col_mem_tailColSpace (k := 1) (j := 1) (by decide)
    simpa using neg_mem hneg
  rw [eq_sum_expSepEmbed L w]
  refine Submodule.sum_mem _ fun r _ ↦ ?_
  rw [expSepEmbed_def]
  exact add_mem
    (add_mem (Submodule.smul_mem _ _ (he0 r)) (Submodule.smul_mem _ _ (he1 r)))
    (Submodule.smul_mem _ _ (he2 r))

/-- At level `2` (1-based tail $W_3 = \mathrm{Col}(B_3)$), the tail column space of
`Matrix.expSepBlocks L m` is spanned by $\{e_{r,1}, e_{r,2} : r \in \mathrm{Fin}\,m\}$. -/
theorem tailColSpace_expSepBlocks_two (L : Type*) [Field L] (m : ℕ) :
    tailColSpace (expSepBlocks L m) 2 =
      Submodule.span L
        (Set.range fun p : Fin m × Fin 2 ↦ expSepBasisVec L p.1 ⟨p.2.val, by omega⟩) := by
  refine le_antisymm ?_ ?_
  · rw [tailColSpace_def, Submodule.span_le]
    rintro v ⟨j, i, hj, rfl⟩
    have hj2 : j = 2 := by
      fin_cases j <;> simp_all
    subst hj2
    rw [← (expSepTypeBlockEquiv m).apply_symm_apply i]
    rcases (expSepTypeBlockEquiv m).symm i with ⟨t, r⟩
    fin_cases t
    · dsimp
      rw [col_expSepBlocks_two_type0]
      exact Submodule.subset_span ⟨(r, 0), rfl⟩
    · dsimp
      rw [col_expSepBlocks_two_type1]
      exact Submodule.subset_span ⟨(r, 1), rfl⟩
    · dsimp
      rw [col_expSepBlocks_two_type2]
      exact add_mem
        (Submodule.subset_span ⟨(r, 0), rfl⟩)
        (Submodule.subset_span ⟨(r, 1), rfl⟩)
  · rw [Submodule.span_le]
    rintro v ⟨⟨r, s⟩, rfl⟩
    fin_cases s
    · change expSepBasisVec L r 0 ∈ tailColSpace (expSepBlocks L m) 2
      rw [← col_expSepBlocks_two_type0 L r]
      exact col_mem_tailColSpace (k := 2) (j := 2) (by decide)
    · change expSepBasisVec L r 1 ∈ tailColSpace (expSepBlocks L m) 2
      rw [← col_expSepBlocks_two_type1 L r]
      exact col_mem_tailColSpace (k := 2) (j := 2) (by decide)

/-- Coordinate characterization of $W_3$: a vector `v : Fin (3 * m) → L` belongs to
`tailColSpace (expSepBlocks L m) 2` if and only if its third local coordinate vanishes in every
summand `r : Fin m`. -/
theorem mem_tailColSpace_expSepBlocks_two_iff (L : Type*) [Field L] {m : ℕ}
    {v : Fin (3 * m) → L} :
    v ∈ tailColSpace (expSepBlocks L m) 2 ↔
      ∀ r : Fin m, v (expSepBlockLocalEquiv m (r, 2)) = 0 := by
  rw [tailColSpace_expSepBlocks_two]
  constructor
  · intro hv
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hv
    · rintro w ⟨⟨r', s⟩, rfl⟩ r
      have hs : (⟨s.val, by omega⟩ : Fin 3) ≠ 2 := by
        fin_cases s <;> decide
      simp [hs.symm]
    · intro _
      rfl
    · intro x y _ _ hx hy r
      simp [hx r, hy r]
    · intro c x _ hx r
      simp [hx r]
  · intro hv
    rw [eq_sum_expSepEmbed L v]
    refine Submodule.sum_mem _ fun r _ ↦ ?_
    rw [expSepEmbed_def, hv r, zero_smul, add_zero]
    exact add_mem
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨(r, 0), rfl⟩))
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨(r, 1), rfl⟩))

/-- Carrier-set form of the coordinate characterization of `tailColSpace (expSepBlocks L m) 2`. -/
theorem coe_tailColSpace_expSepBlocks_two (L : Type*) [Field L] (m : ℕ) :
    (tailColSpace (expSepBlocks L m) 2 : Set (Fin (3 * m) → L)) =
      { v | ∀ r : Fin m, v (expSepBlockLocalEquiv m (r, 2)) = 0 } := by
  ext v
  exact mem_tailColSpace_expSepBlocks_two_iff L

/-- Tail rank profile $(w_1, w_2, w_3) = (3m, 3m, 2m)$ of `Matrix.expSepBlocks L m`. -/
@[simp, grind =]
theorem tailRankProfile_expSepBlocks (L : Type*) [Field L] (m : ℕ) :
    tailRankProfile (expSepBlocks L m) = ![3 * m, 3 * m, 2 * m] := by
  have hk1 : tailRankProfile (expSepBlocks L m) 1 = 3 * m := by
    rw [tailRankProfile_eq_finrank_tailColSpace]
    have hc1 : (1 : Fin 3).castSucc = (1 : Fin 4) := rfl
    rw [hc1, tailColSpace_expSepBlocks_one, finrank_top, Module.finrank_fin_fun]
  have hk0 : tailRankProfile (expSepBlocks L m) 0 = 3 * m := by
    apply le_antisymm (tailRankProfile_le_dim _ 0)
    calc 3 * m
        = tailRankProfile (expSepBlocks L m) 1 := hk1.symm
      _ ≤ tailRankProfile (expSepBlocks L m) 0 := tailRankProfile_antitone _ (by decide)
  have hk2 : tailRankProfile (expSepBlocks L m) 2 = 2 * m := by
    rw [tailRankProfile_eq_finrank_tailColSpace]
    have hc2 : (2 : Fin 3).castSucc = (2 : Fin 4) := rfl
    rw [hc2, tailColSpace_expSepBlocks_two]
    let emb : Fin m × Fin 2 → Fin m × Fin 3 := fun p ↦ (p.1, ⟨p.2.val, by omega⟩)
    have hemb : Function.Injective emb := by
      rintro ⟨r₁, s₁⟩ ⟨r₂, s₂⟩ h
      simp only [emb, Prod.mk.injEq, Fin.ext_iff] at h
      ext <;> simp [h.1, h.2]
    have hli : LinearIndependent L
        (fun p : Fin m × Fin 2 ↦ expSepBasisVec L p.1 ⟨p.2.val, by omega⟩) :=
      (linearIndependent_expSepBasisVec L m).comp emb hemb
    rw [finrank_span_eq_card hli]
    simp [Nat.mul_comm]
  ext k
  fin_cases k
  · exact hk0
  · exact hk1
  · exact hk2

/-- Full finite-horizon reachability of the Kronecker-product family: the block concatenation of
`Matrix.expSepBlocks L m` has full row rank `3 * m`. -/
@[simp, grind =]
theorem rank_blockConcat_expSepBlocks (L : Type*) [Field L] (m : ℕ) :
    (blockConcat (expSepBlocks L m)).rank = 3 * m := by
  rw [← tailRankProfile_zero, tailRankProfile_expSepBlocks]
  rfl

/-- Intrinsic block-quota profile $(r_1, r_2, r_3) = (0, m, 2m)$ of `Matrix.expSepBlocks L m`. -/
@[simp, grind =]
theorem blockQuota_expSepBlocks (L : Type*) [Field L] (m : ℕ) :
    blockQuota (expSepBlocks L m) = ![0, m, 2 * m] := by
  ext k
  rw [blockQuota_def]
  fin_cases k
  · have hs0 : (0 : Fin 3).succ = (1 : Fin 3).castSucc := rfl
    change tailRankExt (expSepBlocks L m) (0 : Fin 3).castSucc -
        tailRankExt (expSepBlocks L m) (0 : Fin 3).succ = 0
    rw [hs0, tailRankExt_castSucc, tailRankExt_castSucc, tailRankProfile_expSepBlocks]
    simp
  · have hs1 : (1 : Fin 3).succ = (2 : Fin 3).castSucc := rfl
    change tailRankExt (expSepBlocks L m) (1 : Fin 3).castSucc -
        tailRankExt (expSepBlocks L m) (1 : Fin 3).succ = m
    rw [hs1, tailRankExt_castSucc, tailRankExt_castSucc, tailRankProfile_expSepBlocks]
    simp only [Matrix.cons_val]
    omega
  · change tailRankExt (expSepBlocks L m) (Fin.last 2).castSucc -
        tailRankExt (expSepBlocks L m) (Fin.last 2).succ = 2 * m
    rw [Fin.succ_last, tailRankExt_last, tailRankExt_castSucc, tailRankProfile_expSepBlocks]
    simp

/-- Trimming level $k_0 = 1$ (1-based $k_0 = 2$) of `Matrix.expSepBlocks L m` whenever
`m ≠ 0`. -/
@[simp, grind =]
theorem trimLevel_expSepBlocks (L : Type*) [Field L] (m : ℕ) [NeZero m] :
    trimLevel (expSepBlocks L m) = 1 := by
  apply le_antisymm
  · by_contra hgt
    have hge : (2 : Fin 3) ≤ trimLevel (expSepBlocks L m) := by
      have hlt : 1 < (trimLevel (expSepBlocks L m)).val := lt_of_not_ge hgt
      exact hlt
    have hprof := le_trimLevel_iff_tailRankProfile_eq_rank.mp hge
    rw [tailRankProfile_expSepBlocks, rank_blockConcat_expSepBlocks] at hprof
    simp only [Matrix.cons_val] at hprof
    have hm : m ≠ 0 := NeZero.ne m
    omega
  · rw [le_trimLevel_iff_tailRankProfile_eq_rank, tailRankProfile_expSepBlocks,
      rank_blockConcat_expSepBlocks]
    simp

/-- Canonical compatible single-use schedule for the Kronecker-product family, assigning type-1
actuators (`i < m`) and type-3 actuators (`2m ≤ i < 3m`) to slot `2` (1-based slot $3$) and type-2
actuators (`m ≤ i < 2m`) to slot `1` (1-based slot $2$). -/
def expSepScheduleGood (m : ℕ) : Fin (3 * m) → Fin 3 :=
  fun i ↦ if i.val < m then 2 else if i.val < 2 * m then 1 else 2

/-- Definitional characterization of `Matrix.expSepScheduleGood`. -/
theorem expSepScheduleGood_def (m : ℕ) :
    expSepScheduleGood m = fun i ↦ if i.val < m then 2 else if i.val < 2 * m then 1 else 2 :=
  rfl

/-- Pointwise evaluation of `Matrix.expSepScheduleGood`. -/
@[grind =]
theorem expSepScheduleGood_apply (m : ℕ) (i : Fin (3 * m)) :
    expSepScheduleGood m i = if i.val < m then 2 else if i.val < 2 * m then 1 else 2 :=
  rfl

/-- Evaluation of `Matrix.expSepScheduleGood` in actuator-type coordinates: `(t, r)` is assigned to
`![2, 1, 2] t` (`Matrix.threeDimScheduleGood t`). -/
@[simp, grind =]
theorem expSepScheduleGood_typeBlock (m : ℕ) (t : Fin 3) (r : Fin m) :
    expSepScheduleGood m (expSepTypeBlockEquiv m (t, r)) = (![2, 1, 2] : Fin 3 → Fin 3) t := by
  rw [expSepScheduleGood_apply, val_expSepTypeBlockEquiv]
  fin_cases t <;> dsimp <;> split_ifs <;> omega

/-- Representative column selected by `Matrix.expSepScheduleGood` at actuator `(t, r)` equals the
$r$-th summand embedding of the corresponding direction of `Matrix.threeDimScheduleGood`. -/
@[simp, grind =]
theorem repCol_expSepBlocks_expSepScheduleGood_typeBlock (L : Type*) [Field L] {m : ℕ}
    (t : Fin 3) (r : Fin m) :
    repCol (expSepBlocks L m) (expSepScheduleGood m) (expSepTypeBlockEquiv m (t, r)) =
      expSepEmbed L r
        (scheduleDirections (threeDimExampleA L) (threeDimExampleG L) threeDimScheduleGood t) := by
  rw [repCol_def, expSepScheduleGood_typeBlock, col_expSepBlocks_typeBlock,
    scheduleDirections_eq_repCol, repCol_def, threeDimScheduleGood_def]

/-- `Matrix.expSepScheduleGood m` defines a basis of representatives for
`Matrix.expSepBlocks L m`. -/
theorem isRepBasis_expSepScheduleGood (L : Type*) [Field L] (m : ℕ) :
    IsRepBasis (expSepBlocks L m) (expSepScheduleGood m) := by
  rw [isRepBasis_iff_linearIndependent]
  rw [← linearIndependent_equiv (expSepTypeBlockEquiv m), Fintype.linearIndependent_iff]
  intro c hc ⟨t, r⟩
  have hli3 : LinearIndependent L
      (scheduleDirections (threeDimExampleA L) (threeDimExampleG L) threeDimScheduleGood) :=
    isTerminallyControllable_iff_linearIndependent.mp
      (isTerminallyControllable_threeDimScheduleGood L)
  have hsum :
      ∑ t' : Fin 3, c (t', r) •
          scheduleDirections (threeDimExampleA L) (threeDimExampleG L) threeDimScheduleGood t' =
        0 := by
    ext s
    have hval := congrFun hc (expSepBlockLocalEquiv m (r, s))
    simp only [Function.comp_apply, repCol_expSepBlocks_expSepScheduleGood_typeBlock,
      Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, Fintype.sum_prod_type,
      expSepEmbed_apply_blockLocal] at hval
    have hcollapse :
        (∑ t' : Fin 3, ∑ r' : Fin m,
            c (t', r') *
              if r = r' then
                scheduleDirections (threeDimExampleA L) (threeDimExampleG L)
                  threeDimScheduleGood t' s
              else 0) =
          ∑ t' : Fin 3,
            c (t', r) *
              scheduleDirections (threeDimExampleA L) (threeDimExampleG L)
                threeDimScheduleGood t' s := by
      refine Finset.sum_congr rfl fun t' _ ↦ ?_
      rw [Finset.sum_eq_single r]
      · simp
      · intro r' _ hr'
        simp [Ne.symm hr']
      · intro hnot
        exact (hnot (Finset.mem_univ r)).elim
    rw [hcollapse] at hval
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
    exact hval
  exact Fintype.linearIndependent_iff.mp hli3 (fun t' ↦ c (t', r)) hsum t

private lemma card_filter_expSepScheduleGood (m : ℕ) (k : Fin 3) :
    (Finset.univ.filter fun i : Fin (3 * m) ↦ expSepScheduleGood m i = k).card =
      (![0, m, 2 * m] : Fin 3 → ℕ) k := by
  have hbij :
      (Finset.univ.filter fun i : Fin (3 * m) ↦ expSepScheduleGood m i = k).card =
        (Finset.univ.filter fun p : Fin 3 × Fin m ↦
          expSepScheduleGood m (expSepTypeBlockEquiv m p) = k).card := by
    refine Finset.card_bij (fun i _ ↦ (expSepTypeBlockEquiv m).symm i) ?_ ?_ ?_
    · intro i hi
      simpa using hi
    · intro i₁ _ i₂ _ h
      exact (expSepTypeBlockEquiv m).symm.injective h
    · intro p hp
      exact ⟨expSepTypeBlockEquiv m p, by simpa using hp,
        (expSepTypeBlockEquiv m).symm_apply_apply p⟩
  have hprod :
      (Finset.univ.filter fun p : Fin 3 × Fin m ↦
          expSepScheduleGood m (expSepTypeBlockEquiv m p) = k) =
        (Finset.univ.filter fun t : Fin 3 ↦ (![2, 1, 2] : Fin 3 → Fin 3) t = k) ×ˢ
          (Finset.univ : Finset (Fin m)) := by
    ext ⟨t, r⟩
    simp
  rw [hbij, hprod, Finset.card_product, Finset.card_univ, Fintype.card_fin]
  fin_cases k
  · have hc : (Finset.univ.filter fun t : Fin 3 ↦ (![2, 1, 2] : Fin 3 → Fin 3) t = 0).card = 0 := by
      decide
    simp [hc]
  · have hc : (Finset.univ.filter fun t : Fin 3 ↦ (![2, 1, 2] : Fin 3 → Fin 3) t = 1).card = 1 := by
      decide
    simp [hc]
  · have hc : (Finset.univ.filter fun t : Fin 3 ↦ (![2, 1, 2] : Fin 3 → Fin 3) t = 2).card = 2 := by
      decide
    simp [hc]

/-- `Matrix.expSepScheduleGood m` is a compatible basis of representatives for
`Matrix.expSepBlocks L m` for every `m : ℕ`. -/
theorem isCompatibleRepBasis_expSepScheduleGood (L : Type*) [Field L] (m : ℕ) :
    IsCompatibleRepBasis (expSepBlocks L m) (expSepScheduleGood m) := by
  rw [isCompatibleRepBasis_iff_card_eq_blockQuota (isRepBasis_expSepScheduleGood L m)]
  intro k
  rw [card_filter_expSepScheduleGood, blockQuota_expSepBlocks]

/-- `Matrix.expSepScheduleGood m` is terminally controllable for `(expSepA L m, expSepG L m)` over
horizon $N = 3$ for every `m : ℕ`. -/
theorem isTerminallyControllable_expSepScheduleGood (L : Type*) [Field L] (m : ℕ) :
    IsTerminallyControllable (expSepA L m) (expSepG L m) (expSepScheduleGood m) := by
  rw [isTerminallyControllable_iff_isRepBasis, ← expSepBlocks_def]
  exact isRepBasis_expSepScheduleGood L m

/-- `Matrix.expSepScheduleGood m` preserves the complete reachability profile of
`(expSepA L m, expSepG L m)` over horizon $N = 3$ for every `m : ℕ`. -/
theorem isReachabilityProfilePreserving_expSepScheduleGood (L : Type*) [Field L] (m : ℕ) :
    IsReachabilityProfilePreserving (expSepA L m) (expSepG L m) (expSepScheduleGood m) := by
  have hreach :
      (blockConcat (reachabilitySlotBlock (expSepA L m) (expSepG L m) 3)).rank = 3 * m := by
    rw [← expSepBlocks_def, rank_blockConcat_expSepBlocks]
  rw [isReachabilityProfilePreserving_iff_isCompatibleRepBasis hreach, ← expSepBlocks_def]
  exact isCompatibleRepBasis_expSepScheduleGood L m

end ProfileAndSchedule

end Papers.arxiv_2610_03353
