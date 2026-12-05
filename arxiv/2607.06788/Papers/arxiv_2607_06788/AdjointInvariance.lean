module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Manuel Calvo, Juan I. Montijano, Luis Rández, "On the order of Runge Kutta methods reusing last
stage", arXiv:2607.06788, https://arxiv.org/abs/2607.06788. Original paper copyright (c) 2026
the authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import PaperLib.NumericalAnalysis.TimeIntegration.ButcherTree
public import Papers.arxiv_2607_06788.ComposedMethods

/-!
# Adjoint Butcher Coefficient Invariance and Table 1 Identities

Recursive adjoint elementary weight vectors `\Phi_r(\tau)`, scaled Butcher series coefficients
`\varphi_r(\tau) = (-r)^{\rho(\tau)} \bar b^{(r)T} \Phi_r(\tau)` for the adjoint RKRLS tableau
`(\bar A^{(r)}, \bar b^{(r)}, \bar c^{(r)})`, block-stability and invariance
`\varphi_{r-1}(\tau) = \varphi_r(\tau)` for `\rho(\tau) \le r`, and closed-form identities for the
first nine trees up to order 5.

## Main declarations

- `ButcherTableau.rkrlsPhi`, `ButcherTableau.rkrlsVarphi`, `ButcherTableau.rkrlsVarphi_eq`,
  `ButcherTree.IsTreeIso.rkrlsPhi_eq`, `ButcherTree.IsTreeIso.rkrlsVarphi_eq`.
- `ButcherTableau.rkrlsPhi_leaf_block_eq`, `ButcherTableau.rkrlsPhi_block_eq`,
  `ButcherTableau.rkrlsVarphi_sub_one_eq`.
- `ButcherTableau.rkrlsVarphi_leaf`, `ButcherTableau.rkrlsVarphi_bushy1`,
  `ButcherTableau.rkrlsVarphi_bushy2`, `ButcherTableau.rkrlsVarphi_tall3`,
  `ButcherTableau.rkrlsVarphi_bushy3`, `ButcherTableau.rkrlsVarphi_fork4`,
  `ButcherTableau.rkrlsVarphi_tallBushy4`, `ButcherTableau.rkrlsVarphi_tall4`,
  `ButcherTableau.rkrlsVarphi_bushy4`.
- `heunTableau_rkrlsVarphi_tall4`, `heunTableau_rkrlsVarphi_table`,
  `heunTableau_rkrlsVarphi_invariance_sharp`, `classicRK4Tableau_rkrlsVarphi_invariance`.

## Source correspondence

- `RK_ReusedStageV4.tex`:
  - `\label{seriesyr1}` (lines 418-429, 459-472): `ButcherTableau.rkrlsPhi`,
    `ButcherTableau.rkrlsVarphi`, `ButcherTableau.rkrlsPhi_leaf`, `ButcherTableau.rkrlsPhi_node`,
    `ButcherTableau.rkrlsPhi_node_leaf`, `ButcherTableau.rkrlsVarphi_eq`,
    `ButcherTree.IsTreeIso.rkrlsVarphi_eq`.
  - `\label{lema1}` (lines 454-502): `ButcherTableau.rkrlsPhi_leaf_block_eq`,
    `ButcherTableau.rkrlsPhi_block_eq`, `ButcherTableau.rkrlsVarphi_sub_one_eq`.
  - `\label{tableexpansion}` (Table 1, lines 431-450): `ButcherTableau.rkrlsVarphi_leaf`,
    `ButcherTableau.rkrlsVarphi_bushy1`, `ButcherTableau.rkrlsVarphi_bushy2`,
    `ButcherTableau.rkrlsVarphi_tall3`, `ButcherTableau.rkrlsVarphi_bushy3`,
    `ButcherTableau.rkrlsVarphi_fork4`, `ButcherTableau.rkrlsVarphi_tallBushy4`,
    `ButcherTableau.rkrlsVarphi_tall4`, `ButcherTableau.rkrlsVarphi_bushy4`.

## Formalization Notes

- In `\label{tableexpansion}` (Table 1, row `f'f'f'f`), the term `+M(eb^T - A)e` has the opposite
  sign: for `r \ge 3` and `2 \le s`, the exact coefficient is
  `(b - a)^T ((-M + eb^T - A)^2 (e - c) - M(eb^T - A)e)`, verified on `heunTableau` (`3 / 8` vs
  `-1 / 8`).
- In `\label{lema1}`: the proof writes `A^{(r)}` for `\bar A^{(r)}` (lines 468, 471, 494), omits
  `(-1)^{\rho(\tau)}` in the final equation (line 499), and writes `r^{\rho(\tau)-1}\Phi_{r-1}` and
  `r^{\rho(\tau)}\Phi_r` for `(r-1)^{\rho(\tau)-1}\Phi_{r-1}` and `r^{\rho(\tau)-1}\Phi_r` (lines
  480-482). The block-stability invariant equates the last `r - 1` blocks for `\rho(\tau) = 1` and
  the last `r + 1 - \rho(\tau)` blocks for `2 \le \rho(\tau) \le r`. Standing assumptions `2 \le s`,
  `b^T e = 1`, `A e = c`, and `c_{s-1} = 1` are made explicit.
-/

@[expose] public section

namespace Papers.arxiv_2607_06788

open _root_.ButcherTree _root_.ButcherTableau
open scoped Matrix

namespace ButcherTableau

section FinBlockHelpers

private lemma divNat_finProdFinEquiv {n s : ℕ} (I : Fin n) (si : Fin s) :
    (finProdFinEquiv (I, si)).divNat = I :=
  (Prod.ext_iff.mp (finProdFinEquiv.left_inv (I, si))).1

private lemma modNat_finProdFinEquiv {n s : ℕ} (I : Fin n) (si : Fin s) :
    (finProdFinEquiv (I, si)).modNat = si :=
  (Prod.ext_iff.mp (finProdFinEquiv.left_inv (I, si))).2

private lemma sum_fin_mul {n s : ℕ} {α : Type*} [AddCommMonoid α] (g : Fin (n * s) → α) :
    (∑ i : Fin (n * s), g i) = ∑ I : Fin n, ∑ si : Fin s, g (finProdFinEquiv (I, si)) := by
  rw [← Fintype.sum_prod_type']; exact (Equiv.sum_comp finProdFinEquiv g).symm

private lemma sum_fin_gt_sub_one_sub {r k : ℕ} (hk : k < r) {β : Type*} [AddCommMonoid β]
    (f : Fin r → β) :
    (∑ J : Fin r, if r - 1 - k < J.1 then f J else 0) =
      ∑ m ∈ Finset.range k, f ⟨r - 1 - m, by omega⟩ := by
  induction k with
  | zero =>
    simp only [Nat.sub_zero, Finset.range_zero, Finset.sum_empty]
    exact Finset.sum_eq_zero fun J _ ↦ ite_eq_right (by have := J.2; omega)
  | succ k ih =>
    have hsplit : ∀ J : Fin r,
        (if r - 1 - (k + 1) < J.1 then f J else 0) =
          (if r - 1 - k < J.1 then f J else 0) +
            (if J = ⟨r - 1 - k, by omega⟩ then f J else 0) := fun J ↦ by
      by_cases hgt : r - 1 - k < J.1
      · have hne : J ≠ ⟨r - 1 - k, by omega⟩ := fun h ↦ by simp [h] at hgt
        rw [ite_eq_left (by omega), ite_eq_left hgt, ite_eq_right hne, add_zero]
      · by_cases heq : J = ⟨r - 1 - k, by omega⟩
        · rw [ite_eq_left (by rw [heq]; dsimp; omega), ite_eq_right hgt, ite_eq_left heq, zero_add]
        · have hne : J.1 ≠ r - 1 - k := fun h ↦ heq (Fin.ext h)
          rw [ite_eq_right (by omega), ite_eq_right hgt, ite_eq_right heq, add_zero]
    simp_rw [hsplit, Finset.sum_add_distrib, ih (by omega), Finset.sum_ite_eq',
      ite_eq_left (Finset.mem_univ _), Finset.sum_range_succ]

private lemma sum_fin_pred_eq_sub_one_sub {r k : ℕ} (hk : k < r) {β : Type*} [AddCommMonoid β]
    (f : Fin r → β) :
    (∑ J : Fin r, if J.1 + 1 = r - 1 - k then f J else 0) =
      if hkr : k + 1 < r then f ⟨r - 1 - (k + 1), by omega⟩ else 0 := by
  by_cases hkr : k + 1 < r
  · rw [dite_eq_left hkr]
    have hcond : ∀ J : Fin r, (if J.1 + 1 = r - 1 - k then f J else 0) =
        if J = ⟨r - 1 - (k + 1), by omega⟩ then f J else 0 := fun J ↦ by
      congr 1; exact propext ⟨fun h ↦ Fin.ext (by change J.1 = r - 1 - (k + 1); omega),
        fun h ↦ by rw [h]; change r - 1 - (k + 1) + 1 = r - 1 - k; omega⟩
    simp_rw [hcond, Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ _)]
  · rw [dite_eq_right hkr]; exact Finset.sum_eq_zero fun J _ ↦ ite_eq_right (by omega)

end FinBlockHelpers

/-! ### Recursive Adjoint Elementary Weights and Butcher Series Coefficients -/

section AdjointElementaryWeights
variable {s : ℕ}

/-- Adjoint RKRLS elementary weight vector `\Phi_r(\tau) : Fin (r * s) \to \mathbb{R}`, equal to
the elementary weight vector of `rkrlsAdjointTableau T r` at tree `\tau`. -/
noncomputable def rkrlsPhi (T : ButcherTableau s) (r : ℕ) (τ : ButcherTree) : Fin (r * s) → ℝ :=
  (rkrlsAdjointTableau T r).elemWeight τ

/-- Definitional unfolding of `ButcherTableau.rkrlsPhi`. -/
lemma rkrlsPhi_def (T : ButcherTableau s) (r : ℕ) (τ : ButcherTree) :
    rkrlsPhi T r τ = (rkrlsAdjointTableau T r).elemWeight τ := rfl
/-- Componentwise evaluation formula for `ButcherTableau.rkrlsPhi`. -/
lemma rkrlsPhi_apply (T : ButcherTableau s) (r : ℕ) (τ : ButcherTree) (i : Fin (r * s)) :
    rkrlsPhi T r τ i = (rkrlsAdjointTableau T r).elemWeight τ i := rfl
/-- At the single-vertex leaf tree, `rkrlsPhi T r leaf` equals the all-ones vector. -/
@[simp, grind =] lemma rkrlsPhi_leaf (T : ButcherTableau s) (r : ℕ) (i : Fin (r * s)) :
    rkrlsPhi T r leaf i = 1 := by rw [rkrlsPhi_apply, elemWeight_leaf]
/-- Recursive evaluation of `ButcherTableau.rkrlsPhi` at a rooted node. -/
@[simp, grind =] lemma rkrlsPhi_node (T : ButcherTableau s) (r : ℕ) (cs : List ButcherTree)
    (i : Fin (r * s)) :
    rkrlsPhi T r (.node cs) i =
      (cs.map fun c ↦ ∑ j : Fin (r * s),
        (rkrlsAdjointTableau T r).matrix i j * rkrlsPhi T r c j).prod := by
  rw [rkrlsPhi_apply, elemWeight_node]; rfl
/-- At the order-2 tree `[leaf]`, `rkrlsPhi T r (.node [leaf])` equals the adjoint node vector
`(rkrlsAdjointTableau T r).nodes`. -/
theorem rkrlsPhi_node_leaf (T : ButcherTableau s) (r : ℕ) :
    rkrlsPhi T r (.node [leaf]) = (rkrlsAdjointTableau T r).nodes := by
  ext i; rw [rkrlsPhi_apply, elemWeight_bushy1 (isNodeConsistent_rkrlsAdjointTableau T r)]

/-- Scaled adjoint Butcher series coefficient
`\varphi_r(\tau) = (-r)^{\rho(\tau)} \bar b^{(r)T} \Phi_r(\tau)` appearing in the expansion of
`y_{r,1}` around `y_r` in powers of `h`. -/
noncomputable def rkrlsVarphi (T : ButcherTableau s) (r : ℕ) (τ : ButcherTree) : ℝ :=
  (-((r : ℝ))) ^ τ.order * (rkrlsAdjointTableau T r).treeWeight τ
/-- Definitional unfolding of `ButcherTableau.rkrlsVarphi`. -/
lemma rkrlsVarphi_def (T : ButcherTableau s) (r : ℕ) :
    rkrlsVarphi T r = fun τ ↦ (-((r : ℝ))) ^ τ.order * (rkrlsAdjointTableau T r).treeWeight τ :=
  rfl
/-- Evaluation formula for `ButcherTableau.rkrlsVarphi`. -/
@[simp, grind =] lemma rkrlsVarphi_apply (T : ButcherTableau s) (r : ℕ) (τ : ButcherTree) :
    rkrlsVarphi T r τ = (-((r : ℝ))) ^ τ.order * (rkrlsAdjointTableau T r).treeWeight τ := rfl
/-- Expanded weighted-sum formula for `ButcherTableau.rkrlsVarphi` in terms of `rkrlsPhi`. -/
theorem rkrlsVarphi_eq (T : ButcherTableau s) (r : ℕ) (τ : ButcherTree) :
    rkrlsVarphi T r τ = (-((r : ℝ))) ^ τ.order *
      ∑ i : Fin (r * s), (rkrlsAdjointTableau T r).weights i * rkrlsPhi T r τ i := by
  rw [rkrlsVarphi_apply, treeWeight_apply]; rfl

end AdjointElementaryWeights

end ButcherTableau

namespace ButcherTree.IsTreeIso
open ButcherTableau
variable {s : ℕ}

/-- Unordered tree isomorphism preserves `ButcherTableau.rkrlsPhi` at every stage. -/
theorem rkrlsPhi_eq {τ₁ τ₂ : ButcherTree} (h : τ₁.IsTreeIso τ₂)
    (T : ButcherTableau s) (r : ℕ) (i : Fin (r * s)) :
    rkrlsPhi T r τ₁ i = rkrlsPhi T r τ₂ i := h.elemWeight_eq (rkrlsAdjointTableau T r) i

/-- Unordered tree isomorphism preserves `ButcherTableau.rkrlsVarphi`. -/
theorem rkrlsVarphi_eq {τ₁ τ₂ : ButcherTree} (h : τ₁.IsTreeIso τ₂)
    (T : ButcherTableau s) (r : ℕ) : rkrlsVarphi T r τ₁ = rkrlsVarphi T r τ₂ := by
  simp only [rkrlsVarphi_apply, h.order_eq, h.treeWeight_eq]

end ButcherTree.IsTreeIso

namespace ButcherTableau

/-! ### Block-Stability Invariant and Adjoint Coefficient Invariance -/

section AdjointInvariance
variable {s : ℕ}

private lemma pow_list_sum (x : ℝ) (l : List ℕ) : x ^ l.sum = (l.map fun n ↦ x ^ n).prod := by
  induction l with | nil => simp | cons n l ih => simp [pow_add, ih]

private lemma list_prod_map_mul {α : Type*} (l : List α) (f g : α → ℝ) :
    (l.map fun a ↦ f a * g a).prod = (l.map f).prod * (l.map g).prod := by
  induction l with | nil => simp | cons a l ih => simp [ih]; ring

private lemma rkrlsPhi_node_scaled (T : ButcherTableau s) (r : ℕ) (cs : List ButcherTree)
    (i : Fin (r * s)) :
    (r : ℝ) ^ ((node cs).order - 1) * rkrlsPhi T r (.node cs) i =
      (cs.map fun c ↦ (r : ℝ) ^ c.order *
        ∑ j : Fin (r * s), (rkrlsAdjointTableau T r).matrix i j * rkrlsPhi T r c j).prod := by
  rw [order_node, Nat.add_sub_cancel_left, pow_list_sum, List.map_map, rkrlsPhi_node,
    ← list_prod_map_mul]; rfl

private lemma rkrlsAdjoint_block_step (T : ButcherTableau s) {r : ℕ} (hr : 1 ≤ r)
    (c : ButcherTree) {k : ℕ} (hk : k < r) (j : Fin s) :
    (r : ℝ) ^ c.order * ∑ j' : Fin (r * s),
        (rkrlsAdjointTableau T r).matrix (finProdFinEquiv (⟨r - 1 - k, by omega⟩, j)) j' *
          rkrlsPhi T r c j' =
      (∑ m ∈ Finset.range k,
        (Matrix.vecMulVec (fun _ : Fin s ↦ (1 : ℝ)) T.weights *ᵥ
          fun sj ↦ (r : ℝ) ^ (c.order - 1) *
            rkrlsPhi T r c (finProdFinEquiv (⟨r - 1 - m, by omega⟩, sj))) j) +
      ((Matrix.vecMulVec (fun _ : Fin s ↦ (1 : ℝ)) T.weights - T.matrix) *ᵥ
        fun sj ↦ (r : ℝ) ^ (c.order - 1) *
          rkrlsPhi T r c (finProdFinEquiv (⟨r - 1 - k, by omega⟩, sj))) j -
      (if hkr : k + 1 < r then
        (rkrlsBlockM T *ᵥ fun sj ↦ (r : ℝ) ^ (c.order - 1) *
          rkrlsPhi T r c (finProdFinEquiv (⟨r - 1 - (k + 1), by omega⟩, sj))) j
      else 0) := by
  have hcpos : 1 ≤ c.order := order_pos c
  have hr0 : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  let I : Fin r := ⟨r - 1 - k, by omega⟩
  have hpow : (r : ℝ) ^ c.order = (r : ℝ) * (r : ℝ) ^ (c.order - 1) := by
    rw [← pow_succ', Nat.sub_add_cancel hcpos]
  rw [hpow, Finset.mul_sum, sum_fin_mul]
  let v : Fin r → Fin s → ℝ := fun J sj ↦
    (r : ℝ) ^ (c.order - 1) * rkrlsPhi T r c (finProdFinEquiv (J, sj))
  have hterm : ∀ J : Fin r, (∑ sj : Fin s, ((r : ℝ) * (r : ℝ) ^ (c.order - 1)) *
        ((rkrlsAdjointTableau T r).matrix (finProdFinEquiv (I, j)) (finProdFinEquiv (J, sj)) *
          rkrlsPhi T r c (finProdFinEquiv (J, sj)))) =
      (if I.1 < J.1 then (Matrix.vecMulVec (fun _ : Fin s ↦ (1 : ℝ)) T.weights *ᵥ v J) j else 0) +
      (if J = I then
        ((Matrix.vecMulVec (fun _ : Fin s ↦ (1 : ℝ)) T.weights - T.matrix) *ᵥ v J) j else 0) -
      (if J.1 + 1 = I.1 then (rkrlsBlockM T *ᵥ v J) j else 0) := fun J ↦ by
    have hentry : ∀ sj : Fin s, ((r : ℝ) * (r : ℝ) ^ (c.order - 1)) *
          ((rkrlsAdjointTableau T r).matrix (finProdFinEquiv (I, j)) (finProdFinEquiv (J, sj)) *
            rkrlsPhi T r c (finProdFinEquiv (J, sj))) =
        (if I.1 < J.1 then T.weights sj * v J sj else 0) +
        (if J = I then (T.weights sj - T.matrix j sj) * v J sj else 0) -
        (if J.1 + 1 = I.1 then rkrlsBlockM T j sj * v J sj else 0) := fun sj ↦ by
      rw [rkrlsAdjointTableau_matrix_block, divNat_finProdFinEquiv, divNat_finProdFinEquiv,
        modNat_finProdFinEquiv, modNat_finProdFinEquiv]
      by_cases hlt : I < J
      · have hne : J ≠ I := hlt.ne'
        have hnsub : ¬ J.1 + 1 = I.1 := by have := Fin.lt_def.mp hlt; omega
        rw [ite_eq_left hlt, ite_eq_left (Fin.lt_def.mp hlt), ite_eq_right hne,
          ite_eq_right hnsub, add_zero, sub_zero]
        dsimp only [v]; field_simp
      · by_cases heq : I = J
        · have hsub : ¬ J.1 + 1 = I.1 := by rw [heq]; omega
          rw [ite_eq_right hlt, ite_eq_left heq, ite_eq_right (Fin.lt_def.not.mp hlt),
            ite_eq_left heq.symm, ite_eq_right hsub, zero_add, sub_zero]
          dsimp only [v]; field_simp
        · have hgt : J.1 < I.1 :=
            lt_of_le_of_ne (Fin.le_def.mp (le_of_not_gt hlt)) (fun h ↦ heq (Fin.ext h.symm))
          by_cases hsub : J.1 + 1 = I.1
          · rw [ite_eq_right hlt, ite_eq_right heq, ite_eq_left hsub,
              ite_eq_right (Fin.lt_def.not.mp hlt), ite_eq_right (Ne.symm heq),
              ite_eq_left hsub, zero_add, zero_sub]
            dsimp only [v]; field_simp
          · rw [ite_eq_right hlt, ite_eq_right heq, ite_eq_right hsub,
              ite_eq_right (Fin.lt_def.not.mp hlt), ite_eq_right (Ne.symm heq),
              ite_eq_right hsub, zero_mul, mul_zero, add_zero, sub_zero]
    simp_rw [hentry, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    have hs1 : (∑ sj : Fin s, if I.1 < J.1 then T.weights sj * v J sj else 0) =
        if I.1 < J.1 then
          (Matrix.vecMulVec (fun _ : Fin s ↦ (1 : ℝ)) T.weights *ᵥ v J) j
        else 0 := by
      by_cases hlt : I.1 < J.1
      · simp only [ite_eq_left hlt, Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply, one_mul]
      · simp only [ite_eq_right hlt, Finset.sum_const_zero]
    have hs2 : (∑ sj : Fin s, if J = I then (T.weights sj - T.matrix j sj) * v J sj else 0) =
        if J = I then
          ((Matrix.vecMulVec (fun _ : Fin s ↦ (1 : ℝ)) T.weights - T.matrix) *ᵥ v J) j
        else 0 := by
      by_cases heq : J = I
      · simp only [ite_eq_left heq, Matrix.mulVec, dotProduct, Matrix.sub_apply,
          Matrix.vecMulVec_apply, one_mul]
      · simp only [ite_eq_right heq, Finset.sum_const_zero]
    have hs3 : (∑ sj : Fin s, if J.1 + 1 = I.1 then rkrlsBlockM T j sj * v J sj else 0) =
        if J.1 + 1 = I.1 then (rkrlsBlockM T *ᵥ v J) j else 0 := by
      by_cases hsub : J.1 + 1 = I.1
      · simp only [ite_eq_left hsub, Matrix.mulVec, dotProduct]
      · simp only [ite_eq_right hsub, Finset.sum_const_zero]
    rw [hs1, hs2, hs3]
  rw [Finset.sum_congr rfl fun J _ ↦ hterm J]
  dsimp only [I]
  simp_rw [Finset.sum_sub_distrib, Finset.sum_add_distrib]
  rw [sum_fin_gt_sub_one_sub hk, Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ _),
    sum_fin_pred_eq_sub_one_sub hk]

private lemma rkrlsAdjoint_block_step_leaf {T : ButcherTableau s} (hs : 0 < s)
    (ho1 : T.IsOrderOne) (hnc : T.IsNodeConsistent)
    (hcs : T.nodes ⟨s - 1, Nat.sub_lt hs zero_lt_one⟩ = 1) {r : ℕ} (hr : 1 ≤ r)
    {k : ℕ} (hk : k < r) (j : Fin s) :
    (r : ℝ) ^ leaf.order * ∑ j' : Fin (r * s),
        (rkrlsAdjointTableau T r).matrix (finProdFinEquiv (⟨r - 1 - k, by omega⟩, j)) j' *
          rkrlsPhi T r leaf j' =
      ((k + 1 : ℕ) : ℝ) - T.nodes j := by
  have hr0 : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  simp only [order_leaf, pow_one, rkrlsPhi_leaf, mul_one]
  rw [← isNodeConsistent_iff.mp (isNodeConsistent_rkrlsAdjointTableau T r),
    rkrlsAdjointTableau_nodes_eq hs hr ho1 hnc hcs, divNat_finProdFinEquiv, modNat_finProdFinEquiv]
  have hsub : r - (r - 1 - k) = k + 1 := by omega
  rw [hsub]; field_simp

/-- Block stability for the leaf tree `\tau_0`: the last `r - 1` blocks of `\Phi_{r-1}(\tau_0)`
and `\Phi_r(\tau_0)` coincide (all entries equal `1`). -/
theorem rkrlsPhi_leaf_block_eq (T : ButcherTableau s) {r k : ℕ} (hr : 2 ≤ r) (hk : k < r - 1)
    (j : Fin s) :
    rkrlsPhi T (r - 1) leaf (finProdFinEquiv (⟨(r - 1) - 1 - k, by omega⟩, j)) =
      rkrlsPhi T r leaf (finProdFinEquiv (⟨r - 1 - k, by omega⟩, j)) := by
  simp only [rkrlsPhi_leaf]

/-- Block stability for trees of order `2 \le \rho(\tau) \le r`: the last `r + 1 - \rho(\tau)`
blocks of `(r - 1)^{\rho(\tau) - 1} \Phi_{r-1}(\tau)` and `r^{\rho(\tau) - 1} \Phi_r(\tau)`
coincide. -/
theorem rkrlsPhi_block_eq {T : ButcherTableau s} (hs : 0 < s) (ho1 : T.IsOrderOne)
    (hnc : T.IsNodeConsistent) (hcs : T.nodes ⟨s - 1, Nat.sub_lt hs zero_lt_one⟩ = 1)
    {r : ℕ} (hr : 2 ≤ r) {τ : ButcherTree} (hτ2 : 2 ≤ τ.order) (hτr : τ.order ≤ r)
    {k : ℕ} (hk : k < r + 1 - τ.order) (j : Fin s) :
    ((r - 1 : ℝ) ^ (τ.order - 1)) *
        rkrlsPhi T (r - 1) τ (finProdFinEquiv (⟨(r - 1) - 1 - k, by omega⟩, j)) =
      ((r : ℝ) ^ (τ.order - 1)) *
        rkrlsPhi T r τ (finProdFinEquiv (⟨r - 1 - k, by omega⟩, j)) := by
  suffices hmain : ∀ n : ℕ, ∀ t : ButcherTree, t.order = n → 2 ≤ n → n ≤ r →
      ∀ k : ℕ, k < r + 1 - n → ∀ j : Fin s,
        ((r - 1 : ℝ) ^ (t.order - 1)) *
            rkrlsPhi T (r - 1) t (finProdFinEquiv (⟨(r - 1) - 1 - k, by omega⟩, j)) =
          ((r : ℝ) ^ (t.order - 1)) *
            rkrlsPhi T r t (finProdFinEquiv (⟨r - 1 - k, by omega⟩, j)) from
    hmain τ.order τ rfl hτ2 hτr k hk j
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro t ht hn2 hnr k hk j
    cases t with | node cs =>
    have hrm1 : 1 ≤ r - 1 := by omega
    have hr1 : 1 ≤ r := by omega
    have hcast : ((r - 1 : ℕ) : ℝ) = (r : ℝ) - 1 := by rw [Nat.cast_sub hr1, Nat.cast_one]
    rw [← hcast, rkrlsPhi_node_scaled, rkrlsPhi_node_scaled]
    congr 1
    refine List.map_congr_left fun c hc ↦ ?_
    have hclt : c.order < n := ht ▸ order_mem_lt hc
    rcases Nat.lt_or_ge c.order 2 with hc1 | hc2
    · have hcleaf : c = leaf := order_le_one_iff.mp (by omega)
      subst hcleaf
      rw [rkrlsAdjoint_block_step_leaf hs ho1 hnc hcs hrm1 (by omega) j,
        rkrlsAdjoint_block_step_leaf hs ho1 hnc hcs hr1 (by omega) j]
    · have hcn : c.order + 1 ≤ n := hclt
      have hkr1 : k + 1 < r - 1 := by omega
      have hkr2 : k + 1 < r := by omega
      have hih : ∀ m : ℕ, m < r + 1 - c.order → ∀ sj : Fin s,
          (((r - 1 : ℕ) : ℝ) ^ (c.order - 1)) *
              rkrlsPhi T (r - 1) c (finProdFinEquiv (⟨(r - 1) - 1 - m, by omega⟩, sj)) =
            ((r : ℝ) ^ (c.order - 1)) *
              rkrlsPhi T r c (finProdFinEquiv (⟨r - 1 - m, by omega⟩, sj)) := fun m hm sj ↦ by
        have h' := ih c.order hclt c rfl hc2 (by omega) m hm sj
        rwa [← hcast] at h'
      rw [rkrlsAdjoint_block_step T hrm1 c (by omega) j,
        rkrlsAdjoint_block_step T hr1 c (by omega) j, dite_eq_left hkr1, dite_eq_left hkr2]
      have hrange : (∑ m ∈ Finset.range k,
            (Matrix.vecMulVec (fun _ : Fin s ↦ (1 : ℝ)) T.weights *ᵥ
              fun sj ↦ ((r - 1 : ℕ) : ℝ) ^ (c.order - 1) *
                rkrlsPhi T (r - 1) c (finProdFinEquiv (⟨(r - 1) - 1 - m, by omega⟩, sj))) j) =
          ∑ m ∈ Finset.range k,
            (Matrix.vecMulVec (fun _ : Fin s ↦ (1 : ℝ)) T.weights *ᵥ
              fun sj ↦ (r : ℝ) ^ (c.order - 1) *
                rkrlsPhi T r c (finProdFinEquiv (⟨r - 1 - m, by omega⟩, sj))) j := by
        refine Finset.sum_congr rfl fun m hm ↦ ?_
        have hm' : m < k := Finset.mem_range.mp hm
        congr 2; ext sj; exact hih m (by omega) sj
      have hdiag : ((Matrix.vecMulVec (fun _ : Fin s ↦ (1 : ℝ)) T.weights - T.matrix) *ᵥ
            fun sj ↦ ((r - 1 : ℕ) : ℝ) ^ (c.order - 1) *
              rkrlsPhi T (r - 1) c (finProdFinEquiv (⟨(r - 1) - 1 - k, by omega⟩, sj))) j =
          ((Matrix.vecMulVec (fun _ : Fin s ↦ (1 : ℝ)) T.weights - T.matrix) *ᵥ
            fun sj ↦ (r : ℝ) ^ (c.order - 1) *
              rkrlsPhi T r c (finProdFinEquiv (⟨r - 1 - k, by omega⟩, sj))) j := by
        congr 2; ext sj; exact hih k (by omega) sj
      have hsub : (rkrlsBlockM T *ᵥ
            fun sj ↦ ((r - 1 : ℕ) : ℝ) ^ (c.order - 1) *
              rkrlsPhi T (r - 1) c (finProdFinEquiv (⟨(r - 1) - 1 - (k + 1), by omega⟩, sj))) j =
          (rkrlsBlockM T *ᵥ
            fun sj ↦ (r : ℝ) ^ (c.order - 1) *
              rkrlsPhi T r c (finProdFinEquiv (⟨r - 1 - (k + 1), by omega⟩, sj))) j := by
        congr 2; ext sj; exact hih (k + 1) (by omega) sj
      rw [hrange, hdiag, hsub]

/-- For `2 \le s` and `1 \le r`, `\varphi_r(\tau)` reduces to the inner product of `b - a` with
the final block of `r^{\rho(\tau) - 1} \Phi_r(\tau)` multiplied by `(-1)^{\rho(\tau)}`. -/
theorem rkrlsVarphi_eq_dotProduct {T : ButcherTableau s} (hs : 2 ≤ s) {r : ℕ} (hr : 1 ≤ r)
    (τ : ButcherTree) :
    rkrlsVarphi T r τ = (-1 : ℝ) ^ τ.order *
      dotProduct (T.weights - lastRowVec T)
        (fun j : Fin s ↦ (r : ℝ) ^ (τ.order - 1) *
          rkrlsPhi T r τ (finProdFinEquiv (⟨r - 1, Nat.sub_lt hr zero_lt_one⟩, j))) := by
  have hr0 : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hord : 1 ≤ τ.order := order_pos τ
  rw [rkrlsVarphi_eq, sum_fin_mul]
  have hblock : ∀ I : Fin r, (∑ sj : Fin s, (rkrlsAdjointTableau T r).weights
        (finProdFinEquiv (I, sj)) * rkrlsPhi T r τ (finProdFinEquiv (I, sj))) =
      if I = ⟨r - 1, Nat.sub_lt hr zero_lt_one⟩ then
        ∑ sj : Fin s, ((T.weights sj - lastRowVec T sj) / r) *
          rkrlsPhi T r τ (finProdFinEquiv (I, sj))
      else 0 := fun I ↦ by
    by_cases hI : I = ⟨r - 1, Nat.sub_lt hr zero_lt_one⟩
    · rw [ite_eq_left hI]
      refine Finset.sum_congr rfl fun sj _ ↦ ?_
      rw [rkrlsAdjointTableau_weights_eq T hs hr, divNat_finProdFinEquiv, modNat_finProdFinEquiv,
        ite_eq_left (congrArg Fin.val hI)]
    · rw [ite_eq_right hI]
      refine Finset.sum_eq_zero fun sj _ ↦ ?_
      have hne : I.1 ≠ r - 1 := fun h ↦ hI (Fin.ext h)
      rw [rkrlsAdjointTableau_weights_eq T hs hr, divNat_finProdFinEquiv, ite_eq_right hne,
        zero_mul]
  simp_rw [hblock, Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ _)]
  have hpow : (-((r : ℝ))) ^ τ.order = (-1 : ℝ) ^ τ.order * ((r : ℝ) ^ (τ.order - 1) * r) := by
    rw [neg_eq_neg_one_mul, mul_pow, ← pow_succ, Nat.sub_add_cancel hord]
  rw [hpow, mul_assoc, Finset.mul_sum]
  simp only [dotProduct, Pi.sub_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun sj _ ↦ ?_
  field_simp

/-- Closed-form adjoint Butcher coefficient for the order-1 leaf tree `f`: `\varphi_r(\tau_0) = 0`
for `2 \le s`, `1 \le r`, and node-consistent order-1 `T` with `c_{s-1} = 1`. -/
theorem rkrlsVarphi_leaf {T : ButcherTableau s} (hs : 2 ≤ s) (ho1 : T.IsOrderOne)
    (hnc : T.IsNodeConsistent) (hcs : T.nodes ⟨s - 1, Nat.sub_lt (by omega) zero_lt_one⟩ = 1)
    {r : ℕ} (hr : 1 ≤ r) : rkrlsVarphi T r leaf = 0 := by
  have hs0 : 0 < s := by omega
  rw [rkrlsVarphi_eq_dotProduct hs hr]
  simp only [order_leaf, pow_one, Nat.sub_self, pow_zero, rkrlsPhi_leaf, dotProduct,
    Pi.sub_apply, mul_one, Finset.sum_sub_distrib, isOrderOne_iff.mp ho1,
    sum_lastRowVec_of_isNodeConsistent hnc hs0, hcs, sub_self, mul_zero]

/-- Invariance of adjoint Butcher coefficients: for `2 \le s`, `2 \le r`, node-consistent order-1
`T` with `c_{s-1} = 1`, and every tree `\tau` with `\rho(\tau) \le r`,
`\varphi_{r-1}(\tau) = \varphi_r(\tau)`. -/
theorem rkrlsVarphi_sub_one_eq {T : ButcherTableau s} (hs : 2 ≤ s) (ho1 : T.IsOrderOne)
    (hnc : T.IsNodeConsistent) (hcs : T.nodes ⟨s - 1, Nat.sub_lt (by omega) zero_lt_one⟩ = 1)
    {r : ℕ} (hr : 2 ≤ r) {τ : ButcherTree} (hτ : τ.order ≤ r) :
    rkrlsVarphi T (r - 1) τ = rkrlsVarphi T r τ := by
  have hs0 : 0 < s := by omega
  have hrm1 : 1 ≤ r - 1 := by omega
  have hr1 : 1 ≤ r := by omega
  rcases Nat.lt_or_eq_of_le (order_pos τ) with h2 | h1
  · rw [rkrlsVarphi_eq_dotProduct hs hrm1, rkrlsVarphi_eq_dotProduct hs hr1]
    congr 1; simp only [dotProduct]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    congr 1
    have hblk := rkrlsPhi_block_eq hs0 ho1 hnc hcs hr h2 hτ (k := 0) (by omega) j
    have hcast : ((r - 1 : ℕ) : ℝ) = (r : ℝ) - 1 := by rw [Nat.cast_sub hr1, Nat.cast_one]
    simpa only [Nat.sub_zero, hcast] using hblk
  · have hleaf : τ = leaf := order_eq_one_iff.mp h1.symm
    subst hleaf
    rw [rkrlsVarphi_leaf hs ho1 hnc hcs hrm1, rkrlsVarphi_leaf hs ho1 hnc hcs hr1]

end AdjointInvariance

/-! ### Closed-Form Table 1 Identities for Trees up to Order 5 -/

section TableOneIdentities
variable {s : ℕ}

private lemma dotProduct_lastRow_sub_weights {T : ButcherTableau s} (hs : 0 < s)
    (ho1 : T.IsOrderOne) (hnc : T.IsNodeConsistent)
    (hcs : T.nodes ⟨s - 1, Nat.sub_lt hs zero_lt_one⟩ = 1) :
    dotProduct (lastRowVec T - T.weights) (fun _ : Fin s ↦ (1 : ℝ)) = 0 := by
  simp only [dotProduct, Pi.sub_apply, mul_one, Finset.sum_sub_distrib,
    sum_lastRowVec_of_isNodeConsistent hnc hs, hcs, isOrderOne_iff.mp ho1, sub_self]

private lemma rkrlsBlockM_mulVec_const {T : ButcherTableau s} (hs : 0 < s)
    (ho1 : T.IsOrderOne) (hnc : T.IsNodeConsistent)
    (hcs : T.nodes ⟨s - 1, Nat.sub_lt hs zero_lt_one⟩ = 1) (α : ℝ) :
    rkrlsBlockM T *ᵥ (fun _ : Fin s ↦ α) = 0 := by
  ext i
  rw [Matrix.mulVec]
  by_cases hi : i.1 = 0
  · have hsum : (dotProduct (rkrlsBlockM T i) (fun _ : Fin s ↦ α)) =
        α * dotProduct (lastRowVec T - T.weights) (fun _ : Fin s ↦ (1 : ℝ)) := by
      simp only [dotProduct, rkrlsBlockM_apply, ite_eq_left hi, Pi.sub_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hsum, dotProduct_lastRow_sub_weights hs ho1 hnc hcs, mul_zero, Pi.zero_apply]
  · simp [dotProduct, rkrlsBlockM_apply, hi]

private lemma rkrlsBlockM_mulVec_vecMulVec_one {T : ButcherTableau s} (hs : 0 < s)
    (ho1 : T.IsOrderOne) (hnc : T.IsNodeConsistent)
    (hcs : T.nodes ⟨s - 1, Nat.sub_lt hs zero_lt_one⟩ = 1) (v : Fin s → ℝ) :
    rkrlsBlockM T *ᵥ (Matrix.vecMulVec (fun _ : Fin s ↦ (1 : ℝ)) T.weights *ᵥ v) = 0 := by
  have hconst : Matrix.vecMulVec (fun _ : Fin s ↦ (1 : ℝ)) T.weights *ᵥ v =
      fun _ ↦ dotProduct T.weights v := by
    ext i; simp [Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply]
  rw [hconst]
  exact rkrlsBlockM_mulVec_const hs ho1 hnc hcs (dotProduct T.weights v)

private lemma block_bushy1_eq {T : ButcherTableau s} (hs : 0 < s) (ho1 : T.IsOrderOne)
    (hnc : T.IsNodeConsistent) (hcs : T.nodes ⟨s - 1, Nat.sub_lt hs zero_lt_one⟩ = 1)
    {r : ℕ} (hr : 1 ≤ r) {k : ℕ} (hk : k < r) (j : Fin s) :
    (r : ℝ) ^ ((node [leaf]).order - 1) *
        rkrlsPhi T r (.node [leaf]) (finProdFinEquiv (⟨r - 1 - k, by omega⟩, j)) =
      ((k + 1 : ℕ) : ℝ) - T.nodes j := by
  rw [rkrlsPhi_node_scaled]
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
  exact rkrlsAdjoint_block_step_leaf hs ho1 hnc hcs hr hk j

private lemma block_bushy2_eq {T : ButcherTableau s} (hs : 0 < s) (ho1 : T.IsOrderOne)
    (hnc : T.IsNodeConsistent) (hcs : T.nodes ⟨s - 1, Nat.sub_lt hs zero_lt_one⟩ = 1)
    {r : ℕ} (hr : 1 ≤ r) {k : ℕ} (hk : k < r) (j : Fin s) :
    (r : ℝ) ^ ((node [leaf, leaf]).order - 1) *
        rkrlsPhi T r (.node [leaf, leaf]) (finProdFinEquiv (⟨r - 1 - k, by omega⟩, j)) =
      (((k + 1 : ℕ) : ℝ) - T.nodes j) ^ 2 := by
  rw [rkrlsPhi_node_scaled]
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
    rkrlsAdjoint_block_step_leaf hs ho1 hnc hcs hr hk j, sq]

private lemma block_tall3_zero {T : ButcherTableau s} (hs : 0 < s) (ho1 : T.IsOrderOne)
    (hnc : T.IsNodeConsistent) (hcs : T.nodes ⟨s - 1, Nat.sub_lt hs zero_lt_one⟩ = 1)
    {r : ℕ} (hr : 2 ≤ r) (j : Fin s) :
    let e : Fin s → ℝ := fun _ ↦ 1
    let ebT := Matrix.vecMulVec e T.weights
    (r : ℝ) ^ ((node [node [leaf]]).order - 1) *
        rkrlsPhi T r (.node [.node [leaf]])
          (finProdFinEquiv (⟨r - 1, Nat.sub_lt (by omega) zero_lt_one⟩, j)) =
      (-rkrlsBlockM T *ᵥ (2 • e - T.nodes) + (ebT - T.matrix) *ᵥ (e - T.nodes)) j := by
  have hr1 : 1 ≤ r := by omega
  rw [rkrlsPhi_node_scaled]
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
  have hstep := rkrlsAdjoint_block_step T hr1 (.node [leaf]) (k := 0) (by omega) j
  simp only [Nat.sub_zero] at hstep
  rw [hstep, dite_eq_left (by omega)]
  simp only [Finset.range_zero, Finset.sum_empty, zero_add]
  have hv0 : (fun sj : Fin s ↦ (r : ℝ) ^ ((node [leaf]).order - 1) *
      rkrlsPhi T r (.node [leaf]) (finProdFinEquiv (⟨r - 1, Nat.sub_lt hr1 zero_lt_one⟩, sj))) =
      (fun _ : Fin s ↦ (1 : ℝ)) - T.nodes := by
    ext sj; simpa using block_bushy1_eq hs ho1 hnc hcs hr1 (k := 0) (by omega) sj
  have hv1 : (fun sj : Fin s ↦ (r : ℝ) ^ ((node [leaf]).order - 1) *
      rkrlsPhi T r (.node [leaf]) (finProdFinEquiv (⟨r - 1 - 1, by omega⟩, sj))) =
      2 • (fun _ : Fin s ↦ (1 : ℝ)) - T.nodes := by
    ext sj
    rw [block_bushy1_eq hs ho1 hnc hcs hr1 (k := 1) (by omega) sj]
    simp only [Pi.sub_apply, Pi.smul_apply]
    norm_num
  rw [hv0, hv1]
  simp [sub_eq_add_neg, add_comm, Matrix.neg_mulVec]

/-- Closed-form adjoint Butcher coefficient for the order-2 tree `f'f`:
`\varphi_r([f]) = (b - a)^T (e - c)` for `2 \le s`, `1 \le r`, and node-consistent order-1 `T` with
`c_{s-1} = 1`. -/
theorem rkrlsVarphi_bushy1 {T : ButcherTableau s} (hs : 2 ≤ s) (ho1 : T.IsOrderOne)
    (hnc : T.IsNodeConsistent) (hcs : T.nodes ⟨s - 1, Nat.sub_lt (by omega) zero_lt_one⟩ = 1)
    {r : ℕ} (hr : 1 ≤ r) :
    let e : Fin s → ℝ := fun _ ↦ 1
    rkrlsVarphi T r (.node [leaf]) = dotProduct (T.weights - lastRowVec T) (e - T.nodes) := by
  have hs0 : 0 < s := by omega
  rw [rkrlsVarphi_eq_dotProduct hs hr]
  have hord : (node [leaf]).order = 2 := by simp
  rw [hord, show (-1 : ℝ) ^ 2 = 1 by norm_num, one_mul]
  congr 1; ext j
  simpa using block_bushy1_eq hs0 ho1 hnc hcs hr (k := 0) (by omega) j

/-- Closed-form adjoint Butcher coefficient for the order-3 tree `f''(f,f)`:
`\varphi_r([f, f]) = -(b - a)^T (e - c)^2` for `2 \le s`, `1 \le r`, and node-consistent order-1
`T` with `c_{s-1} = 1`. -/
theorem rkrlsVarphi_bushy2 {T : ButcherTableau s} (hs : 2 ≤ s) (ho1 : T.IsOrderOne)
    (hnc : T.IsNodeConsistent) (hcs : T.nodes ⟨s - 1, Nat.sub_lt (by omega) zero_lt_one⟩ = 1)
    {r : ℕ} (hr : 1 ≤ r) :
    let e : Fin s → ℝ := fun _ ↦ 1
    rkrlsVarphi T r (.node [leaf, leaf]) =
      -dotProduct (T.weights - lastRowVec T) (fun i ↦ (e i - T.nodes i) ^ 2) := by
  have hs0 : 0 < s := by omega
  rw [rkrlsVarphi_eq_dotProduct hs hr]
  have hord : (node [leaf, leaf]).order = 3 := by simp
  rw [hord, show (-1 : ℝ) ^ 3 = -1 by norm_num, neg_one_mul]
  congr 2; ext j
  simpa using block_bushy2_eq hs0 ho1 hnc hcs hr (k := 0) (by omega) j

/-- Closed-form adjoint Butcher coefficient for the order-3 tall tree `f'f'f`:
`\varphi_r([[f]]) = -(b - a)^T (-M(2e - c) + (eb^T - A)(e - c))` for `2 \le s`, `2 \le r`, and
node-consistent order-1 `T` with `c_{s-1} = 1`. -/
theorem rkrlsVarphi_tall3 {T : ButcherTableau s} (hs : 2 ≤ s) (ho1 : T.IsOrderOne)
    (hnc : T.IsNodeConsistent) (hcs : T.nodes ⟨s - 1, Nat.sub_lt (by omega) zero_lt_one⟩ = 1)
    {r : ℕ} (hr : 2 ≤ r) :
    let e : Fin s → ℝ := fun _ ↦ 1
    let ebT := Matrix.vecMulVec e T.weights
    rkrlsVarphi T r (.node [.node [leaf]]) =
      -dotProduct (T.weights - lastRowVec T)
        (-rkrlsBlockM T *ᵥ (2 • e - T.nodes) + (ebT - T.matrix) *ᵥ (e - T.nodes)) := by
  have hs0 : 0 < s := by omega
  have hr1 : 1 ≤ r := by omega
  rw [rkrlsVarphi_eq_dotProduct hs hr1]
  have hord : (node [node [leaf]]).order = 3 := by simp
  nth_rw 1 [hord]
  rw [show (-1 : ℝ) ^ 3 = -1 by norm_num, neg_one_mul]
  congr 2; ext j
  exact block_tall3_zero hs0 ho1 hnc hcs hr j

private lemma rkrlsVarphi_order4_eq {T : ButcherTableau s} (hs : 2 ≤ s) {r : ℕ} (hr : 1 ≤ r)
    (cs : List ButcherTree) (hord : (node cs).order = 4) :
    rkrlsVarphi T r (.node cs) = dotProduct (T.weights - lastRowVec T)
      (fun j ↦ (cs.map fun c ↦ (r : ℝ) ^ c.order * ∑ j' : Fin (r * s),
        (rkrlsAdjointTableau T r).matrix
            (finProdFinEquiv (⟨r - 1, Nat.sub_lt hr zero_lt_one⟩, j)) j' *
          rkrlsPhi T r c j').prod) := by
  rw [rkrlsVarphi_eq_dotProduct hs hr]
  nth_rw 1 [hord]
  rw [show (-1 : ℝ) ^ 4 = 1 by norm_num, one_mul]
  congr 1; ext j
  exact rkrlsPhi_node_scaled T r cs _

/-- Closed-form adjoint Butcher coefficient for the order-4 bushy tree `f'''(f,f,f)`:
`\varphi_r([f, f, f]) = (b - a)^T (e - c)^3` for `2 \le s`, `1 \le r`, and node-consistent
order-1 `T` with `c_{s-1} = 1`. -/
theorem rkrlsVarphi_bushy3 {T : ButcherTableau s} (hs : 2 ≤ s) (ho1 : T.IsOrderOne)
    (hnc : T.IsNodeConsistent) (hcs : T.nodes ⟨s - 1, Nat.sub_lt (by omega) zero_lt_one⟩ = 1)
    {r : ℕ} (hr : 1 ≤ r) :
    let e : Fin s → ℝ := fun _ ↦ 1
    rkrlsVarphi T r (.node [leaf, leaf, leaf]) =
      dotProduct (T.weights - lastRowVec T) (fun i ↦ (e i - T.nodes i) ^ 3) := by
  have hs0 : 0 < s := by omega
  rw [rkrlsVarphi_order4_eq hs hr _ (by simp)]
  congr 1; ext j
  have hstep := rkrlsAdjoint_block_step_leaf hs0 ho1 hnc hcs hr (k := 0) (by omega) j
  simp only [Nat.sub_zero, zero_add, Nat.cast_one] at hstep
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, hstep]
  ring

/-- Closed-form adjoint Butcher coefficient for the order-4 fork tree `f''(f'f, f)`:
`\varphi_r([[f], f]) = (b - a)^T ((-M(2e - c) + (eb^T - A)(e - c)) \cdot (e - c))` for `2 \le s`,
`2 \le r`, and node-consistent order-1 `T` with `c_{s-1} = 1`. -/
theorem rkrlsVarphi_fork4 {T : ButcherTableau s} (hs : 2 ≤ s) (ho1 : T.IsOrderOne)
    (hnc : T.IsNodeConsistent) (hcs : T.nodes ⟨s - 1, Nat.sub_lt (by omega) zero_lt_one⟩ = 1)
    {r : ℕ} (hr : 2 ≤ r) :
    let e : Fin s → ℝ := fun _ ↦ 1
    let ebT := Matrix.vecMulVec e T.weights
    rkrlsVarphi T r (.node [.node [leaf], leaf]) =
      dotProduct (T.weights - lastRowVec T)
        (fun i ↦ (-rkrlsBlockM T *ᵥ (2 • e - T.nodes) + (ebT - T.matrix) *ᵥ (e - T.nodes)) i *
          (e i - T.nodes i)) := by
  have hs0 : 0 < s := by omega
  have hr1 : 1 ≤ r := by omega
  rw [rkrlsVarphi_order4_eq hs hr1 _ (by simp)]
  congr 1; ext j
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
  have h1 : (r : ℝ) ^ (node [leaf]).order * ∑ j' : Fin (r * s),
        (rkrlsAdjointTableau T r).matrix
            (finProdFinEquiv (⟨r - 1, Nat.sub_lt hr1 zero_lt_one⟩, j)) j' *
          rkrlsPhi T r (.node [leaf]) j' =
      (-rkrlsBlockM T *ᵥ (2 • (fun _ : Fin s ↦ (1 : ℝ)) - T.nodes) +
        (Matrix.vecMulVec (fun _ : Fin s ↦ (1 : ℝ)) T.weights - T.matrix) *ᵥ
          ((fun _ : Fin s ↦ (1 : ℝ)) - T.nodes)) j := by
    have hb := block_tall3_zero hs0 ho1 hnc hcs hr j
    rw [rkrlsPhi_node_scaled] at hb
    simpa only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one] using hb
  have h2 := rkrlsAdjoint_block_step_leaf hs0 ho1 hnc hcs hr1 (k := 0) (by omega) j
  simp only [Nat.sub_zero, zero_add, Nat.cast_one] at h2
  rw [h1, h2]

/-- Closed-form adjoint Butcher coefficient for the order-4 tree `f'f''(f,f)`:
`\varphi_r([[f, f]]) = (b - a)^T (-M(2e - c)^2 + (eb^T - A)(e - c)^2)` for `2 \le s`, `2 \le r`,
and node-consistent order-1 `T` with `c_{s-1} = 1`. -/
theorem rkrlsVarphi_tallBushy4 {T : ButcherTableau s} (hs : 2 ≤ s) (ho1 : T.IsOrderOne)
    (hnc : T.IsNodeConsistent) (hcs : T.nodes ⟨s - 1, Nat.sub_lt (by omega) zero_lt_one⟩ = 1)
    {r : ℕ} (hr : 2 ≤ r) :
    let e : Fin s → ℝ := fun _ ↦ 1
    let ebT := Matrix.vecMulVec e T.weights
    rkrlsVarphi T r (.node [.node [leaf, leaf]]) =
      dotProduct (T.weights - lastRowVec T)
        (-rkrlsBlockM T *ᵥ (fun i ↦ (2 - T.nodes i) ^ 2) +
          (ebT - T.matrix) *ᵥ (fun i ↦ (e i - T.nodes i) ^ 2)) := by
  have hs0 : 0 < s := by omega
  have hr1 : 1 ≤ r := by omega
  rw [rkrlsVarphi_order4_eq hs hr1 _ (by simp)]
  congr 1; ext j
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
  have hstep := rkrlsAdjoint_block_step T hr1 (.node [leaf, leaf]) (k := 0) (by omega) j
  simp only [Nat.sub_zero] at hstep
  rw [hstep, dite_eq_left (by omega)]
  simp only [Finset.range_zero, Finset.sum_empty, zero_add]
  have hv0 : (fun sj : Fin s ↦ (r : ℝ) ^ ((node [leaf, leaf]).order - 1) *
      rkrlsPhi T r (.node [leaf, leaf])
        (finProdFinEquiv (⟨r - 1, Nat.sub_lt hr1 zero_lt_one⟩, sj))) =
      fun i ↦ (1 - T.nodes i) ^ 2 := by
    ext sj; simpa using block_bushy2_eq hs0 ho1 hnc hcs hr1 (k := 0) (by omega) sj
  have hv1 : (fun sj : Fin s ↦ (r : ℝ) ^ ((node [leaf, leaf]).order - 1) *
      rkrlsPhi T r (.node [leaf, leaf]) (finProdFinEquiv (⟨r - 1 - 1, by omega⟩, sj))) =
      fun i ↦ (2 - T.nodes i) ^ 2 := by
    ext sj
    rw [block_bushy2_eq hs0 ho1 hnc hcs hr1 (k := 1) (by omega) sj]
    norm_num
  rw [hv0, hv1]
  simp [sub_eq_add_neg, add_comm, Matrix.neg_mulVec]

/-- Closed-form adjoint Butcher coefficient for the order-4 tall tree `f'f'f'f`:
`\varphi_r([[[f]]]) = (b - a)^T ((-M + eb^T - A)^2 (e - c) - M(eb^T - A)e)` for `2 \le s`,
`3 \le r`, and node-consistent order-1 `T` with `c_{s-1} = 1`. -/
theorem rkrlsVarphi_tall4 {T : ButcherTableau s} (hs : 2 ≤ s) (ho1 : T.IsOrderOne)
    (hnc : T.IsNodeConsistent) (hcs : T.nodes ⟨s - 1, Nat.sub_lt (by omega) zero_lt_one⟩ = 1)
    {r : ℕ} (hr : 3 ≤ r) :
    let e : Fin s → ℝ := fun _ ↦ 1
    let ebT := Matrix.vecMulVec e T.weights
    rkrlsVarphi T r (.node [.node [.node [leaf]]]) =
      dotProduct (T.weights - lastRowVec T)
        ((-rkrlsBlockM T + ebT - T.matrix) *ᵥ
          ((-rkrlsBlockM T + ebT - T.matrix) *ᵥ (e - T.nodes)) -
          rkrlsBlockM T *ᵥ ((ebT - T.matrix) *ᵥ e)) := by
  have hs0 : 0 < s := by omega
  have hr1 : 1 ≤ r := by omega
  have hr2 : 2 ≤ r := by omega
  rw [rkrlsVarphi_order4_eq hs hr1 _ (by simp)]
  congr 1; ext j
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
  have hstep := rkrlsAdjoint_block_step T hr1 (.node [.node [leaf]]) (k := 0) (by omega) j
  simp only [Nat.sub_zero] at hstep
  rw [hstep, dite_eq_left (by omega)]
  simp only [Finset.range_zero, Finset.sum_empty, zero_add]
  let e : Fin s → ℝ := fun _ ↦ 1
  let ebT := Matrix.vecMulVec e T.weights
  let D := ebT - T.matrix
  let K := -rkrlsBlockM T + ebT - T.matrix
  have hmat : K = -rkrlsBlockM T + D := by simp only [K, D]; abel
  have hM2 : rkrlsBlockM T *ᵥ (2 • e - T.nodes) = rkrlsBlockM T *ᵥ (e - T.nodes) := by
    have hsplit : 2 • e - T.nodes = e + (e - T.nodes) := by ext i; dsimp [e]; ring
    rw [hsplit, Matrix.mulVec_add, rkrlsBlockM_mulVec_const hs0 ho1 hnc hcs 1, zero_add]
  have hM3 : rkrlsBlockM T *ᵥ (3 • e - T.nodes) = rkrlsBlockM T *ᵥ (e - T.nodes) := by
    have hsplit : 3 • e - T.nodes = (fun _ ↦ (2 : ℝ)) + (e - T.nodes) := by
      ext i; dsimp [e]; ring
    rw [hsplit, Matrix.mulVec_add, rkrlsBlockM_mulVec_const hs0 ho1 hnc hcs 2, zero_add]
  have hKeq : K *ᵥ (e - T.nodes) =
      -rkrlsBlockM T *ᵥ (2 • e - T.nodes) + D *ᵥ (e - T.nodes) := by
    rw [Matrix.neg_mulVec, hM2, ← Matrix.neg_mulVec, hmat, Matrix.add_mulVec]
  have hv0 : (fun sj : Fin s ↦ (r : ℝ) ^ ((node [node [leaf]]).order - 1) *
      rkrlsPhi T r (.node [.node [leaf]])
        (finProdFinEquiv (⟨r - 1, Nat.sub_lt hr1 zero_lt_one⟩, sj))) = K *ᵥ (e - T.nodes) := by
    ext sj; rw [block_tall3_zero hs0 ho1 hnc hcs hr2 sj, ← hKeq]
  have hv1 : (fun sj : Fin s ↦ (r : ℝ) ^ ((node [node [leaf]]).order - 1) *
      rkrlsPhi T r (.node [.node [leaf]]) (finProdFinEquiv (⟨r - 1 - 1, by omega⟩, sj))) =
      ebT *ᵥ (e - T.nodes) + D *ᵥ (2 • e - T.nodes) - rkrlsBlockM T *ᵥ (3 • e - T.nodes) := by
    ext sj
    rw [rkrlsPhi_node_scaled]
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
    have hs1 := rkrlsAdjoint_block_step T hr1 (.node [leaf]) (k := 1) (by omega) sj
    rw [hs1, dite_eq_left (by omega)]
    simp only [Finset.sum_range_one, Nat.sub_zero]
    have hb0 : (fun si : Fin s ↦ (r : ℝ) ^ ((node [leaf]).order - 1) *
        rkrlsPhi T r (.node [leaf]) (finProdFinEquiv (⟨r - 1, Nat.sub_lt hr1 zero_lt_one⟩, si))) =
        e - T.nodes := by
      ext si; simpa [e] using block_bushy1_eq hs0 ho1 hnc hcs hr1 (k := 0) (by omega) si
    have hb1 : (fun si : Fin s ↦ (r : ℝ) ^ ((node [leaf]).order - 1) *
        rkrlsPhi T r (.node [leaf]) (finProdFinEquiv (⟨r - 1 - 1, by omega⟩, si))) =
        2 • e - T.nodes := by
      ext si
      rw [block_bushy1_eq hs0 ho1 hnc hcs hr1 (k := 1) (by omega) si]
      simp only [e, Pi.sub_apply, Pi.smul_apply]; norm_num
    have hb2 : (fun si : Fin s ↦ (r : ℝ) ^ ((node [leaf]).order - 1) *
        rkrlsPhi T r (.node [leaf]) (finProdFinEquiv (⟨r - 1 - (1 + 1), by omega⟩, si))) =
        3 • e - T.nodes := by
      ext si
      rw [block_bushy1_eq hs0 ho1 hnc hcs hr1 (k := 2) (by omega) si]
      simp only [e, Pi.sub_apply, Pi.smul_apply]; norm_num
    rw [hb0, hb1, hb2]; rfl
  rw [hv0, hv1]
  have hMv1 : rkrlsBlockM T *ᵥ
        (ebT *ᵥ (e - T.nodes) + D *ᵥ (2 • e - T.nodes) - rkrlsBlockM T *ᵥ (3 • e - T.nodes)) =
      rkrlsBlockM T *ᵥ (D *ᵥ e) + rkrlsBlockM T *ᵥ (K *ᵥ (e - T.nodes)) := by
    have hsplit : 2 • e - T.nodes = e + (e - T.nodes) := by ext i; dsimp [e]; ring
    rw [Matrix.mulVec_sub, Matrix.mulVec_add,
      rkrlsBlockM_mulVec_vecMulVec_one hs0 ho1 hnc hcs (e - T.nodes), zero_add, hsplit,
      Matrix.mulVec_add, Matrix.mulVec_add, hM3, hmat, Matrix.add_mulVec, Matrix.neg_mulVec,
      Matrix.mulVec_add, Matrix.mulVec_neg]
    abel
  rw [hMv1]
  have hfinal : D *ᵥ (K *ᵥ (e - T.nodes)) -
        (rkrlsBlockM T *ᵥ (D *ᵥ e) + rkrlsBlockM T *ᵥ (K *ᵥ (e - T.nodes))) =
      K *ᵥ (K *ᵥ (e - T.nodes)) - rkrlsBlockM T *ᵥ (D *ᵥ e) := by
    nth_rw 3 [hmat]; rw [Matrix.add_mulVec, Matrix.neg_mulVec]; abel
  exact congrFun hfinal j

/-- Closed-form adjoint Butcher coefficient for the order-5 bushy tree `f^{iv}(f,f,f,f)`:
`\varphi_r([f, f, f, f]) = -(b - a)^T (e - c)^4` for `2 \le s`, `1 \le r`, and node-consistent
order-1 `T` with `c_{s-1} = 1`. -/
theorem rkrlsVarphi_bushy4 {T : ButcherTableau s} (hs : 2 ≤ s) (ho1 : T.IsOrderOne)
    (hnc : T.IsNodeConsistent) (hcs : T.nodes ⟨s - 1, Nat.sub_lt (by omega) zero_lt_one⟩ = 1)
    {r : ℕ} (hr : 1 ≤ r) :
    let e : Fin s → ℝ := fun _ ↦ 1
    rkrlsVarphi T r (.node [leaf, leaf, leaf, leaf]) =
      -dotProduct (T.weights - lastRowVec T) (fun i ↦ (e i - T.nodes i) ^ 4) := by
  have hs0 : 0 < s := by omega
  rw [rkrlsVarphi_eq_dotProduct hs hr]
  have hord : (node [leaf, leaf, leaf, leaf]).order = 5 := by simp
  nth_rw 1 [hord]
  rw [show (-1 : ℝ) ^ 5 = -1 by norm_num, neg_one_mul]
  congr 2; ext j
  have hstep := rkrlsAdjoint_block_step_leaf hs0 ho1 hnc hcs hr (k := 0) (by omega) j
  simp only [Nat.sub_zero, zero_add, Nat.cast_one] at hstep
  rw [rkrlsPhi_node_scaled]
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, hstep]
  ring

private lemma rkrlsVarphi_tall3_one {T : ButcherTableau s} (hs : 2 ≤ s) (ho1 : T.IsOrderOne)
    (hnc : T.IsNodeConsistent) (hcs : T.nodes ⟨s - 1, Nat.sub_lt (by omega) zero_lt_one⟩ = 1) :
    let e : Fin s → ℝ := fun _ ↦ 1
    let ebT := Matrix.vecMulVec e T.weights
    rkrlsVarphi T 1 (.node [.node [leaf]]) =
      -dotProduct (T.weights - lastRowVec T) ((ebT - T.matrix) *ᵥ (e - T.nodes)) := by
  have hs0 : 0 < s := by omega
  rw [rkrlsVarphi_eq_dotProduct hs le_rfl]
  have hord : (node [node [leaf]]).order = 3 := by simp
  nth_rw 1 [hord]
  rw [show (-1 : ℝ) ^ 3 = -1 by norm_num, neg_one_mul]
  congr 2; ext j
  rw [rkrlsPhi_node_scaled]
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
  have hstep := rkrlsAdjoint_block_step T le_rfl (.node [leaf]) (k := 0) (by omega) j
  simp only [Nat.sub_zero, Finset.range_zero, Finset.sum_empty, zero_add] at hstep
  rw [hstep, dite_eq_right (by omega), sub_zero]
  have hv0 : (fun sj : Fin s ↦ (1 : ℝ) ^ ((node [leaf]).order - 1) *
      rkrlsPhi T 1 (.node [leaf])
        (finProdFinEquiv (⟨1 - 1, Nat.sub_lt zero_lt_one zero_lt_one⟩, sj))) =
      (fun _ : Fin s ↦ (1 : ℝ)) - T.nodes := by
    ext sj; simpa using block_bushy1_eq hs0 ho1 hnc hcs le_rfl (k := 0) (by omega) sj
  simpa using congrArg (fun v ↦ ((Matrix.vecMulVec (fun _ : Fin s ↦ (1 : ℝ)) T.weights -
    T.matrix) *ᵥ v) j) hv0

end TableOneIdentities

end ButcherTableau

/-! ### Non-Vacuity and Sharpness Witnesses -/

section AdjointWitnesses
open ButcherTableau

private lemma heun_dot_weights_sub_lastRow (v : Fin 2 → ℝ) :
    dotProduct (heunTableau.weights - lastRowVec heunTableau) v =
      (-1 / 2) * v 0 + (1 / 2) * v 1 := by
  simp only [dotProduct, Fin.sum_univ_two, Pi.sub_apply,
    lastRowVec_apply heunTableau (by decide : 0 < 2), heunTableau_weights_apply]
  rw [show (⟨2 - 1, by decide⟩ : Fin 2) = 1 from rfl, heunTableau_matrix_one_zero,
    heunTableau_matrix_of_le (le_refl (1 : Fin 2))]
  ring

private lemma heunTableau_rkrlsVarphi_tall3_two :
    rkrlsVarphi heunTableau 2 (.node [.node [leaf]]) = 1 / 4 := by
  rw [rkrlsVarphi_tall3 le_rfl heunTableau_isOrderOne heunTableau_isNodeConsistent
    heunTableau_nodes_one le_rfl]
  simp only [dotProduct, Fin.sum_univ_two, Pi.sub_apply, Pi.add_apply, Pi.smul_apply,
    Matrix.mulVec, Matrix.sub_apply, Matrix.vecMulVec_apply,
    lastRowVec_apply heunTableau (by decide : 0 < 2), heunTableau_weights_apply,
    heunTableau_nodes_zero, heunTableau_nodes_one, heunTableau_matrix_one_zero]
  norm_num

/-- On the 2-stage explicit Heun tableau, `\varphi_3([[[f]]]) = \varphi_4([[[f]]]) = 3 / 8`,
witnessing the `-M(eb^T - A)e` sign (`+M(eb^T - A)e` would give `-1 / 8`). -/
theorem heunTableau_rkrlsVarphi_tall4 :
    rkrlsVarphi heunTableau 3 (.node [.node [.node [leaf]]]) = 3 / 8 ∧
      rkrlsVarphi heunTableau 4 (.node [.node [.node [leaf]]]) = 3 / 8 := by
  have h3 : rkrlsVarphi heunTableau 3 (.node [.node [.node [leaf]]]) = 3 / 8 := by
    rw [rkrlsVarphi_tall4 le_rfl heunTableau_isOrderOne heunTableau_isNodeConsistent
      heunTableau_nodes_one le_rfl]
    simp only [dotProduct, Fin.sum_univ_two, Pi.sub_apply, Matrix.mulVec, Matrix.sub_apply,
      Matrix.add_apply, Matrix.neg_apply, Matrix.vecMulVec_apply, rkrlsBlockM_apply,
      lastRowVec_apply heunTableau (by decide : 0 < 2), heunTableau_weights_apply,
      heunTableau_nodes_zero, heunTableau_nodes_one, heunTableau_matrix_one_zero]
    norm_num
  have h4 : rkrlsVarphi heunTableau 3 (.node [.node [.node [leaf]]]) =
      rkrlsVarphi heunTableau 4 (.node [.node [.node [leaf]]]) := by
    have hsub := rkrlsVarphi_sub_one_eq le_rfl heunTableau_isOrderOne
      heunTableau_isNodeConsistent heunTableau_nodes_one (r := 4)
      (τ := .node [.node [.node [leaf]]]) (by decide) (by simp)
    rwa [show (4 - 1 : ℕ) = 3 from rfl] at hsub
  exact ⟨h3, h4 ▸ h3⟩

/-- Concrete evaluation on `heunTableau` exercising the remaining closed-form identities for
`leaf`, `[f]`, `[f, f]`, `[f, f, f]`, `[[f], f]`, `[[f, f]]`, and `[f, f, f, f]`. -/
theorem heunTableau_rkrlsVarphi_table :
    rkrlsVarphi heunTableau 1 leaf = 0 ∧
      rkrlsVarphi heunTableau 1 (.node [leaf]) = -1 / 2 ∧
      rkrlsVarphi heunTableau 1 (.node [leaf, leaf]) = 1 / 2 ∧
      rkrlsVarphi heunTableau 1 (.node [leaf, leaf, leaf]) = -1 / 2 ∧
      rkrlsVarphi heunTableau 2 (.node [.node [leaf], leaf]) = 0 ∧
      rkrlsVarphi heunTableau 2 (.node [.node [leaf, leaf]]) = 1 / 4 ∧
      rkrlsVarphi heunTableau 1 (.node [leaf, leaf, leaf, leaf]) = 1 / 2 := by
  have hleaf : rkrlsVarphi heunTableau 1 leaf = 0 :=
    rkrlsVarphi_leaf le_rfl heunTableau_isOrderOne heunTableau_isNodeConsistent
      heunTableau_nodes_one le_rfl
  have hb1 : rkrlsVarphi heunTableau 1 (.node [leaf]) = -1 / 2 := by
    rw [rkrlsVarphi_bushy1 le_rfl heunTableau_isOrderOne heunTableau_isNodeConsistent
      heunTableau_nodes_one le_rfl, heun_dot_weights_sub_lastRow]; norm_num
  have hb2 : rkrlsVarphi heunTableau 1 (.node [leaf, leaf]) = 1 / 2 := by
    rw [rkrlsVarphi_bushy2 le_rfl heunTableau_isOrderOne heunTableau_isNodeConsistent
      heunTableau_nodes_one le_rfl, heun_dot_weights_sub_lastRow]; norm_num
  have hb3 : rkrlsVarphi heunTableau 1 (.node [leaf, leaf, leaf]) = -1 / 2 := by
    rw [rkrlsVarphi_bushy3 le_rfl heunTableau_isOrderOne heunTableau_isNodeConsistent
      heunTableau_nodes_one le_rfl, heun_dot_weights_sub_lastRow]; norm_num
  have hfork : rkrlsVarphi heunTableau 2 (.node [.node [leaf], leaf]) = 0 := by
    rw [rkrlsVarphi_fork4 le_rfl heunTableau_isOrderOne heunTableau_isNodeConsistent
      heunTableau_nodes_one le_rfl]
    simp only [dotProduct, Fin.sum_univ_two, Pi.sub_apply, Pi.add_apply, Pi.smul_apply,
      Matrix.mulVec, Matrix.sub_apply, Matrix.vecMulVec_apply,
      lastRowVec_apply heunTableau (by decide : 0 < 2), heunTableau_weights_apply,
      heunTableau_nodes_zero, heunTableau_nodes_one, heunTableau_matrix_one_zero]
    norm_num
  have htb4 : rkrlsVarphi heunTableau 2 (.node [.node [leaf, leaf]]) = 1 / 4 := by
    rw [rkrlsVarphi_tallBushy4 le_rfl heunTableau_isOrderOne
      heunTableau_isNodeConsistent heunTableau_nodes_one le_rfl]
    simp only [dotProduct, Fin.sum_univ_two, Pi.sub_apply, Pi.add_apply, Matrix.mulVec,
      Matrix.sub_apply, Matrix.vecMulVec_apply,
      lastRowVec_apply heunTableau (by decide : 0 < 2), heunTableau_weights_apply,
      heunTableau_nodes_zero, heunTableau_nodes_one, heunTableau_matrix_one_zero]
    norm_num
  have hb4 : rkrlsVarphi heunTableau 1 (.node [leaf, leaf, leaf, leaf]) = 1 / 2 := by
    rw [rkrlsVarphi_bushy4 le_rfl heunTableau_isOrderOne heunTableau_isNodeConsistent
      heunTableau_nodes_one le_rfl, heun_dot_weights_sub_lastRow]; norm_num
  exact ⟨hleaf, hb1, hb2, hb3, hfork, htb4, hb4⟩

/-- Order-bound sharpness witness on `heunTableau`: for `\rho([[f]]) = 3 > 1`,
`\varphi_1([[f]]) = 1 / 2 \ne 1 / 4 = \varphi_2([[f]])`. -/
theorem heunTableau_rkrlsVarphi_invariance_sharp :
    rkrlsVarphi heunTableau 1 (.node [.node [leaf]]) = 1 / 2 ∧
      rkrlsVarphi heunTableau 1 (.node [.node [leaf]]) ≠
        rkrlsVarphi heunTableau 2 (.node [.node [leaf]]) := by
  have h1 : rkrlsVarphi heunTableau 1 (.node [.node [leaf]]) = 1 / 2 := by
    rw [rkrlsVarphi_tall3_one le_rfl heunTableau_isOrderOne
      heunTableau_isNodeConsistent heunTableau_nodes_one]
    simp only [dotProduct, Fin.sum_univ_two, Pi.sub_apply, Matrix.mulVec, Matrix.sub_apply,
      Matrix.vecMulVec_apply, lastRowVec_apply heunTableau (by decide : 0 < 2),
      heunTableau_weights_apply, heunTableau_nodes_zero, heunTableau_nodes_one,
      heunTableau_matrix_one_zero]
    norm_num
  refine ⟨h1, ?_⟩
  rw [h1, heunTableau_rkrlsVarphi_tall3_two]
  norm_num

/-- Non-vacuity witness on the classical 4-stage RK4 tableau (`s = 4`, `c_3 = 1`), evaluating
`\varphi_r` on trees up to order 4 and verifying `\varphi_3([[[f]]]) = \varphi_4([[[f]]])`. -/
theorem classicRK4Tableau_rkrlsVarphi_invariance :
    rkrlsVarphi classicRK4Tableau 1 (.node [leaf]) = 0 ∧
      rkrlsVarphi classicRK4Tableau 1 (.node [leaf, leaf]) = -1 / 12 ∧
      rkrlsVarphi classicRK4Tableau 2 (.node [.node [leaf]]) = 1 / 12 ∧
      rkrlsVarphi classicRK4Tableau 3 (.node [.node [.node [leaf]]]) = -5 / 36 ∧
      rkrlsVarphi classicRK4Tableau 3 (.node [.node [.node [leaf]]]) =
        rkrlsVarphi classicRK4Tableau 4 (.node [.node [.node [leaf]]]) := by
  have ho1 : classicRK4Tableau.IsOrderOne :=
    (isOrder_one_iff_isOrderOne classicRK4Tableau).mp
      (classicRK4Tableau_isOrder_four.mono (by omega))
  have hnc : classicRK4Tableau.IsNodeConsistent := classicRK4Tableau_isNodeConsistent
  have hcs : classicRK4Tableau.nodes ⟨4 - 1, Nat.sub_lt (by decide) zero_lt_one⟩ = 1 := by
    simp [classicRK4Tableau_nodes_apply]
  have hs : 2 ≤ 4 := by decide
  have hrow2 : rkrlsVarphi classicRK4Tableau 1 (.node [leaf]) = 0 := by
    rw [rkrlsVarphi_bushy1 hs ho1 hnc hcs le_rfl]
    simp only [dotProduct, Fin.sum_univ_four, Pi.sub_apply,
      lastRowVec_apply classicRK4Tableau (by decide : 0 < 4),
      classicRK4Tableau_weights_apply, classicRK4Tableau_matrix_apply,
      classicRK4Tableau_nodes_apply]
    norm_num
  have hrow3 : rkrlsVarphi classicRK4Tableau 1 (.node [leaf, leaf]) = -1 / 12 := by
    rw [rkrlsVarphi_bushy2 hs ho1 hnc hcs le_rfl]
    simp only [dotProduct, Fin.sum_univ_four, Pi.sub_apply,
      lastRowVec_apply classicRK4Tableau (by decide : 0 < 4),
      classicRK4Tableau_weights_apply, classicRK4Tableau_matrix_apply,
      classicRK4Tableau_nodes_apply]
    norm_num
  have hrow4 : rkrlsVarphi classicRK4Tableau 2 (.node [.node [leaf]]) = 1 / 12 := by
    rw [rkrlsVarphi_tall3 hs ho1 hnc hcs le_rfl]
    simp only [dotProduct, Fin.sum_univ_four, Pi.sub_apply, Pi.add_apply, Pi.smul_apply,
      Matrix.mulVec, Matrix.sub_apply, Matrix.vecMulVec_apply,
      lastRowVec_apply classicRK4Tableau (by decide : 0 < 4),
      classicRK4Tableau_weights_apply, classicRK4Tableau_matrix_apply,
      classicRK4Tableau_nodes_apply]
    norm_num
  have hrow8 : rkrlsVarphi classicRK4Tableau 3 (.node [.node [.node [leaf]]]) = -5 / 36 := by
    rw [rkrlsVarphi_tall4 hs ho1 hnc hcs le_rfl]
    simp only [dotProduct, Fin.sum_univ_four, Pi.sub_apply, Matrix.mulVec, Matrix.sub_apply,
      Matrix.add_apply, Matrix.neg_apply, Matrix.vecMulVec_apply, rkrlsBlockM_apply,
      lastRowVec_apply classicRK4Tableau (by decide : 0 < 4),
      classicRK4Tableau_weights_apply, classicRK4Tableau_matrix_apply,
      classicRK4Tableau_nodes_apply]
    norm_num
  have hinv : rkrlsVarphi classicRK4Tableau 3 (.node [.node [.node [leaf]]]) =
      rkrlsVarphi classicRK4Tableau 4 (.node [.node [.node [leaf]]]) := by
    have hsub := rkrlsVarphi_sub_one_eq hs ho1 hnc hcs (r := 4)
      (τ := .node [.node [.node [leaf]]]) (by decide) (by simp)
    rwa [show (4 - 1 : ℕ) = 3 from rfl] at hsub
  exact ⟨hrow2, hrow3, hrow4, hrow8, hinv⟩

end AdjointWitnesses

end Papers.arxiv_2607_06788
