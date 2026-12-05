module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Justo E. Karell, "Spectral Analysis and
   Redistribution Thresholds for Cut-Cell Finite-Volume Methods", arXiv:2607.28808,
   https://arxiv.org/abs/2607.28808. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.LinearAlgebra.Matrix.Permutation
public import Mathlib.Topology.Order.Basic

import Mathlib.Algebra.Polynomial.Splits
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Topology.MetricSpace.Contracting
import TauCeti.Analysis.Complex.Conformal.Rouche
import TauCeti.Analysis.Polynomial.Order

/-!
# Characteristic Polynomial and Localized Root of the 1D Cut-Cell Upwind Model (`arXiv:2607.28808`)

This module formalizes Sections 2.1–2.2 (through `\eqref{eq:qu}` and root separation) of
Justo E. Karell, *"Spectral Analysis and Redistribution Thresholds for Cut-Cell Finite-Volume
Methods"* (`arXiv:2607.28808`), in Lean 4 under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `Papers.arxiv_2607_28808.backgroundUpwindMatrix`: uniform periodic first-order upwind matrix
  `A_bg` at background CFL `lam`.
* `Papers.arxiv_2607_28808.cutCellUpwindMatrix`: one-cut-cell periodic upwind matrix `A` with
  cut cell `c` of volume fraction `alpha`, together with constant-vector invariance, cyclic shift
  conjugation, and the rank-one perturbation identity.
* `Papers.arxiv_2607_28808.upwindCharPoly` and `Papers.arxiv_2607_28808.eigenvalueOfRoot`:
  characteristic polynomial `P_alpha(q) = q ^ N - (1 - alpha) * q - alpha` and eigenvalue map
  `mu(q) = 1 - lam + lam / q`, together with exact determinant and root-multiset factorizations.
* `Papers.arxiv_2607_28808.localizedRoot`: real localized root `q_u(alpha)` constructed via
  Banach's contraction mapping theorem (`ContractingWith.fixedPoint`), proved simple via Rouché's
  theorem (`TauCeti.rouche_add`), with `q_u(alpha) = -alpha / (1 - alpha) + O(alpha ^ N)` and
  `1 / 2 < ‖q‖` for all other roots.

## Source correspondence

* Section 2.1 (`\eqref{eq:A}`, `\eqref{eq:rankone}`): `backgroundUpwindMatrix`,
  `cutCellUpwindMatrix`, `cutCellUpwindMatrix_mulVec_const`, `cutCellUpwindMatrix_reindex`,
  `cutCellUpwindMatrix_eq_background_add_rankOne`.
* Section 2.2 (`\eqref{eq:qdef}`–`\eqref{eq:qu}`): `upwindCharPoly`, `eigenvalueOfRoot`,
  `det_sub_cutCellUpwindMatrix_eval`, `charpoly_roots_cutCellUpwindMatrix`, `localizedRoot`,
  `rootMultiplicity_upwindCharPoly_localizedRoot`, `localizedRoot_isBigO`,
  `norm_gt_half_of_isRoot_upwindCharPoly_ne`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter Matrix Metric Polynomial Topology
open scoped Asymptotics

namespace Papers.arxiv_2607_28808

/-! ### Section 2.1: Model problem and update operator -/

/-- Uniform periodic first-order upwind update matrix on `N` cells at background CFL `lam`. -/
@[expose] def backgroundUpwindMatrix (N : ℕ) [NeZero N] (lam : ℝ) :
    Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun i j ↦ (if j = i then 1 - lam else 0) + (if j = i - 1 then lam else 0)

/-- Definitional equation for `backgroundUpwindMatrix`. -/
theorem backgroundUpwindMatrix_def (N : ℕ) [NeZero N] (lam : ℝ) :
    backgroundUpwindMatrix N lam =
      Matrix.of fun i j ↦ (if j = i then 1 - lam else 0) + (if j = i - 1 then lam else 0) :=
  rfl

@[simp]
theorem backgroundUpwindMatrix_apply (N : ℕ) [NeZero N] (lam : ℝ) (i j : Fin N) :
    backgroundUpwindMatrix N lam i j =
      (if j = i then 1 - lam else 0) + (if j = i - 1 then lam else 0) :=
  rfl

@[simp]
theorem backgroundUpwindMatrix_mulVec (N : ℕ) [NeZero N] (lam : ℝ) (U : Fin N → ℝ) (i : Fin N) :
    (backgroundUpwindMatrix N lam).mulVec U i = (1 - lam) * U i + lam * U (i - 1) := by
  simp [Matrix.mulVec, dotProduct, add_mul, Finset.sum_add_distrib]

/-- One-cut-cell periodic first-order upwind matrix on `N` cells with cut cell `c` of volume
fraction `alpha` and background CFL `lam`. -/
@[expose] def cutCellUpwindMatrix (N : ℕ) [NeZero N] (c : Fin N) (alpha lam : ℝ) :
    Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun i j ↦
    let lam_i := if i = c then lam / alpha else lam
    (if j = i then 1 - lam_i else 0) + (if j = i - 1 then lam_i else 0)

/-- Definitional equation for `cutCellUpwindMatrix`. -/
theorem cutCellUpwindMatrix_def (N : ℕ) [NeZero N] (c : Fin N) (alpha lam : ℝ) :
    cutCellUpwindMatrix N c alpha lam =
      Matrix.of fun i j ↦
        let lam_i := if i = c then lam / alpha else lam
        (if j = i then 1 - lam_i else 0) + (if j = i - 1 then lam_i else 0) :=
  rfl

@[simp]
theorem cutCellUpwindMatrix_apply (N : ℕ) [NeZero N] (c : Fin N) (alpha lam : ℝ)
    (i j : Fin N) :
    cutCellUpwindMatrix N c alpha lam i j =
      (if j = i then 1 - (if i = c then lam / alpha else lam) else 0) +
        (if j = i - 1 then (if i = c then lam / alpha else lam) else 0) :=
  rfl

@[simp]
theorem cutCellUpwindMatrix_mulVec (N : ℕ) [NeZero N] (c : Fin N) (alpha lam : ℝ)
    (U : Fin N → ℝ) (i : Fin N) :
    (cutCellUpwindMatrix N c alpha lam).mulVec U i =
      if i = c then (1 - lam / alpha) * U c + (lam / alpha) * U (c - 1)
      else (1 - lam) * U i + lam * U (i - 1) := by
  simp only [Matrix.mulVec, dotProduct, cutCellUpwindMatrix_apply, add_mul, Finset.sum_add_distrib,
    ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  split_ifs with hi <;> [subst hi; skip] <;> rfl

/-- Every row of `cutCellUpwindMatrix` has row sum `1`, so constant vectors are fixed points. -/
theorem cutCellUpwindMatrix_mulVec_const (N : ℕ) [NeZero N] (c : Fin N) (alpha lam x : ℝ) :
    (cutCellUpwindMatrix N c alpha lam).mulVec (Function.const (Fin N) x) =
      Function.const (Fin N) x := by
  ext i; simp only [cutCellUpwindMatrix_mulVec, Function.const_apply]; split_ifs <;> ring

/-- Cyclic translation `i ↦ c + i` conjugates `cutCellUpwindMatrix N c alpha lam` to
`cutCellUpwindMatrix N 0 alpha lam` via `Matrix.reindex`. -/
theorem cutCellUpwindMatrix_reindex (N : ℕ) [NeZero N] (c : Fin N) (alpha lam : ℝ) :
    Matrix.reindex (Equiv.addLeft c).symm (Equiv.addLeft c).symm
        (cutCellUpwindMatrix N c alpha lam) =
      cutCellUpwindMatrix N 0 alpha lam := by
  ext i j
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm, Equiv.coe_addLeft,
    cutCellUpwindMatrix_apply]
  have hi : c + i = c ↔ i = 0 := ⟨fun h ↦ by simpa using congrArg (· - c) h, by rintro rfl; simp⟩
  have hij1 : c + j = c + i - 1 ↔ j = i - 1 := by rw [add_sub_assoc]; exact add_left_cancel_iff
  simp only [hi, add_left_cancel_iff, hij1]

/-- Permutation-matrix conjugation relating cut cell `c` to cut cell `0`. -/
theorem cutCellUpwindMatrix_conj_permMatrix (N : ℕ) [NeZero N] (c : Fin N) (alpha lam : ℝ) :
    (Equiv.addLeft c).permMatrix ℝ * cutCellUpwindMatrix N c alpha lam *
        ((Equiv.addLeft c).permMatrix ℝ)ᵀ =
      cutCellUpwindMatrix N 0 alpha lam := by
  classical
  ext i j
  rw [Matrix.mul_apply]
  have h1 : ∀ k : Fin N,
      ((Equiv.addLeft c).permMatrix ℝ * cutCellUpwindMatrix N c alpha lam) i k =
        cutCellUpwindMatrix N c alpha lam (c + i) k := by
    intro k
    rw [Matrix.mul_apply]
    simp only [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply,
      Equiv.coe_addLeft, Option.mem_def, Option.some.injEq]
    rw [Finset.sum_eq_single (c + i) (fun r _ hr ↦ by simp [hr.symm])
      (fun h ↦ absurd (Finset.mem_univ _) h)]
    simp
  simp_rw [h1]
  simp only [Matrix.transpose_apply, Equiv.Perm.permMatrix, PEquiv.toMatrix_apply,
    Equiv.toPEquiv_apply, Equiv.coe_addLeft, Option.mem_def, Option.some.injEq]
  rw [Finset.sum_eq_single (c + j) (fun k _ hk ↦ by simp [hk.symm])
    (fun h ↦ absurd (Finset.mem_univ _) h)]
  simp only [↓reduceIte, mul_one]
  simpa [Matrix.reindex_apply] using
    congrArg (fun M : Matrix (Fin N) (Fin N) ℝ ↦ M i j) (cutCellUpwindMatrix_reindex N c alpha lam)

/-- Exact rank-one perturbation identity: `cutCellUpwindMatrix` differs from
`backgroundUpwindMatrix` by `(lam / alpha - lam) • e_c (e_{c-1} - e_c)ᵀ`. -/
theorem cutCellUpwindMatrix_eq_background_add_rankOne (N : ℕ) [NeZero N] (c : Fin N)
    (alpha lam : ℝ) :
    cutCellUpwindMatrix N c alpha lam =
      backgroundUpwindMatrix N lam +
        (lam / alpha - lam) •
          Matrix.vecMulVec (Pi.single c 1) (Pi.single (c - 1) 1 - Pi.single c 1) := by
  classical
  ext i j
  simp only [cutCellUpwindMatrix_apply, Matrix.add_apply, backgroundUpwindMatrix_apply,
    Matrix.smul_apply, smul_eq_mul, Matrix.vecMulVec_apply, Pi.sub_apply, Pi.single_apply]
  by_cases hi : i = c
  · subst hi; by_cases hij : i - 1 = i
    · rw [hij]; by_cases hj : j = i <;> simp [hj]
    · have hij' : i ≠ i - 1 := fun h ↦ hij h.symm
      by_cases hj1 : j = i - 1
      · subst hj1; simp [hij]
      · by_cases hj2 : j = i
        · subst hj2; simp [hij']
        · simp [hj1, hj2]
  · simp [hi]

/-! ### Section 2.2: Characteristic polynomial and eigenvalue bridge -/

/-- Characteristic polynomial `P_alpha(q) = q ^ N - (1 - alpha) * q - alpha`. -/
@[expose] def upwindCharPoly (N : ℕ) (alpha : ℂ) : Polynomial ℂ :=
  Polynomial.X ^ N - Polynomial.C (1 - alpha) * Polynomial.X - Polynomial.C alpha

/-- Definitional equation for `upwindCharPoly`. -/
theorem upwindCharPoly_def (N : ℕ) (alpha : ℂ) :
    upwindCharPoly N alpha =
      Polynomial.X ^ N - Polynomial.C (1 - alpha) * Polynomial.X - Polynomial.C alpha :=
  rfl

@[simp]
theorem upwindCharPoly_eval (N : ℕ) (alpha q : ℂ) :
    (upwindCharPoly N alpha).eval q = q ^ N - (1 - alpha) * q - alpha := by
  simp [upwindCharPoly_def]

/-- `q = 1` is always a root of `upwindCharPoly N alpha`. -/
theorem isRoot_upwindCharPoly_one (N : ℕ) (alpha : ℂ) :
    (upwindCharPoly N alpha).IsRoot 1 := by
  rw [Polynomial.IsRoot.def, upwindCharPoly_eval]; ring

/-- Every root of `upwindCharPoly N alpha` is nonzero whenever `alpha ≠ 0` and `N ≠ 0`. -/
theorem ne_zero_of_isRoot_upwindCharPoly {N : ℕ} (hN : N ≠ 0) {alpha q : ℂ} (hα : alpha ≠ 0)
    (hq : (upwindCharPoly N alpha).IsRoot q) : q ≠ 0 := by
  rintro rfl; rw [Polynomial.IsRoot.def, upwindCharPoly_eval, zero_pow hN] at hq
  exact hα (by linear_combination -hq)

/-- For `N ≥ 2`, `upwindCharPoly N alpha` is monic of `natDegree = N`. -/
theorem upwindCharPoly_monic_and_natDegree {N : ℕ} (hN : 2 ≤ N) (alpha : ℂ) :
    (upwindCharPoly N alpha).Monic ∧ (upwindCharPoly N alpha).natDegree = N := by
  let r : Polynomial ℂ := -(Polynomial.C (1 - alpha) * Polynomial.X + Polynomial.C alpha)
  have hr_nat : r.natDegree ≤ 1 := by
    rw [Polynomial.natDegree_neg]
    exact (Polynomial.natDegree_add_le _ _).trans
      (max_le ((Polynomial.natDegree_C_mul_le _ _).trans (by simp)) (by simp))
  have hr_lt_nat : r.natDegree < (Polynomial.X ^ N : Polynomial ℂ).natDegree := by
    rw [Polynomial.natDegree_X_pow]; exact lt_of_le_of_lt hr_nat (by omega)
  have hr_lt_deg : r.degree < (Polynomial.X ^ N : Polynomial ℂ).degree := by
    rw [Polynomial.degree_X_pow]
    exact lt_of_le_of_lt Polynomial.degree_le_natDegree
      (WithBot.coe_lt_coe.mpr (by rw [Polynomial.natDegree_X_pow] at hr_lt_nat; exact hr_lt_nat))
  rw [show upwindCharPoly N alpha = Polynomial.X ^ N + r by simp only [upwindCharPoly_def, r]; ring]
  exact ⟨(Polynomial.monic_X_pow N).add_of_left hr_lt_deg,
    (Polynomial.natDegree_add_eq_left_of_natDegree_lt hr_lt_nat).trans
      (Polynomial.natDegree_X_pow N)⟩

/-- Eigenvalue map `mu(q) = 1 - lam + lam / q` associated with a nonzero root `q`. -/
@[expose] def eigenvalueOfRoot (_alpha lam q : ℂ) : ℂ := 1 - lam + lam / q

/-- Definitional equation for `eigenvalueOfRoot`. -/
theorem eigenvalueOfRoot_def (alpha lam q : ℂ) :
    eigenvalueOfRoot alpha lam q = 1 - lam + lam / q :=
  rfl

@[simp]
theorem eigenvalueOfRoot_one (alpha lam : ℂ) :
    eigenvalueOfRoot alpha lam 1 = 1 := by
  simp [eigenvalueOfRoot_def]

@[simp]
theorem eigenvalueOfRoot_ofReal (alpha lam q : ℝ) :
    eigenvalueOfRoot (alpha : ℂ) (lam : ℂ) (q : ℂ) = ((1 - lam + lam / q : ℝ) : ℂ) := by
  simp only [eigenvalueOfRoot_def]; push_cast; ring

private lemma fin_succ_sub_one {m : ℕ} (i' : Fin m) :
    (i'.succ - 1 : Fin (m + 1)) = i'.castSucc := by
  ext; simp [Fin.val_sub_one_of_ne_zero (Fin.succ_ne_zero i')]

private lemma sub_pow_eq {R : Type*} [CommRing R] (a b : R) (n : ℕ) :
    (a - b) * ∑ j ∈ Finset.range n, a ^ j * b ^ (n - 1 - j) = a ^ n - b ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, Nat.add_sub_cancel, Nat.sub_self, pow_zero, mul_one, mul_add]
    have hterm : ∀ j ∈ Finset.range n,
        a ^ j * b ^ (n - j) = b * (a ^ j * b ^ (n - 1 - j)) := fun j hj ↦ by
      have hjlt := Finset.mem_range.mp hj
      rw [show n - j = (n - 1 - j) + 1 by omega, pow_succ]; ring
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, mul_left_comm, ih, pow_succ]; ring

/-- Exact eigenvector formula: if `q` is a root of `upwindCharPoly N (alpha : ℂ)` with `alpha ≠ 0`,
then `v_i = q ^ (i - c).val` is an eigenvector of `(cutCellUpwindMatrix N c alpha lam).map ofReal`
with eigenvalue `eigenvalueOfRoot alpha lam q`. -/
theorem cutCellUpwindMatrix_map_mulVec_pow {N : ℕ} [NeZero N] (c : Fin N)
    {alpha : ℝ} (hα : alpha ≠ 0) (lam : ℝ) {q : ℂ}
    (hq : (upwindCharPoly N (alpha : ℂ)).IsRoot q) :
    ((cutCellUpwindMatrix N c alpha lam).map Complex.ofReal).mulVec
        (fun i ↦ q ^ (i - c).val) =
      eigenvalueOfRoot alpha lam q • (fun i ↦ q ^ (i - c).val) := by
  have hq0 : q ≠ 0 :=
    ne_zero_of_isRoot_upwindCharPoly (NeZero.ne N) (Complex.ofReal_ne_zero.mpr hα) hq
  have hroot : q ^ N - (1 - (alpha : ℂ)) * q - (alpha : ℂ) = 0 := by
    simpa [Polynomial.IsRoot.def] using hq
  ext i
  simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, cutCellUpwindMatrix_apply,
    Pi.smul_apply, smul_eq_mul, eigenvalueOfRoot_def]
  have hsum : ∀ (a b : ℝ),
      (∑ x : Fin N, ((if x = i then a else 0) + if x = i - 1 then b else 0 : ℝ) *
        q ^ (x - c).val) =
      (a : ℂ) * q ^ (i - c).val + (b : ℂ) * q ^ (i - 1 - c).val := fun a b ↦ by
    simp only [Complex.ofReal_add, add_mul, Finset.sum_add_distrib]
    rw [Finset.sum_eq_single i (fun x _ hx ↦ by simp [hx])
        (fun h ↦ absurd (Finset.mem_univ _) h),
      Finset.sum_eq_single (i - 1) (fun x _ hx ↦ by simp [hx])
        (fun h ↦ absurd (Finset.mem_univ _) h)]
    simp
  by_cases hi : i = c
  · subst hi; simp only [↓reduceIte, hsum, sub_self, Fin.val_zero, pow_zero, mul_one]
    have hval : ((-1 : Fin N) : ℕ) = N - 1 := by
      obtain ⟨m, hm⟩ : ∃ m, N = m + 1 := ⟨N - 1, (Nat.sub_add_cancel (NeZero.pos N)).symm⟩
      subst hm; simp
    rw [show i - 1 - i = (-1 : Fin N) by abel, hval]
    rw [show q ^ N = q ^ (N - 1) * q by rw [← pow_succ, Nat.sub_add_cancel (NeZero.pos N)]] at hroot
    have hαC : (alpha : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hα
    push_cast; field_simp; linear_combination (lam : ℂ) * hroot
  · simp only [hi, ↓reduceIte, hsum]
    have hpos : 0 < (i - c).val := Nat.pos_of_ne_zero fun h0 ↦ hi (sub_eq_zero.mp (Fin.ext h0))
    have hval : ((i - c - 1 : Fin N) : ℕ) = (i - c).val - 1 :=
      Fin.val_sub_one_of_ne_zero fun h0 ↦ by simp [h0] at hpos
    rw [show i - 1 - c = (i - c) - 1 by abel, hval,
      show q ^ (i - c).val = q ^ ((i - c).val - 1) * q by
        rw [← pow_succ, Nat.sub_add_cancel hpos]]
    push_cast; field_simp

private lemma det_replace_col_zero {m : ℕ} (M : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ)
    {v : Fin (m + 1) → ℂ} (hv0 : v 0 = 1) :
    (Matrix.of fun i j ↦ if j = 0 then (M.mulVec v) i else M i j).det = M.det := by
  let step : ℕ → Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ := fun k ↦
    Matrix.of fun i j ↦
      if j = 0 then M i 0 + ∑ r ∈ Finset.range k,
        if hr : r + 1 < m + 1 then v ⟨r + 1, hr⟩ * M i ⟨r + 1, hr⟩ else 0
      else M i j
  have hstep : ∀ k, (step k).det = M.det := fun k ↦ by
    induction k with
    | zero => congr 1; ext i j; by_cases hj : j = 0 <;> simp [step, hj]
    | succ k ih =>
      by_cases hk : k + 1 < m + 1
      · let j₀ : Fin (m + 1) := ⟨k + 1, hk⟩
        have hj₀ : (0 : Fin (m + 1)) ≠ j₀ := Fin.ne_of_val_ne (Nat.zero_ne_add_one k)
        have hcol : step (k + 1) =
            (step k).updateCol 0 ((step k).col 0 + v j₀ • (step k).col j₀) := by
          ext i j
          by_cases hj : j = 0
          · subst hj
            simp only [step, Matrix.of_apply, Matrix.updateCol_apply, ↓reduceIte, Pi.add_apply,
              Pi.smul_apply, Matrix.col_apply, smul_eq_mul]
            rw [Finset.sum_range_succ, dite_eq_left hk]
            simp only [hj₀.symm, ↓reduceIte, j₀]; ring
          · simp [step, hj]
        have hcol_eq : ∀ i : Fin (m + 1),
            ((step k).updateCol 0 ((step k).col j₀)) i 0 =
              ((step k).updateCol 0 ((step k).col j₀)) i j₀ := fun i ↦ by
          simp [hj₀.symm]
        rw [hcol, Matrix.det_updateCol_add,
          show (step k).updateCol 0 ((step k).col 0) = step k by
            ext i j; by_cases hj : j = 0 <;> simp [hj],
          Matrix.det_updateCol_smul, ih, Matrix.det_zero_of_column_eq hj₀ hcol_eq,
          mul_zero, add_zero]
      · rw [show step (k + 1) = step k by
          ext i j
          by_cases hj : j = 0
          · subst hj; simp only [step, Matrix.of_apply, ↓reduceIte]
            rw [Finset.sum_range_succ, dite_eq_right hk, add_zero]
          · simp [step, hj], ih]
  convert hstep m using 2
  ext i j; simp only [step, Matrix.of_apply]
  split_ifs with hj
  · subst hj; rw [Matrix.mulVec, dotProduct, Fin.sum_univ_succ, hv0, mul_one]
    congr 1; rw [Finset.sum_fin_eq_sum_range]
    refine Finset.sum_congr rfl fun r hr ↦ ?_
    have hr' : r < m := Finset.mem_range.mp hr
    rw [dite_eq_left (Nat.succ_lt_succ hr'), dite_eq_left hr']
    simp only [Fin.succ_mk, mul_comm]
  · rfl

/-- Determinant identity for `eigenvalueOfRoot alpha lam q • 1 - A` when `N ≥ 2`, `alpha ≠ 0`, and
`q ≠ 0`. -/
theorem det_sub_cutCellUpwindMatrix_eval {N : ℕ} [NeZero N] (hN : 2 ≤ N) (c : Fin N)
    {alpha : ℝ} (hα : alpha ≠ 0) (lam : ℝ) {q : ℂ} (hq : q ≠ 0) :
    ((eigenvalueOfRoot alpha lam q) • (1 : Matrix (Fin N) (Fin N) ℂ) -
        (cutCellUpwindMatrix N c alpha lam).map Complex.ofReal).det =
      -(1 / (alpha : ℂ)) * ((lam : ℂ) / q) ^ N * (upwindCharPoly N (alpha : ℂ)).eval q := by
  obtain ⟨m, rfl⟩ : ∃ m, N = m + 1 := ⟨N - 1, (Nat.sub_add_cancel (by omega)).symm⟩
  have hm_pos : 0 < m := by omega
  have hre :
      Matrix.reindex (Equiv.addLeft c).symm (Equiv.addLeft c).symm
          ((eigenvalueOfRoot alpha lam q) • (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ) -
            (cutCellUpwindMatrix (m + 1) c alpha lam).map Complex.ofReal) =
        (eigenvalueOfRoot alpha lam q) • (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ) -
          (cutCellUpwindMatrix (m + 1) 0 alpha lam).map Complex.ofReal := by
    ext i j
    have h1 : cutCellUpwindMatrix (m + 1) c alpha lam (c + i) (c + j) =
        cutCellUpwindMatrix (m + 1) 0 alpha lam i j := by
      simpa [Matrix.reindex_apply] using congrArg
        (fun X : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ ↦ X i j)
        (cutCellUpwindMatrix_reindex (m + 1) c alpha lam)
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm, Equiv.coe_addLeft,
      Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, Matrix.map_apply, h1]
    simp
  rw [← Matrix.det_reindex_self (Equiv.addLeft c).symm, hre]
  set M : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ :=
    (eigenvalueOfRoot alpha lam q) • 1 -
      (cutCellUpwindMatrix (m + 1) 0 alpha lam).map Complex.ofReal
  let v : Fin (m + 1) → ℂ := fun j ↦ q ^ (j : ℕ)
  let M' : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ :=
    Matrix.of fun i j ↦ if j = 0 then (M.mulVec v) i else M i j
  rw [← det_replace_col_zero M (by simp [v] : v 0 = 1)]
  change M'.det = _
  have hrow_sum : ∀ (i : Fin (m + 1)) (a b : ℝ),
      (∑ x : Fin (m + 1),
        ((if x = i then a else 0) + if x = i - 1 then b else 0 : ℝ) * v x) =
      (a : ℂ) * v i + (b : ℂ) * v (i - 1) := fun i a b ↦ by
    simp only [Complex.ofReal_add, add_mul, Finset.sum_add_distrib]
    rw [Finset.sum_eq_single i (fun x _ hx ↦ by simp [hx])
        (fun h ↦ absurd (Finset.mem_univ _) h),
      Finset.sum_eq_single (i - 1) (fun x _ hx ↦ by simp [hx])
        (fun h ↦ absurd (Finset.mem_univ _) h)]
    simp
  have hM_mul : ∀ i : Fin (m + 1), (M.mulVec v) i =
      eigenvalueOfRoot alpha lam q * v i -
        (((if i = 0 then 1 - lam / alpha else 1 - lam : ℝ) : ℂ) * v i +
          ((if i = 0 then lam / alpha else lam : ℝ) : ℂ) * v (i - 1)) := fun i ↦ by
    simp only [M, Matrix.mulVec, dotProduct, Matrix.sub_apply, Matrix.smul_apply,
      Matrix.one_apply, smul_eq_mul, Matrix.map_apply, cutCellUpwindMatrix_apply,
      sub_mul, Finset.sum_sub_distrib, hrow_sum, mul_ite, mul_one, mul_zero, ite_mul, zero_mul,
      Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    split_ifs <;> push_cast <;> ring
  have hcol0_succ : ∀ i' : Fin m, M' i'.succ 0 = 0 := fun i' ↦ by
    simp only [M', Matrix.of_apply, ↓reduceIte, hM_mul, Fin.succ_ne_zero, fin_succ_sub_one,
      v, Fin.val_succ, Fin.val_castSucc, eigenvalueOfRoot_def]
    push_cast; field_simp; ring
  have hcol0_zero : M' 0 0 =
      -(1 / (alpha : ℂ)) * ((lam : ℂ) / q) * (upwindCharPoly (m + 1) (alpha : ℂ)).eval q := by
    simp only [M', Matrix.of_apply, ↓reduceIte, hM_mul]
    have hsub1 : ((-1 : Fin (m + 1)) : ℕ) = m := by simp
    rw [show (0 - 1 : Fin (m + 1)) = (-1 : Fin (m + 1)) by abel]
    simp only [v, Fin.val_zero, pow_zero, mul_one, hsub1, eigenvalueOfRoot_def, upwindCharPoly_eval]
    have hαC : (alpha : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hα
    push_cast; field_simp; ring
  rw [Matrix.det_succ_row_zero]
  let zeroM : Fin m := ⟨0, hm_pos⟩
  have hrest : ∀ j' : Fin m, (M'.submatrix Fin.succ j'.succ.succAbove).det = 0 := fun j' ↦
    Matrix.det_eq_zero_of_column_eq_zero zeroM fun i' ↦ by
      have h0 : j'.succ.succAbove zeroM = 0 := by ext; simp [Fin.succAbove, zeroM]
      simp only [Matrix.submatrix_apply, h0]; exact hcol0_succ i'
  rw [Fin.sum_univ_succ, Finset.sum_eq_zero (fun j' _ ↦ by simp [hrest j'])]
  simp only [Fin.val_zero, pow_zero, one_mul, Fin.succAbove_zero, add_zero]
  rw [show M'.submatrix Fin.succ Fin.succ = M.submatrix Fin.succ Fin.succ by
    ext i' j'; simp [M', Fin.succ_ne_zero]]
  have htri : (M.submatrix Fin.succ Fin.succ).IsLowerTriangular := fun i' j' hij ↦ by
    simp only [Matrix.submatrix_apply, M, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply,
      smul_eq_mul, Matrix.map_apply, cutCellUpwindMatrix_apply]
    have hlt : (i' : ℕ) < (j' : ℕ) := hij
    have hne0 : i' ≠ j' := Fin.ne_of_lt hij
    have hne2 : j'.succ ≠ i'.succ - 1 := by
      rw [fin_succ_sub_one]; intro h
      have hv := congrArg Fin.val h; simp only [Fin.val_succ, Fin.val_castSucc] at hv; omega
    simp [hne0, hne0.symm, hne2]
  rw [Matrix.det_of_isLowerTriangular _ htri]
  have hdiag : ∀ i' : Fin m, (M.submatrix Fin.succ Fin.succ) i' i' = (lam : ℂ) / q := fun i' ↦ by
    simp only [Matrix.submatrix_apply, M, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply,
      smul_eq_mul, Matrix.map_apply, cutCellUpwindMatrix_apply, ↓reduceIte, mul_one]
    have hne2 : i'.succ ≠ i'.succ - 1 := by
      rw [fin_succ_sub_one]; intro h
      have hv := congrArg Fin.val h; simp only [Fin.val_succ, Fin.val_castSucc] at hv; omega
    simp only [Fin.succ_ne_zero, ↓reduceIte, hne2, add_zero, eigenvalueOfRoot_def]
    push_cast; ring
  simp only [hdiag, Finset.prod_const, Finset.card_fin, hcol0_zero]; ring

private lemma multiset_prod_map_div {α : Type*} (s : Multiset α) (f g : α → ℂ)
    (hg : ∀ x ∈ s, g x ≠ 0) :
    (s.map fun x ↦ f x / g x).prod = (s.map f).prod / (s.map g).prod := by
  induction s using Multiset.induction_on with
  | empty => simp
  | @cons a s ih =>
    rw [Multiset.map_cons, Multiset.prod_cons, Multiset.map_cons, Multiset.prod_cons,
      Multiset.map_cons, Multiset.prod_cons, ih (fun x hx ↦ hg x (Multiset.mem_cons_of_mem hx)),
      div_mul_div_comm]

/-- Exact characteristic polynomial root-multiset bridge: for `N ≥ 2`, `alpha ≠ 0`, and `lam ≠ 0`,
the characteristic polynomial roots of `(cutCellUpwindMatrix N c alpha lam).map ofReal` are the
image of `(upwindCharPoly N alpha).roots` under `eigenvalueOfRoot alpha lam`. -/
theorem charpoly_roots_cutCellUpwindMatrix {N : ℕ} [NeZero N] (hN : 2 ≤ N) (c : Fin N)
    {alpha lam : ℝ} (hα : alpha ≠ 0) (hlam : lam ≠ 0) :
    ((cutCellUpwindMatrix N c alpha lam).map Complex.ofReal).charpoly.roots =
      (upwindCharPoly N (alpha : ℂ)).roots.map (eigenvalueOfRoot alpha lam) := by
  classical
  set A : Matrix (Fin N) (Fin N) ℂ := (cutCellUpwindMatrix N c alpha lam).map Complex.ofReal
  set P : Polynomial ℂ := upwindCharPoly N (alpha : ℂ)
  obtain ⟨hPmonic, hPdeg⟩ := upwindCharPoly_monic_and_natDegree hN (alpha : ℂ)
  have hPsplit : P = (P.roots.map fun q ↦ Polynomial.X - Polynomial.C q).prod :=
    (IsAlgClosed.splits P).eq_prod_roots_of_monic hPmonic
  have hPcard : P.roots.card = N := by
    rw [← hPdeg]; exact Polynomial.splits_iff_card_roots.mp (IsAlgClosed.splits P)
  have hP0 : P.eval 0 = -(alpha : ℂ) := by simp [P, zero_pow (by omega : N ≠ 0)]
  have hroots_ne : ∀ q ∈ P.roots, q ≠ 0 := fun q hq ↦
    ne_zero_of_isRoot_upwindCharPoly (by omega) (Complex.ofReal_ne_zero.mpr hα)
      ((Polynomial.mem_roots hPmonic.ne_zero).mp hq)
  set Q : Polynomial ℂ :=
    ((P.roots.map (eigenvalueOfRoot alpha lam)).map fun μ ↦ Polynomial.X - Polynomial.C μ).prod
  have hQ_eval : ∀ z : ℂ, z ≠ 0 →
      Q.eval (eigenvalueOfRoot alpha lam z) = A.charpoly.eval (eigenvalueOfRoot alpha lam z) := by
    intro z hz
    rw [Matrix.eval_charpoly, Matrix.scalar_apply]
    have hsmul : Matrix.diagonal (fun _ : Fin N ↦ eigenvalueOfRoot alpha lam z) =
        eigenvalueOfRoot alpha lam z • (1 : Matrix (Fin N) (Fin N) ℂ) := by
      ext i j; by_cases hij : i = j <;> simp [hij]
    rw [hsmul, det_sub_cutCellUpwindMatrix_eval hN c hα lam hz]
    simp only [Q, Polynomial.eval_multiset_prod, Multiset.map_map, Function.comp_def,
      Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
    have hterm : ∀ q ∈ P.roots,
        eigenvalueOfRoot alpha lam z - eigenvalueOfRoot alpha lam q =
          ((lam : ℂ) / z) * ((z - q) / (0 - q)) := fun q hq ↦ by
      have hq0 := hroots_ne q hq; simp only [eigenvalueOfRoot_def]; field_simp; ring
    rw [Multiset.map_congr rfl hterm]
    have hprod_mul :
        (P.roots.map fun q ↦ ((lam : ℂ) / z) * ((z - q) / (0 - q))).prod =
          (P.roots.map fun _ ↦ (lam : ℂ) / z).prod *
            (P.roots.map fun q ↦ (z - q) / (0 - q)).prod := by
      simp
    rw [hprod_mul, Multiset.map_const', Multiset.prod_replicate, hPcard,
      multiset_prod_map_div P.roots (fun q ↦ z - q) (fun q ↦ 0 - q)
        (fun q hq ↦ sub_ne_zero.mpr (hroots_ne q hq).symm)]
    have hev_z : (P.roots.map fun q ↦ z - q).prod = P.eval z := by
      conv_rhs => rw [hPsplit]; simp [Polynomial.eval_multiset_prod]
    have hev_0 : (P.roots.map fun q ↦ 0 - q).prod = P.eval 0 := by
      conv_rhs => rw [hPsplit]
      simp only [Polynomial.eval_multiset_prod, Multiset.map_map, Function.comp_def,
        Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
    rw [hev_z, hev_0, hP0]
    have hαC : (alpha : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hα
    field_simp; dsimp [P]
  have hpoly_eq : A.charpoly = Q := by
    by_contra hne
    have hdiff : A.charpoly - Q ≠ 0 := sub_ne_zero.mpr hne
    let u : ℕ → ℂ := fun n ↦ eigenvalueOfRoot alpha lam ((lam : ℂ) / (n + 1 : ℂ))
    have hu_inj : Function.Injective u := fun m n hmn ↦ by
      have hlamC : (lam : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hlam
      exact Nat.cast_injective (add_right_cancel
        (by simpa [u, eigenvalueOfRoot_def, hlamC] using hmn : (m : ℂ) + 1 = (n : ℂ) + 1))
    obtain ⟨μ, ⟨n, rfl⟩, hnot⟩ := (Set.infinite_range_of_injective hu_inj).exists_notMem_finset
      (A.charpoly - Q).roots.toFinset
    have hzn : (lam : ℂ) / (n + 1 : ℂ) ≠ 0 :=
      div_ne_zero (Complex.ofReal_ne_zero.mpr hlam) (Nat.cast_add_one_ne_zero n)
    exact hnot (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hdiff).mpr
      (by rw [Polynomial.IsRoot.def, Polynomial.eval_sub, hQ_eval _ hzn, sub_self])))
  rw [hpoly_eq]; exact Polynomial.roots_multiset_prod_X_sub_C _

/-! ### Section 2.2 (continued): Localized root via Banach contraction and Rouché's theorem -/

private def qTilde (alpha : ℝ) : ℝ := -alpha / (1 - alpha)
private def rootBallRadius (N : ℕ) (alpha : ℝ) : ℝ := 2 * |qTilde alpha| ^ N / (1 - alpha)
private def phiMap (N : ℕ) (alpha η : ℝ) : ℝ := (qTilde alpha + η) ^ N / (1 - alpha)

private lemma qTilde_bounds {alpha : ℝ} (hα : 0 < alpha ∧ alpha ≤ 1 / 5) :
    0 < 1 - alpha ∧ alpha ≤ |qTilde alpha| ∧
      |qTilde alpha| ≤ 5 / 4 * alpha ∧ |qTilde alpha| ≤ 1 / 4 := by
  have hpos : 0 < 1 - alpha := by linarith
  have habs : |qTilde alpha| = alpha / (1 - alpha) := by
    rw [qTilde, abs_div, abs_neg, abs_of_pos hα.1, abs_of_pos hpos]
  refine ⟨hpos, habs ▸ (le_div_iff₀ hpos).mpr (by nlinarith [hα.1]),
    habs ▸ (div_le_iff₀ hpos).mpr (by nlinarith [hα.1, hα.2]),
    habs ▸ (div_le_iff₀ hpos).mpr (by linarith)⟩

private lemma nat_mul_quarter_pow_le {N : ℕ} (hN : 3 ≤ N) :
    (N : ℝ) * (1 / 4 : ℝ) ^ (N - 1) ≤ 3 / 16 := by
  obtain ⟨k, rfl⟩ : ∃ k, N = k + 3 := ⟨N - 3, (Nat.sub_add_cancel hN).symm⟩
  induction k with
  | zero => norm_num
  | succ k ih =>
    have hk : ((k + 1 + 3 : ℕ) : ℝ) * (1 / 4 : ℝ) ^ (k + 1 + 3 - 1) =
        (((k + 4 : ℕ) : ℝ) / (4 * ((k + 3 : ℕ) : ℝ))) *
          (((k + 3 : ℕ) : ℝ) * (1 / 4 : ℝ) ^ (k + 3 - 1)) := by
      rw [show k + 1 + 3 - 1 = (k + 3 - 1) + 1 by omega, pow_succ]; push_cast; field_simp; ring
    rw [hk]
    have hfrac : ((k + 4 : ℕ) : ℝ) / (4 * ((k + 3 : ℕ) : ℝ)) ≤ 1 := by
      rw [div_le_one (by positivity)]; push_cast; linarith
    exact (mul_le_mul_of_nonneg_right hfrac (by positivity)).trans (by simpa using ih (by omega))

private lemma one_add_pow_le_two {N : ℕ} (hN : 1 ≤ N) {x : ℝ} (hx0 : 0 ≤ x)
    (hxN : (N : ℝ) * x ≤ 1 / 2) : (1 + x) ^ N ≤ 2 := by
  have hx1 : x ≤ 1 := by
    have h1x : x ≤ (N : ℝ) * x := le_mul_of_one_le_left hx0 (by exact_mod_cast hN); linarith
  have hbern : 1 - (N : ℝ) * x ≤ (1 - x) ^ N := by
    clear hN hxN
    induction N with
    | zero => simp
    | succ n ih =>
      rw [pow_succ]; push_cast; nlinarith [mul_nonneg (Nat.cast_nonneg n) (sq_nonneg x)]
  have hprod : (1 + x) ^ N * (1 - x) ^ N ≤ 1 := by
    rw [← mul_pow]; exact pow_le_one₀ (by nlinarith) (by nlinarith)
  rw [← le_div_iff₀ (by linarith : 0 < (1 - x) ^ N)] at hprod
  exact hprod.trans (div_le_of_le_mul₀ (by positivity) (by positivity) (by linarith))

private lemma rootBallRadius_bounds {N : ℕ} (hN : 3 ≤ N)
    {alpha : ℝ} (hα : 0 < alpha ∧ alpha ≤ 1 / 5) :
    0 ≤ rootBallRadius N alpha ∧
      rootBallRadius N alpha ≤ 5 / 32 * |qTilde alpha| ∧
      (N : ℝ) * (rootBallRadius N alpha / |qTilde alpha|) ≤ 15 / 32 ∧
      (|qTilde alpha| + rootBallRadius N alpha) ^ N ≤ 2 * |qTilde alpha| ^ N := by
  obtain ⟨hpos, hlow, _, hquarter⟩ := qTilde_bounds hα
  have hq_pos : 0 < |qTilde alpha| := lt_of_lt_of_le hα.1 hlow
  have hr_nonneg : 0 ≤ rootBallRadius N alpha := by rw [rootBallRadius]; positivity
  have hpow_le : |qTilde alpha| ^ N ≤ (1 / 4 : ℝ) ^ 2 * |qTilde alpha| := by
    obtain ⟨k, rfl⟩ : ∃ k, N = k + 3 := ⟨N - 3, (Nat.sub_add_cancel hN).symm⟩
    have hk : |qTilde alpha| ^ k ≤ 1 := pow_le_one₀ (by positivity) (by linarith)
    have h2 : |qTilde alpha| ^ 2 ≤ (1 / 4 : ℝ) ^ 2 := by nlinarith
    calc |qTilde alpha| ^ (k + 3) = |qTilde alpha| ^ k * |qTilde alpha| ^ 2 * |qTilde alpha| := by
          ring
      _ ≤ 1 * (1 / 4 : ℝ) ^ 2 * |qTilde alpha| :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul hk h2 (by positivity) (by positivity)) (by positivity)
      _ = (1 / 4 : ℝ) ^ 2 * |qTilde alpha| := by ring
  have hr_le : rootBallRadius N alpha ≤ 5 / 32 * |qTilde alpha| := by
    rw [rootBallRadius, div_le_iff₀ hpos]; nlinarith
  have hNx : (N : ℝ) * (rootBallRadius N alpha / |qTilde alpha|) ≤ 15 / 32 := by
    have hdiv : rootBallRadius N alpha / |qTilde alpha| =
        2 * |qTilde alpha| ^ (N - 1) / (1 - alpha) := by
      rw [rootBallRadius]; conv_lhs => rw [(Nat.sub_add_cancel (by omega : 1 ≤ N)).symm, pow_succ]
      field_simp
    rw [hdiv]
    have hNpow : (N : ℝ) * |qTilde alpha| ^ (N - 1) ≤ 3 / 16 :=
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hquarter (N - 1))
        (Nat.cast_nonneg N)).trans (nat_mul_quarter_pow_le hN)
    rw [show (N : ℝ) * (2 * |qTilde alpha| ^ (N - 1) / (1 - alpha)) =
        (2 * ((N : ℝ) * |qTilde alpha| ^ (N - 1))) / (1 - alpha) by ring, div_le_iff₀ hpos]
    linarith
  have hsum_pow : (|qTilde alpha| + rootBallRadius N alpha) ^ N ≤ 2 * |qTilde alpha| ^ N := by
    rw [show |qTilde alpha| + rootBallRadius N alpha =
        |qTilde alpha| * (1 + rootBallRadius N alpha / |qTilde alpha|) by field_simp,
      mul_pow, mul_comm (2 : ℝ)]
    exact mul_le_mul_of_nonneg_left
      (one_add_pow_le_two (by omega) (by positivity) (by linarith)) (by positivity)
  exact ⟨hr_nonneg, hr_le, hNx, hsum_pow⟩

private lemma phiMap_mapsTo {N : ℕ} (hN : 3 ≤ N)
    {alpha : ℝ} (hα : 0 < alpha ∧ alpha ≤ 1 / 5) :
    Set.MapsTo (phiMap N alpha)
      (Metric.closedBall 0 (rootBallRadius N alpha))
      (Metric.closedBall 0 (rootBallRadius N alpha)) := by
  intro η hη
  rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] at hη ⊢
  obtain ⟨hpos, _, _, _⟩ := qTilde_bounds hα
  obtain ⟨_, _, _, hsum_pow⟩ := rootBallRadius_bounds hN hα
  rw [phiMap, abs_div, abs_of_pos hpos, abs_pow, rootBallRadius, div_le_div_iff_of_pos_right hpos]
  exact (pow_le_pow_left₀ (abs_nonneg _)
    ((abs_add_le _ _).trans (add_le_add_right hη _)) N).trans hsum_pow

private lemma phiMap_contractingWith {N : ℕ} (hN : 3 ≤ N)
    {alpha : ℝ} (hα : 0 < alpha ∧ alpha ≤ 1 / 5) :
    ContractingWith (1 / 2)
      ((phiMap_mapsTo hN hα).restrict) := by
  refine ⟨by norm_num, LipschitzWith.of_dist_le_mul fun x y ↦ ?_⟩
  obtain ⟨hpos, hlow, _, _⟩ := qTilde_bounds hα
  obtain ⟨_, _, hNx, hsum_pow⟩ := rootBallRadius_bounds hN hα
  have hq_pos : 0 < |qTilde alpha| := lt_of_lt_of_le hα.1 hlow
  have hx : |(x : ℝ)| ≤ rootBallRadius N alpha := by
    simpa [Real.dist_eq] using Metric.mem_closedBall.mp x.2
  have hy : |(y : ℝ)| ≤ rootBallRadius N alpha := by
    simpa [Real.dist_eq] using Metric.mem_closedBall.mp y.2
  set M := |qTilde alpha| + rootBallRadius N alpha
  have hM_pos : 0 < M := by positivity
  have hu : |qTilde alpha + (x : ℝ)| ≤ M := (abs_add_le _ _).trans (add_le_add_right hx _)
  have hv : |qTilde alpha + (y : ℝ)| ≤ M := (abs_add_le _ _).trans (add_le_add_right hy _)
  have hsub_pow : |(qTilde alpha + (x : ℝ)) ^ N - (qTilde alpha + (y : ℝ)) ^ N| ≤
      (N : ℝ) * M ^ (N - 1) * |(x : ℝ) - (y : ℝ)| := by
    have hid := sub_pow_eq (qTilde alpha + (x : ℝ)) (qTilde alpha + (y : ℝ)) N
    rw [show (qTilde alpha + (x : ℝ)) - (qTilde alpha + (y : ℝ)) = (x : ℝ) - (y : ℝ) by ring] at hid
    rw [← hid, abs_mul, mul_comm]
    refine mul_le_mul_of_nonneg_right ((Finset.abs_sum_le_sum_abs _ _).trans ?_) (abs_nonneg _)
    refine (Finset.sum_le_card_nsmul _ _ (M ^ (N - 1)) fun j hj ↦ ?_).trans
      (by simp [nsmul_eq_mul])
    have hjlt := Finset.mem_range.mp hj
    have hjN : j ≤ N - 1 := by omega
    rw [abs_mul, abs_pow, abs_pow]
    calc |qTilde alpha + (x : ℝ)| ^ j * |qTilde alpha + (y : ℝ)| ^ (N - 1 - j)
        ≤ M ^ j * M ^ (N - 1 - j) :=
          mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) hu j)
            (pow_le_pow_left₀ (abs_nonneg _) hv (N - 1 - j)) (by positivity) (by positivity)
      _ = M ^ (N - 1) := by rw [← pow_add, Nat.add_sub_cancel' hjN]
  have hconst : (N : ℝ) * M ^ (N - 1) / (1 - alpha) ≤ 1 / 2 := by
    have hM_pow : M ^ (N - 1) ≤ (2 * |qTilde alpha| ^ N) / |qTilde alpha| := by
      rw [le_div_iff₀ hq_pos]
      calc M ^ (N - 1) * |qTilde alpha| ≤ M ^ (N - 1) * M :=
            mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity)) (by positivity)
        _ = M ^ N := by rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ N)]
        _ ≤ 2 * |qTilde alpha| ^ N := hsum_pow
    calc (N : ℝ) * M ^ (N - 1) / (1 - alpha) = (N : ℝ) * (M ^ (N - 1) / (1 - alpha)) := by ring
      _ ≤ (N : ℝ) * (((2 * |qTilde alpha| ^ N) / |qTilde alpha|) / (1 - alpha)) :=
          mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hM_pow hpos.le) (Nat.cast_nonneg N)
      _ = (N : ℝ) * (rootBallRadius N alpha / |qTilde alpha|) := by rw [rootBallRadius]; ring
      _ ≤ 15 / 32 := hNx
      _ ≤ 1 / 2 := by norm_num
  change dist (phiMap N alpha x) (phiMap N alpha y) ≤ ((1 / 2 : NNReal) : ℝ) * dist (x : ℝ) (y : ℝ)
  rw [Real.dist_eq, Real.dist_eq, phiMap, phiMap, ← sub_div, abs_div, abs_of_pos hpos,
    div_le_iff₀ hpos]
  calc |(qTilde alpha + (x : ℝ)) ^ N - (qTilde alpha + (y : ℝ)) ^ N|
      ≤ (N : ℝ) * M ^ (N - 1) * |(x : ℝ) - (y : ℝ)| := hsub_pow
    _ = ((N : ℝ) * M ^ (N - 1) / (1 - alpha)) * |(x : ℝ) - (y : ℝ)| * (1 - alpha) := by field_simp
    _ ≤ ((1 / 2 : NNReal) : ℝ) * |(x : ℝ) - (y : ℝ)| * (1 - alpha) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (by simpa using hconst) (abs_nonneg _)) hpos.le

private noncomputable def localizedPerturbation (N : ℕ) (alpha : ℝ)
    (hN : 3 ≤ N) (hα : 0 < alpha ∧ alpha ≤ 1 / 5) : ℝ :=
  let s := Metric.closedBall (0 : ℝ) (rootBallRadius N alpha)
  have _hne : Nonempty s := ⟨⟨0, Metric.mem_closedBall_self (rootBallRadius_bounds hN hα).1⟩⟩
  have _hcomp : CompleteSpace s := Metric.isClosed_closedBall.isComplete.completeSpace_coe
  let η :=
    ContractingWith.fixedPoint ((phiMap_mapsTo hN hα).restrict) (phiMap_contractingWith hN hα)
  (η : ℝ)

private lemma localizedPerturbation_mem_and_fixed {N : ℕ} (hN : 3 ≤ N)
    {alpha : ℝ} (hα : 0 < alpha ∧ alpha ≤ 1 / 5) :
    |localizedPerturbation N alpha hN hα| ≤ rootBallRadius N alpha ∧
      phiMap N alpha (localizedPerturbation N alpha hN hα) =
        localizedPerturbation N alpha hN hα := by
  let s := Metric.closedBall (0 : ℝ) (rootBallRadius N alpha)
  have _hne : Nonempty s := ⟨⟨0, Metric.mem_closedBall_self (rootBallRadius_bounds hN hα).1⟩⟩
  have _hcomp : CompleteSpace s := Metric.isClosed_closedBall.isComplete.completeSpace_coe
  set η : s :=
    ContractingWith.fixedPoint ((phiMap_mapsTo hN hα).restrict) (phiMap_contractingWith hN hα)
  have hmem : (η : ℝ) ∈ s := η.2
  rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] at hmem
  exact ⟨hmem, Subtype.ext_iff.1
    (ContractingWith.fixedPoint_isFixedPt (phiMap_contractingWith hN hα))⟩

/-- Real localized root `q_u(alpha)` of `upwindCharPoly N alpha` near `-alpha / (1 - alpha)`,
constructed via Banach's contraction mapping theorem (`ContractingWith.fixedPoint`) for
`N ≥ 3` and `0 < alpha ≤ 1 / 5` (extended by `0` outside this domain). -/
def localizedRoot (N : ℕ) (alpha : ℝ) : ℝ :=
  if h : 3 ≤ N ∧ 0 < alpha ∧ alpha ≤ 1 / 5 then
    qTilde alpha + localizedPerturbation N alpha h.1 h.2
  else 0

private lemma localizedRoot_eq_of_mem {N : ℕ} (hN : 3 ≤ N)
    {alpha : ℝ} (hα : 0 < alpha ∧ alpha ≤ 1 / 5) :
    localizedRoot N alpha = qTilde alpha + localizedPerturbation N alpha hN hα :=
  dite_eq_left ⟨hN, hα⟩

/-- Fixed-point equation satisfied by `localizedRoot` for `N ≥ 3` and `0 < alpha ≤ 1 / 5`. -/
theorem localizedRoot_isFixedPt {N : ℕ} (hN : 3 ≤ N)
    {alpha : ℝ} (hα : 0 < alpha ∧ alpha ≤ 1 / 5) :
    (localizedRoot N alpha) ^ N / (1 - alpha) =
      localizedRoot N alpha + alpha / (1 - alpha) := by
  rw [localizedRoot_eq_of_mem hN hα]
  obtain ⟨_, hfix⟩ := localizedPerturbation_mem_and_fixed hN hα
  rw [← phiMap, hfix, qTilde]; ring

/-- Quantitative bounds on `localizedRoot N alpha` for `N ≥ 3` and `0 < alpha ≤ 1 / 5`. -/
theorem localizedRoot_bounds {N : ℕ} (hN : 3 ≤ N)
    {alpha : ℝ} (hα : 0 < alpha ∧ alpha ≤ 1 / 5) :
    |localizedRoot N alpha + alpha / (1 - alpha)| ≤
        2 * (5 / 4 : ℝ) ^ (N + 1) * alpha ^ N ∧
      localizedRoot N alpha ≤ -(27 / 32 : ℝ) * alpha ∧
      |localizedRoot N alpha| ≤ (185 / 128 : ℝ) * alpha := by
  have hdef := localizedRoot_eq_of_mem hN hα
  obtain ⟨hmem, _⟩ := localizedPerturbation_mem_and_fixed hN hα
  obtain ⟨hpos, _, hup, _⟩ := qTilde_bounds hα
  obtain ⟨_, hr_le, _, _⟩ := rootBallRadius_bounds hN hα
  have hadd : localizedRoot N alpha + alpha / (1 - alpha) =
      localizedPerturbation N alpha hN hα := by rw [hdef, qTilde]; ring
  have hr_alpha : rootBallRadius N alpha ≤ 2 * (5 / 4 : ℝ) ^ (N + 1) * alpha ^ N := by
    rw [rootBallRadius]
    have hpow : |qTilde alpha| ^ N ≤ (5 / 4 * alpha) ^ N :=
      pow_le_pow_left₀ (abs_nonneg _) hup N
    have hinv : (1 : ℝ) / (1 - alpha) ≤ 5 / 4 := by rw [div_le_iff₀ hpos]; linarith
    calc 2 * |qTilde alpha| ^ N / (1 - alpha) = 2 * |qTilde alpha| ^ N * (1 / (1 - alpha)) := by
          ring
      _ ≤ 2 * (5 / 4 * alpha) ^ N * (5 / 4) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hpow (by norm_num)) hinv (by positivity)
            (mul_nonneg (by norm_num) (pow_nonneg (mul_nonneg (by norm_num) hα.1.le) N))
      _ = 2 * (5 / 4 : ℝ) ^ (N + 1) * alpha ^ N := by rw [mul_pow, pow_succ]; ring
  have hneg : localizedRoot N alpha ≤ -(27 / 32 : ℝ) * alpha := by
    have hq_eq : qTilde alpha = -|qTilde alpha| := by
      rw [qTilde, abs_div, abs_neg, abs_of_pos hα.1, abs_of_pos hpos]; ring
    have hpert : localizedPerturbation N alpha hN hα ≤ 5 / 32 * |qTilde alpha| :=
      (le_abs_self _).trans (hmem.trans hr_le)
    rw [hdef, hq_eq]; linarith
  have habs : |localizedRoot N alpha| ≤ (185 / 128 : ℝ) * alpha := by
    rw [hdef]
    calc |qTilde alpha + localizedPerturbation N alpha hN hα|
        ≤ |qTilde alpha| + |localizedPerturbation N alpha hN hα| := abs_add_le _ _
      _ ≤ |qTilde alpha| + 5 / 32 * |qTilde alpha| := add_le_add_right (hmem.trans hr_le) _
      _ = 37 / 32 * |qTilde alpha| := by ring
      _ ≤ 37 / 32 * (5 / 4 * alpha) := mul_le_mul_of_nonneg_left hup (by norm_num)
      _ = (185 / 128 : ℝ) * alpha := by ring
  exact ⟨hadd ▸ hmem.trans hr_alpha, hneg, habs⟩

/-- For `N ≥ 3` and `0 < alpha ≤ 1 / 5`, `(localizedRoot N alpha : ℂ)` is a root of
`upwindCharPoly N (alpha : ℂ)`. -/
theorem isRoot_upwindCharPoly_localizedRoot_of_mem {N : ℕ} (hN : 3 ≤ N)
    {alpha : ℝ} (hα : 0 < alpha ∧ alpha ≤ 1 / 5) :
    (upwindCharPoly N (alpha : ℂ)).IsRoot (localizedRoot N alpha : ℂ) := by
  have hdef := localizedRoot_eq_of_mem hN hα
  obtain ⟨_, hfix⟩ := localizedPerturbation_mem_and_fixed hN hα
  obtain ⟨hpos, _, _, _⟩ := qTilde_bounds hα
  have hreal : (localizedRoot N alpha) ^ N - (1 - alpha) * localizedRoot N alpha - alpha = 0 := by
    have h1 : (localizedRoot N alpha) ^ N =
        (1 - alpha) * localizedPerturbation N alpha hN hα := by
      have hphi : (qTilde alpha + localizedPerturbation N alpha hN hα) ^ N / (1 - alpha) =
          localizedPerturbation N alpha hN hα := hfix
      rw [← hdef] at hphi; rw [mul_comm]; exact (div_eq_iff hpos.ne').mp hphi
    rw [h1, hdef, qTilde]; field_simp; ring
  rw [Polynomial.IsRoot.def, upwindCharPoly_eval]; exact_mod_cast hreal

/-- Eventually as `alpha → 0+`, `(localizedRoot N alpha : ℂ)` is a root of `upwindCharPoly`. -/
theorem isRoot_upwindCharPoly_localizedRoot {N : ℕ} (hN : 3 ≤ N) :
    ∀ᶠ alpha : ℝ in 𝓝[>] 0,
      (upwindCharPoly N (alpha : ℂ)).IsRoot (localizedRoot N alpha : ℂ) := by
  filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 5)] with alpha hα
  exact isRoot_upwindCharPoly_localizedRoot_of_mem hN ⟨hα.1, hα.2.le⟩

private lemma two_mul_alpha_pow_lt {N : ℕ} (hN : 3 ≤ N)
    {alpha : ℝ} (hα : 0 < alpha ∧ alpha ≤ 1 / 5) :
    (2 * alpha) ^ N < (3 / 5 : ℝ) * alpha := by
  obtain ⟨k, rfl⟩ : ∃ k, N = k + 3 := ⟨N - 3, (Nat.sub_add_cancel hN).symm⟩
  have hk : (2 * alpha) ^ k ≤ 1 := pow_le_one₀ (by linarith [hα.1]) (by linarith)
  have ha2 : alpha ^ 2 ≤ (1 / 5 : ℝ) ^ 2 := by nlinarith [hα.1, hα.2]
  have h8 : (0 : ℝ) ≤ 8 := by norm_num
  calc (2 * alpha) ^ (k + 3) = 8 * (2 * alpha) ^ k * alpha ^ 2 * alpha := by ring
    _ ≤ 8 * 1 * (1 / 5 : ℝ) ^ 2 * alpha :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul (mul_le_mul_of_nonneg_left hk h8) ha2 (sq_nonneg alpha) (by norm_num))
          hα.1.le
    _ = (8 / 25 : ℝ) * alpha := by ring
    _ < (3 / 5 : ℝ) * alpha := by linarith [hα.1]

private lemma finsum_analyticOrderNatAt_upwindCharPoly_ball {N : ℕ} (hN : 3 ≤ N)
    {alpha : ℝ} (hα : 0 < alpha ∧ alpha ≤ 1 / 5) :
    (∑ᶠ z ∈ ball (0 : ℂ) (2 * alpha),
      analyticOrderNatAt (fun w ↦ (upwindCharPoly N (alpha : ℂ)).eval w) z) = 1 := by
  let R : ℝ := 2 * alpha
  let f : ℂ → ℂ := fun w ↦ -(1 - (alpha : ℂ)) * w - (alpha : ℂ)
  let g : ℂ → ℂ := fun w ↦ w ^ N
  have hf : AnalyticOnNhd ℂ f (closedBall 0 R) := fun _ _ ↦
    ((analyticAt_const.mul analyticAt_id).sub analyticAt_const)
  have hg : AnalyticOnNhd ℂ g (closedBall 0 R) := fun _ _ ↦ (analyticAt_id (𝕜 := ℂ)).pow N
  obtain ⟨hpos, _, _, _⟩ := qTilde_bounds hα
  have hs : ∀ z ∈ sphere (0 : ℂ) R, ‖g z‖ < ‖f z‖ := fun z hz ↦ by
    rw [mem_sphere_zero_iff_norm] at hz
    have hgz : ‖g z‖ = (2 * alpha) ^ N := by simp [g, hz, R]
    have h1a : ‖(1 - (alpha : ℂ))‖ = 1 - alpha := by
      rw [show (1 : ℂ) - (alpha : ℂ) = ((1 - alpha : ℝ) : ℂ) by push_cast; ring,
        Complex.norm_real, Real.norm_eq_abs, abs_of_pos hpos]
    have hfz : (3 / 5 : ℝ) * alpha ≤ ‖f z‖ := by
      have htri : ‖(1 - (alpha : ℂ)) * z‖ ≤ ‖f z‖ + ‖(alpha : ℂ)‖ := by
        calc ‖(1 - (alpha : ℂ)) * z‖ = ‖-f z - (alpha : ℂ)‖ := by congr 1; simp [f]; ring
          _ ≤ ‖-f z‖ + ‖(alpha : ℂ)‖ := norm_sub_le _ _
          _ = ‖f z‖ + ‖(alpha : ℂ)‖ := by rw [norm_neg]
      rw [norm_mul, h1a, hz, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hα.1] at htri
      dsimp [R] at htri; nlinarith [hα.1, hα.2]
    exact (hgz ▸ two_mul_alpha_pow_lt hN hα).trans_le hfz
  have hrouche := TauCeti.rouche_add hf hg hs
  rw [show (fun w ↦ f w + g w) = fun w ↦ (upwindCharPoly N (alpha : ℂ)).eval w by
    ext w; simp [f, g, upwindCharPoly_eval]; ring] at hrouche
  rw [← hrouche]
  let z₀ : ℂ := (qTilde alpha : ℂ)
  have hz₀_mem : z₀ ∈ ball (0 : ℂ) R := by
    rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs]; dsimp [R]; linarith [hα.1]
  have hposC : (1 - (alpha : ℂ)) ≠ 0 := by
    rw [show (1 : ℂ) - (alpha : ℂ) = ((1 - alpha : ℝ) : ℂ) by push_cast; ring]
    exact Complex.ofReal_ne_zero.mpr hpos.ne'
  have hf_rew : ∀ w : ℂ, f w = (w - z₀) ^ 1 * (-(1 - (alpha : ℂ))) := fun w ↦ by
    simp only [f, z₀, qTilde]; push_cast; field_simp; ring
  have hc₀ : -(1 - (alpha : ℂ)) ≠ 0 := neg_ne_zero.mpr hposC
  have hord_z₀ : analyticOrderNatAt f z₀ = 1 := by
    have hord : analyticOrderAt f z₀ = (1 : ℕ) :=
      (hf z₀ (ball_subset_closedBall hz₀_mem)).analyticOrderAt_eq_natCast.2
        ⟨fun _ ↦ -(1 - (alpha : ℂ)), analyticAt_const, hc₀, Eventually.of_forall hf_rew⟩
    simp [analyticOrderNatAt, hord]
  have hord_ne : ∀ z : ℂ, z ≠ z₀ → analyticOrderNatAt f z = 0 := fun z hz ↦ by
    have hfz_ne : f z ≠ 0 := by rw [hf_rew z, pow_one]; exact mul_ne_zero (sub_ne_zero.mpr hz) hc₀
    have ha : AnalyticAt ℂ f z := (analyticAt_const.mul analyticAt_id).sub analyticAt_const
    simp [analyticOrderNatAt, ha.analyticOrderAt_eq_zero.2 hfz_ne]
  rw [finsum_mem_def]
  refine (finsum_eq_single _ z₀ (fun z hz ↦ ?_)).trans (by simp [hz₀_mem, hord_z₀])
  by_cases hzb : z ∈ ball (0 : ℂ) R <;> simp [hzb, hord_ne z hz]

/-- For `N ≥ 3` and `0 < alpha ≤ 1 / 5`, `(localizedRoot N alpha : ℂ)` has multiplicity `1`
and all other roots of `upwindCharPoly N (alpha : ℂ)` have modulus at least `2 * alpha`. -/
theorem localizedRoot_simple_and_other_roots_away {N : ℕ} (hN : 3 ≤ N)
    {alpha : ℝ} (hα : 0 < alpha ∧ alpha ≤ 1 / 5) :
    (upwindCharPoly N (alpha : ℂ)).rootMultiplicity (localizedRoot N alpha : ℂ) = 1 ∧
      ∀ q ∈ (upwindCharPoly N (alpha : ℂ)).roots,
        q ≠ (localizedRoot N alpha : ℂ) → 2 * alpha ≤ ‖q‖ := by
  set P : Polynomial ℂ := upwindCharPoly N (alpha : ℂ)
  obtain ⟨hPmonic, _⟩ := upwindCharPoly_monic_and_natDegree (by omega : 2 ≤ N) (alpha : ℂ)
  have hPne : P ≠ 0 := hPmonic.ne_zero
  have hP_an : AnalyticOnNhd ℂ (fun w ↦ P.eval w) (closedBall 0 (2 * alpha)) :=
    (AnalyticOnNhd.eval_polynomial P).mono (Set.subset_univ _)
  have hsum := finsum_analyticOrderNatAt_upwindCharPoly_ball hN hα
  change (∑ᶠ z ∈ ball (0 : ℂ) (2 * alpha), analyticOrderNatAt (fun w ↦ P.eval w) z) = 1 at hsum
  have hord_eq : ∀ z : ℂ, analyticOrderNatAt (fun w ↦ P.eval w) z = P.rootMultiplicity z := fun z ↦
    by simpa [analyticOrderNatAt] using congrArg ENat.toNat (Polynomial.analyticOrderAt_eval hPne z)
  set q_u : ℂ := (localizedRoot N alpha : ℂ)
  obtain ⟨_, _, habs⟩ := localizedRoot_bounds hN hα
  have hqu_ball : q_u ∈ ball (0 : ℂ) (2 * alpha) := by
    rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs]; linarith [hα.1]
  have hqu_root : P.IsRoot q_u := isRoot_upwindCharPoly_localizedRoot_of_mem hN hα
  have hle1 : P.rootMultiplicity q_u ≤ 1 := by
    rw [← hord_eq q_u, ← hsum]
    exact hP_an.meromorphicOn.analyticOrderNatAt_le_finsum_ball hqu_ball
  have hge1 : 1 ≤ P.rootMultiplicity q_u := (Polynomial.rootMultiplicity_pos hPne).mpr hqu_root
  refine ⟨le_antisymm hle1 hge1, fun q hq hne ↦ ?_⟩
  by_contra! hlt
  have hq_ball : q ∈ ball (0 : ℂ) (2 * alpha) := mem_ball_zero_iff.mpr hlt
  have hq_root : P.IsRoot q := (Polynomial.mem_roots hPne).mp hq
  have hq_ge1 : 1 ≤ P.rootMultiplicity q := (Polynomial.rootMultiplicity_pos hPne).mpr hq_root
  have ha_ne : P.eval ((2 * alpha : ℝ) : ℂ) ≠ 0 := fun h0 ↦ by
    have hreal0 : (2 * alpha) ^ N - (1 - alpha) * (2 * alpha) - alpha = 0 := by
      simpa [P, ← Complex.ofReal_mul, ← Complex.ofReal_pow, ← Complex.ofReal_sub] using
        congrArg Complex.re h0
    nlinarith [two_mul_alpha_pow_lt hN hα, hα.1, hα.2]
  have ha_closed : ((2 * alpha : ℝ) : ℂ) ∈ closedBall (0 : ℂ) (2 * alpha) := by
    rw [mem_closedBall_zero_iff, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (mul_pos (by norm_num) hα.1)]
  obtain ⟨S, hS, hSsum⟩ := hP_an.exists_finset_finsum_analyticOrderNatAt_ball_eq_sum ha_closed ha_ne
  rw [hsum] at hSsum
  have hsub : ({q_u, q} : Finset ℂ) ⊆ S := fun x hx ↦ by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with hxu | hxq <;> [rw [hxu]; rw [hxq]]
    · exact (hS q_u).2 ⟨hqu_ball, hqu_root.eq_zero⟩
    · exact (hS q).2 ⟨hq_ball, hq_root.eq_zero⟩
  have h2le : 2 ≤ ∑ z ∈ S, analyticOrderNatAt (fun w ↦ P.eval w) z := by
    calc 2 = 1 + 1 := rfl
      _ ≤ P.rootMultiplicity q_u + P.rootMultiplicity q := Nat.add_le_add hge1 hq_ge1
      _ = analyticOrderNatAt (fun w ↦ P.eval w) q_u +
            analyticOrderNatAt (fun w ↦ P.eval w) q := by rw [hord_eq, hord_eq]
      _ = ∑ z ∈ ({q_u, q} : Finset ℂ), analyticOrderNatAt (fun w ↦ P.eval w) z := by
          rw [Finset.sum_pair hne.symm]
      _ ≤ ∑ z ∈ S, analyticOrderNatAt (fun w ↦ P.eval w) z := Finset.sum_le_sum_of_subset hsub
  omega

/-- Eventually as `alpha → 0+`, `(localizedRoot N alpha : ℂ)` is a simple root of
`upwindCharPoly N (alpha : ℂ)`. -/
theorem rootMultiplicity_upwindCharPoly_localizedRoot {N : ℕ} (hN : 3 ≤ N) :
    ∀ᶠ alpha : ℝ in 𝓝[>] 0,
      (upwindCharPoly N (alpha : ℂ)).rootMultiplicity (localizedRoot N alpha : ℂ) = 1 := by
  filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 5)] with alpha hα
  exact (localizedRoot_simple_and_other_roots_away hN ⟨hα.1, hα.2.le⟩).1

/-- Asymptotic expansion `q_u(alpha) = -alpha / (1 - alpha) + O(alpha ^ N)` as `alpha → 0+`. -/
theorem localizedRoot_isBigO {N : ℕ} (hN : 3 ≤ N) :
    (fun alpha : ℝ ↦ localizedRoot N alpha + alpha / (1 - alpha)) =O[𝓝[>] 0]
      (fun alpha ↦ alpha ^ N) := by
  rw [Asymptotics.isBigO_iff]
  refine ⟨2 * (5 / 4 : ℝ) ^ (N + 1), ?_⟩
  filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 5)] with alpha hα
  obtain ⟨hbound, _, _⟩ := localizedRoot_bounds hN ⟨hα.1, hα.2.le⟩
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_pow, abs_of_pos hα.1]
  exact hbound

/-- For `N ≥ 3` and `0 < alpha ≤ 1 / 16`, every root `q` of `upwindCharPoly N (alpha : ℂ)` other
than `(localizedRoot N alpha : ℂ)` satisfies `1 / 2 < ‖q‖`. -/
theorem norm_gt_half_of_isRoot_upwindCharPoly_ne_of_mem {N : ℕ} (hN : 3 ≤ N)
    {alpha : ℝ} (hα : 0 < alpha ∧ alpha ≤ 1 / 16)
    {q : ℂ} (hq : q ∈ (upwindCharPoly N (alpha : ℂ)).roots)
    (hne : q ≠ (localizedRoot N alpha : ℂ)) :
    1 / 2 < ‖q‖ := by
  have h2α : 2 * alpha ≤ ‖q‖ :=
    (localizedRoot_simple_and_other_roots_away hN ⟨hα.1, hα.2.trans (by norm_num)⟩).2 q hq hne
  by_contra! hle
  obtain ⟨hPmonic, _⟩ := upwindCharPoly_monic_and_natDegree (by omega : 2 ≤ N) (alpha : ℂ)
  have hroot : q ^ N - (1 - (alpha : ℂ)) * q - (alpha : ℂ) = 0 := by
    simpa [Polynomial.IsRoot.def] using (Polynomial.mem_roots hPmonic.ne_zero).mp hq
  have hfac : q * (q ^ (N - 1) - (1 - (alpha : ℂ))) = (alpha : ℂ) := by
    rw [show q ^ N = q * q ^ (N - 1) by
      rw [← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ N)]] at hroot
    linear_combination hroot
  have hnorm_eq : ‖q‖ * ‖q ^ (N - 1) - (1 - (alpha : ℂ))‖ = alpha := by
    rw [← norm_mul, hfac, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hα.1]
  have hpow_le : ‖q ^ (N - 1)‖ ≤ 1 / 4 := by
    rw [norm_pow]; obtain ⟨k, hk⟩ : ∃ k, N - 1 = k + 2 := ⟨N - 3, by omega⟩; rw [hk, pow_add]
    have hqk : ‖q‖ ^ k ≤ 1 := pow_le_one₀ (norm_nonneg _) (hle.trans (by norm_num))
    have hq2 : ‖q‖ ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := by nlinarith [norm_nonneg q]
    exact (mul_le_mul hqk hq2 (by positivity) (by positivity)).trans (by norm_num)
  have h1a : ‖(1 - (alpha : ℂ))‖ = 1 - alpha := by
    rw [show (1 : ℂ) - (alpha : ℂ) = ((1 - alpha : ℝ) : ℂ) by push_cast; ring,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]
  have hsub_ge : 11 / 16 ≤ ‖q ^ (N - 1) - (1 - (alpha : ℂ))‖ := by
    have htri : ‖(1 - (alpha : ℂ))‖ ≤ ‖q ^ (N - 1) - (1 - (alpha : ℂ))‖ + ‖q ^ (N - 1)‖ := by
      rw [show (1 : ℂ) - (alpha : ℂ) = -(q ^ (N - 1) - (1 - (alpha : ℂ))) + q ^ (N - 1) by ring]
      simpa [norm_sub_rev] using norm_add_le (-(q ^ (N - 1) - (1 - (alpha : ℂ)))) (q ^ (N - 1))
    rw [h1a] at htri; linarith [hα.2]
  have hlt_alpha : alpha < ‖q‖ * ‖q ^ (N - 1) - (1 - (alpha : ℂ))‖ :=
    (by linarith [hα.1] : alpha < 2 * alpha * (11 / 16)).trans_le
      (mul_le_mul h2α hsub_ge (by positivity) (norm_nonneg _))
  linarith

/-- Eventually as `alpha → 0+`, every root `q` of `upwindCharPoly N (alpha : ℂ)` other than
`(localizedRoot N alpha : ℂ)` satisfies `1 / 2 < ‖q‖`. -/
theorem norm_gt_half_of_isRoot_upwindCharPoly_ne {N : ℕ} (hN : 3 ≤ N) :
    ∀ᶠ alpha : ℝ in 𝓝[>] 0,
      ∀ q ∈ (upwindCharPoly N (alpha : ℂ)).roots,
        q ≠ (localizedRoot N alpha : ℂ) → 1 / 2 < ‖q‖ := by
  filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 16)] with alpha hα
  exact fun q hq hne ↦ norm_gt_half_of_isRoot_upwindCharPoly_ne_of_mem hN ⟨hα.1, hα.2.le⟩ hq hne

end Papers.arxiv_2607_28808
