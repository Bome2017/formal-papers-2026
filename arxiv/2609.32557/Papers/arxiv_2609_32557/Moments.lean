module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pavjeet Singh, Vinay Kumar, S. K. Katiyar,
   "Recurrent Histopolating Fractal Functions", arXiv:2609.32557,
   https://arxiv.org/abs/2609.32557v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_32557.OscillationRiemann
public import Mathlib.Analysis.Normed.Ring.Units
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Neumann Series, Recurrent Moment Relations, and Integral Transforms of Bounded RFFs

Formalizes the Neumann series lemma, recurrent moment recurrence relations, and integral transform
reduction from the second half of Section 3 of `arXiv:2609.32557v1`
(`RFH_Arxive.tex`) under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`):

1. **Neumann Series Invertibility**:
   Proves `isUnit_one_sub_clm` and `inv_one_sub_clm_eq_tsum` for bounded linear operators `A` on a
   real Banach space satisfying `‖A‖ < 1`.
2. **Recurrent Moment Relations**:
   Defines component moments (`componentMoment`, `componentMomentVec`), perturbation moments
   (`perturbMoment`, `perturbMomentVec`), and scaling diagonal matrices (`diagScaleMat`,
   `diagLowerScaleMat`), proves nonsingularity of `I_N - D_m C` via the step-weighted maximum norm
   `‖v‖_h = max_i |v_i| / h_i` (`isUnit_one_sub_diagScaleMat_mul_C`), and establishes the linear
   system and explicit recurrence (`one_sub_diagScaleMat_mul_C_mulVec_componentMomentVec`,
   `one_sub_diagScaleMat_zero_mul_C_mulVec_componentMomentVec_zero`, `componentMomentVec_eq`,
   `componentMomentVec_zero`, `totalMoment_eq_sum`).
3. **Integral Transforms of Bounded RFFs (Section 3, lines 997–999)**:
   Defines `rffIntegralTransform` for the zero-extended bounded recurrent fractal function against
   a kernel `K(x, s)` over `ℝ`, proves `rffIntegralTransform_eq_intervalIntegral` reducing the
   integral over `ℝ` to `[x_0, x_N]`, and establishes `rffIntegralTransform_integrable` for
   kernels continuous on `I`.

## Main declarations

- `Papers.arxiv_2609_32557.isUnit_one_sub_clm`, `inv_one_sub_clm_eq_tsum`.
- `Papers.arxiv_2609_32557.extPerturbQ`, `componentMoment`, `componentMomentVec`,
  `perturbMoment`, `perturbMomentVec`, `diagScaleMat`, `diagLowerScaleMat`.
- `Papers.arxiv_2609_32557.perturbMoment_eq_scaleA_mul_integral`, `perturbMoment_zero_eq`,
  `intervalIntegral_recurrentDomain_eq_sum_connectionMatrix`.
- `Papers.arxiv_2609_32557.isUnit_one_sub_diagScaleMat_mul_C`,
  `one_sub_diagScaleMat_mul_C_mulVec_componentMomentVec`,
  `one_sub_diagScaleMat_zero_mul_C_mulVec_componentMomentVec_zero`,
  `componentMomentVec_eq`, `componentMomentVec_zero`, `totalMoment_eq_sum`.
- `Papers.arxiv_2609_32557.rffIntegralTransform`,
  `rffIntegralTransform_eq_intervalIntegral`, `rffIntegralTransform_integrable`.

## Source correspondence

Corresponds to `arXiv:2609.32557v1` (version tag `v1` inferred from `SOURCE_LICENSE.txt`
publication date `2026-09-26`; `arxiv_metadata.json` absent;
`RFH_Arxive.tex`), Section 3:
- `\label{lemma}` (lines 834–837): `isUnit_one_sub_clm`, `inv_one_sub_clm_eq_tsum`.
- `\label{thm:recurrent-moments}` (lines 840–897): `isUnit_one_sub_diagScaleMat_mul_C`,
  `one_sub_diagScaleMat_mul_C_mulVec_componentMomentVec`, `componentMomentVec_eq`,
  `componentMomentVec_zero`, `totalMoment_eq_sum`.
- Integral transforms of bounded RFFs (lines 997–999): `rffIntegralTransform`,
  `rffIntegralTransform_eq_intervalIntegral`, `rffIntegralTransform_integrable`.

## Formalization Notes

None.
-/

public section

open scoped ENNReal NNReal Topology Matrix
open MeasureTheory

namespace Papers.arxiv_2609_32557

/-! ### Neumann Series Invertibility -/

/-- If `A` is a bounded linear operator on a real Banach space with `‖A‖ < 1`, then `1 - A` is
invertible. -/
theorem isUnit_one_sub_clm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (A : E →L[ℝ] E) (hA : ‖A‖ < 1) : IsUnit (1 - A) :=
  (Units.oneSub A hA).isUnit

/-- Neumann series expansion `(1 - A)⁻¹ = ∑_{n=0}^∞ A^n` in `E →L[ℝ] E` when `‖A‖ < 1`. -/
theorem inv_one_sub_clm_eq_tsum {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (A : E →L[ℝ] E) (hA : ‖A‖ < 1) :
    (↑(Units.oneSub A hA)⁻¹ : E →L[ℝ] E) = ∑' n : ℕ, A ^ n := by
  have hsum : Summable (fun n : ℕ ↦ A ^ n) := summable_geometric_of_norm_lt_one hA
  have hgeom : (1 - A) * (∑' n : ℕ, A ^ n) = 1 := by
    rw [sub_mul, one_mul, ← hsum.tsum_mul_left, hsum.tsum_eq_zero_add, pow_zero]
    have htail : (∑' n : ℕ, A ^ (n + 1)) = ∑' n : ℕ, A * A ^ n :=
      tsum_congr fun n ↦ pow_succ' A n
    rw [htail, add_sub_cancel_right]
  have hval : ((Units.oneSub A hA : (E →L[ℝ] E)ˣ) : E →L[ℝ] E) = 1 - A := Units.val_oneSub A hA
  calc
    (↑(Units.oneSub A hA)⁻¹ : E →L[ℝ] E)
      = (↑(Units.oneSub A hA)⁻¹ : E →L[ℝ] E) * 1 := (mul_one _).symm
    _ = (↑(Units.oneSub A hA)⁻¹ : E →L[ℝ] E) * ((1 - A) * (∑' n : ℕ, A ^ n)) := by rw [hgeom]
    _ = ((↑(Units.oneSub A hA)⁻¹ : E →L[ℝ] E) *
          (Units.oneSub A hA : E →L[ℝ] E)) * (∑' n : ℕ, A ^ n) := by rw [hval, mul_assoc]
    _ = ∑' n : ℕ, A ^ n := by rw [Units.inv_mul, one_mul]

/-! ### Recurrent Moment Definitions and Domain Decomposition -/

/-- Zero-extension of `q_i : J_i → ℝ` to `ℝ`. -/
@[expose] noncomputable def extPerturbQ {N : ℕ} (P : RecurrentPartition N)
    (q : ∀ i : Fin N, P.recurrentDomain i → ℝ) (i : Fin N) (t : ℝ) : ℝ := by
  classical
  exact if ht : t ∈ P.recurrentDomain i then q i ⟨t, ht⟩ else 0

@[simp]
lemma extPerturbQ_of_mem {N : ℕ} (P : RecurrentPartition N)
    (q : ∀ i : Fin N, P.recurrentDomain i → ℝ) (i : Fin N) {t : ℝ} (ht : t ∈ P.recurrentDomain i) :
    extPerturbQ P q i t = q i ⟨t, ht⟩ := by
  classical
  dsimp [extPerturbQ]; split_ifs; rfl

@[simp]
lemma extPerturbQ_of_notMem {N : ℕ} (P : RecurrentPartition N)
    (q : ∀ i : Fin N, P.recurrentDomain i → ℝ) (i : Fin N) {t : ℝ} (ht : t ∉ P.recurrentDomain i) :
    extPerturbQ P q i t = 0 := by
  classical
  dsimp [extPerturbQ]; split_ifs; rfl

/-- The `m`-th component moment `f_{i,m} = ∫_{I_i} x^m f(x) dx`. -/
noncomputable def componentMoment {N : ℕ} {P : RecurrentPartition N} {α : Fin N → ℝ}
    {q : ∀ i : Fin N, P.recurrentDomain i → ℝ} (hα : ∀ i : Fin N, |α i| < 1)
    (hq : ∃ C : ℝ, ∀ (i : Fin N) (t : P.recurrentDomain i), |q i t| ≤ C)
    (i : Fin N) (m : ℕ) : ℝ :=
  ∫ x in P.knot i.castSucc..P.knot i.succ, x ^ m * extBoundedRFF hα hq x

lemma componentMoment_def {N : ℕ} {P : RecurrentPartition N} {α : Fin N → ℝ}
    {q : ∀ i : Fin N, P.recurrentDomain i → ℝ} (hα : ∀ i : Fin N, |α i| < 1)
    (hq : ∃ C : ℝ, ∀ (i : Fin N) (t : P.recurrentDomain i), |q i t| ≤ C) (i : Fin N) (m : ℕ) :
    componentMoment hα hq i m =
      ∫ x in P.knot i.castSucc..P.knot i.succ, x ^ m * extBoundedRFF hα hq x := by rfl

/-- The vector `𝐟_m = (f_{1,m}, …, f_{N,m})^T` of `m`-th component moments. -/
noncomputable def componentMomentVec {N : ℕ} {P : RecurrentPartition N} {α : Fin N → ℝ}
    {q : ∀ i : Fin N, P.recurrentDomain i → ℝ} (hα : ∀ i : Fin N, |α i| < 1)
    (hq : ∃ C : ℝ, ∀ (i : Fin N) (t : P.recurrentDomain i), |q i t| ≤ C) (m : ℕ) : Fin N → ℝ :=
  fun i ↦ componentMoment hα hq i m

lemma componentMomentVec_def {N : ℕ} {P : RecurrentPartition N} {α : Fin N → ℝ}
    {q : ∀ i : Fin N, P.recurrentDomain i → ℝ} (hα : ∀ i : Fin N, |α i| < 1)
    (hq : ∃ C : ℝ, ∀ (i : Fin N) (t : P.recurrentDomain i), |q i t| ≤ C) (m : ℕ) :
    componentMomentVec hα hq m = fun i ↦ componentMoment hα hq i m := by rfl

@[simp]
lemma componentMomentVec_apply {N : ℕ} {P : RecurrentPartition N} {α : Fin N → ℝ}
    {q : ∀ i : Fin N, P.recurrentDomain i → ℝ} (hα : ∀ i : Fin N, |α i| < 1)
    (hq : ∃ C : ℝ, ∀ (i : Fin N) (t : P.recurrentDomain i), |q i t| ≤ C) (m : ℕ) (i : Fin N) :
    componentMomentVec hα hq m i = componentMoment hα hq i m := by rfl

/-- The `m`-th perturbation moment `Q_{i,m} = ∫_{I_i} x^m q_i(L_i⁻¹(x)) dx`. -/
noncomputable def perturbMoment {N : ℕ} (P : RecurrentPartition N)
    (q : ∀ i : Fin N, P.recurrentDomain i → ℝ) (i : Fin N) (m : ℕ) : ℝ :=
  ∫ x in P.knot i.castSucc..P.knot i.succ, x ^ m * extPerturbQ P q i (P.domainMapInv i x)

lemma perturbMoment_def {N : ℕ} (P : RecurrentPartition N)
    (q : ∀ i : Fin N, P.recurrentDomain i → ℝ) (i : Fin N) (m : ℕ) :
    perturbMoment P q i m =
      ∫ x in P.knot i.castSucc..P.knot i.succ, x ^ m * extPerturbQ P q i (P.domainMapInv i x) := by
  rfl

/-- The vector `𝐐_m = (Q_{1,m}, …, Q_{N,m})^T` of `m`-th perturbation moments. -/
noncomputable def perturbMomentVec {N : ℕ} (P : RecurrentPartition N)
    (q : ∀ i : Fin N, P.recurrentDomain i → ℝ) (m : ℕ) : Fin N → ℝ :=
  fun i ↦ perturbMoment P q i m

lemma perturbMomentVec_def {N : ℕ} (P : RecurrentPartition N)
    (q : ∀ i : Fin N, P.recurrentDomain i → ℝ) (m : ℕ) :
    perturbMomentVec P q m = fun i ↦ perturbMoment P q i m := by rfl

@[simp]
lemma perturbMomentVec_apply {N : ℕ} (P : RecurrentPartition N)
    (q : ∀ i : Fin N, P.recurrentDomain i → ℝ) (m : ℕ) (i : Fin N) :
    perturbMomentVec P q m i = perturbMoment P q i m := by rfl

/-- Diagonal matrix `D_m = diag(α_1 a_1^{m+1}, …, α_N a_N^{m+1})`. -/
noncomputable def diagScaleMat {N : ℕ} (P : RecurrentPartition N) (α : Fin N → ℝ)
    (m : ℕ) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.diagonal fun i : Fin N ↦ α i * (P.scaleA i) ^ (m + 1)

lemma diagScaleMat_def {N : ℕ} (P : RecurrentPartition N) (α : Fin N → ℝ) (m : ℕ) :
    diagScaleMat P α m = Matrix.diagonal fun i : Fin N ↦ α i * (P.scaleA i) ^ (m + 1) := by rfl

@[simp]
lemma diagScaleMat_apply_self {N : ℕ} (P : RecurrentPartition N) (α : Fin N → ℝ)
    (m : ℕ) (i : Fin N) : diagScaleMat P α m i i = α i * (P.scaleA i) ^ (m + 1) := by
  exact Matrix.diagonal_apply_eq _ _

lemma diagScaleMat_apply_of_ne {N : ℕ} (P : RecurrentPartition N) (α : Fin N → ℝ)
    (m : ℕ) {i j : Fin N} (hij : i ≠ j) : diagScaleMat P α m i j = 0 := by
  exact Matrix.diagonal_apply_ne _ hij

/-- Diagonal matrix `D_{m,k} = diag(α_1 a_1^{k+1} b_1^{m-k}, …, α_N a_N^{k+1} b_N^{m-k})`. -/
noncomputable def diagLowerScaleMat {N : ℕ} (P : RecurrentPartition N) (α : Fin N → ℝ)
    (m k : ℕ) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.diagonal fun i : Fin N ↦ α i * (P.scaleA i) ^ (k + 1) * (P.shiftB i) ^ (m - k)

lemma diagLowerScaleMat_def {N : ℕ} (P : RecurrentPartition N) (α : Fin N → ℝ) (m k : ℕ) :
    diagLowerScaleMat P α m k =
      Matrix.diagonal fun i : Fin N ↦ α i * (P.scaleA i) ^ (k + 1) * (P.shiftB i) ^ (m - k) := by
  rfl

/-- Change-of-variables formula `Q_{i,m} = a_i ∫_{J_i} (L_i(t))^m q_i(t) dt` for perturbation
moments. -/
theorem perturbMoment_eq_scaleA_mul_integral {N : ℕ} (P : RecurrentPartition N)
    (q : ∀ i : Fin N, P.recurrentDomain i → ℝ) (i : Fin N) (m : ℕ) :
    perturbMoment P q i m =
      P.scaleA i * ∫ t in P.knot (P.domLeft i)..P.knot (P.domRight i),
        (P.domainMap i t) ^ m * extPerturbQ P q i t := by
  rw [perturbMoment_def]
  have ha_ne : P.scaleA i ≠ 0 := (P.scaleA_pos i).ne'
  have hcov := intervalIntegral.integral_comp_mul_add
    (a := P.knot (P.domLeft i)) (b := P.knot (P.domRight i))
    (c := P.scaleA i) (d := P.shiftB i)
    (fun x ↦ x ^ m * extPerturbQ P q i (P.domainMapInv i x)) ha_ne
  rw [show P.scaleA i * P.knot (P.domLeft i) + P.shiftB i = P.knot i.castSucc from
        P.domainMap_left i,
      show P.scaleA i * P.knot (P.domRight i) + P.shiftB i = P.knot i.succ from
        P.domainMap_right i, smul_eq_mul] at hcov
  have hfun_eq : (fun t ↦ (P.scaleA i * t + P.shiftB i) ^ m *
      extPerturbQ P q i (P.domainMapInv i (P.scaleA i * t + P.shiftB i))) =
      fun t ↦ (P.domainMap i t) ^ m * extPerturbQ P q i t := by
    ext t; change (P.domainMap i t) ^ m * extPerturbQ P q i (P.domainMapInv i (P.domainMap i t)) = _
    rw [P.domainMapInv_domainMap i t]
  rw [hfun_eq] at hcov
  rw [hcov, ← mul_assoc, mul_inv_cancel₀ ha_ne, one_mul]

/-- Zeroth perturbation moment identity `Q_{i,0} = a_i ∫_{J_i} q_i(t) dt`. -/
theorem perturbMoment_zero_eq {N : ℕ} (P : RecurrentPartition N)
    (q : ∀ i : Fin N, P.recurrentDomain i → ℝ) (i : Fin N) :
    perturbMoment P q i 0 =
      P.scaleA i * ∫ t in P.knot (P.domLeft i)..P.knot (P.domRight i), extPerturbQ P q i t := by
  simpa using perturbMoment_eq_scaleA_mul_integral P q i 0

private lemma knot_uIcc_subset {N : ℕ} (P : RecurrentPartition N) (j k : Fin (N + 1)) :
    Set.uIcc (P.knot j) (P.knot k) ⊆ Set.uIcc (P.knot 0) (P.knot (Fin.last N)) :=
  Set.uIcc_subset_uIcc
    (Set.mem_uIcc_of_le (P.strictMono_knot.monotone (Fin.zero_le _))
      (P.strictMono_knot.monotone (Fin.le_last _)))
    (Set.mem_uIcc_of_le (P.strictMono_knot.monotone (Fin.zero_le _))
      (P.strictMono_knot.monotone (Fin.le_last _)))

private lemma intervalIntegral_knot_interval_eq_sum {N : ℕ} (P : RecurrentPartition N)
    {g : ℝ → ℝ} (hg : IntervalIntegrable g volume (P.knot 0) (P.knot (Fin.last N)))
    (a b : ℕ) (hab : a ≤ b) (hb : b ≤ N) :
    (∫ x in P.knot ⟨a, Nat.lt_succ_of_le (hab.trans hb)⟩..P.knot ⟨b, Nat.lt_succ_of_le hb⟩, g x) =
      ∑ r ∈ Finset.univ.filter (fun r : Fin N ↦ a ≤ r.val ∧ r.val < b),
        ∫ x in P.knot r.castSucc..P.knot r.succ, g x := by
  induction b, hab using Nat.le_induction with
  | base =>
    have hemp : (Finset.univ.filter fun r : Fin N ↦ a ≤ r.val ∧ r.val < a) = ∅ := by ext r; simp
    simp [hemp]
  | succ k hak ih =>
    let rk : Fin N := ⟨k, Nat.lt_of_succ_le hb⟩
    have hsplit : (Finset.univ.filter fun r : Fin N ↦ a ≤ r.val ∧ r.val < k + 1) =
        insert rk (Finset.univ.filter fun r : Fin N ↦ a ≤ r.val ∧ r.val < k) := by
      ext r
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff, rk]
      omega
    have hnotmem : rk ∉ Finset.univ.filter (fun r : Fin N ↦ a ≤ r.val ∧ r.val < k) := by simp [rk]
    rw [← intervalIntegral.integral_add_adjacent_intervals (hg.mono_set (knot_uIcc_subset P _ _))
      (hg.mono_set (knot_uIcc_subset P _ _)), ih (Nat.le_of_succ_le hb), hsplit,
      Finset.sum_insert hnotmem, add_comm]
    rfl

/-- Connection-matrix additivity over recurrent domains: for any interval-integrable function `g`
on `[x_0, x_N]`, `∫_{J_i} g(x) dx = ∑_{r=1}^N C_{ir} ∫_{I_r} g(x) dx`. -/
theorem intervalIntegral_recurrentDomain_eq_sum_connectionMatrix {N : ℕ}
    (P : RecurrentPartition N) {g : ℝ → ℝ}
    (hg : IntervalIntegrable g volume (P.knot 0) (P.knot (Fin.last N))) (i : Fin N) :
    (∫ x in P.knot (P.domLeft i)..P.knot (P.domRight i), g x) =
      ∑ r : Fin N, P.connectionMatrix i r * ∫ x in P.knot r.castSucc..P.knot r.succ, g x := by
  rw [intervalIntegral_knot_interval_eq_sum P hg (P.domLeft i).val (P.domRight i).val
    (Fin.le_iff_val_le_val.mp (P.dom_lt i).le) (Nat.le_of_lt_succ (P.domRight i).isLt),
    Finset.sum_filter]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  split_ifs with hr
  · have hmem : r ∈ P.recurrentIndices i := by
      rw [P.mem_recurrentIndices_iff, P.subInterval_subset_recurrentDomain_iff]
      simp only [Fin.le_iff_val_le_val, Fin.val_castSucc, Fin.val_succ]; omega
    rw [(P.connectionMatrix_apply_eq_one_iff i r).mpr hmem, one_mul]
  · have hnot_mem : r ∉ P.recurrentIndices i := by
      rw [P.mem_recurrentIndices_iff, P.subInterval_subset_recurrentDomain_iff]
      simp only [Fin.le_iff_val_le_val, Fin.val_castSucc, Fin.val_succ]; omega
    rw [(P.connectionMatrix_apply_eq_zero_iff i r).mpr hnot_mem, zero_mul]

/-! ### Step-Weighted Norm and Nonsingularity of `I_N - D_m C` -/

@[ext]
private structure StepWeightedVec {N : ℕ} (P : RecurrentPartition N) where
  val : Fin N → ℝ

private noncomputable def stepWeightedNorm {N : ℕ} (P : RecurrentPartition N)
    (v : StepWeightedVec P) : ℝ :=
  Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, P.pos⟩⟩) fun i ↦ |v.val i| / P.stepSize i

private lemma stepWeightedNorm_nonneg {N : ℕ} (P : RecurrentPartition N) (v : StepWeightedVec P) :
    0 ≤ stepWeightedNorm P v :=
  (div_nonneg (abs_nonneg _) (P.stepSize_pos ⟨0, P.pos⟩).le).trans
    (Finset.le_sup' (fun i ↦ |v.val i| / P.stepSize i) (Finset.mem_univ ⟨0, P.pos⟩))

private instance {N : ℕ} (P : RecurrentPartition N) : AddCommGroup (StepWeightedVec P) where
  add u v := ⟨u.val + v.val⟩
  add_assoc _ _ _ := StepWeightedVec.ext (add_assoc _ _ _)
  zero := ⟨0⟩
  zero_add _ := StepWeightedVec.ext (zero_add _)
  add_zero _ := StepWeightedVec.ext (add_zero _)
  nsmul n u := ⟨n • u.val⟩
  nsmul_zero _ := StepWeightedVec.ext (zero_nsmul _)
  nsmul_succ _ _ := StepWeightedVec.ext (succ_nsmul _ _)
  neg u := ⟨-u.val⟩
  sub u v := ⟨u.val - v.val⟩
  sub_eq_add_neg _ _ := StepWeightedVec.ext (sub_eq_add_neg _ _)
  zsmul n u := ⟨n • u.val⟩
  zsmul_zero' _ := StepWeightedVec.ext (zero_zsmul _)
  zsmul_succ' n u := StepWeightedVec.ext (by
    change ((n + 1 : ℕ) : ℤ) • u.val = (n : ℤ) • u.val + u.val
    rw [Nat.cast_add, Nat.cast_one, add_zsmul, one_zsmul])
  zsmul_neg' n u := StepWeightedVec.ext (by
    change Int.negSucc n • u.val = -(((n + 1 : ℕ) : ℤ) • u.val)
    rw [Int.negSucc_eq, neg_smul, natCast_zsmul]; rfl)
  neg_add_cancel _ := StepWeightedVec.ext (neg_add_cancel _)
  add_comm _ _ := StepWeightedVec.ext (add_comm _ _)

private instance {N : ℕ} (P : RecurrentPartition N) : Module ℝ (StepWeightedVec P) where
  smul c u := ⟨c • u.val⟩
  one_smul _ := StepWeightedVec.ext (one_smul _ _)
  mul_smul _ _ _ := StepWeightedVec.ext (mul_smul _ _ _)
  smul_zero _ := StepWeightedVec.ext (smul_zero _)
  smul_add _ _ _ := StepWeightedVec.ext (smul_add _ _ _)
  add_smul _ _ _ := StepWeightedVec.ext (add_smul _ _ _)
  zero_smul _ := StepWeightedVec.ext (zero_smul _ _)

private noncomputable instance {N : ℕ} (P : RecurrentPartition N) :
    NormedAddCommGroup (StepWeightedVec P) :=
  AddGroupNorm.toNormedAddCommGroup
    { toFun := stepWeightedNorm P
      map_zero' := by
        refine le_antisymm ?_ (stepWeightedNorm_nonneg P 0)
        dsimp only [stepWeightedNorm]; rw [Finset.sup'_le_iff]
        intro i _; change |0| / P.stepSize i ≤ 0; simp
      add_le' := fun u v ↦ by
        dsimp only [stepWeightedNorm]; rw [Finset.sup'_le_iff]; intro i _
        have htri : |u.val i + v.val i| / P.stepSize i ≤
            |u.val i| / P.stepSize i + |v.val i| / P.stepSize i := by
          rw [← add_div]; exact div_le_div_of_nonneg_right (abs_add_le _ _) (P.stepSize_pos i).le
        exact htri.trans (add_le_add
          (Finset.le_sup' (fun j ↦ |u.val j| / P.stepSize j) (Finset.mem_univ i))
          (Finset.le_sup' (fun j ↦ |v.val j| / P.stepSize j) (Finset.mem_univ i)))
      neg' := fun u ↦ by
        dsimp only [stepWeightedNorm]; congr 1; ext i
        change |-u.val i| / P.stepSize i = |u.val i| / P.stepSize i; rw [abs_neg]
      eq_zero_of_map_eq_zero' := fun u hu ↦ by
        ext i
        have hle : |u.val i| / P.stepSize i ≤ stepWeightedNorm P u :=
          Finset.le_sup' (fun j ↦ |u.val j| / P.stepSize j) (Finset.mem_univ i)
        rw [hu] at hle
        have hzero : |u.val i| / P.stepSize i = 0 :=
          le_antisymm hle (div_nonneg (abs_nonneg _) (P.stepSize_pos i).le)
        exact abs_eq_zero.mp ((div_eq_zero_iff.mp hzero).resolve_right (P.stepSize_pos i).ne') }

private instance {N : ℕ} (P : RecurrentPartition N) : NormedSpace ℝ (StepWeightedVec P) where
  norm_smul_le c u := by
    change stepWeightedNorm P ⟨c • u.val⟩ ≤ ‖c‖ * stepWeightedNorm P u
    dsimp only [stepWeightedNorm]; rw [Finset.sup'_le_iff]; intro i _
    have hmul : |(c • u.val) i| / P.stepSize i = ‖c‖ * (|u.val i| / P.stepSize i) := by
      rw [Pi.smul_apply, smul_eq_mul, abs_mul, Real.norm_eq_abs, mul_div_assoc]
    rw [hmul]
    exact mul_le_mul_of_nonneg_left
      (Finset.le_sup' (fun j ↦ |u.val j| / P.stepSize j) (Finset.mem_univ i)) (norm_nonneg c)

private noncomputable def stepWeightedEquiv {N : ℕ} (P : RecurrentPartition N) :
    StepWeightedVec P ≃ₗ[ℝ] (Fin N → ℝ) where
  toFun u := u.val
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun v := ⟨v⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Nonsingularity of `I_N - D_m C` in `Matrix (Fin N) (Fin N) ℝ` when `|α_i| < 1` for every `i`,
proved via the step-weighted maximum norm `‖v‖_h = max_i |v_i| / h_i` and Neumann series. -/
theorem isUnit_one_sub_diagScaleMat_mul_C {N : ℕ} (P : RecurrentPartition N) (α : Fin N → ℝ)
    (m : ℕ) (hα : ∀ i : Fin N, |α i| < 1) :
    IsUnit (1 - diagScaleMat P α m * P.connectionMatrix) := by
  have : FiniteDimensional ℝ (StepWeightedVec P) := (stepWeightedEquiv P).symm.finiteDimensional
  have : CompleteSpace (StepWeightedVec P) := FiniteDimensional.completeSpace ℝ (StepWeightedVec P)
  let M : Matrix (Fin N) (Fin N) ℝ := diagScaleMat P α m * P.connectionMatrix
  let A_lin : StepWeightedVec P →ₗ[ℝ] StepWeightedVec P :=
    { toFun := fun v ↦ ⟨M.mulVec v.val⟩
      map_add' := fun u v ↦ by congr 1; exact Matrix.mulVec_add M u.val v.val
      map_smul' := fun c v ↦ by congr 1; exact Matrix.mulVec_smul M c v.val }
  let A : StepWeightedVec P →L[ℝ] StepWeightedVec P := A_lin.toContinuousLinearMap
  let γ : ℝ := Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, P.pos⟩⟩)
    fun i ↦ |α i| * (P.scaleA i) ^ m
  have hγ_nonneg : 0 ≤ γ :=
    (mul_nonneg (abs_nonneg _) (pow_nonneg (P.scaleA_pos ⟨0, P.pos⟩).le m)).trans
      (Finset.le_sup' (fun i ↦ |α i| * (P.scaleA i) ^ m) (Finset.mem_univ ⟨0, P.pos⟩))
  have hγ_lt : γ < 1 := by
    dsimp only [γ]; rw [Finset.sup'_lt_iff]; intro i _
    have hp : (P.scaleA i) ^ m ≤ 1 := pow_le_one₀ (P.scaleA_pos i).le (P.scaleA_lt_one i).le
    exact (mul_le_mul_of_nonneg_left hp (abs_nonneg _)).trans_lt (by simpa using hα i)
  have hA_norm : ‖A‖ ≤ γ := by
    refine ContinuousLinearMap.opNorm_le_bound A hγ_nonneg fun v ↦ ?_
    change stepWeightedNorm P ⟨M.mulVec v.val⟩ ≤ γ * stepWeightedNorm P v
    dsimp only [stepWeightedNorm]; rw [Finset.sup'_le_iff]; intro i _
    have hrow : M.mulVec v.val i =
        α i * (P.scaleA i) ^ (m + 1) * ∑ r : Fin N, P.connectionMatrix i r * v.val r := by
      simp [M, diagScaleMat, Matrix.mulVec, dotProduct, Matrix.diagonal_mul, Finset.mul_sum,
        mul_assoc]
    have habs_sum : |∑ r : Fin N, P.connectionMatrix i r * v.val r| ≤
        P.domainLength i * stepWeightedNorm P v := by
      calc
        |∑ r : Fin N, P.connectionMatrix i r * v.val r|
          ≤ ∑ r : Fin N, |P.connectionMatrix i r * v.val r| := Finset.abs_sum_le_sum_abs _ _
        _ = ∑ r : Fin N, P.connectionMatrix i r * |v.val r| :=
            Finset.sum_congr rfl fun r _ ↦ by
              rw [abs_mul, abs_of_nonneg (P.connectionMatrix_nonneg i r)]
        _ ≤ ∑ r : Fin N, P.connectionMatrix i r * (P.stepSize r * stepWeightedNorm P v) := by
            refine Finset.sum_le_sum fun r _ ↦ mul_le_mul_of_nonneg_left ?_
              (P.connectionMatrix_nonneg i r)
            have hr : |v.val r| / P.stepSize r ≤ stepWeightedNorm P v :=
              Finset.le_sup' (fun j ↦ |v.val j| / P.stepSize j) (Finset.mem_univ r)
            exact ((div_le_iff₀ (P.stepSize_pos r)).mp hr).trans_eq (mul_comm _ _)
        _ = (∑ r : Fin N, P.connectionMatrix i r * P.stepSize r) * stepWeightedNorm P v := by
            simp_rw [← mul_assoc, ← Finset.sum_mul]
        _ = P.domainLength i * stepWeightedNorm P v := by
            rw [P.sum_connectionMatrix_mul_stepSize i]
    have ha_pos : 0 < P.scaleA i := P.scaleA_pos i
    have hh_pos : 0 < P.stepSize i := P.stepSize_pos i
    calc
      |M.mulVec v.val i| / P.stepSize i
        = (|α i| * (P.scaleA i) ^ (m + 1) * |∑ r : Fin N, P.connectionMatrix i r * v.val r|) /
            P.stepSize i := by rw [hrow, abs_mul, abs_mul, abs_of_pos (pow_pos ha_pos _)]
      _ ≤ (|α i| * (P.scaleA i) ^ (m + 1) * (P.domainLength i * stepWeightedNorm P v)) /
            P.stepSize i := by gcongr
      _ = |α i| * (P.scaleA i) ^ m * stepWeightedNorm P v := by
          rw [pow_succ _ m, show |α i| * ((P.scaleA i) ^ m * P.scaleA i) *
              (P.domainLength i * stepWeightedNorm P v) =
              |α i| * (P.scaleA i) ^ m * stepWeightedNorm P v *
                (P.scaleA i * P.domainLength i) by ring,
            P.scaleA_mul_domainLength i, mul_div_cancel_right₀ _ hh_pos.ne']
      _ ≤ γ * stepWeightedNorm P v :=
          mul_le_mul_of_nonneg_right
            (Finset.le_sup' (fun j ↦ |α j| * (P.scaleA j) ^ m) (Finset.mem_univ i))
            (stepWeightedNorm_nonneg P v)
  obtain ⟨u, hu⟩ := isUnit_one_sub_clm A (hA_norm.trans_lt hγ_lt)
  let invLin : (Fin N → ℝ) →ₗ[ℝ] (Fin N → ℝ) :=
    { toFun := fun v ↦ ((↑u⁻¹ : StepWeightedVec P →L[ℝ] StepWeightedVec P) ⟨v⟩).val
      map_add' := fun v w ↦ by
        rw [show (⟨v + w⟩ : StepWeightedVec P) = ⟨v⟩ + ⟨w⟩ from rfl, map_add]; rfl
      map_smul' := fun c v ↦ by
        rw [show (⟨c • v⟩ : StepWeightedVec P) = c • (⟨v⟩ : StepWeightedVec P) from rfl, map_smul]
        rfl }
  have hleft : invLin.comp (Matrix.toLin' (1 - M)) = LinearMap.id := LinearMap.ext fun v ↦ by
    have hmul : (1 - A) ⟨v⟩ = ⟨(1 - M).mulVec v⟩ := StepWeightedVec.ext (by
      change v - M.mulVec v = (1 - M).mulVec v; rw [Matrix.sub_mulVec, Matrix.one_mulVec])
    change ((↑u⁻¹ : StepWeightedVec P →L[ℝ] StepWeightedVec P) ⟨(1 - M).mulVec v⟩).val = v
    rw [← hmul, ← hu]
    exact congrArg (fun g : StepWeightedVec P →L[ℝ] StepWeightedVec P ↦ (g ⟨v⟩).val)
      (Units.inv_mul u)
  have hright : (Matrix.toLin' (1 - M)).comp invLin = LinearMap.id := LinearMap.ext fun v ↦ by
    set w : StepWeightedVec P := (↑u⁻¹ : StepWeightedVec P →L[ℝ] StepWeightedVec P) ⟨v⟩
    have hmul : (1 - A) w = ⟨(1 - M).mulVec w.val⟩ := StepWeightedVec.ext (by
      change w.val - M.mulVec w.val = (1 - M).mulVec w.val
      rw [Matrix.sub_mulVec, Matrix.one_mulVec])
    have hval : (1 - M).mulVec w.val = ((1 - A) w).val := (congrArg StepWeightedVec.val hmul).symm
    change (1 - M).mulVec w.val = v
    rw [hval, ← hu]
    exact congrArg (fun g : StepWeightedVec P →L[ℝ] StepWeightedVec P ↦ (g ⟨v⟩).val)
      (Units.mul_inv u)
  let B : Matrix (Fin N) (Fin N) ℝ := (Matrix.toLin').symm invLin
  refine ⟨⟨1 - M, B, Matrix.toLin'.injective ?_, Matrix.toLin'.injective ?_⟩, rfl⟩
  · rw [Matrix.toLin'_mul, LinearEquiv.apply_symm_apply, hright, Matrix.toLin'_one]
  · rw [Matrix.toLin'_mul, LinearEquiv.apply_symm_apply, hleft, Matrix.toLin'_one]

/-! ### Recurrent Moment Recurrence Relations -/

/-- Uninverted linear moment system `(I_N - D_m C) 𝐟_m = ∑_{k=0}^{m-1} C(m, k) D_{m,k} C 𝐟_k + 𝐐_m`
for the component moments of a bounded recurrent fractal function with continuous `q_i`. -/
theorem one_sub_diagScaleMat_mul_C_mulVec_componentMomentVec {N : ℕ} {P : RecurrentPartition N}
    {α : Fin N → ℝ} {q : ∀ i : Fin N, P.recurrentDomain i → ℝ}
    (hα : ∀ i : Fin N, |α i| < 1) (hq_cont : ∀ i : Fin N, Continuous (q i)) (m : ℕ) :
    (1 - diagScaleMat P α m * P.connectionMatrix).mulVec
        (componentMomentVec hα (exists_bound_of_continuous P q hq_cont) m) =
      (∑ k ∈ Finset.range m,
          (Nat.choose m k : ℝ) •
            (diagLowerScaleMat P α m k * P.connectionMatrix).mulVec
              (componentMomentVec hα (exists_bound_of_continuous P q hq_cont) k)) +
        perturbMomentVec P q m := by
  let hq := exists_bound_of_continuous P q hq_cont
  funext i
  have ha_ne : P.scaleA i ≠ 0 := (P.scaleA_pos i).ne'
  have hcomp_subst : componentMoment hα hq i m =
      α i * P.scaleA i * (∫ t in P.knot (P.domLeft i)..P.knot (P.domRight i),
        (P.domainMap i t) ^ m * extBoundedRFF hα hq t) + perturbMoment P q i m := by
    rw [componentMoment_def]
    have hae : ∀ᵐ x ∂volume, x ∈ Set.uIoc (P.knot i.castSucc) (P.knot i.succ) →
        x ^ m * extBoundedRFF hα hq x =
          x ^ m * (α i * extBoundedRFF hα hq (P.domainMapInv i x) +
            extPerturbQ P q i (P.domainMapInv i x)) := by
      rw [Set.uIoc_of_le (P.strictMono_knot Fin.castSucc_lt_succ).le]
      filter_upwards [compl_mem_ae_iff.mpr (MeasureTheory.measure_singleton (P.knot i.succ))]
        with x hx_ne hx_ioc
      rw [Set.mem_compl_iff, Set.mem_singleton_iff] at hx_ne
      have hx_ico : x ∈ Set.Ico (P.knot i.castSucc) (P.knot i.succ) :=
        ⟨hx_ioc.1.le, lt_of_le_of_ne hx_ioc.2 hx_ne⟩
      have hx_half : x ∈ P.halfOpenSubInterval i := by
        rw [P.halfOpenSubInterval_def]; split_ifs
        · exact hx_ico
        · exact Set.Ico_subset_Icc_self hx_ico
      have hx_base : x ∈ P.baseInterval := P.halfOpenSubInterval_subset_baseInterval i hx_half
      have ht_dom : P.domainMapInv i x ∈ P.recurrentDomain i :=
        P.mapsTo_domainMapInv i (Set.Ico_subset_Icc_self hx_ico)
      have hL_half : P.domainMap i (P.domainMapInv i x) ∈ P.halfOpenSubInterval i := by
        rwa [P.domainMap_domainMapInv i x]
      have hself := boundedRFF_eq_of_mem_halfOpen hα hq i ⟨P.domainMapInv i x, ht_dom⟩ hL_half
      rw [show (⟨P.domainMap i (P.domainMapInv i x),
            P.halfOpenSubInterval_subset_baseInterval i hL_half⟩ : P.baseInterval) =
          ⟨x, hx_base⟩ from Subtype.ext (P.domainMap_domainMapInv i x)] at hself
      rw [extBoundedRFF_of_mem hα hq hx_base, hself,
        extBoundedRFF_of_mem hα hq (P.recurrentDomain_subset_baseInterval i ht_dom),
        extPerturbQ_of_mem P q i ht_dom]
    rw [intervalIntegral.integral_congr_ae hae]
    have hcov := intervalIntegral.integral_comp_mul_add
      (a := P.knot (P.domLeft i)) (b := P.knot (P.domRight i))
      (c := P.scaleA i) (d := P.shiftB i)
      (fun x ↦ x ^ m * (α i * extBoundedRFF hα hq (P.domainMapInv i x) +
        extPerturbQ P q i (P.domainMapInv i x))) ha_ne
    rw [show P.scaleA i * P.knot (P.domLeft i) + P.shiftB i = P.knot i.castSucc from
          P.domainMap_left i,
        show P.scaleA i * P.knot (P.domRight i) + P.shiftB i = P.knot i.succ from
          P.domainMap_right i, smul_eq_mul] at hcov
    have hfun_eq : (fun t ↦ (P.scaleA i * t + P.shiftB i) ^ m *
        (α i * extBoundedRFF hα hq (P.domainMapInv i (P.scaleA i * t + P.shiftB i)) +
          extPerturbQ P q i (P.domainMapInv i (P.scaleA i * t + P.shiftB i)))) =
        fun t ↦ α i * ((P.domainMap i t) ^ m * extBoundedRFF hα hq t) +
          (P.domainMap i t) ^ m * extPerturbQ P q i t := by
      ext t
      have hdom_t : P.scaleA i * t + P.shiftB i = P.domainMap i t := rfl
      rw [hdom_t, P.domainMapInv_domainMap i t]; ring
    rw [hfun_eq] at hcov
    have hint1 : IntervalIntegrable
        (fun t ↦ α i * ((P.domainMap i t) ^ m * extBoundedRFF hα hq t))
        volume (P.knot (P.domLeft i)) (P.knot (P.domRight i)) :=
      (((boundedRFF_intervalIntegrable hα hq_cont).mono_set
        (knot_uIcc_subset P _ _)).continuousOn_mul (by fun_prop)).const_mul (α i)
    have hint2 : IntervalIntegrable
        (fun t ↦ (P.domainMap i t) ^ m * extPerturbQ P q i t)
        volume (P.knot (P.domLeft i)) (P.knot (P.domRight i)) := by
      refine ContinuousOn.intervalIntegrable ?_
      rw [Set.uIcc_of_le (P.strictMono_knot.monotone (P.dom_lt i).le)]
      have hq_sub : Continuous ((P.recurrentDomain i).domRestrict (extPerturbQ P q i)) := by
        rw [show (P.recurrentDomain i).domRestrict (extPerturbQ P q i) = q i by
          ext t; exact extPerturbQ_of_mem P q i t.2]
        exact hq_cont i
      exact ((continuous_pow m).comp (P.continuous_domainMap i)).continuousOn.mul
        (continuousOn_iff_continuous_domRestrict.mpr hq_sub)
    have hstep : (∫ x in P.knot i.castSucc..P.knot i.succ,
          x ^ m * (α i * extBoundedRFF hα hq (P.domainMapInv i x) +
            extPerturbQ P q i (P.domainMapInv i x))) =
        P.scaleA i * ∫ t in P.knot (P.domLeft i)..P.knot (P.domRight i),
          (α i * ((P.domainMap i t) ^ m * extBoundedRFF hα hq t) +
            (P.domainMap i t) ^ m * extPerturbQ P q i t) := by
      rw [hcov, ← mul_assoc, mul_inv_cancel₀ ha_ne, one_mul]
    rw [hstep, intervalIntegral.integral_add hint1 hint2, intervalIntegral.integral_const_mul,
      perturbMoment_eq_scaleA_mul_integral P q i m]
    ring
  have hbinom : (∫ t in P.knot (P.domLeft i)..P.knot (P.domRight i),
        (P.domainMap i t) ^ m * extBoundedRFF hα hq t) =
      ∑ k ∈ Finset.range (m + 1),
        (Nat.choose m k : ℝ) * (P.scaleA i) ^ k * (P.shiftB i) ^ (m - k) *
          ∫ t in P.knot (P.domLeft i)..P.knot (P.domRight i),
            t ^ k * extBoundedRFF hα hq t := by
    have hexp : (fun t ↦ (P.domainMap i t) ^ m * extBoundedRFF hα hq t) =
        fun t ↦ ∑ k ∈ Finset.range (m + 1),
          ((Nat.choose m k : ℝ) * (P.scaleA i) ^ k * (P.shiftB i) ^ (m - k)) *
            (t ^ k * extBoundedRFF hα hq t) := by
      ext t; rw [P.domainMap_def, add_pow, Finset.sum_mul]
      exact Finset.sum_congr rfl fun k _ ↦ by rw [mul_pow]; ring
    rw [hexp, intervalIntegral.integral_finsetSum]
    · exact Finset.sum_congr rfl fun k _ ↦ intervalIntegral.integral_const_mul _ _
    · intro k _
      exact (((boundedRFF_intervalIntegrable hα hq_cont).mono_set
        (knot_uIcc_subset P _ _)).continuousOn_mul (by fun_prop)).const_mul _
  have hdom_sum : ∀ k : ℕ,
      (∫ t in P.knot (P.domLeft i)..P.knot (P.domRight i), t ^ k * extBoundedRFF hα hq t) =
        ∑ r : Fin N, P.connectionMatrix i r * componentMoment hα hq r k := fun k ↦
    intervalIntegral_recurrentDomain_eq_sum_connectionMatrix P
      ((boundedRFF_intervalIntegrable hα hq_cont).continuousOn_mul (by fun_prop)) i
  have hcomp_full : componentMoment hα hq i m =
      (∑ k ∈ Finset.range m,
        (Nat.choose m k : ℝ) *
          ((diagLowerScaleMat P α m k * P.connectionMatrix).mulVec
            (componentMomentVec hα hq k)) i) +
      ((diagScaleMat P α m * P.connectionMatrix).mulVec (componentMomentVec hα hq m)) i +
      perturbMoment P q i m := by
    rw [hcomp_subst, hbinom, Finset.sum_range_succ, mul_add, Finset.mul_sum]
    congr 1; refine congrArg₂ (· + ·) ?_ ?_
    · refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [hdom_sum k]
      simp only [diagLowerScaleMat, componentMomentVec, Matrix.mulVec, dotProduct,
        Matrix.diagonal_mul, pow_succ, Finset.mul_sum]
      exact Finset.sum_congr rfl fun r _ ↦ by ring
    · rw [hdom_sum m]
      simp only [Nat.choose_self, Nat.cast_one, one_mul, Nat.sub_self, pow_zero, mul_one,
        diagScaleMat, componentMomentVec, Matrix.mulVec, dotProduct, Matrix.diagonal_mul,
        pow_succ, Finset.mul_sum]
      exact Finset.sum_congr rfl fun r _ ↦ by ring
  simp only [Matrix.sub_mulVec, Matrix.one_mulVec, Pi.sub_apply, Pi.add_apply,
    Finset.sum_apply, Pi.smul_apply, smul_eq_mul, perturbMomentVec] at hcomp_full ⊢
  change componentMoment hα hq i m -
      ((diagScaleMat P α m * P.connectionMatrix).mulVec (componentMomentVec hα hq m)) i = _
  linarith

/-- Uninverted zeroth moment system `(I_N - D_0 C) 𝐟_0 = 𝐐_0`. -/
theorem one_sub_diagScaleMat_zero_mul_C_mulVec_componentMomentVec_zero {N : ℕ}
    {P : RecurrentPartition N} {α : Fin N → ℝ} {q : ∀ i : Fin N, P.recurrentDomain i → ℝ}
    (hα : ∀ i : Fin N, |α i| < 1) (hq_cont : ∀ i : Fin N, Continuous (q i)) :
    (1 - diagScaleMat P α 0 * P.connectionMatrix).mulVec
        (componentMomentVec hα (exists_bound_of_continuous P q hq_cont) 0) =
      perturbMomentVec P q 0 := by
  simpa using one_sub_diagScaleMat_mul_C_mulVec_componentMomentVec hα hq_cont 0

/-- Explicit recurrent moment vector recurrence: for every `m : ℕ`,
`𝐟_m = (I_N - D_m C)⁻¹ (∑_{k=0}^{m-1} C(m, k) D_{m,k} C 𝐟_k + 𝐐_m)`. -/
theorem componentMomentVec_eq {N : ℕ} {P : RecurrentPartition N} {α : Fin N → ℝ}
    {q : ∀ i : Fin N, P.recurrentDomain i → ℝ} (hα : ∀ i : Fin N, |α i| < 1)
    (hq_cont : ∀ i : Fin N, Continuous (q i)) (m : ℕ) :
    componentMomentVec hα (exists_bound_of_continuous P q hq_cont) m =
      (1 - diagScaleMat P α m * P.connectionMatrix)⁻¹.mulVec
        ((∑ k ∈ Finset.range m,
            (Nat.choose m k : ℝ) •
              (diagLowerScaleMat P α m k * P.connectionMatrix).mulVec
                (componentMomentVec hα (exists_bound_of_continuous P q hq_cont) k)) +
          perturbMomentVec P q m) := by
  let hq := exists_bound_of_continuous P q hq_cont
  have hinv_mul : (1 - diagScaleMat P α m * P.connectionMatrix)⁻¹ *
      (1 - diagScaleMat P α m * P.connectionMatrix) = 1 :=
    Matrix.nonsing_inv_mul _ ((isUnit_one_sub_diagScaleMat_mul_C P α m hα).map Matrix.detMonoidHom)
  calc
    componentMomentVec hα hq m
      = ((1 - diagScaleMat P α m * P.connectionMatrix)⁻¹ *
          (1 - diagScaleMat P α m * P.connectionMatrix)).mulVec (componentMomentVec hα hq m) := by
        rw [hinv_mul, Matrix.one_mulVec]
    _ = _ := by
        rw [← Matrix.mulVec_mulVec, one_sub_diagScaleMat_mul_C_mulVec_componentMomentVec hα hq_cont]

/-- Explicit formula `𝐟_0 = (I_N - D_0 C)⁻¹ 𝐐_0` for the vector of zeroth component moments. -/
theorem componentMomentVec_zero {N : ℕ} {P : RecurrentPartition N} {α : Fin N → ℝ}
    {q : ∀ i : Fin N, P.recurrentDomain i → ℝ} (hα : ∀ i : Fin N, |α i| < 1)
    (hq_cont : ∀ i : Fin N, Continuous (q i)) :
    componentMomentVec hα (exists_bound_of_continuous P q hq_cont) 0 =
      (1 - diagScaleMat P α 0 * P.connectionMatrix)⁻¹.mulVec (perturbMomentVec P q 0) := by
  simpa using componentMomentVec_eq hα hq_cont 0

/-- Total moment decomposition `∫_I x^m f(x) dx = ∑_{i=1}^N f_{i,m}` across subintervals. -/
theorem totalMoment_eq_sum {N : ℕ} {P : RecurrentPartition N} {α : Fin N → ℝ}
    {q : ∀ i : Fin N, P.recurrentDomain i → ℝ} (hα : ∀ i : Fin N, |α i| < 1)
    (hq_cont : ∀ i : Fin N, Continuous (q i)) (m : ℕ) :
    (∫ x in P.knot 0..P.knot (Fin.last N),
        x ^ m * extBoundedRFF hα (exists_bound_of_continuous P q hq_cont) x) =
      ∑ i : Fin N, componentMoment hα (exists_bound_of_continuous P q hq_cont) i m := by
  have hsum := intervalIntegral_knot_interval_eq_sum P
    ((boundedRFF_intervalIntegrable hα hq_cont).continuousOn_mul (continuous_pow m).continuousOn)
    0 N (Nat.zero_le N) le_rfl
  rwa [show (Finset.univ.filter fun r : Fin N ↦ 0 ≤ r.val ∧ r.val < N) = Finset.univ by
    ext r; simp] at hsum

/-! ### Integral Transforms of Bounded RFFs -/

/-- Integral transform `f̂(s) = ∫_{ℝ} K(x, s) f(x) dx` of the zero-extended bounded recurrent
fractal function against a kernel `K : ℝ → S → ℝ`. -/
noncomputable def rffIntegralTransform {S : Type*} {N : ℕ} {P : RecurrentPartition N}
    {α : Fin N → ℝ} {q : ∀ i : Fin N, P.recurrentDomain i → ℝ} (hα : ∀ i : Fin N, |α i| < 1)
    (hq : ∃ C : ℝ, ∀ (i : Fin N) (t : P.recurrentDomain i), |q i t| ≤ C)
    (K : ℝ → S → ℝ) (s : S) : ℝ :=
  ∫ x : ℝ, K x s * extBoundedRFF hα hq x

lemma rffIntegralTransform_def {S : Type*} {N : ℕ} {P : RecurrentPartition N}
    {α : Fin N → ℝ} {q : ∀ i : Fin N, P.recurrentDomain i → ℝ} (hα : ∀ i : Fin N, |α i| < 1)
    (hq : ∃ C : ℝ, ∀ (i : Fin N) (t : P.recurrentDomain i), |q i t| ≤ C)
    (K : ℝ → S → ℝ) (s : S) :
    rffIntegralTransform hα hq K s = ∫ x : ℝ, K x s * extBoundedRFF hα hq x := by rfl

private lemma indicator_mul_extBoundedRFF {N : ℕ} {P : RecurrentPartition N}
    {α : Fin N → ℝ} {q : ∀ i : Fin N, P.recurrentDomain i → ℝ} (hα : ∀ i : Fin N, |α i| < 1)
    (hq : ∃ C : ℝ, ∀ (i : Fin N) (t : P.recurrentDomain i), |q i t| ≤ C) (g : ℝ → ℝ) :
    (Set.Icc (P.knot 0) (P.knot (Fin.last N))).indicator
        (fun x : ℝ ↦ g x * extBoundedRFF hα hq x) =
      fun x : ℝ ↦ g x * extBoundedRFF hα hq x := by
  ext x
  by_cases hx : x ∈ Set.Icc (P.knot 0) (P.knot (Fin.last N))
  · rw [Set.indicator_of_mem hx]
  · rw [Set.indicator_of_notMem hx, extBoundedRFF_of_notMem hα hq (by rwa [P.baseInterval_def]),
      mul_zero]

/-- Because `extBoundedRFF` vanishes outside `I = [x_0, x_N]`, the integral transform over `ℝ`
reduces to the interval integral over `[x_0, x_N]`. -/
theorem rffIntegralTransform_eq_intervalIntegral {S : Type*} {N : ℕ} {P : RecurrentPartition N}
    {α : Fin N → ℝ} {q : ∀ i : Fin N, P.recurrentDomain i → ℝ} (hα : ∀ i : Fin N, |α i| < 1)
    (hq : ∃ C : ℝ, ∀ (i : Fin N) (t : P.recurrentDomain i), |q i t| ≤ C)
    (K : ℝ → S → ℝ) (s : S) :
    rffIntegralTransform hα hq K s =
      ∫ x in P.knot 0..P.knot (Fin.last N), K x s * extBoundedRFF hα hq x := by
  have hle : P.knot 0 ≤ P.knot (Fin.last N) := P.strictMono_knot.monotone (Fin.zero_le _)
  calc
    rffIntegralTransform hα hq K s
      = ∫ x : ℝ, (Set.Icc (P.knot 0) (P.knot (Fin.last N))).indicator
          (fun x : ℝ ↦ K x s * extBoundedRFF hα hq x) x := by
        rw [rffIntegralTransform_def]
        exact congrArg (fun f : ℝ → ℝ ↦ ∫ x : ℝ, f x)
          (indicator_mul_extBoundedRFF hα hq (fun x ↦ K x s)).symm
    _ = ∫ x in Set.Icc (P.knot 0) (P.knot (Fin.last N)), K x s * extBoundedRFF hα hq x :=
        MeasureTheory.integral_indicator measurableSet_Icc
    _ = ∫ x in Set.Ioc (P.knot 0) (P.knot (Fin.last N)), K x s * extBoundedRFF hα hq x :=
        MeasureTheory.integral_Icc_eq_integral_Ioc
    _ = ∫ x in P.knot 0..P.knot (Fin.last N), K x s * extBoundedRFF hα hq x :=
        (intervalIntegral.integral_of_le hle).symm

/-- When each `q_i` is continuous on `J_i` and `x ↦ K x s` is continuous on `I = [x_0, x_N]`,
the kernel-weighted RFF integrand is Lebesgue integrable on `ℝ`. -/
theorem rffIntegralTransform_integrable {S : Type*} {N : ℕ} {P : RecurrentPartition N}
    {α : Fin N → ℝ} {q : ∀ i : Fin N, P.recurrentDomain i → ℝ}
    (hα : ∀ i : Fin N, |α i| < 1) (hq_cont : ∀ i : Fin N, Continuous (q i))
    {K : ℝ → S → ℝ} {s : S} (hK : ContinuousOn (fun x ↦ K x s) P.baseInterval) :
    Integrable
      (fun x : ℝ ↦ K x s * extBoundedRFF hα (exists_bound_of_continuous P q hq_cont) x)
      volume := by
  let hq := exists_bound_of_continuous P q hq_cont
  have hle : P.knot 0 ≤ P.knot (Fin.last N) := P.strictMono_knot.monotone (Fin.zero_le _)
  have hK_uIcc : ContinuousOn (fun x ↦ K x s) (Set.uIcc (P.knot 0) (P.knot (Fin.last N))) := by
    rwa [Set.uIcc_of_le hle, ← P.baseInterval_def]
  have hint_on : IntegrableOn (fun x ↦ K x s * extBoundedRFF hα hq x)
      (Set.Icc (P.knot 0) (P.knot (Fin.last N))) volume :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hle).mp
      ((boundedRFF_intervalIntegrable hα hq_cont).continuousOn_mul hK_uIcc)
  exact (indicator_mul_extBoundedRFF hα hq (fun x ↦ K x s)) ▸
    (integrable_indicator_iff measurableSet_Icc).mpr hint_on

end Papers.arxiv_2609_32557
