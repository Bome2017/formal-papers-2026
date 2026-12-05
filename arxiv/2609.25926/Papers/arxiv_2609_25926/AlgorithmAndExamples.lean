module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jürgen Jeschke, Dirk Lorenz, "Enhanced
   attenuation modelling for multispectral computed tomography", arXiv:2609.25926,
   https://arxiv.org/abs/2609.25926, DOI: https://doi.org/10.1007/s11220-026-00873-w. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.LinearAlgebra.LeastSquares
public import Mathlib.Algebra.Order.Star.Real
public import Papers.arxiv_2609_25926.BinDiffeomorphism
public import Papers.arxiv_2609_25926.BinUniqueness
public import Papers.arxiv_2609_25926.ForwardModel
public import Papers.arxiv_2609_25926.SinogramDecomposition

import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Recursive Bin-Decomposition Algorithm, Numerical Examples, and Source Discrepancy Witnesses

This module formalizes the one-dimensional single-interval inversion subproblem, the backward
recursive bin-decomposition algorithm, least-squares material-energy recovery in the sinogram
three-step pipeline, the calibration matrix formula, the concrete two-material iodine-gadolinium
verification, a joint intended-domain non-vacuity witness for the ideal-bin theory, and three
compiling counterexamples documenting mathematical discrepancies in the source paper. All results
are proved under standard Lean axioms.

## Main declarations

- `binIntervalEval`, `strictAnti_binIntervalEval`, `strictConvexOn_binIntervalEval`,
  `binIntervalPrimitive`, `strictConvexOn_binIntervalPrimitive`, `solveBinInterval`,
  `solveBinInterval_spec`, `solveBinInterval_eq_of_eval_eq`: single-interval exponential integral
  evaluation, strict antitonicity, strict convexity, convex primitive objective, and unique
  inverse solver.
- `recursiveBinStep`, `recursiveBinDecomp`, `recursiveBinDecomp_step_eq`,
  `recursiveBinDecomp_eq_of_binReading_eq`: backward recursive bin-decomposition algorithm and
  exact recovery under triangular tail support.
- `eq_of_isLeastSquaresSol_of_ker_eq_bot`, `pinv_mulVec_mulVec_eq_of_ker_eq_bot`,
  `threeStep_approach_one_exact_recovery`, `non_unique_mulVec_of_ker_ne_bot`: exact Euclidean
  least-squares / pseudoinverse recovery when $\ker A^{(k)} = \{0\}$, end-to-end three-step
  recovery, and non-uniqueness when $\ker A^{(k)} \ne \{0\}$.
- `calibrationMatrix_eq_of_ideal`: exact recovery of the $m$-th column of $A$ via
  $\Psi^{-1}(\Phi(e_m))$ when the sub-edge sensitivity integral vanishes.
- `iodGadGrid`, `iodGadMatrix`, `iodGadSens`, `det_reducedMatrix_iodGadMatrix_ne_zero`,
  `ker_reducedMatrix_iodGadMatrix_eq_bot`, `iodGad_binSinogram_injective`,
  `idealBin_joint_nonvacuity_witness`: concrete $3 \times 2$ iodine-gadolinium verification and
  $2 \times 2$ joint intended-domain non-vacuity witness.
- `errata_lem_surjectivity_counterexample_n_eq_one`, `errata_subinterval_offset_counterexample`,
  `errata_shell_coefficients_counterexample`: three compiling counterexamples on genuine carriers.

## Source correspondence

- `article_revised.tex` (`sec:Num_Ex`, lines 567–706):
  - `alg:RecursiveBinDecomposition` (lines 600–612), one-dimensional convexity and Newton solve
    (line 616), least-squares material-energy decomposition (line 617), `eq:calcA`
    (lines 679–682), iodine-gadolinium $3 \times 2$ verification (lines 578–592), and kernel
    necessity (line 702).
- `README.md#formalization-notes`: compiled counterexamples for `lem:surjectivity` ($n = 1$),
  `eq:new-Phi` / `eq:Phi_Psi_A` / `eq:calcA` ($\int_0^{E_0} s_b \ne 0$), and
  `eq:material-attenuation-spectrum` (below-lowest-shell $0$ and physical ordering
  $E_m^{(M)} < E_m^{(L)} < E_m^{(K)}$).
-/

public section

noncomputable section

namespace Papers.arxiv_2609_25926

open MeasureTheory Set Filter Matrix
open scoped ContDiff Manifold Topology

/-! ### Single-Interval Evaluation, Strict Convexity, and Inverse Solver -/

section SingleIntervalSolver

/-- Single-interval bin-reading integral $\int_{I_j} s_b(x)\exp(-x^{-c} t)\,dx$. -/
def binIntervalEval {n_spec n_bin : ℕ} (c : ℝ) (E : Fin (n_spec + 1) → ℝ)
    (s : Fin n_bin → ℝ → ℝ) (b : Fin n_bin) (j : Fin n_spec) (t : ℝ) : ℝ :=
  ∫ x in spectralInterval E j, s b x * Real.exp (-x ^ (-c) * t)

/-- Function-level unfolding of `binIntervalEval`. -/
lemma binIntervalEval_def {n_spec n_bin : ℕ} (c : ℝ) (E : Fin (n_spec + 1) → ℝ)
    (s : Fin n_bin → ℝ → ℝ) (b : Fin n_bin) (j : Fin n_spec) :
    binIntervalEval c E s b j =
      fun t ↦ ∫ x in spectralInterval E j, s b x * Real.exp (-x ^ (-c) * t) := by
  unfold binIntervalEval; rfl

/-- Pointwise evaluation of `binIntervalEval`. -/
@[simp] lemma binIntervalEval_apply {n_spec n_bin : ℕ} (c : ℝ) (E : Fin (n_spec + 1) → ℝ)
    (s : Fin n_bin → ℝ → ℝ) (b : Fin n_bin) (j : Fin n_spec) (t : ℝ) :
    binIntervalEval c E s b j t =
      ∫ x in spectralInterval E j, s b x * Real.exp (-x ^ (-c) * t) := by
  unfold binIntervalEval; rfl

/-- Decomposition of `binReading c E s v b` as the sum over $j$ of
`binIntervalEval c E s b j (v j)`. -/
theorem binReading_eq_sum_binIntervalEval {n_spec n_bin : ℕ} (c : ℝ)
    (E : Fin (n_spec + 1) → ℝ) (s : Fin n_bin → ℝ → ℝ) (v : Fin n_spec → ℝ) (b : Fin n_bin) :
    binReading c E s v b = ∑ j : Fin n_spec, binIntervalEval c E s b j (v j) := by
  simp only [binReading_apply, binIntervalEval_apply]

private lemma integrableOn_spectralInterval_mul_exp_mono {n_spec : ℕ} (c t : ℝ)
    {E : Fin (n_spec + 1) → ℝ} (hE : Monotone E) (hE_pos : 0 < E 0) (j : Fin n_spec)
    {g : ℝ → ℝ} (hg : IntegrableOn g (spectralInterval E j)) :
    IntegrableOn (fun x ↦ g x * Real.exp (-x ^ (-c) * t)) (spectralInterval E j) := by
  rw [spectralInterval_def] at hg ⊢
  have hcont : ContinuousOn (fun x : ℝ ↦ Real.exp (-x ^ (-c) * t))
      (Set.Icc (E j.castSucc) (E j.succ)) :=
    Real.continuous_exp.comp_continuousOn (ContinuousOn.mul (ContinuousOn.neg
      (ContinuousOn.rpow_const continuousOn_id fun x hx ↦
        Or.inl (lt_of_lt_of_le hE_pos ((hE (Fin.zero_le _)).trans hx.1)).ne')) continuousOn_const)
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont
  refine Integrable.mul_bdd (c := M) hg
    ((hcont.mono Set.Ico_subset_Icc_self).aestronglyMeasurable measurableSet_Ico) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ico] with x hx
  exact hM x (Set.Ico_subset_Icc_self hx)

/-- Strict antitonicity of `t ↦ binIntervalEval c E s b j t` on $\mathbb{R}$. -/
theorem strictAnti_binIntervalEval {n_spec n_bin : ℕ} (c : ℝ) {E : Fin (n_spec + 1) → ℝ}
    (hE : Monotone E) (hE_pos : 0 < E 0) {s : Fin n_bin → ℝ → ℝ} (b : Fin n_bin) (j : Fin n_spec)
    (hs_nonneg : ∀ x ∈ spectralInterval E j, 0 ≤ s b x)
    (hs_int : IntegrableOn (s b) (spectralInterval E j))
    (hs_ne : (∫ x in spectralInterval E j, s b x) ≠ 0) :
    StrictAnti (binIntervalEval c E s b j) := by
  simpa only [binIntervalEval_def] using
    strictAnti_integral_spectralInterval_mul_exp c hE hE_pos j hs_nonneg hs_int hs_ne

/-- Strict convexity of `t ↦ binIntervalEval c E s b j t` on $\mathbb{R}$ when $s_b \ge 0$ is
integrable on $I_j$ with nonzero integral and $0 < E_0$. -/
theorem strictConvexOn_binIntervalEval {n_spec n_bin : ℕ} (c : ℝ) {E : Fin (n_spec + 1) → ℝ}
    (hE : Monotone E) (hE_pos : 0 < E 0) {s : Fin n_bin → ℝ → ℝ} (b : Fin n_bin) (j : Fin n_spec)
    (hs_nonneg : ∀ x ∈ spectralInterval E j, 0 ≤ s b x)
    (hs_int : IntegrableOn (s b) (spectralInterval E j))
    (hs_ne : (∫ x in spectralInterval E j, s b x) ≠ 0) :
    StrictConvexOn ℝ Set.univ (binIntervalEval c E s b j) := by
  refine ⟨convex_univ, fun t₁ _ t₂ _ ht a₁ a₂ ha₁ ha₂ ha12 ↦ ?_⟩
  let t₃ : ℝ := a₁ * t₁ + a₂ * t₂
  let gap : ℝ → ℝ := fun x ↦
    a₁ * Real.exp (-x ^ (-c) * t₁) + a₂ * Real.exp (-x ^ (-c) * t₂) - Real.exp (-x ^ (-c) * t₃)
  have hint₁ := (integrableOn_spectralInterval_mul_exp_mono c t₁ hE hE_pos j hs_int).const_mul a₁
  have hint₂ := (integrableOn_spectralInterval_mul_exp_mono c t₂ hE hE_pos j hs_int).const_mul a₂
  have hint₃ := integrableOn_spectralInterval_mul_exp_mono c t₃ hE hE_pos j hs_int
  have hsum : IntegrableOn
      (fun x ↦ a₁ * (s b x * Real.exp (-x ^ (-c) * t₁)) +
        a₂ * (s b x * Real.exp (-x ^ (-c) * t₂)))
      (spectralInterval E j) := Integrable.add hint₁ hint₂
  have hgap_int : IntegrableOn (fun x ↦ s b x * gap x) (spectralInterval E j) :=
    IntegrableOn.congr_fun (Integrable.sub hsum hint₃)
      (fun x _ ↦ by dsimp only [Pi.sub_apply, gap]; ring) (measurableSet_spectralInterval E j)
  have hgap_pos : ∀ x ∈ spectralInterval E j, 0 < gap x := fun x hx ↦ by
    have hx_pos := lt_of_lt_of_le hE_pos ((hE (Fin.zero_le _)).trans
      ((mem_spectralInterval E j).mp hx).1)
    have hpow_ne : -x ^ (-c) ≠ 0 := neg_ne_zero.mpr (Real.rpow_pos_of_pos hx_pos (-c)).ne'
    have hconv := strictConvexOn_exp.2 (Set.mem_univ (-x ^ (-c) * t₁))
      (Set.mem_univ (-x ^ (-c) * t₂)) (mul_right_injective₀ hpow_ne |>.ne ht) ha₁ ha₂ ha12
    have harg : a₁ • (-x ^ (-c) * t₁) + a₂ • (-x ^ (-c) * t₂) = -x ^ (-c) * t₃ := by
      simp only [smul_eq_mul, t₃]; ring
    rw [harg] at hconv; simp only [smul_eq_mul] at hconv; dsimp only [gap]; linarith
  have hpos := integral_spectralInterval_mul_pos hs_nonneg hs_ne hgap_pos hgap_int
  have hlin : (∫ x in spectralInterval E j, s b x * gap x) =
      a₁ * binIntervalEval c E s b j t₁ + a₂ * binIntervalEval c E s b j t₂ -
        binIntervalEval c E s b j t₃ := by
    rw [setIntegral_congr_fun (measurableSet_spectralInterval E j) fun x _ ↦ show s b x * gap x =
      (a₁ * (s b x * Real.exp (-x ^ (-c) * t₁)) + a₂ * (s b x * Real.exp (-x ^ (-c) * t₂))) -
      s b x * Real.exp (-x ^ (-c) * t₃) by dsimp only [gap]; ring]
    rw [integral_sub hsum hint₃, integral_add hint₁ hint₂, integral_const_mul, integral_const_mul]
    simp only [binIntervalEval_apply]
  simp only [smul_eq_mul]
  change binIntervalEval c E s b j t₃ <
    a₁ * binIntervalEval c E s b j t₁ + a₂ * binIntervalEval c E s b j t₂
  linarith

/-- Convex primitive objective $t \mapsto \int_{I_j} s_b(x) x^c \exp(-x^{-c} t)\,dx + y t$ whose
stationary point solves `binIntervalEval c E s b j t = y`. -/
def binIntervalPrimitive {n_spec n_bin : ℕ} (c : ℝ) (E : Fin (n_spec + 1) → ℝ)
    (s : Fin n_bin → ℝ → ℝ) (b : Fin n_bin) (j : Fin n_spec) (y t : ℝ) : ℝ :=
  (∫ x in spectralInterval E j, s b x * x ^ c * Real.exp (-x ^ (-c) * t)) + y * t

/-- Function-level unfolding of `binIntervalPrimitive`. -/
lemma binIntervalPrimitive_def {n_spec n_bin : ℕ} (c : ℝ) (E : Fin (n_spec + 1) → ℝ)
    (s : Fin n_bin → ℝ → ℝ) (b : Fin n_bin) (j : Fin n_spec) (y : ℝ) :
    binIntervalPrimitive c E s b j y = fun t ↦
      (∫ x in spectralInterval E j, s b x * x ^ c * Real.exp (-x ^ (-c) * t)) + y * t := by
  unfold binIntervalPrimitive; rfl

/-- Pointwise evaluation of `binIntervalPrimitive`. -/
@[simp] lemma binIntervalPrimitive_apply {n_spec n_bin : ℕ} (c : ℝ) (E : Fin (n_spec + 1) → ℝ)
    (s : Fin n_bin → ℝ → ℝ) (b : Fin n_bin) (j : Fin n_spec) (y t : ℝ) :
    binIntervalPrimitive c E s b j y t =
      (∫ x in spectralInterval E j, s b x * x ^ c * Real.exp (-x ^ (-c) * t)) + y * t := by
  unfold binIntervalPrimitive; rfl

/-- Strict convexity on $\mathbb{R}$ of the single-interval primitive objective
`binIntervalPrimitive c E s b j y`. -/
theorem strictConvexOn_binIntervalPrimitive {n_spec n_bin : ℕ} (c : ℝ)
    {E : Fin (n_spec + 1) → ℝ} (hE : Monotone E) (hE_pos : 0 < E 0) {s : Fin n_bin → ℝ → ℝ}
    (b : Fin n_bin) (j : Fin n_spec)
    (hs_nonneg : ∀ x ∈ spectralInterval E j, 0 ≤ s b x)
    (hs_int : IntegrableOn (s b) (spectralInterval E j))
    (hs_ne : (∫ x in spectralInterval E j, s b x) ≠ 0) (y : ℝ) :
    StrictConvexOn ℝ Set.univ (binIntervalPrimitive c E s b j y) := by
  let g : ℝ → ℝ := fun x ↦ s b x * x ^ c
  have hg_nonneg : ∀ x ∈ spectralInterval E j, 0 ≤ g x := fun x hx ↦
    mul_nonneg (hs_nonneg x hx)
      (Real.rpow_pos_of_pos (lt_of_lt_of_le hE_pos
        ((hE (Fin.zero_le _)).trans ((mem_spectralInterval E j).mp hx).1)) c).le
  have hg_int : IntegrableOn g (spectralInterval E j) := by
    rw [spectralInterval_def] at hs_int ⊢
    have hcont : ContinuousOn (fun x : ℝ ↦ x ^ c) (Set.Icc (E j.castSucc) (E j.succ)) :=
      ContinuousOn.rpow_const continuousOn_id fun x hx ↦
        Or.inl (lt_of_lt_of_le hE_pos ((hE (Fin.zero_le _)).trans hx.1)).ne'
    obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont
    refine Integrable.mul_bdd (c := M) hs_int
      ((hcont.mono Set.Ico_subset_Icc_self).aestronglyMeasurable measurableSet_Ico) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ico] with x hx
    exact hM x (Set.Ico_subset_Icc_self hx)
  have hg_ne : (∫ x in spectralInterval E j, g x) ≠ 0 :=
    (integral_spectralInterval_mul_pos hs_nonneg hs_ne (fun x hx ↦ Real.rpow_pos_of_pos
      (lt_of_lt_of_le hE_pos ((hE (Fin.zero_le _)).trans ((mem_spectralInterval E j).mp hx).1)) c)
      hg_int).ne'
  have hconv := strictConvexOn_binIntervalEval c hE hE_pos (s := fun _ : Fin 1 ↦ g) 0 j
    hg_nonneg hg_int hg_ne
  refine ⟨convex_univ, fun t₁ _ t₂ _ ht a₁ a₂ ha₁ ha₂ ha12 ↦ ?_⟩
  have h1 := hconv.2 (Set.mem_univ t₁) (Set.mem_univ t₂) ht ha₁ ha₂ ha12
  simp only [binIntervalEval_apply, smul_eq_mul] at h1
  simp only [binIntervalPrimitive_apply, smul_eq_mul]
  linarith [show a₁ * (y * t₁) + a₂ * (y * t₂) = y * (a₁ * t₁ + a₂ * t₂) by ring]

/-- Unique real inverse `t` solving `binIntervalEval c E s b j t = y`. -/
def solveBinInterval {n_spec n_bin : ℕ} (c : ℝ) (E : Fin (n_spec + 1) → ℝ)
    (s : Fin n_bin → ℝ → ℝ) (b : Fin n_bin) (j : Fin n_spec) (y : ℝ) : ℝ :=
  Function.invFun (binIntervalEval c E s b j) y

/-- Function-level unfolding of `solveBinInterval`. -/
lemma solveBinInterval_def {n_spec n_bin : ℕ} (c : ℝ) (E : Fin (n_spec + 1) → ℝ)
    (s : Fin n_bin → ℝ → ℝ) (b : Fin n_bin) (j : Fin n_spec) :
    solveBinInterval c E s b j = Function.invFun (binIntervalEval c E s b j) := by
  unfold solveBinInterval; rfl

/-- Pointwise evaluation of `solveBinInterval`. -/
@[simp] lemma solveBinInterval_apply {n_spec n_bin : ℕ} (c : ℝ) (E : Fin (n_spec + 1) → ℝ)
    (s : Fin n_bin → ℝ → ℝ) (b : Fin n_bin) (j : Fin n_spec) (y : ℝ) :
    solveBinInterval c E s b j y = Function.invFun (binIntervalEval c E s b j) y := by
  unfold solveBinInterval; rfl

/-- Exact inverse property of `solveBinInterval` for any $y > 0$:
`binIntervalEval c E s b j (solveBinInterval c E s b j y) = y`. -/
theorem solveBinInterval_spec {n_spec n_bin : ℕ} {c : ℝ} (hc : 0 < c)
    {E : Fin (n_spec + 1) → ℝ} (hE : StrictMono E) (hE_pos : 0 < E 0)
    {s : Fin n_bin → ℝ → ℝ} (b : Fin n_bin) (j : Fin n_spec)
    (hs_nonneg : ∀ x ∈ spectralInterval E j, 0 ≤ s b x)
    (hs_int : IntegrableOn (s b) (spectralInterval E j))
    (hs_ne : (∫ x in spectralInterval E j, s b x) ≠ 0) {y : ℝ} (hy : 0 < y) :
    binIntervalEval c E s b j (solveBinInterval c E s b j y) = y := by
  rw [solveBinInterval_apply]
  exact Function.invFun_eq (existsUnique_integral_spectralInterval_mul_exp_eq
    hc hE hE_pos j hs_nonneg hs_int hs_ne hy).exists

/-- Uniqueness of `solveBinInterval`: whenever `binIntervalEval c E s b j t = y`,
`solveBinInterval c E s b j y = t`. -/
theorem solveBinInterval_eq_of_eval_eq {n_spec n_bin : ℕ} (c : ℝ)
    {E : Fin (n_spec + 1) → ℝ} (hE : Monotone E) (hE_pos : 0 < E 0)
    {s : Fin n_bin → ℝ → ℝ} (b : Fin n_bin) (j : Fin n_spec)
    (hs_nonneg : ∀ x ∈ spectralInterval E j, 0 ≤ s b x)
    (hs_int : IntegrableOn (s b) (spectralInterval E j))
    (hs_ne : (∫ x in spectralInterval E j, s b x) ≠ 0) {t y : ℝ}
    (ht : binIntervalEval c E s b j t = y) :
    solveBinInterval c E s b j y = t := by
  rw [solveBinInterval_apply]
  exact (strictAnti_binIntervalEval c hE hE_pos b j hs_nonneg hs_int hs_ne).injective
    ((Function.invFun_eq ⟨t, ht⟩).trans ht.symm)

end SingleIntervalSolver

/-! ### Backward Recursive Bin-Decomposition Algorithm -/

section RecursiveBinDecomposition

/-- Downward structural recursion stages for the recursive bin-decomposition solver, peeling from
the top spectral interval down to `k`. -/
def recursiveBinStep {n_spec n_bin : ℕ} (c : ℝ) (E : Fin (n_spec + 1) → ℝ)
    (s : Fin n_bin → ℝ → ℝ) (k : Fin n_spec) (bSel : Fin (n_spec - k.1) → Fin n_bin)
    (Y : Fin n_bin → ℝ) : ℕ → Fin (n_spec - k.1) → ℝ
  | 0, r => solveBinInterval c E s (bSel r) ⟨k.1 + r.1, by omega⟩ (Y (bSel r))
  | d + 1, r =>
      solveBinInterval c E s (bSel r) ⟨k.1 + r.1, by omega⟩
        (Y (bSel r) -
          ∑ l ∈ Finset.univ.filter (fun l : Fin (n_spec - k.1) ↦ r < l),
            binIntervalEval c E s (bSel r) ⟨k.1 + l.1, by omega⟩
              (recursiveBinStep c E s k bSel Y d l))

/-- Base stage `d = 0` of `recursiveBinStep`. -/
@[simp] lemma recursiveBinStep_zero {n_spec n_bin : ℕ} (c : ℝ) (E : Fin (n_spec + 1) → ℝ)
    (s : Fin n_bin → ℝ → ℝ) (k : Fin n_spec) (bSel : Fin (n_spec - k.1) → Fin n_bin)
    (Y : Fin n_bin → ℝ) (r : Fin (n_spec - k.1)) :
    recursiveBinStep c E s k bSel Y 0 r =
      solveBinInterval c E s (bSel r) ⟨k.1 + r.1, by omega⟩ (Y (bSel r)) := by
  unfold recursiveBinStep; rfl

/-- Inductive stage `d + 1` of `recursiveBinStep`. -/
@[simp] lemma recursiveBinStep_succ {n_spec n_bin : ℕ} (c : ℝ) (E : Fin (n_spec + 1) → ℝ)
    (s : Fin n_bin → ℝ → ℝ) (k : Fin n_spec) (bSel : Fin (n_spec - k.1) → Fin n_bin)
    (Y : Fin n_bin → ℝ) (d : ℕ) (r : Fin (n_spec - k.1)) :
    recursiveBinStep c E s k bSel Y (d + 1) r =
      solveBinInterval c E s (bSel r) ⟨k.1 + r.1, by omega⟩
        (Y (bSel r) -
          ∑ l ∈ Finset.univ.filter (fun l : Fin (n_spec - k.1) ↦ r < l),
            binIntervalEval c E s (bSel r) ⟨k.1 + l.1, by omega⟩
              (recursiveBinStep c E s k bSel Y d l)) := by
  conv_lhs => rw [recursiveBinStep]

/-- Function-level unfolding of `recursiveBinStep`. -/
lemma recursiveBinStep_def {n_spec n_bin : ℕ} (c : ℝ) (E : Fin (n_spec + 1) → ℝ)
    (s : Fin n_bin → ℝ → ℝ) (k : Fin n_spec) (bSel : Fin (n_spec - k.1) → Fin n_bin)
    (Y : Fin n_bin → ℝ) (d : ℕ) :
    recursiveBinStep c E s k bSel Y d =
      match d with
      | 0 => fun r ↦ solveBinInterval c E s (bSel r) ⟨k.1 + r.1, by omega⟩ (Y (bSel r))
      | d + 1 => fun r ↦
          solveBinInterval c E s (bSel r) ⟨k.1 + r.1, by omega⟩
            (Y (bSel r) -
              ∑ l ∈ Finset.univ.filter (fun l : Fin (n_spec - k.1) ↦ r < l),
                binIntervalEval c E s (bSel r) ⟨k.1 + l.1, by omega⟩
                  (recursiveBinStep c E s k bSel Y d l)) := by
  cases d <;> rfl

/-- Backward recursive bin-decomposition solver recovering $(v_k, \dots, v_{n_{\mathrm{spec}}-1})$
from bin measurements $Y \in \mathbb{R}^{n_{\mathrm{bin}}}$ and selector $b_{\mathrm{sel}}$. -/
def recursiveBinDecomp {n_spec n_bin : ℕ} (c : ℝ) (E : Fin (n_spec + 1) → ℝ)
    (s : Fin n_bin → ℝ → ℝ) (k : Fin n_spec) (bSel : Fin (n_spec - k.1) → Fin n_bin)
    (Y : Fin n_bin → ℝ) (r : Fin (n_spec - k.1)) : ℝ :=
  recursiveBinStep c E s k bSel Y (n_spec - k.1 - 1 - r.1) r

/-- Function-level unfolding of `recursiveBinDecomp`. -/
lemma recursiveBinDecomp_def {n_spec n_bin : ℕ} (c : ℝ) (E : Fin (n_spec + 1) → ℝ)
    (s : Fin n_bin → ℝ → ℝ) (k : Fin n_spec) (bSel : Fin (n_spec - k.1) → Fin n_bin)
    (Y : Fin n_bin → ℝ) :
    recursiveBinDecomp c E s k bSel Y =
      fun r ↦ recursiveBinStep c E s k bSel Y (n_spec - k.1 - 1 - r.1) r := by
  unfold recursiveBinDecomp; rfl

/-- Pointwise evaluation of `recursiveBinDecomp`. -/
@[simp] lemma recursiveBinDecomp_apply {n_spec n_bin : ℕ} (c : ℝ) (E : Fin (n_spec + 1) → ℝ)
    (s : Fin n_bin → ℝ → ℝ) (k : Fin n_spec) (bSel : Fin (n_spec - k.1) → Fin n_bin)
    (Y : Fin n_bin → ℝ) (r : Fin (n_spec - k.1)) :
    recursiveBinDecomp c E s k bSel Y r =
      recursiveBinStep c E s k bSel Y (n_spec - k.1 - 1 - r.1) r := by
  unfold recursiveBinDecomp; rfl

private lemma recursiveBinStep_eq_of_le {n_spec n_bin : ℕ} (c : ℝ) (E : Fin (n_spec + 1) → ℝ)
    (s : Fin n_bin → ℝ → ℝ) (k : Fin n_spec) (bSel : Fin (n_spec - k.1) → Fin n_bin)
    (Y : Fin n_bin → ℝ) :
    ∀ (d : ℕ) (r : Fin (n_spec - k.1)), n_spec - k.1 - 1 - r.1 ≤ d →
      recursiveBinStep c E s k bSel Y d r = recursiveBinDecomp c E s k bSel Y r
  | 0, r, hd => by rw [recursiveBinDecomp_apply, Nat.eq_zero_of_le_zero hd]
  | d + 1, r, hd => by
      by_cases htop : n_spec - k.1 - 1 - r.1 = 0
      · have hempty : (Finset.univ.filter fun l : Fin (n_spec - k.1) ↦ r < l) = ∅ := by
          ext l; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
            iff_false, not_lt]; exact Fin.le_def.mpr (by omega)
        rw [recursiveBinDecomp_apply, htop]; simp [hempty]
      · obtain ⟨d', hd'⟩ := Nat.exists_eq_succ_of_ne_zero htop
        rw [recursiveBinDecomp_apply, hd']; simp only [recursiveBinStep_succ]; congr 2
        refine Finset.sum_congr rfl fun l hl ↦ ?_
        have hlt : r.1 < l.1 := (Finset.mem_filter.mp hl).2
        rw [recursiveBinStep_eq_of_le c E s k bSel Y d l (by omega),
          recursiveBinStep_eq_of_le c E s k bSel Y d' l (by omega)]

/-- Recursive step equation satisfied by `recursiveBinDecomp` at every tail index `r`:
each entry solves the single-interval problem for `Y (bSel r)` minus the contributions of all
already-recovered higher indices `l > r`. -/
theorem recursiveBinDecomp_step_eq {n_spec n_bin : ℕ} (c : ℝ) (E : Fin (n_spec + 1) → ℝ)
    (s : Fin n_bin → ℝ → ℝ) (k : Fin n_spec) (bSel : Fin (n_spec - k.1) → Fin n_bin)
    (Y : Fin n_bin → ℝ) (r : Fin (n_spec - k.1)) :
    recursiveBinDecomp c E s k bSel Y r =
      solveBinInterval c E s (bSel r) ⟨k.1 + r.1, by omega⟩
        (Y (bSel r) -
          ∑ l ∈ Finset.univ.filter (fun l : Fin (n_spec - k.1) ↦ r < l),
            binIntervalEval c E s (bSel r) ⟨k.1 + l.1, by omega⟩
              (recursiveBinDecomp c E s k bSel Y l)) := by
  by_cases htop : n_spec - k.1 - 1 - r.1 = 0
  · have hempty : (Finset.univ.filter fun l : Fin (n_spec - k.1) ↦ r < l) = ∅ := by
      ext l; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
        iff_false, not_lt]; exact Fin.le_def.mpr (by omega)
    rw [recursiveBinDecomp_apply, htop]; simp [hempty]
  · obtain ⟨d, hd⟩ := Nat.exists_eq_succ_of_ne_zero htop
    rw [recursiveBinDecomp_apply, hd]; simp only [recursiveBinStep_succ]; congr 2
    refine Finset.sum_congr rfl fun l hl ↦ ?_
    have hlt : r.1 < l.1 := (Finset.mem_filter.mp hl).2
    rw [recursiveBinStep_eq_of_le c E s k bSel Y d l (by omega)]

/-- Exact recovery of the tail components $v_k, \dots, v_{n_{\mathrm{spec}}-1}$ by
`recursiveBinDecomp` when $Y = \Psi(v)$ and the selected bins satisfy the triangular tail
support condition $\int_{I_j} s_{b_{\mathrm{sel}}(r)}(x)\,dx \ne 0 \iff k + r \le j$. -/
theorem recursiveBinDecomp_eq_of_binReading_eq {n_spec n_bin : ℕ} (c : ℝ)
    {E : Fin (n_spec + 1) → ℝ} (hE : Monotone E) (hE_pos : 0 < E 0)
    {s : Fin n_bin → ℝ → ℝ}
    (hs_nonneg : ∀ b : Fin n_bin, ∀ j : Fin n_spec, ∀ x ∈ spectralInterval E j, 0 ≤ s b x)
    (hs_int : ∀ b : Fin n_bin, ∀ j : Fin n_spec, IntegrableOn (s b) (spectralInterval E j))
    (k : Fin n_spec) (bSel : Fin (n_spec - k.1) → Fin n_bin)
    (hbSel : ∀ r : Fin (n_spec - k.1), ∀ j : Fin n_spec,
      (∫ x in spectralInterval E j, s (bSel r) x) ≠ 0 ↔ k.1 + r.1 ≤ j.1)
    {v : Fin n_spec → ℝ} {Y : Fin n_bin → ℝ} (hY : Y = binReading c E s v)
    (r : Fin (n_spec - k.1)) :
    recursiveBinDecomp c E s k bSel Y r = v ⟨k.1 + r.1, by omega⟩ := by
  suffices hstrong : ∀ d : ℕ, ∀ r : Fin (n_spec - k.1),
      n_spec - k.1 - 1 - r.1 ≤ d →
        recursiveBinDecomp c E s k bSel Y r = v ⟨k.1 + r.1, by omega⟩ from
    hstrong (n_spec - k.1 - 1 - r.1) r le_rfl
  intro d; induction d with
  | zero =>
      intro r hd
      let jr : Fin n_spec := ⟨k.1 + r.1, by omega⟩
      have hbin : Y (bSel r) = binIntervalEval c E s (bSel r) jr (v jr) := by
        rw [hY, binReading_eq_sum_binIntervalEval]
        refine Finset.sum_eq_single jr (fun j _ hne ↦ ?_) (fun h ↦ absurd (Finset.mem_univ jr) h)
        have hval := Fin.val_ne_of_ne hne
        have hlt : j.1 < k.1 + r.1 := by dsimp only [jr] at hval; omega
        exact integral_spectralInterval_mul_eq_zero _ (hs_nonneg (bSel r) j) (hs_int (bSel r) j)
          (by by_contra hnz; exact not_le_of_gt hlt ((hbSel r j).mp hnz))
      have hempty : (Finset.univ.filter fun l : Fin (n_spec - k.1) ↦ r < l) = ∅ := by
        ext l; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
          iff_false, not_lt]; exact Fin.le_def.mpr (by omega)
      rw [recursiveBinDecomp_step_eq, hempty, Finset.sum_empty, sub_zero]
      exact solveBinInterval_eq_of_eval_eq c hE hE_pos (bSel r) jr
        (hs_nonneg (bSel r) jr) (hs_int (bSel r) jr) ((hbSel r jr).mpr le_rfl) hbin.symm
  | succ d ih =>
      intro r hd
      let jr : Fin n_spec := ⟨k.1 + r.1, by omega⟩
      let S_gt : Finset (Fin (n_spec - k.1)) :=
        Finset.univ.filter fun l : Fin (n_spec - k.1) ↦ r < l
      let shiftSpec : Fin (n_spec - k.1) → Fin n_spec := fun l ↦ ⟨k.1 + l.1, by omega⟩
      have hshift_inj : Function.Injective shiftSpec := fun a b h ↦
        Fin.ext (Nat.add_left_cancel (congrArg Fin.val h))
      have hih_sum :
          (∑ l ∈ S_gt,
            binIntervalEval c E s (bSel r) (shiftSpec l) (recursiveBinDecomp c E s k bSel Y l)) =
            ∑ l ∈ S_gt, binIntervalEval c E s (bSel r) (shiftSpec l) (v (shiftSpec l)) := by
        refine Finset.sum_congr rfl fun l hl ↦ ?_
        have hlt : r.1 < l.1 := (Finset.mem_filter.mp hl).2
        rw [ih l (by omega)]
      have himg := Finset.sum_image
        (f := fun j : Fin n_spec ↦ binIntervalEval c E s (bSel r) j (v j))
        (s := S_gt) fun x _ y _ h ↦ hshift_inj h
      have hbin : Y (bSel r) =
          binIntervalEval c E s (bSel r) jr (v jr) +
            ∑ l ∈ S_gt, binIntervalEval c E s (bSel r) (shiftSpec l) (v (shiftSpec l)) := by
        rw [hY, binReading_eq_sum_binIntervalEval, ← himg]
        let T : Finset (Fin n_spec) := insert jr (S_gt.image shiftSpec)
        have hT_eq : (∑ j ∈ T, binIntervalEval c E s (bSel r) j (v j)) =
            binIntervalEval c E s (bSel r) jr (v jr) +
              ∑ j ∈ S_gt.image shiftSpec, binIntervalEval c E s (bSel r) j (v j) := by
          refine Finset.sum_insert ?_
          simp only [Finset.mem_image, S_gt, Finset.mem_filter, Finset.mem_univ, true_and]
          rintro ⟨l, hl, heq⟩
          have hval := congrArg Fin.val heq
          dsimp only [shiftSpec, jr] at hval; have hlt : r.1 < l.1 := hl; omega
        rw [← hT_eq]
        refine (Finset.sum_subset (Finset.subset_univ T) fun j _ hjT ↦ ?_).symm
        have hlt : j.1 < k.1 + r.1 := by
          by_contra hge; push Not at hge
          by_cases heq : j.1 = k.1 + r.1
          · exact hjT (Finset.mem_insert.mpr (Or.inl (Fin.ext heq)))
          · let l : Fin (n_spec - k.1) := ⟨j.1 - k.1, by omega⟩
            refine hjT (Finset.mem_insert.mpr (Or.inr (Finset.mem_image.mpr ⟨l, ?_, ?_⟩)))
            · exact Finset.mem_filter.mpr ⟨Finset.mem_univ l, Fin.mk_lt_mk.mpr (by omega)⟩
            · exact Fin.ext (Nat.add_sub_of_le (le_trans (Nat.le_add_right _ _) hge))
        exact integral_spectralInterval_mul_eq_zero _ (hs_nonneg (bSel r) j) (hs_int (bSel r) j)
          (by by_contra hnz; exact not_le_of_gt hlt ((hbSel r j).mp hnz))
      have hres : Y (bSel r) -
          (∑ l ∈ S_gt,
            binIntervalEval c E s (bSel r) (shiftSpec l) (recursiveBinDecomp c E s k bSel Y l)) =
          binIntervalEval c E s (bSel r) jr (v jr) := by rw [hih_sum, hbin]; ring
      rw [recursiveBinDecomp_step_eq]
      change solveBinInterval c E s (bSel r) jr
        (Y (bSel r) - ∑ l ∈ S_gt,
          binIntervalEval c E s (bSel r) (shiftSpec l) (recursiveBinDecomp c E s k bSel Y l)) =
        v jr
      rw [hres]
      exact solveBinInterval_eq_of_eval_eq c hE hE_pos (bSel r) jr
        (hs_nonneg (bSel r) jr) (hs_int (bSel r) jr) ((hbSel r jr).mpr le_rfl) rfl

end RecursiveBinDecomposition

/-! ### Least-Squares Material-Energy Recovery and Three-Step Pipeline -/

section LeastSquaresRecovery

/-- When `LinearMap.ker M.mulVecLin = ⊥`, any Euclidean least-squares solution `x` to `M *ᵥ z`
satisfies `x.ofLp = z`. -/
theorem eq_of_isLeastSquaresSol_of_ker_eq_bot {r n_mat : ℕ}
    (M : Matrix (Fin r) (Fin n_mat) ℝ) (hM : LinearMap.ker M.mulVecLin = ⊥)
    (z : Fin n_mat → ℝ) (x : EuclideanSpace ℝ (Fin n_mat))
    (hx : M.IsLeastSquaresSol (WithLp.toLp 2 (M *ᵥ z)) x) :
    x.ofLp = z := by
  have hnorm : (Mᴴ * M) *ᵥ x.ofLp = Mᴴ *ᵥ (M *ᵥ z) :=
    (M.isLeastSquaresSol_iff_normal_mulVec).mp hx
  let d : Fin n_mat → ℝ := x.ofLp - z
  have hgram : (Mᵀ * M) *ᵥ d = 0 := by
    have h1 : (Mᴴ * M) *ᵥ d = 0 := by
      dsimp only [d]; rw [Matrix.mulVec_sub, hnorm, Matrix.mulVec_mulVec, sub_self]
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using h1
  have hdot : dotProduct d ((Mᵀ * M) *ᵥ d) = 0 := by rw [hgram, dotProduct_zero]
  rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose] at hdot
  have hMd : M *ᵥ d = 0 := by
    ext i
    exact mul_self_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg
      fun j _ ↦ mul_self_nonneg ((M *ᵥ d) j)).mp hdot i (Finset.mem_univ i))
  have hd_mem : d ∈ LinearMap.ker M.mulVecLin := by
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply]; exact hMd
  rw [hM, Submodule.mem_bot] at hd_mem; exact sub_eq_zero.mp hd_mem

/-- When `LinearMap.ker M.mulVecLin = ⊥`, left multiplication by the Moore-Penrose pseudoinverse
`M.pinv` recovers `z` from `M *ᵥ z`. -/
theorem pinv_mulVec_mulVec_eq_of_ker_eq_bot {r n_mat : ℕ}
    (M : Matrix (Fin r) (Fin n_mat) ℝ) (hM : LinearMap.ker M.mulVecLin = ⊥)
    (z : Fin n_mat → ℝ) :
    M.pinv *ᵥ (M *ᵥ z) = z := by
  simpa [Matrix.toEuclideanLin, Matrix.toLpLin_apply] using
    eq_of_isLeastSquaresSol_of_ker_eq_bot M hM z _
      (M.isLeastSquaresSol_pinv (WithLp.toLp 2 (M *ᵥ z)))

/-- End-to-end exact three-step recovery: composing `recursiveBinDecomp` with the Moore-Penrose
pseudoinverse `(reducedMatrix A k).pinv` recovers the planar Radon material sinograms
`fun m ↦ planarRadonTransform (f m) θ r` whenever
`LinearMap.ker (reducedMatrix A k).mulVecLin = ⊥`. -/
theorem threeStep_approach_one_exact_recovery {n_spec n_bin n_mat : ℕ} (c : ℝ)
    {E : Fin (n_spec + 1) → ℝ} (hE : Monotone E) (hE_pos : 0 < E 0)
    {s : Fin n_bin → ℝ → ℝ}
    (hs_nonneg : ∀ b : Fin n_bin, ∀ j : Fin n_spec, ∀ x ∈ spectralInterval E j, 0 ≤ s b x)
    (hs_int : ∀ b : Fin n_bin, ∀ j : Fin n_spec, IntegrableOn (s b) (spectralInterval E j))
    (k : Fin n_spec) (bSel : Fin (n_spec - k.1) → Fin n_bin)
    (hbSel : ∀ r : Fin (n_spec - k.1), ∀ j : Fin n_spec,
      (∫ x in spectralInterval E j, s (bSel r) x) ≠ 0 ↔ k.1 + r.1 ≤ j.1)
    {A : Matrix (Fin n_spec) (Fin n_mat) ℝ}
    (hAk : LinearMap.ker (reducedMatrix A k).mulVecLin = ⊥)
    (f : Fin n_mat → ℝ × ℝ → ℝ) (θ r : ℝ) {Y : Fin n_bin → ℝ}
    (hY : Y = binReading c E s (A *ᵥ fun m ↦ planarRadonTransform (f m) θ r)) :
    (reducedMatrix A k).pinv *ᵥ recursiveBinDecomp c E s k bSel Y =
      fun m ↦ planarRadonTransform (f m) θ r := by
  have hrec : recursiveBinDecomp c E s k bSel Y =
      reducedMatrix A k *ᵥ fun m ↦ planarRadonTransform (f m) θ r := by
    ext j
    rw [recursiveBinDecomp_eq_of_binReading_eq c hE hE_pos hs_nonneg hs_int k bSel hbSel hY j,
      reducedMatrix_mulVec_apply]
  rw [hrec]; exact pinv_mulVec_mulVec_eq_of_ker_eq_bot (reducedMatrix A k) hAk _

/-- Necessity of trivial kernel for unique material-energy decomposition: when
`LinearMap.ker M.mulVecLin ≠ ⊥`, every right-hand side `M *ᵥ z` admits a second distinct
material vector `z'` with `M *ᵥ z' = M *ᵥ z`. -/
theorem non_unique_mulVec_of_ker_ne_bot {r n_mat : ℕ}
    (M : Matrix (Fin r) (Fin n_mat) ℝ) (hM : LinearMap.ker M.mulVecLin ≠ ⊥)
    (z : Fin n_mat → ℝ) :
    ∃ z' : Fin n_mat → ℝ, z' ≠ z ∧ M *ᵥ z' = M *ᵥ z := by
  obtain ⟨w, hw_mem, hw_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hM
  rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hw_mem
  refine ⟨z + w, fun h ↦ hw_ne (add_left_cancel (h.trans (add_zero z).symm)), ?_⟩
  rw [Matrix.mulVec_add, hw_mem, add_zero]

end LeastSquaresRecovery

/-! ### Calibration Matrix Formula -/

section CalibrationFormula

/-- Calibration identity: under the ideal-bin hypotheses and vanishing sub-edge
integral $\int_0^{E_0} s_b(x)\,dx = 0$, applying the inverse bin-reading diffeomorphism
$\Psi^{-1}$ to the calibration measurement $\Phi(e_m)$ recovers column $m$ of $A$. -/
theorem calibrationMatrix_eq_of_ideal {n n_mat : ℕ} {c : ℝ} (hc : 0 < c)
    {E : Fin (n + 1) → ℝ} (hE : StrictMono E) (hE_pos : 0 < E 0) {s : Fin n → ℝ → ℝ}
    (hs_nonneg : ∀ b i : Fin n, ∀ x ∈ spectralInterval E i, 0 ≤ s b x)
    (hs_full_int : ∀ b : Fin n, IntegrableOn (s b) (Set.Ico 0 (E (Fin.last n))))
    (hs_diag : ∀ b i : Fin n, (∫ x in spectralInterval E i, s b x) ≠ 0 ↔ b = i)
    (hsub : ∀ b : Fin n, (∫ x in Set.Ico 0 (E 0), s b x) = 0)
    (A : Matrix (Fin n) (Fin n_mat) ℝ) (m : Fin n_mat) (i : Fin n) :
    have hs_int : ∀ b j : Fin n, IntegrableOn (s b) (spectralInterval E j) := fun b j ↦ by
      rw [spectralInterval_def]
      exact (hs_full_int b).mono_set
        (Set.Ico_subset_Ico (hE_pos.le.trans (hE.monotone (Fin.zero_le _)))
          (hE.monotone (Fin.le_last _)))
    have hy_mem :
        binSinogram (E (Fin.last n)) s (piecewiseAttenuation c E A) (Pi.single m 1) ∈
          positiveOrthant n := by
      rw [mem_positiveOrthant]; intro b
      rw [binSinogram_piecewiseAttenuation_eq_binReading c hE hE_pos s A (Pi.single m 1) b
        (hs_full_int b) (hsub b)]
      exact binReading_pos_of_diag c hE hE_pos (A *ᵥ Pi.single m 1) b hs_nonneg hs_int hs_diag
    ((binReadingDiffeomorph hc hE hE_pos hs_nonneg hs_int hs_diag).symm
      ⟨binSinogram (E (Fin.last n)) s (piecewiseAttenuation c E A) (Pi.single m 1), hy_mem⟩) i =
      A i m := by
  intro hs_int hy_mem
  let diffeo := binReadingDiffeomorph hc hE hE_pos hs_nonneg hs_int hs_diag
  have hval : diffeo (A *ᵥ Pi.single m 1) =
      ⟨binSinogram (E (Fin.last n)) s (piecewiseAttenuation c E A) (Pi.single m 1), hy_mem⟩ := by
    apply Subtype.ext; ext b
    change (diffeo (A *ᵥ Pi.single m 1) : Fin n → ℝ) b =
      binSinogram (E (Fin.last n)) s (piecewiseAttenuation c E A) (Pi.single m 1) b
    rw [coe_binReadingDiffeomorph_apply,
      binSinogram_piecewiseAttenuation_eq_binReading c hE hE_pos s A (Pi.single m 1) b
        (hs_full_int b) (hsub b)]
  have hinv : diffeo.symm
      ⟨binSinogram (E (Fin.last n)) s (piecewiseAttenuation c E A) (Pi.single m 1), hy_mem⟩ =
      A *ᵥ Pi.single m 1 := by rw [← hval]; exact diffeo.symm_apply_apply _
  rw [hinv]; simp only [Matrix.mulVec, dotProduct]
  rw [Finset.sum_eq_single m (fun m' _ hm' ↦ by rw [Pi.single_eq_of_ne hm', mul_zero])
    (fun hm ↦ absurd (Finset.mem_univ m) hm)]; simp

end CalibrationFormula

/-! ### Concrete Iodine-Gadolinium Verification and Joint Non-Vacuity Witness -/

section ConcreteVerification

/-- Spectral energy grid $[10, 34, 51, 150]$ keV for the two-material iodine-gadolinium
decomposition model. -/
def iodGadGrid : Fin 4 → ℝ | 0 => 10 | 1 => 34 | 2 => 51 | 3 => 150

/-- Function-level unfolding of `iodGadGrid`. -/
lemma iodGadGrid_def :
    iodGadGrid = fun i : Fin 4 ↦ match i with | 0 => (10 : ℝ) | 1 => 34 | 2 => 51 | 3 => 150 := by
  ext i; fin_cases i <;> rfl

/-- Pointwise evaluation of `iodGadGrid`. -/
@[simp] lemma iodGadGrid_apply (i : Fin 4) :
    iodGadGrid i = match i with | 0 => (10 : ℝ) | 1 => 34 | 2 => 51 | 3 => 150 := by
  fin_cases i <;> rfl

/-- Strict monotonicity of `iodGadGrid`. -/
theorem strictMono_iodGadGrid : StrictMono iodGadGrid := by
  intro i j hij; fin_cases i <;> fin_cases j <;> simp at hij <;> norm_num [iodGadGrid]

/-- Positivity of the initial threshold `iodGadGrid 0`. -/
theorem iodGadGrid_zero_pos : 0 < iodGadGrid 0 := by simp [iodGadGrid]

/-- The $3 \times 2$ iodine-gadolinium material-energy matrix $A$. -/
def iodGadMatrix : Matrix (Fin 3) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => (8469 / 10000 : ℝ) * (10 : ℝ) ^ (5 : ℕ)
    | 0, 1 => (3193 / 10000 : ℝ) * (10 : ℝ) ^ (5 : ℕ)
    | 1, 0 => (8469 / 10000 : ℝ) * (10 : ℝ) ^ (5 : ℕ)
    | 1, 1 => (15903 / 10000 : ℝ) * (10 : ℝ) ^ (5 : ℕ)
    | 2, 0 => (38967 / 10000 : ℝ) * (10 : ℝ) ^ (5 : ℕ)
    | 2, 1 => (15903 / 10000 : ℝ) * (10 : ℝ) ^ (5 : ℕ)

/-- Function-level unfolding of `iodGadMatrix`. -/
lemma iodGadMatrix_def :
    iodGadMatrix = Matrix.of fun i j ↦ match i, j with
      | 0, 0 => (8469 / 10000 : ℝ) * (10 : ℝ) ^ (5 : ℕ)
      | 0, 1 => (3193 / 10000 : ℝ) * (10 : ℝ) ^ (5 : ℕ)
      | 1, 0 => (8469 / 10000 : ℝ) * (10 : ℝ) ^ (5 : ℕ)
      | 1, 1 => (15903 / 10000 : ℝ) * (10 : ℝ) ^ (5 : ℕ)
      | 2, 0 => (38967 / 10000 : ℝ) * (10 : ℝ) ^ (5 : ℕ)
      | 2, 1 => (15903 / 10000 : ℝ) * (10 : ℝ) ^ (5 : ℕ) := by unfold iodGadMatrix; rfl

/-- Pointwise evaluation of `iodGadMatrix`. -/
@[simp] lemma iodGadMatrix_apply (i : Fin 3) (j : Fin 2) :
    iodGadMatrix i j = match i, j with
      | 0, 0 => (8469 / 10000 : ℝ) * (10 : ℝ) ^ (5 : ℕ)
      | 0, 1 => (3193 / 10000 : ℝ) * (10 : ℝ) ^ (5 : ℕ)
      | 1, 0 => (8469 / 10000 : ℝ) * (10 : ℝ) ^ (5 : ℕ)
      | 1, 1 => (15903 / 10000 : ℝ) * (10 : ℝ) ^ (5 : ℕ)
      | 2, 0 => (38967 / 10000 : ℝ) * (10 : ℝ) ^ (5 : ℕ)
      | 2, 1 => (15903 / 10000 : ℝ) * (10 : ℝ) ^ (5 : ℕ) := by unfold iodGadMatrix; rfl

/-- Nonvanishing determinant of the $2 \times 2$ reduced iodine-gadolinium matrix $A^{(1)}$. -/
theorem det_reducedMatrix_iodGadMatrix_ne_zero :
    (reducedMatrix iodGadMatrix (1 : Fin 3)).det ≠ 0 := by
  rw [Matrix.det_fin_two]; simp only [reducedMatrix_apply, iodGadMatrix_apply]; norm_num

/-- Trivial kernel of the $2 \times 2$ reduced iodine-gadolinium matrix $A^{(1)}$. -/
theorem ker_reducedMatrix_iodGadMatrix_eq_bot :
    LinearMap.ker (reducedMatrix iodGadMatrix (1 : Fin 3)).mulVecLin = ⊥ := by
  let M : Matrix (Fin 2) (Fin 2) ℝ := reducedMatrix iodGadMatrix (1 : Fin 3)
  have hunit : IsUnit M := (Matrix.isUnit_iff_isUnit_det M).mpr
    (isUnit_iff_ne_zero.mpr det_reducedMatrix_iodGadMatrix_ne_zero)
  rw [LinearMap.ker_eq_bot']; intro z hz; rw [Matrix.mulVecLin_apply] at hz
  exact Matrix.mulVec_injective_of_isUnit hunit (hz.trans (Matrix.mulVec_zero M).symm)

/-- Detector sensitivity functions for the two-bin iodine-gadolinium setup: bin `0` covers
$[34, 61)$ keV (overlapping $I_1 = [34, 51)$ and $I_2 = [51, 150)$) and bin `1` covers
$[62, 71)$ keV (supported inside $I_2 = [51, 150)$). -/
def iodGadSens : Fin 2 → ℝ → ℝ
  | 0 => (Set.Ico (34 : ℝ) 61).indicator (fun _ ↦ (1 : ℝ))
  | 1 => (Set.Ico (62 : ℝ) 71).indicator (fun _ ↦ (1 : ℝ))

/-- Function-level unfolding of `iodGadSens`. -/
lemma iodGadSens_def :
    iodGadSens = fun b ↦ match b with
      | 0 => (Set.Ico (34 : ℝ) 61).indicator (fun _ ↦ (1 : ℝ))
      | 1 => (Set.Ico (62 : ℝ) 71).indicator (fun _ ↦ (1 : ℝ)) := by ext b; fin_cases b <;> rfl

/-- Pointwise evaluation of `iodGadSens`. -/
@[simp] lemma iodGadSens_apply (b : Fin 2) (x : ℝ) :
    iodGadSens b x = match b with
      | 0 => (Set.Ico (34 : ℝ) 61).indicator (fun _ ↦ (1 : ℝ)) x
      | 1 => (Set.Ico (62 : ℝ) 71).indicator (fun _ ↦ (1 : ℝ)) x := by fin_cases b <;> rfl

private lemma integrableOn_indicator_one_Ico (s : Set ℝ) (c d : ℝ) :
    IntegrableOn ((Set.Ico c d).indicator (fun _ ↦ (1 : ℝ))) s :=
  ((integrableOn_const (hs := measure_Ico_lt_top.ne)
    (hC := ENNReal.coe_ne_top)).integrable_indicator measurableSet_Ico).integrableOn

private lemma setIntegral_const_one_Ico_eq (a b : ℝ) (hab : a ≤ b) :
    (∫ _ in Set.Ico a b, (1 : ℝ)) = b - a := by simp [hab]

private lemma setIntegral_indicator_Ico_eq (a b c d : ℝ) :
    (∫ x in Set.Ico a b, (Set.Ico c d).indicator (fun _ ↦ (1 : ℝ)) x) =
      if max a c < min b d then min b d - max a c else 0 := by
  rw [setIntegral_indicator measurableSet_Ico, Set.Ico_inter_Ico]
  split_ifs with h
  · exact setIntegral_const_one_Ico_eq _ _ h.le
  · rw [Set.Ico_eq_empty h, setIntegral_empty]

private lemma spectralInterval_eq_Ico {n_spec : ℕ} (E : Fin (n_spec + 1) → ℝ) (i : Fin n_spec) :
    spectralInterval E i = Set.Ico (E i.castSucc) (E i.succ) := by rw [spectralInterval_def]

/-- Injectivity of the full MSCT bin-sinogram map `binSinogram` on the concrete two-material
iodine-gadolinium system with $c = 2.6$ and $k = 1$. -/
theorem iodGad_binSinogram_injective :
    Function.Injective
      (binSinogram (iodGadGrid (Fin.last 3)) iodGadSens
        (piecewiseAttenuation (2.6 : ℝ) iodGadGrid iodGadMatrix)) := by
  refine theo_bin_sinogram_decomposition_non_ideal
    strictMono_iodGadGrid iodGadGrid_zero_pos ?_ ?_ (1 : Fin 3) ?_
    ker_reducedMatrix_iodGadMatrix_eq_bot
  · intro b _ x _; fin_cases b <;> simp only [iodGadSens_apply] <;>
      exact Set.indicator_nonneg (fun _ _ ↦ zero_le_one) x
  · intro b; fin_cases b <;> simp only [iodGadSens_def] <;>
      exact integrableOn_indicator_one_Ico _ _ _
  · intro i hi
    have hj2 : ((⟨2, by decide⟩ : Fin 3)) = 2 := rfl
    fin_cases i
    · exact absurd hi (by decide)
    · refine ⟨0, fun j ↦ ?_⟩
      have hs0 : iodGadSens 0 = (Set.Ico (34 : ℝ) 61).indicator (fun _ ↦ (1 : ℝ)) := rfl
      fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, hj2] <;>
        rw [spectralInterval_eq_Ico, hs0] <;>
        simp only [Fin.castSucc_zero, Fin.succ_zero_eq_one, Fin.castSucc_one, Fin.succ_one_eq_two,
          show (2 : Fin 3).castSucc = 2 from rfl, show (2 : Fin 3).succ = 3 from rfl,
          iodGadGrid_apply, setIntegral_indicator_Ico_eq] <;> norm_num
    · refine ⟨1, fun j ↦ ?_⟩
      have hs1 : iodGadSens 1 = (Set.Ico (62 : ℝ) 71).indicator (fun _ ↦ (1 : ℝ)) := rfl
      fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, hj2] <;>
        rw [spectralInterval_eq_Ico, hs1] <;>
        simp only [Fin.castSucc_zero, Fin.succ_zero_eq_one, Fin.castSucc_one, Fin.succ_one_eq_two,
          show (2 : Fin 3).castSucc = 2 from rfl, show (2 : Fin 3).succ = 3 from rfl,
          iodGadGrid_apply, setIntegral_indicator_Ico_eq] <;> norm_num

/-- Joint intended-domain non-vacuity witness on $n = 2$: there exist $c > 0$, a strictly
increasing positive grid $E : \mathrm{Fin}\,3 \to \mathbb{R}$, an ideal diagonal sensitivity pair
$s_{\mathrm{ideal}}$ and a triangular sensitivity pair $s_{\mathrm{tri}}$, and a full-rank matrix
$A \in \mathbb{R}^{2 \times 2}$ simultaneously instantiating the ideal-bin $C^1$ diffeomorphism
theorem, triangular injectivity, non-surjectivity onto $\mathbb{R}_{>0}^2$, and full
bin-sinogram injectivity. -/
theorem idealBin_joint_nonvacuity_witness :
    ∃ (c : ℝ) (E : Fin 3 → ℝ) (sIdeal sTri : Fin 2 → ℝ → ℝ) (A : Matrix (Fin 2) (Fin 2) ℝ),
      0 < c ∧ StrictMono E ∧ 0 < E 0 ∧
      (∃ Φ : (Fin 2 → ℝ) ≃ₘ^(1 : ℕ∞ω)⟮𝓘(ℝ, Fin 2 → ℝ), 𝓘(ℝ, Fin 2 → ℝ)⟯ positiveOrthant 2,
        ∀ v, (Φ v : Fin 2 → ℝ) = binReading c E sIdeal v) ∧
      Function.Injective (binReading c E sTri) ∧
      (∃ yTilde : Fin 2 → ℝ, (∀ b : Fin 2, 0 < yTilde b) ∧
        yTilde ∉ Set.range (binReading c E sTri)) ∧
      Function.Injective
        (binSinogram (E (Fin.last 2)) sTri (piecewiseAttenuation c E A)) := by
  let c : ℝ := 3
  let E : Fin 3 → ℝ := fun i ↦ match i with | 0 => 10 | 1 => 34 | 2 => 150
  let sIdeal : Fin 2 → ℝ → ℝ := fun b ↦ match b with
    | 0 => (Set.Ico (10 : ℝ) 34).indicator (fun _ ↦ (1 : ℝ))
    | 1 => (Set.Ico (34 : ℝ) 150).indicator (fun _ ↦ (1 : ℝ))
  let sTri : Fin 2 → ℝ → ℝ := fun b ↦ match b with
    | 0 => (Set.Ico (10 : ℝ) 150).indicator (fun _ ↦ (1 : ℝ))
    | 1 => (Set.Ico (34 : ℝ) 150).indicator (fun _ ↦ (1 : ℝ))
  let A : Matrix (Fin 2) (Fin 2) ℝ := 1
  have hc : 0 < c := by dsimp [c]; norm_num
  have hE : StrictMono E := by
    intro i j hij; fin_cases i <;> fin_cases j <;> simp at hij <;> norm_num [E]
  have hE0 : 0 < E 0 := by dsimp [E]; norm_num
  have hsI_nonneg : ∀ b i : Fin 2, ∀ x ∈ spectralInterval E i, 0 ≤ sIdeal b x := fun b _ x _ ↦ by
    fin_cases b <;> dsimp [sIdeal] <;> exact Set.indicator_nonneg (fun _ _ ↦ zero_le_one) x
  have hsI_int : ∀ b i : Fin 2, IntegrableOn (sIdeal b) (spectralInterval E i) := fun b _ ↦ by
    fin_cases b <;> dsimp [sIdeal] <;> exact integrableOn_indicator_one_Ico _ _ _
  have hsT_nonneg : ∀ b i : Fin 2, ∀ x ∈ spectralInterval E i, 0 ≤ sTri b x := fun b _ x _ ↦ by
    fin_cases b <;> dsimp [sTri] <;> exact Set.indicator_nonneg (fun _ _ ↦ zero_le_one) x
  have hsT_full_int : ∀ b : Fin 2, IntegrableOn (sTri b) (Set.Ico 0 (E (Fin.last 2))) :=
    fun b ↦ by fin_cases b <;> dsimp [sTri] <;> exact integrableOn_indicator_one_Ico _ _ _
  have hsT_int : ∀ b i : Fin 2, IntegrableOn (sTri b) (spectralInterval E i) := fun b _ ↦ by
    fin_cases b <;> dsimp [sTri] <;> exact integrableOn_indicator_one_Ico _ _ _
  have hs_diag : ∀ b i : Fin 2, (∫ x in spectralInterval E i, sIdeal b x) ≠ 0 ↔ b = i := by
    intro b i; fin_cases b <;> fin_cases i <;> dsimp only [Fin.zero_eta, Fin.mk_one, sIdeal] <;>
      rw [spectralInterval_eq_Ico] <;>
      simp only [Fin.castSucc_zero, Fin.succ_zero_eq_one, Fin.castSucc_one, Fin.succ_one_eq_two,
        E, setIntegral_indicator_Ico_eq] <;> norm_num
  have hs_tri : ∀ b i : Fin 2, (∫ x in spectralInterval E i, sTri b x) ≠ 0 ↔ b ≤ i := by
    intro b i; fin_cases b <;> fin_cases i <;> dsimp only [Fin.zero_eta, Fin.mk_one, sTri] <;>
      rw [spectralInterval_eq_Ico] <;>
      simp only [Fin.castSucc_zero, Fin.succ_zero_eq_one, Fin.castSucc_one, Fin.succ_one_eq_two,
        E, setIntegral_indicator_Ico_eq] <;> norm_num
  have hA : LinearMap.ker A.mulVecLin = ⊥ := by
    rw [LinearMap.ker_eq_bot']; intro z hz; simpa [A, Matrix.mulVecLin_apply] using hz
  obtain ⟨yTilde, hy_pos, _, _, hy_not_range⟩ :=
    lem_surjectivity (le_rfl : 2 ≤ 2) hc hE hE0 hsT_nonneg hsT_int hs_tri zero_lt_one
  exact ⟨c, E, sIdeal, sTri, A, hc, hE, hE0,
    theo_diffeomorph_ideal hc hE hE0 hsI_nonneg hsI_int hs_diag,
    theo_uniqueness_ideal hE.monotone hE0 hsT_nonneg hsT_int hs_tri,
    ⟨yTilde, hy_pos, hy_not_range⟩,
    theo_bin_sinogram_decomposition_ideal hE hE0 hsT_nonneg hsT_full_int
      (fun i ↦ ⟨i, fun j ↦ hs_tri i j⟩) hA⟩

end ConcreteVerification

/-! ### Compiling Counterexamples Backing `README.md#formalization-notes` -/

section ErrataCounterexamples

/-- At $n = 1$, all standing hypotheses of the triangular surjectivity lemma hold ($c > 0$,
`StrictMono E`, $0 < E_0$, $s \ge 0$ integrable, and $\int_{I_i} s_b \ne 0 \iff b \le i$), yet
every positive vector $y \in \mathbb{R}_{>0}^1$ lies in $\mathrm{Im}(\Psi)$, refuting unguarded
non-surjectivity for $n = 1$. -/
theorem errata_lem_surjectivity_counterexample_n_eq_one :
    ∃ (c : ℝ) (E : Fin 2 → ℝ) (s : Fin 1 → ℝ → ℝ),
      0 < c ∧ StrictMono E ∧ 0 < E 0 ∧
      (∀ b i : Fin 1, ∀ x ∈ spectralInterval E i, 0 ≤ s b x) ∧
      (∀ b i : Fin 1, IntegrableOn (s b) (spectralInterval E i)) ∧
      (∀ b i : Fin 1, (∫ x in spectralInterval E i, s b x) ≠ 0 ↔ b ≤ i) ∧
      ∀ y : Fin 1 → ℝ, (∀ b : Fin 1, 0 < y b) → y ∈ Set.range (binReading c E s) := by
  let c : ℝ := 3
  let E : Fin 2 → ℝ := fun i ↦ match i with | 0 => 1 | 1 => 2
  let s : Fin 1 → ℝ → ℝ := fun _ ↦ (Set.Ico (1 : ℝ) 2).indicator (fun _ ↦ (1 : ℝ))
  have hc : 0 < c := by dsimp [c]; norm_num
  have hE : StrictMono E := by
    intro i j hij; fin_cases i <;> fin_cases j <;> simp at hij; norm_num [E]
  have hE0 : 0 < E 0 := by dsimp [E]; norm_num
  have hs_nonneg : ∀ b i : Fin 1, ∀ x ∈ spectralInterval E i, 0 ≤ s b x := fun _ _ x _ ↦
    Set.indicator_nonneg (fun _ _ ↦ zero_le_one) x
  have hs_int : ∀ b i : Fin 1, IntegrableOn (s b) (spectralInterval E i) := fun _ _ ↦
    integrableOn_indicator_one_Ico _ _ _
  have hs_tri : ∀ b i : Fin 1, (∫ x in spectralInterval E i, s b x) ≠ 0 ↔ b ≤ i := by
    intro b i; rw [Fin.eq_zero b, Fin.eq_zero i, spectralInterval_eq_Ico]
    simp only [Fin.castSucc_zero, Fin.succ_zero_eq_one, E, s, setIntegral_indicator_Ico_eq]
    norm_num
  refine ⟨c, E, s, hc, hE, hE0, hs_nonneg, hs_int, hs_tri, fun y hy ↦ ?_⟩
  exact binReading_surjective_of_n_eq_one hc hE hE0 (hs_nonneg 0 0) (hs_int 0 0)
    ((hs_tri 0 0).mpr le_rfl) (hy 0)

/-- When the sub-edge sensitivity integral $\int_0^{E_0} s_b(E)\,dE$ is nonzero (here
$s_0 = \mathbf{1}_{[0, 2)}$ on $E = (1, 2)$ with $A = (1)$ and $z = 0$), all standing ideal-bin
hypotheses hold yet $\Phi(z)_0 = 2 \ne 1 = \Psi(Az)_0$, refuting unconditional
$\Phi(z) = \Psi(Az)$ and unconditional calibration $A_{i,m} = (\Psi^{-1}(\Phi(e_m)))_i$. -/
theorem errata_subinterval_offset_counterexample :
    ∃ (c : ℝ) (E : Fin 2 → ℝ) (s : Fin 1 → ℝ → ℝ)
      (A : Matrix (Fin 1) (Fin 1) ℝ) (z : Fin 1 → ℝ),
      0 < c ∧ StrictMono E ∧ 0 < E 0 ∧
      (∀ b : Fin 1, ∀ x ∈ Set.Ico 0 (E (Fin.last 1)), 0 ≤ s b x) ∧
      (∀ b : Fin 1, IntegrableOn (s b) (Set.Ico 0 (E (Fin.last 1)))) ∧
      (∀ b i : Fin 1, (∫ x in spectralInterval E i, s b x) ≠ 0 ↔ b = i) ∧
      binSinogram (E (Fin.last 1)) s (piecewiseAttenuation c E A) z 0 = 2 ∧
      binReading c E s (A *ᵥ z) 0 = 1 ∧
      binSinogram (E (Fin.last 1)) s (piecewiseAttenuation c E A) z ≠
        binReading c E s (A *ᵥ z) := by
  let c : ℝ := 3
  let E : Fin 2 → ℝ := fun i ↦ match i with | 0 => 1 | 1 => 2
  let s : Fin 1 → ℝ → ℝ := fun _ ↦ (Set.Ico (0 : ℝ) 2).indicator (fun _ ↦ (1 : ℝ))
  let A : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ ↦ 1
  let z : Fin 1 → ℝ := 0
  have hc : 0 < c := by dsimp [c]; norm_num
  have hE : StrictMono E := by
    intro i j hij; fin_cases i <;> fin_cases j <;> simp at hij; norm_num [E]
  have hE0 : 0 < E 0 := by dsimp [E]; norm_num
  have hs_nonneg : ∀ b : Fin 1, ∀ x ∈ Set.Ico 0 (E (Fin.last 1)), 0 ≤ s b x := fun _ x _ ↦
    Set.indicator_nonneg (fun _ _ ↦ zero_le_one) x
  have hs_full_int : ∀ b : Fin 1, IntegrableOn (s b) (Set.Ico 0 (E (Fin.last 1))) := fun _ ↦
    integrableOn_indicator_one_Ico _ _ _
  have hs_diag : ∀ b i : Fin 1, (∫ x in spectralInterval E i, s b x) ≠ 0 ↔ b = i := by
    intro b i; rw [Fin.eq_zero b, Fin.eq_zero i, spectralInterval_eq_Ico]
    simp only [Fin.castSucc_zero, Fin.succ_zero_eq_one, E, s, setIntegral_indicator_Ico_eq]
    norm_num
  have hPhi : binSinogram (E (Fin.last 1)) s (piecewiseAttenuation c E A) z 0 = 2 := by
    rw [binSinogram_apply, show E (Fin.last 1) = 2 from rfl]
    have heq : (∫ x in Set.Ico (0 : ℝ) 2,
        s 0 x * Real.exp (-(∑ m : Fin 1, piecewiseAttenuation c E A m x * z m))) =
        ∫ _ in Set.Ico (0 : ℝ) 2, (1 : ℝ) :=
      setIntegral_congr_fun measurableSet_Ico fun x hx ↦ by
        change (Set.Ico (0 : ℝ) 2).indicator (fun _ ↦ (1 : ℝ)) x *
          Real.exp (-(∑ m : Fin 1, piecewiseAttenuation c E A m x * 0)) = 1
        rw [Set.indicator_of_mem hx]; simp
    rw [heq, setIntegral_const_one_Ico_eq 0 2 (by norm_num)]; norm_num
  have hPsi : binReading c E s (A *ᵥ z) 0 = 1 := by
    rw [binReading_apply, Finset.sum_eq_single 0]
    · rw [spectralInterval_eq_Ico, show E (0 : Fin 1).castSucc = 1 from rfl,
        show E (0 : Fin 1).succ = 2 from rfl]
      have heq : (∫ x in Set.Ico (1 : ℝ) 2, s 0 x * Real.exp (-x ^ (-c) * (A *ᵥ z) 0)) =
          ∫ _ in Set.Ico (1 : ℝ) 2, (1 : ℝ) :=
        setIntegral_congr_fun measurableSet_Ico fun x hx ↦ by
          have hx' : x ∈ Set.Ico (0 : ℝ) 2 := ⟨zero_le_one.trans hx.1, hx.2⟩
          rw [show (A *ᵥ z) 0 = 0 by simp [z]]
          change (Set.Ico (0 : ℝ) 2).indicator (fun _ ↦ (1 : ℝ)) x * Real.exp (-x ^ (-c) * 0) = 1
          rw [Set.indicator_of_mem hx']; simp
      rw [heq, setIntegral_const_one_Ico_eq 1 2 (by norm_num)]; norm_num
    · intro i _ hi; exact absurd (Fin.eq_zero i) hi
    · intro h; exact absurd (Finset.mem_univ 0) h
  refine ⟨c, E, s, A, z, hc, hE, hE0, hs_nonneg, hs_full_int, hs_diag, hPhi, hPsi, ?_⟩
  intro hEq; linarith [congrFun hEq 0]

/-- The shell-coefficient range formula for `materialEnergyMatrixOfShells` fails both on spectral
intervals lying below a material's lowest binding energy (where the matrix entry is $0$) and under
the physical shell ordering $E_m^{(M)} < E_m^{(L)} < E_m^{(K)}$ (where the first interval above
$E_m^{(M)}$ has entry $a_m^{(M)}$). -/
theorem errata_shell_coefficients_counterexample :
    (∃ (EK EL EM aK aL aM : Fin 2 → ℝ) (E : Fin 3 → ℝ),
      StrictMono E ∧ 0 < E 0 ∧ 0 < aK 1 ∧ 0 < aL 1 ∧ 0 < aM 1 ∧
      materialEnergyMatrixOfShells EK EL EM aK aL aM E 0 1 = 0 ∧
      materialEnergyMatrixOfShells EK EL EM aK aL aM E 0 1 ∉
        ({aK 1, aK 1 + aL 1, aK 1 + aL 1 + aM 1} : Set ℝ)) ∧
    (∃ (EK EL EM aK aL aM : Fin 1 → ℝ) (E : Fin 4 → ℝ),
      StrictMono E ∧ 0 < E 0 ∧ EM 0 < EL 0 ∧ EL 0 < EK 0 ∧
      0 < aK 0 ∧ 0 < aL 0 ∧ 0 < aM 0 ∧
      materialEnergyMatrixOfShells EK EL EM aK aL aM E 0 0 = aM 0 ∧
      materialEnergyMatrixOfShells EK EL EM aK aL aM E 0 0 ∉
        ({aK 0, aK 0 + aL 0, aK 0 + aL 0 + aM 0} : Set ℝ)) := by
  constructor
  · let EK : Fin 2 → ℝ := fun m ↦ match m with | 0 => 10 | 1 => 50
    let EL : Fin 2 → ℝ := fun m ↦ match m with | 0 => 15 | 1 => 60
    let EM : Fin 2 → ℝ := fun m ↦ match m with | 0 => 20 | 1 => 70
    let E : Fin 3 → ℝ := fun i ↦ match i with | 0 => 10 | 1 => 34 | 2 => 150
    have hE : StrictMono E := by
      intro i j hij; fin_cases i <;> fin_cases j <;> simp at hij <;> norm_num [E]
    have hval : materialEnergyMatrixOfShells EK EL EM (fun _ ↦ 4) (fun _ ↦ 2) (fun _ ↦ 1) E 0 1 =
        0 := by rw [materialEnergyMatrixOfShells_apply]; dsimp only [EK, EL, EM, E]; norm_num
    refine ⟨EK, EL, EM, fun _ ↦ 4, fun _ ↦ 2, fun _ ↦ 1, E, hE, by dsimp [E]; norm_num,
      by norm_num, by norm_num, by norm_num, hval, ?_⟩
    rw [hval]; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; norm_num
  · let E : Fin 4 → ℝ := fun i ↦ match i with | 0 => 10 | 1 => 34 | 2 => 60 | 3 => 150
    have hE : StrictMono E := by
      intro i j hij; fin_cases i <;> fin_cases j <;> simp at hij <;> norm_num [E]
    have hval : materialEnergyMatrixOfShells (fun _ : Fin 1 ↦ 60) (fun _ ↦ 34) (fun _ ↦ 10)
        (fun _ ↦ 4) (fun _ ↦ 2) (fun _ ↦ 1) E 0 0 = 1 := by
      rw [materialEnergyMatrixOfShells_apply]; dsimp only [E]; norm_num
    refine ⟨fun _ ↦ 60, fun _ ↦ 34, fun _ ↦ 10, fun _ ↦ 4, fun _ ↦ 2, fun _ ↦ 1, E, hE,
      by dsimp [E]; norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
      hval, ?_⟩
    rw [hval]; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; norm_num

end ErrataCounterexamples

end Papers.arxiv_2609_25926

end
