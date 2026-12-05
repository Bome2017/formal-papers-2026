module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ruihan Xu, Jiajin Li, Yiping Lu, "On the
   Width Scaling of Neural Optimizers Under Matrix Operator Norms I: Row/Column Normalization
   and Hyperparameter Transfer", arXiv:2603.09952 (v1), https://arxiv.org/abs/2603.09952.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.FirstOrder.BanachSmoothness
public import Papers.arxiv_2603_09952.RowColNorm
public import Papers.arxiv_2603_09952.WidthLipschitz
public import Papers.arxiv_2603_09952.WidthSmoothness

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Counterexamples and Boundary Repairs for Source Clarifications (`arXiv:2603.09952v1`)

Self-contained verification under standard Lean axioms of concrete counterexamples and boundary
repairs on the canonical operator-norm and neural-network carriers of `arXiv:2603.09952v1`,
satisfying all standing regularity, dimension-positivity, exponent, and norm-ball hypotheses:

- **Row/column steepest-descent sign and `q = 1` boundary** (`errata_colnorm_not_minimizer`,
  `errata_rownorm_not_minimizer`, `colMaxRow`, `abs_le_colMaxRow`, `colnormOneDir`,
  `colnormOneDir_apply`, `opNorm_one_one_colnormOneDir_le`, `colnormOneDir_steepest_descent`).
- **Necessity of centered activation `σ(0) = 0` or `|σ(0)|` dependence** (`σ_shift`,
  `σ_shift_apply`, `hasBoundedActivationDeriv_σ_shift`, `hasBoundedLossDeriv_sin`,
  `errata_uncentered_activation_not_uniformly_lipschitz`,
  `errata_uncentered_activation_not_uniformly_smooth`).
- **Necessity of `√d` input-dimension scaling under `‖x‖₂ ≤ C` with `‖W₁‖_{1 → (q, mean)}`**
  (`errata_l2_input_not_inputDim_free_lipschitz`, `errata_l2_input_not_inputDim_free_smooth`).
- **Mean operator-norm ordering and row/column exponent equality at `p = q = 2`**
  (`errata_meanOpNorm_one_top_not_le_two_two`, `errata_row_col_exponent_boundary_eq`).

## Source correspondence

- `\label{proposition:rowcolnorm}`, `\label{fact:mogascaling}`: `errata_colnorm_not_minimizer`,
  `errata_rownorm_not_minimizer`, `colnormOneDir`, `opNorm_one_one_colnormOneDir_le`,
  `colnormOneDir_steepest_descent`
- `\label{thm:width-lip}`, `\label{theorem:Lsmooth}`: `σ_shift`,
  `hasBoundedActivationDeriv_σ_shift`, `errata_uncentered_activation_not_uniformly_lipschitz`,
  `errata_uncentered_activation_not_uniformly_smooth`,
  `errata_l2_input_not_inputDim_free_lipschitz`, `errata_l2_input_not_inputDim_free_smooth`
- `\label{subsection:mogascaling}` (`template.tex:2841-2843`):
  `errata_meanOpNorm_one_top_not_le_two_two`
- `\label{subsection:tradeoff}` (`template.tex:3868-3870, 3913`):
  `errata_row_col_exponent_boundary_eq`
-/

public section

open Filter Finset Matrix Topology
open scoped ENNReal

namespace Papers.arxiv_2603_09952

section CalculusHelpers

private theorem le_of_hasDerivAt_zero_of_Ioc {g : ℝ → ℝ} {D₀ M : ℝ}
    (hg : HasDerivAt g D₀ 0) (hbound : ∀ t ∈ Set.Ioc (0 : ℝ) 1, g t - g 0 ≤ M * t) :
    D₀ ≤ M := by
  refine le_of_tendsto hg.tendsto_slope_zero_right ?_
  filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with t ht
  simp only [zero_add, smul_eq_mul]
  exact (inv_mul_le_iff₀ ht.1).mpr (by linarith [hbound t ht])

private theorem hasDerivAt_line_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (Θ₀ Δ : E) : HasDerivAt (fun t : ℝ ↦ Θ₀ + t • Δ) Δ 0 := by
  simpa using ((hasDerivAt_id (0 : ℝ)).smul_const Δ).const_add Θ₀

private theorem line_segment_mem_closedBall {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Θ₀ Δ : E} {C t : ℝ} (hball : ‖Θ₀‖ + ‖Δ‖ ≤ C) (hΔ : ‖Δ‖ = 1) (ht : t ∈ Set.Ioc (0 : ℝ) 1) :
    Θ₀ ∈ Metric.closedBall (0 : E) C ∧
      Θ₀ + t • Δ ∈ Metric.closedBall (0 : E) C ∧ ‖(Θ₀ + t • Δ) - Θ₀‖ = t := by
  refine ⟨?_, ?_, ?_⟩
  · rw [Metric.mem_closedBall, dist_zero_right]; linarith [norm_nonneg Δ]
  · rw [Metric.mem_closedBall, dist_zero_right]
    calc ‖Θ₀ + t • Δ‖ ≤ ‖Θ₀‖ + ‖t • Δ‖ := norm_add_le _ _
      _ = ‖Θ₀‖ + t * ‖Δ‖ := by rw [norm_smul, Real.norm_of_nonneg ht.1.le]
      _ ≤ ‖Θ₀‖ + 1 * ‖Δ‖ := by gcongr; exact ht.2
      _ ≤ C := by linarith
  · rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht.1.le, hΔ, mul_one]

private theorem exists_lipschitz_violation_of_fderiv_gt {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {f : E → ℝ} {Θ₀ Δ : E} {C M : ℝ}
    (hf : Differentiable ℝ f) (hball : ‖Θ₀‖ + ‖Δ‖ ≤ C) (hΔ : ‖Δ‖ = 1)
    (hgt : M < fderiv ℝ f Θ₀ Δ) :
    ∃ Θ₁ ∈ Metric.closedBall (0 : E) C, ∃ Θ₂ ∈ Metric.closedBall (0 : E) C,
      M * ‖Θ₁ - Θ₂‖ < |f Θ₁ - f Θ₂| := by
  by_contra! hlip
  have h0 : Θ₀ + (0 : ℝ) • Δ = Θ₀ := by simp
  have hf0 : HasFDerivAt f (fderiv ℝ f Θ₀) (Θ₀ + (0 : ℝ) • Δ) := by
    rw [h0]; exact (hf Θ₀).hasFDerivAt
  have hg := hf0.comp_hasDerivAt 0 (hasDerivAt_line_zero Θ₀ Δ)
  have hbound : ∀ t ∈ Set.Ioc (0 : ℝ) 1,
      (f ∘ fun s : ℝ ↦ Θ₀ + s • Δ) t - (f ∘ fun s : ℝ ↦ Θ₀ + s • Δ) 0 ≤ M * t := by
    intro t ht
    obtain ⟨hΘ₀_mem, ht_mem, hnorm⟩ := line_segment_mem_closedBall hball hΔ ht
    have hl := hlip (Θ₀ + t • Δ) ht_mem Θ₀ hΘ₀_mem
    dsimp only [Function.comp_apply]; rw [h0]; rw [hnorm] at hl
    exact (le_abs_self _).trans hl
  linarith [le_of_hasDerivAt_zero_of_Ioc hg hbound]

private theorem not_isLSmoothOn_of_fderiv2_gt {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {f : E → ℝ} {Θ₀ Δ : E} {C L' : ℝ}
    (hf : ContDiff ℝ 2 f) (hball : ‖Θ₀‖ + ‖Δ‖ ≤ C) (hΔ : ‖Δ‖ = 1)
    (hgt : L' < fderiv ℝ (fderiv ℝ f) Θ₀ Δ Δ) :
    ¬ Optimization.IsLSmoothOn (Metric.closedBall (0 : E) C) L' f := by
  intro hsmooth
  rw [Optimization.isLSmoothOn_iff] at hsmooth
  have hf' : Differentiable ℝ (fderiv ℝ f) :=
    ((contDiff_succ_iff_fderiv (n := 1)).mp hf).2.2.differentiable one_ne_zero
  let evalΔ : (E →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ Δ
  have h0 : Θ₀ + (0 : ℝ) • Δ = Θ₀ := by simp
  have hf2 : HasFDerivAt (⇑evalΔ ∘ fderiv ℝ f)
      (evalΔ.comp (fderiv ℝ (fderiv ℝ f) Θ₀)) (Θ₀ + (0 : ℝ) • Δ) := by
    rw [h0]; exact evalΔ.hasFDerivAt.comp Θ₀ (hf' Θ₀).hasFDerivAt
  have hg := hf2.comp_hasDerivAt 0 (hasDerivAt_line_zero Θ₀ Δ)
  have hbound : ∀ t ∈ Set.Ioc (0 : ℝ) 1,
      ((⇑evalΔ ∘ fderiv ℝ f) ∘ fun s : ℝ ↦ Θ₀ + s • Δ) t -
        ((⇑evalΔ ∘ fderiv ℝ f) ∘ fun s : ℝ ↦ Θ₀ + s • Δ) 0 ≤ L' * t := by
    intro t ht
    obtain ⟨hΘ₀_mem, ht_mem, hnorm⟩ := line_segment_mem_closedBall hball hΔ ht
    dsimp only [Function.comp_apply, evalΔ, ContinuousLinearMap.apply_apply]; rw [h0]
    calc (fderiv ℝ f (Θ₀ + t • Δ) - fderiv ℝ f Θ₀) Δ
        ≤ |(fderiv ℝ f (Θ₀ + t • Δ) - fderiv ℝ f Θ₀) Δ| := le_abs_self _
      _ = ‖(fderiv ℝ f (Θ₀ + t • Δ) - fderiv ℝ f Θ₀) Δ‖ := (Real.norm_eq_abs _).symm
      _ ≤ ‖fderiv ℝ f (Θ₀ + t • Δ) - fderiv ℝ f Θ₀‖ * ‖Δ‖ :=
          (fderiv ℝ f (Θ₀ + t • Δ) - fderiv ℝ f Θ₀).le_opNorm Δ
      _ ≤ L' * ‖(Θ₀ + t • Δ) - Θ₀‖ := by rw [hΔ, mul_one]; exact hsmooth _ ht_mem _ hΘ₀_mem
      _ = L' * t := by rw [hnorm]
  have hle := le_of_hasDerivAt_zero_of_Ioc hg hbound
  dsimp only [evalΔ, ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply] at hle
  linarith

end CalculusHelpers

section RowColNormErrata

/-- On `Matrix (Fin 2) (Fin 2) ℝ` with `G = 1` and `q = 2`, `-colnorm 2 1` lies in the unit
`1 → 2` operator-norm ball and achieves strictly smaller Frobenius inner product with `G = 1`
than `+colnorm 2 1`, confirming that steepest descent requires the leading minus sign. -/
theorem errata_colnorm_not_minimizer :
    opNorm 1 2 (-colnorm 2 (1 : Matrix (Fin 2) (Fin 2) ℝ)) ≤ 1 ∧
      frobInner (1 : Matrix (Fin 2) (Fin 2) ℝ) (-colnorm 2 1) <
        frobInner (1 : Matrix (Fin 2) (Fin 2) ℝ) (colnorm 2 1) := by
  let I₂ : Matrix (Fin 2) (Fin 2) ℝ := 1
  have h2 : ENNReal.ofReal (2 : ℝ) = (2 : ℝ≥0∞) := by norm_num
  have : Fact ((1 : ℝ≥0∞) ≤ ENNReal.ofReal (2 : ℝ)) := by rw [h2]; infer_instance
  have hop : opNorm 1 2 (-colnorm 2 I₂) ≤ 1 := by
    rw [opNorm_def, toLpCLM_neg, norm_neg, ← opNorm_def]
    simpa [h2] using opNorm_one_q_colnorm_le (q := 2) one_lt_two I₂
  have hpos : 0 < frobInner I₂ (colnorm 2 I₂) := by
    rw [frobInner_colnorm_eq one_lt_two I₂]
    have hdiv : (2 : ℝ) / (2 - 1) = 2 := by norm_num
    have : Fact ((1 : ℝ≥0∞) ≤ ENNReal.ofReal (2 / (2 - 1))) := by rw [hdiv, h2]; infer_instance
    have hne : WithLp.toLp (ENNReal.ofReal (2 / (2 - 1))) (fun r : Fin 2 ↦ I₂ r 0) ≠ 0 := by
      intro h0; have h00 : I₂ 0 0 = 0 := congrArg (fun v ↦ v.ofLp 0) h0; simp [I₂] at h00
    rw [Fin.sum_univ_two]
    linarith [norm_pos_iff.mpr hne,
      norm_nonneg (WithLp.toLp (ENNReal.ofReal (2 / (2 - 1))) (fun r : Fin 2 ↦ I₂ r 1))]
  exact ⟨hop, by rw [frobInner_neg_right]; linarith⟩

/-- On `Matrix (Fin 2) (Fin 2) ℝ` with `G = 1` and `p = 2`, `-rownorm 2 1` lies in the unit
`2 → ∞` operator-norm ball and achieves strictly smaller Frobenius inner product with `G = 1`
than `+rownorm 2 1`, confirming that steepest descent requires the leading minus sign. -/
theorem errata_rownorm_not_minimizer :
    opNorm 2 ⊤ (-rownorm 2 (1 : Matrix (Fin 2) (Fin 2) ℝ)) ≤ 1 ∧
      frobInner (1 : Matrix (Fin 2) (Fin 2) ℝ) (-rownorm 2 1) <
        frobInner (1 : Matrix (Fin 2) (Fin 2) ℝ) (rownorm 2 1) := by
  let I₂ : Matrix (Fin 2) (Fin 2) ℝ := 1
  have h2 : ENNReal.ofReal (2 : ℝ) = (2 : ℝ≥0∞) := by norm_num
  have : Fact ((1 : ℝ≥0∞) ≤ ENNReal.ofReal (2 : ℝ)) := by rw [h2]; infer_instance
  have hop : opNorm 2 ⊤ (-rownorm 2 I₂) ≤ 1 := by
    rw [opNorm_def, toLpCLM_neg, norm_neg, ← opNorm_def]
    simpa [h2] using opNorm_p_top_rownorm_le (p := 2) one_le_two I₂
  have hpos : 0 < frobInner I₂ (rownorm 2 I₂) := by
    rw [frobInner_rownorm_eq one_le_two I₂]
    have hne : WithLp.toLp (ENNReal.ofReal 2) (I₂ 0) ≠ 0 := by
      intro h0; have h00 : I₂ 0 0 = 0 := congrArg (fun v ↦ v.ofLp 0) h0; simp [I₂] at h00
    rw [Fin.sum_univ_two]
    linarith [norm_pos_iff.mpr hne, norm_nonneg (WithLp.toLp (ENNReal.ofReal 2) (I₂ 1))]
  exact ⟨hop, by rw [frobInner_neg_right]; linarith⟩

/-- Row index achieving the maximum absolute entry `max_r |G r c|` in column `c : Fin n`. -/
noncomputable def colMaxRow {m n : ℕ} [NeZero m] (G : Matrix (Fin m) (Fin n) ℝ) (c : Fin n) :
    Fin m :=
  (Finset.exists_mem_eq_sup' (Finset.univ_nonempty (α := Fin m)) (fun r : Fin m ↦ |G r c|)).choose

/-- Every entry in column `c` has absolute value bounded by `|G (colMaxRow G c) c|`. -/
theorem abs_le_colMaxRow {m n : ℕ} [NeZero m] (G : Matrix (Fin m) (Fin n) ℝ)
    (r : Fin m) (c : Fin n) : |G r c| ≤ |G (colMaxRow G c) c| := by
  dsimp only [colMaxRow]
  rw [← (Finset.exists_mem_eq_sup' (Finset.univ_nonempty (α := Fin m))
    (fun i : Fin m ↦ |G i c|)).choose_spec.2]
  exact Finset.le_sup' (fun i : Fin m ↦ |G i c|) (Finset.mem_univ r)

/-- Exact column-wise one-hot steepest-descent direction under `‖·‖_{1 → 1}` (`q = 1`, dual
exponent `q* = ∞`), placing `-Real.sign (G (colMaxRow G c) c)` at `colMaxRow G c`. -/
noncomputable def colnormOneDir {m n : ℕ} [NeZero m] (G : Matrix (Fin m) (Fin n) ℝ) :
    Matrix (Fin m) (Fin n) ℝ :=
  Matrix.of fun r c ↦ if r = colMaxRow G c then -Real.sign (G r c) else 0

/-- Entrywise evaluation of `colnormOneDir`. -/
@[simp]
theorem colnormOneDir_apply {m n : ℕ} [NeZero m] (G : Matrix (Fin m) (Fin n) ℝ)
    (r : Fin m) (c : Fin n) :
    colnormOneDir G r c = if r = colMaxRow G c then -Real.sign (G r c) else 0 := by rfl

private theorem errata_mul_sign_self (x : ℝ) : x * Real.sign x = |x| := by
  rcases lt_trichotomy x 0 with hneg | rfl | hpos
  · simp [Real.sign_of_neg hneg, abs_of_neg hneg]
  · simp
  · simp [Real.sign_of_pos hpos, abs_of_pos hpos]

private theorem errata_abs_sign_le_one (x : ℝ) : |Real.sign x| ≤ 1 := by
  rcases lt_trichotomy x 0 with hneg | rfl | hpos
  · simp [Real.sign_of_neg hneg]
  · simp
  · simp [Real.sign_of_pos hpos]

/-- The column-wise one-hot direction `colnormOneDir G` satisfies `opNorm 1 1 ≤ 1`. -/
theorem opNorm_one_one_colnormOneDir_le {m n : ℕ} [NeZero m] (G : Matrix (Fin m) (Fin n) ℝ) :
    opNorm 1 1 (colnormOneDir G) ≤ 1 := by
  rw [opNorm_one_q_le_iff 1 (colnormOneDir G) zero_le_one]
  intro c
  rw [PiLp.norm_eq_sum (by norm_num : (0 : ℝ) < (1 : ℝ≥0∞).toReal)]
  simp only [ENNReal.toReal_one, Real.rpow_one, div_one, Real.norm_eq_abs]
  rw [Finset.sum_eq_single (colMaxRow G c)]
  · simp only [colnormOneDir_apply, ↓reduceIte, abs_neg]; exact errata_abs_sign_le_one _
  · intro r _ hr; simp [colnormOneDir_apply, hr]
  · simp

private theorem errata_frobInner_comm_sum {m n : ℕ} (A B : Matrix (Fin m) (Fin n) ℝ) :
    frobInner A B = ∑ j, ∑ i, A i j * B i j := by
  rw [Matrix.frobInner_eq_sum]
  exact Finset.sum_comm

/-- Steepest-descent optimality of `colnormOneDir G` over the unit `1 → 1` operator-norm ball. -/
theorem colnormOneDir_steepest_descent {m n : ℕ} [NeZero m]
    (G D : Matrix (Fin m) (Fin n) ℝ) (hD : opNorm 1 1 D ≤ 1) :
    frobInner G (colnormOneDir G) ≤ frobInner G D := by
  have hcols := (opNorm_one_q_le_iff 1 D zero_le_one).mp hD
  rw [errata_frobInner_comm_sum, errata_frobInner_comm_sum]
  refine Finset.sum_le_sum fun c _ ↦ ?_
  have hlhs : (∑ r : Fin m, G r c * colnormOneDir G r c) = -|G (colMaxRow G c) c| := by
    rw [Finset.sum_eq_single (colMaxRow G c)]
    · simp only [colnormOneDir_apply, ↓reduceIte, mul_neg, errata_mul_sign_self]
    · intro r _ hr; simp [colnormOneDir_apply, hr]
    · simp
  have hcol1 : (∑ r : Fin m, |D r c|) ≤ 1 := by
    have hc := hcols c
    rw [PiLp.norm_eq_sum (by norm_num : (0 : ℝ) < (1 : ℝ≥0∞).toReal)] at hc
    simpa using hc
  rw [hlhs]
  refine neg_le_of_abs_le ?_
  calc |∑ r : Fin m, G r c * D r c|
      ≤ ∑ r : Fin m, |G r c| * |D r c| := by
        simpa [abs_mul] using Finset.abs_sum_le_sum_abs (fun r ↦ G r c * D r c) Finset.univ
    _ ≤ ∑ r : Fin m, |G (colMaxRow G c) c| * |D r c| :=
        Finset.sum_le_sum fun r _ ↦
          mul_le_mul_of_nonneg_right (abs_le_colMaxRow G r c) (abs_nonneg _)
    _ = |G (colMaxRow G c) c| * ∑ r : Fin m, |D r c| := (Finset.mul_sum _ _ _).symm
    _ ≤ |G (colMaxRow G c) c| := by
        simpa using mul_le_mul_of_nonneg_left hcol1 (abs_nonneg (G (colMaxRow G c) c))

end RowColNormErrata

section UncenteredActivationAndInputDimErrata

/-- Vertically shifted sine activation `σ_shift k z = sin z + 2 π k` with `|σ'|, |σ''| ≤ 1`. -/
noncomputable def σ_shift (k : ℕ) (z : ℝ) : ℝ :=
  Real.sin z + 2 * Real.pi * k

/-- Pointwise evaluation of `σ_shift`. -/
@[simp]
theorem σ_shift_apply (k : ℕ) (z : ℝ) : σ_shift k z = Real.sin z + 2 * Real.pi * k := by rfl

private theorem contDiff_σ_shift (k : ℕ) : ContDiff ℝ 2 (σ_shift k) := by
  have hfun : σ_shift k = fun y : ℝ ↦ Real.sin y + 2 * Real.pi * k := by ext y; simp
  exact hfun ▸ Real.contDiff_sin.add contDiff_const

private theorem deriv_σ_shift (k : ℕ) : deriv (σ_shift k) = Real.cos := by
  have hfun : σ_shift k = fun y : ℝ ↦ Real.sin y + 2 * Real.pi * k := by ext y; simp
  rw [hfun]; ext z
  exact ((Real.hasDerivAt_sin z).add (hasDerivAt_const z (2 * Real.pi * (k : ℝ)))).deriv.trans
    (by ring)

/-- Every shifted activation `σ_shift k` satisfies `HasBoundedActivationDeriv (σ_shift k) 1 1`. -/
theorem hasBoundedActivationDeriv_σ_shift (k : ℕ) :
    HasBoundedActivationDeriv (σ_shift k) 1 1 := by
  rw [hasBoundedActivationDeriv_iff]
  refine ⟨contDiff_σ_shift k, zero_lt_one, zero_lt_one,
    fun z ↦ by rw [deriv_σ_shift]; exact Real.abs_cos_le_one z,
    fun z ↦ by rw [deriv_σ_shift, Real.deriv_cos, abs_neg]; exact Real.abs_sin_le_one z⟩

/-- `Real.sin` satisfies the scalar-loss regularity `HasBoundedLossDeriv Real.sin 1 1`. -/
theorem hasBoundedLossDeriv_sin : HasBoundedLossDeriv Real.sin 1 1 := by
  rw [hasBoundedLossDeriv_iff]
  refine ⟨Real.contDiff_sin, zero_lt_one, zero_lt_one,
    fun z ↦ by rw [Real.deriv_sin]; exact Real.abs_cos_le_one z,
    fun z ↦ by rw [Real.deriv_sin, Real.deriv_cos, abs_neg]; exact Real.abs_sin_le_one z⟩

private theorem deriv_one_sub_cos : deriv (fun y : ℝ ↦ 1 - Real.cos y) = Real.sin := by
  ext y
  exact ((hasDerivAt_const y (1 : ℝ)).sub (Real.hasDerivAt_cos y)).deriv.trans (by ring)

private theorem meanOpNorm_inv_width_row {w : ℕ} [NeZero w] :
    meanOpNorm 1 ⊤ (Matrix.of fun (_ : Fin 1) (_ : Fin w) ↦ (w : ℝ)⁻¹) = 1 := by
  let W : Matrix (Fin 1) (Fin w) ℝ := Matrix.of fun _ _ ↦ (w : ℝ)⁻¹
  have hw_pos : (0 : ℝ) < w := Nat.cast_pos.mpr (NeZero.pos w)
  apply le_antisymm
  · refine meanOpNorm_le_of_forall 1 ⊤ W zero_le_one fun v ↦ ?_
    rw [norm_toMeanLp_top, norm_toMeanLp_one, one_mul]
    have hne : Nonempty (Fin 1) := ⟨0⟩
    rw [PiLp.norm_eq_ciSup]
    refine ciSup_le fun i ↦ ?_
    fin_cases i
    simp only [W, Matrix.mulVec, dotProduct, Matrix.of_apply, Fin.zero_eta,
      Real.norm_eq_abs, ← Finset.mul_sum, abs_mul, abs_of_pos (inv_pos.mpr hw_pos)]
    exact mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs v Finset.univ)
      (inv_nonneg.mpr hw_pos.le)
  · have h1 := meanOpNorm_mul_vec_le 1 ⊤ W (fun _ : Fin w ↦ (1 : ℝ))
    rw [norm_ones_toMeanLp le_rfl, mul_one, norm_toMeanLp_top] at h1
    have h0 : |(W *ᵥ fun _ : Fin w ↦ (1 : ℝ)) 0| ≤
        ‖WithLp.toLp (p := ⊤) (W *ᵥ fun _ : Fin w ↦ (1 : ℝ))‖ := by
      simpa using PiLp.norm_apply_le (WithLp.toLp (p := ⊤) (W *ᵥ fun _ : Fin w ↦ (1 : ℝ))) 0
    have heval : |(W *ᵥ fun _ : Fin w ↦ (1 : ℝ)) 0| = 1 := by
      simp [W, Matrix.mulVec, dotProduct, mul_inv_cancel₀ hw_pos.ne']
    linarith

private theorem fderiv_evalNet_σ_shift_zero (k : ℕ) :
    let Δ : NetWeights 1 2 0 1 2 :=
      embedWLast 1 2 0 1 (Matrix.of fun (_ : Fin 1) (_ : Fin 2) ↦ (1 / 2 : ℝ))
    ‖(0 : NetWeights 1 2 0 1 2)‖ + ‖Δ‖ ≤ 2 ∧ ‖Δ‖ = 1 ∧
      ‖WithLp.toLp 2 (0 : Fin 1 → ℝ)‖ ≤ 2 ∧
      evalNet (σ_shift k) (0 : Fin 1 → ℝ) (0 : NetWeights 1 2 0 1 2) = 2 * Real.pi * k ∧
      fderiv ℝ (evalNet (σ_shift k) (0 : Fin 1 → ℝ)) 0 Δ = 2 * Real.pi * k := by
  intro Δ
  have hmat : (Matrix.of fun (_ : Fin 1) (_ : Fin 2) ↦ (1 / 2 : ℝ)) =
      Matrix.of fun _ _ ↦ ((2 : ℕ) : ℝ)⁻¹ := by ext; norm_num
  have hΔ : ‖Δ‖ = 1 := by rw [norm_embedWLast, hmat, meanOpNorm_inv_width_row]
  have hball : ‖(0 : NetWeights 1 2 0 1 2)‖ + ‖Δ‖ ≤ 2 := by rw [norm_zero, hΔ]; norm_num
  have hx : ‖WithLp.toLp 2 (0 : Fin 1 → ℝ)‖ ≤ 2 := by
    change ‖(0 : PiLp 2 (fun _ : Fin 1 ↦ ℝ))‖ ≤ 2; rw [norm_zero]; norm_num
  have hσ := contDiff_σ_shift k
  have hpre0 : preActLast (σ_shift k) (0 : Fin 1 → ℝ) (0 : NetWeights 1 2 0 1 2) = 0 := by simp
  have hact0 : actHidden (σ_shift k) (0 : Fin 1 → ℝ) (0 : NetWeights 1 2 0 1 2) 0 le_rfl =
      fun _ ↦ 2 * Real.pi * k := by ext r; simp
  refine ⟨hball, hΔ, hx, by simp, ?_⟩
  rw [fderiv_evalNet_apply hσ, fderiv_preActLast_apply hσ, hpre0, deriv_σ_shift, Real.cos_zero,
    one_mul, hact0]
  simp [Δ, Matrix.mulVec, dotProduct]

/-- Without `σ(0) = 0` (or explicit dependence on `|σ(0)|`), no single constant `M : ℝ` depending
only on `C = 2`, `K = 2`, and `Lσ = Mσ = LJ = MJ = 1` bounds the Lipschitz constant of `netLoss`
on `weightBall 1 2 0 1 2 2` uniformly over `σ_shift k`, even at `x = 0`. -/
theorem errata_uncentered_activation_not_uniformly_lipschitz (M : ℝ) :
    ∃ (k : ℕ) (Θ₁ Θ₂ : NetWeights 1 2 0 1 2),
      Θ₁ ∈ weightBall 1 2 0 1 2 2 ∧ Θ₂ ∈ weightBall 1 2 0 1 2 2 ∧
      HasBoundedActivationDeriv (σ_shift k) 1 1 ∧ HasBoundedLossDeriv Real.sin 1 1 ∧
      ‖WithLp.toLp 2 (0 : Fin 1 → ℝ)‖ ≤ 2 ∧
      M * ‖Θ₁ - Θ₂‖ <
        |netLoss (σ_shift k) Real.sin 0 Θ₁ - netLoss (σ_shift k) Real.sin 0 Θ₂| := by
  obtain ⟨k, hk⟩ := exists_nat_gt (M / (2 * Real.pi))
  have hgt_k : M < 2 * Real.pi * k := by linarith [(div_lt_iff₀ Real.two_pi_pos).mp hk]
  obtain ⟨hball, hΔ_norm, hx, heval0, hfeval⟩ := fderiv_evalNet_σ_shift_zero k
  have hσ := contDiff_σ_shift k
  set Δ : NetWeights 1 2 0 1 2 :=
    embedWLast 1 2 0 1 (Matrix.of fun (_ : Fin 1) (_ : Fin 2) ↦ (1 / 2 : ℝ))
  have hfderiv : fderiv ℝ (netLoss (σ_shift k) Real.sin (0 : Fin 1 → ℝ)) 0 Δ =
      2 * Real.pi * k := by
    rw [fderiv_netLoss_apply hσ Real.contDiff_sin, heval0, hfeval, Real.deriv_sin]
    have hmul : 2 * Real.pi * (k : ℝ) = (k : ℝ) * (2 * Real.pi) := by ring
    rw [hmul, Real.cos_nat_mul_two_pi, one_mul]
  have hgt : M < fderiv ℝ (netLoss (σ_shift k) Real.sin (0 : Fin 1 → ℝ)) 0 Δ := by rwa [hfderiv]
  obtain ⟨Θ₁, hΘ₁, Θ₂, hΘ₂, hviol⟩ := exists_lipschitz_violation_of_fderiv_gt
    ((contDiff_netLoss hσ Real.contDiff_sin 0).differentiable (by norm_num)) hball hΔ_norm hgt
  rw [← weightBall_def] at hΘ₁ hΘ₂
  exact ⟨k, Θ₁, Θ₂, hΘ₁, hΘ₂, hasBoundedActivationDeriv_σ_shift k, hasBoundedLossDeriv_sin,
    hx, hviol⟩

/-- Without `σ(0) = 0` (or explicit dependence on `|σ(0)|`), no single constant `L : ℝ` depending
only on `C = 2`, `K = 2`, and `Lσ = Mσ = LJ = MJ = 1` makes `netLoss`
`L * w ^ smoothWidthExp 1 2`-smooth on `weightBall 1 2 0 1 2 2` uniformly over `σ_shift k`. -/
theorem errata_uncentered_activation_not_uniformly_smooth (L : ℝ) :
    ∃ k : ℕ,
      HasBoundedActivationDeriv (σ_shift k) 1 1 ∧
      HasBoundedLossDeriv (fun y ↦ 1 - Real.cos y) 1 1 ∧
      ‖WithLp.toLp 2 (0 : Fin 1 → ℝ)‖ ≤ 2 ∧
      ¬ Optimization.IsLSmoothOn (weightBall 1 2 0 1 2 2)
          (L * (2 : ℝ) ^ smoothWidthExp 1 2)
          (netLoss (σ_shift k) (fun y ↦ 1 - Real.cos y) 0) := by
  let L' : ℝ := L * (2 : ℝ) ^ smoothWidthExp 1 2
  obtain ⟨k, hk⟩ := exists_nat_gt (max 1 L' / (2 * Real.pi))
  have hmax : max 1 L' < 2 * Real.pi * k := by linarith [(div_lt_iff₀ Real.two_pi_pos).mp hk]
  have hL'_lt : L' < (2 * Real.pi * k) ^ 2 := by nlinarith [le_max_left 1 L', le_max_right 1 L']
  obtain ⟨hball, hΔ_norm, hx, heval0, hfeval⟩ := fderiv_evalNet_σ_shift_zero k
  have hσ := contDiff_σ_shift k
  have hloss : ContDiff ℝ 2 (fun y : ℝ ↦ 1 - Real.cos y) := contDiff_const.sub Real.contDiff_cos
  set Δ : NetWeights 1 2 0 1 2 :=
    embedWLast 1 2 0 1 (Matrix.of fun (_ : Fin 1) (_ : Fin 2) ↦ (1 / 2 : ℝ))
  have hfderiv2 :
      fderiv ℝ (fderiv ℝ (netLoss (σ_shift k) (fun y ↦ 1 - Real.cos y) (0 : Fin 1 → ℝ)))
        0 Δ Δ = (2 * Real.pi * k) ^ 2 := by
    rw [fderiv2_netLoss_apply hσ hloss, heval0, hfeval, deriv_one_sub_cos, Real.deriv_sin]
    have hcos : Real.cos (2 * Real.pi * (k : ℝ)) = 1 := by
      have hmul : 2 * Real.pi * (k : ℝ) = (k : ℝ) * (2 * Real.pi) := by ring
      rw [hmul, Real.cos_nat_mul_two_pi]
    have hsin : Real.sin (2 * Real.pi * (k : ℝ)) = 0 := by
      have hmul : 2 * Real.pi * (k : ℝ) = ((2 * k : ℕ) : ℝ) * Real.pi := by push_cast; ring
      rw [hmul, Real.sin_nat_mul_pi]
    rw [hcos, hsin]; ring
  have hgt : L' <
      fderiv ℝ (fderiv ℝ (netLoss (σ_shift k) (fun y ↦ 1 - Real.cos y) (0 : Fin 1 → ℝ)))
        0 Δ Δ := by rwa [hfderiv2]
  have hnot : ¬ Optimization.IsLSmoothOn (weightBall 1 2 0 1 2 2) L'
      (netLoss (σ_shift k) (fun y ↦ 1 - Real.cos y) 0) := by
    rw [weightBall_def]
    exact not_isLSmoothOn_of_fderiv2_gt (contDiff_netLoss hσ hloss 0) hball hΔ_norm hgt
  exact ⟨k, hasBoundedActivationDeriv_σ_shift k, hasBoundedLossDeriv_one_sub_cos, hx, hnot⟩

private theorem norm_l2_inv_sqrt_le_two {d : ℕ} (hd : 0 < d) :
    ‖WithLp.toLp 2 (fun _ : Fin d ↦ 1 / Real.sqrt d)‖ ≤ 2 := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  rw [PiLp.norm_eq_of_L2]
  have hterm : ‖(1 : ℝ) / Real.sqrt d‖ ^ 2 = (d : ℝ)⁻¹ := by
    rw [Real.norm_of_nonneg (one_div_nonneg.mpr (Real.sqrt_nonneg d)), div_pow, one_pow,
      Real.sq_sqrt hd_pos.le, one_div]
  have hsum : (∑ _ : Fin d, ‖(1 : ℝ) / Real.sqrt d‖ ^ 2) = 1 := by
    simp_rw [hterm]; simp [hd_pos.ne']
  rw [hsum, Real.sqrt_one]; norm_num

private theorem lpToMeanOpNorm_ones_row {d : ℕ} [NeZero d] :
    lpToMeanOpNorm 1 2 (Matrix.of fun (_ : Fin 1) (_ : Fin d) ↦ (1 : ℝ)) = 1 := by
  rw [lpToMeanOpNorm_one_q_eq_sup 2]
  have hcol : ∀ c : Fin d,
      ‖toMeanLp 2 (fun r : Fin 1 ↦ (Matrix.of fun (_ : Fin 1) (_ : Fin d) ↦ (1 : ℝ)) r c)‖ = 1 :=
    fun _ ↦ norm_ones_toMeanLp (p := 2) (n := 1) one_le_two
  simp_rw [hcol]
  exact Finset.sup'_const Finset.univ_nonempty 1

private theorem fderiv_evalNet_inputDim_sqrt {d : ℕ} [NeZero d] :
    let x : Fin d → ℝ := fun _ ↦ 1 / Real.sqrt d
    let Θ₀ : NetWeights 1 2 0 d 1 :=
      embedWLast 1 2 0 d (Matrix.of fun (_ : Fin 1) (_ : Fin 1) ↦ (1 : ℝ))
    let Δ : NetWeights 1 2 0 d 1 :=
      embedW₁ 1 2 0 (Matrix.of fun (_ : Fin 1) (_ : Fin d) ↦ (1 : ℝ))
    ‖Θ₀‖ + ‖Δ‖ ≤ 2 ∧ ‖Δ‖ = 1 ∧
      evalNet Real.sin x Θ₀ = 0 ∧ fderiv ℝ (evalNet Real.sin x) Θ₀ Δ = Real.sqrt d := by
  intro x Θ₀ Δ
  have hmat1 : (Matrix.of fun (_ : Fin 1) (_ : Fin 1) ↦ (1 : ℝ)) =
      Matrix.of fun _ _ ↦ ((1 : ℕ) : ℝ)⁻¹ := by ext; norm_num
  have hΘ₀_norm : ‖Θ₀‖ = 1 := by
    rw [norm_embedWLast, hmat1, meanOpNorm_inv_width_row]
  have hΔ_norm : ‖Δ‖ = 1 := by
    rw [norm_embedW₁, lpToMeanOpNorm_ones_row]
  have hball : ‖Θ₀‖ + ‖Δ‖ ≤ 2 := by rw [hΘ₀_norm, hΔ_norm]; norm_num
  have hpre_hid : preActHidden Real.sin x Θ₀ 0 le_rfl = 0 := by
    rw [preActHidden_zero, embedWLast_w₁, embedWLast_b₁, Matrix.zero_mulVec, add_zero]
  have hact_hid : actHidden Real.sin x Θ₀ 0 le_rfl = 0 := by ext r; simp [hpre_hid]
  have hpre_last : preActLast Real.sin x Θ₀ = 0 := by
    rw [preActLast_apply, hact_hid, Matrix.mulVec_zero, Pi.zero_apply, embedWLast_bLast, add_zero]
  have heval0 : evalNet Real.sin x Θ₀ = 0 := by rw [evalNet_apply, hpre_last, Real.sin_zero]
  have hdAct0 : dActHidden Real.sin x 0 le_rfl Θ₀ Δ 0 = Real.sqrt d := by
    rw [dActHidden_eq Real.contDiff_sin, dPreActHidden_zero_eq, hpre_hid]
    simp only [Pi.mul_apply, Pi.zero_apply, Real.deriv_sin, Real.cos_zero, one_mul, Δ, x,
      embedW₁_w₁, embedW₁_b₁, add_zero, Matrix.mulVec, dotProduct, Matrix.of_apply,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [mul_one_div, Real.div_sqrt]
  refine ⟨hball, hΔ_norm, heval0, ?_⟩
  rw [fderiv_evalNet_apply Real.contDiff_sin, fderiv_preActLast_apply Real.contDiff_sin,
    hpre_last, hact_hid, Real.deriv_sin, Real.cos_zero, one_mul, Matrix.mulVec_zero,
    Pi.zero_apply, zero_add, embedW₁_bLast, add_zero, embedWLast_wLast,
    Matrix.mulVec, dotProduct, Fin.sum_univ_one, Matrix.of_apply, one_mul, hdAct0]

/-- Under the Euclidean input bound `‖x‖₂ ≤ C` (`C = 2`) with `‖W₁‖_{1 → (2, mean)}` in the block
norm and centered activation `σ = Real.sin` (`σ 0 = 0`), no input-dimension-free constant `M : ℝ`
bounds the Lipschitz constant of `netLoss` on `weightBall 1 2 0 d 1 2` uniformly over `d ≥ 1`. -/
theorem errata_l2_input_not_inputDim_free_lipschitz (M : ℝ) :
    ∃ (d : ℕ) (x : Fin d → ℝ) (Θ₁ Θ₂ : NetWeights 1 2 0 d 1),
      0 < d ∧ Real.sin 0 = 0 ∧
      HasBoundedActivationDeriv Real.sin 1 1 ∧ HasBoundedLossDeriv Real.sin 1 1 ∧
      ‖WithLp.toLp 2 x‖ ≤ 2 ∧
      Θ₁ ∈ weightBall 1 2 0 d 1 2 ∧ Θ₂ ∈ weightBall 1 2 0 d 1 2 ∧
      M * ‖Θ₁ - Θ₂‖ < |netLoss Real.sin Real.sin x Θ₁ - netLoss Real.sin Real.sin x Θ₂| := by
  obtain ⟨d, hd_gt⟩ := exists_nat_gt (max 1 (M ^ 2))
  have hd : 0 < d := by exact_mod_cast zero_lt_one.trans ((le_max_left 1 (M ^ 2)).trans_lt hd_gt)
  have : NeZero d := ⟨hd.ne'⟩
  have hM_lt : M < Real.sqrt d := by
    have hsq : M ^ 2 < d := (le_max_right 1 (M ^ 2)).trans_lt hd_gt
    calc M ≤ |M| := le_abs_self M
      _ = Real.sqrt (M ^ 2) := (Real.sqrt_sq_eq_abs M).symm
      _ < Real.sqrt d := Real.sqrt_lt_sqrt (sq_nonneg M) hsq
  set x : Fin d → ℝ := fun _ ↦ 1 / Real.sqrt d
  set Θ₀ : NetWeights 1 2 0 d 1 :=
    embedWLast 1 2 0 d (Matrix.of fun (_ : Fin 1) (_ : Fin 1) ↦ (1 : ℝ))
  set Δ : NetWeights 1 2 0 d 1 :=
    embedW₁ 1 2 0 (Matrix.of fun (_ : Fin 1) (_ : Fin d) ↦ (1 : ℝ))
  obtain ⟨hball, hΔ_norm, heval0, hfeval⟩ := fderiv_evalNet_inputDim_sqrt (d := d)
  have hfderiv : fderiv ℝ (netLoss Real.sin Real.sin x) Θ₀ Δ = Real.sqrt d := by
    rw [fderiv_netLoss_apply Real.contDiff_sin Real.contDiff_sin, heval0, hfeval, Real.deriv_sin,
      Real.cos_zero, one_mul]
  have hgt : M < fderiv ℝ (netLoss Real.sin Real.sin x) Θ₀ Δ := by rwa [hfderiv]
  obtain ⟨Θ₁, hΘ₁, Θ₂, hΘ₂, hviol⟩ := exists_lipschitz_violation_of_fderiv_gt
    ((contDiff_netLoss Real.contDiff_sin Real.contDiff_sin x).differentiable (by norm_num))
    hball hΔ_norm hgt
  rw [← weightBall_def] at hΘ₁ hΘ₂
  exact ⟨d, x, Θ₁, Θ₂, hd, Real.sin_zero, hasBoundedActivationDeriv_sin, hasBoundedLossDeriv_sin,
    norm_l2_inv_sqrt_le_two hd, hΘ₁, hΘ₂, hviol⟩

/-- Under the Euclidean input bound `‖x‖₂ ≤ C` (`C = 2`) with `‖W₁‖_{1 → (2, mean)}` in the block
norm and centered activation `σ = Real.sin` (`σ 0 = 0`), no input-dimension-free constant `L : ℝ`
makes `netLoss` `L * w ^ smoothWidthExp 1 2`-smooth on `weightBall 1 2 0 d 1 2` for all `d`. -/
theorem errata_l2_input_not_inputDim_free_smooth (L : ℝ) :
    ∃ (d : ℕ) (x : Fin d → ℝ),
      0 < d ∧ Real.sin 0 = 0 ∧
      HasBoundedActivationDeriv Real.sin 1 1 ∧
      HasBoundedLossDeriv (fun y ↦ 1 - Real.cos y) 1 1 ∧
      ‖WithLp.toLp 2 x‖ ≤ 2 ∧
      ¬ Optimization.IsLSmoothOn (weightBall 1 2 0 d 1 2)
          (L * (1 : ℝ) ^ smoothWidthExp 1 2)
          (netLoss Real.sin (fun y ↦ 1 - Real.cos y) x) := by
  let L' : ℝ := L * (1 : ℝ) ^ smoothWidthExp 1 2
  obtain ⟨d, hd_gt⟩ := exists_nat_gt (max 1 L')
  have hd : 0 < d := by exact_mod_cast zero_lt_one.trans ((le_max_left 1 L').trans_lt hd_gt)
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have : NeZero d := ⟨hd.ne'⟩
  have hL'_lt : L' < d := (le_max_right 1 L').trans_lt hd_gt
  set x : Fin d → ℝ := fun _ ↦ 1 / Real.sqrt d
  set Θ₀ : NetWeights 1 2 0 d 1 :=
    embedWLast 1 2 0 d (Matrix.of fun (_ : Fin 1) (_ : Fin 1) ↦ (1 : ℝ))
  set Δ : NetWeights 1 2 0 d 1 :=
    embedW₁ 1 2 0 (Matrix.of fun (_ : Fin 1) (_ : Fin d) ↦ (1 : ℝ))
  obtain ⟨hball, hΔ_norm, heval0, hfeval⟩ := fderiv_evalNet_inputDim_sqrt (d := d)
  have hloss : ContDiff ℝ 2 (fun y : ℝ ↦ 1 - Real.cos y) := contDiff_const.sub Real.contDiff_cos
  have hfderiv2 :
      fderiv ℝ (fderiv ℝ (netLoss Real.sin (fun y ↦ 1 - Real.cos y) x)) Θ₀ Δ Δ = d := by
    rw [fderiv2_netLoss_apply Real.contDiff_sin hloss, heval0, hfeval, deriv_one_sub_cos,
      Real.deriv_sin, Real.sin_zero, Real.cos_zero]
    simp [Real.mul_self_sqrt hd_pos.le]
  have hgt : L' < fderiv ℝ (fderiv ℝ (netLoss Real.sin (fun y ↦ 1 - Real.cos y) x)) Θ₀ Δ Δ := by
    rwa [hfderiv2]
  have hnot : ¬ Optimization.IsLSmoothOn (weightBall 1 2 0 d 1 2) L'
      (netLoss Real.sin (fun y ↦ 1 - Real.cos y) x) := by
    rw [weightBall_def]
    exact not_isLSmoothOn_of_fderiv2_gt (contDiff_netLoss Real.contDiff_sin hloss x) hball
      hΔ_norm hgt
  exact ⟨d, x, hd, Real.sin_zero, hasBoundedActivationDeriv_sin, hasBoundedLossDeriv_one_sub_cos,
    norm_l2_inv_sqrt_le_two hd, hnot⟩

end UncenteredActivationAndInputDimErrata

section NormAndExponentClarifications

/-- On the `2 × 2` identity matrix `I₂ = 1`, `meanOpNorm 2 2 I₂ = 1` whereas
`meanOpNorm 1 ⊤ I₂ = 2`, confirming that `meanOpNorm 2 2 D ≤ meanOpNorm 1 ⊤ D` holds rather than
the reverse inequality. -/
theorem errata_meanOpNorm_one_top_not_le_two_two :
    meanOpNorm 2 2 (1 : Matrix (Fin 2) (Fin 2) ℝ) = 1 ∧
      meanOpNorm 1 ⊤ (1 : Matrix (Fin 2) (Fin 2) ℝ) = 2 ∧
      ¬ (meanOpNorm 1 ⊤ (1 : Matrix (Fin 2) (Fin 2) ℝ) ≤
          meanOpNorm 2 2 (1 : Matrix (Fin 2) (Fin 2) ℝ)) := by
  let I₂ : Matrix (Fin 2) (Fin 2) ℝ := 1
  have h22 : meanOpNorm 2 2 I₂ = 1 := meanOpNorm_id_eq_one one_le_two le_rfl
  have h1top : meanOpNorm 1 ⊤ I₂ = 2 := by
    apply le_antisymm
    · refine meanOpNorm_le_of_forall 1 ⊤ I₂ zero_le_two fun x ↦ ?_
      rw [Matrix.one_mulVec, norm_toMeanLp_top, norm_toMeanLp_one, Fin.sum_univ_two]
      have hne : Nonempty (Fin 2) := ⟨0⟩
      rw [PiLp.norm_eq_ciSup]
      refine ciSup_le fun i ↦ ?_
      fin_cases i <;>
        · simp only [Fin.zero_eta, Fin.mk_one, Real.norm_eq_abs]
          linarith [abs_nonneg (x 0), abs_nonneg (x 1)]
    · have h1 := meanOpNorm_mul_vec_le 1 ⊤ I₂ (Pi.single 0 (1 : ℝ))
      rw [Matrix.one_mulVec, norm_toMeanLp_top, norm_toMeanLp_one, Fin.sum_univ_two] at h1
      have h0 : |(Pi.single 0 (1 : ℝ) : Fin 2 → ℝ) 0| ≤
          ‖WithLp.toLp (p := ⊤) (Pi.single 0 (1 : ℝ) : Fin 2 → ℝ)‖ := by
        have hle := PiLp.norm_apply_le (WithLp.toLp (p := ⊤) (Pi.single 0 (1 : ℝ) : Fin 2 → ℝ)) 0
        rwa [WithLp.ofLp_toLp, Real.norm_eq_abs] at hle
      have hp0 : (Pi.single 0 (1 : ℝ) : Fin 2 → ℝ) 0 = 1 := Pi.single_eq_same 0 1
      have hp1 : (Pi.single 0 (1 : ℝ) : Fin 2 → ℝ) 1 = 0 :=
        Pi.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0) 1
      rw [hp0, abs_one] at h0 h1
      rw [hp1, abs_zero, add_zero, mul_one] at h1
      linarith
  exact ⟨h22, h1top, by rw [h22, h1top]; norm_num⟩

/-- At the boundary `p = 2, q = 2` of the exponent range `p, q ≥ 2`, the row- and
column-normalization weight-scaling exponents `1 / p` and `(q - 1) / q` both equal `1 / 2` rather
than satisfying strict inequality `1 / 2 < (q - 1) / q`. -/
theorem errata_row_col_exponent_boundary_eq :
    ∃ p q : ℝ, 2 ≤ p ∧ 2 ≤ q ∧ 1 / p = (q - 1) / q ∧ ¬ ((1 : ℝ) / 2 < (q - 1) / q) :=
  ⟨2, 2, le_rfl, le_rfl, by norm_num, by norm_num⟩

end NormAndExponentClarifications

end Papers.arxiv_2603_09952
