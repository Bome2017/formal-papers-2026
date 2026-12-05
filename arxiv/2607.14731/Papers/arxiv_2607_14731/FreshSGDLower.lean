module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kumar Kshitij Patel, Rustem Islamov,
   Sebastian U Stich, Aurelien Lucchi, Eduard Gorbunov, Lingxiao Wang, "What's in a Smoothness
   Constant? Tighter Rates for Local SGD with Bounded Second-order Heterogeneity",
   arXiv:2607.14731 (v1), https://arxiv.org/abs/2607.14731v1. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2607_14731.FreshSGDRareBlock

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Fresh-Sample SGD Noise Lower Bound, Uncapped Erratum, and Sharp Theorems 5 & 11

This module formalizes the stochastic and first-order heterogeneity noise block lower bound
(Lemma 21), the Case 1 counterexample refuting the uncapped
Theorems 5 and 11 via the `(H / 2) B ^ 2` cap, and the sharp repaired Theorems 5 and 11 from
`arXiv:2607.14731v1` under standard Lean
axioms, combining `rareBlock`, `calibBlock` (`FreshSGDRareBlock`), and `directSumProblem`
(`FreshSGDMartingale`).

## Main declarations

* `Papers.arxiv_2607_14731.freshNoiseH0`, `Papers.arxiv_2607_14731.freshNoiseDelta`,
  `Papers.arxiv_2607_14731.freshNoiseOpt`, `Papers.arxiv_2607_14731.freshNoiseBlock`,
  `Papers.arxiv_2607_14731.inHeteroSmoothClassAt_freshNoiseBlock`,
  `Papers.arxiv_2607_14731.freshNoiseBlock_lower_bound`: Lemma 21 (`c_noise = 1 / 1000`).
* `Papers.arxiv_2607_14731.exists_counterexample_freshSGD_theorem5_and_11`,
  `Papers.arxiv_2607_14731.not_exists_uncapped_freshSGD_lower_bound`: Case 1 refutation of the
  uncapped Theorems 5 & 11 (`neurips_2026.tex:975–991, 4413–4466`).
* `Papers.arxiv_2607_14731.exists_freshSGD_heterogeneous_lower_bound`,
  `Papers.arxiv_2607_14731.exists_freshSGD_heterogeneous_lower_bound_low_noise`,
  `Papers.arxiv_2607_14731.exists_freshSGD_heterogeneous_lower_bound_exact_regime`: sharp
  repaired Theorems 5 & 11 (`c_final = 1 / 2000`).

## Source correspondence

From `neurips_2026.tex` (`arXiv:2607.14731v1`):
* Section 5 (`\label{thm:fresh_sgd_heterogeneous_lb_informal}`, lines 975–991) and Appendix I
  (`\label{lem:standard_noise_block}`, lines
  4413–4466): `freshNoiseBlock`, `freshNoiseBlock_lower_bound`,
  `exists_freshSGD_heterogeneous_lower_bound`.

## Formalization Notes

Theorems 5 & 11 (`neurips_2026.tex:975–991, 4413–4466`) omit the `(H / 2) B ^ 2` cap on
`(\sigma + \zeta_\star) B / \sqrt{TM}` enforced by constant step-size tuning. See
`exists_counterexample_freshSGD_theorem5_and_11`, `not_exists_uncapped_freshSGD_lower_bound`, and
`exists_freshSGD_heterogeneous_lower_bound`.
-/

public section

noncomputable section

open MeasureTheory Set Finset
open scoped RealInnerProductSpace BigOperators

namespace Papers.arxiv_2607_14731

/-! ### 1. Stochastic & First-Order Heterogeneity Noise Block -/

section NoiseBlock

/-- Smoothness and curvature parameter `H₀ = (σ + ζStar) / (B₂ * √N)` of the 1D noise block. -/
def freshNoiseH0 (N : ℕ) (B₂ σ ζStar : ℝ) : ℝ := (σ + ζStar) / (B₂ * Real.sqrt (N : ℝ))

/-- Definitional formula for `freshNoiseH0`. -/
theorem freshNoiseH0_def (N : ℕ) (B₂ σ ζStar : ℝ) :
    freshNoiseH0 N B₂ σ ζStar = (σ + ζStar) / (B₂ * Real.sqrt (N : ℝ)) := by rfl

/-- Balanced 3-block client drift `-ζStar / +ζStar / 0` realizing `finAvg = 0` and
`finAvg (·^2) ≤ ζStar^2`. -/
def freshNoiseDelta (M : ℕ) (ζStar : ℝ) (m : Fin M) : ℝ :=
  if m.1 < M / 2 then -ζStar else if m.1 < 2 * (M / 2) then ζStar else 0

/-- Definitional formula for `freshNoiseDelta`. -/
theorem freshNoiseDelta_def (M : ℕ) (ζStar : ℝ) (m : Fin M) :
    freshNoiseDelta M ζStar m =
      if m.1 < M / 2 then -ζStar else if m.1 < 2 * (M / 2) then ζStar else 0 := by rfl

/-- Minimizer `-B₂ • e₀` of norm `B₂` in `EuclideanSpace ℝ (Fin 1)`. -/
def freshNoiseOpt (B₂ : ℝ) : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ : Fin 1 ↦ -B₂)

/-- Definitional formula for `freshNoiseOpt`. -/
theorem freshNoiseOpt_def (B₂ : ℝ) :
    freshNoiseOpt B₂ = WithLp.toLp 2 (fun _ : Fin 1 ↦ -B₂) := by rfl

private lemma norm_freshNoiseOpt {B₂ : ℝ} (hB : 0 ≤ B₂) : ‖freshNoiseOpt B₂‖ = B₂ := by
  have hsq : ‖freshNoiseOpt B₂‖ ^ 2 = B₂ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply, Finset.univ_unique, Fin.default_eq_zero,
      Finset.sum_singleton]
    simp [freshNoiseOpt_def]
  nlinarith [norm_nonneg (freshNoiseOpt B₂)]

private lemma sum_fin_three_blocks_real (M : ℕ) (v₁ v₂ v₀ : ℝ) (g : Fin M → ℝ)
    (hg₁ : ∀ m : Fin M, m.1 < M / 2 → g m = v₁)
    (hg₂ : ∀ m : Fin M, M / 2 ≤ m.1 → m.1 < 2 * (M / 2) → g m = v₂)
    (hg₀ : ∀ m : Fin M, 2 * (M / 2) ≤ m.1 → g m = v₀) :
    ∑ m : Fin M, g m = (M / 2 : ℕ) * v₁ + (M / 2 : ℕ) * v₂ + (M - 2 * (M / 2) : ℕ) * v₀ := by
  let k := M / 2
  let h : ℕ → ℝ := fun i ↦ if i < k then v₁ else if i < 2 * k then v₂ else v₀
  have hgh : ∀ m : Fin M, g m = h m.1 := fun m ↦ by
    dsimp only [h]; split_ifs with h1 h2
    · exact hg₁ m h1
    · exact hg₂ m (Nat.le_of_not_lt h1) h2
    · exact hg₀ m (Nat.le_of_not_lt h2)
  have hs1 : ∑ i ∈ Finset.range (k + k), h i =
      ∑ _i ∈ Finset.range k, v₁ + ∑ _i ∈ Finset.range k, v₂ := by
    rw [Finset.sum_range_add]
    congr 1
    · exact Finset.sum_congr rfl fun i hi ↦ by simp [h, Finset.mem_range.mp hi]
    · exact Finset.sum_congr rfl fun i hi ↦ by
        have := Finset.mem_range.mp hi
        simp [h, show ¬ k + i < k by omega, show k + i < 2 * k by omega]
  have hs3 : ∑ i ∈ Finset.range (M - 2 * k), h ((k + k) + i) =
      ∑ _i ∈ Finset.range (M - 2 * k), v₀ :=
    Finset.sum_congr rfl fun i _ ↦
      by simp [h, show ¬ (k + k) + i < k by omega, show ¬ (k + k) + i < 2 * k by omega]
  calc ∑ m : Fin M, g m
      = ∑ m : Fin M, h m.1 := Finset.sum_congr rfl fun m _ ↦ hgh m
    _ = ∑ i ∈ Finset.range M, h i := Fin.sum_univ_eq_sum_range h M
    _ = ∑ i ∈ Finset.range ((k + k) + (M - 2 * k)), h i := by
        rw [show (k + k) + (M - 2 * k) = M by omega]
    _ = ∑ i ∈ Finset.range (k + k), h i + ∑ i ∈ Finset.range (M - 2 * k), h ((k + k) + i) :=
        Finset.sum_range_add h (k + k) (M - 2 * k)
    _ = (M / 2 : ℕ) * v₁ + (M / 2 : ℕ) * v₂ + (M - 2 * (M / 2) : ℕ) * v₀ := by
        rw [hs1, hs3]; simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, k]

private lemma finAvg_freshNoiseDelta {M : ℕ} (ζStar : ℝ) :
    finAvg (freshNoiseDelta M ζStar) = 0 := by
  have hs := sum_fin_three_blocks_real M (-ζStar) ζStar 0 (freshNoiseDelta M ζStar)
    (fun m h1 ↦ by simp [freshNoiseDelta_def, h1])
    (fun m h1 h2 ↦ by simp [freshNoiseDelta_def, Nat.not_lt.mpr h1, h2])
    (fun m h2 ↦ by
      have hnot1 : ¬ (m.1 < M / 2) := by omega
      simp [freshNoiseDelta_def, hnot1, Nat.not_lt.mpr h2])
  rw [finAvg_def, hs]; ring

private lemma finAvg_freshNoiseDelta_sq_bounds {M : ℕ} (hM : 2 ≤ M) (ζStar : ℝ) :
    (2 / 3 : ℝ) * ζStar ^ 2 ≤ finAvg (fun m : Fin M ↦ (freshNoiseDelta M ζStar m) ^ 2) ∧
      finAvg (fun m : Fin M ↦ (freshNoiseDelta M ζStar m) ^ 2) ≤ ζStar ^ 2 := by
  have hs := sum_fin_three_blocks_real M (ζStar ^ 2) (ζStar ^ 2) 0
    (fun m ↦ (freshNoiseDelta M ζStar m) ^ 2)
    (fun m h1 ↦ by simp [freshNoiseDelta_def, h1])
    (fun m h1 h2 ↦ by simp [freshNoiseDelta_def, Nat.not_lt.mpr h1, h2])
    (fun m h2 ↦ by
      have hnot1 : ¬ (m.1 < M / 2) := by omega
      simp [freshNoiseDelta_def, hnot1, Nat.not_lt.mpr h2])
  have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr (by omega)
  have heq : finAvg (fun m : Fin M ↦ (freshNoiseDelta M ζStar m) ^ 2) =
      (((2 * (M / 2) : ℕ) : ℝ) / (M : ℝ)) * ζStar ^ 2 := by
    rw [finAvg_def, Fintype.card_fin, hs]; push_cast; field_simp [hM_pos.ne']; ring
  rw [heq]
  have h2k_le : ((2 * (M / 2) : ℕ) : ℝ) ≤ M := by exact_mod_cast (by omega : 2 * (M / 2) ≤ M)
  have h2k_ge : (2 : ℝ) * M ≤ 3 * ((2 * (M / 2) : ℕ) : ℝ) := by
    exact_mod_cast (by omega : 2 * M ≤ 3 * (2 * (M / 2)))
  refine ⟨mul_le_mul_of_nonneg_right ((div_le_div_iff₀ (by norm_num) hM_pos).mpr (by linarith))
      (sq_nonneg ζStar),
    (mul_le_mul_of_nonneg_right ((div_le_one hM_pos).mpr h2k_le) (sq_nonneg ζStar)).trans_eq
      (one_mul _)⟩

/-- Explicit 1D stochastic and first-order heterogeneity problem instance on sample space
`Fin M × Bool` with independent `±σ` gradient noise (`bernoulliStepMeasure 2`). -/
def freshNoiseBlock (M N : ℕ) (B₂ σ ζStar : ℝ) : ProblemInstance M 1 (Fin M × Bool) where
  dist m := (Measure.dirac m).prod (bernoulliStepMeasure 2)
  loss x z := (freshNoiseH0 N B₂ σ ζStar / 2) * (x 0 + B₂) ^ 2 +
    (freshNoiseDelta M ζStar z.1 + σ * (if z.2 then 1 else -1)) * (x 0 + B₂)
  gradLoss x z := WithLp.toLp 2 (fun _ : Fin 1 ↦
    freshNoiseH0 N B₂ σ ζStar * (x 0 + B₂) +
      (freshNoiseDelta M ζStar z.1 + σ * (if z.2 then 1 else -1)))
  F m x := (freshNoiseH0 N B₂ σ ζStar / 2) * (x 0 + B₂) ^ 2 + freshNoiseDelta M ζStar m * (x 0 + B₂)
  gradF m x := WithLp.toLp 2 (fun _ : Fin 1 ↦
    freshNoiseH0 N B₂ σ ζStar * (x 0 + B₂) + freshNoiseDelta M ζStar m)

/-- Definitional formula for `freshNoiseBlock`. -/
theorem freshNoiseBlock_def (M N : ℕ) (B₂ σ ζStar : ℝ) :
    (freshNoiseBlock M N B₂ σ ζStar).F = fun m x ↦
      (freshNoiseH0 N B₂ σ ζStar / 2) * (x 0 + B₂) ^ 2 +
        freshNoiseDelta M ζStar m * (x 0 + B₂) := by rfl

private lemma freshNoiseBlock_globalObj {M N : ℕ} (hM : 1 ≤ M) (B₂ σ ζStar : ℝ)
    (x : EuclideanSpace ℝ (Fin 1)) :
    (freshNoiseBlock M N B₂ σ ζStar).globalObj x =
      (freshNoiseH0 N B₂ σ ζStar / 2) * (x 0 + B₂) ^ 2 := by
  have : Nonempty (Fin M) := Fin.pos_iff_nonempty.mp hM
  rw [ProblemInstance.globalObj_def]
  dsimp [freshNoiseBlock]
  rw [finAvg_add, finAvg_const, finAvg_mul_const, finAvg_freshNoiseDelta, zero_mul, add_zero]

private lemma freshNoiseBlock_globalGrad {M N : ℕ} (hM : 1 ≤ M) (B₂ σ ζStar : ℝ)
    (x : EuclideanSpace ℝ (Fin 1)) :
    (freshNoiseBlock M N B₂ σ ζStar).globalGrad x =
      WithLp.toLp 2 (fun _ : Fin 1 ↦ freshNoiseH0 N B₂ σ ζStar * (x 0 + B₂)) := by
  have hM_ne : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [ProblemInstance.globalGrad_def, finAvgVec_def, Fintype.card_fin]
  dsimp [freshNoiseBlock]
  ext i
  let eval0 : EuclideanSpace ℝ (Fin 1) →+ ℝ :=
    { toFun := fun v ↦ v i, map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
  have hev : ∀ v : EuclideanSpace ℝ (Fin 1), v i = eval0 v := fun _ ↦ rfl
  rw [PiLp.smul_apply, smul_eq_mul, hev (∑ m : Fin M, _), map_sum eval0]
  simp_rw [← hev]
  have hs : ∑ m : Fin M, (WithLp.toLp 2 (fun _ : Fin 1 ↦
        freshNoiseH0 N B₂ σ ζStar * (x 0 + B₂) + freshNoiseDelta M ζStar m)) i =
      (M : ℝ) * (freshNoiseH0 N B₂ σ ζStar * (x 0 + B₂)) +
        ∑ m : Fin M, freshNoiseDelta M ζStar m := by
    simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
  have hdel : ∑ m : Fin M, freshNoiseDelta M ζStar m = 0 := by
    have havg := finAvg_freshNoiseDelta (M := M) ζStar
    rw [finAvg_def, Fintype.card_fin, mul_eq_zero, inv_eq_zero] at havg
    exact havg.resolve_left hM_ne
  rw [hs, hdel, add_zero]
  change (M : ℝ)⁻¹ * ((M : ℝ) * (freshNoiseH0 N B₂ σ ζStar * (x 0 + B₂))) =
    freshNoiseH0 N B₂ σ ζStar * (x 0 + B₂)
  field_simp [hM_ne]

private lemma integral_dirac_prod_bernoulli {M : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] (m : Fin M) (g : Fin M × Bool → E) :
    Integrable g ((Measure.dirac m).prod (bernoulliStepMeasure 2)) ∧
      ∫ z, g z ∂((Measure.dirac m).prod (bernoulliStepMeasure 2)) =
        ∫ b, g (m, b) ∂(bernoulliStepMeasure 2) := by
  have := isProbabilityMeasure_bernoulliStepMeasure (M := 2) (by decide)
  exact ⟨Integrable.of_finite, by rw [integral_prod _ Integrable.of_finite, integral_dirac]⟩

/-- Heterogeneous smoothness class membership of `freshNoiseBlock M N B₂ σ ζStar` with
`H = Hhat = freshNoiseH0 N B₂ σ ζStar`, `B = B₂`, `σ = σ`, `ζStar = ζStar`, `τ = 0`. -/
theorem inHeteroSmoothClassAt_freshNoiseBlock {M N : ℕ} (hM : 2 ≤ M) (hN : 1 ≤ N)
    {B₂ σ ζStar : ℝ} (hB : 0 < B₂) (hσ : 0 ≤ σ) (hζ : 0 ≤ ζStar) :
    InHeteroSmoothClassAt (freshNoiseBlock M N B₂ σ ζStar)
      (freshNoiseH0 N B₂ σ ζStar) (freshNoiseH0 N B₂ σ ζStar) B₂ σ ζStar 0 (freshNoiseOpt B₂) := by
  have hM1 : 1 ≤ M := by omega
  let H₀ := freshNoiseH0 N B₂ σ ζStar
  have hH₀ : 0 ≤ H₀ := div_nonneg (add_nonneg hσ hζ) (by positivity)
  let e0 : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ : Fin 1 ↦ 1)
  have he0_meas : Measurable (fun x : EuclideanSpace ℝ (Fin 1) ↦ x 0) := by
    have heq : (fun x : EuclideanSpace ℝ (Fin 1) ↦ x 0) = fun x ↦ innerSL ℝ e0 x := by
      ext x; simp [innerSL_apply_apply, PiLp.inner_apply, e0]
    rw [heq]; exact (innerSL ℝ e0).continuous.measurable
  have hprob : ∀ m : Fin M, IsProbabilityMeasure ((freshNoiseBlock M N B₂ σ ζStar).dist m) :=
    fun m ↦ by
      have := isProbabilityMeasure_bernoulliStepMeasure (M := 2) (by decide)
      dsimp [freshNoiseBlock]; infer_instance
  have hx_meas : Measurable fun p : EuclideanSpace ℝ (Fin 1) × (Fin M × Bool) ↦ p.1 0 + B₂ :=
    (he0_meas.comp measurable_fst).add measurable_const
  have hz_meas : Measurable fun p : EuclideanSpace ℝ (Fin 1) × (Fin M × Bool) ↦
      freshNoiseDelta M ζStar p.2.1 + σ * (if p.2.2 then 1 else -1) :=
    ((measurable_from_top (f := freshNoiseDelta M ζStar)).comp
      (measurable_fst.comp measurable_snd)).add (measurable_const.mul
        ((measurable_from_top (f := fun b : Bool ↦ if b then (1 : ℝ) else -1)).comp
          (measurable_snd.comp measurable_snd)))
  have hmeas_loss : Measurable (Function.uncurry (freshNoiseBlock M N B₂ σ ζStar).loss) :=
    (measurable_const.mul (hx_meas.pow_const 2)).add (hz_meas.mul hx_meas)
  have hmeas_grad : Measurable (Function.uncurry (freshNoiseBlock M N B₂ σ ζStar).gradLoss) := by
    have hs : Measurable fun p : EuclideanSpace ℝ (Fin 1) × (Fin M × Bool) ↦
        H₀ * (p.1 0 + B₂) + (freshNoiseDelta M ζStar p.2.1 + σ * (if p.2.2 then 1 else -1)) :=
      (measurable_const.mul hx_meas).add hz_meas
    rw [show Function.uncurry (freshNoiseBlock M N B₂ σ ζStar).gradLoss = fun p ↦
        (H₀ * (p.1 0 + B₂) + (freshNoiseDelta M ζStar p.2.1 + σ * (if p.2.2 then 1 else -1))) •
          e0 from funext fun p ↦ by ext i; simp [freshNoiseBlock, H₀, e0, Function.uncurry]]
    exact continuous_smul.measurable.comp (hs.prodMk measurable_const)
  have hfderiv : ∀ x : EuclideanSpace ℝ (Fin 1), ∀ z : Fin M × Bool,
      HasFDerivAt (fun y ↦ (freshNoiseBlock M N B₂ σ ζStar).loss y z)
        (innerSL ℝ ((freshNoiseBlock M N B₂ σ ζStar).gradLoss x z)) x := fun x z ↦ by
    have hd := hasLipschitzGrad_coord_quad hH₀ (c := freshNoiseDelta M ζStar z.1 +
      σ * (if z.2 then 1 else -1)) (b := B₂) le_rfl |>.hasFDerivAt x
    refine hd.congr_fderiv ?_
    ext v; simp [freshNoiseBlock, H₀]
  have hmin :
      IsMinOn (freshNoiseBlock M N B₂ σ ζStar).globalObj univ (freshNoiseOpt B₂) := fun x _ ↦ by
    change (freshNoiseBlock M N B₂ σ ζStar).globalObj (freshNoiseOpt B₂) ≤
      (freshNoiseBlock M N B₂ σ ζStar).globalObj x
    rw [freshNoiseBlock_globalObj hM1, freshNoiseBlock_globalObj hM1]
    have hopt0 : (freshNoiseOpt B₂) 0 + B₂ = 0 := by simp [freshNoiseOpt_def]
    rw [hopt0, zero_pow two_ne_zero, mul_zero]
    exact mul_nonneg (by positivity) (sq_nonneg _)
  have hdist : ∀ m : Fin M, (freshNoiseBlock M N B₂ σ ζStar).dist m =
      (Measure.dirac m).prod (bernoulliStepMeasure 2) := fun _ ↦ rfl
  have hbase := InProblemClassAt.mk (by omega : 0 < M) hH₀ hB.le hσ hprob hmeas_loss hmeas_grad
    hfderiv (fun m x ↦ by
      have hi := integral_dirac_prod_bernoulli m ((freshNoiseBlock M N B₂ σ ζStar).loss x)
      refine ⟨hi.1, ?_⟩
      rw [hdist m, hi.2]; dsimp [freshNoiseBlock]
      rw [integral_bernoulliStepMeasure (by decide : 1 ≤ 2)]; norm_num; ring)
    (fun m ↦ convexOn_coord_quad (div_nonneg hH₀ zero_le_two))
    (fun m ↦ hasLipschitzGrad_coord_quad hH₀ le_rfl)
    (fun m x ↦ by
      have hi := integral_dirac_prod_bernoulli m ((freshNoiseBlock M N B₂ σ ζStar).gradLoss x)
      refine ⟨hi.1, ?_⟩
      rw [hdist m, hi.2, show (fun b : Bool ↦ (freshNoiseBlock M N B₂ σ ζStar).gradLoss x (m, b)) =
          fun b ↦ (H₀ * (x 0 + B₂) + (freshNoiseDelta M ζStar m + σ * (if b then 1 else -1))) •
            e0 from funext fun b ↦ by ext i; simp [freshNoiseBlock, H₀, e0],
        integral_smul_const, integral_bernoulliStepMeasure (by decide : 1 ≤ 2)]
      ext i
      simp only [PiLp.smul_apply, smul_eq_mul, freshNoiseBlock, H₀, e0, mul_one]; norm_num; ring)
    (fun m x ↦ by
      have hi := integral_dirac_prod_bernoulli m (fun z ↦ ‖(freshNoiseBlock M N B₂ σ ζStar).gradLoss
        x z - (freshNoiseBlock M N B₂ σ ζStar).gradF m x‖ ^ 2)
      refine ⟨hi.1, ?_⟩
      have hpt : (fun b : Bool ↦ ‖(freshNoiseBlock M N B₂ σ ζStar).gradLoss x (m, b) -
          (freshNoiseBlock M N B₂ σ ζStar).gradF m x‖ ^ 2) = fun _ ↦ σ ^ 2 := by
        ext b; rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply, Finset.univ_unique,
          Fin.default_eq_zero, Finset.sum_singleton]
        simp only [PiLp.sub_apply, freshNoiseBlock, RCLike.inner_apply, conj_trivial]
        cases b <;> simp <;> ring
      have := isProbabilityMeasure_bernoulliStepMeasure (M := 2) (by decide)
      rw [hdist m, hi.2, hpt, integral_const, probReal_univ, one_smul])
    hmin (norm_freshNoiseOpt hB.le).le
  refine inHeteroSmoothClassAt_iff_inZetaStarTauClassAt.mpr ⟨inZetaStarTauClassAt_iff.mpr
    ⟨hbase, hasOptHeterogeneity_iff.mpr ⟨hζ, ?_⟩,
      hasSecondOrderHeterogeneity_iff.mpr ⟨le_rfl, ?_⟩⟩, hbase.hasLipschitzGrad_globalObj⟩
  · have hrew :
        (fun m : Fin M ↦ ‖(freshNoiseBlock M N B₂ σ ζStar).gradF m (freshNoiseOpt B₂)‖ ^ 2) =
        fun m ↦ (freshNoiseDelta M ζStar m) ^ 2 := by
      ext m; rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply, Finset.univ_unique,
        Fin.default_eq_zero, Finset.sum_singleton]; simp [freshNoiseBlock, freshNoiseOpt_def]
    rw [hrew]; exact (finAvg_freshNoiseDelta_sq_bounds hM ζStar).2
  · intro x y
    have heq : ∀ m : Fin M, (freshNoiseBlock M N B₂ σ ζStar).gradF m x -
        (freshNoiseBlock M N B₂ σ ζStar).gradF m y =
        (freshNoiseBlock M N B₂ σ ζStar).globalGrad x -
          (freshNoiseBlock M N B₂ σ ζStar).globalGrad y := fun m ↦ by
      rw [freshNoiseBlock_globalGrad hM1, freshNoiseBlock_globalGrad hM1]
      ext i; simp [freshNoiseBlock]
    simp [heq]

private def freshNoiseXi (M : ℕ) (σ ζStar : ℝ) (p : FreshStepSample M (Fin M × Bool)) : ℝ :=
  freshNoiseDelta M ζStar p.2.1 + σ * (if p.2.2 then 1 else -1)

private lemma freshNoiseBlock_freshStepLaw_moments {M N : ℕ} (hM : 2 ≤ M) (hN : 1 ≤ N)
    {B₂ σ ζStar : ℝ} (hB : 0 < B₂) (hσ : 0 ≤ σ) (hζ : 0 ≤ ζStar) :
    ∫ p, freshNoiseXi M σ ζStar p ∂((freshNoiseBlock M N B₂ σ ζStar).freshStepLaw) = 0 ∧
      (1 / 3 : ℝ) * (σ + ζStar) ^ 2 ≤
        ∫ p, (freshNoiseXi M σ ζStar p) ^ 2 ∂((freshNoiseBlock M N B₂ σ ζStar).freshStepLaw) := by
  have hP := (inHeteroSmoothClassAt_freshNoiseBlock hM hN hB hσ hζ).inProblemClassAt
  have := hP.isProbabilityMeasure
  have hmean :
      ∫ p, freshNoiseXi M σ ζStar p ∂((freshNoiseBlock M N B₂ σ ζStar).freshStepLaw) = 0 := by
    rw [hP.integral_freshStepLaw_real (fun _ ↦ Integrable.of_finite)]
    have hm_int : ∀ m : Fin M,
        ∫ z, freshNoiseXi M σ ζStar (m, z) ∂((freshNoiseBlock M N B₂ σ ζStar).dist m) =
          freshNoiseDelta M ζStar m := fun m ↦ by
      dsimp [freshNoiseBlock]
      rw [(integral_dirac_prod_bernoulli m (fun z ↦ freshNoiseXi M σ ζStar (m, z))).2]
      simp only [freshNoiseXi]
      rw [integral_bernoulliStepMeasure (by decide : 1 ≤ 2)]; norm_num; ring
    simp_rw [hm_int, finAvg_freshNoiseDelta]
  refine ⟨hmean, ?_⟩
  rw [hP.integral_freshStepLaw_real (fun _ ↦ Integrable.of_finite)]
  have hm_sq : ∀ m : Fin M,
      ∫ z, (freshNoiseXi M σ ζStar (m, z)) ^ 2 ∂((freshNoiseBlock M N B₂ σ ζStar).dist m) =
        (freshNoiseDelta M ζStar m) ^ 2 + σ ^ 2 := fun m ↦ by
    dsimp [freshNoiseBlock]
    rw [(integral_dirac_prod_bernoulli m (fun z ↦ (freshNoiseXi M σ ζStar (m, z)) ^ 2)).2]
    simp only [freshNoiseXi]
    rw [integral_bernoulliStepMeasure (by decide : 1 ≤ 2)]; norm_num; ring
  have : Nonempty (Fin M) := Fin.pos_iff_nonempty.mp (by omega : 1 ≤ M)
  simp_rw [hm_sq, finAvg_add, finAvg_const]
  have hlb := (finAvg_freshNoiseDelta_sq_bounds hM ζStar).1
  nlinarith [sq_nonneg (σ - ζStar), sq_nonneg σ]

private lemma freshSGD_freshNoiseBlock_err {M N : ℕ} (B₂ σ ζStar η : ℝ)
    (ω : FreshHist M (Fin M × Bool) N) :
    ∀ (t : ℕ) (ht : t ≤ N),
      freshSGD (freshNoiseBlock M N B₂ σ ζStar) η t (freshHistPrefix ht ω) 0 + B₂ =
        B₂ * (1 - η * freshNoiseH0 N B₂ σ ζStar) ^ t -
          η * ∑ r : Fin N, if r.1 < t then (1 - η * freshNoiseH0 N B₂ σ ζStar) ^ (t - 1 - r.1) *
            freshNoiseXi M σ ζStar (ω r) else 0
  | 0, _ => by simp [freshSGD_zero]
  | t + 1, ht => by
    have ht' : t ≤ N := Nat.le_of_succ_le ht
    have ht_lt : t < N := ht
    have hinit : Fin.init (freshHistPrefix ht ω) = freshHistPrefix ht' ω :=
      funext fun j ↦ by simp only [Fin.init, freshHistPrefix_apply]; rfl
    have hlast : (freshHistPrefix ht ω) (Fin.last t) = ω ⟨t, ht_lt⟩ := by
      rw [freshHistPrefix_apply]; rfl
    have ih := freshSGD_freshNoiseBlock_err B₂ σ ζStar η ω t ht'
    have hgl : (freshNoiseBlock M N B₂ σ ζStar).gradLoss = fun x z ↦ WithLp.toLp 2 (fun _ : Fin 1 ↦
        freshNoiseH0 N B₂ σ ζStar * (x 0 + B₂) +
          (freshNoiseDelta M ζStar z.1 + σ * (if z.2 then 1 else -1))) := rfl
    rw [freshSGD_succ, hinit, hlast, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, hgl]
    let a := 1 - η * freshNoiseH0 N B₂ σ ζStar
    rw [show (freshSGD (freshNoiseBlock M N B₂ σ ζStar) η t (freshHistPrefix ht' ω) 0 -
          η * (freshNoiseH0 N B₂ σ ζStar *
            (freshSGD (freshNoiseBlock M N B₂ σ ζStar) η t (freshHistPrefix ht' ω) 0 + B₂) +
            (freshNoiseDelta M ζStar (ω ⟨t, ht_lt⟩).2.1 +
              σ * (if (ω ⟨t, ht_lt⟩).2.2 then 1 else -1)))) + B₂ =
        a * (freshSGD (freshNoiseBlock M N B₂ σ ζStar) η t (freshHistPrefix ht' ω) 0 + B₂) -
          η * freshNoiseXi M σ ζStar (ω ⟨t, ht_lt⟩) by dsimp only [a, freshNoiseXi]; ring, ih]
    have hsum_split :
        ∑ r : Fin N, (if r.1 < t + 1 then a ^ (t + 1 - 1 - r.1) *
            freshNoiseXi M σ ζStar (ω r) else 0) =
          freshNoiseXi M σ ζStar (ω ⟨t, ht_lt⟩) + a * ∑ r : Fin N,
            (if r.1 < t then a ^ (t - 1 - r.1) * freshNoiseXi M σ ζStar (ω r) else 0) := by
      rw [Finset.mul_sum,
        ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (⟨t, ht_lt⟩ : Fin N)),
        ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (⟨t, ht_lt⟩ : Fin N))]
      have ht_self : (⟨t, ht_lt⟩ : Fin N).1 < t + 1 := Nat.lt_succ_self t
      have ht_not : ¬ ((⟨t, ht_lt⟩ : Fin N).1 < t) := Nat.lt_irrefl t
      simp only [ht_self, ↓reduceIte, ht_not, Nat.add_sub_cancel, Nat.sub_self, pow_zero, one_mul,
        mul_zero, zero_add]
      congr 1
      refine Finset.sum_congr rfl fun r hr ↦ ?_
      have hne : r.1 ≠ t := fun h ↦ (Finset.ne_of_mem_erase hr) (Fin.ext h)
      by_cases hlt : r.1 < t
      · rw [ite_eq_left_iff.mpr (fun h ↦ absurd (by omega : r.1 < t + 1) h),
          ite_eq_left_iff.mpr (fun h ↦ absurd hlt h),
          show t - r.1 = (t - 1 - r.1) + 1 by omega, pow_succ']
        ring
      · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (by omega : ¬ r.1 < t + 1)),
          ite_eq_right_iff.mpr (fun h ↦ absurd h hlt), mul_zero]
    rw [hsum_split, pow_succ]; dsimp only [a]; ring

private lemma freshSGDOutput_freshNoiseBlock_err {M N : ℕ} (hN : 1 ≤ N) (B₂ σ ζStar η : ℝ)
    (ω : FreshHist M (Fin M × Bool) N) :
    let a := 1 - η * freshNoiseH0 N B₂ σ ζStar
    freshSGDOutput (freshNoiseBlock M N B₂ σ ζStar) N η ω 0 + B₂ =
      B₂ * ((N : ℝ)⁻¹ * ∑ t ∈ Finset.range N, a ^ t) -
        ∑ r : Fin N, ((N : ℝ)⁻¹ * η * ∑ ℓ ∈ Finset.range (N - (r.1 + 1)), a ^ ℓ) *
          freshNoiseXi M σ ζStar (ω r) := by
  intro a
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  let eval0 : EuclideanSpace ℝ (Fin 1) →+ ℝ :=
    { toFun := fun v ↦ v 0, map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
  have hev : ∀ v : EuclideanSpace ℝ (Fin 1), v 0 = eval0 v := fun _ ↦ rfl
  have hlhs : freshSGDOutput (freshNoiseBlock M N B₂ σ ζStar) N η ω 0 + B₂ =
      (N : ℝ)⁻¹ * ∑ s : Fin N,
        (freshSGD (freshNoiseBlock M N B₂ σ ζStar) η s.1 (freshHistPrefix s.2.le ω) 0 + B₂) := by
    rw [freshSGDOutput_def, finAvgVec_def, Fintype.card_fin, PiLp.smul_apply, smul_eq_mul,
      hev (∑ s : Fin N, _), map_sum eval0]
    simp_rw [← hev]
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_add, ← mul_assoc, inv_mul_cancel₀ hN_pos.ne', one_mul]
  rw [hlhs, Finset.sum_congr rfl (fun s _ ↦ freshSGD_freshNoiseBlock_err B₂ σ ζStar η ω s.1 s.2.le),
    Finset.sum_sub_distrib, mul_sub, ← Finset.mul_sum, ← Finset.mul_sum]
  have h1 : (N : ℝ)⁻¹ * (B₂ * ∑ s : Fin N, a ^ s.1) =
      B₂ * ((N : ℝ)⁻¹ * ∑ t ∈ Finset.range N, a ^ t) := by
    rw [Fin.sum_univ_eq_sum_range (fun t ↦ a ^ t) N]; ring
  have h2 : (N : ℝ)⁻¹ * (η * ∑ s : Fin N, ∑ r : Fin N,
        if r.1 < s.1 then a ^ (s.1 - 1 - r.1) * freshNoiseXi M σ ζStar (ω r) else 0) =
      ∑ r : Fin N, ((N : ℝ)⁻¹ * η * ∑ ℓ ∈ Finset.range (N - (r.1 + 1)), a ^ ℓ) *
        freshNoiseXi M σ ζStar (ω r) := by
    rw [Finset.sum_comm, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    have hinner : ∑ s : Fin N,
        (if r.1 < s.1 then a ^ (s.1 - 1 - r.1) * freshNoiseXi M σ ζStar (ω r) else 0) =
        (∑ ℓ ∈ Finset.range (N - (r.1 + 1)), a ^ ℓ) * freshNoiseXi M σ ζStar (ω r) := by
      rw [Fin.sum_univ_eq_sum_range
          (fun s ↦ if r.1 < s then a ^ (s - 1 - r.1) * freshNoiseXi M σ ζStar (ω r) else 0) N,
        congrArg Finset.range (by omega : N = (r.1 + 1) + (N - (r.1 + 1))), Finset.sum_range_add,
        Finset.sum_eq_zero (fun s hs ↦ ite_eq_right_iff.mpr fun h ↦
          absurd h (by have := Finset.mem_range.mp hs; omega)),
        zero_add, Finset.sum_mul]
      refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd (by omega : r.1 < r.1 + 1 + ℓ) h),
        show r.1 + 1 + ℓ - 1 - r.1 = ℓ by omega]
    rw [hinner]; ring
  dsimp only [a] at h1 h2 ⊢
  rw [h1, h2]

private lemma pi_affine_sq_integral {Ω : Type*} [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    {ν : Measure Ω} [IsProbabilityMeasure ν] [Finite Ω] {N : ℕ} {ξ : Ω → ℝ}
    (hξ : ∫ x, ξ x ∂ν = 0) (m₀ : ℝ) (w : Fin N → ℝ) :
    ∫ ω : Fin N → Ω, (m₀ - ∑ r : Fin N, w r * ξ (ω r)) ^ 2 ∂(Measure.pi fun _ : Fin N ↦ ν) =
      m₀ ^ 2 + (∫ x, (ξ x) ^ 2 ∂ν) * ∑ r : Fin N, (w r) ^ 2 := by
  let μ := Measure.pi fun _ : Fin N ↦ ν
  have : IsProbabilityMeasure μ := inferInstance
  have hsingle : ∀ r : Fin N, ∫ ω : Fin N → Ω, ξ (ω r) ∂μ = 0 := fun r ↦ by
    rw [show (fun ω : Fin N → Ω ↦ ξ (ω r)) = fun ω ↦ ∏ i : Fin N, (if i = r then ξ (ω i) else 1)
        from funext fun ω ↦ by
          rw [Finset.prod_eq_single r (fun i _ hi ↦ by simp [hi])
            (fun h ↦ absurd (Finset.mem_univ r) h)]; simp,
      integral_fintype_prod_eq_prod (𝕜 := ℝ) (fun i x ↦ if i = r then ξ x else 1)]
    exact Finset.prod_eq_zero (Finset.mem_univ r) (by simp [hξ])
  have hoff : ∀ r s : Fin N, r ≠ s → ∫ ω : Fin N → Ω, ξ (ω r) * ξ (ω s) ∂μ = 0 :=
    fun r s hrs ↦ by
      rw [show (fun ω : Fin N → Ω ↦ ξ (ω r) * ξ (ω s)) =
          fun ω ↦ ∏ i : Fin N, (if i = r then ξ (ω i) else if i = s then ξ (ω i) else 1) from
        funext fun ω ↦ by
          rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ r),
            ← Finset.mul_prod_erase (Finset.univ.erase r) _
              (Finset.mem_erase.mpr ⟨hrs.symm, Finset.mem_univ s⟩)]
          simp only [↓reduceIte, hrs.symm]
          rw [Finset.prod_eq_one (fun i hi ↦ by
            have hi1 : i ≠ r := (Finset.mem_erase.mp (Finset.mem_of_mem_erase hi)).1
            have hi2 : i ≠ s := (Finset.mem_erase.mp hi).1
            simp [hi1, hi2]), mul_one],
        integral_fintype_prod_eq_prod (𝕜 := ℝ)
          (fun i x ↦ if i = r then ξ x else if i = s then ξ x else 1)]
      exact Finset.prod_eq_zero (Finset.mem_univ r) (by simp [hξ])
  have hdiag : ∀ r : Fin N, ∫ ω : Fin N → Ω, (ξ (ω r)) ^ 2 ∂μ = ∫ x, (ξ x) ^ 2 ∂ν := fun r ↦ by
    rw [show (fun ω : Fin N → Ω ↦ (ξ (ω r)) ^ 2) =
        fun ω ↦ ∏ i : Fin N, (if i = r then (ξ (ω i)) ^ 2 else 1) from funext fun ω ↦ by
          rw [Finset.prod_eq_single r (fun i _ hi ↦ by simp [hi])
            (fun h ↦ absurd (Finset.mem_univ r) h)]; simp,
      integral_fintype_prod_eq_prod (𝕜 := ℝ) (fun i x ↦ if i = r then (ξ x) ^ 2 else 1),
      Finset.prod_eq_single r (fun i _ hi ↦ by simp [hi])
        (fun h ↦ absurd (Finset.mem_univ r) h)]
    simp
  have hexp : (fun ω : Fin N → Ω ↦ (m₀ - ∑ r : Fin N, w r * ξ (ω r)) ^ 2) =
      fun ω ↦ (m₀ ^ 2 - 2 * m₀ * ∑ r : Fin N, w r * ξ (ω r)) +
        ∑ r : Fin N, ∑ s : Fin N, (w r * w s) * (ξ (ω r) * ξ (ω s)) := by
    ext ω
    have hS : (∑ r : Fin N, w r * ξ (ω r)) ^ 2 =
        ∑ r : Fin N, ∑ s : Fin N, (w r * w s) * (ξ (ω r) * ξ (ω s)) := by
      rw [sq, Finset.sum_mul]; simp_rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun s _ ↦ by ring
    rw [sub_sq, hS]
  rw [hexp, integral_add Integrable.of_finite Integrable.of_finite,
    integral_sub (integrable_const _) Integrable.of_finite, integral_const, probReal_univ, one_smul,
    integral_const_mul, integral_finsetSum _ fun _ _ ↦ Integrable.of_finite,
    Finset.sum_eq_zero (fun r _ ↦ by rw [integral_const_mul, hsingle r, mul_zero]),
    mul_zero, sub_zero, integral_finsetSum _ fun _ _ ↦ Integrable.of_finite]
  congr 1; rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [integral_finsetSum _ fun _ _ ↦ Integrable.of_finite,
    ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ r),
    Finset.sum_eq_zero (fun s hs ↦ by
      rw [integral_const_mul, hoff r s (Finset.ne_of_mem_erase hs).symm, mul_zero]),
    add_zero, integral_const_mul,
    show (fun ω : Fin N → Ω ↦ ξ (ω r) * ξ (ω r)) = fun ω ↦ (ξ (ω r)) ^ 2 from
      funext fun ω ↦ (sq (ξ (ω r))).symm, hdiag r]
  ring

/-- **Lemma 21**: for every `2 ≤ M`, `1 ≤ N`, `0 < B₂`,
`0 ≤ σ`, `0 ≤ ζStar`, and **every** constant stepsize `η > 0`, fresh-sample SGD on
`freshNoiseBlock M N B₂ σ ζStar` satisfies
`(1 / 1000) * (σ + ζStar) * B₂ / √N ≤ \mathbb{E}[F_{\mathrm{noise}}(\bar{x}_N) - F(x^\star)]`. -/
theorem freshNoiseBlock_lower_bound {M N : ℕ} (hM : 2 ≤ M) (hN : 1 ≤ N) {B₂ σ ζStar η : ℝ}
    (hB : 0 < B₂) (hσ : 0 ≤ σ) (hζ : 0 ≤ ζStar) (hη : 0 < η) :
    (1 / 1000 : ℝ) * (σ + ζStar) * B₂ / Real.sqrt (N : ℝ) ≤
      ∫ ω, ((freshNoiseBlock M N B₂ σ ζStar).globalObj
          (freshSGDOutput (freshNoiseBlock M N B₂ σ ζStar) N η ω) -
          (freshNoiseBlock M N B₂ σ ζStar).globalObj (freshNoiseOpt B₂))
        ∂((freshNoiseBlock M N B₂ σ ζStar).freshHistLaw N) := by
  have hM1 : 1 ≤ M := by omega
  have hP := (inHeteroSmoothClassAt_freshNoiseBlock hM hN hB hσ hζ).inProblemClassAt
  by_cases hσζ0 : σ + ζStar = 0
  · rw [show (1 / 1000 : ℝ) * (σ + ζStar) * B₂ / Real.sqrt (N : ℝ) = 0 by rw [hσζ0]; ring]
    exact integral_nonneg fun ω ↦ hP.sub_globalObj_xStar_nonneg _
  have hσζ_pos : 0 < σ + ζStar := lt_of_le_of_ne (add_nonneg hσ hζ) (Ne.symm hσζ0)
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hsqrtN_pos : 0 < Real.sqrt (N : ℝ) := Real.sqrt_pos.mpr hN_pos
  let H₀ := freshNoiseH0 N B₂ σ ζStar
  have hH₀_pos : 0 < H₀ := div_pos hσζ_pos (mul_pos hB hsqrtN_pos)
  let a := 1 - η * H₀
  let m₀ := B₂ * ((N : ℝ)⁻¹ * ∑ t ∈ Finset.range N, a ^ t)
  let w : Fin N → ℝ := fun r ↦ (N : ℝ)⁻¹ * η * ∑ ℓ ∈ Finset.range (N - (r.1 + 1)), a ^ ℓ
  have hmom := freshNoiseBlock_freshStepLaw_moments hM hN hB hσ hζ
  have heval :
      ∫ ω, ((freshNoiseBlock M N B₂ σ ζStar).globalObj
          (freshSGDOutput (freshNoiseBlock M N B₂ σ ζStar) N η ω) -
          (freshNoiseBlock M N B₂ σ ζStar).globalObj (freshNoiseOpt B₂))
        ∂((freshNoiseBlock M N B₂ σ ζStar).freshHistLaw N) =
        (H₀ / 2) * (m₀ ^ 2 +
          (∫ p, (freshNoiseXi M σ ζStar p) ^ 2 ∂((freshNoiseBlock M N B₂ σ ζStar).freshStepLaw)) *
            ∑ r : Fin N, (w r) ^ 2) := by
    have hpt : (fun ω : FreshHist M (Fin M × Bool) N ↦
        (freshNoiseBlock M N B₂ σ ζStar).globalObj
          (freshSGDOutput (freshNoiseBlock M N B₂ σ ζStar) N η ω) -
          (freshNoiseBlock M N B₂ σ ζStar).globalObj (freshNoiseOpt B₂)) =
        fun ω ↦ (H₀ / 2) * (m₀ - ∑ r : Fin N, w r * freshNoiseXi M σ ζStar (ω r)) ^ 2 := by
      ext ω
      rw [freshNoiseBlock_globalObj hM1, freshNoiseBlock_globalObj hM1]
      have hopt0 : (freshNoiseOpt B₂) 0 + B₂ = 0 := by simp [freshNoiseOpt_def]
      rw [hopt0, zero_pow two_ne_zero, mul_zero, sub_zero,
        freshSGDOutput_freshNoiseBlock_err hN B₂ σ ζStar η ω]
    have := hP.isProbabilityMeasure_freshStepLaw
    rw [hpt, integral_const_mul, ProblemInstance.freshHistLaw_def]
    exact congrArg ((H₀ / 2) * ·) (pi_affine_sq_integral hmom.1 m₀ w)
  rw [heval]
  have htarget_eq : (σ + ζStar) * B₂ / Real.sqrt (N : ℝ) = H₀ * B₂ ^ 2 := by
    dsimp only [H₀]; rw [freshNoiseH0_def]; field_simp [hB.ne', hsqrtN_pos.ne']
  have htarget_eq2 : (σ + ζStar) ^ 2 = H₀ ^ 2 * B₂ ^ 2 * (N : ℝ) := by
    have h1 : σ + ζStar = H₀ * B₂ * Real.sqrt (N : ℝ) := by
      dsimp only [H₀]; rw [freshNoiseH0_def]; field_simp [hB.ne', hsqrtN_pos.ne']
    rw [h1, mul_pow, mul_pow, Real.sq_sqrt hN_pos.le]
  rcases Nat.eq_or_lt_of_le hN with rfl | hN2
  · have hm0_eq : m₀ = B₂ := by simp [m₀]
    have hvar_nn : 0 ≤ (H₀ / 2) * ((∫ p, (freshNoiseXi M σ ζStar p) ^ 2
        ∂((freshNoiseBlock M 1 B₂ σ ζStar).freshStepLaw)) * ∑ r : Fin 1, (w r) ^ 2) :=
      mul_nonneg (by positivity) (mul_nonneg (integral_nonneg fun _ ↦ sq_nonneg _)
        (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
    have hHB2 : 0 < H₀ * B₂ ^ 2 := mul_pos hH₀_pos (sq_pos_of_pos hB)
    rw [hm0_eq, show (1 / 1000 : ℝ) * (σ + ζStar) * B₂ / Real.sqrt ((1 : ℕ) : ℝ) =
        (1 / 1000 : ℝ) * ((σ + ζStar) * B₂ / Real.sqrt ((1 : ℕ) : ℝ)) by ring, htarget_eq,
      mul_add]
    linarith only [hvar_nn, hHB2]
  let x := η * H₀
  have hx_pos : 0 < x := mul_pos hη hH₀_pos
  have hvar_ge : ((σ + ζStar) * B₂ / Real.sqrt (N : ℝ)) * (1 / 6 : ℝ) *
        ((N : ℝ)⁻¹ * ∑ ℓ ∈ Finset.range (N - 1), (1 - a ^ (ℓ + 1)) ^ 2) ≤
      (H₀ / 2) * ((∫ p, (freshNoiseXi M σ ζStar p) ^ 2
        ∂((freshNoiseBlock M N B₂ σ ζStar).freshStepLaw)) * ∑ r : Fin N, (w r) ^ 2) := by
    have hsum_w : ∑ r : Fin N, (w r) ^ 2 =
        (η ^ 2 / (N : ℝ) ^ 2) *
          ∑ ℓ ∈ Finset.range (N - 1), (∑ j ∈ Finset.range (ℓ + 1), a ^ j) ^ 2 := by
      rw [show ∑ r : Fin N, (w r) ^ 2 = (η ^ 2 / (N : ℝ) ^ 2) *
          ∑ r : Fin N, (∑ j ∈ Finset.range (N - (r.1 + 1)), a ^ j) ^ 2 by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun r _ ↦ by dsimp only [w]; ring]
      congr 1
      rw [Fin.sum_univ_eq_sum_range
          (fun r : ℕ ↦ (∑ j ∈ Finset.range (N - (r + 1)), a ^ j) ^ 2) N,
        congrArg Finset.range (by omega : N = (N - 1) + 1), Finset.sum_range_succ,
        show (∑ j ∈ Finset.range (N - (N - 1 + 1)), a ^ j) ^ 2 = 0 by
          rw [show N - (N - 1 + 1) = 0 by omega]; simp,
        add_zero, ← Finset.sum_range_reflect
          (fun ℓ ↦ (∑ j ∈ Finset.range (ℓ + 1), a ^ j) ^ 2) (N - 1)]
      refine Finset.sum_congr rfl fun r hr ↦ ?_
      have hr_lt := Finset.mem_range.mp hr
      rw [show N - 1 - 1 - r + 1 = N - (r + 1) by omega]
    have hgeom : x ^ 2 * ∑ ℓ ∈ Finset.range (N - 1), (∑ j ∈ Finset.range (ℓ + 1), a ^ j) ^ 2 =
        ∑ ℓ ∈ Finset.range (N - 1), (1 - a ^ (ℓ + 1)) ^ 2 := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
      rw [← mul_pow, show x = 1 - a by dsimp only [a]; ring, mul_comm, geom_sum_mul_neg]
    have hpref : (H₀ / 2) * ((1 / 3 : ℝ) * (σ + ζStar) ^ 2) * (η ^ 2 / (N : ℝ) ^ 2) *
          ∑ ℓ ∈ Finset.range (N - 1), (∑ j ∈ Finset.range (ℓ + 1), a ^ j) ^ 2 =
        ((σ + ζStar) * B₂ / Real.sqrt (N : ℝ)) * (1 / 6 : ℝ) *
          ((N : ℝ)⁻¹ * ∑ ℓ ∈ Finset.range (N - 1), (1 - a ^ (ℓ + 1)) ^ 2) := by
      rw [← hgeom, htarget_eq, htarget_eq2]; dsimp only [x]
      field_simp [hH₀_pos.ne', hN_pos.ne']; ring
    rw [← hpref, hsum_w]
    have hsum_nn : 0 ≤ (η ^ 2 / (N : ℝ) ^ 2) *
        ∑ ℓ ∈ Finset.range (N - 1), (∑ j ∈ Finset.range (ℓ + 1), a ^ j) ^ 2 :=
      mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    have hmul := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hmom.2 hsum_nn)
      (by positivity : 0 ≤ H₀ / 2)
    linarith
  have hm0_sq_nn : 0 ≤ (H₀ / 2) * m₀ ^ 2 := mul_nonneg (by positivity) (sq_nonneg _)
  have hvar_nn : 0 ≤ (H₀ / 2) * ((∫ p, (freshNoiseXi M σ ζStar p) ^ 2
      ∂((freshNoiseBlock M N B₂ σ ζStar).freshStepLaw)) * ∑ r : Fin N, (w r) ^ 2) :=
    mul_nonneg (by positivity) (mul_nonneg (integral_nonneg fun _ ↦ sq_nonneg _)
      (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
  have hR_pos : 0 < (σ + ζStar) * B₂ / Real.sqrt (N : ℝ) := by positivity
  rw [show (1 / 1000 : ℝ) * (σ + ζStar) * B₂ / Real.sqrt (N : ℝ) =
      (1 / 1000 : ℝ) * ((σ + ζStar) * B₂ / Real.sqrt (N : ℝ)) by ring, mul_add]
  by_cases hreg1 : x ≤ 1 / (2 * (N : ℝ))
  · have h2N_le : 1 / (2 * (N : ℝ)) ≤ 1 :=
      (div_le_one (by positivity)).mpr (by linarith [show (1 : ℝ) ≤ N by exact_mod_cast hN])
    have ha0 : 0 ≤ a := by dsimp only [a]; linarith
    have ha1 : a ≤ 1 := by dsimp only [a]; linarith
    have hterm_ge : ∀ t ∈ Finset.range N, (1 / 2 : ℝ) ≤ a ^ t := fun t ht ↦ by
      have hbern := one_add_mul_sub_le_pow (by linarith : (-1 : ℝ) ≤ 1 - 1 / (2 * (N : ℝ))) N
      rw [show 1 + (N : ℝ) * ((1 - 1 / (2 * (N : ℝ))) - 1) = 1 / 2 by
        field_simp [hN_pos.ne']; ring] at hbern
      exact hbern.trans ((pow_le_pow_left₀ (by linarith) (by dsimp only [a]; linarith) N).trans
        (pow_le_pow_of_le_one ha0 ha1 (Finset.mem_range.mp ht).le))
    have hm0_ge : B₂ / 2 ≤ m₀ := by
      have hsum : (N : ℝ) / 2 ≤ ∑ t ∈ Finset.range N, a ^ t :=
        (by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring :
          (N : ℝ) / 2 = ∑ _t ∈ Finset.range N, (1 / 2 : ℝ)).trans_le (Finset.sum_le_sum hterm_ge)
      have havg : 1 / 2 ≤ (N : ℝ)⁻¹ * ∑ t ∈ Finset.range N, a ^ t := by
        have h1 := mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hN_pos.le)
        rwa [show (N : ℝ)⁻¹ * ((N : ℝ) / 2) = 1 / 2 by field_simp [hN_pos.ne']] at h1
      dsimp only [m₀]
      exact (mul_le_mul_of_nonneg_left havg hB.le).trans_eq' (by ring)
    have hm0_sq : B₂ ^ 2 / 4 ≤ m₀ ^ 2 := by nlinarith only [hB, hm0_ge]
    have hmean_lb : (1 / 8 : ℝ) * ((σ + ζStar) * B₂ / Real.sqrt (N : ℝ)) ≤ (H₀ / 2) * m₀ ^ 2 := by
      rw [htarget_eq]
      exact (mul_le_mul_of_nonneg_left hm0_sq (by positivity : 0 ≤ H₀ / 2)).trans_eq' (by ring)
    linarith only [hR_pos, hmean_lb, hvar_nn]
  · push Not at hreg1
    by_cases hreg2 : x ≤ 1
    · have ha0 : 0 ≤ a := by dsimp only [a]; linarith
      let S := Finset.Ico ((N - 1) / 2) (N - 1)
      have hS_sub : S ⊆ Finset.range (N - 1) :=
        fun _ hℓ ↦ Finset.mem_range.mpr (Finset.mem_Ico.mp hℓ).2
      have hterm : ∀ ℓ ∈ S, (1 / 25 : ℝ) ≤ (1 - a ^ (ℓ + 1)) ^ 2 := fun ℓ hℓ ↦ by
        have hℓ_ge := (Finset.mem_Ico.mp hℓ).1
        have h2ℓ : (N : ℝ) ≤ 2 * ((ℓ : ℝ) + 1) := by exact_mod_cast (by omega : N ≤ 2 * (ℓ + 1))
        have hxℓ : 1 / 4 ≤ x * ((ℓ : ℝ) + 1) :=
          (by field_simp [hN_pos.ne']; ring :
              (1 / 4 : ℝ) = (1 / (2 * (N : ℝ))) * ((N : ℝ) / 2)).trans_le
            ((mul_le_mul_of_nonneg_right hreg1.le (by positivity)).trans
              (mul_le_mul_of_nonneg_left (by linarith) hx_pos.le))
        have ha_exp : a ≤ Real.exp (-x) := by
          have he := Real.add_one_le_exp (-x)
          rwa [show (-x) + 1 = a by dsimp only [a]; ring] at he
        have hpow_exp : a ^ (ℓ + 1) ≤ Real.exp (-(1 / 4 : ℝ)) :=
          (pow_le_pow_left₀ ha0 ha_exp (ℓ + 1)).trans_eq
            (Real.exp_nat_mul (-x) (ℓ + 1)).symm |>.trans
            (Real.exp_le_exp.mpr (by push_cast; linarith))
        have hexp_le : Real.exp (-(1 / 4 : ℝ)) ≤ 4 / 5 := by
          have h54 : (5 / 4 : ℝ) ≤ Real.exp (1 / 4) := by linarith [Real.add_one_le_exp (1 / 4 : ℝ)]
          rw [Real.exp_neg]; exact (inv_anti₀ (by norm_num) h54).trans_eq (by norm_num)
        have h1_sub : 1 / 5 ≤ 1 - a ^ (ℓ + 1) := by linarith [hpow_exp.trans hexp_le]
        nlinarith only [h1_sub]
      have hcard_r : (N : ℝ) / 3 ≤ (S.card : ℝ) := by
        have : (N : ℝ) ≤ 3 * (S.card : ℝ) := by
          exact_mod_cast (by rw [Nat.card_Ico]; omega : N ≤ 3 * S.card)
        linarith
      have hsum_ge : (1 / 75 : ℝ) ≤
          (N : ℝ)⁻¹ * ∑ ℓ ∈ Finset.range (N - 1), (1 - a ^ (ℓ + 1)) ^ 2 := by
        have hs : (S.card : ℝ) * (1 / 25 : ℝ) ≤
            ∑ ℓ ∈ Finset.range (N - 1), (1 - a ^ (ℓ + 1)) ^ 2 :=
          (by rw [Finset.sum_const, nsmul_eq_mul] : (S.card : ℝ) * (1 / 25 : ℝ) =
              ∑ _ℓ ∈ S, (1 / 25 : ℝ)).trans_le
            ((Finset.sum_le_sum hterm).trans
              (Finset.sum_le_sum_of_subset_of_nonneg hS_sub fun _ _ _ ↦ sq_nonneg _))
        have hmul := mul_le_mul_of_nonneg_left hs (inv_nonneg.mpr hN_pos.le)
        have h3 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hcard_r
          (by norm_num : (0 : ℝ) ≤ 1 / 25)) (inv_nonneg.mpr hN_pos.le)
        rw [show (N : ℝ)⁻¹ * ((N : ℝ) / 3 * (1 / 25 : ℝ)) = 1 / 75 by
          field_simp [hN_pos.ne']; ring] at h3
        exact h3.trans hmul
      have hm := mul_le_mul_of_nonneg_left hsum_ge
        (mul_nonneg hR_pos.le (by norm_num : (0 : ℝ) ≤ 1 / 6))
      have hsc : (1 / 1000 : ℝ) * ((σ + ζStar) * B₂ / Real.sqrt (N : ℝ)) ≤
          ((σ + ζStar) * B₂ / Real.sqrt (N : ℝ)) * (1 / 6) * (1 / 75) := by linarith only [hR_pos]
      linarith only [hsc, hm, hvar_ge, hm0_sq_nn]
    · push Not at hreg2
      have ha_neg : a < 0 := by dsimp only [a]; linarith
      let S := (Finset.range (N / 2)).image (fun k ↦ 2 * k)
      have hS_sub : S ⊆ Finset.range (N - 1) := fun ℓ hℓ ↦ by
        rcases Finset.mem_image.mp hℓ with ⟨k, hk, rfl⟩
        exact Finset.mem_range.mpr (by have := Finset.mem_range.mp hk; omega)
      have hterm : ∀ ℓ ∈ S, (1 : ℝ) ≤ (1 - a ^ (ℓ + 1)) ^ 2 := fun ℓ hℓ ↦ by
        rcases Finset.mem_image.mp hℓ with ⟨k, _, rfl⟩
        have hodd : a ^ (2 * k + 1) ≤ 0 := by
          rw [pow_succ, pow_mul]
          exact mul_nonpos_of_nonneg_of_nonpos (pow_nonneg (sq_nonneg a) k) ha_neg.le
        nlinarith only [hodd]
      have hSc : S.card = N / 2 := by
        rw [Finset.card_image_of_injective _ (fun a b hab ↦ by omega), Finset.card_range]
      have hcard_r : (N : ℝ) / 3 ≤ (S.card : ℝ) := by
        have : (N : ℝ) ≤ 3 * (S.card : ℝ) := by exact_mod_cast (by rw [hSc]; omega : N ≤ 3 * S.card)
        linarith
      have hsum_ge : (1 / 3 : ℝ) ≤
          (N : ℝ)⁻¹ * ∑ ℓ ∈ Finset.range (N - 1), (1 - a ^ (ℓ + 1)) ^ 2 := by
        have hs : (S.card : ℝ) ≤ ∑ ℓ ∈ Finset.range (N - 1), (1 - a ^ (ℓ + 1)) ^ 2 :=
          (by rw [Finset.sum_const, nsmul_eq_mul, mul_one] :
              (S.card : ℝ) = ∑ _ℓ ∈ S, (1 : ℝ)).trans_le
            ((Finset.sum_le_sum hterm).trans
              (Finset.sum_le_sum_of_subset_of_nonneg hS_sub fun _ _ _ ↦ sq_nonneg _))
        have hmul := mul_le_mul_of_nonneg_left hs (inv_nonneg.mpr hN_pos.le)
        have h3 := mul_le_mul_of_nonneg_left hcard_r (inv_nonneg.mpr hN_pos.le)
        rw [show (N : ℝ)⁻¹ * ((N : ℝ) / 3) = 1 / 3 by field_simp [hN_pos.ne']] at h3
        exact h3.trans hmul
      have hm := mul_le_mul_of_nonneg_left hsum_ge
        (mul_nonneg hR_pos.le (by norm_num : (0 : ℝ) ≤ 1 / 6))
      have hsc : (1 / 1000 : ℝ) * ((σ + ζStar) * B₂ / Real.sqrt (N : ℝ)) ≤
          ((σ + ζStar) * B₂ / Real.sqrt (N : ℝ)) * (1 / 6) * (1 / 3) := by linarith only [hR_pos]
      linarith only [hsc, hm, hvar_ge, hm0_sq_nn]

end NoiseBlock

/-! ### 4. Case 1 Erratum and Sharp Repaired Theorems 5 & 11 -/

section ErrataAndSharpTheorems

/-- **Case 1 Erratum (`\label{thm:fresh_sgd_heterogeneous_lb_informal}`,
`neurips_2026.tex:975–991, 4413–4466`)**:
for any claimed constant `c > 0`, choosing `σ = (2 / c) * H * B * √(T * M)` makes **every**
instance `P ∈ \mathcal{P}_{\zeta_\star, \tau}^{H, \hat{H}, B, \sigma}` drop strictly below the
uncapped Theorems 5 & 11 lower bound at some constant stepsize `η > 0`, by the `(H / 2) B ^ 2`
small-stepsize cap. -/
theorem exists_counterexample_freshSGD_theorem5_and_11
    {M T d : ℕ} {𝒵 : Type*} [MeasurableSpace 𝒵]
    {P : ProblemInstance M d 𝒵} {H Hhat B ζStar τ c : ℝ} {xStar : EuclideanSpace ℝ (Fin d)}
    (hM : 1 ≤ M) (hT : 1 ≤ T) (hH : 0 < H) (hB : 0 < B) (hc : 0 < c)
    (h : InHeteroSmoothClassAt P H Hhat B ((2 / c) * H * B * Real.sqrt ((T * M : ℕ) : ℝ))
      ζStar τ xStar) :
    (⨅ η : Ioi (0 : ℝ),
      ∫ ω, (P.globalObj (freshSGDOutput P (T * M) η.1 ω) - P.globalObj xStar)
        ∂(P.freshHistLaw (T * M))) <
        c * (Hhat * B ^ 2 / ((T * M : ℕ) : ℝ) +
          ((2 / c) * H * B * Real.sqrt ((T * M : ℕ) : ℝ) + ζStar) * B /
            Real.sqrt ((T * M : ℕ) : ℝ)) ∧
    ∃ η > 0,
      ∫ ω, (P.globalObj (freshSGDOutput P (T * M) η ω) - P.globalObj xStar)
        ∂(P.freshHistLaw (T * M)) <
        c * (Hhat * B ^ 2 / ((T * M : ℕ) : ℝ) +
          ((2 / c) * H * B * Real.sqrt ((T * M : ℕ) : ℝ) + ζStar) * B /
            Real.sqrt ((T * M : ℕ) : ℝ)) := by
  have hP := h.inProblemClassAt
  have hHhat0 : 0 ≤ Hhat := hP.H_nonneg
  have hζ0 : 0 ≤ ζStar := (hasOptHeterogeneity_iff.mp h.hasOptHeterogeneity).1
  have hN_pos : (0 : ℝ) < ((T * M : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.mul_pos hT hM)
  have hsqrtN_pos : 0 < Real.sqrt ((T * M : ℕ) : ℝ) := Real.sqrt_pos.mpr hN_pos
  have hrhs_ge : 2 * H * B ^ 2 ≤ c * (Hhat * B ^ 2 / ((T * M : ℕ) : ℝ) +
      ((2 / c) * H * B * Real.sqrt ((T * M : ℕ) : ℝ) + ζStar) * B /
        Real.sqrt ((T * M : ℕ) : ℝ)) := by
    have ht1 : 0 ≤ Hhat * B ^ 2 / ((T * M : ℕ) : ℝ) := by positivity
    have ht2 : (2 / c) * H * B * Real.sqrt ((T * M : ℕ) : ℝ) ≤
        (2 / c) * H * B * Real.sqrt ((T * M : ℕ) : ℝ) + ζStar := by linarith
    have ht3 : 2 * H * B ^ 2 = c * (((2 / c) * H * B * Real.sqrt ((T * M : ℕ) : ℝ)) * B /
        Real.sqrt ((T * M : ℕ) : ℝ)) := by
      field_simp [hc.ne', hsqrtN_pos.ne']
    have hdiv := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right ht2 hB.le) hsqrtN_pos.le
    nlinarith [mul_le_mul_of_nonneg_left (add_le_add ht1 hdiv) hc.le]
  have hHB_pos : 0 < H * B ^ 2 := mul_pos hH (sq_pos_of_pos hB)
  have hhalf_lt : (H / 2) * B ^ 2 < 2 * H * B ^ 2 := by nlinarith only [hHB_pos]
  have hinf := (inf_stepsize_freshSGD_le_half_H_B_sq h (T * M)).trans_lt
    (hhalf_lt.trans_le hrhs_ge)
  obtain ⟨η, hη, hlt⟩ := exists_pos_stepsize_freshSGD_lt_half_H_B_sq_add h (T * M)
    (by positivity : 0 < (H / 2) * B ^ 2)
  have hadd_lt : (H / 2) * B ^ 2 + (H / 2) * B ^ 2 < 2 * H * B ^ 2 := by nlinarith only [hHB_pos]
  exact ⟨hinf, η, hη, hlt.trans (hadd_lt.trans_le hrhs_ge)⟩

/-- **Formal refutation of the literal uncapped Theorems 5 & 11 (`neurips_2026.tex:975–991,
4413–4466`)**: no universal constant `c > 0` can yield the uncapped `(\sigma + \zeta_\star) B /
\sqrt{TM}` lower bound across arbitrary `(M, T, H, \hat{H}, B, \sigma, \zeta_\star, \tau)` even
in the exact regime `H = \tau = \hat{H} / \sqrt{M}`. -/
theorem not_exists_uncapped_freshSGD_lower_bound.{u} :
    ¬ ∃ c > 0, ∀ (M T : ℕ) (H Hhat B σ ζStar τ : ℝ),
      2 ≤ M → 2 ≤ T → 0 < B → 0 ≤ σ → 0 ≤ ζStar → 0 < Hhat →
      H = Hhat / Real.sqrt (M : ℝ) → τ = Hhat / Real.sqrt (M : ℝ) →
      ∃ (d : ℕ) (𝒵 : Type u) (_ : MeasurableSpace 𝒵) (P : ProblemInstance M d 𝒵)
        (xStar : EuclideanSpace ℝ (Fin d)),
        InHeteroSmoothClassAt P H Hhat B σ ζStar τ xStar ∧
          ∀ η > 0, c * (Hhat * B ^ 2 / ((T * M : ℕ) : ℝ) +
              (σ + ζStar) * B / Real.sqrt ((T * M : ℕ) : ℝ)) ≤
            ∫ ω, (P.globalObj (freshSGDOutput P (T * M) η ω) - P.globalObj xStar)
              ∂(P.freshHistLaw (T * M)) := by
  rintro ⟨c, hc, hforall⟩
  have hsqrt2_pos : 0 < Real.sqrt (2 : ℝ) := Real.sqrt_pos.mpr zero_lt_two
  let σ₀ : ℝ := (2 / c) * 1 * 1 * Real.sqrt (((2 * 2 : ℕ) : ℝ))
  have hspec := hforall 2 2 1 (Real.sqrt 2) 1 σ₀ 0 1 le_rfl le_rfl zero_lt_one (by positivity)
    le_rfl hsqrt2_pos (by simp) (by simp)
  rcases hspec with ⟨d, 𝒵, _, P, xStar, hclass, hlb⟩
  obtain ⟨_, η, hη, hlt⟩ := exists_counterexample_freshSGD_theorem5_and_11 (P := P)
    (by decide : 1 ≤ 2) (by decide : 1 ≤ 2) zero_lt_one zero_lt_one hc hclass
  exact absurd (hlb η hη) (not_le_of_gt hlt)

/-- **Sharp Repaired Theorems 5 & 11**: for `2 ≤ M`, `1 ≤ T`, `0 < B`, `0 ≤ σ`,
`0 ≤ ζStar`, `0 < H ≤ Hhat ≤ M * H`, and `Hhat * √(M - 1) ≤ M * τ`, there exists an instance in
`\mathcal{P}_{\zeta_\star, \tau}^{H, \hat{H}, B, \sigma}` such that for **every** constant
stepsize `η > 0`,
`(1 / 2000) * (Hhat * B ^ 2 / (T * M) + min (H * B ^ 2) ((σ + ζStar) * B / √(T * M))) ≤
\mathbb{E}[F(\bar{x}_{TM}(\eta)) - F(x^\star)]`. -/
theorem exists_freshSGD_heterogeneous_lower_bound {M T : ℕ} (hM : 2 ≤ M) (hT : 1 ≤ T)
    {H Hhat B σ ζStar τ : ℝ} (hB : 0 < B) (hσ : 0 ≤ σ) (hζ : 0 ≤ ζStar) (hH : 0 < H)
    (hH_le : H ≤ Hhat) (hHhat_le : Hhat ≤ (M : ℝ) * H)
    (hτ : Hhat * Real.sqrt ((M : ℝ) - 1) ≤ (M : ℝ) * τ) :
    ∃ (d : ℕ) (𝒵 : Type) (_ : MeasurableSpace 𝒵) (P : ProblemInstance M d 𝒵)
      (xStar : EuclideanSpace ℝ (Fin d)),
      InHeteroSmoothClassAt P H Hhat B σ ζStar τ xStar ∧
        ∀ η > 0, (1 / 2000 : ℝ) * (Hhat * B ^ 2 / ((T * M : ℕ) : ℝ) +
            min (H * B ^ 2) ((σ + ζStar) * B / Real.sqrt ((T * M : ℕ) : ℝ))) ≤
          ∫ ω, (P.globalObj (freshSGDOutput P (T * M) η ω) - P.globalObj xStar)
            ∂(P.freshHistLaw (T * M)) := by
  have hM1 : 1 ≤ M := by omega
  have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr hM1
  let N := T * M
  have hN1 : 1 ≤ N := Nat.mul_pos hT hM1
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN1
  have hsqrtN_pos : 0 < Real.sqrt (N : ℝ) := Real.sqrt_pos.mpr hN_pos
  have hsqrt2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr zero_lt_two
  let B₂ := B / Real.sqrt 2
  have hB₂_pos : 0 < B₂ := div_pos hB hsqrt2_pos
  have hB₂_sq : B₂ ^ 2 = B ^ 2 / 2 := by dsimp only [B₂]; rw [div_pow, Real.sq_sqrt zero_le_two]
  let ρ : ℝ := min 1 (H * B₂ * Real.sqrt (N : ℝ) / (σ + ζStar))
  have hρ0 : 0 ≤ ρ := le_min zero_le_one (by positivity)
  have hρ1 : ρ ≤ 1 := min_le_left _ _
  let σEff : ℝ := ρ * σ
  let ζEff : ℝ := ρ * ζStar
  have hσEff0 : 0 ≤ σEff := mul_nonneg hρ0 hσ
  have hζEff0 : 0 ≤ ζEff := mul_nonneg hρ0 hζ
  have hsum_eff : σEff + ζEff = min (σ + ζStar) (H * B₂ * Real.sqrt (N : ℝ)) := by
    have hfac : σEff + ζEff = ρ * (σ + ζStar) := by dsimp only [σEff, ζEff]; ring
    rw [hfac]
    by_cases h0 : σ + ζStar = 0
    · rw [h0, mul_zero]; symm; exact min_eq_left (by positivity)
    · have hpos : 0 < σ + ζStar := lt_of_le_of_ne (add_nonneg hσ hζ) (Ne.symm h0)
      rw [min_mul_of_nonneg _ _ hpos.le, one_mul, div_mul_cancel₀ _ h0]
  have hH0_le : freshNoiseH0 N B₂ σEff ζEff ≤ H := by
    rw [freshNoiseH0_def, hsum_eff, div_le_iff₀ (mul_pos hB₂_pos hsqrtN_pos)]
    exact (min_le_right _ _).trans_eq (by ring)
  let lam := Hhat / (M : ℝ)
  have hHhat0 : 0 ≤ Hhat := hH.le.trans hH_le
  have hlam0 : 0 ≤ lam := div_nonneg hHhat0 hM_pos.le
  let P₁ := rareBlock M T lam B₂
  let P₂ := calibBlock M H
  let P₃ := freshNoiseBlock M N B₂ σEff ζEff
  let P₂₃ := directSumProblem P₂ P₃
  let P := directSumProblem P₁ P₂₃
  let x₁ := rareOpt B₂
  let x₂ : EuclideanSpace ℝ (Fin 1) := 0
  let x₃ := freshNoiseOpt B₂
  let x₂₃ := splitVec x₂ x₃
  let xStar := splitVec x₁ x₂₃
  have h1 := inHeteroSmoothClassAt_rareBlock (T := T) hM1 hT hlam0 hB₂_pos.le
  have h2 := inHeteroSmoothClassAt_calibBlock hM1 hH.le
  have h3 := inHeteroSmoothClassAt_freshNoiseBlock hM hN1 hB₂_pos hσEff0 hζEff0
  have hτ0 : 0 ≤ τ := by
    have h0 : 0 ≤ Hhat * Real.sqrt ((M : ℝ) - 1) := mul_nonneg hHhat0 (Real.sqrt_nonneg _)
    nlinarith [h0.trans hτ]
  have h23 : InHeteroSmoothClassAt P₂₃ H Hhat B₂ σ ζStar 0 x₂₃ := by
    refine inHeteroSmoothClassAt_directSum h2 h3 (max_le le_rfl hH0_le)
      (max_le hH_le (hH0_le.trans hH_le)) hB₂_pos.le (by simp) hσ
      (by simpa [σEff] using pow_le_pow_left₀ hσEff0 (mul_le_of_le_one_left hσ hρ1) 2)
      hζ (by simpa [ζEff] using pow_le_pow_left₀ hζEff0 (mul_le_of_le_one_left hζ hρ1) 2)
      le_rfl (by simp)
  have hlam_le_H : lam ≤ H := (div_le_iff₀ hM_pos).mpr (by linarith)
  have hMlam_eq : (M : ℝ) * lam = Hhat := mul_div_cancel₀ Hhat hM_pos.ne'
  have hτ_le : Real.sqrt ((M : ℝ) - 1) * lam ≤ τ := by
    dsimp only [lam]
    rw [mul_div_assoc', div_le_iff₀ hM_pos]
    nlinarith [show Hhat * Real.sqrt ((M : ℝ) - 1) = Real.sqrt ((M : ℝ) - 1) * Hhat by ring]
  have hfull : InHeteroSmoothClassAt P H Hhat B σ ζStar τ xStar :=
    inHeteroSmoothClassAt_directSum h1 h23 (max_le hlam_le_H le_rfl)
      (max_le (hMlam_eq.le) le_rfl) hB.le (by rw [hB₂_sq]; ring_nf; rfl) hσ
      (by simp) hζ (by simp) hτ0
      (by simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero]
          exact pow_le_pow_left₀ (mul_nonneg (Real.sqrt_nonneg _) hlam0) hτ_le 2)
  refine ⟨2 + (1 + 1), Fin M × (Fin M × (Fin M × Bool)), inferInstance, P, xStar, hfull,
    fun η hη ↦ ?_⟩
  rw [integral_globalObj_freshSGDOutput_directSum h1.inProblemClassAt h23.inProblemClassAt N η,
    integral_globalObj_freshSGDOutput_directSum h2.inProblemClassAt h3.inProblemClassAt N η,
    calibBlock_subopt_eq_zero hM1 hH.le N η, zero_add]
  have hlb1 : (1 / 2000 : ℝ) * (Hhat * B ^ 2 / (N : ℝ)) ≤
      ∫ ω₁, (P₁.globalObj (freshSGDOutput P₁ N η ω₁) - P₁.globalObj x₁) ∂(P₁.freshHistLaw N) := by
    have hrare := rareBlock_lower_bound (lam := lam) (B_R := B₂) hM hT hlam0 hB₂_pos.le hη
    have hrew1 : (1 / 96 : ℝ) * lam * B₂ ^ 2 / (T : ℝ) =
        (1 / 192 : ℝ) * (Hhat * B ^ 2 / (N : ℝ)) := by
      dsimp only [lam]; rw [hB₂_sq]; push_cast [N]; field_simp [hM_pos.ne']; ring
    have hpos_t : 0 ≤ Hhat * B ^ 2 / (N : ℝ) := by positivity
    exact (mul_le_mul_of_nonneg_right (by norm_num : (1 / 2000 : ℝ) ≤ 1 / 192) hpos_t).trans
      (hrew1 ▸ hrare)
  have hlb3 : (1 / 2000 : ℝ) * min (H * B ^ 2) ((σ + ζStar) * B / Real.sqrt (N : ℝ)) ≤
      ∫ ω₃, (P₃.globalObj (freshSGDOutput P₃ N η ω₃) - P₃.globalObj x₃) ∂(P₃.freshHistLaw N) := by
    have hnoise := freshNoiseBlock_lower_bound (M := M) (N := N) hM hN1 hB₂_pos hσEff0 hζEff0 hη
    have hmin_ge : (1 / 2 : ℝ) * min (H * B ^ 2) ((σ + ζStar) * B / Real.sqrt (N : ℝ)) ≤
        (σEff + ζEff) * B₂ / Real.sqrt (N : ℝ) := by
      rw [hsum_eff, mul_div_assoc (min (σ + ζStar) (H * B₂ * Real.sqrt (N : ℝ))) B₂ _,
        min_mul_of_nonneg _ _ (div_pos hB₂_pos hsqrtN_pos).le]
      have hleft : (1 / 2 : ℝ) * ((σ + ζStar) * B / Real.sqrt (N : ℝ)) ≤
          (σ + ζStar) * (B₂ / Real.sqrt (N : ℝ)) := by
        have hsqrt2_le : Real.sqrt 2 ≤ 2 := by
          nlinarith [Real.sq_sqrt zero_le_two, Real.sqrt_nonneg 2]
        have hB_half : B / 2 ≤ B₂ := by
          dsimp only [B₂]; rw [div_le_div_iff₀ zero_lt_two hsqrt2_pos]; nlinarith
        have hmul := mul_le_mul_of_nonneg_left hB_half (add_nonneg hσ hζ)
        exact ((div_le_div_of_nonneg_right hmul hsqrtN_pos.le).trans_eq' (by ring)).trans_eq
          (by ring)
      have hright : (1 / 2 : ℝ) * (H * B ^ 2) ≤
          H * B₂ * Real.sqrt (N : ℝ) * (B₂ / Real.sqrt (N : ℝ)) := by
        rw [show H * B₂ * Real.sqrt (N : ℝ) * (B₂ / Real.sqrt (N : ℝ)) = H * B₂ ^ 2 by
          field_simp [hsqrtN_pos.ne'], hB₂_sq]; ring_nf; rfl
      rw [min_comm (H * B ^ 2) _]
      exact le_min ((mul_le_mul_of_nonneg_left (min_le_left _ _) (by norm_num)).trans hleft)
        ((mul_le_mul_of_nonneg_left (min_le_right _ _) (by norm_num)).trans hright)
    have hmul := mul_le_mul_of_nonneg_left hmin_ge (by norm_num : (0 : ℝ) ≤ 1 / 1000)
    calc (1 / 2000 : ℝ) * min (H * B ^ 2) ((σ + ζStar) * B / Real.sqrt (N : ℝ))
        = (1 / 1000 : ℝ) * ((1 / 2 : ℝ) *
            min (H * B ^ 2) ((σ + ζStar) * B / Real.sqrt (N : ℝ))) := by ring
      _ ≤ (1 / 1000 : ℝ) * ((σEff + ζEff) * B₂ / Real.sqrt (N : ℝ)) := hmul
      _ = (1 / 1000 : ℝ) * (σEff + ζEff) * B₂ / Real.sqrt (N : ℝ) := by ring
      _ ≤ ∫ ω₃, (P₃.globalObj (freshSGDOutput P₃ N η ω₃) - P₃.globalObj x₃)
            ∂(P₃.freshHistLaw N) := hnoise
  linarith

/-- **Literal uncapped Theorems 5 & 11 in the low-noise regime**: whenever
`(\sigma + \zeta_\star) B / \sqrt{TM} \le H B^2` (together with `2 \le M`, `1 \le T`, `0 < H \le
\hat{H} \le M H`, and `\hat{H}\sqrt{M-1} \le M\tau`), the uncapped literal lower bound holds with
constant `1 / 2000`. -/
theorem exists_freshSGD_heterogeneous_lower_bound_low_noise {M T : ℕ} (hM : 2 ≤ M) (hT : 1 ≤ T)
    {H Hhat B σ ζStar τ : ℝ} (hB : 0 < B) (hσ : 0 ≤ σ) (hζ : 0 ≤ ζStar) (hH : 0 < H)
    (hH_le : H ≤ Hhat) (hHhat_le : Hhat ≤ (M : ℝ) * H)
    (hτ : Hhat * Real.sqrt ((M : ℝ) - 1) ≤ (M : ℝ) * τ)
    (hlow : (σ + ζStar) * B / Real.sqrt ((T * M : ℕ) : ℝ) ≤ H * B ^ 2) :
    ∃ (d : ℕ) (𝒵 : Type) (_ : MeasurableSpace 𝒵) (P : ProblemInstance M d 𝒵)
      (xStar : EuclideanSpace ℝ (Fin d)),
      InHeteroSmoothClassAt P H Hhat B σ ζStar τ xStar ∧
        ∀ η > 0, (1 / 2000 : ℝ) * (Hhat * B ^ 2 / ((T * M : ℕ) : ℝ) +
            (σ + ζStar) * B / Real.sqrt ((T * M : ℕ) : ℝ)) ≤
          ∫ ω, (P.globalObj (freshSGDOutput P (T * M) η ω) - P.globalObj xStar)
            ∂(P.freshHistLaw (T * M)) := by
  obtain ⟨d, 𝒵, inst, P, xStar, hclass, hlb⟩ :=
    exists_freshSGD_heterogeneous_lower_bound hM hT hB hσ hζ hH hH_le hHhat_le hτ
  refine ⟨d, 𝒵, inst, P, xStar, hclass, fun η hη ↦ ?_⟩
  simpa only [min_eq_right hlow] using hlb η hη

/-- **Exact heterogeneous regime `H = \tau = \hat{H} / \sqrt{M}`**: when `2 \le M`, `1 \le T`,
`0 < B`,
`0 \le \sigma`, `0 \le \zeta_\star`, `0 < \hat{H}`, `H = \hat{H} / \sqrt{M}`, and
`\tau = \hat{H} / \sqrt{M}`, all smoothness and second-order heterogeneity scaling
assumptions hold automatically. -/
theorem exists_freshSGD_heterogeneous_lower_bound_exact_regime {M T : ℕ} (hM : 2 ≤ M) (hT : 1 ≤ T)
    {Hhat B σ ζStar : ℝ} (hB : 0 < B) (hσ : 0 ≤ σ) (hζ : 0 ≤ ζStar) (hHhat : 0 < Hhat) :
    let H := Hhat / Real.sqrt (M : ℝ)
    let τ := Hhat / Real.sqrt (M : ℝ)
    ∃ (d : ℕ) (𝒵 : Type) (_ : MeasurableSpace 𝒵) (P : ProblemInstance M d 𝒵)
      (xStar : EuclideanSpace ℝ (Fin d)),
      InHeteroSmoothClassAt P H Hhat B σ ζStar τ xStar ∧
        ∀ η > 0, (1 / 2000 : ℝ) * (Hhat * B ^ 2 / ((T * M : ℕ) : ℝ) +
            min (H * B ^ 2) ((σ + ζStar) * B / Real.sqrt ((T * M : ℕ) : ℝ))) ≤
          ∫ ω, (P.globalObj (freshSGDOutput P (T * M) η ω) - P.globalObj xStar)
            ∂(P.freshHistLaw (T * M)) := by
  intro H τ
  have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast (by omega : 1 ≤ M)
  have hM_pos : (0 : ℝ) < M := by linarith
  have hsqrtM_pos : 0 < Real.sqrt (M : ℝ) := Real.sqrt_pos.mpr hM_pos
  have hsqrtM_ge1 : 1 ≤ Real.sqrt (M : ℝ) := (Real.sqrt_one ▸ Real.sqrt_le_sqrt hM1)
  have hH : 0 < H := div_pos hHhat hsqrtM_pos
  have hH_le : H ≤ Hhat := div_le_self hHhat.le hsqrtM_ge1
  have hHhat_le : Hhat ≤ (M : ℝ) * H := by
    have hmul : (M : ℝ) * H = Hhat * Real.sqrt (M : ℝ) := by
      dsimp only [H]
      calc (M : ℝ) * (Hhat / Real.sqrt (M : ℝ))
          = Real.sqrt (M : ℝ) ^ 2 * (Hhat / Real.sqrt (M : ℝ)) := by rw [Real.sq_sqrt hM_pos.le]
        _ = Hhat * Real.sqrt (M : ℝ) := by field_simp [hsqrtM_pos.ne']
    rw [hmul]; exact le_mul_of_one_le_right hHhat.le hsqrtM_ge1
  have hτ : Hhat * Real.sqrt ((M : ℝ) - 1) ≤ (M : ℝ) * τ := by
    have hmul : (M : ℝ) * τ = Hhat * Real.sqrt (M : ℝ) := by
      dsimp only [τ]
      calc (M : ℝ) * (Hhat / Real.sqrt (M : ℝ))
          = Real.sqrt (M : ℝ) ^ 2 * (Hhat / Real.sqrt (M : ℝ)) := by rw [Real.sq_sqrt hM_pos.le]
        _ = Hhat * Real.sqrt (M : ℝ) := by field_simp [hsqrtM_pos.ne']
    rw [hmul]
    exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by linarith)) hHhat.le
  exact exists_freshSGD_heterogeneous_lower_bound hM hT hB hσ hζ hH hH_le hHhat_le hτ

end ErrataAndSharpTheorems

end Papers.arxiv_2607_14731

end
