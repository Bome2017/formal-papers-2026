module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhuowei Liu, "Weak mixing and
   non-recurrence along finitely generated multiplicative semigroups of $\mathbb N$",
   arXiv:2610.33710, https://arxiv.org/abs/2610.33710. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/


public import PaperLib.Analysis.LectureErgodicTransformations.Mixing
public import Mathlib.MeasureTheory.Constructions.Polish.Basic
public import Mathlib.MeasureTheory.Measure.Typeclasses.NullSingletonClass

import PaperLib.Probability.Distributions.HilbertGaussian
import Mathlib.MeasureTheory.Function.AEEqOfLIntegral
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Topology.MetricSpace.Polish
import Papers.arxiv_2610_33710.WalshOperators
import Papers.arxiv_2610_33710.WalshSpectralDecay
import TauCeti.MeasureTheory.Function.Lp.CompMeasurePreservingEquiv

/-!
# Grivaux's Uniform-Approximation Non-Recurrence Criterion

This module formalizes Grivaux's uniform-approximation criterion for weak mixing and
non-recurrence along an infinite subset `Q ⊆ ℕ` containing `1`, unconditionally in Lean with
standard axioms.

We construct the required invertible atomless standard Borel probability-preserving system on the
separable real Hilbert space `ℓ^2(Finset ℕ × Bool, ℝ)` (viewing each `F : Finset ℕ` as a complex
Walsh coordinate) via a centered trace-class diagonal Gaussian measure and an infinite convergent
product of commuting weighted Walsh two-coordinate operators intertwined with an unweighted unitary
Walsh product whose spectral correlation measures are continuous coin-flip measures on
`UnitAddCircle`.

## Main declarations

- `Papers.arxiv_2610_33710.exists_weaklyMixing_nonRecurrence_of_uniform_approx`:
  for an infinite set `Q ⊆ ℕ` of positive integers with `1 ∈ Q`, a unit complex number `ζ`, and
  unit complex numbers `lam k ≠ 1` satisfying `0 < sInf ((fun r ↦ ‖ζ ^ r - 1‖) '' Q)` and
  `sSup ((fun r ↦ ‖lam k ^ r - 1‖) '' Q) → 0`, there exist a standard Borel probability space
  `(X, μ)` without atoms (`MeasureTheory.NullSingletonClass μ`), an invertible measure-preserving
  weakly mixing transformation `T`, and a measurable set `A` of positive measure with
  `A ∩ (⇑T)^[r] ⁻¹' A = ∅` for every `r ∈ Q`.
- `Papers.arxiv_2610_33710.exists_weaklyMixing_nonRecurrence_of_uniform_approx'`:
  explicit-lower-bound variant taking `(δ : ℝ)` with `0 < δ` and `∀ r ∈ Q, δ ≤ ‖ζ ^ r - 1‖`.

## Source correspondence

- `main2.tex`, `\label{lem:grivaux}`:
  `Papers.arxiv_2610_33710.exists_weaklyMixing_nonRecurrence_of_uniform_approx`,
  `Papers.arxiv_2610_33710.exists_weaklyMixing_nonRecurrence_of_uniform_approx'`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2610_33710

open Filter Finset MeasureTheory InnerProductSpace ContinuousLinearMap Complex
open scoped ENNReal NNReal Topology RealInnerProductSpace lp ProbabilityTheory symmDiff
  ComplexConjugate


/-! ### 5B. Hilbert-space Gaussian measure preservation and weak mixing -/

section HilbertGaussianMixing

private noncomputable local instance : MeasurableSpace HSpace := borel HSpace
private local instance : BorelSpace HSpace := ⟨rfl⟩

private instance : TopologicalSpace.SeparableSpace HSpace := lp.separableSpace (by norm_num)
private instance : SecondCountableTopology HSpace :=
  UniformSpace.secondCountable_of_separable HSpace

private noncomputable def expInnerFun (u : HSpace) (x : HSpace) : ℂ :=
  Complex.exp ((⟪x, u⟫_ℝ : ℂ) * Complex.I)

private lemma continuous_expInnerFun (u : HSpace) : Continuous (expInnerFun u) :=
  Complex.continuous_exp.comp
    ((Complex.continuous_ofReal.comp (continuous_id.inner continuous_const)).mul continuous_const)

private lemma norm_expInnerFun (u x : HSpace) : ‖expInnerFun u x‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I _

private noncomputable def expInnerLp (μ : Measure HSpace) [IsFiniteMeasure μ] (u : HSpace) :
    Lp ℂ 2 μ :=
  (MemLp.of_bound (continuous_expInnerFun u).aestronglyMeasurable 1
    (Eventually.of_forall fun x ↦ (norm_expInnerFun u x).le)).toLp (expInnerFun u)

private lemma coeFn_expInnerLp (μ : Measure HSpace) [IsFiniteMeasure μ] (u : HSpace) :
    (expInnerLp μ u : HSpace → ℂ) =ᵐ[μ] expInnerFun u :=
  MemLp.coeFn_toLp _

private lemma ae_zero_of_integral_real_expInner_eq_zero {μ : Measure HSpace}
    [IsProbabilityMeasure μ] {f : HSpace → ℝ} (hf : Integrable f μ)
    (hchar : ∀ u : HSpace, ∫ x, (f x : ℂ) * expInnerFun u x ∂μ = 0) :
    f =ᵐ[μ] 0 := by
  let fPos : HSpace → ℝ := fun x ↦ max (f x) 0
  let fNeg : HSpace → ℝ := fun x ↦ max (-f x) 0
  have hfPos_nn (x : HSpace) : 0 ≤ fPos x := le_max_right _ _
  have hfNeg_nn (x : HSpace) : 0 ≤ fNeg x := le_max_right _ _
  have hfPos_int : Integrable fPos μ := hf.pos_part
  have hfNeg_int : Integrable fNeg μ := hf.neg.pos_part
  have hf_decomp (x : HSpace) : f x = fPos x - fNeg x := by
    dsimp [fPos, fNeg]
    rcases le_total 0 (f x) with h | h
    · rw [max_eq_left h, max_eq_right (by linarith), sub_zero]
    · rw [max_eq_right h, max_eq_left (by linarith), zero_sub, neg_neg]
  let μ₁ : Measure HSpace := μ.withDensity (fun x ↦ ENNReal.ofReal (fPos x))
  let μ₂ : Measure HSpace := μ.withDensity (fun x ↦ ENNReal.ofReal (fNeg x))
  have hfin₁ : IsFiniteMeasure μ₁ := isFiniteMeasure_withDensity_ofReal hfPos_int.hasFiniteIntegral
  have hfin₂ : IsFiniteMeasure μ₂ := isFiniteMeasure_withDensity_ofReal hfNeg_int.hasFiniteIntegral
  have hwith_char (g : HSpace → ℝ) (hg_nn : ∀ x, 0 ≤ g x) (hg_int : Integrable g μ)
      (u : HSpace) :
      charFun (μ.withDensity (fun x ↦ ENNReal.ofReal (g x))) u =
        ∫ x, (g x : ℂ) * expInnerFun u x ∂μ := by
    rw [charFun_apply, integral_withDensity_eq_integral_toReal_smul₀
      hg_int.aemeasurable.ennreal_ofReal (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    dsimp only [expInnerFun]
    rw [ENNReal.toReal_ofReal (hg_nn x), Complex.real_smul]
  have hchar_eq : charFun μ₁ = charFun μ₂ := by
    ext u
    rw [hwith_char fPos hfPos_nn hfPos_int u, hwith_char fNeg hfNeg_nn hfNeg_int u]
    have h1 : Integrable (fun x ↦ (fPos x : ℂ) * expInnerFun u x) μ :=
      hfPos_int.ofReal.mul_bdd (continuous_expInnerFun u).aestronglyMeasurable
        (Eventually.of_forall fun x ↦ (norm_expInnerFun u x).le)
    have h2 : Integrable (fun x ↦ (fNeg x : ℂ) * expInnerFun u x) μ :=
      hfNeg_int.ofReal.mul_bdd (continuous_expInnerFun u).aestronglyMeasurable
        (Eventually.of_forall fun x ↦ (norm_expInnerFun u x).le)
    have hdiff : ∫ x, (fPos x : ℂ) * expInnerFun u x ∂μ -
        ∫ x, (fNeg x : ℂ) * expInnerFun u x ∂μ =
        ∫ x, (f x : ℂ) * expInnerFun u x ∂μ := by
      rw [← integral_sub h1 h2]
      refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
      dsimp only; rw [← sub_mul, ← Complex.ofReal_sub, ← hf_decomp x]
    exact sub_eq_zero.mp (hdiff.trans (hchar u))
  have hμ_eq : μ₁ = μ₂ := Measure.ext_of_charFun hchar_eq
  filter_upwards [(withDensity_eq_iff_of_sigmaFinite hfPos_int.aemeasurable.ennreal_ofReal
    hfNeg_int.aemeasurable.ennreal_ofReal).mp hμ_eq] with x hx
  have hpos_eq_neg : fPos x = fNeg x := by
    have h := congrArg ENNReal.toReal hx
    rwa [ENNReal.toReal_ofReal (hfPos_nn x), ENNReal.toReal_ofReal (hfNeg_nn x)] at h
  rw [Pi.zero_apply, hf_decomp x, hpos_eq_neg, sub_self]

private lemma span_expInnerLp_closure_eq_top (μ : Measure HSpace) [IsProbabilityMeasure μ] :
    (Submodule.span ℂ (Set.range (expInnerLp μ))).topologicalClosure = ⊤ := by
  let W : Submodule ℂ (Lp ℂ 2 μ) :=
    (Submodule.span ℂ (Set.range (expInnerLp μ))).topologicalClosure
  have : IsComplete (W : Set (Lp ℂ 2 μ)) := (Submodule.isClosed_topologicalClosure _).isComplete
  rw [← Submodule.orthogonal_eq_bot_iff, Submodule.eq_bot_iff]
  intro g hg
  have horth (u : HSpace) : ∫ x, conj (g x) * expInnerFun u x ∂μ = 0 := by
    have hmem : expInnerLp μ u ∈ W :=
      Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨u, rfl⟩)
    have h0 : ⟪g, expInnerLp μ u⟫_ℂ = 0 :=
      inner_eq_zero_symm.mp ((Submodule.mem_orthogonal W g).mp hg _ hmem)
    rw [L2.inner_def] at h0; rw [← h0]
    refine integral_congr_ae ?_
    filter_upwards [coeFn_expInnerLp μ u] with x hx
    simp [RCLike.inner_apply, hx, mul_comm]
  have hg_int : Integrable (fun x ↦ conj (g x)) μ := (Lp.memLp g).star.integrable one_le_two
  have hconj_exp (u x : HSpace) : conj (expInnerFun (-u) x) = expInnerFun u x := by
    dsimp [expInnerFun]
    rw [← Complex.exp_conj]
    congr 1
    simp [inner_neg_right, map_mul, Complex.conj_ofReal, Complex.conj_I]
  have horth_conj (u : HSpace) : ∫ x, g x * expInnerFun u x ∂μ = 0 := by
    have h := congrArg (starRingEnd ℂ) (horth (-u))
    rw [← integral_conj, map_zero] at h; rw [← h]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    dsimp only; rw [map_mul, starRingEnd_self_apply, hconj_exp]
  have hb_int (u : HSpace) :
      Integrable (fun x ↦ conj (g x) * expInnerFun u x) μ ∧
        Integrable (fun x ↦ g x * expInnerFun u x) μ :=
    ⟨hg_int.mul_bdd (continuous_expInnerFun u).aestronglyMeasurable
        (Eventually.of_forall fun x ↦ (norm_expInnerFun u x).le),
      ((Lp.memLp g).integrable one_le_two).mul_bdd (continuous_expInnerFun u).aestronglyMeasurable
        (Eventually.of_forall fun x ↦ (norm_expInnerFun u x).le)⟩
  have hre_char (u : HSpace) : ∫ x, ((conj (g x)).re : ℂ) * expInnerFun u x ∂μ = 0 := by
    obtain ⟨h1, h2⟩ := hb_int u
    have hsum : ∫ x, ((conj (g x)).re : ℂ) * expInnerFun u x ∂μ =
        2⁻¹ * (∫ x, conj (g x) * expInnerFun u x ∂μ + ∫ x, g x * expInnerFun u x ∂μ) := by
      rw [← integral_add h1 h2, ← integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
      dsimp only
      have halg (w : ℂ) : ((conj w).re : ℂ) = 2⁻¹ * (conj w + w) := by
        apply Complex.ext
        · simp [Complex.add_re]; ring
        · simp [Complex.add_im]
      rw [halg (g x)]; ring
    rw [hsum, horth, horth_conj]; simp
  have him_char (u : HSpace) : ∫ x, ((conj (g x)).im : ℂ) * expInnerFun u x ∂μ = 0 := by
    obtain ⟨h1, h2⟩ := hb_int u
    have hdiff : ∫ x, ((conj (g x)).im : ℂ) * expInnerFun u x ∂μ =
        (-2⁻¹ * Complex.I) *
          (∫ x, conj (g x) * expInnerFun u x ∂μ - ∫ x, g x * expInnerFun u x ∂μ) := by
      rw [← integral_sub h1 h2, ← integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
      dsimp only
      have halg (w : ℂ) : ((conj w).im : ℂ) = (-2⁻¹ * Complex.I) * (conj w - w) := by
        apply Complex.ext <;> simp [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im]
        ring
      rw [halg (g x)]; ring
    rw [hdiff, horth, horth_conj]; simp
  have hre_ae := ae_zero_of_integral_real_expInner_eq_zero
    (Complex.reCLM.integrable_comp hg_int) hre_char
  have him_ae := ae_zero_of_integral_real_expInner_eq_zero
    (Complex.imCLM.integrable_comp hg_int) him_char
  refine Lp.ext ?_
  filter_upwards [hre_ae, him_ae, Lp.coeFn_zero ℂ 2 μ] with x hre0 him0 hz0
  rw [hz0, Pi.zero_apply]
  have hconj0 : conj (g x) = 0 := Complex.ext (by simpa using hre0) (by simpa using him0)
  simpa using congrArg (starRingEnd ℂ) hconj0

private noncomputable def cesaroComplexSubmodule {E : Type*} [SeminormedAddCommGroup E] [Module ℂ E]
    (Φ : ℕ → E →+ ℂ) (hsmul : ∀ n (c : ℂ) (x : E), ‖Φ n (c • x)‖ = ‖c‖ * ‖Φ n x‖) :
    Submodule ℂ E where
  carrier := {x : E | Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹ * ∑ n ∈ Finset.range N, ‖Φ n x‖) atTop (𝓝 0)}
  zero_mem' := by
    change Tendsto _ atTop (𝓝 0)
    simp_rw [map_zero, norm_zero, Finset.sum_const_zero, mul_zero]; exact tendsto_const_nhds
  add_mem' := fun {x y} hx hy ↦ by
    refine squeeze_zero
      (fun N ↦ mul_nonneg (inv_nonneg.mpr N.cast_nonneg)
        (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)) (fun N ↦ ?_) (by simpa using hx.add hy)
    rw [← mul_add, ← Finset.sum_add_distrib]
    exact mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum fun n _ ↦ by rw [map_add]; exact norm_add_le _ _)
      (inv_nonneg.mpr N.cast_nonneg)
  smul_mem' := fun c {x} hx ↦ by
    change Tendsto _ atTop (𝓝 0)
    simp_rw [hsmul, ← Finset.mul_sum, ← mul_assoc, mul_comm _ ‖c‖, mul_assoc]
    simpa using hx.const_mul ‖c‖

private lemma isClosed_cesaroComplexSubmodule {E : Type*} [SeminormedAddCommGroup E] [Module ℂ E]
    (Φ : ℕ → E →+ ℂ) {hsmul : ∀ n (c : ℂ) (x : E), ‖Φ n (c • x)‖ = ‖c‖ * ‖Φ n x‖}
    {K : ℝ} (hK : 0 ≤ K) (hbd : ∀ n x, ‖Φ n x‖ ≤ K * ‖x‖) :
    IsClosed (cesaroComplexSubmodule Φ hsmul : Set E) := by
  rw [← closure_subset_iff_isClosed]
  intro x hx
  rw [SetLike.mem_coe]
  change Tendsto _ atTop (𝓝 0)
  rw [Metric.tendsto_atTop]
  intro ε hε
  let M_bd : ℝ := K + 1
  have hM_pos : 0 < M_bd := by positivity
  obtain ⟨y, hy_mem, hy_dist⟩ := Metric.mem_closure_iff.mp hx ((ε / 2) / M_bd) (by positivity)
  rw [dist_eq_norm] at hy_dist
  obtain ⟨M, hM⟩ := Metric.tendsto_atTop.mp hy_mem (ε / 2) (half_pos hε)
  refine ⟨max M 1, fun N hN ↦ ?_⟩
  have hNM : M ≤ N := (le_max_left M 1).trans hN
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr ((le_max_right M 1).trans hN)
  have hdiff (n : ℕ) : ‖Φ n x‖ ≤ ‖Φ n y‖ + K * ‖x - y‖ := by
    have htri := norm_add_le (Φ n y) (Φ n (x - y))
    rw [← map_add, add_sub_cancel] at htri
    exact htri.trans (add_le_add le_rfl (hbd n (x - y)))
  have hnn : 0 ≤ (N : ℝ)⁻¹ * ∑ n ∈ Finset.range N, ‖Φ n x‖ :=
    mul_nonneg (inv_nonneg.mpr hN_pos.le) (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn]
  have hy_lt : (N : ℝ)⁻¹ * ∑ n ∈ Finset.range N, ‖Φ n y‖ < ε / 2 :=
    (le_abs_self _).trans_lt (by simpa only [Real.dist_eq, sub_zero] using hM N hNM)
  have herr_lt : K * ‖x - y‖ < ε / 2 := calc
    K * ‖x - y‖ ≤ M_bd * ‖x - y‖ :=
      mul_le_mul_of_nonneg_right (by dsimp [M_bd]; linarith) (norm_nonneg _)
    _ < M_bd * ((ε / 2) / M_bd) := mul_lt_mul_of_pos_left hy_dist hM_pos
    _ = ε / 2 := mul_div_cancel₀ _ hM_pos.ne'
  calc
    (N : ℝ)⁻¹ * ∑ n ∈ Finset.range N, ‖Φ n x‖
        ≤ (N : ℝ)⁻¹ * ∑ n ∈ Finset.range N, (‖Φ n y‖ + K * ‖x - y‖) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun n _ ↦ hdiff n) (inv_nonneg.mpr hN_pos.le)
    _ = ((N : ℝ)⁻¹ * ∑ n ∈ Finset.range N, ‖Φ n y‖) + K * ‖x - y‖ := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_add,
            ← mul_assoc (N : ℝ)⁻¹ N, inv_mul_cancel₀ hN_pos.ne', one_mul]
    _ < ε / 2 + ε / 2 := add_lt_add hy_lt herr_lt
    _ = ε := add_halves ε

private noncomputable def koopmanDefect {μ : Measure HSpace} {T : HSpace → HSpace}
    (hT : MeasurePreserving T μ μ) (u v : Lp ℂ 2 μ) (n : ℕ) : ℂ :=
  ⟪u, (Lp.compMeasurePreserving T hT)^[n] v⟫_ℂ - conj (∫ x, u x ∂μ) * ∫ x, v x ∂μ

private lemma isWeaklyMixing_of_expInnerLp {μ : Measure HSpace} [IsProbabilityMeasure μ]
    {T : HSpace → HSpace} (hT : MeasurePreserving T μ μ)
    (hmix : ∀ u v : HSpace,
      Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹ * ∑ n ∈ Finset.range N,
        ‖koopmanDefect hT (expInnerLp μ u) (expInnerLp μ v) n‖) atTop (𝓝 0)) :
    IsWeaklyMixing T μ := by
  have hnorm_int (w : Lp ℂ 2 μ) : ‖∫ x, w x ∂μ‖ ≤ ‖w‖ := by
    let oneUniv : Lp ℂ 2 μ := indicatorConstLp 2 MeasurableSet.univ (measure_ne_top μ Set.univ) 1
    have heq : ∫ x, w x ∂μ = ⟪oneUniv, w⟫_ℂ := by
      rw [L2.inner_indicatorConstLp_one MeasurableSet.univ (measure_ne_top μ Set.univ) w,
        Measure.restrict_univ]
    have hnorm_one : ‖oneUniv‖ = 1 := by
      rw [norm_indicatorConstLp (by norm_num) ENNReal.ofNat_ne_top]; simp
    rw [heq]
    exact (norm_inner_le_norm oneUniv w).trans_eq (by rw [hnorm_one, one_mul])
  have hbd_defect (u v : Lp ℂ 2 μ) (n : ℕ) : ‖koopmanDefect hT u v n‖ ≤ 2 * ‖u‖ * ‖v‖ := by
    unfold koopmanDefect
    have hnorm_v : ‖(Lp.compMeasurePreserving T hT)^[n] v‖ = ‖v‖ := by
      rw [Lp.compMeasurePreserving_iterate hT n, Lp.norm_compMeasurePreserving]
    have h1 : ‖⟪u, (Lp.compMeasurePreserving T hT)^[n] v⟫_ℂ‖ ≤ ‖u‖ * ‖v‖ :=
      (norm_inner_le_norm _ _).trans_eq (by rw [hnorm_v])
    have h2 : ‖conj (∫ x, u x ∂μ) * ∫ x, v x ∂μ‖ ≤ ‖u‖ * ‖v‖ := by
      rw [norm_mul, RCLike.norm_conj]
      exact mul_le_mul (hnorm_int u) (hnorm_int v) (norm_nonneg _) (norm_nonneg _)
    exact (norm_sub_le _ _).trans (by linarith)
  have hint_add (w₁ w₂ : Lp ℂ 2 μ) :
      ∫ x, (w₁ + w₂ : Lp ℂ 2 μ) x ∂μ = (∫ x, w₁ x ∂μ) + ∫ x, w₂ x ∂μ := by
    rw [integral_congr_ae (Lp.coeFn_add w₁ w₂),
      integral_add' ((Lp.memLp w₁).integrable one_le_two) ((Lp.memLp w₂).integrable one_le_two)]
  have hint_smul (c : ℂ) (w : Lp ℂ 2 μ) :
      ∫ x, (c • w : Lp ℂ 2 μ) x ∂μ = c * ∫ x, w x ∂μ := by
    rw [integral_congr_ae (Lp.coeFn_smul c w)]
    simpa only [Pi.smul_apply, smul_eq_mul] using integral_const_mul c (fun x ↦ w x)
  have hint_zero : ∫ x, (0 : Lp ℂ 2 μ) x ∂μ = 0 := by
    rw [integral_congr_ae (Lp.coeFn_zero ℂ 2 μ), Pi.zero_def, integral_zero]
  let rightHom (u : Lp ℂ 2 μ) (n : ℕ) : Lp ℂ 2 μ →+ ℂ :=
    { toFun := fun v ↦ koopmanDefect hT u v n
      map_zero' := by
        unfold koopmanDefect
        rw [Lp.compMeasurePreserving_iterate hT n, map_zero, inner_zero_right,
          hint_zero, mul_zero, sub_self]
      map_add' := fun v₁ v₂ ↦ by
        unfold koopmanDefect
        rw [Lp.compMeasurePreserving_iterate hT n, map_add, inner_add_right, hint_add, mul_add]
        ring }
  have hright_smul (u : Lp ℂ 2 μ) (n : ℕ) (c : ℂ) (v : Lp ℂ 2 μ) :
      ‖rightHom u n (c • v)‖ = ‖c‖ * ‖rightHom u n v‖ := by
    have hsm : koopmanDefect hT u (c • v) n = c * koopmanDefect hT u v n := by
      unfold koopmanDefect
      rw [Lp.compMeasurePreserving_iterate hT n,
        ← Lp.compMeasurePreservingₗᵢ_apply ℂ (hT.iterate n), map_smul,
        Lp.compMeasurePreservingₗᵢ_apply ℂ (hT.iterate n), inner_smul_right, hint_smul]
      ring
    change ‖koopmanDefect hT u (c • v) n‖ = ‖c‖ * ‖koopmanDefect hT u v n‖
    rw [hsm, norm_mul]
  let leftHom (v : Lp ℂ 2 μ) (n : ℕ) : Lp ℂ 2 μ →+ ℂ :=
    { toFun := fun u ↦ koopmanDefect hT u v n
      map_zero' := by
        unfold koopmanDefect
        rw [inner_zero_left, hint_zero, map_zero, zero_mul, sub_self]
      map_add' := fun u₁ u₂ ↦ by
        unfold koopmanDefect
        rw [inner_add_left, hint_add, map_add, add_mul]; ring }
  have hleft_smul (v : Lp ℂ 2 μ) (n : ℕ) (c : ℂ) (u : Lp ℂ 2 μ) :
      ‖leftHom v n (c • u)‖ = ‖c‖ * ‖leftHom v n u‖ := by
    have hsm : koopmanDefect hT (c • u) v n = conj c * koopmanDefect hT u v n := by
      unfold koopmanDefect
      rw [inner_smul_left, hint_smul, map_mul]; ring
    change ‖koopmanDefect hT (c • u) v n‖ = ‖c‖ * ‖koopmanDefect hT u v n‖
    rw [hsm, norm_mul, RCLike.norm_conj]
  have hright_all (u₀ : HSpace) (w : Lp ℂ 2 μ) :
      Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹ * ∑ n ∈ Finset.range N,
        ‖koopmanDefect hT (expInnerLp μ u₀) w n‖) atTop (𝓝 0) := by
    let SubR := cesaroComplexSubmodule (rightHom (expInnerLp μ u₀))
      (hright_smul (expInnerLp μ u₀))
    have hclR : IsClosed (SubR : Set (Lp ℂ 2 μ)) :=
      isClosed_cesaroComplexSubmodule (rightHom (expInnerLp μ u₀))
        (K := 2 * ‖expInnerLp μ u₀‖) (by positivity)
        (fun n v ↦ hbd_defect (expInnerLp μ u₀) v n)
    have hle : (Submodule.span ℂ (Set.range (expInnerLp μ))).topologicalClosure ≤ SubR :=
      Submodule.topologicalClosure_minimal _
        (Submodule.span_le.mpr (by rintro _ ⟨v₀, rfl⟩; exact hmix u₀ v₀)) hclR
    rw [span_expInnerLp_closure_eq_top μ] at hle
    exact hle Submodule.mem_top
  have hall (w₁ w₂ : Lp ℂ 2 μ) :
      Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹ * ∑ n ∈ Finset.range N,
        ‖koopmanDefect hT w₁ w₂ n‖) atTop (𝓝 0) := by
    let SubL := cesaroComplexSubmodule (leftHom w₂) (hleft_smul w₂)
    have hclL : IsClosed (SubL : Set (Lp ℂ 2 μ)) :=
      isClosed_cesaroComplexSubmodule (leftHom w₂) (K := 2 * ‖w₂‖) (by positivity) fun n u ↦ by
        simpa only [leftHom, AddMonoidHom.coe_mk, ZeroHom.coe_mk,
          show 2 * ‖w₂‖ * ‖u‖ = 2 * ‖u‖ * ‖w₂‖ by ring] using hbd_defect u w₂ n
    have hle : (Submodule.span ℂ (Set.range (expInnerLp μ))).topologicalClosure ≤ SubL :=
      Submodule.topologicalClosure_minimal _
        (Submodule.span_le.mpr (by rintro _ ⟨u₀, rfl⟩; exact hright_all u₀ w₂)) hclL
    rw [span_expInnerLp_closure_eq_top μ] at hle
    exact hle Submodule.mem_top
  rw [isWeaklyMixing_prob_iff]
  refine ⟨hT, fun A B hA hB ↦ ?_⟩
  let u : Lp ℂ 2 μ := indicatorConstLp 2 hB (measure_ne_top μ B) 1
  let v : Lp ℂ 2 μ := indicatorConstLp 2 hA (measure_ne_top μ A) 1
  have hcomp_ind (n : ℕ) :
      (Lp.compMeasurePreserving T hT)^[n] v =
        indicatorConstLp 2 ((hT.iterate n).measurable hA) (measure_ne_top μ (T^[n] ⁻¹' A)) 1 := by
    rw [Lp.compMeasurePreserving_iterate hT n]
    have h1 := Lp.coeFn_compMeasurePreserving v (hT.iterate n)
    have h2 := (hT.iterate n).quasiMeasurePreserving.ae_eq_comp
      (indicatorConstLp_coeFn (p := 2) (μ := μ) (s := A) (hs := hA)
        (hμs := measure_ne_top μ A) (c := (1 : ℂ)))
    have h3 := indicatorConstLp_coeFn (p := 2) (μ := μ) (s := T^[n] ⁻¹' A)
      (hs := (hT.iterate n).measurable hA) (hμs := measure_ne_top μ (T^[n] ⁻¹' A)) (c := (1 : ℂ))
    exact Lp.ext_iff.mpr (h1.trans (h2.trans h3.symm))
  have hterm (n : ℕ) :
      ‖koopmanDefect hT u v n‖ = |μ.real (T^[n] ⁻¹' A ∩ B) - μ.real A * μ.real B| := by
    dsimp [koopmanDefect]
    rw [hcomp_ind n,
      L2.inner_indicatorConstLp_indicatorConstLp hB ((hT.iterate n).measurable hA)
        (measure_ne_top μ B) _ (1 : ℂ) (1 : ℂ),
      integral_indicatorConstLp hB (measure_ne_top μ B) (1 : ℂ),
      integral_indicatorConstLp hA (measure_ne_top μ A) (1 : ℂ),
      Set.inter_comm B (T^[n] ⁻¹' A)]
    have halg : (μ.real (T^[n] ⁻¹' A ∩ B)) • ⟪(1 : ℂ), (1 : ℂ)⟫_ℂ -
        conj (μ.real B • (1 : ℂ)) * (μ.real A • (1 : ℂ)) =
        ((μ.real (T^[n] ⁻¹' A ∩ B) - μ.real A * μ.real B : ℝ) : ℂ) := by
      simp only [RCLike.inner_apply, map_one, Complex.real_smul, mul_one, Complex.conj_ofReal,
        Complex.ofReal_sub, Complex.ofReal_mul]; ring
    rw [halg, Complex.norm_real, Real.norm_eq_abs]
  exact (hall u v).congr fun N ↦ by simp_rw [hterm]

private lemma cexp_sub_one_norm_le {x M : ℝ} (hM : 0 ≤ M) (hx : |x| ≤ M) :
    ‖Complex.exp (x : ℂ) - 1‖ ≤ Real.exp M * |x| := by
  rw [← Complex.ofReal_exp, ← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real,
    Real.norm_eq_abs]
  rcases le_total 0 x with hx0 | hx0
  · rw [abs_of_nonneg (sub_nonneg.mpr (Real.one_le_exp hx0)), abs_of_nonneg hx0]
    have h2 : (1 - x) * Real.exp x ≤ Real.exp (-x) * Real.exp x :=
      mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp (-x)]) (Real.exp_pos x).le
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero, sub_mul, one_mul] at h2
    nlinarith [Real.exp_le_exp.mpr ((le_abs_self x).trans hx)]
  · rw [abs_of_nonpos (sub_nonpos.mpr (Real.exp_le_one_iff.mpr hx0)), abs_of_nonpos hx0]
    nlinarith [Real.add_one_le_exp x, Real.one_le_exp hM]

private lemma measurePreserving_and_weakMixing_covWalshCLM
    {θ₀ : ℝ} {θ' : ℕ → ℝ}
    (hθ_ne : ∀ j, θ' j ≠ 0) (hθ0 : |θ' 0| ≤ (8 : ℝ)⁻¹)
    (hθ_step : ∀ j, |θ' (j + 1)| ≤ |θ' j| / 4)
    {U : HSpace →L[ℝ] HSpace} {T : HSpace →L[ℝ] HSpace}
    (hU_lim : Tendsto
      (fun K : ℕ ↦ mulScalarCLM (Complex.exp (2 * Real.pi * Complex.I * (θ₀ : ℂ))) ∘L
        finProdCLM (fun j ↦ uStepCLM j (Complex.exp (2 * Real.pi * Complex.I * (θ' j : ℂ)))) K)
      atTop (𝓝 U))
    (hinter : T ∘L scaleWalshCLM = scaleWalshCLM ∘L U)
    (hU_iso : ∀ v : HSpace, ‖U v‖ = ‖v‖)
    (hU_surj : Function.Surjective U) :
    let μ : Measure HSpace := ProbabilityTheory.hilbertGaussian 0 covWalshCLM
    NullSingletonClass μ ∧ MeasurePreserving T μ μ ∧ IsWeaklyMixing T μ := by
  intro μ
  let J := scaleWalshCLM
  let C := covWalshCLM
  have hC_pos : C.IsPositive := isPositive_covWalshCLM
  have hC_tc : C ∈
      ((TauCeti.OperatorIdealFamily.traceClass ℝ).operatorGauge HSpace HSpace).finiteSubmodule :=
    mem_traceClass_covWalshCLM
  have hC_ker : LinearMap.ker (C : HSpace →ₗ[ℝ] HSpace) = ⊥ := ker_covWalshCLM_eq_bot
  have hC_eq : C = J ∘L ContinuousLinearMap.adjoint J := by
    dsimp [C, J]; rw [adjoint_scaleWalshCLM, ← covWalshCLM_eq_comp_scaleWalshCLM]
  let hU_equiv : HSpace ≃ₗᵢ[ℝ] HSpace :=
    LinearIsometryEquiv.ofSurjective
      { toLinearMap := U.toLinearMap, norm_map' := hU_iso } hU_surj
  have hU_equiv_apply (z : HSpace) : hU_equiv z = U z := by
    simp [hU_equiv, LinearIsometryEquiv.coe_ofSurjective]
  have heq_adj_U (w : HSpace) : (ContinuousLinearMap.adjoint U) w = hU_equiv.symm w := by
    refine ext_inner_left ℝ fun z ↦ ?_
    rw [ContinuousLinearMap.adjoint_inner_right, ← hU_equiv_apply z,
      ← hU_equiv.inner_map_map z (hU_equiv.symm w), hU_equiv.apply_symm_apply]
  have hU_adj_comp : U ∘L ContinuousLinearMap.adjoint U = ContinuousLinearMap.id ℝ HSpace := by
    refine ContinuousLinearMap.ext fun v ↦ ?_
    rw [ContinuousLinearMap.comp_apply, heq_adj_U, ContinuousLinearMap.id_apply,
      ← hU_equiv_apply, hU_equiv.apply_symm_apply]
  have hTC_eq : T ∘L C ∘L ContinuousLinearMap.adjoint T = C := by
    rw [hC_eq]
    have hinter_adj : ContinuousLinearMap.adjoint J ∘L ContinuousLinearMap.adjoint T =
        ContinuousLinearMap.adjoint U ∘L ContinuousLinearMap.adjoint J := by
      rw [← ContinuousLinearMap.adjoint_comp, ← ContinuousLinearMap.adjoint_comp, hinter]
    calc
      T ∘L (J ∘L ContinuousLinearMap.adjoint J) ∘L ContinuousLinearMap.adjoint T
          = (T ∘L J) ∘L (ContinuousLinearMap.adjoint J ∘L ContinuousLinearMap.adjoint T) := by
            simp only [ContinuousLinearMap.comp_assoc]
      _ = (J ∘L U) ∘L (ContinuousLinearMap.adjoint U ∘L ContinuousLinearMap.adjoint J) := by
            rw [hinter, hinter_adj]
      _ = J ∘L (U ∘L ContinuousLinearMap.adjoint U) ∘L ContinuousLinearMap.adjoint J := by
            simp only [ContinuousLinearMap.comp_assoc]
      _ = J ∘L ContinuousLinearMap.adjoint J := by
            rw [hU_adj_comp, ContinuousLinearMap.id_comp]
  have hchar_μ (u : HSpace) : charFun μ u = Complex.exp (-(⟪C u, u⟫_ℝ : ℂ) / 2) := by
    change charFun (ProbabilityTheory.hilbertGaussian 0 C) u = _
    rw [ProbabilityTheory.charFun_hilbertGaussian 0 hC_pos hC_tc u, inner_zero_right]
    simp [neg_div]
  have hT_mp : MeasurePreserving T μ μ := by
    refine ⟨T.continuous.measurable, Measure.ext_of_charFun ?_⟩
    ext u
    have hmap_int :
        charFun (μ.map T) u = ∫ x, Complex.exp ((⟪T x, u⟫_ℝ : ℂ) * Complex.I) ∂μ := by
      rw [charFun_apply]
      change ∫ x, expInnerFun u x ∂(μ.map T) = _
      rw [integral_map T.continuous.measurable.aemeasurable
        (continuous_expInnerFun u).aestronglyMeasurable]
      rfl
    have hchar_adj :
        ∫ x, Complex.exp ((⟪T x, u⟫_ℝ : ℂ) * Complex.I) ∂μ =
          charFun μ (ContinuousLinearMap.adjoint T u) := by
      rw [charFun_apply]
      refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
      dsimp only
      rw [ContinuousLinearMap.adjoint_inner_right]
    rw [hmap_int, hchar_adj, hchar_μ, hchar_μ]
    congr 2
    have hquad : ⟪C (ContinuousLinearMap.adjoint T u), ContinuousLinearMap.adjoint T u⟫_ℝ =
        ⟪(T ∘L C ∘L ContinuousLinearMap.adjoint T) u, u⟫_ℝ := by
      simp only [ContinuousLinearMap.comp_apply]
      rw [← ContinuousLinearMap.adjoint_inner_right T]
    rw [hquad, hTC_eq]
  have hnull : NullSingletonClass μ := by
    refine ProbabilityTheory.IsGaussian.nullSingletonClass fun a ha ↦ ?_
    have hcov := congrArg ProbabilityTheory.centeredCovarianceOperator ha
    rw [ProbabilityTheory.centeredCovarianceOperator_hilbertGaussian 0 hC_pos hC_tc,
      ProbabilityTheory.centeredCovarianceOperator_dirac] at hcov
    have hne : stdBasis (∅, false) ≠ 0 := by
      intro h0
      have := stdBasis.orthonormal.1 (∅, false)
      rw [h0, norm_zero] at this; norm_num at this
    apply hne
    have hmem : stdBasis (∅, false) ∈ LinearMap.ker (C : HSpace →ₗ[ℝ] HSpace) := by
      rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, hcov, zero_apply]
    rwa [hC_ker, Submodule.mem_bot] at hmem
  have hwm : IsWeaklyMixing T μ := by
    refine isWeaklyMixing_of_expInnerLp hT_mp fun u v ↦ ?_
    have hinter_pow (n : ℕ) : (T ^ n) ∘L J = J ∘L (U ^ n) := by
      induction n with
      | zero => simp [ContinuousLinearMap.one_def]
      | succ n ih =>
        rw [pow_succ', pow_succ', ContinuousLinearMap.mul_def, ContinuousLinearMap.mul_def,
          ContinuousLinearMap.comp_assoc, ih, ← ContinuousLinearMap.comp_assoc, hinter,
          ContinuousLinearMap.comp_assoc]
    have hadj_iter (n : ℕ) (x : HSpace) :
        ⟪T^[n] x, v⟫_ℝ = ⟪x, ContinuousLinearMap.adjoint (T ^ n) v⟫_ℝ := by
      have hpow_app : T^[n] x = (T ^ n) x := by
        induction n with
        | zero => simp
        | succ m ihm => rw [Function.iterate_succ_apply', pow_succ', mul_apply_eq_comp, ihm]
      rw [hpow_app, ContinuousLinearMap.adjoint_inner_right]
    have hUn_adj_iso (n : ℕ) (z : HSpace) : ‖ContinuousLinearMap.adjoint (U ^ n) z‖ = ‖z‖ := by
      induction n with
      | zero =>
        rw [pow_zero, ContinuousLinearMap.one_def, ContinuousLinearMap.adjoint_id,
          ContinuousLinearMap.id_apply]
      | succ m ihm =>
        have hpow_adj : ContinuousLinearMap.adjoint (U ^ (m + 1)) =
            ContinuousLinearMap.adjoint U ∘L ContinuousLinearMap.adjoint (U ^ m) := by
          rw [pow_succ, ContinuousLinearMap.mul_def, ContinuousLinearMap.adjoint_comp]
        rw [hpow_adj, ContinuousLinearMap.comp_apply, heq_adj_U, LinearIsometryEquiv.norm_map, ihm]
    have hdefect (n : ℕ) :
        koopmanDefect hT_mp (expInnerLp μ u) (expInnerLp μ v) n =
          conj (charFun μ u) * charFun μ v *
            (Complex.exp ((⟪(U ^ n) (ContinuousLinearMap.adjoint J u),
              ContinuousLinearMap.adjoint J v⟫_ℝ : ℂ)) - 1) := by
      unfold koopmanDefect
      have hu_int : ∫ x, (expInnerLp μ u) x ∂μ = charFun μ u := by
        rw [integral_congr_ae (coeFn_expInnerLp μ u), charFun_apply]; rfl
      have hv_int : ∫ x, (expInnerLp μ v) x ∂μ = charFun μ v := by
        rw [integral_congr_ae (coeFn_expInnerLp μ v), charFun_apply]; rfl
      have hinner :
          ⟪expInnerLp μ u, (Lp.compMeasurePreserving T hT_mp)^[n] (expInnerLp μ v)⟫_ℂ =
            charFun μ (ContinuousLinearMap.adjoint (T ^ n) v - u) := by
        rw [L2.inner_def, Lp.compMeasurePreserving_iterate hT_mp n, charFun_apply]
        have hiter_ae := (Lp.coeFn_compMeasurePreserving _ (hT_mp.iterate n)).trans
          ((hT_mp.iterate n).quasiMeasurePreserving.ae_eq_comp (coeFn_expInnerLp μ v))
        refine integral_congr_ae ?_
        filter_upwards [coeFn_expInnerLp μ u, hiter_ae] with x hux hvx
        simp only [RCLike.inner_apply, hux, hvx, Function.comp_apply, expInnerFun]
        rw [mul_comm, ← Complex.exp_conj, ← Complex.exp_add, hadj_iter n x]
        congr 1
        simp only [inner_sub_right, map_mul, Complex.conj_ofReal, Complex.conj_I,
          Complex.ofReal_sub]
        ring
      rw [hu_int, hv_int, hinner, hchar_μ, hchar_μ, hchar_μ]
      have hconj_cu :
          conj (Complex.exp (-(⟪C u, u⟫_ℝ : ℂ) / 2)) = Complex.exp (-(⟪C u, u⟫_ℝ : ℂ) / 2) := by
        rw [← Complex.exp_conj]
        congr 1
        simp [Complex.conj_ofNat]
      rw [hconj_cu, ← Complex.exp_add, mul_sub, mul_one, ← Complex.exp_add]
      congr 2
      have hC_symm (a b : HSpace) : ⟪C a, b⟫_ℝ = ⟪C b, a⟫_ℝ := by
        rw [hC_eq, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
          ← ContinuousLinearMap.adjoint_inner_right J,
          ← ContinuousLinearMap.adjoint_inner_right J, real_inner_comm]
      let w_n := ContinuousLinearMap.adjoint (T ^ n) v
      have hw_norm : ⟪C w_n, w_n⟫_ℝ = ⟪C v, v⟫_ℝ := by
        have hinter_adj_n : ContinuousLinearMap.adjoint J ∘L ContinuousLinearMap.adjoint (T ^ n) =
            ContinuousLinearMap.adjoint (U ^ n) ∘L ContinuousLinearMap.adjoint J := by
          rw [← ContinuousLinearMap.adjoint_comp, ← ContinuousLinearMap.adjoint_comp, hinter_pow n]
        have h1 : ContinuousLinearMap.adjoint J w_n =
            ContinuousLinearMap.adjoint (U ^ n) (ContinuousLinearMap.adjoint J v) :=
          DFunLike.congr_fun hinter_adj_n v
        have hlhs_eq : ⟪C w_n, w_n⟫_ℝ = ‖ContinuousLinearMap.adjoint J w_n‖ ^ 2 := by
          rw [hC_eq, ContinuousLinearMap.comp_apply,
            ← ContinuousLinearMap.adjoint_inner_right J, real_inner_self_eq_norm_sq]
        have hrhs_eq : ⟪C v, v⟫_ℝ = ‖ContinuousLinearMap.adjoint J v‖ ^ 2 := by
          rw [hC_eq, ContinuousLinearMap.comp_apply,
            ← ContinuousLinearMap.adjoint_inner_right J, real_inner_self_eq_norm_sq]
        rw [hlhs_eq, hrhs_eq, h1, hUn_adj_iso n]
      have hcross : ⟪C w_n, u⟫_ℝ =
          ⟪(U ^ n) (ContinuousLinearMap.adjoint J u), ContinuousLinearMap.adjoint J v⟫_ℝ := by
        rw [hC_symm w_n u]
        have h1 : (T ^ n) (J (ContinuousLinearMap.adjoint J u)) =
            J ((U ^ n) (ContinuousLinearMap.adjoint J u)) :=
          DFunLike.congr_fun (hinter_pow n) (ContinuousLinearMap.adjoint J u)
        rw [hC_eq, ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right (T ^ n),
          h1, ← ContinuousLinearMap.adjoint_inner_right J, real_inner_comm]
      have hexpand : ⟪C (w_n - u), w_n - u⟫_ℝ =
          ⟪C w_n, w_n⟫_ℝ - 2 * ⟪C w_n, u⟫_ℝ + ⟪C u, u⟫_ℝ := by
        rw [map_sub, inner_sub_left, inner_sub_right, inner_sub_right, hC_symm u w_n]
        ring
      rw [show ContinuousLinearMap.adjoint (T ^ n) v - u = w_n - u from rfl,
        hexpand, hw_norm, hcross]
      push_cast; ring
    let x₀ := ContinuousLinearMap.adjoint J u
    let y₀ := ContinuousLinearMap.adjoint J v
    let M_bd : ℝ := ‖x₀‖ * ‖y₀‖
    have hM_nn : 0 ≤ M_bd := by positivity
    have hU_pow_norm (n : ℕ) (z : HSpace) : ‖(U ^ n) z‖ = ‖z‖ := by
      induction n with
      | zero => simp
      | succ m ihm => rw [pow_succ', mul_apply_eq_comp, hU_iso, ihm]
    have hinner_le (n : ℕ) : |⟪(U ^ n) x₀, y₀⟫_ℝ| ≤ M_bd := by
      rw [← Real.norm_eq_abs]
      exact (norm_inner_le_norm _ _).trans_eq (by rw [hU_pow_norm])
    let C_lip : ℝ := ‖conj (charFun μ u) * charFun μ v‖ * Real.exp M_bd
    have hces := tendsto_cesaro_unitaryWalsh hθ_ne hθ0 hθ_step hU_lim hU_iso x₀ y₀
    have hrhs : Tendsto
        (fun N : ℕ ↦ C_lip * ((N : ℝ)⁻¹ * ∑ n ∈ Finset.range N, |⟪(U ^ n) x₀, y₀⟫_ℝ|))
        atTop (𝓝 0) := by
      simpa only [mul_zero] using hces.const_mul C_lip
    refine squeeze_zero (fun N ↦ mul_nonneg (inv_nonneg.mpr N.cast_nonneg)
      (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)) (fun N ↦ ?_) hrhs
    have hrhs_eq :
        C_lip * ((N : ℝ)⁻¹ * ∑ n ∈ Finset.range N, |⟪(U ^ n) x₀, y₀⟫_ℝ|) =
          (N : ℝ)⁻¹ * ∑ n ∈ Finset.range N, C_lip * |⟪(U ^ n) x₀, y₀⟫_ℝ| := by
      rw [← mul_assoc, mul_comm C_lip (N : ℝ)⁻¹, mul_assoc, Finset.mul_sum]
    rw [hrhs_eq]
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun n _ ↦ ?_)
      (inv_nonneg.mpr N.cast_nonneg)
    rw [hdefect n, norm_mul]
    calc
      ‖conj (charFun μ u) * charFun μ v‖ * ‖Complex.exp ((⟪(U ^ n) x₀, y₀⟫_ℝ : ℂ)) - 1‖
          ≤ ‖conj (charFun μ u) * charFun μ v‖ * (Real.exp M_bd * |⟪(U ^ n) x₀, y₀⟫_ℝ|) :=
            mul_le_mul_of_nonneg_left (cexp_sub_one_norm_le hM_nn (hinner_le n)) (norm_nonneg _)
      _ = C_lip * |⟪(U ^ n) x₀, y₀⟫_ℝ| := by dsimp [C_lip]; ring
  exact ⟨hnull, hT_mp, hwm⟩

end HilbertGaussianMixing

/-! ### 6. Non-recurrence and Grivaux's criterion -/

/-- **Grivaux's criterion for weak mixing and non-recurrence (explicit lower-bound form).**
Let `Q ⊆ ℕ` be an infinite set of positive integers with `1 ∈ Q`, let `ζ : ℂ` satisfy `‖ζ‖ = 1`
and `δ ≤ ‖ζ ^ r - 1‖` for all `r ∈ Q` with `0 < δ`, and let `lam : ℕ → ℂ` be unit complex numbers
different from `1` such that `sSup ((fun r ↦ ‖lam k ^ r - 1‖) '' Q) → 0` as `k → ∞`. Then there
exist a standard Borel probability space `(X, μ)` without atoms, an invertible measure-preserving
weakly mixing transformation `T : X ≃ᵐ X`, and a measurable set `A` with `0 < μ A` such that
`A ∩ (⇑T)^[r] ⁻¹' A = ∅` for every `r ∈ Q`. -/
theorem exists_weaklyMixing_nonRecurrence_of_uniform_approx'
    {Q : Set ℕ} (hQ_inf : Q.Infinite) (hQ_pos : ∀ r ∈ Q, 0 < r) (h1 : 1 ∈ Q)
    {ζ : ℂ} (hζ_norm : ‖ζ‖ = 1) {δ : ℝ} (hδ_pos : 0 < δ)
    (hζ_sep : ∀ r ∈ Q, δ ≤ ‖ζ ^ r - 1‖)
    {lam : ℕ → ℂ} (hlam_norm : ∀ k, ‖lam k‖ = 1) (hlam_ne : ∀ k, lam k ≠ 1)
    (hlam_sup : Tendsto (fun k ↦ sSup ((fun r ↦ ‖lam k ^ r - 1‖) '' Q)) atTop (𝓝 0)) :
    ∃ (X : Type) (_ : MeasurableSpace X) (_ : StandardBorelSpace X)
      (μ : Measure X) (_ : IsProbabilityMeasure μ) (_ : NullSingletonClass μ)
      (T : X ≃ᵐ X) (A : Set X),
      MeasurePreserving T μ μ ∧
      MeasurePreserving T.symm μ μ ∧
      IsWeaklyMixing T μ ∧
      MeasurableSet A ∧
      0 < μ A ∧
      ∀ r ∈ Q, A ∩ (⇑T)^[r] ⁻¹' A = ∅ := by
  let _ : MeasurableSpace HSpace := borel HSpace
  have : BorelSpace HSpace := ⟨rfl⟩
  have : TopologicalSpace.SeparableSpace HSpace := lp.separableSpace (by norm_num)
  have : SecondCountableTopology HSpace := UniformSpace.secondCountable_of_separable HSpace
  have : StandardBorelSpace HSpace := inferInstance
  obtain ⟨r₂, hr₂Q, hr₂_ne1⟩ := (hQ_inf.sdiff (Set.finite_singleton 1)).nonempty
  have hr₂_ge_two : 2 ≤ r₂ := by
    have hpos := hQ_pos r₂ hr₂Q
    have hne : r₂ ≠ 1 := hr₂_ne1
    omega
  let θ₀ : ℝ := unitPhase ζ
  have hζ_exp : ζ = Complex.exp (2 * Real.pi * Complex.I * (θ₀ : ℂ)) :=
    (exp_two_pi_I_unitPhase hζ_norm).symm
  let η : ℝ := min (1 / 4) (min (δ / 16) ((r₂ : ℝ)⁻¹))
  have hη_pos : 0 < η := lt_min (by norm_num) (lt_min (by positivity) (by positivity))
  have hexp_η_sub : Real.exp η - 1 ≤ δ / 8 := by
    have hη_le : η ≤ 1 / 4 := min_le_left _ _
    have hη_δ : η ≤ δ / 16 := (min_le_right _ _).trans (min_le_left _ _)
    have hexp_le : Real.exp η - 1 ≤ Real.exp (1 / 4) * η := by
      have h := cexp_sub_one_norm_le (x := η) (M := 1 / 4) (by norm_num)
        (by rw [abs_of_pos hη_pos]; exact hη_le)
      rw [← Complex.ofReal_exp, ← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real,
        Real.norm_of_nonneg (sub_nonneg.mpr (Real.one_le_exp hη_pos.le)),
        abs_of_pos hη_pos] at h
      exact h
    have hexp_quarter_le : Real.exp (1 / 4 : ℝ) ≤ 2 := by
      have h := Real.add_one_le_exp (- (1 / 4 : ℝ))
      have hmul := mul_le_mul_of_nonneg_right h (Real.exp_pos (1 / 4 : ℝ)).le
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at hmul
      nlinarith
    nlinarith
  obtain ⟨θ', μSeq, hθ_ne, hθ0, hθ_step, hlam_exp, hμ_norm, hstep_bd_raw, _⟩ :=
    exists_extracted_subsequence h1 hlam_norm hlam_ne hlam_sup (by positivity : 0 < 2 * η)
  have hstep_bd (j : ℕ) {r : ℕ} (hr : r ∈ Q) :
      (ρWeight j)⁻¹ * ‖μSeq j ^ r - 1‖ ≤ η * ((2 : ℝ)⁻¹) ^ (j + 1) := by
    refine (hstep_bd_raw j r hr).trans_eq ?_
    rw [pow_succ]; ring
  let c_bd : ℕ → ℝ := fun j ↦ η * ((2 : ℝ)⁻¹) ^ (j + 1)
  have hc_sum : Summable c_bd :=
    ((summable_geometric_of_lt_one (r := (2 : ℝ)⁻¹) (by norm_num) (by norm_num)).mul_left
      (η * (2 : ℝ)⁻¹)).congr fun j ↦ by dsimp [c_bd]; ring
  have hc_tsum : ∑' j, c_bd j = η := by
    have heq : c_bd = fun j ↦ (η * (2 : ℝ)⁻¹) * ((2 : ℝ)⁻¹) ^ j := funext fun j ↦ by
      dsimp [c_bd]; ring
    rw [heq, tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
    ring
  have h1_le_inv (j : ℕ) : 1 ≤ (ρWeight j)⁻¹ :=
    (one_le_inv₀ (ρWeight_pos j)).mpr ((ρWeight_le_half j).trans (by norm_num))
  have hm_bd (j : ℕ) :
      ‖mStepCLM j (μSeq j) - ContinuousLinearMap.id ℝ HSpace‖ ≤ c_bd j := by
    refine (norm_mStepCLM_sub_id_le j (μSeq j)).trans ?_
    simpa [c_bd] using hstep_bd j h1
  have hm_inv_bd (j : ℕ) :
      ‖mStepCLM j (conj (μSeq j)) - ContinuousLinearMap.id ℝ HSpace‖ ≤ c_bd j := by
    refine (norm_mStepCLM_sub_id_le j (conj (μSeq j))).trans ?_
    have hconj_norm : ‖conj (μSeq j) - 1‖ = ‖μSeq j - 1‖ := by
      have : conj (μSeq j) - 1 = conj (μSeq j - 1) := by simp
      rw [this, RCLike.norm_conj]
    rw [hconj_norm]
    simpa [c_bd] using hstep_bd j h1
  have hu_bd (j : ℕ) :
      ‖uStepCLM j (μSeq j) - ContinuousLinearMap.id ℝ HSpace‖ ≤ c_bd j := by
    refine (norm_uStepCLM_sub_id_le j (μSeq j)).trans ?_
    have hle : ‖μSeq j - 1‖ ≤ (ρWeight j)⁻¹ * ‖μSeq j - 1‖ :=
      le_mul_of_one_le_left (norm_nonneg _) (h1_le_inv j)
    exact hle.trans (by simpa [c_bd] using hstep_bd j h1)
  have hu_inv_bd (j : ℕ) :
      ‖uStepCLM j (conj (μSeq j)) - ContinuousLinearMap.id ℝ HSpace‖ ≤ c_bd j := by
    refine (norm_uStepCLM_sub_id_le j (conj (μSeq j))).trans ?_
    have hconj_norm : ‖conj (μSeq j) - 1‖ = ‖μSeq j - 1‖ := by
      have : conj (μSeq j) - 1 = conj (μSeq j - 1) := by simp
      rw [this, RCLike.norm_conj]
    rw [hconj_norm]
    have hle : ‖μSeq j - 1‖ ≤ (ρWeight j)⁻¹ * ‖μSeq j - 1‖ :=
      le_mul_of_one_le_left (norm_nonneg _) (h1_le_inv j)
    exact hle.trans (by simpa [c_bd] using hstep_bd j h1)
  obtain ⟨M_op, hM_lim, _⟩ := exists_tendsto_finProdCLM hc_sum hm_bd
  obtain ⟨M_inv, hMinv_lim, _⟩ := exists_tendsto_finProdCLM hc_sum hm_inv_bd
  obtain ⟨U_prod, hUprod_lim, _⟩ := exists_tendsto_finProdCLM hc_sum hu_bd
  obtain ⟨U_inv_prod, hUinv_lim, _⟩ := exists_tendsto_finProdCLM hc_sum hu_inv_bd
  let T_clm : HSpace →L[ℝ] HSpace := mulScalarCLM ζ ∘L M_op
  let T_inv_clm : HSpace →L[ℝ] HSpace := mulScalarCLM (conj ζ) ∘L M_inv
  let U_clm : HSpace →L[ℝ] HSpace := mulScalarCLM ζ ∘L U_prod
  let U_inv_clm : HSpace →L[ℝ] HSpace := mulScalarCLM (conj ζ) ∘L U_inv_prod
  have hζ_conj : ζ * conj ζ = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hζ_norm, one_pow, Complex.ofReal_one]
  have hconj_ζ : conj ζ * ζ = 1 := by rw [mul_comm, hζ_conj]
  have hμ_conj (j : ℕ) : μSeq j * conj (μSeq j) = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hμ_norm j, one_pow, Complex.ofReal_one]
  have hconj_μ (j : ℕ) : conj (μSeq j) * μSeq j = 1 := by rw [mul_comm, hμ_conj j]
  have hid_fin_m : ∀ K, finProdCLM (fun _ ↦ mStepCLM 0 1) K = ContinuousLinearMap.id ℝ HSpace := by
    intro K; induction K with
    | zero => rw [finProdCLM_zero]
    | succ K ih => rw [finProdCLM_succ, ih, mStepCLM_one, ContinuousLinearMap.id_comp]
  have hM_comp_inv : M_op ∘L M_inv = ContinuousLinearMap.id ℝ HSpace := by
    have hlim1 : Tendsto (fun K ↦ finProdCLM (fun j ↦ mStepCLM j (μSeq j)) K ∘L
        finProdCLM (fun j ↦ mStepCLM j (conj (μSeq j))) K) atTop (𝓝 (M_op ∘L M_inv)) :=
      hM_lim.mul hMinv_lim
    have heq (K : ℕ) : finProdCLM (fun j ↦ mStepCLM j (μSeq j)) K ∘L
        finProdCLM (fun j ↦ mStepCLM j (conj (μSeq j))) K = ContinuousLinearMap.id ℝ HSpace := by
      rw [finProdCLM_mStep_mul]
      simp_rw [hμ_conj]
      clear hlim1
      induction K with
      | zero => rw [finProdCLM_zero]
      | succ K ih => rw [finProdCLM_succ, ih, mStepCLM_one, ContinuousLinearMap.id_comp]
    exact tendsto_nhds_unique hlim1 (tendsto_const_nhds.congr fun K ↦ (heq K).symm)
  have hMinv_comp_M : M_inv ∘L M_op = ContinuousLinearMap.id ℝ HSpace := by
    have hlim1 : Tendsto (fun K ↦ finProdCLM (fun j ↦ mStepCLM j (conj (μSeq j))) K ∘L
        finProdCLM (fun j ↦ mStepCLM j (μSeq j)) K) atTop (𝓝 (M_inv ∘L M_op)) :=
      hMinv_lim.mul hM_lim
    have heq (K : ℕ) : finProdCLM (fun j ↦ mStepCLM j (conj (μSeq j))) K ∘L
        finProdCLM (fun j ↦ mStepCLM j (μSeq j)) K = ContinuousLinearMap.id ℝ HSpace := by
      rw [finProdCLM_mStep_mul]
      simp_rw [hconj_μ]
      clear hlim1
      induction K with
      | zero => rw [finProdCLM_zero]
      | succ K ih => rw [finProdCLM_succ, ih, mStepCLM_one, ContinuousLinearMap.id_comp]
    exact tendsto_nhds_unique hlim1 (tendsto_const_nhds.congr fun K ↦ (heq K).symm)
  have hM_comm_ζ (w : ℂ) : M_op ∘L mulScalarCLM w = mulScalarCLM w ∘L M_op := by
    have h1 : Tendsto (fun K ↦ finProdCLM (fun j ↦ mStepCLM j (μSeq j)) K ∘L mulScalarCLM w)
        atTop (𝓝 (M_op ∘L mulScalarCLM w)) := hM_lim.mul tendsto_const_nhds
    have h2 : Tendsto (fun K ↦ mulScalarCLM w ∘L finProdCLM (fun j ↦ mStepCLM j (μSeq j)) K)
        atTop (𝓝 (mulScalarCLM w ∘L M_op)) := tendsto_const_nhds.mul hM_lim
    exact tendsto_nhds_unique h1 (h2.congr fun K ↦ (finProdCLM_mStep_comm_mulScalar _ K w).symm)
  have hT_comp_inv : T_clm ∘L T_inv_clm = ContinuousLinearMap.id ℝ HSpace := by
    dsimp [T_clm, T_inv_clm]
    rw [ContinuousLinearMap.comp_assoc, ← ContinuousLinearMap.comp_assoc M_op,
      hM_comm_ζ (conj ζ), ContinuousLinearMap.comp_assoc (mulScalarCLM (conj ζ)),
      hM_comp_inv, ContinuousLinearMap.comp_id, mulScalarCLM_comp, hζ_conj, mulScalarCLM_one]
  have hTinv_comp_T : T_inv_clm ∘L T_clm = ContinuousLinearMap.id ℝ HSpace := by
    dsimp [T_clm, T_inv_clm]
    have hMinv_comm : M_inv ∘L mulScalarCLM ζ = mulScalarCLM ζ ∘L M_inv := by
      have h1 : Tendsto
          (fun K ↦ finProdCLM (fun j ↦ mStepCLM j (conj (μSeq j))) K ∘L mulScalarCLM ζ)
          atTop (𝓝 (M_inv ∘L mulScalarCLM ζ)) := hMinv_lim.mul tendsto_const_nhds
      have h2 : Tendsto
          (fun K ↦ mulScalarCLM ζ ∘L finProdCLM (fun j ↦ mStepCLM j (conj (μSeq j))) K)
          atTop (𝓝 (mulScalarCLM ζ ∘L M_inv)) := tendsto_const_nhds.mul hMinv_lim
      exact tendsto_nhds_unique h1 (h2.congr fun K ↦ (finProdCLM_mStep_comm_mulScalar _ K ζ).symm)
    rw [ContinuousLinearMap.comp_assoc, ← ContinuousLinearMap.comp_assoc M_inv,
      hMinv_comm, ContinuousLinearMap.comp_assoc (mulScalarCLM ζ),
      hMinv_comp_M, ContinuousLinearMap.comp_id, mulScalarCLM_comp, hconj_ζ, mulScalarCLM_one]
  have hU_iso : ∀ v : HSpace, ‖U_clm v‖ = ‖v‖ := by
    intro v
    have hfin_iso (K : ℕ) (x : HSpace) :
        ‖(mulScalarCLM ζ ∘L finProdCLM (fun j ↦ uStepCLM j (μSeq j)) K) x‖ = ‖x‖ := by
      have hscalar_iso (y : HSpace) : ‖mulScalarCLM ζ y‖ = ‖y‖ := by
        have hsq : ‖mulScalarCLM ζ y‖ ^ 2 = ‖y‖ ^ 2 := by
          rw [norm_sq_hspace_eq_tsum_coordComplex, norm_sq_hspace_eq_tsum_coordComplex]
          refine tsum_congr fun F ↦ ?_
          rw [coordComplex_mulScalarCLM, norm_mul, hζ_norm, one_mul]
        nlinarith [norm_nonneg (mulScalarCLM ζ y), norm_nonneg y]
      rw [ContinuousLinearMap.comp_apply, hscalar_iso]
      induction K generalizing x with
      | zero => simp [finProdCLM_zero]
      | succ K ih =>
        rw [finProdCLM_succ, ContinuousLinearMap.comp_apply, ih]
        have hu_step_iso (z : HSpace) : ‖uStepCLM K (μSeq K) z‖ = ‖z‖ := by
          have hsq : ‖uStepCLM K (μSeq K) z‖ ^ 2 = ‖z‖ ^ 2 := by
            rw [← real_inner_self_eq_norm_sq, ← ContinuousLinearMap.adjoint_inner_left,
              ← ContinuousLinearMap.comp_apply, adjoint_comp_uStepCLM_of_norm_eq_one K (hμ_norm K),
              ContinuousLinearMap.id_apply, real_inner_self_eq_norm_sq]
          nlinarith [norm_nonneg (uStepCLM K (μSeq K) z), norm_nonneg z]
        exact hu_step_iso x
    have hlim_app : Tendsto
        (fun K ↦ ‖(mulScalarCLM ζ ∘L finProdCLM (fun j ↦ uStepCLM j (μSeq j)) K) v‖)
        atTop (𝓝 ‖U_clm v‖) :=
      (((ContinuousLinearMap.apply ℝ HSpace v).continuous.tendsto U_clm).comp
        (tendsto_const_nhds.mul hUprod_lim)).norm
    exact tendsto_nhds_unique hlim_app (tendsto_const_nhds.congr fun K ↦ (hfin_iso K v).symm)
  have hU_surj : Function.Surjective U_clm := by
    have hUinv_comp : U_clm ∘L U_inv_clm = ContinuousLinearMap.id ℝ HSpace := by
      dsimp [U_clm, U_inv_clm]
      have hU_comm : U_prod ∘L mulScalarCLM (conj ζ) = mulScalarCLM (conj ζ) ∘L U_prod := by
        have h1 : Tendsto
            (fun K ↦ finProdCLM (fun j ↦ uStepCLM j (μSeq j)) K ∘L mulScalarCLM (conj ζ))
            atTop (𝓝 (U_prod ∘L mulScalarCLM (conj ζ))) := hUprod_lim.mul tendsto_const_nhds
        have h2 : Tendsto
            (fun K ↦ mulScalarCLM (conj ζ) ∘L finProdCLM (fun j ↦ uStepCLM j (μSeq j)) K)
            atTop (𝓝 (mulScalarCLM (conj ζ) ∘L U_prod)) := tendsto_const_nhds.mul hUprod_lim
        exact tendsto_nhds_unique h1 (h2.congr fun K ↦ (finProdCLM_uStep_comm_mulScalar _ K _).symm)
      have hU_mul : U_prod ∘L U_inv_prod = ContinuousLinearMap.id ℝ HSpace := by
        have hlim1 := hUprod_lim.mul hUinv_lim
        have heq (K : ℕ) : finProdCLM (fun j ↦ uStepCLM j (μSeq j)) K ∘L
            finProdCLM (fun j ↦ uStepCLM j (conj (μSeq j))) K =
              ContinuousLinearMap.id ℝ HSpace := by
          rw [finProdCLM_uStep_mul]; simp_rw [hμ_conj]
          clear hlim1
          induction K with
          | zero => rw [finProdCLM_zero]
          | succ K ih => rw [finProdCLM_succ, ih, uStepCLM_one, ContinuousLinearMap.id_comp]
        exact tendsto_nhds_unique hlim1 (tendsto_const_nhds.congr fun K ↦ (heq K).symm)
      rw [ContinuousLinearMap.comp_assoc, ← ContinuousLinearMap.comp_assoc U_prod,
        hU_comm, ContinuousLinearMap.comp_assoc (mulScalarCLM (conj ζ)),
        hU_mul, ContinuousLinearMap.comp_id, mulScalarCLM_comp, hζ_conj, mulScalarCLM_one]
    intro y
    refine ⟨U_inv_clm y, ?_⟩
    exact DFunLike.congr_fun hUinv_comp y
  have hinter : T_clm ∘L scaleWalshCLM = scaleWalshCLM ∘L U_clm := by
    dsimp [T_clm, U_clm]
    have hM_inter : M_op ∘L scaleWalshCLM = scaleWalshCLM ∘L U_prod := by
      have h1 : Tendsto (fun K ↦ finProdCLM (fun j ↦ mStepCLM j (μSeq j)) K ∘L scaleWalshCLM)
          atTop (𝓝 (M_op ∘L scaleWalshCLM)) := hM_lim.mul tendsto_const_nhds
      have h2 : Tendsto (fun K ↦ scaleWalshCLM ∘L finProdCLM (fun j ↦ uStepCLM j (μSeq j)) K)
          atTop (𝓝 (scaleWalshCLM ∘L U_prod)) := tendsto_const_nhds.mul hUprod_lim
      exact tendsto_nhds_unique h1 (h2.congr fun K ↦ (finProdCLM_mStep_intertwine _ K).symm)
    rw [ContinuousLinearMap.comp_assoc, hM_inter, ← ContinuousLinearMap.comp_assoc,
      ← scaleWalshCLM_comm_mulScalarCLM, ContinuousLinearMap.comp_assoc]
  have hU_lim : Tendsto
      (fun K : ℕ ↦ mulScalarCLM (Complex.exp (2 * Real.pi * Complex.I * (θ₀ : ℂ))) ∘L
        finProdCLM (fun j ↦ uStepCLM j (Complex.exp (2 * Real.pi * Complex.I * (θ' j : ℂ)))) K)
      atTop (𝓝 U_clm) := by
    have h1 : Complex.exp (2 * Real.pi * Complex.I * (θ₀ : ℂ)) = ζ := hζ_exp.symm
    have h2 : (fun j ↦ uStepCLM j (Complex.exp (2 * Real.pi * Complex.I * (θ' j : ℂ)))) =
        fun j ↦ uStepCLM j (μSeq j) :=
      funext fun j ↦ congrArg (uStepCLM j) (hlam_exp j).symm
    rw [h1, h2]
    exact tendsto_const_nhds.mul hUprod_lim
  let μ : Measure HSpace := ProbabilityTheory.hilbertGaussian 0 covWalshCLM
  obtain ⟨hnull, hT_mp, hwm⟩ :=
    measurePreserving_and_weakMixing_covWalshCLM hθ_ne hθ0 hθ_step hU_lim hinter hU_iso hU_surj
  let T_me : HSpace ≃ᵐ HSpace :=
    { toFun := T_clm
      invFun := T_inv_clm
      left_inv := fun x ↦ DFunLike.congr_fun hTinv_comp_T x
      right_inv := fun x ↦ DFunLike.congr_fun hT_comp_inv x
      measurable_toFun := T_clm.continuous.measurable
      measurable_invFun := T_inv_clm.continuous.measurable }
  have hT_symm_mp : MeasurePreserving T_me.symm μ μ := hT_mp.symm T_me
  let x₀ : HSpace := singleComplexVec ∅ 1
  have hx0_norm : ‖x₀‖ = 1 := by
    have hsq : ‖x₀‖ ^ 2 = 1 := by
      rw [norm_sq_hspace_eq_tsum_coordComplex,
        tsum_eq_single ∅ (fun F hF ↦ by rw [coordComplex_singleComplexVec, ite_eq_right hF]; simp),
        coordComplex_singleComplexVec, ite_eq_left rfl, norm_one, one_pow]
    nlinarith [norm_nonneg x₀]
  let eps : ℝ := δ / 8
  have heps_pos : 0 < eps := by dsimp [eps]; positivity
  let A : Set HSpace := Metric.ball x₀ eps
  have hA_meas : MeasurableSet A := measurableSet_ball
  have hA_pos : 0 < μ A := by
    have hcov : ProbabilityTheory.centeredCovarianceOperator μ = covWalshCLM :=
      ProbabilityTheory.centeredCovarianceOperator_hilbertGaussian 0
        isPositive_covWalshCLM mem_traceClass_covWalshCLM
    have hker : LinearMap.ker
        (ProbabilityTheory.centeredCovarianceOperator μ : HSpace →ₗ[ℝ] HSpace) = ⊥ := by
      rw [hcov]; exact ker_covWalshCLM_eq_bot
    exact ProbabilityTheory.IsGaussian.measure_ball_pos_of_ker_centeredCovarianceOperator_eq_bot
      hker x₀ heps_pos
  have hiter_all (s : ℕ) (x : HSpace) : (⇑T_me)^[s] x = (T_clm ^ s) x := by
    change (⇑T_clm)^[s] x = (T_clm ^ s) x
    induction s with
    | zero => simp
    | succ m ihm => rw [Function.iterate_succ_apply', pow_succ', mul_apply_eq_comp, ihm]
  have hnonrec : ∀ r ∈ Q, A ∩ (⇑T_me)^[r] ⁻¹' A = ∅ := by
    intro r hr
    ext x
    simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_empty_iff_false, iff_false, not_and]
    intro hxA hTxA
    rw [Metric.mem_ball, dist_eq_norm] at hxA hTxA
    rw [hiter_all r x] at hTxA
    have hM_pow_lim : Tendsto
        (fun K ↦ finProdCLM (fun j ↦ mStepCLM j ((μSeq j) ^ r)) K) atTop (𝓝 (M_op ^ r)) := by
      have hpow (s K : ℕ) : (finProdCLM (fun j ↦ mStepCLM j (μSeq j)) K) ^ s =
          finProdCLM (fun j ↦ mStepCLM j ((μSeq j) ^ s)) K := by
        induction s with
        | zero =>
          simp only [pow_zero, ContinuousLinearMap.one_def]
          clear hQ_inf
          induction K with
          | zero => rw [finProdCLM_zero]
          | succ K ihK => rw [finProdCLM_succ, ← ihK, mStepCLM_one, ContinuousLinearMap.comp_id]
        | succ m ihm =>
          rw [pow_succ, ihm, ContinuousLinearMap.mul_def, finProdCLM_mStep_mul]
          simp only [pow_succ]
      have hlim_pow (s : ℕ) : Tendsto (fun K ↦ (finProdCLM (fun j ↦ mStepCLM j (μSeq j)) K) ^ s)
          atTop (𝓝 (M_op ^ s)) := by
        induction s with
        | zero => simp
        | succ m ihm => simp only [pow_succ]; exact ihm.mul hM_lim
      exact (hlim_pow r).congr (hpow r)
    have hMr_sub_id : ‖M_op ^ r - ContinuousLinearMap.id ℝ HSpace‖ ≤ δ / 8 := by
      have hbd_r (j : ℕ) :
          ‖mStepCLM j ((μSeq j) ^ r) - ContinuousLinearMap.id ℝ HSpace‖ ≤ c_bd j :=
        (norm_mStepCLM_sub_id_le j ((μSeq j) ^ r)).trans (hstep_bd j hr)
      obtain ⟨L_r, hLr_lim, hLr_bd⟩ := exists_tendsto_finProdCLM hc_sum hbd_r
      have hL_eq : M_op ^ r = L_r := tendsto_nhds_unique hM_pow_lim hLr_lim
      rw [hL_eq]
      rw [hc_tsum] at hLr_bd
      exact hLr_bd.trans hexp_η_sub
    have hM_pow_comm (m : ℕ) : (M_op ^ m) ∘L mulScalarCLM ζ = mulScalarCLM ζ ∘L (M_op ^ m) := by
      induction m with
      | zero => simp [ContinuousLinearMap.one_def]
      | succ l ihl =>
        rw [pow_succ, ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_assoc,
          hM_comm_ζ ζ, ← ContinuousLinearMap.comp_assoc, ihl, ContinuousLinearMap.comp_assoc]
    have hTr_all (m : ℕ) : T_clm ^ m = mulScalarCLM (ζ ^ m) ∘L (M_op ^ m) := by
      dsimp [T_clm]
      induction m with
      | zero => simp [ContinuousLinearMap.one_def, mulScalarCLM_one]
      | succ l ihl =>
        have hstep :
            (mulScalarCLM (ζ ^ l) ∘L (M_op ^ l)) ∘L (mulScalarCLM ζ ∘L M_op) =
              (mulScalarCLM (ζ ^ l) ∘L mulScalarCLM ζ) ∘L ((M_op ^ l) ∘L M_op) := by
          rw [ContinuousLinearMap.comp_assoc, ← ContinuousLinearMap.comp_assoc (M_op ^ l),
            hM_pow_comm l, ContinuousLinearMap.comp_assoc (mulScalarCLM ζ),
            ← ContinuousLinearMap.comp_assoc (mulScalarCLM (ζ ^ l))]
        have hpow_m : (M_op ^ l) ∘L M_op = M_op ^ (l + 1) := by
          rw [pow_succ, ContinuousLinearMap.mul_def]
        rw [pow_succ, ihl, ContinuousLinearMap.mul_def, hstep, mulScalarCLM_comp, ← pow_succ,
          hpow_m]
    have hTr_eq : T_clm ^ r = mulScalarCLM (ζ ^ r) ∘L (M_op ^ r) := hTr_all r
    have hscalar_norm (w : ℂ) (v : HSpace) : ‖mulScalarCLM w v‖ = ‖w‖ * ‖v‖ := by
      have hsq : ‖mulScalarCLM w v‖ ^ 2 = (‖w‖ * ‖v‖) ^ 2 := by
        rw [norm_sq_hspace_eq_tsum_coordComplex, mul_pow, norm_sq_hspace_eq_tsum_coordComplex,
          ← tsum_mul_left]
        refine tsum_congr fun F ↦ ?_
        rw [coordComplex_mulScalarCLM, norm_mul, mul_pow]
      nlinarith [norm_nonneg (mulScalarCLM w v), mul_nonneg (norm_nonneg w) (norm_nonneg v)]
    have hTr_opNorm : ‖T_clm ^ r‖ ≤ 5 / 4 := by
      have hMr_norm : ‖M_op ^ r‖ ≤ 1 + δ / 8 := by
        have htri := norm_add_le (ContinuousLinearMap.id ℝ HSpace)
          (M_op ^ r - ContinuousLinearMap.id ℝ HSpace)
        rw [add_sub_cancel] at htri
        exact htri.trans (add_le_add norm_id_hspace_le_one hMr_sub_id)
      have hδ_le_2 : δ ≤ 2 := by
        refine (hζ_sep 1 h1).trans ?_
        rw [pow_one]
        refine (norm_sub_le _ _).trans ?_
        rw [hζ_norm, norm_one]; norm_num
      rw [hTr_eq]
      refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun v ↦ ?_
      rw [ContinuousLinearMap.comp_apply, hscalar_norm, norm_pow, hζ_norm, one_pow, one_mul]
      exact ((M_op ^ r).le_opNorm v).trans (mul_le_mul_of_nonneg_right
        (by linarith) (norm_nonneg v))
    have hdiff_x0 : δ - δ / 8 ≤ ‖(T_clm ^ r) x₀ - x₀‖ := by
      have hdecomp : (T_clm ^ r) x₀ - x₀ =
          mulScalarCLM (ζ ^ r - 1) x₀ +
            mulScalarCLM (ζ ^ r) ((M_op ^ r - ContinuousLinearMap.id ℝ HSpace) x₀) := by
        rw [hTr_eq, ContinuousLinearMap.comp_apply, sub_apply,
          ContinuousLinearMap.id_apply, map_sub]
        have hsub_sc : mulScalarCLM (ζ ^ r - 1) x₀ = mulScalarCLM (ζ ^ r) x₀ - x₀ := by
          refine ext_coordComplex fun F ↦ ?_
          have hsub_c : coordComplex (mulScalarCLM (ζ ^ r) x₀ - x₀ : HSpace) F =
              coordComplex (mulScalarCLM (ζ ^ r) x₀) F - coordComplex x₀ F :=
            coordComplex_sub _ _ F
          rw [hsub_c, coordComplex_mulScalarCLM, coordComplex_mulScalarCLM]; ring
        rw [hsub_sc]; abel
      have hmain_norm : δ ≤ ‖mulScalarCLM (ζ ^ r - 1) x₀‖ := by
        rw [hscalar_norm, hx0_norm, mul_one]
        exact hζ_sep r hr
      have herr_norm :
          ‖mulScalarCLM (ζ ^ r) ((M_op ^ r - ContinuousLinearMap.id ℝ HSpace) x₀)‖ ≤ δ / 8 := by
        rw [hscalar_norm, norm_pow, hζ_norm, one_pow, one_mul]
        exact ((M_op ^ r - ContinuousLinearMap.id ℝ HSpace).le_opNorm x₀).trans
          (by rw [hx0_norm, mul_one]; exact hMr_sub_id)
      have htri := norm_add_le ((T_clm ^ r) x₀ - x₀)
        (-mulScalarCLM (ζ ^ r) ((M_op ^ r - ContinuousLinearMap.id ℝ HSpace) x₀))
      have heq_sub : ((T_clm ^ r) x₀ - x₀) +
          (-mulScalarCLM (ζ ^ r) ((M_op ^ r - ContinuousLinearMap.id ℝ HSpace) x₀)) =
            mulScalarCLM (ζ ^ r - 1) x₀ := by rw [hdecomp]; abel
      rw [heq_sub, norm_neg] at htri
      linarith
    have hstep_tri :
        ‖(T_clm ^ r) x₀ - x₀‖ ≤
          ‖(T_clm ^ r) x - x₀‖ + ‖(T_clm ^ r) (x - x₀)‖ := by
      have heq_v : (T_clm ^ r) x₀ - x₀ = ((T_clm ^ r) x - x₀) - (T_clm ^ r) (x - x₀) := by
        rw [map_sub]; abel
      rw [heq_v]
      exact norm_sub_le _ _
    have hTx_diff : ‖(T_clm ^ r) (x - x₀)‖ ≤ (5 / 4) * eps := by
      calc
        ‖(T_clm ^ r) (x - x₀)‖ ≤ ‖T_clm ^ r‖ * ‖x - x₀‖ := (T_clm ^ r).le_opNorm _
        _ ≤ (5 / 4) * eps := mul_le_mul hTr_opNorm hxA.le (norm_nonneg _) (by norm_num)
    dsimp [eps] at hxA hTxA hTx_diff
    linarith
  exact ⟨HSpace, inferInstance, inferInstance, μ, inferInstance, hnull, T_me, A,
    hT_mp, hT_symm_mp, hwm, hA_meas, hA_pos, hnonrec⟩

/-- **Grivaux's criterion for weak mixing and non-recurrence (`sInf` formulation).**
Let `Q ⊆ ℕ` be an infinite set of positive integers with `1 ∈ Q`, let `ζ : ℂ` satisfy `‖ζ‖ = 1`
and `0 < sInf ((fun r ↦ ‖ζ ^ r - 1‖) '' Q)`, and let `lam : ℕ → ℂ` be unit complex numbers
different from `1` such that `sSup ((fun r ↦ ‖lam k ^ r - 1‖) '' Q) → 0` as `k → ∞`. Then there
exist a standard Borel probability space `(X, μ)` without atoms, an invertible measure-preserving
weakly mixing transformation `T : X ≃ᵐ X`, and a measurable set `A` with `0 < μ A` such that
`A ∩ (⇑T)^[r] ⁻¹' A = ∅` for every `r ∈ Q`. -/
theorem exists_weaklyMixing_nonRecurrence_of_uniform_approx
    {Q : Set ℕ} (hQ_inf : Q.Infinite) (hQ_pos : ∀ r ∈ Q, 0 < r) (h1 : 1 ∈ Q)
    {ζ : ℂ} (hζ_norm : ‖ζ‖ = 1)
    (hζ_inf : 0 < sInf ((fun r ↦ ‖ζ ^ r - 1‖) '' Q))
    {lam : ℕ → ℂ} (hlam_norm : ∀ k, ‖lam k‖ = 1) (hlam_ne : ∀ k, lam k ≠ 1)
    (hlam_sup : Tendsto (fun k ↦ sSup ((fun r ↦ ‖lam k ^ r - 1‖) '' Q)) atTop (𝓝 0)) :
    ∃ (X : Type) (_ : MeasurableSpace X) (_ : StandardBorelSpace X)
      (μ : Measure X) (_ : IsProbabilityMeasure μ) (_ : NullSingletonClass μ)
      (T : X ≃ᵐ X) (A : Set X),
      MeasurePreserving T μ μ ∧
      MeasurePreserving T.symm μ μ ∧
      IsWeaklyMixing T μ ∧
      MeasurableSet A ∧
      0 < μ A ∧
      ∀ r ∈ Q, A ∩ (⇑T)^[r] ⁻¹' A = ∅ := by
  have hbdd : BddBelow ((fun r ↦ ‖ζ ^ r - 1‖) '' Q) :=
    ⟨0, by rintro _ ⟨r, _, rfl⟩; exact norm_nonneg _⟩
  exact exists_weaklyMixing_nonRecurrence_of_uniform_approx' hQ_inf hQ_pos h1 hζ_norm hζ_inf
    (fun r hr ↦ csInf_le hbdd ⟨r, hr, rfl⟩) hlam_norm hlam_ne hlam_sup

end Papers.arxiv_2610_33710
