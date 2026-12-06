module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Denis Zorba, David Šiška, Lukasz Szpruch,
   "Mirror descent actor-critic methods for entropy regularised MDPs in general spaces:
   stability and convergence", arXiv:2602.10838, https://arxiv.org/abs/2602.10838. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_10838.Defs
public import PaperLib.InformationTheory.KullbackLeibler.ExponentialWeights

import Mathlib.MeasureTheory.Measure.TotalVariation.Basic
import Mathlib.Probability.Kernel.MeasurableIntegral
import TauCeti.InformationTheory.KullbackLeibler.ChangeOfReference
import TauCeti.InformationTheory.KullbackLeibler.Pinsker

/-!
# Mirror-Descent Policy Update, Variational Tools, and KL Bounds (`arXiv:2602.10838`)

Pointwise and integrated mirror-descent policy updates on `Π_μ`, integrability and zero-mean
properties of `approxAdvantage`, variational optimality and uniqueness, general convex and
mirror-descent three-point Bregman inequalities, normalized log-density recursions
(`lemma:log_recursion`), and consecutive Kullback–Leibler divergence bounds
(`lemma:consecutive_KL_bounded` and an `O(λ^2)` Pinsker bound) under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2602_10838.approxAdvantage_eq_linearQApprox_add_normalizedLogDensity`,
  `Papers.arxiv_2602_10838.measurable_approxAdvantage`,
  `Papers.arxiv_2602_10838.abs_approxAdvantage_le`,
  `Papers.arxiv_2602_10838.approxAdvantage_integral_eq_zero`: measurability, uniform bounds,
  and zero-mean property of `approxAdvantage`.
* `Papers.arxiv_2602_10838.mdPotential`, `Papers.arxiv_2602_10838.mdNextPolicy`,
  `Papers.arxiv_2602_10838.mdNextPolicy_toKernel_apply`,
  `Papers.arxiv_2602_10838.mdNextPolicy_minimizes_pointwise`,
  `Papers.arxiv_2602_10838.mdNextPolicy_nonpos_step`,
  `Papers.arxiv_2602_10838.eq_of_attains_md_min`,
  `Papers.arxiv_2602_10838.mirrorDescentObj`,
  `Papers.arxiv_2602_10838.exactMdNextPolicy`: mirror-descent update, exponential-weights
  identification, pointwise/integrated optimality, uniqueness, and exact-advantage counterpart.
* `Papers.arxiv_2602_10838.admissibleMeasureSet`,
  `Papers.arxiv_2602_10838.threePoint_bregman_convex`,
  `Papers.arxiv_2602_10838.mdNextPolicy_three_point`: general convex Bregman three-point
  inequality on `M_μ` and exact mirror-descent three-point identity.
* `Papers.arxiv_2602_10838.mdNextPolicy_normalizedLogDensity_eq`,
  `Papers.arxiv_2602_10838.norm_normalizedLogDensityBB_mdNextPolicy_le_abs`,
  `Papers.arxiv_2602_10838.norm_normalizedLogDensityBB_mdNextPolicy_le`: normalized log-density
  recursion (`lemma:log_recursion`, unconditional `|1 - τ * lam|` and repaired `0 ≤ 1 - τ * lam`).
* `Papers.arxiv_2602_10838.klDiv_mdNextPolicy_self_le`,
  `Papers.arxiv_2602_10838.klDiv_mdNextPolicy_self_le_sq`,
  `Papers.arxiv_2602_10838.exists_lt_klDiv_mdNextPolicy_self_of_zero`: consecutive KL bounds and
  counterexample to the unamended bound of `lemma:consecutive_KL_bounded`.

## Source correspondence

* `arxiv_11_02-3.tex`: Sections 2, 3, and Appendices B–C
  (Definition 2.1, `Eq. (17)`, lines `L668-676`,
  `L835-866`, `L1002-1025`).

## Formalization Notes

* `lemma:log_recursion` (`L332-338`, `L860-863` of `arXiv:2602.10838`): the proof takes the
  `B_b(S×A)` norm of `(1 - τλ) l_n - λ(Q - ∫ Q dμ)` and omits `|·|` around `1 - τλ`; when
  `τ * lam > 1`, `‖l_{n+1}‖ ≤ (1 - τλ) ‖l_n‖ + 2λ ‖θ^{n+1}‖` can fail (counterexample in
  `Errata.lean`). `norm_normalizedLogDensityBB_mdNextPolicy_le_abs` proves the unconditional
  `|1 - τ * lam|` bound, while `norm_normalizedLogDensityBB_mdNextPolicy_le` assumes
  `0 ≤ 1 - τ * lam` and `0 ≤ lam`.
* `lemma:consecutive_KL_bounded` (`L1002-1025` of `arXiv:2602.10838`) drops the subtracting
  baseline integral `∫_A (Q(s,a';θ^{n+1}) + τ log(dπ^n/dμ)(s,a')) π^n(da'|s)` from
  `def:approximate_advantage_def` (`L205-206`) at `L1018`, claiming
  `KL(π^{n+1}(·|s) | π^n(·|s)) ≤ (λ / (1 - λτ)) |θ^{n+1}|_2`. When `θ^{n+1} = 0` and
  `π^n(·|s) ≠ μ`, `mdPotential` contracts toward `μ` (`l_{n+1} = (1 - τλ) l_n`), giving
  `KL(π^{n+1}(·|s) | π^n(·|s)) > 0` (`exists_lt_klDiv_mdNextPolicy_self_of_zero`). Retaining
  the baseline terms via `TauCeti.llr_add_llr` yields the repaired bound
  `(lam / (1 - lam * τ)) * (2 * ‖θ‖ + τ * (klDiv (pi.toKernel s) μ).toReal)`
  (`klDiv_mdNextPolicy_self_le`) as well as the `O(lam^2)` bound
  `klDiv_mdNextPolicy_self_le_sq`.
-/

public section

open MeasureTheory ProbabilityTheory InformationTheory Set
open scoped ENNReal NNReal

namespace Papers.arxiv_2602_10838

section Helpers

private theorem tilted_add_const_self {α : Type*} [MeasurableSpace α] (ν : Measure α)
    (V : α → ℝ) (c : ℝ) : ν.tilted (fun x ↦ V x + c) = ν.tilted V := by
  simp only [Measure.tilted, Real.exp_add, integral_mul_const,
    mul_div_mul_right _ _ (Real.exp_pos c).ne']

private theorem integrable_exp_bb {α : Type*} [MeasurableSpace α] (ν : Measure α)
    [IsFiniteMeasure ν] (f : BoundedBorelMap α ℝ) :
    Integrable (fun x : α ↦ Real.exp (f x)) ν :=
  (integrable_const (Real.exp ‖f‖)).mono'
    (Real.continuous_exp.measurable.comp f.measurable).aestronglyMeasurable
    (ae_of_all _ fun x ↦ by
      rw [Real.norm_of_nonneg (Real.exp_nonneg _)]
      exact Real.exp_le_exp.mpr ((le_abs_self _).trans (f.norm_coe_le_norm x)))

private theorem partition_bounds_bb {α : Type*} [MeasurableSpace α] (ν : Measure α)
    [IsProbabilityMeasure ν] (f : BoundedBorelMap α ℝ) :
    Real.exp (-‖f‖) ≤ ∫ x : α, Real.exp (f x) ∂ν ∧
      ∫ x : α, Real.exp (f x) ∂ν ≤ Real.exp ‖f‖ := by
  have hexp := integrable_exp_bb ν f
  refine ⟨(by simpa using integral_mono (integrable_const _) hexp fun x ↦
      Real.exp_le_exp.mpr (neg_le_of_abs_le (f.norm_coe_le_norm x))),
    (integral_mono hexp (integrable_const _) fun x ↦
      Real.exp_le_exp.mpr ((le_abs_self _).trans (f.norm_coe_le_norm x))).trans_eq
      (by simp)⟩

private theorem tilted_density_bounds_bb {α : Type*} [MeasurableSpace α] (ν : Measure α)
    [IsProbabilityMeasure ν] (f : BoundedBorelMap α ℝ) (x : α) :
    Real.exp (-(2 * ‖f‖)) ≤ Real.exp (f x) / ∫ y : α, Real.exp (f y) ∂ν ∧
      Real.exp (f x) / ∫ y : α, Real.exp (f y) ∂ν ≤ Real.exp (2 * ‖f‖) := by
  have hb := partition_bounds_bb ν f
  have hZ : 0 < ∫ y : α, Real.exp (f y) ∂ν := integral_exp_pos (integrable_exp_bb ν f)
  have hf := f.norm_coe_le_norm x
  refine ⟨(le_div_iff₀ hZ).mpr ?_, (div_le_iff₀ hZ).mpr ?_⟩
  · calc Real.exp (-(2 * ‖f‖)) * ∫ y : α, Real.exp (f y) ∂ν
        ≤ Real.exp (-(2 * ‖f‖)) * Real.exp ‖f‖ :=
          mul_le_mul_of_nonneg_left hb.2 (Real.exp_nonneg _)
      _ = Real.exp (-‖f‖) := by rw [← Real.exp_add]; congr 1; ring
      _ ≤ Real.exp (f x) := Real.exp_le_exp.mpr (neg_le_of_abs_le hf)
  · calc Real.exp (f x) ≤ Real.exp ‖f‖ := Real.exp_le_exp.mpr ((le_abs_self _).trans hf)
      _ = Real.exp (2 * ‖f‖) * Real.exp (-‖f‖) := by rw [← Real.exp_add]; congr 1; ring
      _ ≤ Real.exp (2 * ‖f‖) * ∫ y : α, Real.exp (f y) ∂ν :=
          mul_le_mul_of_nonneg_left hb.1 (Real.exp_nonneg _)

private theorem expWeightsUpdate_three_point {α : Type*} [MeasurableSpace α]
    {P R : Measure α} [IsProbabilityMeasure P] [IsProbabilityMeasure R]
    {h : α → ℝ} (hh : AEMeasurable h P) {M : ℝ} (hM : ∀ᵐ x ∂P, |h x| ≤ M)
    (hkl : klDiv R P ≠ ⊤) (lam : ℝ) :
    lam * ∫ x : α, h x ∂R + (klDiv R P).toReal =
      (klDiv R (expWeightsUpdate P lam h)).toReal +
        lam * ∫ x : α, h x ∂(expWeightsUpdate P lam h) +
        (klDiv (expWeightsUpdate P lam h) P).toReal := by
  have hvar := mirror_descent_variational_eq hh hM hkl lam
  have hobj := mirror_descent_obj_expWeightsUpdate hh hM lam
  linarith

private theorem expWeightsUpdate_minimizes {α : Type*} [MeasurableSpace α]
    {P R : Measure α} [IsProbabilityMeasure P] [IsProbabilityMeasure R]
    {h : α → ℝ} (hh : AEMeasurable h P) {M : ℝ} (hM : ∀ᵐ x ∂P, |h x| ≤ M)
    (hkl : klDiv R P ≠ ⊤) {lam : ℝ} (hlam : 0 < lam) :
    ∫ x : α, h x ∂(expWeightsUpdate P lam h) +
        (1 / lam) * (klDiv (expWeightsUpdate P lam h) P).toReal ≤
      ∫ x : α, h x ∂R + (1 / lam) * (klDiv R P).toReal := by
  have h3 := expWeightsUpdate_three_point hh hM hkl lam
  have hnonneg : 0 ≤ (klDiv R (expWeightsUpdate P lam h)).toReal := ENNReal.toReal_nonneg
  have hdiv : lam * (1 / lam) = 1 := mul_one_div_cancel hlam.ne'
  have hmul : lam * (∫ x : α, h x ∂(expWeightsUpdate P lam h) +
        (1 / lam) * (klDiv (expWeightsUpdate P lam h) P).toReal) ≤
      lam * (∫ x : α, h x ∂R + (1 / lam) * (klDiv R P).toReal) := by
    rw [mul_add, ← mul_assoc, hdiv, one_mul, mul_add, ← mul_assoc, hdiv, one_mul]
    linarith
  exact le_of_mul_le_mul_left hmul hlam

private theorem llr_toKernel_mu {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]
    {μ : Measure A} [IsProbabilityMeasure μ] (pi : AdmissiblePolicy S A μ) (s : S) :
    llr (pi.toKernel s) μ =ᵐ[μ] fun a : A ↦ pi.logDensity s a := by
  rw [AdmissiblePolicy.toKernel_apply]
  filter_upwards [log_rnDeriv_tilted_left_self (integrable_exp_potential μ pi.potential s)]
    with a ha
  rw [llr_def, AdmissiblePolicy.logDensity_def, policyPartition_def]
  exact ha

private theorem klFun_le_sq_sub_one_of_nonneg {u : ℝ} (hu : 0 ≤ u) :
    klFun u ≤ (u - 1) ^ 2 := by
  rcases hu.eq_or_lt with rfl | hpos
  · simp [klFun_zero]
  · have hmul := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos hpos) hpos.le
    rw [klFun_apply]
    linarith

private theorem abs_integral_sub_integral_le_mul_tvDist {α : Type*} [MeasurableSpace α]
    {m₁ m₂ : Measure α} [IsProbabilityMeasure m₁] [IsProbabilityMeasure m₂] (hac : m₁ ≪ m₂)
    {g : α → ℝ} (hg : Measurable g) {M : ℝ} (hM : ∀ x : α, |g x| ≤ M) :
    |∫ x : α, g x ∂m₁ - ∫ x : α, g x ∂m₂| ≤ M * tvDist m₁ m₂ := by
  have hm1 : Integrable g m₁ :=
    Integrable.of_bound hg.aestronglyMeasurable M (ae_of_all _ hM)
  have hm2 : Integrable g m₂ :=
    Integrable.of_bound hg.aestronglyMeasurable M (ae_of_all _ hM)
  have hrn_int : Integrable (fun x : α ↦ (m₁.rnDeriv m₂ x).toReal * g x) m₂ :=
    (integrable_toReal_rnDeriv_mul_iff hac).mpr hm1
  have hdiff : ∫ x : α, g x ∂m₁ - ∫ x : α, g x ∂m₂ =
      ∫ x : α, ((m₁.rnDeriv m₂ x).toReal - 1) * g x ∂m₂ := by
    rw [← integral_toReal_rnDeriv_mul hac, ← integral_sub hrn_int hm2]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    ring
  have habs_int : Integrable (fun x : α ↦ |1 - (m₁.rnDeriv m₂ x).toReal|) m₂ :=
    ((integrable_const (1 : ℝ)).sub Measure.integrable_toReal_rnDeriv).abs
  rw [hdiff, tvDist_eq_integral_abs_rnDeriv_of_ac hac]
  calc |∫ x : α, ((m₁.rnDeriv m₂ x).toReal - 1) * g x ∂m₂|
      ≤ ∫ x : α, |((m₁.rnDeriv m₂ x).toReal - 1) * g x| ∂m₂ :=
        abs_integral_le_integral_abs
    _ ≤ ∫ x : α, M * |1 - (m₁.rnDeriv m₂ x).toReal| ∂m₂ := by
        refine integral_mono_of_nonneg (ae_of_all _ fun _ ↦ abs_nonneg _)
          (habs_int.const_mul M) (ae_of_all _ fun x ↦ ?_)
        dsimp only
        rw [abs_mul, abs_sub_comm ((m₁.rnDeriv m₂ x).toReal) 1, mul_comm M]
        exact mul_le_mul_of_nonneg_left (hM x) (abs_nonneg _)
    _ = M * ∫ x : α, |1 - (m₁.rnDeriv m₂ x).toReal| ∂m₂ := integral_const_mul M _

end Helpers

section ApproxAdvantage

variable {S A : Type*} [MeasurableSpace S] [MeasurableSpace A] {N : ℕ}
variable {μ : Measure A} [IsProbabilityMeasure μ]

/-- Pointwise norm bound `|linearQApprox φ θ sa| ≤ ‖θ‖` under `HasBoundedFeatures φ`. -/
theorem abs_linearQApprox_le {φ : S × A → EuclideanSpace ℝ (Fin N)} (hφ : HasBoundedFeatures φ)
    (θ : EuclideanSpace ℝ (Fin N)) (sa : S × A) :
    |linearQApprox φ θ sa| ≤ ‖θ‖ := by
  rw [linearQApprox_def]
  calc |inner ℝ θ (φ sa)|
      ≤ ‖θ‖ * ‖φ sa‖ := abs_real_inner_le_norm θ (φ sa)
    _ ≤ ‖θ‖ * 1 :=
        mul_le_mul_of_nonneg_left ((hasBoundedFeatures_iff.mp hφ).2 sa) (norm_nonneg θ)
    _ = ‖θ‖ := mul_one _

/-- Uniform supremum norm bound `‖linearQApproxBB hφ θ‖ ≤ ‖θ‖`. -/
theorem norm_linearQApproxBB_le {φ : S × A → EuclideanSpace ℝ (Fin N)}
    (hφ : HasBoundedFeatures φ) (θ : EuclideanSpace ℝ (Fin N)) :
    ‖linearQApproxBB hφ θ‖ ≤ ‖θ‖ :=
  (BoundedBorelMap.norm_le (norm_nonneg θ)).mpr fun sa ↦ by
    simpa [Real.norm_eq_abs] using abs_linearQApprox_le hφ θ sa

/-- Equivalent representation of `approxAdvantage` using the normalized log-density
`pi.normalizedLogDensity` in place of `pi.logDensity`. -/
theorem approxAdvantage_eq_linearQApprox_add_normalizedLogDensity
    {φ : S × A → EuclideanSpace ℝ (Fin N)} (hφ : HasBoundedFeatures φ)
    (τ : ℝ) (θ : EuclideanSpace ℝ (Fin N)) (pi : AdmissiblePolicy S A μ) (s : S) (a : A) :
    approxAdvantage φ τ θ pi (s, a) =
      linearQApprox φ θ (s, a) + τ * pi.normalizedLogDensity s a -
        ∫ a' : A, (linearQApprox φ θ (s, a') + τ * pi.normalizedLogDensity s a')
          ∂(pi.toKernel s) := by
  let g : BoundedBorelMap (S × A) ℝ := linearQApproxBB hφ θ + τ • pi.normalizedLogDensityBB
  have hg_int : Integrable
      (fun a' : A ↦ linearQApprox φ θ (s, a') + τ * pi.normalizedLogDensity s a')
      (pi.toKernel s) :=
    ((g.compL (fun a' ↦ (s, a')) measurable_prodMk_left).integrable (pi.toKernel s)).congr
      (ae_of_all _ fun a' ↦ by simp [g, BoundedBorelMap.compL_apply, smul_eq_mul])
  let c : ℝ := τ * ∫ a'' : A, pi.logDensity s a'' ∂μ
  have hshift : (fun a' : A ↦ linearQApprox φ θ (s, a') + τ * pi.logDensity s a') =
      fun a' : A ↦ (linearQApprox φ θ (s, a') + τ * pi.normalizedLogDensity s a') + c := by
    ext a'
    rw [pi.normalizedLogDensity_def]
    dsimp [c]
    ring
  have hpt := congrFun hshift a
  rw [approxAdvantage_def, hpt, hshift, integral_add hg_int (integrable_const c)]
  simp only [integral_const, probReal_univ, smul_eq_mul, one_mul]
  ring

/-- Joint measurability of `(s, a) ↦ approxAdvantage φ τ θ pi (s, a)` on `S × A`. -/
@[fun_prop]
theorem measurable_approxAdvantage {φ : S × A → EuclideanSpace ℝ (Fin N)}
    (hφ : HasBoundedFeatures φ) (τ : ℝ) (θ : EuclideanSpace ℝ (Fin N))
    (pi : AdmissiblePolicy S A μ) :
    Measurable (approxAdvantage φ τ θ pi) := by
  have hgm : StronglyMeasurable
      (fun p : S × A ↦ linearQApprox φ θ p + τ * pi.logDensity p.1 p.2) :=
    ((measurable_linearQApprox hφ θ).add
      (measurable_const.mul pi.measurable_logDensity)).stronglyMeasurable
  have hmean : StronglyMeasurable
      (fun s : S ↦ ∫ a' : A, (linearQApprox φ θ (s, a') + τ * pi.logDensity s a')
        ∂(pi.toKernel s)) :=
    hgm.integral_kernel_prod_right' (κ := pi.toKernel)
  have heq : approxAdvantage φ τ θ pi =
      fun sa : S × A ↦ (linearQApprox φ θ sa + τ * pi.logDensity sa.1 sa.2) -
        ∫ a' : A, (linearQApprox φ θ (sa.1, a') + τ * pi.logDensity sa.1 a')
          ∂(pi.toKernel sa.1) := funext (approxAdvantage_def φ τ θ pi)
  rw [heq]
  exact ((measurable_linearQApprox hφ θ).add (measurable_const.mul pi.measurable_logDensity)).sub
    (hmean.measurable.comp measurable_fst)

/-- Uniform pointwise bound on `approxAdvantage` in terms of `‖θ‖` and
`‖pi.normalizedLogDensityBB‖`. -/
theorem abs_approxAdvantage_le_normalizedLogDensity {φ : S × A → EuclideanSpace ℝ (Fin N)}
    (hφ : HasBoundedFeatures φ) (τ : ℝ) (θ : EuclideanSpace ℝ (Fin N))
    (pi : AdmissiblePolicy S A μ) (sa : S × A) :
    |approxAdvantage φ τ θ pi sa| ≤ 2 * (‖θ‖ + |τ| * ‖pi.normalizedLogDensityBB‖) := by
  rcases sa with ⟨s, a⟩
  rw [approxAdvantage_eq_linearQApprox_add_normalizedLogDensity hφ τ θ pi s a]
  set B : ℝ := ‖θ‖ + |τ| * ‖pi.normalizedLogDensityBB‖
  have hpt : ∀ a' : A,
      |linearQApprox φ θ (s, a') + τ * pi.normalizedLogDensity s a'| ≤ B := fun a' ↦ by
    have hl : |pi.normalizedLogDensity s a'| ≤ ‖pi.normalizedLogDensityBB‖ := by
      simpa using pi.normalizedLogDensityBB.norm_coe_le_norm (s, a')
    exact (abs_add_le _ _).trans (by
      rw [abs_mul]
      exact add_le_add (abs_linearQApprox_le hφ θ (s, a'))
        (mul_le_mul_of_nonneg_left hl (abs_nonneg τ)))
  have hint_abs :
      |∫ a' : A, (linearQApprox φ θ (s, a') + τ * pi.normalizedLogDensity s a')
          ∂(pi.toKernel s)| ≤ B :=
    (abs_integral_le_integral_abs).trans
      ((integral_mono_of_nonneg (ae_of_all _ fun _ ↦ abs_nonneg _)
        (integrable_const B) (ae_of_all _ hpt)).trans_eq
        (by rw [integral_const, probReal_univ, smul_eq_mul, one_mul]))
  exact (abs_sub _ _).trans (by linarith [hpt a])

/-- Uniform pointwise bound on `approxAdvantage` in terms of `‖θ‖` and `‖pi.potential‖`. -/
theorem abs_approxAdvantage_le {φ : S × A → EuclideanSpace ℝ (Fin N)} (hφ : HasBoundedFeatures φ)
    (τ : ℝ) (θ : EuclideanSpace ℝ (Fin N)) (pi : AdmissiblePolicy S A μ) (sa : S × A) :
    |approxAdvantage φ τ θ pi sa| ≤ 2 * (‖θ‖ + 2 * |τ| * ‖pi.potential‖) := by
  have hnorm : ‖pi.normalizedLogDensityBB‖ ≤ 2 * ‖pi.potential‖ :=
    (BoundedBorelMap.norm_le (by positivity)).mpr fun p ↦ by
      simpa using pi.abs_normalizedLogDensity_le p.1 p.2
  calc |approxAdvantage φ τ θ pi sa|
      ≤ 2 * (‖θ‖ + |τ| * ‖pi.normalizedLogDensityBB‖) :=
        abs_approxAdvantage_le_normalizedLogDensity hφ τ θ pi sa
    _ ≤ 2 * (‖θ‖ + |τ| * (2 * ‖pi.potential‖)) := by gcongr
    _ = 2 * (‖θ‖ + 2 * |τ| * ‖pi.potential‖) := by ring

/-- Approximate advantage `approxAdvantage φ τ θ pi` bundled as a `BoundedBorelMap (S × A) ℝ`. -/
noncomputable def approxAdvantageBB {φ : S × A → EuclideanSpace ℝ (Fin N)}
    (hφ : HasBoundedFeatures φ) (τ : ℝ) (θ : EuclideanSpace ℝ (Fin N))
    (pi : AdmissiblePolicy S A μ) : BoundedBorelMap (S × A) ℝ :=
  BoundedBorelMap.ofFunction (approxAdvantage φ τ θ pi) (measurable_approxAdvantage hφ τ θ pi)
    ⟨2 * (‖θ‖ + 2 * |τ| * ‖pi.potential‖), by positivity, abs_approxAdvantage_le hφ τ θ pi⟩

@[simp]
theorem approxAdvantageBB_apply {φ : S × A → EuclideanSpace ℝ (Fin N)} (hφ : HasBoundedFeatures φ)
    (τ : ℝ) (θ : EuclideanSpace ℝ (Fin N)) (pi : AdmissiblePolicy S A μ) (sa : S × A) :
    approxAdvantageBB hφ τ θ pi sa = approxAdvantage φ τ θ pi sa :=
  BoundedBorelMap.ofFunction_apply _ _ _ sa

/-- Action-slice `a ↦ approxAdvantage φ τ θ pi (s, a)` is integrable against any finite measure on
`A`. -/
theorem integrable_approxAdvantage {φ : S × A → EuclideanSpace ℝ (Fin N)}
    (hφ : HasBoundedFeatures φ) (τ : ℝ) (θ : EuclideanSpace ℝ (Fin N))
    (pi : AdmissiblePolicy S A μ) (s : S) (m : Measure A) [IsFiniteMeasure m] :
    Integrable (fun a : A ↦ approxAdvantage φ τ θ pi (s, a)) m :=
  Integrable.of_bound
    ((measurable_approxAdvantage hφ τ θ pi).comp measurable_prodMk_left).aestronglyMeasurable
    (2 * (‖θ‖ + 2 * |τ| * ‖pi.potential‖))
    (ae_of_all _ fun a ↦ abs_approxAdvantage_le hφ τ θ pi (s, a))

/-- The approximate advantage function has zero mean under `pi.toKernel s` for every state `s`. -/
theorem approxAdvantage_integral_eq_zero {φ : S × A → EuclideanSpace ℝ (Fin N)}
    (hφ : HasBoundedFeatures φ) (τ : ℝ) (θ : EuclideanSpace ℝ (Fin N))
    (pi : AdmissiblePolicy S A μ) (s : S) :
    ∫ a : A, approxAdvantage φ τ θ pi (s, a) ∂(pi.toKernel s) = 0 := by
  let g : BoundedBorelMap (S × A) ℝ := linearQApproxBB hφ θ + τ • pi.logDensityBB
  have hg_int : Integrable (fun a : A ↦ linearQApprox φ θ (s, a) + τ * pi.logDensity s a)
      (pi.toKernel s) :=
    ((g.compL (fun a ↦ (s, a)) measurable_prodMk_left).integrable (pi.toKernel s)).congr
      (ae_of_all _ fun a ↦ by simp [g, BoundedBorelMap.compL_apply, smul_eq_mul])
  simp_rw [approxAdvantage_def]
  rw [integral_sub hg_int (integrable_const _)]
  simp only [integral_const, probReal_univ, smul_eq_mul, one_mul, sub_self]

/-- Joint measurability of `softAdvantage qPi vPi τ pi` on `S × A`. -/
@[fun_prop]
theorem measurable_softAdvantage (qPi : BoundedBorelMap (S × A) ℝ) (vPi : BoundedBorelMap S ℝ)
    (τ : ℝ) (pi : AdmissiblePolicy S A μ) :
    Measurable (softAdvantage qPi vPi τ pi) := by
  have heq : softAdvantage qPi vPi τ pi =
      fun sa : S × A ↦ qPi sa + τ * pi.logDensity sa.1 sa.2 - vPi sa.1 :=
    funext (softAdvantage_def qPi vPi τ pi)
  rw [heq]
  exact (qPi.measurable.add (measurable_const.mul pi.measurable_logDensity)).sub
    (vPi.measurable.comp measurable_fst)

/-- Uniform pointwise bound on `softAdvantage qPi vPi τ pi`. -/
theorem abs_softAdvantage_le (qPi : BoundedBorelMap (S × A) ℝ) (vPi : BoundedBorelMap S ℝ)
    (τ : ℝ) (pi : AdmissiblePolicy S A μ) (sa : S × A) :
    |softAdvantage qPi vPi τ pi sa| ≤ ‖qPi‖ + 2 * |τ| * ‖pi.potential‖ + ‖vPi‖ := by
  rw [softAdvantage_def]
  have hadd : |qPi sa + τ * pi.logDensity sa.1 sa.2| ≤ ‖qPi‖ + 2 * |τ| * ‖pi.potential‖ :=
    (abs_add_le _ _).trans (by
      rw [abs_mul]
      calc |qPi sa| + |τ| * |pi.logDensity sa.1 sa.2|
          ≤ ‖qPi‖ + |τ| * (2 * ‖pi.potential‖) :=
            add_le_add (qPi.norm_coe_le_norm sa)
              (mul_le_mul_of_nonneg_left (pi.abs_logDensity_le sa.1 sa.2) (abs_nonneg τ))
        _ = ‖qPi‖ + 2 * |τ| * ‖pi.potential‖ := by ring)
  exact (abs_sub _ _).trans (add_le_add hadd (vPi.norm_coe_le_norm sa.1))

end ApproxAdvantage

section MirrorDescentUpdate

variable {S A : Type*} [MeasurableSpace S] [MeasurableSpace A] {N : ℕ}
variable {μ : Measure A} [IsProbabilityMeasure μ]

/-- Bounded Borel log-potential `(1 - τ * lam) • pi.potential - lam • linearQApproxBB hφ θ`
generating one mirror-descent actor step. -/
noncomputable def mdPotential (φ : S × A → EuclideanSpace ℝ (Fin N)) (hφ : HasBoundedFeatures φ)
    (τ lam : ℝ) (θ : EuclideanSpace ℝ (Fin N)) (pi : AdmissiblePolicy S A μ) :
    BoundedBorelMap (S × A) ℝ :=
  (1 - τ * lam) • pi.potential - lam • linearQApproxBB hφ θ

theorem mdPotential_def (φ : S × A → EuclideanSpace ℝ (Fin N)) (hφ : HasBoundedFeatures φ)
    (τ lam : ℝ) (θ : EuclideanSpace ℝ (Fin N)) (pi : AdmissiblePolicy S A μ) :
    mdPotential φ hφ τ lam θ pi =
      (1 - τ * lam) • pi.potential - lam • linearQApproxBB hφ θ := by rfl

@[simp]
theorem mdPotential_apply (φ : S × A → EuclideanSpace ℝ (Fin N)) (hφ : HasBoundedFeatures φ)
    (τ lam : ℝ) (θ : EuclideanSpace ℝ (Fin N)) (pi : AdmissiblePolicy S A μ) (sa : S × A) :
    mdPotential φ hφ τ lam θ pi sa =
      (1 - τ * lam) * pi.potential sa - lam * linearQApprox φ θ sa := by
  simp [mdPotential_def]

/-- One-step policy mirror-descent update `π^{n+1} ∈ Π_μ`. -/
noncomputable def mdNextPolicy (φ : S × A → EuclideanSpace ℝ (Fin N)) (hφ : HasBoundedFeatures φ)
    (τ lam : ℝ) (θ : EuclideanSpace ℝ (Fin N)) (pi : AdmissiblePolicy S A μ) :
    AdmissiblePolicy S A μ :=
  ⟨mdPotential φ hφ τ lam θ pi⟩

@[simp]
theorem mdNextPolicy_potential (φ : S × A → EuclideanSpace ℝ (Fin N)) (hφ : HasBoundedFeatures φ)
    (τ lam : ℝ) (θ : EuclideanSpace ℝ (Fin N)) (pi : AdmissiblePolicy S A μ) :
    (mdNextPolicy φ hφ τ lam θ pi).potential = mdPotential φ hφ τ lam θ pi := by rfl

/-- Identification of `(mdNextPolicy ...).toKernel s` with `expWeightsUpdate (pi.toKernel s) lam`
along `approxAdvantage φ τ θ pi (s, ·)`. -/
theorem mdNextPolicy_toKernel_apply (φ : S × A → EuclideanSpace ℝ (Fin N))
    (hφ : HasBoundedFeatures φ) (τ lam : ℝ) (θ : EuclideanSpace ℝ (Fin N))
    (pi : AdmissiblePolicy S A μ) (s : S) :
    (mdNextPolicy φ hφ τ lam θ pi).toKernel s =
      expWeightsUpdate (pi.toKernel s) lam (fun a ↦ approxAdvantage φ τ θ pi (s, a)) := by
  let c : ℝ := lam * (τ * Real.log (policyPartition μ pi.potential s) +
    ∫ a' : A, (linearQApprox φ θ (s, a') + τ * pi.logDensity s a') ∂(pi.toKernel s))
  rw [AdmissiblePolicy.toKernel_apply, mdNextPolicy_potential, AdmissiblePolicy.toKernel_apply,
    expWeightsUpdate_def, tilted_tilted (integrable_exp_potential μ pi.potential s)]
  have hexp :
      (fun a : A ↦ pi.potential (s, a)) +
        (fun a : A ↦ -lam * approxAdvantage φ τ θ pi (s, a)) =
        fun a : A ↦ mdPotential φ hφ τ lam θ pi (s, a) + c := by
    ext a
    dsimp [c]
    rw [approxAdvantage_def, mdPotential_apply, AdmissiblePolicy.logDensity_def]
    ring
  rw [hexp, tilted_add_const_self]

/-- **Mirror-descent Three-Point Identity** (exact variational identity for `mdNextPolicy`): for
every `[IsProbabilityMeasure m]` with `klDiv m (pi.toKernel s) ≠ ⊤` and any `lam : ℝ`,
`lam * ∫ A dm + KL(m | pi s) = KL(m | pi' s) + lam * ∫ A d(pi' s) + KL(pi' s | pi s)`. -/
theorem mdNextPolicy_three_point (φ : S × A → EuclideanSpace ℝ (Fin N))
    (hφ : HasBoundedFeatures φ) (τ lam : ℝ) (θ : EuclideanSpace ℝ (Fin N))
    (pi : AdmissiblePolicy S A μ) (s : S) (m : Measure A) [IsProbabilityMeasure m]
    (hkl : klDiv m (pi.toKernel s) ≠ ⊤) :
    lam * ∫ a : A, approxAdvantage φ τ θ pi (s, a) ∂m + (klDiv m (pi.toKernel s)).toReal =
      (klDiv m ((mdNextPolicy φ hφ τ lam θ pi).toKernel s)).toReal +
        lam * ∫ a : A, approxAdvantage φ τ θ pi (s, a)
          ∂((mdNextPolicy φ hφ τ lam θ pi).toKernel s) +
        (klDiv ((mdNextPolicy φ hφ τ lam θ pi).toKernel s) (pi.toKernel s)).toReal := by
  rw [mdNextPolicy_toKernel_apply]
  exact expWeightsUpdate_three_point
    ((measurable_approxAdvantage hφ τ θ pi).comp measurable_prodMk_left).aemeasurable
    (ae_of_all _ fun a ↦ abs_approxAdvantage_le hφ τ θ pi (s, a)) hkl lam

/-- Pointwise mirror-descent optimality: for `0 < lam`, `(mdNextPolicy ...).toKernel s` minimizes
`m ↦ ∫ approxAdvantage dm + (1 / lam) * (klDiv m (pi.toKernel s)).toReal`. -/
theorem mdNextPolicy_minimizes_pointwise (φ : S × A → EuclideanSpace ℝ (Fin N))
    (hφ : HasBoundedFeatures φ) (τ : ℝ) {lam : ℝ} (hlam : 0 < lam)
    (θ : EuclideanSpace ℝ (Fin N)) (pi : AdmissiblePolicy S A μ) (s : S)
    (m : Measure A) [IsProbabilityMeasure m] (hkl : klDiv m (pi.toKernel s) ≠ ⊤) :
    ∫ a : A, approxAdvantage φ τ θ pi (s, a) ∂((mdNextPolicy φ hφ τ lam θ pi).toKernel s) +
        (1 / lam) * (klDiv ((mdNextPolicy φ hφ τ lam θ pi).toKernel s) (pi.toKernel s)).toReal ≤
      ∫ a : A, approxAdvantage φ τ θ pi (s, a) ∂m +
        (1 / lam) * (klDiv m (pi.toKernel s)).toReal := by
  rw [mdNextPolicy_toKernel_apply]
  exact expWeightsUpdate_minimizes
    ((measurable_approxAdvantage hφ τ θ pi).comp measurable_prodMk_left).aemeasurable
    (ae_of_all _ fun a ↦ abs_approxAdvantage_le hφ τ θ pi (s, a)) hkl hlam

/-- Non-positivity of the one-step pointwise mirror-descent objective at `mdNextPolicy`. -/
theorem mdNextPolicy_nonpos_step (φ : S × A → EuclideanSpace ℝ (Fin N))
    (hφ : HasBoundedFeatures φ) (τ : ℝ) {lam : ℝ} (hlam : 0 < lam)
    (θ : EuclideanSpace ℝ (Fin N)) (pi : AdmissiblePolicy S A μ) (s : S) :
    ∫ a : A, approxAdvantage φ τ θ pi (s, a) ∂((mdNextPolicy φ hφ τ lam θ pi).toKernel s) +
      (1 / lam) *
        (klDiv ((mdNextPolicy φ hφ τ lam θ pi).toKernel s) (pi.toKernel s)).toReal ≤ 0 := by
  have hmin := mdNextPolicy_minimizes_pointwise φ hφ τ hlam θ pi s (pi.toKernel s)
    (by rw [klDiv_self]; exact ENNReal.zero_ne_top)
  rwa [approxAdvantage_integral_eq_zero hφ τ θ pi s, klDiv_self, ENNReal.toReal_zero, mul_zero,
    add_zero] at hmin

/-- Uniqueness of the pointwise mirror-descent minimizer: any probability measure `m` with
`klDiv m (pi.toKernel s) ≠ ⊤` achieving at most the `mdNextPolicy` objective equals
`(mdNextPolicy ...).toKernel s`. -/
theorem eq_of_attains_md_min (φ : S × A → EuclideanSpace ℝ (Fin N))
    (hφ : HasBoundedFeatures φ) (τ : ℝ) {lam : ℝ} (hlam : 0 < lam)
    (θ : EuclideanSpace ℝ (Fin N)) (pi : AdmissiblePolicy S A μ) (s : S)
    (m : Measure A) [IsProbabilityMeasure m] (hkl : klDiv m (pi.toKernel s) ≠ ⊤)
    (hle : ∫ a : A, approxAdvantage φ τ θ pi (s, a) ∂m +
        (1 / lam) * (klDiv m (pi.toKernel s)).toReal ≤
      ∫ a : A, approxAdvantage φ τ θ pi (s, a) ∂((mdNextPolicy φ hφ τ lam θ pi).toKernel s) +
        (1 / lam) * (klDiv ((mdNextPolicy φ hφ τ lam θ pi).toKernel s) (pi.toKernel s)).toReal) :
    m = (mdNextPolicy φ hφ τ lam θ pi).toKernel s := by
  have h3 := mdNextPolicy_three_point φ hφ τ lam θ pi s m hkl
  have hmul : lam * (∫ a : A, approxAdvantage φ τ θ pi (s, a) ∂m +
        (1 / lam) * (klDiv m (pi.toKernel s)).toReal) ≤
      lam * (∫ a : A, approxAdvantage φ τ θ pi (s, a)
          ∂((mdNextPolicy φ hφ τ lam θ pi).toKernel s) +
        (1 / lam) * (klDiv ((mdNextPolicy φ hφ τ lam θ pi).toKernel s) (pi.toKernel s)).toReal) :=
    mul_le_mul_of_nonneg_left hle hlam.le
  have hdiv : lam * (1 / lam) = 1 := mul_one_div_cancel hlam.ne'
  rw [mul_add, ← mul_assoc, hdiv, one_mul, mul_add, ← mul_assoc, hdiv, one_mul] at hmul
  have hkl_eq0 : (klDiv m ((mdNextPolicy φ hφ τ lam θ pi).toKernel s)).toReal = 0 :=
    le_antisymm (by linarith) ENNReal.toReal_nonneg
  have hne : klDiv m ((mdNextPolicy φ hφ τ lam θ pi).toKernel s) ≠ ⊤ := by
    rw [mdNextPolicy_toKernel_apply]
    exact (klDiv_expWeightsUpdate_ne_top_iff
      ((measurable_approxAdvantage hφ τ θ pi).comp measurable_prodMk_left).aemeasurable
      (ae_of_all _ fun a ↦ abs_approxAdvantage_le hφ τ θ pi (s, a)) lam).mpr hkl
  rw [ENNReal.toReal_eq_zero_iff] at hkl_eq0
  exact klDiv_eq_zero_iff.mp (hkl_eq0.resolve_right hne)

/-- Existence and uniqueness of the pointwise mirror-descent minimizer
`(mdNextPolicy ...).toKernel s` over all probability measures with finite KL divergence from
`pi.toKernel s`. -/
theorem existsUnique_md_minimizer (φ : S × A → EuclideanSpace ℝ (Fin N))
    (hφ : HasBoundedFeatures φ) (τ : ℝ) {lam : ℝ} (hlam : 0 < lam)
    (θ : EuclideanSpace ℝ (Fin N)) (pi : AdmissiblePolicy S A μ) (s : S) :
    ∃! m : Measure A, IsProbabilityMeasure m ∧ klDiv m (pi.toKernel s) ≠ ⊤ ∧
      ∀ m' : Measure A, IsProbabilityMeasure m' → klDiv m' (pi.toKernel s) ≠ ⊤ →
        ∫ a : A, approxAdvantage φ τ θ pi (s, a) ∂m + (1 / lam) * (klDiv m (pi.toKernel s)).toReal ≤
          ∫ a : A, approxAdvantage φ τ θ pi (s, a) ∂m' +
            (1 / lam) * (klDiv m' (pi.toKernel s)).toReal := by
  have hkl_self : klDiv ((mdNextPolicy φ hφ τ lam θ pi).toKernel s) (pi.toKernel s) ≠ ⊤ := by
    rw [mdNextPolicy_toKernel_apply]
    exact klDiv_expWeightsUpdate_self_ne_top
      ((measurable_approxAdvantage hφ τ θ pi).comp measurable_prodMk_left).aemeasurable
      (ae_of_all _ fun a ↦ abs_approxAdvantage_le hφ τ θ pi (s, a)) lam
  exact ⟨(mdNextPolicy φ hφ τ lam θ pi).toKernel s,
    ⟨inferInstance, hkl_self, fun m' _ hkl' ↦
      mdNextPolicy_minimizes_pointwise φ hφ τ hlam θ pi s m' hkl'⟩,
    fun m ⟨_, hkl, hmin⟩ ↦ eq_of_attains_md_min φ hφ τ hlam θ pi s m hkl
      (hmin ((mdNextPolicy φ hφ τ lam θ pi).toKernel s) inferInstance hkl_self)⟩

/-- Integrated mirror-descent objective `G̃(piTarget, piRef, θ)` over a state distribution `dρ`. -/
noncomputable def mirrorDescentObj (φ : S × A → EuclideanSpace ℝ (Fin N)) (τ lam : ℝ)
    (θ : EuclideanSpace ℝ (Fin N)) (piTarget : Kernel S A) (piRef : AdmissiblePolicy S A μ)
    (dρ : Measure S) : ℝ :=
  ∫ s : S, (∫ a : A, approxAdvantage φ τ θ piRef (s, a) ∂(piTarget s) +
    (1 / lam) * (klDiv (piTarget s) (piRef.toKernel s)).toReal) ∂dρ

theorem mirrorDescentObj_def (φ : S × A → EuclideanSpace ℝ (Fin N)) (τ lam : ℝ)
    (θ : EuclideanSpace ℝ (Fin N)) (piTarget : Kernel S A) (piRef : AdmissiblePolicy S A μ)
    (dρ : Measure S) :
    mirrorDescentObj φ τ lam θ piTarget piRef dρ =
      ∫ s : S, (∫ a : A, approxAdvantage φ τ θ piRef (s, a) ∂(piTarget s) +
        (1 / lam) * (klDiv (piTarget s) (piRef.toKernel s)).toReal) ∂dρ := by rfl

private theorem toReal_klDiv_admissiblePolicy_eq (pi₁ pi₂ : AdmissiblePolicy S A μ) (s : S) :
    klDiv (pi₁.toKernel s) (pi₂.toKernel s) ≠ ⊤ ∧
      (klDiv (pi₁.toKernel s) (pi₂.toKernel s)).toReal =
        ∫ a : A, (pi₁.logDensity s a - pi₂.logDensity s a) ∂(pi₁.toKernel s) := by
  have hexp₂ : Integrable (fun a ↦ Real.exp (pi₂.potential (s, a))) μ :=
    integrable_exp_potential μ pi₂.potential s
  have h1μ : pi₁.toKernel s ≪ μ := by
    rw [AdmissiblePolicy.toKernel_apply]; exact tilted_absolutelyContinuous μ _
  have h12 : pi₁.toKernel s ≪ pi₂.toKernel s := by
    rw [AdmissiblePolicy.toKernel_apply pi₂ s]
    exact h1μ.trans (absolutelyContinuous_tilted hexp₂)
  have hllr₂ : llr (pi₁.toKernel s) (pi₂.toKernel s) =ᵐ[pi₁.toKernel s]
      fun a ↦ pi₁.logDensity s a - pi₂.logDensity s a := by
    have hr := llr_tilted_right (μ := pi₁.toKernel s) (ν := μ)
      (f := fun a ↦ pi₂.potential (s, a)) h1μ hexp₂
    rw [← AdmissiblePolicy.toKernel_apply pi₂ s] at hr
    filter_upwards [hr, h1μ.ae_le (llr_toKernel_mu pi₁ s)] with a ha1 ha2
    simp only [ha1, ha2, AdmissiblePolicy.logDensity_def, policyPartition_def]
    ring
  have hdiff_int : Integrable (fun a : A ↦ pi₁.logDensity s a - pi₂.logDensity s a)
      (pi₁.toKernel s) :=
    Integrable.of_bound
      ((pi₁.measurable_logDensity.comp measurable_prodMk_left).sub
        (pi₂.measurable_logDensity.comp measurable_prodMk_left)).aestronglyMeasurable
      (2 * ‖pi₁.potential‖ + 2 * ‖pi₂.potential‖)
      (ae_of_all _ fun a ↦ (abs_sub _ _).trans
        (add_le_add (pi₁.abs_logDensity_le s a) (pi₂.abs_logDensity_le s a)))
  refine ⟨klDiv_ne_top h12 ((integrable_congr hllr₂).mpr hdiff_int), ?_⟩
  rw [toReal_klDiv_of_measure_eq h12 (by simp only [measure_univ]), integral_congr_ae hllr₂]

/-- For any two admissible policies `pi₁, pi₂ : AdmissiblePolicy S A μ`,
`s ↦ (klDiv (pi₁.toKernel s) (pi₂.toKernel s)).toReal` is measurable, bounded, and `dρ`-integrable
for any finite measure `dρ`. -/
theorem integrable_toReal_klDiv_admissiblePolicy (pi₁ pi₂ : AdmissiblePolicy S A μ)
    (dρ : Measure S) [IsFiniteMeasure dρ] :
    Integrable (fun s : S ↦ (klDiv (pi₁.toKernel s) (pi₂.toKernel s)).toReal) dρ := by
  let g : BoundedBorelMap (S × A) ℝ := pi₁.logDensityBB - pi₂.logDensityBB
  have hmeas : StronglyMeasurable (fun s : S ↦ ∫ a : A, g (s, a) ∂(pi₁.toKernel s)) :=
    g.measurable.stronglyMeasurable.integral_kernel_prod_right' (κ := pi₁.toKernel)
  have heq : (fun s : S ↦ (klDiv (pi₁.toKernel s) (pi₂.toKernel s)).toReal) =
      fun s : S ↦ ∫ a : A, g (s, a) ∂(pi₁.toKernel s) := by
    ext s
    rw [(toReal_klDiv_admissiblePolicy_eq pi₁ pi₂ s).2]
    congr 1 with a
    simp [g]
  rw [heq]
  refine Integrable.of_bound hmeas.aestronglyMeasurable (2 * ‖pi₁.potential‖ + 2 * ‖pi₂.potential‖)
    (ae_of_all _ fun s ↦ (abs_integral_le_integral_abs).trans
      ((integral_mono_of_nonneg (ae_of_all _ fun _ ↦ abs_nonneg _) (integrable_const _)
        (ae_of_all _ fun a ↦ by
          simp only [g, BoundedBorelMap.sub_apply, AdmissiblePolicy.logDensityBB_apply]
          exact (abs_sub _ _).trans
            (add_le_add (pi₁.abs_logDensity_le s a) (pi₂.abs_logDensity_le s a)))).trans_eq
        (by rw [integral_const, probReal_univ, smul_eq_mul, one_mul])))

private theorem integrable_mirrorDescentObj_integrand {φ : S × A → EuclideanSpace ℝ (Fin N)}
    (hφ : HasBoundedFeatures φ) (τ lam : ℝ) (θ : EuclideanSpace ℝ (Fin N))
    (piTarget : Kernel S A) [IsMarkovKernel piTarget] (piRef : AdmissiblePolicy S A μ)
    (dρ : Measure S) [IsFiniteMeasure dρ]
    (hkl_int : Integrable (fun s : S ↦ (klDiv (piTarget s) (piRef.toKernel s)).toReal) dρ) :
    Integrable (fun s : S ↦ ∫ a : A, approxAdvantage φ τ θ piRef (s, a) ∂(piTarget s) +
      (1 / lam) * (klDiv (piTarget s) (piRef.toKernel s)).toReal) dρ := by
  have h1 : Integrable (fun s : S ↦ ∫ a : A, approxAdvantage φ τ θ piRef (s, a) ∂(piTarget s)) dρ :=
    Integrable.of_bound
      ((measurable_approxAdvantage hφ τ θ piRef).stronglyMeasurable.integral_kernel_prod_right'
        (κ := piTarget)).aestronglyMeasurable
      (2 * (‖θ‖ + 2 * |τ| * ‖piRef.potential‖))
      (ae_of_all _ fun s ↦ (abs_integral_le_integral_abs).trans
        ((integral_mono_of_nonneg (ae_of_all _ fun _ ↦ abs_nonneg _) (integrable_const _)
          (ae_of_all _ fun a ↦ abs_approxAdvantage_le hφ τ θ piRef (s, a))).trans_eq (by simp)))
  exact h1.add (hkl_int.const_mul (1 / lam))

/-- Integrated mirror-descent optimality (`G̃`): for `0 < lam` and any finite state measure `dρ`,
`(mdNextPolicy ...).toKernel` minimizes `mirrorDescentObj` over Markov kernels with `dρ`-integrable
finite KL divergence wrt `piRef.toKernel`. -/
theorem mirrorDescentObj_mdNextPolicy_le {φ : S × A → EuclideanSpace ℝ (Fin N)}
    (hφ : HasBoundedFeatures φ) (τ : ℝ) {lam : ℝ} (hlam : 0 < lam)
    (θ : EuclideanSpace ℝ (Fin N)) (piTarget : Kernel S A) [IsMarkovKernel piTarget]
    (piRef : AdmissiblePolicy S A μ) (dρ : Measure S) [IsFiniteMeasure dρ]
    (hkl : ∀ s : S, klDiv (piTarget s) (piRef.toKernel s) ≠ ⊤)
    (hkl_int : Integrable (fun s : S ↦ (klDiv (piTarget s) (piRef.toKernel s)).toReal) dρ) :
    mirrorDescentObj φ τ lam θ (mdNextPolicy φ hφ τ lam θ piRef).toKernel piRef dρ ≤
      mirrorDescentObj φ τ lam θ piTarget piRef dρ := by
  have hint_md := integrable_mirrorDescentObj_integrand hφ τ lam θ
    (mdNextPolicy φ hφ τ lam θ piRef).toKernel piRef dρ
    (integrable_toReal_klDiv_admissiblePolicy (mdNextPolicy φ hφ τ lam θ piRef) piRef dρ)
  have hint_t := integrable_mirrorDescentObj_integrand hφ τ lam θ piTarget piRef dρ hkl_int
  rw [mirrorDescentObj_def, mirrorDescentObj_def]
  exact integral_mono hint_md hint_t fun s ↦
    mdNextPolicy_minimizes_pointwise φ hφ τ hlam θ piRef s (piTarget s) (hkl s)

/-- Integrated mirror-descent optimality specialized to admissible policies `piTarget ∈ Π_μ`. -/
theorem mirrorDescentObj_mdNextPolicy_le_admissible {φ : S × A → EuclideanSpace ℝ (Fin N)}
    (hφ : HasBoundedFeatures φ) (τ : ℝ) {lam : ℝ} (hlam : 0 < lam)
    (θ : EuclideanSpace ℝ (Fin N)) (piTarget piRef : AdmissiblePolicy S A μ)
    (dρ : Measure S) [IsFiniteMeasure dρ] :
    mirrorDescentObj φ τ lam θ (mdNextPolicy φ hφ τ lam θ piRef).toKernel piRef dρ ≤
      mirrorDescentObj φ τ lam θ piTarget.toKernel piRef dρ :=
  mirrorDescentObj_mdNextPolicy_le hφ τ hlam θ piTarget.toKernel piRef dρ
    (fun s ↦ (toReal_klDiv_admissiblePolicy_eq piTarget piRef s).1)
    (integrable_toReal_klDiv_admissiblePolicy piTarget piRef dρ)

/-- Non-positivity of the integrated mirror-descent objective at `mdNextPolicy`. -/
theorem mirrorDescentObj_mdNextPolicy_nonpos {φ : S × A → EuclideanSpace ℝ (Fin N)}
    (hφ : HasBoundedFeatures φ) (τ : ℝ) {lam : ℝ} (hlam : 0 < lam)
    (θ : EuclideanSpace ℝ (Fin N)) (piRef : AdmissiblePolicy S A μ)
    (dρ : Measure S) [IsFiniteMeasure dρ] :
    mirrorDescentObj φ τ lam θ (mdNextPolicy φ hφ τ lam θ piRef).toKernel piRef dρ ≤ 0 := by
  have hint_md := integrable_mirrorDescentObj_integrand hφ τ lam θ
    (mdNextPolicy φ hφ τ lam θ piRef).toKernel piRef dρ
    (integrable_toReal_klDiv_admissiblePolicy (mdNextPolicy φ hφ τ lam θ piRef) piRef dρ)
  rw [mirrorDescentObj_def]
  exact (integral_mono hint_md (integrable_const 0) fun s ↦
    mdNextPolicy_nonpos_step φ hφ τ hlam θ piRef s).trans_eq (by simp)

/-- Log-potential `(1 - τ * lam) • pi.potential - lam • qPi` for an exact-advantage update. -/
noncomputable def exactMdPotential (qPi : BoundedBorelMap (S × A) ℝ) (τ lam : ℝ)
    (pi : AdmissiblePolicy S A μ) : BoundedBorelMap (S × A) ℝ :=
  (1 - τ * lam) • pi.potential - lam • qPi

theorem exactMdPotential_def (qPi : BoundedBorelMap (S × A) ℝ) (τ lam : ℝ)
    (pi : AdmissiblePolicy S A μ) :
    exactMdPotential qPi τ lam pi = (1 - τ * lam) • pi.potential - lam • qPi := by rfl

@[simp]
theorem exactMdPotential_apply (qPi : BoundedBorelMap (S × A) ℝ) (τ lam : ℝ)
    (pi : AdmissiblePolicy S A μ) (sa : S × A) :
    exactMdPotential qPi τ lam pi sa = (1 - τ * lam) * pi.potential sa - lam * qPi sa := by
  simp [exactMdPotential_def]

/-- Exact-advantage policy mirror-descent update in `Π_μ`. -/
noncomputable def exactMdNextPolicy (qPi : BoundedBorelMap (S × A) ℝ) (τ lam : ℝ)
    (pi : AdmissiblePolicy S A μ) : AdmissiblePolicy S A μ :=
  ⟨exactMdPotential qPi τ lam pi⟩

@[simp]
theorem exactMdNextPolicy_potential (qPi : BoundedBorelMap (S × A) ℝ) (τ lam : ℝ)
    (pi : AdmissiblePolicy S A μ) :
    (exactMdNextPolicy qPi τ lam pi).potential = exactMdPotential qPi τ lam pi := by rfl

/-- Identification of `(exactMdNextPolicy qPi τ lam pi).toKernel s` with
`expWeightsUpdate (pi.toKernel s) lam` along `softAdvantage qPi vPi τ pi (s, ·)`. -/
theorem exactMdNextPolicy_toKernel_apply (qPi : BoundedBorelMap (S × A) ℝ)
    (vPi : BoundedBorelMap S ℝ) (τ lam : ℝ) (pi : AdmissiblePolicy S A μ) (s : S) :
    (exactMdNextPolicy qPi τ lam pi).toKernel s =
      expWeightsUpdate (pi.toKernel s) lam (fun a ↦ softAdvantage qPi vPi τ pi (s, a)) := by
  let c : ℝ := lam * (τ * Real.log (policyPartition μ pi.potential s) + vPi s)
  rw [AdmissiblePolicy.toKernel_apply, exactMdNextPolicy_potential, AdmissiblePolicy.toKernel_apply,
    expWeightsUpdate_def, tilted_tilted (integrable_exp_potential μ pi.potential s)]
  have hexp :
      (fun a : A ↦ pi.potential (s, a)) +
        (fun a : A ↦ -lam * softAdvantage qPi vPi τ pi (s, a)) =
        fun a : A ↦ exactMdPotential qPi τ lam pi (s, a) + c := by
    ext a
    simp only [Pi.add_apply, softAdvantage_def, AdmissiblePolicy.logDensity_def,
      exactMdPotential_apply]
    dsimp [c]
    ring
  rw [hexp, tilted_add_const_self]

/-- Exact three-point variational identity for `exactMdNextPolicy`. -/
theorem exactMdNextPolicy_three_point (qPi : BoundedBorelMap (S × A) ℝ)
    (vPi : BoundedBorelMap S ℝ) (τ lam : ℝ) (pi : AdmissiblePolicy S A μ) (s : S)
    (m : Measure A) [IsProbabilityMeasure m] (hkl : klDiv m (pi.toKernel s) ≠ ⊤) :
    lam * ∫ a : A, softAdvantage qPi vPi τ pi (s, a) ∂m + (klDiv m (pi.toKernel s)).toReal =
      (klDiv m ((exactMdNextPolicy qPi τ lam pi).toKernel s)).toReal +
        lam * ∫ a : A, softAdvantage qPi vPi τ pi (s, a)
          ∂((exactMdNextPolicy qPi τ lam pi).toKernel s) +
        (klDiv ((exactMdNextPolicy qPi τ lam pi).toKernel s) (pi.toKernel s)).toReal := by
  rw [exactMdNextPolicy_toKernel_apply]
  exact expWeightsUpdate_three_point
    ((measurable_softAdvantage qPi vPi τ pi).comp measurable_prodMk_left).aemeasurable
    (ae_of_all _ fun a ↦ abs_softAdvantage_le qPi vPi τ pi (s, a)) hkl lam

/-- Pointwise variational optimality of `exactMdNextPolicy` for `softAdvantage qPi vPi τ pi`. -/
theorem exactMdNextPolicy_minimizes_pointwise (qPi : BoundedBorelMap (S × A) ℝ)
    (vPi : BoundedBorelMap S ℝ) (τ : ℝ) {lam : ℝ} (hlam : 0 < lam)
    (pi : AdmissiblePolicy S A μ) (s : S) (m : Measure A) [IsProbabilityMeasure m]
    (hkl : klDiv m (pi.toKernel s) ≠ ⊤) :
    ∫ a : A, softAdvantage qPi vPi τ pi (s, a) ∂((exactMdNextPolicy qPi τ lam pi).toKernel s) +
        (1 / lam) * (klDiv ((exactMdNextPolicy qPi τ lam pi).toKernel s) (pi.toKernel s)).toReal ≤
      ∫ a : A, softAdvantage qPi vPi τ pi (s, a) ∂m +
        (1 / lam) * (klDiv m (pi.toKernel s)).toReal := by
  rw [exactMdNextPolicy_toKernel_apply]
  exact expWeightsUpdate_minimizes
    ((measurable_softAdvantage qPi vPi τ pi).comp measurable_prodMk_left).aemeasurable
    (ae_of_all _ fun a ↦ abs_softAdvantage_le qPi vPi τ pi (s, a)) hkl hlam

/-- When `vPi` satisfies the on-policy Bellman relation `∫ softAdvantage d(pi s) = 0`,
`exactMdNextPolicy` achieves a nonpositive one-step variational objective. -/
theorem exactMdNextPolicy_nonpos_step (qPi : BoundedBorelMap (S × A) ℝ)
    (vPi : BoundedBorelMap S ℝ) (τ : ℝ) {lam : ℝ} (hlam : 0 < lam)
    (pi : AdmissiblePolicy S A μ) (s : S)
    (hv : ∫ a : A, softAdvantage qPi vPi τ pi (s, a) ∂(pi.toKernel s) = 0) :
    ∫ a : A, softAdvantage qPi vPi τ pi (s, a) ∂((exactMdNextPolicy qPi τ lam pi).toKernel s) +
      (1 / lam) *
        (klDiv ((exactMdNextPolicy qPi τ lam pi).toKernel s) (pi.toKernel s)).toReal ≤ 0 := by
  have hmin := exactMdNextPolicy_minimizes_pointwise qPi vPi τ hlam pi s (pi.toKernel s)
    (by rw [klDiv_self]; exact ENNReal.zero_ne_top)
  rwa [hv, klDiv_self, ENNReal.toReal_zero, mul_zero, add_zero] at hmin

end MirrorDescentUpdate

section ThreePointBregman

variable {A : Type*} [MeasurableSpace A]

/-- Convex admissible measure set `M_μ := { m ∈ P(A) | log(dm/dμ) ∈ B_b(A) }`, realized as
exponentially tilted measures `μ.tilted f` for `f : BoundedBorelMap A ℝ`. -/
def admissibleMeasureSet (μ : Measure A) : Set (Measure A) :=
  { m : Measure A | IsProbabilityMeasure m ∧ ∃ f : BoundedBorelMap A ℝ, m = μ.tilted f }

theorem mem_admissibleMeasureSet_iff {μ m : Measure A} :
    m ∈ admissibleMeasureSet μ ↔
      IsProbabilityMeasure m ∧ ∃ f : BoundedBorelMap A ℝ, m = μ.tilted f := by rfl

theorem tilted_mem_admissibleMeasureSet {μ : Measure A} [IsProbabilityMeasure μ]
    (f : BoundedBorelMap A ℝ) : μ.tilted f ∈ admissibleMeasureSet μ :=
  ⟨isProbabilityMeasure_tilted (integrable_exp_bb μ f), f, rfl⟩

/-- `admissibleMeasureSet μ` is closed under convex mixtures
`(ENNReal.ofReal (1 - t)) • m₁ + (ENNReal.ofReal t) • m₂` for `t ∈ [0, 1]`. -/
theorem admissibleMeasureSet_convex_comb {μ : Measure A} [IsProbabilityMeasure μ]
    {m₁ m₂ : Measure A} (hm₁ : m₁ ∈ admissibleMeasureSet μ) (hm₂ : m₂ ∈ admissibleMeasureSet μ)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    (ENNReal.ofReal (1 - t)) • m₁ + (ENNReal.ofReal t) • m₂ ∈ admissibleMeasureSet μ := by
  rcases hm₁ with ⟨_, f₁, rfl⟩
  rcases hm₂ with ⟨_, f₂, rfl⟩
  obtain ⟨ht0, ht1⟩ := ht
  have h1t : 0 ≤ 1 - t := sub_nonneg.mpr ht1
  set Z₁ : ℝ := ∫ a : A, Real.exp (f₁ a) ∂μ
  set Z₂ : ℝ := ∫ a : A, Real.exp (f₂ a) ∂μ
  have hZ₁_pos : 0 < Z₁ := integral_exp_pos (integrable_exp_bb μ f₁)
  have hZ₂_pos : 0 < Z₂ := integral_exp_pos (integrable_exp_bb μ f₂)
  let p₁ : A → ℝ := fun a ↦ Real.exp (f₁ a) / Z₁
  let p₂ : A → ℝ := fun a ↦ Real.exp (f₂ a) / Z₂
  let p : A → ℝ := fun a ↦ (1 - t) * p₁ a + t * p₂ a
  let B : ℝ := max (2 * ‖f₁‖) (2 * ‖f₂‖)
  have hp_bnds : ∀ a : A, Real.exp (-B) ≤ p a ∧ p a ≤ Real.exp B := fun a ↦ by
    have hb₁ := tilted_density_bounds_bb μ f₁ a
    have hb₂ := tilted_density_bounds_bb μ f₂ a
    have h1a : Real.exp (-B) ≤ p₁ a :=
      (Real.exp_le_exp.mpr (neg_le_neg (le_max_left _ _))).trans hb₁.1
    have h1b : p₁ a ≤ Real.exp B := hb₁.2.trans (Real.exp_le_exp.mpr (le_max_left _ _))
    have h2a : Real.exp (-B) ≤ p₂ a :=
      (Real.exp_le_exp.mpr (neg_le_neg (le_max_right _ _))).trans hb₂.1
    have h2b : p₂ a ≤ Real.exp B := hb₂.2.trans (Real.exp_le_exp.mpr (le_max_right _ _))
    refine ⟨?_, ?_⟩
    · calc Real.exp (-B) = (1 - t) * Real.exp (-B) + t * Real.exp (-B) := by ring
        _ ≤ (1 - t) * p₁ a + t * p₂ a :=
            add_le_add (mul_le_mul_of_nonneg_left h1a h1t) (mul_le_mul_of_nonneg_left h2a ht0)
    · calc (1 - t) * p₁ a + t * p₂ a ≤ (1 - t) * Real.exp B + t * Real.exp B :=
            add_le_add (mul_le_mul_of_nonneg_left h1b h1t) (mul_le_mul_of_nonneg_left h2b ht0)
        _ = Real.exp B := by ring
  have hp_meas : Measurable p :=
    (measurable_const.mul ((Real.continuous_exp.measurable.comp f₁.measurable).div_const Z₁)).add
      (measurable_const.mul ((Real.continuous_exp.measurable.comp f₂.measurable).div_const Z₂))
  let ft : BoundedBorelMap A ℝ := BoundedBorelMap.ofFunction (fun a ↦ Real.log (p a))
    hp_meas.log ⟨B, le_max_of_le_left (by positivity), fun a ↦ by
      rw [Real.norm_eq_abs, abs_le]
      have hpos : 0 < p a := (Real.exp_pos (-B)).trans_le (hp_bnds a).1
      exact ⟨by simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos _) (hp_bnds a).1,
        by simpa [Real.log_exp] using Real.log_le_log hpos (hp_bnds a).2⟩⟩
  have hexp_ft : ∀ a : A, Real.exp (ft a) = p a := fun a ↦ by
    dsimp [ft]
    rw [BoundedBorelMap.ofFunction_apply, Real.exp_log ((Real.exp_pos (-B)).trans_le (hp_bnds a).1)]
  have hp₁_int : ∫ a : A, p₁ a ∂μ = 1 := by
    simp only [p₁, integral_div]
    exact div_self hZ₁_pos.ne'
  have hp₂_int : ∫ a : A, p₂ a ∂μ = 1 := by
    simp only [p₂, integral_div]
    exact div_self hZ₂_pos.ne'
  have hZ_ft : ∫ a : A, Real.exp (ft a) ∂μ = 1 := by
    simp_rw [hexp_ft]
    dsimp [p]
    rw [integral_add (((integrable_exp_bb μ f₁).div_const Z₁).const_mul (1 - t))
        (((integrable_exp_bb μ f₂).div_const Z₂).const_mul t),
      integral_const_mul, integral_const_mul, hp₁_int, hp₂_int]
    ring
  have heq : (ENNReal.ofReal (1 - t)) • μ.tilted f₁ + (ENNReal.ofReal t) • μ.tilted f₂ =
      μ.tilted ft := by
    ext s hs
    rw [add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
      tilted_apply' _ _ hs, tilted_apply' _ _ hs, tilted_apply' _ _ hs, hZ_ft]
    simp_rw [hexp_ft, div_one]
    have hm₁ : Measurable (fun a : A ↦ ENNReal.ofReal (p₁ a)) :=
      ((Real.continuous_exp.measurable.comp f₁.measurable).div_const Z₁).ennreal_ofReal
    have hm₂ : Measurable (fun a : A ↦ ENNReal.ofReal (p₂ a)) :=
      ((Real.continuous_exp.measurable.comp f₂.measurable).div_const Z₂).ennreal_ofReal
    have hlhs : ∫⁻ a in s, ENNReal.ofReal (p a) ∂μ =
        ∫⁻ a in s, (ENNReal.ofReal (1 - t) * ENNReal.ofReal (p₁ a) +
          ENNReal.ofReal t * ENNReal.ofReal (p₂ a)) ∂μ :=
      setLIntegral_congr_fun hs fun a _ ↦ by
        dsimp [p]
        rw [ENNReal.ofReal_add (mul_nonneg h1t (div_nonneg (Real.exp_nonneg _) hZ₁_pos.le))
            (mul_nonneg ht0 (div_nonneg (Real.exp_nonneg _) hZ₂_pos.le)),
          ENNReal.ofReal_mul h1t, ENNReal.ofReal_mul ht0]
    rw [hlhs, lintegral_add_left (hm₁.const_mul _), lintegral_const_mul _ hm₁,
      lintegral_const_mul _ hm₂]
  rw [heq]
  exact tilted_mem_admissibleMeasureSet ft

/-- Every pair of measures in `admissibleMeasureSet μ` has finite mutual KL divergence. -/
theorem klDiv_ne_top_of_mem_admissibleMeasureSet {μ m₁ m₂ : Measure A} [IsProbabilityMeasure μ]
    (hm₁ : m₁ ∈ admissibleMeasureSet μ) (hm₂ : m₂ ∈ admissibleMeasureSet μ) :
    klDiv m₁ m₂ ≠ ⊤ := by
  rcases hm₁ with ⟨_, f₁, rfl⟩
  rcases hm₂ with ⟨_, f₂, rfl⟩
  have h1 : μ.tilted f₁ = expWeightsUpdate μ (-1) f₁ := by simp [expWeightsUpdate_def]
  have h2 : μ.tilted f₂ = expWeightsUpdate μ (-1) f₂ := by simp [expWeightsUpdate_def]
  have : IsProbabilityMeasure (μ.tilted f₁) := isProbabilityMeasure_tilted (integrable_exp_bb μ f₁)
  rw [h2, klDiv_expWeightsUpdate_ne_top_iff f₂.measurable.aemeasurable
      (ae_of_all _ f₂.norm_coe_le_norm) (-1), h1]
  exact klDiv_expWeightsUpdate_self_ne_top f₁.measurable.aemeasurable
    (ae_of_all _ f₁.norm_coe_le_norm) (-1)

private theorem rnDeriv_bounded_of_mem_admissibleMeasureSet {μ m₁ m₂ : Measure A}
    [IsProbabilityMeasure μ] (hm₁ : m₁ ∈ admissibleMeasureSet μ)
    (hm₂ : m₂ ∈ admissibleMeasureSet μ) :
    m₁ ≪ m₂ ∧ ∃ C : ℝ, ∀ᵐ a ∂m₂, (m₁.rnDeriv m₂ a).toReal ≤ C := by
  rcases hm₁ with ⟨_, f₁, rfl⟩
  rcases hm₂ with ⟨_, f₂, rfl⟩
  have hexp₁ : Integrable (fun a ↦ Real.exp (f₁ a)) μ := integrable_exp_bb μ f₁
  have hexp₂ : Integrable (fun a ↦ Real.exp (f₂ a)) μ := integrable_exp_bb μ f₂
  have h12 : μ.tilted f₁ ≪ μ.tilted f₂ :=
    (tilted_absolutelyContinuous μ f₁).trans (absolutelyContinuous_tilted hexp₂)
  set Z₁ : ℝ := ∫ a : A, Real.exp (f₁ a) ∂μ
  set Z₂ : ℝ := ∫ a : A, Real.exp (f₂ a) ∂μ
  have hr : (fun a : A ↦ ((μ.tilted f₁).rnDeriv (μ.tilted f₂) a).toReal) =ᵐ[μ]
      fun a : A ↦ Real.exp (-f₂ a) * Z₂ * (Real.exp (f₁ a) / Z₁) := by
    filter_upwards [toReal_rnDeriv_tilted_right (μ.tilted f₁) μ hexp₂,
      toReal_rnDeriv_tilted_left μ f₁.measurable.aemeasurable, Measure.rnDeriv_self μ]
      with a haR haL hself
    rw [haR, haL, hself]
    simp [Z₁, Z₂]
  have hbnds₂ := partition_bounds_bb μ f₂
  refine ⟨h12, Real.exp (2 * ‖f₁‖ + 2 * ‖f₂‖), ?_⟩
  filter_upwards [(tilted_absolutelyContinuous μ f₂).ae_le hr] with a ha
  rw [ha]
  have hpart1 := (tilted_density_bounds_bb μ f₁ a).2
  have hpart2 : Real.exp (-f₂ a) * Z₂ ≤ Real.exp (2 * ‖f₂‖) :=
    (mul_le_mul (Real.exp_le_exp.mpr (neg_le.mp (neg_le_of_abs_le (f₂.norm_coe_le_norm a))))
      hbnds₂.2 (integral_exp_pos hexp₂).le (Real.exp_nonneg _)).trans_eq
      (by rw [← Real.exp_add]; congr 1; ring)
  exact (mul_le_mul hpart2 hpart1 (div_nonneg (Real.exp_nonneg _)
    (integral_exp_pos hexp₁).le) (Real.exp_nonneg _)).trans_eq
    (by rw [← Real.exp_add]; congr 1; ring)

/-- **General Convex Three-Point Lemma / Bregman Proximal Inequality** on `M_μ` for arbitrary
`[IsProbabilityMeasure m']` with finite KL divergence from `m*` and `m`. -/
theorem threePoint_bregman_convex_of_ne_top {μ : Measure A} [IsProbabilityMeasure μ]
    {G : Measure A → ℝ}
    (hG : ∀ ⦃t : ℝ⦄, t ∈ Set.Icc (0 : ℝ) 1 → ∀ ⦃m₁ m₂ : Measure A⦄,
      m₁ ∈ admissibleMeasureSet μ → m₂ ∈ admissibleMeasureSet μ →
      G ((ENNReal.ofReal (1 - t)) • m₁ + (ENNReal.ofReal t) • m₂) ≤ (1 - t) * G m₁ + t * G m₂)
    {m' mStar m : Measure A} [IsProbabilityMeasure m']
    (hmStar : mStar ∈ admissibleMeasureSet μ) (hm : m ∈ admissibleMeasureSet μ)
    (hkl_star : klDiv mStar m' ≠ ⊤) (hkl_m : klDiv m m' ≠ ⊤)
    (hmin : ∀ n ∈ admissibleMeasureSet μ,
      G mStar + (klDiv mStar m').toReal ≤ G n + (klDiv n m').toReal) :
    G mStar + (klDiv m mStar).toReal + (klDiv mStar m').toReal ≤ G m + (klDiv m m').toReal := by
  have hmStarProb : IsProbabilityMeasure mStar := hmStar.1
  have hmProb : IsProbabilityMeasure m := hm.1
  obtain ⟨hmmStar, C, hC⟩ := rnDeriv_bounded_of_mem_admissibleMeasureSet hm hmStar
  have hkl_mmStar : klDiv m mStar ≠ ⊤ := klDiv_ne_top_of_mem_admissibleMeasureSet hm hmStar
  have hmStar_ac : mStar ≪ m' := (klDiv_ne_top_iff.mp hkl_star).1
  have hmStar_llr : Integrable (llr mStar m') mStar := (klDiv_ne_top_iff.mp hkl_star).2
  have hm_ac : m ≪ m' := (klDiv_ne_top_iff.mp hkl_m).1
  have hm_llr : Integrable (llr m m') m := (klDiv_ne_top_iff.mp hkl_m).2
  have hmmStar_llr : Integrable (llr m mStar) m := (klDiv_ne_top_iff.mp hkl_mmStar).2
  have hm_llrStar : Integrable (llr mStar m') m := by
    refine (integrable_toReal_rnDeriv_mul_iff hmmStar).mp ?_
    obtain ⟨a₀, ha₀⟩ := Filter.Eventually.exists hC
    have hC0 : 0 ≤ C := ENNReal.toReal_nonneg.trans ha₀
    refine (hmStar_llr.norm.const_mul C).mono'
      ((Measure.measurable_rnDeriv m mStar).ennreal_toReal.mul
        (measurable_llr mStar m')).aestronglyMeasurable ?_
    filter_upwards [hC] with a ha
    rw [norm_mul, Real.norm_of_nonneg ENNReal.toReal_nonneg]
    exact mul_le_mul_of_nonneg_right ha (norm_nonneg _)
  have hint_m_llrStar :
      ∫ a : A, llr mStar m' a ∂m = (klDiv m m').toReal - (klDiv m mStar).toReal := by
    have hsum := integral_add hmmStar_llr hm_llrStar
    have hllr_sum : (fun a : A ↦ llr m mStar a + llr mStar m' a) =ᵐ[m] llr m m' :=
      TauCeti.llr_add_llr hmmStar hm_ac
    rw [integral_congr_ae hllr_sum,
      ← toReal_klDiv_of_measure_eq hm_ac (by simp only [measure_univ]),
      ← toReal_klDiv_of_measure_eq hmmStar (by simp only [measure_univ])] at hsum
    linarith
  refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
  let K : ℝ := (C + 1) ^ 2 + 1
  have hK : 0 < K := by positivity
  let t : ℝ := min (1 / 2 : ℝ) (ε / (2 * K))
  have ht0 : 0 < t := lt_min (by norm_num) (div_pos hε (by positivity))
  have ht1 : t < 1 := (min_le_left _ _).trans_lt (by norm_num)
  have htIcc : t ∈ Set.Icc (0 : ℝ) 1 := ⟨ht0.le, ht1.le⟩
  let mt : Measure A := (ENNReal.ofReal (1 - t)) • mStar + (ENNReal.ofReal t) • m
  have hmt_mem : mt ∈ admissibleMeasureSet μ := admissibleMeasureSet_convex_comb hmStar hm htIcc
  have hmtProb : IsProbabilityMeasure mt := hmt_mem.1
  have hmt_ac_star : mt ≪ mStar :=
    (Measure.AbsolutelyContinuous.rfl.smul_left _).add_left (hmmStar.smul_left _)
  have hmt_ac_m' : mt ≪ m' := hmt_ac_star.trans hmStar_ac
  have hmt_kl_star : klDiv mt mStar ≠ ⊤ := klDiv_ne_top_of_mem_admissibleMeasureSet hmt_mem hmStar
  have hmt_llr_star : Integrable (llr mt mStar) mt := (klDiv_ne_top_iff.mp hmt_kl_star).2
  have hllrStar_mt : Integrable (llr mStar m') mt :=
    (hmStar_llr.smul_measure ENNReal.ofReal_ne_top).add_measure
      (hm_llrStar.smul_measure ENNReal.ofReal_ne_top)
  have hmt_kl_id : (klDiv mt m').toReal =
      (klDiv mt mStar).toReal + (1 - t) * (klDiv mStar m').toReal +
        t * ((klDiv m m').toReal - (klDiv m mStar).toReal) := by
    have hint1 : ∫ a : A, llr mStar m' a ∂mt =
        (1 - t) * (klDiv mStar m').toReal + t * ((klDiv m m').toReal - (klDiv m mStar).toReal) := by
      rw [integral_add_measure (hmStar_llr.smul_measure ENNReal.ofReal_ne_top)
          (hm_llrStar.smul_measure ENNReal.ofReal_ne_top),
        integral_smul_measure, integral_smul_measure, smul_eq_mul, smul_eq_mul,
        ENNReal.toReal_ofReal (sub_pos.mpr ht1).le, ENNReal.toReal_ofReal ht0.le,
        ← toReal_klDiv_of_measure_eq hmStar_ac (by simp only [measure_univ]), hint_m_llrStar]
    have hllr_sum : (fun a : A ↦ llr mt mStar a + llr mStar m' a) =ᵐ[mt] llr mt m' :=
      TauCeti.llr_add_llr hmt_ac_star hmt_ac_m'
    rw [toReal_klDiv_of_measure_eq hmt_ac_m' (by simp only [measure_univ]),
      toReal_klDiv_of_measure_eq hmt_ac_star (by simp only [measure_univ]),
      ← integral_congr_ae hllr_sum,
      integral_add hmt_llr_star hllrStar_mt, hint1]
    ring
  have hmt_rn : (fun a : A ↦ (mt.rnDeriv mStar a).toReal) =ᵐ[mStar]
      fun a : A ↦ (1 - t) + t * (m.rnDeriv mStar a).toReal := by
    have : IsFiniteMeasure ((ENNReal.ofReal (1 - t)) • mStar) :=
      ⟨by rw [smul_apply, smul_eq_mul, measure_univ, mul_one]; exact ENNReal.ofReal_lt_top⟩
    have : IsFiniteMeasure ((ENNReal.ofReal t) • m) :=
      ⟨by rw [smul_apply, smul_eq_mul, measure_univ, mul_one]; exact ENNReal.ofReal_lt_top⟩
    filter_upwards
      [Measure.rnDeriv_add ((ENNReal.ofReal (1 - t)) • mStar) ((ENNReal.ofReal t) • m) mStar,
        Measure.rnDeriv_smul_left_of_ne_top' mStar mStar ENNReal.ofReal_ne_top,
        Measure.rnDeriv_smul_left_of_ne_top' m mStar ENNReal.ofReal_ne_top,
        Measure.rnDeriv_self mStar, Measure.rnDeriv_lt_top m mStar]
      with a hadd ha1 ha2 hself hlt
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hadd ha1 ha2
    rw [hadd, ha1, ha2, hself, mul_one,
      ENNReal.toReal_add ENNReal.ofReal_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hlt.ne),
      ENNReal.toReal_mul, ENNReal.toReal_ofReal (sub_pos.mpr ht1).le, ENNReal.toReal_ofReal ht0.le]
  have hkl_mt_le : (klDiv mt mStar).toReal ≤ t ^ 2 * K := by
    rw [toReal_klDiv_eq_integral_klFun hmt_ac_star]
    refine (integral_mono_ae ((integrable_klFun_rnDeriv_iff hmt_ac_star).mpr hmt_llr_star)
      (integrable_const (t ^ 2 * K)) ?_).trans_eq
      (by rw [integral_const, probReal_univ, smul_eq_mul, one_mul])
    filter_upwards [hmt_rn, hC] with a ha1 ha2
    have hklu := klFun_le_sq_sub_one_of_nonneg (ENNReal.toReal_nonneg (a := mt.rnDeriv mStar a))
    rw [ha1] at hklu ⊢
    have habs : |(m.rnDeriv mStar a).toReal - 1| ≤ C + 1 :=
      (abs_sub _ _).trans (add_le_add
        (by simpa [abs_of_nonneg ENNReal.toReal_nonneg] using ha2) (by norm_num))
    have hsq_le : ((m.rnDeriv mStar a).toReal - 1) ^ 2 ≤ K := by
      rw [← sq_abs]
      have h1 := pow_le_pow_left₀ (abs_nonneg _) habs 2
      dsimp [K]
      linarith
    have hring : ((1 - t) + t * (m.rnDeriv mStar a).toReal - 1) ^ 2 =
        t ^ 2 * ((m.rnDeriv mStar a).toReal - 1) ^ 2 := by ring
    rw [hring] at hklu
    exact hklu.trans (mul_le_mul_of_nonneg_left hsq_le (sq_nonneg t))
  have hmin_t := hmin mt hmt_mem
  have hG_t := hG htIcc hmStar hm
  have hdiv_t : G mStar + (klDiv m mStar).toReal + (klDiv mStar m').toReal ≤
      G m + (klDiv m m').toReal + t * K :=
    le_of_mul_le_mul_left (by linarith) ht0
  have htK : t * K ≤ ε / 2 :=
    (mul_le_mul_of_nonneg_right (min_le_right _ _) hK.le).trans_eq (by field_simp [hK.ne'])
  linarith

/-- **General Convex Three-Point Lemma / Bregman Proximal Inequality** on `M_μ` for `m' ∈ M_μ`
(`L668-676`, `Korba22`). -/
theorem threePoint_bregman_convex {μ : Measure A} [IsProbabilityMeasure μ] {G : Measure A → ℝ}
    (hG : ∀ ⦃t : ℝ⦄, t ∈ Set.Icc (0 : ℝ) 1 → ∀ ⦃m₁ m₂ : Measure A⦄,
      m₁ ∈ admissibleMeasureSet μ → m₂ ∈ admissibleMeasureSet μ →
      G ((ENNReal.ofReal (1 - t)) • m₁ + (ENNReal.ofReal t) • m₂) ≤ (1 - t) * G m₁ + t * G m₂)
    {m' mStar m : Measure A} (hm' : m' ∈ admissibleMeasureSet μ)
    (hmStar : mStar ∈ admissibleMeasureSet μ) (hm : m ∈ admissibleMeasureSet μ)
    (hmin : ∀ n ∈ admissibleMeasureSet μ,
      G mStar + (klDiv mStar m').toReal ≤ G n + (klDiv n m').toReal) :
    G mStar + (klDiv m mStar).toReal + (klDiv mStar m').toReal ≤ G m + (klDiv m m').toReal :=
  have : IsProbabilityMeasure m' := hm'.1
  threePoint_bregman_convex_of_ne_top hG hmStar hm
    (klDiv_ne_top_of_mem_admissibleMeasureSet hmStar hm')
    (klDiv_ne_top_of_mem_admissibleMeasureSet hm hm') hmin

end ThreePointBregman

section LogDensityRecursion

variable {S A : Type*} [MeasurableSpace S] [MeasurableSpace A] {N : ℕ}
variable {μ : Measure A} [IsProbabilityMeasure μ]

/-- Exact normalized log-density identity for one mirror-descent step
(`lemma:log_recursion`, `L854-859`). -/
theorem mdNextPolicy_normalizedLogDensity_eq (φ : S × A → EuclideanSpace ℝ (Fin N))
    (hφ : HasBoundedFeatures φ) (τ lam : ℝ) (θ : EuclideanSpace ℝ (Fin N))
    (pi : AdmissiblePolicy S A μ) (s : S) (a : A) :
    (mdNextPolicy φ hφ τ lam θ pi).normalizedLogDensity s a =
      (1 - τ * lam) * pi.normalizedLogDensity s a -
        lam * (linearQApprox φ θ (s, a) - ∫ a' : A, linearQApprox φ θ (s, a') ∂μ) := by
  have hp_int : Integrable (fun a' : A ↦ pi.potential (s, a')) μ :=
    ((pi.potential.compL (fun a' ↦ (s, a')) measurable_prodMk_left).integrable μ).congr
      (ae_of_all _ fun a' ↦ BoundedBorelMap.compL_apply _ _ _ a')
  have hq_int : Integrable (fun a' : A ↦ linearQApprox φ θ (s, a')) μ :=
    (((linearQApproxBB hφ θ).compL (fun a' ↦ (s, a')) measurable_prodMk_left).integrable μ).congr
      (ae_of_all _ fun a' ↦ by simp [BoundedBorelMap.compL_apply])
  rw [AdmissiblePolicy.normalizedLogDensity_eq_potential_sub_mean,
    AdmissiblePolicy.normalizedLogDensity_eq_potential_sub_mean]
  simp only [mdNextPolicy_potential, mdPotential_apply]
  rw [integral_sub (hp_int.const_mul (1 - τ * lam)) (hq_int.const_mul lam),
    integral_const_mul, integral_const_mul]
  ring

/-- Unconditional normalized log-density recursion bound for `mdNextPolicy` with `|1 - τ * lam|`
and `|lam|`. -/
theorem norm_normalizedLogDensityBB_mdNextPolicy_le_abs
    (φ : S × A → EuclideanSpace ℝ (Fin N)) (hφ : HasBoundedFeatures φ) (τ lam : ℝ)
    (θ : EuclideanSpace ℝ (Fin N)) (pi : AdmissiblePolicy S A μ) :
    ‖(mdNextPolicy φ hφ τ lam θ pi).normalizedLogDensityBB‖ ≤
      |1 - τ * lam| * ‖pi.normalizedLogDensityBB‖ + 2 * |lam| * ‖θ‖ := by
  refine (BoundedBorelMap.norm_le (by positivity)).mpr fun sa ↦ ?_
  rcases sa with ⟨s, a⟩
  rw [AdmissiblePolicy.normalizedLogDensityBB_apply,
    mdNextPolicy_normalizedLogDensity_eq φ hφ τ lam θ pi s a]
  have h1 : |pi.normalizedLogDensity s a| ≤ ‖pi.normalizedLogDensityBB‖ := by
    simpa using pi.normalizedLogDensityBB.norm_coe_le_norm (s, a)
  have h3 : |∫ a' : A, linearQApprox φ θ (s, a') ∂μ| ≤ ‖θ‖ :=
    (abs_integral_le_integral_abs).trans
      ((integral_mono_of_nonneg (ae_of_all _ fun _ ↦ abs_nonneg _) (integrable_const _)
        (ae_of_all _ fun a' ↦ abs_linearQApprox_le hφ θ (s, a'))).trans_eq (by simp))
  have hq : |linearQApprox φ θ (s, a) - ∫ a' : A, linearQApprox φ θ (s, a') ∂μ| ≤ 2 * ‖θ‖ :=
    (abs_sub _ _).trans (by linarith [abs_linearQApprox_le hφ θ (s, a)])
  refine (abs_sub _ _).trans ?_
  rw [abs_mul, abs_mul]
  calc |1 - τ * lam| * |pi.normalizedLogDensity s a| +
          |lam| * |linearQApprox φ θ (s, a) - ∫ a' : A, linearQApprox φ θ (s, a') ∂μ|
      ≤ |1 - τ * lam| * ‖pi.normalizedLogDensityBB‖ + |lam| * (2 * ‖θ‖) :=
        add_le_add (mul_le_mul_of_nonneg_left h1 (abs_nonneg _))
          (mul_le_mul_of_nonneg_left hq (abs_nonneg _))
    _ = |1 - τ * lam| * ‖pi.normalizedLogDensityBB‖ + 2 * |lam| * ‖θ‖ := by ring

/-- Repaired normalized log-density recursion (`lemma:log_recursion`, `L332-338`, `L860-863`):
adds `0 ≤ 1 - τ * lam` (and `0 ≤ lam`); see `norm_normalizedLogDensityBB_mdNextPolicy_le_abs` for
the unconditional `|1 - τ * lam|` bound. -/
theorem norm_normalizedLogDensityBB_mdNextPolicy_le
    (φ : S × A → EuclideanSpace ℝ (Fin N)) (hφ : HasBoundedFeatures φ) {τ lam : ℝ}
    (hτlam : 0 ≤ 1 - τ * lam) (hlam : 0 ≤ lam) (θ : EuclideanSpace ℝ (Fin N))
    (pi : AdmissiblePolicy S A μ) :
    ‖(mdNextPolicy φ hφ τ lam θ pi).normalizedLogDensityBB‖ ≤
      (1 - τ * lam) * ‖pi.normalizedLogDensityBB‖ + 2 * lam * ‖θ‖ := by
  simpa [abs_of_nonneg hτlam, abs_of_nonneg hlam] using
    norm_normalizedLogDensityBB_mdNextPolicy_le_abs φ hφ τ lam θ pi

end LogDensityRecursion

section ConsecutiveKLBounds

variable {S A : Type*} [MeasurableSpace S] [MeasurableSpace A] {N : ℕ}
variable {μ : Measure A} [IsProbabilityMeasure μ]

/-- Exact KL change-of-reference bound from `TauCeti.llr_add_llr` for one mirror-descent policy
step. -/
theorem toReal_klDiv_mdNextPolicy_self_add_tau_klDiv_le
    (φ : S × A → EuclideanSpace ℝ (Fin N)) (hφ : HasBoundedFeatures φ) (τ : ℝ) {lam : ℝ}
    (hlam : 0 < lam) (θ : EuclideanSpace ℝ (Fin N)) (pi : AdmissiblePolicy S A μ) (s : S) :
    (1 / lam - τ) * (klDiv ((mdNextPolicy φ hφ τ lam θ pi).toKernel s) (pi.toKernel s)).toReal +
        τ * (klDiv ((mdNextPolicy φ hφ τ lam θ pi).toKernel s) μ).toReal ≤
      (∫ a : A, linearQApprox φ θ (s, a) ∂(pi.toKernel s) -
          ∫ a : A, linearQApprox φ θ (s, a) ∂((mdNextPolicy φ hφ τ lam θ pi).toKernel s)) +
        τ * (klDiv (pi.toKernel s) μ).toReal := by
  set pi' := mdNextPolicy φ hφ τ lam θ pi
  have hnonpos := mdNextPolicy_nonpos_step φ hφ τ hlam θ pi s
  have hpi_ac : pi.toKernel s ≪ μ := by
    rw [AdmissiblePolicy.toKernel_apply]; exact tilted_absolutelyContinuous μ _
  have hpi'_ac_pi : pi'.toKernel s ≪ pi.toKernel s := by
    rw [mdNextPolicy_toKernel_apply]; exact expWeightsUpdate_absolutelyContinuous _ _ _
  have hpi'_ac_mu : pi'.toKernel s ≪ μ := hpi'_ac_pi.trans hpi_ac
  have hlog_int_pi : ∫ a : A, pi.logDensity s a ∂(pi.toKernel s) =
      (klDiv (pi.toKernel s) μ).toReal := by
    rw [toReal_klDiv_of_measure_eq hpi_ac (by simp only [measure_univ]),
      integral_congr_ae (hpi_ac.ae_le (llr_toKernel_mu pi s))]
  have hlog_int_pi' : ∫ a : A, pi.logDensity s a ∂(pi'.toKernel s) =
      (klDiv (pi'.toKernel s) μ).toReal - (klDiv (pi'.toKernel s) (pi.toKernel s)).toReal := by
    have hllr_int_mu : Integrable (llr (pi'.toKernel s) μ) (pi'.toKernel s) :=
      (integrable_congr (hpi'_ac_mu.ae_le (llr_toKernel_mu pi' s))).mpr
        (Integrable.of_bound
          (pi'.measurable_logDensity.comp measurable_prodMk_left).aestronglyMeasurable
          (2 * ‖pi'.potential‖) (ae_of_all _ fun a ↦ pi'.abs_logDensity_le s a))
    have hllr_int_pi : Integrable (llr (pi'.toKernel s) (pi.toKernel s)) (pi'.toKernel s) :=
      (klDiv_ne_top_iff.mp (toReal_klDiv_admissiblePolicy_eq pi' pi s).1).2
    have hsum := integral_add hllr_int_pi
      ((integrable_congr (hpi'_ac_mu.ae_le (llr_toKernel_mu pi s))).mpr
        (Integrable.of_bound
          (pi.measurable_logDensity.comp measurable_prodMk_left).aestronglyMeasurable
          (2 * ‖pi.potential‖) (ae_of_all _ fun a ↦ pi.abs_logDensity_le s a)))
    have hllr_sum : (fun a : A ↦ llr (pi'.toKernel s) (pi.toKernel s) a +
        llr (pi.toKernel s) μ a) =ᵐ[pi'.toKernel s] llr (pi'.toKernel s) μ :=
      TauCeti.llr_add_llr hpi'_ac_pi hpi'_ac_mu
    rw [integral_congr_ae hllr_sum,
      integral_congr_ae (hpi'_ac_mu.ae_le (llr_toKernel_mu pi s)),
      ← toReal_klDiv_of_measure_eq hpi'_ac_mu (by simp only [measure_univ]),
      ← toReal_klDiv_of_measure_eq hpi'_ac_pi (by simp only [measure_univ])] at hsum
    linarith
  have hq_int (m : Measure A) [IsFiniteMeasure m] :
      Integrable (fun a : A ↦ linearQApprox φ θ (s, a)) m :=
    (((linearQApproxBB hφ θ).compL (fun a ↦ (s, a)) measurable_prodMk_left).integrable m).congr
      (ae_of_all _ fun a ↦ by simp [BoundedBorelMap.compL_apply])
  have hl_int (m : Measure A) [IsFiniteMeasure m] :
      Integrable (fun a : A ↦ pi.logDensity s a) m :=
    ((pi.logDensityBB.compL (fun a ↦ (s, a)) measurable_prodMk_left).integrable m).congr
      (ae_of_all _ fun a ↦ by simp [BoundedBorelMap.compL_apply])
  have hsum_int (m : Measure A) [IsFiniteMeasure m] :
      Integrable (fun a : A ↦ linearQApprox φ θ (s, a) + τ * pi.logDensity s a) m :=
    (hq_int m).add ((hl_int m).const_mul τ)
  have hA_exp : ∫ a : A, approxAdvantage φ τ θ pi (s, a) ∂(pi'.toKernel s) =
      (∫ a : A, linearQApprox φ θ (s, a) ∂(pi'.toKernel s) -
          ∫ a : A, linearQApprox φ θ (s, a) ∂(pi.toKernel s)) +
        τ * ((klDiv (pi'.toKernel s) μ).toReal - (klDiv (pi'.toKernel s) (pi.toKernel s)).toReal -
          (klDiv (pi.toKernel s) μ).toReal) := by
    simp_rw [approxAdvantage_def]
    rw [integral_sub (hsum_int _) (integrable_const _),
      integral_add (hq_int _) ((hl_int _).const_mul τ),
      integral_add (hq_int _) ((hl_int _).const_mul τ),
      integral_const_mul, integral_const_mul]
    simp only [integral_const, probReal_univ, smul_eq_mul, one_mul, hlog_int_pi, hlog_int_pi']
    ring
  rw [hA_exp] at hnonpos
  linarith

/-- **Repaired consecutive KL bound (`lemma:consecutive_KL_bounded`)**: for `0 < lam`, `0 ≤ τ`, and
`lam * τ < 1`, for every state `s : S`,
`KL(pi' s | pi s) ≤ (lam / (1 - lam * τ)) * (2 * ‖θ‖ + τ * KL(pi s | μ))`. -/
theorem klDiv_mdNextPolicy_self_le (φ : S × A → EuclideanSpace ℝ (Fin N))
    (hφ : HasBoundedFeatures φ) {τ lam : ℝ} (hτ : 0 ≤ τ) (hlam : 0 < lam)
    (hlamτ : lam * τ < 1) (θ : EuclideanSpace ℝ (Fin N)) (pi : AdmissiblePolicy S A μ) (s : S) :
    (klDiv ((mdNextPolicy φ hφ τ lam θ pi).toKernel s) (pi.toKernel s)).toReal ≤
      (lam / (1 - lam * τ)) * (2 * ‖θ‖ + τ * (klDiv (pi.toKernel s) μ).toReal) := by
  have hmain := toReal_klDiv_mdNextPolicy_self_add_tau_klDiv_le φ hφ τ hlam θ pi s
  have hQ_bound : ∀ (m : Measure A) [IsProbabilityMeasure m],
      |∫ a : A, linearQApprox φ θ (s, a) ∂m| ≤ ‖θ‖ := fun m _ ↦
    (abs_integral_le_integral_abs).trans
      ((integral_mono_of_nonneg (ae_of_all _ fun _ ↦ abs_nonneg _) (integrable_const _)
        (ae_of_all _ fun a ↦ abs_linearQApprox_le hφ θ (s, a))).trans_eq (by simp))
  have hQ_diff :
      ∫ a : A, linearQApprox φ θ (s, a) ∂(pi.toKernel s) -
          ∫ a : A, linearQApprox φ θ (s, a) ∂((mdNextPolicy φ hφ τ lam θ pi).toKernel s) ≤
        2 * ‖θ‖ := by
    linarith [(abs_le.mp (hQ_bound (pi.toKernel s))).2,
      (abs_le.mp (hQ_bound ((mdNextPolicy φ hφ τ lam θ pi).toKernel s))).1]
  have hkl_nonneg : 0 ≤ τ * (klDiv ((mdNextPolicy φ hφ τ lam θ pi).toKernel s) μ).toReal :=
    mul_nonneg hτ ENNReal.toReal_nonneg
  have hcoeff : 0 < 1 / lam - τ := by
    have hmul : 0 < lam * (1 / lam - τ) := by
      calc 0 < 1 - lam * τ := sub_pos.mpr hlamτ
        _ = lam * (1 / lam - τ) := by field_simp [hlam.ne']
    exact pos_of_mul_pos_right hmul hlam.le
  calc (klDiv ((mdNextPolicy φ hφ τ lam θ pi).toKernel s) (pi.toKernel s)).toReal
      ≤ (2 * ‖θ‖ + τ * (klDiv (pi.toKernel s) μ).toReal) / (1 / lam - τ) :=
        (le_div_iff₀' hcoeff).mpr (by linarith)
    _ = (lam / (1 - lam * τ)) * (2 * ‖θ‖ + τ * (klDiv (pi.toKernel s) μ).toReal) := by
        have hsub : 1 - lam * τ ≠ 0 := (sub_pos.mpr hlamτ).ne'
        field_simp [hlam.ne', hsub]

/-- **Quadratic `O(λ)` consecutive KL square-root bound** via zero-mean of `approxAdvantage` and
Pinsker's inequality: for `0 < lam` and all `s : S`,
`√(KL(pi' s | pi s)) ≤ √2 * lam * (‖θ‖ + |τ| * ‖pi.normalizedLogDensityBB‖)`. -/
theorem klDiv_mdNextPolicy_self_le_sq (φ : S × A → EuclideanSpace ℝ (Fin N))
    (hφ : HasBoundedFeatures φ) (τ : ℝ) {lam : ℝ} (hlam : 0 < lam)
    (θ : EuclideanSpace ℝ (Fin N)) (pi : AdmissiblePolicy S A μ) (s : S) :
    Real.sqrt ((klDiv ((mdNextPolicy φ hφ τ lam θ pi).toKernel s) (pi.toKernel s)).toReal) ≤
      Real.sqrt 2 * lam * (‖θ‖ + |τ| * ‖pi.normalizedLogDensityBB‖) := by
  set pi' := mdNextPolicy φ hφ τ lam θ pi
  set P := pi.toKernel s
  set P' := pi'.toKernel s
  set M : ℝ := ‖θ‖ + |τ| * ‖pi.normalizedLogDensityBB‖
  have hM0 : 0 ≤ M := by positivity
  let g : BoundedBorelMap (S × A) ℝ := linearQApproxBB hφ θ + τ • pi.normalizedLogDensityBB
  have hg_meas : Measurable (fun a : A ↦ g (s, a)) := g.measurable.comp measurable_prodMk_left
  have hg_bound : ∀ a : A, |g (s, a)| ≤ M := fun a ↦ by
    have hl : |pi.normalizedLogDensity s a| ≤ ‖pi.normalizedLogDensityBB‖ := by
      simpa using pi.normalizedLogDensityBB.norm_coe_le_norm (s, a)
    simp only [g, BoundedBorelMap.add_apply, BoundedBorelMap.smul_apply, linearQApproxBB_apply,
      AdmissiblePolicy.normalizedLogDensityBB_apply, smul_eq_mul]
    exact (abs_add_le _ _).trans (add_le_add (abs_linearQApprox_le hφ θ (s, a))
      (by rw [abs_mul]; gcongr))
  have hP'_ac : P' ≪ P := by
    dsimp [P', P]
    rw [mdNextPolicy_toKernel_apply]
    exact expWeightsUpdate_absolutelyContinuous _ _ _
  have hnonpos := mdNextPolicy_nonpos_step φ hφ τ hlam θ pi s
  have hkl_le_neg : (klDiv P' P).toReal ≤ -lam * ∫ a : A, approxAdvantage φ τ θ pi (s, a) ∂P' := by
    have hmul := mul_le_mul_of_nonneg_left hnonpos hlam.le
    rw [mul_add, ← mul_assoc, mul_one_div_cancel hlam.ne', one_mul, mul_zero] at hmul
    linarith
  have hneg_eq : -∫ a : A, approxAdvantage φ τ θ pi (s, a) ∂P' =
      ∫ a : A, g (s, a) ∂P - ∫ a : A, g (s, a) ∂P' := by
    have hgP' : Integrable (fun a : A ↦ g (s, a)) P' :=
      Integrable.of_bound hg_meas.aestronglyMeasurable M (ae_of_all _ hg_bound)
    have heq : (fun a : A ↦ approxAdvantage φ τ θ pi (s, a)) =
        fun a : A ↦ g (s, a) - ∫ a' : A, g (s, a') ∂P := funext fun a ↦ by
      simp only [g, BoundedBorelMap.add_apply, BoundedBorelMap.smul_apply, linearQApproxBB_apply,
        AdmissiblePolicy.normalizedLogDensityBB_apply, smul_eq_mul]
      exact approxAdvantage_eq_linearQApprox_add_normalizedLogDensity hφ τ θ pi s a
    rw [heq, integral_sub hgP' (integrable_const _)]
    simp only [integral_const, probReal_univ, smul_eq_mul, one_mul]
    ring
  have htv_bound := abs_integral_sub_integral_le_mul_tvDist hP'_ac hg_meas hg_bound
  have hkl_tv : (klDiv P' P).toReal ≤ lam * M * tvDist P' P := by
    rw [abs_sub_comm] at htv_bound
    calc (klDiv P' P).toReal
        ≤ lam * (-∫ a : A, approxAdvantage φ τ θ pi (s, a) ∂P') := by linarith
      _ = lam * (∫ a : A, g (s, a) ∂P - ∫ a : A, g (s, a) ∂P') := by rw [hneg_eq]
      _ ≤ lam * (M * tvDist P' P) := mul_le_mul_of_nonneg_left (abs_le.mp htv_bound).2 hlam.le
      _ = lam * M * tvDist P' P := by ring
  have hpinsker : tvDist P' P ≤ Real.sqrt 2 * Real.sqrt (klDiv P' P).toReal := by
    have hp := TauCeti.etvDist_sq_le_two_mul_klDiv (μ := P') (ν := P)
    have hr := ENNReal.toReal_mono
      (ENNReal.mul_ne_top ENNReal.ofNat_ne_top (toReal_klDiv_admissiblePolicy_eq pi' pi s).1) hp
    rw [ENNReal.toReal_pow, ENNReal.toReal_mul, ENNReal.toReal_ofNat] at hr
    have hsqrt_sq :
        (Real.sqrt 2 * Real.sqrt (klDiv P' P).toReal) ^ 2 = 2 * (klDiv P' P).toReal := by
      rw [mul_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt ENNReal.toReal_nonneg]
    exact le_of_sq_le_sq (hr.trans_eq hsqrt_sq.symm) (by positivity)
  have hkl_sqrt : (klDiv P' P).toReal ≤
      Real.sqrt 2 * lam * M * Real.sqrt (klDiv P' P).toReal :=
    hkl_tv.trans ((mul_le_mul_of_nonneg_left hpinsker (mul_nonneg hlam.le hM0)).trans_eq (by ring))
  rcases eq_or_lt_of_le (ENNReal.toReal_nonneg (a := klDiv P' P)) with hzero | hpos
  · rw [← hzero, Real.sqrt_zero]; positivity
  · have hrt_pos : 0 < Real.sqrt (klDiv P' P).toReal := Real.sqrt_pos.mpr hpos
    nth_rw 1 [← Real.mul_self_sqrt hpos.le] at hkl_sqrt
    exact le_of_mul_le_mul_right hkl_sqrt hrt_pos

/-- Squared `O(λ^2)` consecutive KL bound for `0 < lam`. -/
theorem toReal_klDiv_mdNextPolicy_self_le_sq (φ : S × A → EuclideanSpace ℝ (Fin N))
    (hφ : HasBoundedFeatures φ) (τ : ℝ) {lam : ℝ} (hlam : 0 < lam)
    (θ : EuclideanSpace ℝ (Fin N)) (pi : AdmissiblePolicy S A μ) (s : S) :
    (klDiv ((mdNextPolicy φ hφ τ lam θ pi).toKernel s) (pi.toKernel s)).toReal ≤
      2 * lam ^ 2 * (‖θ‖ + |τ| * ‖pi.normalizedLogDensityBB‖) ^ 2 := by
  have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _)
    (klDiv_mdNextPolicy_self_le_sq φ hφ τ hlam θ pi s) 2
  rw [Real.sq_sqrt ENNReal.toReal_nonneg] at hsq
  refine hsq.trans_eq ?_
  rw [mul_pow, mul_pow, Real.sq_sqrt (by norm_num)]

/-- Counterexample witness showing that the unamended bound
`KL(pi' s | pi s) ≤ (lam / (1 - lam * τ)) * ‖θ‖` claimed in `lemma:consecutive_KL_bounded`
(`L1002-1006` of `arXiv:2602.10838`) fails when `θ = 0` and `pi(·|s) ≠ μ`. -/
theorem exists_lt_klDiv_mdNextPolicy_self_of_zero :
    ∃ (μ : Measure Bool) (_ : IsProbabilityMeasure μ)
      (φ : Unit × Bool → EuclideanSpace ℝ (Fin 1)) (hφ : HasBoundedFeatures φ)
      (τ lam : ℝ) (θ : EuclideanSpace ℝ (Fin 1)) (pi : AdmissiblePolicy Unit Bool μ),
      0 < τ ∧ 0 < lam ∧ lam * τ < 1 ∧
        (lam / (1 - lam * τ)) * ‖θ‖ <
          (klDiv ((mdNextPolicy φ hφ τ lam θ pi).toKernel ()) (pi.toKernel ())).toReal := by
  let μ : Measure Bool := (2⁻¹ : ℝ≥0) • Measure.dirac false + (2⁻¹ : ℝ≥0) • Measure.dirac true
  have hμProb : IsProbabilityMeasure μ := by
    constructor
    rw [add_apply, smul_apply, smul_apply, measure_univ, measure_univ,
      ENNReal.smul_def, smul_eq_mul, mul_one, ENNReal.coe_inv two_ne_zero, ENNReal.coe_ofNat,
      ← one_div]
    exact ENNReal.add_halves 1
  let e0 : EuclideanSpace ℝ (Fin 1) := (EuclideanSpace.equiv (Fin 1) ℝ).symm (fun _ ↦ 1)
  let φ : Unit × Bool → EuclideanSpace ℝ (Fin 1) := fun _ ↦ e0
  have hφ : HasBoundedFeatures φ := hasBoundedFeatures_iff.mpr ⟨fun _ ↦ measurable_const, fun _ ↦ by
    have hsq : ‖e0‖ ^ 2 = (1 : ℝ) := by rw [PiLp.norm_sq_eq_of_L2]; simp [e0]
    nlinarith [norm_nonneg e0]⟩
  let fbb : BoundedBorelMap (Unit × Bool) ℝ :=
    BoundedBorelMap.ofFunction (fun p : Unit × Bool ↦ if p.2 then 1 else -1)
      (Measurable.ite ((measurableSet_singleton true).preimage measurable_snd) measurable_const
        measurable_const)
      ⟨1, zero_le_one, fun p ↦ by by_cases hp : p.2 <;> simp [hp]⟩
  let pi : AdmissiblePolicy Unit Bool μ := ⟨fbb⟩
  refine ⟨μ, hμProb, φ, hφ, 1, 1 / 2, 0, pi, zero_lt_one, by norm_num, by norm_num, ?_⟩
  simp only [norm_zero, mul_zero]
  set pi' := mdNextPolicy φ hφ 1 (1 / 2) 0 pi
  have hne_top : klDiv (pi'.toKernel ()) (pi.toKernel ()) ≠ ⊤ :=
    (toReal_klDiv_admissiblePolicy_eq pi' pi ()).1
  refine lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm fun h0 ↦ ?_)
  rw [ENNReal.toReal_eq_zero_iff] at h0
  have heq : pi'.toKernel () = pi.toKernel () := klDiv_eq_zero_iff.mp (h0.resolve_right hne_top)
  have hlog_eq : (fun a : Bool ↦ pi'.logDensity () a) =ᵐ[μ] fun a : Bool ↦ pi.logDensity () a := by
    have h1 := llr_toKernel_mu pi' ()
    have h2 := llr_toKernel_mu pi ()
    rw [heq] at h1
    filter_upwards [h1, h2] with a ha1 ha2
    exact ha1.symm.trans ha2
  have hnorm_eq : (fun a : Bool ↦ pi'.normalizedLogDensity () a) =ᵐ[μ]
      fun a : Bool ↦ pi.normalizedLogDensity () a := by
    have hint_eq : ∫ a : Bool, pi'.logDensity () a ∂μ = ∫ a : Bool, pi.logDensity () a ∂μ :=
      integral_congr_ae hlog_eq
    filter_upwards [hlog_eq] with a ha
    rw [AdmissiblePolicy.normalizedLogDensity_def, AdmissiblePolicy.normalizedLogDensity_def,
      ha, hint_eq]
  have hμ_true : μ {true} ≠ 0 := by
    simp [μ, Measure.dirac_apply_of_mem (mem_singleton true)]
  have ha_eq : pi'.normalizedLogDensity () true = pi.normalizedLogDensity () true := by
    by_contra hne
    have hsub : ({true} : Set Bool) ⊆
        {a : Bool | pi'.normalizedLogDensity () a ≠ pi.normalizedLogDensity () a} :=
      fun a ha ↦ by rcases mem_singleton_iff.mp ha with rfl; exact hne
    exact hμ_true (measure_mono_null hsub (ae_iff.mp hnorm_eq))
  rw [mdNextPolicy_normalizedLogDensity_eq φ hφ 1 (1 / 2) 0 pi () true] at ha_eq
  simp only [linearQApprox_zero, integral_zero, sub_zero, mul_zero] at ha_eq
  have hpi_val : pi.normalizedLogDensity () true = 1 := by
    rw [AdmissiblePolicy.normalizedLogDensity_eq_potential_sub_mean]
    have hf_meas : Measurable (fun b : Bool ↦ pi.potential ((), b)) :=
      pi.potential.measurable.comp measurable_prodMk_left
    have hp_mean : ∫ b : Bool, pi.potential ((), b) ∂μ = 0 := by
      rw [integral_add_measure ((integrable_dirac (by simp)).smul_measure_nnreal)
          ((integrable_dirac (by simp)).smul_measure_nnreal),
        integral_smul_nnreal_measure, integral_smul_nnreal_measure,
        integral_dirac' _ false hf_meas.stronglyMeasurable,
        integral_dirac' _ true hf_meas.stronglyMeasurable]
      simp [pi, fbb, NNReal.smul_def]
    rw [hp_mean, sub_zero]
    simp [pi, fbb]
  linarith

end ConsecutiveKLBounds

attribute [nolint defsWithUnderscore]
  approxAdvantageBB mdPotential mdNextPolicy mirrorDescentObj
  exactMdPotential exactMdNextPolicy admissibleMeasureSet

end Papers.arxiv_2602_10838
