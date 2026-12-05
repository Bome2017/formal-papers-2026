module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Asger Waagepetersen, Asbjørn Risom, Niels
   Richard Hansen, Anton Rask Lundborg, "Outcome-adapted Automatic Debiased Machine Learning",
   arXiv:2607.03351 (v1), https://arxiv.org/abs/2607.03351v1. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2607_03351.Basic
public import Papers.arxiv_2607_03351.CovariateRep

import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Riesz-Adapted Covariate Representations

Formalizes Section 3.1 and the remainder of Appendix A.1
(`L1272-1358`) of *Outcome-adapted Automatic Debiased Machine Learning* (`arXiv:2607.03351v1`),
using only standard Lean axioms.

## Main declarations

- `HasCondDensity`: conditional density $f_P(\cdot \mid w)$ of $U$ given $W = w$ with respect
  to a $\sigma$-finite measure $\mu$.
- `integralKernelOp`: integral-kernel operator
  $m((u, w), \nu) = \int g(\tilde u) \nu(\tilde u, w)\,d\mu(\tilde u)$ when integrable and `0`
  otherwise.
- `lem_int_treat_func_operator`, `lem_int_treat_func_rieszRep`,
  `lem_int_treat_func_permissible`: Lemma 1.
- `rieszAdaptedResidual`, `thm_supp_with_precision`: Theorem 2, proving $V_{h,P} - V_P =
  \mathrm{Var}_P(R_P) \ge 0$ when
  $\alpha_{h,P}(Z) = \alpha_P(X)$ for representations $Z = (U, \tilde h(W))$.

## Formalization Notes

None.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology

namespace Papers.arxiv_2607_03351

section ConditionalDensity

variable {𝒰 𝒲 : Type*} [MeasurableSpace 𝒰] [MeasurableSpace 𝒲]

private lemma memLp_comp_fst {𝒳 : Type*} [MeasurableSpace 𝒳] {P : Measure (𝒳 × ℝ)}
    {f : 𝒳 → ℝ} (hfm : Measurable f) (hf : MemLp f 2 (marginalX P)) :
    MemLp (fun p : 𝒳 × ℝ ↦ f p.1) 2 P :=
  (memLp_map_measure_iff hfm.aestronglyMeasurable measurable_fst.aemeasurable).mp
    (by rwa [← marginalX_def])

/-- Guarded quotient-bound equivalence avoiding Mathlib's totalized `/ 0 = 0` loophole: for
nonnegative `b` and `c`, `(b = 0 → a = 0) ∧ |a / b| ≤ c` holds iff `|a| ≤ c * b`. -/
theorem abs_div_le_iff_abs_le_mul {a b c : ℝ} (hb : 0 ≤ b) (hc : 0 ≤ c) :
    ((b = 0 → a = 0) ∧ |a / b| ≤ c) ↔ |a| ≤ c * b := by
  constructor
  · rintro ⟨hb0, hab⟩
    rcases hb.eq_or_lt with rfl | hb_pos
    · rw [hb0 rfl, abs_zero, mul_zero]
    · rwa [abs_div, abs_of_pos hb_pos, div_le_iff₀ hb_pos] at hab
  · intro h
    refine ⟨fun hb0 ↦ abs_nonpos_iff.mp (by simpa [hb0] using h), ?_⟩
    rcases hb.eq_or_lt with rfl | hb_pos
    · simpa using hc
    · rwa [abs_div, abs_of_pos hb_pos, div_le_iff₀ hb_pos]

/-- Conditional density $f_P(\cdot \mid w)$ of $U$ given $W = w$ with respect to $\mu$: `fP` is
jointly measurable and nonnegative, $\int f_P(u \mid w)\,d\mu(u) = 1$ for all $w$, and
$P_X$ disintegrates along $P_W = (P_X).\mathrm{map}\,\mathrm{Prod.snd}$ via $f_P$. -/
def HasCondDensity (P : Measure ((𝒰 × 𝒲) × ℝ)) (μ : Measure 𝒰) (fP : 𝒰 → 𝒲 → ℝ) : Prop :=
  Measurable (Function.uncurry fP) ∧ (∀ u w, 0 ≤ fP u w) ∧
    (∀ w, ∫⁻ u, ENNReal.ofReal (fP u w) ∂μ = 1) ∧
    ∀ {s : Set (𝒰 × 𝒲)}, MeasurableSet s → (marginalX P) s =
      ∫⁻ w, ∫⁻ u, s.indicator 1 (u, w) * ENNReal.ofReal (fP u w) ∂μ
        ∂((marginalX P).map Prod.snd)

theorem hasCondDensity_def (P : Measure ((𝒰 × 𝒲) × ℝ)) (μ : Measure 𝒰) (fP : 𝒰 → 𝒲 → ℝ) :
    HasCondDensity P μ fP = (Measurable (Function.uncurry fP) ∧ (∀ u w, 0 ≤ fP u w) ∧
      (∀ w, ∫⁻ u, ENNReal.ofReal (fP u w) ∂μ = 1) ∧
      ∀ {s : Set (𝒰 × 𝒲)}, MeasurableSet s → (marginalX P) s =
        ∫⁻ w, ∫⁻ u, s.indicator 1 (u, w) * ENNReal.ofReal (fP u w) ∂μ
          ∂((marginalX P).map Prod.snd)) := by rfl

@[simp, grind =]
theorem hasCondDensity_iff {P : Measure ((𝒰 × 𝒲) × ℝ)} {μ : Measure 𝒰} {fP : 𝒰 → 𝒲 → ℝ} :
    HasCondDensity P μ fP ↔ Measurable (Function.uncurry fP) ∧ (∀ u w, 0 ≤ fP u w) ∧
      (∀ w, ∫⁻ u, ENNReal.ofReal (fP u w) ∂μ = 1) ∧
      ∀ {s : Set (𝒰 × 𝒲)}, MeasurableSet s → (marginalX P) s =
        ∫⁻ w, ∫⁻ u, s.indicator 1 (u, w) * ENNReal.ofReal (fP u w) ∂μ
          ∂((marginalX P).map Prod.snd) := by rfl

theorem HasCondDensity.measurable_uncurry {P : Measure ((𝒰 × 𝒲) × ℝ)} {μ : Measure 𝒰}
    {fP : 𝒰 → 𝒲 → ℝ} (hfP : HasCondDensity P μ fP) : Measurable (Function.uncurry fP) := hfP.1

private lemma HasCondDensity.measurable_ofReal {P : Measure ((𝒰 × 𝒲) × ℝ)} {μ : Measure 𝒰}
    {fP : 𝒰 → 𝒲 → ℝ} (hfP : HasCondDensity P μ fP) :
    Measurable (fun x : 𝒰 × 𝒲 ↦ ENNReal.ofReal (fP x.1 x.2)) :=
  hfP.measurable_uncurry.ennreal_ofReal

theorem HasCondDensity.nonneg {P : Measure ((𝒰 × 𝒲) × ℝ)} {μ : Measure 𝒰}
    {fP : 𝒰 → 𝒲 → ℝ} (hfP : HasCondDensity P μ fP) (u : 𝒰) (w : 𝒲) : 0 ≤ fP u w := hfP.2.1 u w

theorem HasCondDensity.lintegral_eq_one {P : Measure ((𝒰 × 𝒲) × ℝ)} {μ : Measure 𝒰}
    {fP : 𝒰 → 𝒲 → ℝ} (hfP : HasCondDensity P μ fP) (w : 𝒲) :
    ∫⁻ u, ENNReal.ofReal (fP u w) ∂μ = 1 := hfP.2.2.1 w

theorem HasCondDensity.integrable_density {P : Measure ((𝒰 × 𝒲) × ℝ)} {μ : Measure 𝒰}
    {fP : 𝒰 → 𝒲 → ℝ} (hfP : HasCondDensity P μ fP) (w : 𝒲) :
    Integrable (fun u ↦ fP u w) μ ∧ ∫ u, fP u w ∂μ = 1 := by
  have hm : Measurable (fun u ↦ fP u w) := hfP.measurable_uncurry.comp measurable_prodMk_right
  have hint : Integrable (fun u ↦ fP u w) μ := ⟨hm.aestronglyMeasurable, by
    have heq : (fun u ↦ ‖fP u w‖ₑ) = fun u ↦ ENNReal.ofReal (fP u w) := by
      ext u; rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (hfP.nonneg u w)]
    change ∫⁻ u, ‖fP u w‖ₑ ∂μ < ⊤
    rw [heq, hfP.lintegral_eq_one w]; exact ENNReal.one_lt_top⟩
  refine ⟨hint, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall fun u ↦ hfP.nonneg u w)
    hm.aestronglyMeasurable, hfP.lintegral_eq_one w, ENNReal.toReal_one]

theorem HasCondDensity.marginalX_eq_withDensity {P : Measure ((𝒰 × 𝒲) × ℝ)} [IsFiniteMeasure P]
    {μ : Measure 𝒰} [SigmaFinite μ] {fP : 𝒰 → 𝒲 → ℝ} (hfP : HasCondDensity P μ fP) :
    marginalX P = (μ.prod ((marginalX P).map Prod.snd)).withDensity
      (fun x : 𝒰 × 𝒲 ↦ ENNReal.ofReal (fP x.1 x.2)) := by
  have : IsFiniteMeasure ((marginalX P).map Prod.snd) := by rw [marginalX_def]; infer_instance
  refine Measure.ext fun s hs ↦ ?_
  rw [withDensity_apply _ hs, ← lintegral_indicator hs,
    lintegral_prod_symm' _ (hfP.measurable_ofReal.indicator hs)]
  refine (hfP.2.2.2 hs).trans (lintegral_congr fun w ↦ lintegral_congr fun u ↦ ?_)
  by_cases hmem : (u, w) ∈ s <;> simp [hmem]

theorem HasCondDensity.ae_marginalX_of_ae_prod {P : Measure ((𝒰 × 𝒲) × ℝ)} [IsFiniteMeasure P]
    {μ : Measure 𝒰} [SigmaFinite μ] {fP : 𝒰 → 𝒲 → ℝ} (hfP : HasCondDensity P μ fP)
    {p : 𝒰 → 𝒲 → Prop}
    (hp : ∀ᵐ q ∂(((marginalX P).map Prod.snd).prod μ), p q.2 q.1) :
    ∀ᵐ x ∂(marginalX P), p x.1 x.2 := by
  let P_W := (marginalX P).map Prod.snd
  have : IsFiniteMeasure P_W := by dsimp only [P_W]; rw [marginalX_def]; infer_instance
  have h1 : ∀ᵐ x ∂(μ.prod P_W), p x.1 x.2 :=
    (Measure.measurePreserving_swap (μ := μ) (ν := P_W)).quasiMeasurePreserving.ae hp
  rw [hfP.marginalX_eq_withDensity]
  exact (withDensity_absolutelyContinuous _ _).ae_le h1

theorem HasCondDensity.ae_mul_eq_of_ae_marginalX {P : Measure ((𝒰 × 𝒲) × ℝ)} [IsFiniteMeasure P]
    {μ : Measure 𝒰} [SigmaFinite μ] {fP : 𝒰 → 𝒲 → ℝ} (hfP : HasCondDensity P μ fP)
    {φ₁ φ₂ : 𝒰 × 𝒲 → ℝ} (h₁ : Measurable φ₁) (h₂ : Measurable φ₂)
    (hae : φ₁ =ᵐ[marginalX P] φ₂) :
    ∀ᵐ w ∂((marginalX P).map Prod.snd), ∀ᵐ u ∂μ, fP u w * φ₁ (u, w) = fP u w * φ₂ (u, w) := by
  let P_W := (marginalX P).map Prod.snd
  have : IsFiniteMeasure P_W := by dsimp only [P_W]; rw [marginalX_def]; infer_instance
  let A : Set (𝒰 × 𝒲) := {x | φ₁ x ≠ φ₂ x}
  have hA : MeasurableSet A := (measurableSet_eq_fun h₁ h₂).compl
  have h0 : (μ.prod P_W).withDensity (fun x : 𝒰 × 𝒲 ↦ ENNReal.ofReal (fP x.1 x.2)) A = 0 := by
    rw [← hfP.marginalX_eq_withDensity]; exact ae_iff.mp hae
  rw [withDensity_apply _ hA, ← lintegral_indicator hA,
    lintegral_eq_zero_iff (hfP.measurable_ofReal.indicator hA)] at h0
  have hprod : ∀ᵐ x ∂(μ.prod P_W), fP x.1 x.2 * φ₁ x = fP x.1 x.2 * φ₂ x := by
    filter_upwards [h0] with x hx
    by_cases hmem : x ∈ A
    · simp only [Set.indicator_of_mem hmem, Pi.zero_apply, ENNReal.ofReal_eq_zero] at hx
      rw [le_antisymm hx (hfP.nonneg x.1 x.2), zero_mul, zero_mul]
    · simp only [A, Set.mem_ofPred_eq, not_not] at hmem; rw [hmem]
  exact Measure.ae_ae_of_ae_prod
    ((Measure.measurePreserving_swap (μ := P_W) (ν := μ)).quasiMeasurePreserving.ae hprod)

theorem HasCondDensity.lintegral_eq {P : Measure ((𝒰 × 𝒲) × ℝ)} [IsFiniteMeasure P]
    {μ : Measure 𝒰} [SigmaFinite μ] {fP : 𝒰 → 𝒲 → ℝ} (hfP : HasCondDensity P μ fP)
    {φ : 𝒰 × 𝒲 → ℝ≥0∞} (hφ : Measurable φ) :
    ∫⁻ x, φ x ∂(marginalX P) =
      ∫⁻ w, ∫⁻ u, φ (u, w) * ENNReal.ofReal (fP u w) ∂μ ∂((marginalX P).map Prod.snd) := by
  have : IsFiniteMeasure ((marginalX P).map Prod.snd) := by rw [marginalX_def]; infer_instance
  conv_lhs => rw [hfP.marginalX_eq_withDensity]
  rw [lintegral_withDensity_eq_lintegral_mul _ hfP.measurable_ofReal hφ,
    lintegral_prod_symm' _ (hfP.measurable_ofReal.mul hφ)]
  exact lintegral_congr fun w ↦ lintegral_congr fun u ↦ mul_comm _ _

theorem HasCondDensity.integrable_iff {P : Measure ((𝒰 × 𝒲) × ℝ)} [IsFiniteMeasure P]
    {μ : Measure 𝒰} [SigmaFinite μ] {fP : 𝒰 → 𝒲 → ℝ} (hfP : HasCondDensity P μ fP)
    {φ : 𝒰 × 𝒲 → ℝ} :
    Integrable φ (marginalX P) ↔
      Integrable (fun x : 𝒰 × 𝒲 ↦ fP x.1 x.2 * φ x) (μ.prod ((marginalX P).map Prod.snd)) := by
  conv_lhs => rw [hfP.marginalX_eq_withDensity]
  rw [integrable_withDensity_iff hfP.measurable_ofReal
    (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (hfP.nonneg _ _)]
  exact ⟨fun h ↦ h.congr (Filter.Eventually.of_forall fun _ ↦ mul_comm _ _),
    fun h ↦ h.congr (Filter.Eventually.of_forall fun _ ↦ mul_comm _ _)⟩

theorem HasCondDensity.integral_eq {P : Measure ((𝒰 × 𝒲) × ℝ)} [IsFiniteMeasure P]
    {μ : Measure 𝒰} [SigmaFinite μ] {fP : 𝒰 → 𝒲 → ℝ} (hfP : HasCondDensity P μ fP)
    {φ : 𝒰 × 𝒲 → ℝ} (hφ : Integrable φ (marginalX P)) :
    ∫ x, φ x ∂(marginalX P) =
      ∫ w, ∫ u, fP u w * φ (u, w) ∂μ ∂((marginalX P).map Prod.snd) := by
  have : IsFiniteMeasure ((marginalX P).map Prod.snd) := by rw [marginalX_def]; infer_instance
  have hφ' := hfP.integrable_iff.mp hφ
  conv_lhs => rw [hfP.marginalX_eq_withDensity]
  rw [integral_withDensity_eq_integral_toReal_smul hfP.measurable_ofReal
    (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  simpa only [ENNReal.toReal_ofReal (hfP.nonneg _ _), smul_eq_mul] using
    integral_prod_symm (fun x : 𝒰 × 𝒲 ↦ fP x.1 x.2 * φ x) hφ'

theorem HasCondDensity.condExp_ae_eq {P : Measure ((𝒰 × 𝒲) × ℝ)} [IsFiniteMeasure P]
    {μ : Measure 𝒰} [SigmaFinite μ] {fP : 𝒰 → 𝒲 → ℝ} (hfP : HasCondDensity P μ fP)
    {φ : 𝒰 × 𝒲 → ℝ} (hφm : Measurable φ) (hφ : Integrable φ (marginalX P)) :
    P[fun p : (𝒰 × 𝒲) × ℝ ↦ φ p.1 | ‹MeasurableSpace 𝒲›.comap (fun p ↦ p.1.2)] =ᵐ[P]
      fun p : (𝒰 × 𝒲) × ℝ ↦ ∫ u, fP u p.1.2 * φ (u, p.1.2) ∂μ := by
  let P_W := (marginalX P).map Prod.snd
  have : IsFiniteMeasure P_W := by dsimp only [P_W]; rw [marginalX_def]; infer_instance
  let mW : MeasurableSpace ((𝒰 × 𝒲) × ℝ) := ‹MeasurableSpace 𝒲›.comap (fun p ↦ p.1.2)
  have hmW : mW ≤ Prod.instMeasurableSpace := (measurable_snd.comp measurable_fst).comap_le
  let ψ : 𝒲 → ℝ := fun w ↦ ∫ u, fP u w * φ (u, w) ∂μ
  have hψ_m : Measurable ψ := (StronglyMeasurable.integral_prod_left (f := fun u w ↦ fP u w *
    φ (u, w)) (hfP.measurable_uncurry.mul hφm).stronglyMeasurable).measurable
  have hψ_intW : Integrable ψ P_W := (hfP.integrable_iff.mp hφ).integral_prod_right
  have hφP_int : Integrable (fun p : (𝒰 × 𝒲) × ℝ ↦ φ p.1) P :=
    (integrable_map_measure hφm.aestronglyMeasurable measurable_fst.aemeasurable).mp
      (by simpa only [marginalX_def] using hφ)
  have hψP_int : Integrable (fun p : (𝒰 × 𝒲) × ℝ ↦ ψ p.1.2) P :=
    (integrable_map_measure hψ_m.aestronglyMeasurable
      (measurable_snd.comp measurable_fst).aemeasurable).mp (by
      simpa only [P_W, marginalX_def, Measure.map_map measurable_snd measurable_fst] using hψ_intW)
  refine (ae_eq_condExp_of_forall_setIntegral_eq hmW hφP_int (fun _ _ _ ↦ hψP_int.integrableOn)
    (fun s ⟨t, ht, hs⟩ _ ↦ ?_) (hψ_m.stronglyMeasurable.comp_measurable
      (comap_measurable _)).aestronglyMeasurable).symm
  subst hs
  have h1 : ∫ p in (fun p : (𝒰 × 𝒲) × ℝ ↦ p.1.2) ⁻¹' t, φ p.1 ∂P =
      ∫ x, (Prod.snd ⁻¹' t).indicator φ x ∂(marginalX P) := by
    rw [show (fun p : (𝒰 × 𝒲) × ℝ ↦ p.1.2) ⁻¹' t = Prod.fst ⁻¹' (Prod.snd ⁻¹' t) from rfl,
      ← setIntegral_map (measurable_snd ht) hφm.aestronglyMeasurable measurable_fst.aemeasurable,
      ← marginalX_def, integral_indicator (measurable_snd ht)]
  have h2 : ∫ p in (fun p : (𝒰 × 𝒲) × ℝ ↦ p.1.2) ⁻¹' t, ψ p.1.2 ∂P = ∫ w in t, ψ w ∂P_W := by
    change ∫ p in (Prod.snd ∘ Prod.fst) ⁻¹' t, ψ ((Prod.snd ∘ Prod.fst) p) ∂P =
      ∫ w in t, ψ w ∂((marginalX P).map Prod.snd)
    rw [marginalX_def, Measure.map_map measurable_snd measurable_fst]
    exact (setIntegral_map ht hψ_m.aestronglyMeasurable
      (measurable_snd.comp measurable_fst).aemeasurable).symm
  rw [h2, h1, hfP.integral_eq (hφ.indicator (measurable_snd ht)), ← integral_indicator ht]
  refine integral_congr_ae (Filter.Eventually.of_forall fun w ↦ ?_)
  dsimp only [ψ]; by_cases hw : w ∈ t <;> simp [hw]

end ConditionalDensity

section IntegralKernelDef

variable {𝒰 𝒲 : Type*} [MeasurableSpace 𝒰]

/-- Integral-kernel operator:
$m((u, w), \nu) = \int g(\tilde u) \nu(\tilde u, w)\,d\mu(\tilde u)$ whenever
$\tilde u \mapsto g(\tilde u)\nu(\tilde u, w)$ is $\mu$-integrable, and `0` otherwise
(which equals the Bochner integral in Lean by `integral_undef`). -/
def integralKernelOp (μ : Measure 𝒰) (g : 𝒰 → ℝ) (ν : 𝒰 × 𝒲 → ℝ) (x : 𝒰 × 𝒲) : ℝ :=
  ∫ u, g u * ν (u, x.2) ∂μ

theorem integralKernelOp_def (μ : Measure 𝒰) (g : 𝒰 → ℝ) (ν : 𝒰 × 𝒲 → ℝ) :
    integralKernelOp μ g ν = fun x : 𝒰 × 𝒲 ↦ ∫ u, g u * ν (u, x.2) ∂μ := by rfl

@[simp, grind =]
theorem integralKernelOp_apply (μ : Measure 𝒰) (g : 𝒰 → ℝ) (ν : 𝒰 × 𝒲 → ℝ) (x : 𝒰 × 𝒲) :
    integralKernelOp μ g ν x = ∫ u, g u * ν (u, x.2) ∂μ := by rfl

theorem integralKernelOp_eq_integral (μ : Measure 𝒰) (g : 𝒰 → ℝ) (ν : 𝒰 × 𝒲 → ℝ)
    (x : 𝒰 × 𝒲) : integralKernelOp μ g ν x = ∫ u, g u * ν (u, x.2) ∂μ := by rfl

theorem integralKernelOp_eq_zero_of_not_integrable (μ : Measure 𝒰) (g : 𝒰 → ℝ)
    (ν : 𝒰 × 𝒲 → ℝ) (x : 𝒰 × 𝒲) (h : ¬ Integrable (fun u ↦ g u * ν (u, x.2)) μ) :
    integralKernelOp μ g ν x = 0 := integral_undef h

end IntegralKernelDef

section IntegralKernelOperator

variable {𝒰 𝒲 : Type*} [MeasurableSpace 𝒰] [MeasurableSpace 𝒲]

@[fun_prop]
theorem measurable_integralKernelOp {μ : Measure 𝒰} [SigmaFinite μ] {g : 𝒰 → ℝ}
    (hg : Measurable g) {ν : 𝒰 × 𝒲 → ℝ} (hν : Measurable ν) :
    Measurable (integralKernelOp μ g ν) := by
  rw [show integralKernelOp μ g ν = fun x : 𝒰 × 𝒲 ↦ ∫ u, g u * ν (u, x.2) ∂μ from
    funext (integralKernelOp_eq_integral μ g ν)]
  exact (StronglyMeasurable.integral_prod_left (f := fun u w ↦ g u * ν (u, w))
    ((hg.comp measurable_fst).mul hν).stronglyMeasurable).measurable.comp measurable_snd

private lemma lintegral_abs_mul_le_sq {μ : Measure 𝒰} [SigmaFinite μ] {P : Measure ((𝒰 × 𝒲) × ℝ)}
    [IsProbabilityMeasure P] {fP : 𝒰 → 𝒲 → ℝ} (hfP : HasCondDensity P μ fP) {g : 𝒰 → ℝ}
    (hg : Measurable g) {κ : ℝ} (hκ : 0 ≤ κ)
    (hbdd : (∀ᵐ q ∂(((marginalX P).map Prod.snd).prod μ), fP q.2 q.1 = 0 → g q.2 = 0) ∧
      (∀ᵐ q ∂(((marginalX P).map Prod.snd).prod μ), |g q.2 / fP q.2 q.1| ≤ κ))
    {ν : 𝒰 × 𝒲 → ℝ} (hνm : Measurable ν) (hν : MemLp ν 2 (marginalX P)) :
    (∀ᵐ w ∂((marginalX P).map Prod.snd), Integrable (fun u ↦ g u * ν (u, w)) μ) ∧
      ∫⁻ x, ENNReal.ofReal ((integralKernelOp μ g ν x) ^ 2) ∂(marginalX P) ≤
        ENNReal.ofReal (κ ^ 2) * ∫⁻ x, ENNReal.ofReal ((ν x) ^ 2) ∂(marginalX P) := by
  let P_W := (marginalX P).map Prod.snd
  have : IsFiniteMeasure P_W := Measure.isFiniteMeasure_map _ _
  have hpw_bdd : ∀ᵐ w ∂P_W, ∀ᵐ u ∂μ, |g u| ≤ κ * fP u w := Measure.ae_ae_of_ae_prod (by
    filter_upwards [hbdd.1, hbdd.2] with q hq0 hqb
    exact (abs_div_le_iff_abs_le_mul (hfP.nonneg q.2 q.1) hκ).mp ⟨hq0, hqb⟩)
  have hw_bound : ∀ᵐ w ∂P_W, (∫⁻ u, ENNReal.ofReal |g u * ν (u, w)| ∂μ) ^ 2 ≤
      ENNReal.ofReal (κ ^ 2) *
        ∫⁻ u, ENNReal.ofReal (ν (u, w) ^ 2) * ENNReal.ofReal (fP u w) ∂μ := by
    filter_upwards [hpw_bdd] with w hw
    let A : 𝒰 → ℝ≥0∞ := fun u ↦ ENNReal.ofReal (Real.sqrt (fP u w))
    let B : 𝒰 → ℝ≥0∞ := fun u ↦ ENNReal.ofReal (Real.sqrt (fP u w) * |ν (u, w)|)
    have hf_m : Measurable (fun u ↦ fP u w) := hfP.measurable_uncurry.comp measurable_prodMk_right
    have hνw_m : Measurable (fun u ↦ ν (u, w)) := hνm.comp measurable_prodMk_right
    have hA_m : Measurable A := hf_m.sqrt.ennreal_ofReal
    have hB_m : Measurable B :=
      (hf_m.sqrt.mul (continuous_abs.measurable.comp hνw_m)).ennreal_ofReal
    have hle1 : ∫⁻ u, ENNReal.ofReal |g u * ν (u, w)| ∂μ ≤
        ENNReal.ofReal κ * ∫⁻ u, (A * B) u ∂μ := by
      rw [← lintegral_const_mul _ (hA_m.mul hB_m)]
      refine lintegral_mono_ae (hw.mono fun u hu ↦ ?_)
      have hmul : (A * B) u = ENNReal.ofReal (fP u w * |ν (u, w)|) := by
        dsimp only [Pi.mul_apply, A, B]
        rw [← ENNReal.ofReal_mul (Real.sqrt_nonneg _), ← mul_assoc,
          Real.mul_self_sqrt (hfP.nonneg u w)]
      rw [hmul, ← ENNReal.ofReal_mul hκ, ← mul_assoc, abs_mul]
      exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hu (abs_nonneg _))
    have hcs := ENNReal.lintegral_mul_le_Lp_mul_Lq μ Real.HolderConjugate.two_two
      hA_m.aemeasurable hB_m.aemeasurable
    have hA2 : ∫⁻ u, A u ^ (2 : ℝ) ∂μ = 1 := by
      rw [show (fun u ↦ A u ^ (2 : ℝ)) = fun u ↦ ENNReal.ofReal (fP u w) from funext fun u ↦ by
        dsimp only [A]; rw [ENNReal.rpow_two, ← ENNReal.ofReal_pow (Real.sqrt_nonneg _),
          Real.sq_sqrt (hfP.nonneg u w)], hfP.lintegral_eq_one w]
    have hB2 : (fun u ↦ B u ^ (2 : ℝ)) =
        fun u ↦ ENNReal.ofReal (ν (u, w) ^ 2) * ENNReal.ofReal (fP u w) := funext fun u ↦ by
      dsimp only [B]
      rw [ENNReal.rpow_two, ← ENNReal.ofReal_pow (mul_nonneg (Real.sqrt_nonneg _) (abs_nonneg _)),
        mul_pow, Real.sq_sqrt (hfP.nonneg u w), sq_abs, mul_comm (fP u w),
        ENNReal.ofReal_mul (sq_nonneg _)]
    rw [hA2, ENNReal.one_rpow, one_mul, hB2] at hcs
    have hle2 := hle1.trans (mul_le_mul_of_nonneg_left hcs bot_le)
    calc (∫⁻ u, ENNReal.ofReal |g u * ν (u, w)| ∂μ) ^ 2
        ≤ (ENNReal.ofReal κ * (∫⁻ u, ENNReal.ofReal (ν (u, w) ^ 2) *
            ENNReal.ofReal (fP u w) ∂μ) ^ (1 / 2 : ℝ)) ^ 2 := pow_le_pow_left₀ bot_le hle2 2
      _ = ENNReal.ofReal (κ ^ 2) * ∫⁻ u, ENNReal.ofReal (ν (u, w) ^ 2) *
            ENNReal.ofReal (fP u w) ∂μ := by
        rw [mul_pow, ← ENNReal.ofReal_pow hκ, ← ENNReal.rpow_two, ← ENNReal.rpow_mul,
          show (1 / 2 : ℝ) * 2 = 1 by norm_num, ENNReal.rpow_one]
  have hν_fin : ∫⁻ x, ENNReal.ofReal (ν x ^ 2) ∂(marginalX P) < ⊤ := by
    rw [show (fun x ↦ ENNReal.ofReal (ν x ^ 2)) = fun x ↦ ‖ν x ^ 2‖ₑ from funext fun x ↦ by
      rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (sq_nonneg _)]]
    exact hν.integrable_sq.hasFiniteIntegral
  have hL_meas : Measurable (fun w ↦ (∫⁻ u, ENNReal.ofReal |g u * ν (u, w)| ∂μ) ^ 2) :=
    (Measurable.lintegral_prod_left' (continuous_abs.measurable.comp
      ((hg.comp measurable_fst).mul hνm)).ennreal_ofReal).pow_const 2
  have hL_lt : ∫⁻ w, (∫⁻ u, ENNReal.ofReal |g u * ν (u, w)| ∂μ) ^ 2 ∂P_W ≤
      ENNReal.ofReal (κ ^ 2) * ∫⁻ x, ENNReal.ofReal (ν x ^ 2) ∂(marginalX P) := by
    calc ∫⁻ w, (∫⁻ u, ENNReal.ofReal |g u * ν (u, w)| ∂μ) ^ 2 ∂P_W
        ≤ ∫⁻ w, ENNReal.ofReal (κ ^ 2) * ∫⁻ u, ENNReal.ofReal (ν (u, w) ^ 2) *
            ENNReal.ofReal (fP u w) ∂μ ∂P_W := lintegral_mono_ae hw_bound
      _ = ENNReal.ofReal (κ ^ 2) * ∫⁻ w, ∫⁻ u, ENNReal.ofReal (ν (u, w) ^ 2) *
            ENNReal.ofReal (fP u w) ∂μ ∂P_W := lintegral_const_mul _
          (Measurable.lintegral_prod_left' (((hνm.pow_const 2).ennreal_ofReal).mul
            hfP.measurable_ofReal))
      _ = ENNReal.ofReal (κ ^ 2) * ∫⁻ x, ENNReal.ofReal (ν x ^ 2) ∂(marginalX P) := by
          rw [(hfP.lintegral_eq (hνm.pow_const 2).ennreal_ofReal).symm]
  have hint_ae : ∀ᵐ w ∂P_W, Integrable (fun u ↦ g u * ν (u, w)) μ := by
    have hae_fin := ae_lt_top hL_meas
      (lt_of_le_of_lt hL_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hν_fin)).ne
    filter_upwards [hae_fin] with w hw
    refine ⟨(hg.mul (hνm.comp measurable_prodMk_right)).aestronglyMeasurable, ?_⟩
    change ∫⁻ u, ‖g u * ν (u, w)‖ₑ ∂μ < ⊤
    rw [show (fun u ↦ ‖g u * ν (u, w)‖ₑ) = fun u ↦ ENNReal.ofReal |g u * ν (u, w)| from
      funext fun u ↦ Real.eNorm_eq_ofReal_abs _]
    exact (ENNReal.rpow_lt_top_iff_of_pos zero_lt_two).mp
      (by simpa only [ENNReal.rpow_two] using hw)
  refine ⟨hint_ae, ?_⟩
  have hker_le : ∀ w, ENNReal.ofReal ((∫ u, g u * ν (u, w) ∂μ) ^ 2) ≤
      (∫⁻ u, ENNReal.ofReal |g u * ν (u, w)| ∂μ) ^ 2 := by
    intro w; rw [← sq_abs, ENNReal.ofReal_pow (abs_nonneg _)]
    refine pow_le_pow_left₀ bot_le ?_ 2
    by_cases hi : Integrable (fun u ↦ g u * ν (u, w)) μ
    · rw [← Real.eNorm_eq_ofReal_abs]
      exact (eNorm_integral_le_lintegral_eNorm _).trans_eq
        (lintegral_congr fun u ↦ Real.eNorm_eq_ofReal_abs _)
    · rw [integral_undef hi, abs_zero, ENNReal.ofReal_zero]; exact bot_le
  have hLHS_eq : ∫⁻ x, ENNReal.ofReal ((integralKernelOp μ g ν x) ^ 2) ∂(marginalX P) =
      ∫⁻ w, ENNReal.ofReal ((∫ u, g u * ν (u, w) ∂μ) ^ 2) ∂P_W := by
    rw [hfP.lintegral_eq ((measurable_integralKernelOp hg hνm).pow_const 2).ennreal_ofReal]
    refine lintegral_congr fun w ↦ ?_
    simp only [integralKernelOp_eq_integral]
    have hfw : Measurable (fun u ↦ ENNReal.ofReal (fP u w)) :=
      (hfP.measurable_uncurry.comp measurable_prodMk_right).ennreal_ofReal
    rw [lintegral_const_mul _ hfw, hfP.lintegral_eq_one w, mul_one]
  exact hLHS_eq ▸ (lintegral_mono hker_le).trans hL_lt

/-- **Lemma 1, part 1**: under the conditional density bound
`|(g u) / f_P(u | w)| ≤ κ_P` (with `/ 0` guarded), `integralKernelOp μ g` is an AutoDML
operator on `calP`. -/
theorem lem_int_treat_func_operator {μ : Measure 𝒰} [SigmaFinite μ] {g : 𝒰 → ℝ}
    (hg : Measurable g) {calP : Set (Measure ((𝒰 × 𝒲) × ℝ))}
    (fP : Measure ((𝒰 × 𝒲) × ℝ) → 𝒰 → 𝒲 → ℝ)
    (hprob : ∀ P ∈ calP, IsProbabilityMeasure P)
    (hfP : ∀ P ∈ calP, HasCondDensity P μ (fP P))
    (hbdd : ∀ P ∈ calP, ∃ κ > (0 : ℝ),
      (∀ᵐ q ∂(((marginalX P).map Prod.snd).prod μ), fP P q.2 q.1 = 0 → g q.2 = 0) ∧
      (∀ᵐ q ∂(((marginalX P).map Prod.snd).prod μ), |g q.2 / fP P q.2 q.1| ≤ κ)) :
    IsAutoDMLOperator calP (integralKernelOp μ g) := by
  refine IsAutoDMLOperator.of_lintegral_bound (fun _ hν ↦ measurable_integralKernelOp hg hν)
    (fun P hP ν₁ ν₂ h₁m h₁ h₂m h₂ ↦ ?_) (fun P hP a ν _ _ ↦ ?_) (fun P hP ↦ ?_)
  · have : IsProbabilityMeasure P := hprob P hP
    obtain ⟨κ, hκ, hb⟩ := hbdd P hP
    have hi₁ := (lintegral_abs_mul_le_sq (hfP P hP) hg hκ.le hb h₁m h₁).1
    have hi₂ := (lintegral_abs_mul_le_sq (hfP P hP) hg hκ.le hb h₂m h₂).1
    filter_upwards [ae_of_ae_map (μ := marginalX P) measurable_snd.aemeasurable hi₁,
      ae_of_ae_map (μ := marginalX P) measurable_snd.aemeasurable hi₂] with x hx₁ hx₂
    simp only [Pi.add_apply, integralKernelOp_eq_integral]
    rw [show (fun u ↦ g u * (ν₁ (u, x.2) + ν₂ (u, x.2))) =
      fun u ↦ g u * ν₁ (u, x.2) + g u * ν₂ (u, x.2) from funext fun u ↦ mul_add _ _ _]
    exact integral_add hx₁ hx₂
  · filter_upwards with x
    simp only [Pi.smul_apply, smul_eq_mul, integralKernelOp_eq_integral]
    rw [show (fun u ↦ g u * (a * ν (u, x.2))) = fun u ↦ a * (g u * ν (u, x.2)) from
      funext fun u ↦ by ring]
    exact integral_const_mul a _
  · have : IsProbabilityMeasure P := hprob P hP
    obtain ⟨κ, hκ, hb⟩ := hbdd P hP
    exact ⟨κ ^ 2, sq_nonneg κ, fun ν hνm hν ↦
      (lintegral_abs_mul_le_sq (hfP P hP) hg hκ.le hb hνm hν).2⟩

/-- **Lemma 1, part 2**: the Riesz representer of
`integralKernelOp μ g` under `P` equals `(u, w) ↦ g u / f_P(u | w)` $P_X$-a.e. -/
theorem lem_int_treat_func_rieszRep {μ : Measure 𝒰} [SigmaFinite μ] {g : 𝒰 → ℝ}
    (hg : Measurable g) {calP : Set (Measure ((𝒰 × 𝒲) × ℝ))}
    (fP : Measure ((𝒰 × 𝒲) × ℝ) → 𝒰 → 𝒲 → ℝ)
    [IsAutoDMLOperator calP (integralKernelOp μ g)]
    {P : Measure ((𝒰 × 𝒲) × ℝ)} (hP : P ∈ calP) [hprob : IsProbabilityMeasure P]
    (hY : MemLp Prod.snd 2 P) (hfP : HasCondDensity P μ (fP P))
    {κ : ℝ} (_hκ : 0 < κ)
    (hbdd : (∀ᵐ q ∂(((marginalX P).map Prod.snd).prod μ), fP P q.2 q.1 = 0 → g q.2 = 0) ∧
      (∀ᵐ q ∂(((marginalX P).map Prod.snd).prod μ), |g q.2 / fP P q.2 q.1| ≤ κ)) :
    rieszRep (integralKernelOp μ g) hP hprob =ᵐ[marginalX P]
      fun x : 𝒰 × 𝒲 ↦ g x.1 / fP P x.1 x.2 := by
  let P_W := (marginalX P).map Prod.snd
  have : IsFiniteMeasure P_W := Measure.isFiniteMeasure_map _ _
  let α : 𝒰 × 𝒲 → ℝ := fun x ↦ g x.1 / fP P x.1 x.2
  have hαm : Measurable α := (hg.comp measurable_fst).div hfP.measurable_uncurry
  have hα_bdd : ∀ᵐ x ∂(marginalX P), ‖α x‖ ≤ κ :=
    (hfP.ae_marginalX_of_ae_prod (p := fun u w ↦ |g u / fP P u w| ≤ κ) hbdd.2).mono fun x hx ↦ by
      rw [Real.norm_eq_abs]; exact hx
  have hα_lp : MemLp α 2 (marginalX P) := MemLp.of_bound hαm.aestronglyMeasurable κ hα_bdd
  refine (rieszRep_ae_eq_of_spec (integralKernelOp μ g) hP ⟨hprob, hY⟩ hαm hα_lp
    fun ν hνm hν ↦ ?_).symm
  have hMν_lp := (inferInstance : IsAutoDMLOperator calP (integralKernelOp μ g)).memLp_apply
    hP hνm hν
  have hLHS : ∫ p : (𝒰 × 𝒲) × ℝ, integralKernelOp μ g ν p.1 ∂P =
      ∫ x, integralKernelOp μ g ν x ∂(marginalX P) := by
    rw [marginalX_def, integral_map measurable_fst.aemeasurable
      (measurable_integralKernelOp hg hνm).aestronglyMeasurable]
  have hRHS : ∫ p : (𝒰 × 𝒲) × ℝ, α p.1 * ν p.1 ∂P = ∫ x, α x * ν x ∂(marginalX P) := by
    rw [marginalX_def]; exact (integral_map (f := fun x ↦ α x * ν x) measurable_fst.aemeasurable
      (hαm.mul hνm).aestronglyMeasurable).symm
  rw [hLHS, hRHS, hfP.integral_eq (hMν_lp.integrable one_le_two),
    hfP.integral_eq (φ := fun x ↦ α x * ν x) (hα_lp.integrable_mul hν)]
  refine integral_congr_ae ?_
  have hpw_g : ∀ᵐ w ∂P_W, ∀ᵐ u ∂μ, fP P u w * (α (u, w) * ν (u, w)) = g u * ν (u, w) := by
    filter_upwards [Measure.ae_ae_of_ae_prod hbdd.1] with w hw
    filter_upwards [hw] with u hu
    by_cases hf0 : fP P u w = 0
    · simp only [α, hf0, hu hf0, zero_mul]
    · simp only [α]; rw [← mul_assoc, mul_div_cancel₀ _ hf0]
  filter_upwards [hpw_g] with w hw
  have hL_w : ∫ u, fP P u w * integralKernelOp μ g ν (u, w) ∂μ = ∫ u, g u * ν (u, w) ∂μ := by
    rw [show (fun u ↦ fP P u w * integralKernelOp μ g ν (u, w)) =
        fun u ↦ fP P u w * ∫ u', g u' * ν (u', w) ∂μ from
      funext fun u ↦ by rw [integralKernelOp_eq_integral],
      integral_mul_const (∫ u', g u' * ν (u', w) ∂μ) (fun u ↦ fP P u w),
      (hfP.integrable_density w).2, one_mul]
  rw [hL_w]; exact integral_congr_ae (hw.mono fun _ h ↦ h.symm)

/-- **Lemma 1, part 3**: any map of the form
`h (u, w) = (u, htilde w)` with measurable `htilde : 𝒲 → 𝒲'` induces a permissible representation
for `integralKernelOp μ g`. -/
theorem lem_int_treat_func_permissible {𝒲' : Type*} [MeasurableSpace 𝒲'] {μ : Measure 𝒰}
    [SigmaFinite μ] {g : 𝒰 → ℝ} (hg : Measurable g) {htilde : 𝒲 → 𝒲'}
    (hhtilde : Measurable htilde) :
    IsPermissibleRep (integralKernelOp μ g) (fun x : 𝒰 × 𝒲 ↦ (x.1, htilde x.2))
      (integralKernelOp μ g) :=
  isPermissibleRep_iff.mpr ⟨measurable_fst.prodMk (hhtilde.comp measurable_snd),
    fun _ hη ↦ measurable_integralKernelOp hg hη, fun _ _ _ ↦ rfl⟩

end IntegralKernelOperator

section RieszAdaptedTheorem

variable {𝒰 𝒲 𝒲' : Type*} [MeasurableSpace 𝒰] [MeasurableSpace 𝒲] [MeasurableSpace 𝒲']

/-- Residual difference
$R_P = \varphi_h(Z, Y, \gamma_{h,P}, \alpha_{h,P}, \psi(P)) -
  \varphi(X, Y, \gamma_P, \alpha_P, \psi(P))$
from Theorem 2. -/
def rieszAdaptedResidual {𝒳 𝒵 : Type*} [MeasurableSpace 𝒳] [MeasurableSpace 𝒵]
    {calP : Set (Measure (𝒳 × ℝ))} (M : (𝒳 → ℝ) → (𝒳 → ℝ))
    (Mh : (𝒵 → ℝ) → (𝒵 → ℝ)) (h : 𝒳 → 𝒵) [IsAutoDMLOperator calP M]
    {P : Measure (𝒳 × ℝ)} (hP : P ∈ calP) (hprob : IsProbabilityMeasure P)
    (p : 𝒳 × ℝ) : ℝ :=
  estimatingFn Mh (gammaRep P h) (alphaRep M hP hprob h) (autoDMLFunctional M P) (h p.1, p.2) -
    estimatingFn M (regressionFn P) (rieszRep M hP hprob) (autoDMLFunctional M P) p

theorem rieszAdaptedResidual_def {𝒳 𝒵 : Type*} [MeasurableSpace 𝒳] [MeasurableSpace 𝒵]
    {calP : Set (Measure (𝒳 × ℝ))} (M : (𝒳 → ℝ) → (𝒳 → ℝ))
    (Mh : (𝒵 → ℝ) → (𝒵 → ℝ)) (h : 𝒳 → 𝒵) [IsAutoDMLOperator calP M]
    {P : Measure (𝒳 × ℝ)} (hP : P ∈ calP) (hprob : IsProbabilityMeasure P) :
    rieszAdaptedResidual M Mh h hP hprob = fun p : 𝒳 × ℝ ↦
      estimatingFn Mh (gammaRep P h) (alphaRep M hP hprob h) (autoDMLFunctional M P) (h p.1, p.2) -
        estimatingFn M (regressionFn P) (rieszRep M hP hprob) (autoDMLFunctional M P) p := by rfl

@[simp, grind =]
theorem rieszAdaptedResidual_apply {𝒳 𝒵 : Type*} [MeasurableSpace 𝒳] [MeasurableSpace 𝒵]
    {calP : Set (Measure (𝒳 × ℝ))} (M : (𝒳 → ℝ) → (𝒳 → ℝ))
    (Mh : (𝒵 → ℝ) → (𝒵 → ℝ)) (h : 𝒳 → 𝒵) [IsAutoDMLOperator calP M]
    {P : Measure (𝒳 × ℝ)} (hP : P ∈ calP) (hprob : IsProbabilityMeasure P) (p : 𝒳 × ℝ) :
    rieszAdaptedResidual M Mh h hP hprob p =
      estimatingFn Mh (gammaRep P h) (alphaRep M hP hprob h) (autoDMLFunctional M P) (h p.1, p.2) -
        estimatingFn M (regressionFn P) (rieszRep M hP hprob) (autoDMLFunctional M P) p := by rfl

private lemma memLp_mul_of_ae_bound {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {a b : Ω → ℝ} (ham : Measurable a) (hbm : Measurable b) {c : ℝ} (_ : 0 ≤ c)
    (ha : ∀ᵐ ω ∂P, |a ω| ≤ c) (hb : MemLp b 2 P) :
    MemLp (fun ω ↦ a ω * b ω) 2 P :=
  (hb.norm.const_smul c).mono' (ham.mul hbm).aestronglyMeasurable (ha.mono fun ω hω ↦ by
    simpa only [Pi.smul_apply, smul_eq_mul, Real.norm_eq_abs, abs_mul] using
      mul_le_mul_of_nonneg_right hω (abs_nonneg (b ω)))

/-- **Theorem 2**: for the integral-kernel functionals and
permissible representation $Z = (U, \tilde h(W))$ of Lemma 1, if
$\alpha_{h,P}(Z) = \alpha_P(X)$ a.s., then the estimating functions and residual $R_P$ belong to
$L^2(P)$, $\mathbb{E}_P[R_P] = 0$, and $V_{h,P} - V_P = \mathrm{Var}_P(R_P) \ge 0$. -/
theorem thm_supp_with_precision {μ : Measure 𝒰} [SigmaFinite μ] {g : 𝒰 → ℝ} (hg : Measurable g)
    {calP : Set (Measure ((𝒰 × 𝒲) × ℝ))} (fP : Measure ((𝒰 × 𝒲) × ℝ) → 𝒰 → 𝒲 → ℝ)
    [hM : IsAutoDMLOperator calP (integralKernelOp μ g)]
    {P : Measure ((𝒰 × 𝒲) × ℝ)} (hP : P ∈ calP) [hprob : IsProbabilityMeasure P]
    (hY : MemLp Prod.snd 2 P) (hfP : HasCondDensity P μ (fP P)) {κ : ℝ} (hκ : 0 < κ)
    (hbdd : (∀ᵐ q ∂(((marginalX P).map Prod.snd).prod μ), fP P q.2 q.1 = 0 → g q.2 = 0) ∧
      (∀ᵐ q ∂(((marginalX P).map Prod.snd).prod μ), |g q.2 / fP P q.2 q.1| ≤ κ))
    {htilde : 𝒲 → 𝒲'} (hhtilde : Measurable htilde)
    (hα : (fun p : (𝒰 × 𝒲) × ℝ ↦ alphaRep (integralKernelOp μ g) hP hprob
      (fun x : 𝒰 × 𝒲 ↦ (x.1, htilde x.2)) (p.1.1, htilde p.1.2)) =ᵐ[P]
        fun p ↦ rieszRep (integralKernelOp μ g) hP hprob p.1) :
    MemLp (rieszAdaptedResidual (integralKernelOp μ g) (integralKernelOp μ g)
      (fun x : 𝒰 × 𝒲 ↦ (x.1, htilde x.2)) hP hprob) 2 P ∧
    MemLp (fun p : (𝒰 × 𝒲) × ℝ ↦ estimatingFn (integralKernelOp μ g) (regressionFn P)
      (rieszRep (integralKernelOp μ g) hP hprob) (autoDMLFunctional (integralKernelOp μ g) P) p)
      2 P ∧
    MemLp (fun p : (𝒰 × 𝒲) × ℝ ↦ estimatingFn (integralKernelOp μ g)
      (gammaRep P (fun x : 𝒰 × 𝒲 ↦ (x.1, htilde x.2)))
      (alphaRep (integralKernelOp μ g) hP hprob (fun x : 𝒰 × 𝒲 ↦ (x.1, htilde x.2)))
      (repFunctional (integralKernelOp μ g) (fun x : 𝒰 × 𝒲 ↦ (x.1, htilde x.2)) P)
      ((p.1.1, htilde p.1.2), p.2)) 2 P ∧
    ∫ p : (𝒰 × 𝒲) × ℝ, rieszAdaptedResidual (integralKernelOp μ g) (integralKernelOp μ g)
      (fun x : 𝒰 × 𝒲 ↦ (x.1, htilde x.2)) hP hprob p ∂P = 0 ∧
    asymptoticVarRep (integralKernelOp μ g) (integralKernelOp μ g)
      (fun x : 𝒰 × 𝒲 ↦ (x.1, htilde x.2)) hP hprob -
        asymptoticVar (integralKernelOp μ g) hP hprob =
      Var[rieszAdaptedResidual (integralKernelOp μ g) (integralKernelOp μ g)
        (fun x : 𝒰 × 𝒲 ↦ (x.1, htilde x.2)) hP hprob; P] ∧
    0 ≤ asymptoticVarRep (integralKernelOp μ g) (integralKernelOp μ g)
      (fun x : 𝒰 × 𝒲 ↦ (x.1, htilde x.2)) hP hprob -
        asymptoticVar (integralKernelOp μ g) hP hprob := by
  let M : (𝒰 × 𝒲 → ℝ) → (𝒰 × 𝒲 → ℝ) := integralKernelOp μ g
  let Mh : (𝒰 × 𝒲' → ℝ) → (𝒰 × 𝒲' → ℝ) := integralKernelOp μ g
  let h : 𝒰 × 𝒲 → 𝒰 × 𝒲' := fun x ↦ (x.1, htilde x.2)
  have hrep : IsPermissibleRep M h Mh := lem_int_treat_func_permissible hg hhtilde
  have hh := hrep.measurable_h
  have hα' : (fun p : (𝒰 × 𝒲) × ℝ ↦ alphaRep M hP hprob h (h p.1)) =ᵐ[P]
      fun p ↦ rieszRep M hP hprob p.1 := hα
  have hψ_eq : repFunctional Mh h P = autoDMLFunctional M P :=
    prop_rep_functional_eq M Mh h hrep hP hY (Or.inr hα')
  have hα_riesz := lem_int_treat_func_rieszRep hg fP hP hY hfP hκ hbdd
  have hα_bdd_x : ∀ᵐ x ∂(marginalX P), |rieszRep M hP hprob x| ≤ κ :=
    (hα_riesz.and (hfP.ae_marginalX_of_ae_prod (p := fun u w ↦ |g u / fP P u w| ≤ κ)
      hbdd.2)).mono fun _ ⟨hx, hb⟩ ↦ by rwa [hx]
  have hα_bdd_P : ∀ᵐ p : (𝒰 × 𝒲) × ℝ ∂P, |rieszRep M hP hprob p.1| ≤ κ :=
    ae_of_ae_map measurable_fst.aemeasurable hα_bdd_x
  have hαh_bdd_P : ∀ᵐ p : (𝒰 × 𝒲) × ℝ ∂P, |alphaRep M hP hprob h (h p.1)| ≤ κ :=
    (hα'.and hα_bdd_P).mono fun _ ⟨hp, hb⟩ ↦ by dsimp only at hp; rwa [hp]
  have hγ_m := measurable_regressionFn P
  have hγ_lp := memLp_regressionFn hY
  have hMγ_m : Measurable (M (regressionFn P)) := hM.measurable_map _ hγ_m
  have hMγ_lp := memLp_comp_fst hMγ_m (hM.memLp_apply hP hγ_m hγ_lp)
  have hres_lp : MemLp (fun p : (𝒰 × 𝒲) × ℝ ↦ p.2 - regressionFn P p.1) 2 P :=
    hY.sub (memLp_comp_fst hγ_m hγ_lp)
  have hprod_lp := memLp_mul_of_ae_bound ((measurable_rieszRep M hP hprob).comp measurable_fst)
    (measurable_snd.sub (hγ_m.comp measurable_fst)) hκ.le hα_bdd_P hres_lp
  let φX : (𝒰 × 𝒲) × ℝ → ℝ :=
    estimatingFn M (regressionFn P) (rieszRep M hP hprob) (autoDMLFunctional M P)
  have hφX_eq : φX = fun p ↦ M (regressionFn P) p.1 +
      rieszRep M hP hprob p.1 * (p.2 - regressionFn P p.1) - autoDMLFunctional M P := by
    ext p; simp only [φX, estimatingFn_def]
  have hφX_lp : MemLp φX 2 P := by rw [hφX_eq]; exact (hMγ_lp.add hprod_lp).sub (memLp_const _)
  have hγh_m := measurable_gammaRep P h
  have hγh_lp := memLp_gammaRep hh hY
  have hγhc_lp : MemLp (gammaRep P h ∘ h) 2 (marginalX P) :=
    (memLp_marginalX_pushMeasure_iff hh hγh_m.aestronglyMeasurable).mp hγh_lp
  have hMhγh_lp : MemLp (fun p : (𝒰 × 𝒲) × ℝ ↦ Mh (gammaRep P h) (h p.1)) 2 P := by
    rw [show (fun p : (𝒰 × 𝒲) × ℝ ↦ Mh (gammaRep P h) (h p.1)) =
      fun p ↦ M (gammaRep P h ∘ h) p.1 from funext fun p ↦ hrep.comp_apply hγh_m p.1]
    exact memLp_comp_fst (hM.measurable_map _ (hγh_m.comp hh))
      (hM.memLp_apply hP (hγh_m.comp hh) hγhc_lp)
  have hprodh_lp := memLp_mul_of_ae_bound
    (((measurable_alphaRep M hP hprob h).comp hh).comp measurable_fst)
    (measurable_snd.sub ((hγh_m.comp hh).comp measurable_fst)) hκ.le hαh_bdd_P
    (hY.sub (memLp_comp_fst (hγh_m.comp hh) hγhc_lp))
  let φh : (𝒰 × 𝒲) × ℝ → ℝ := fun p ↦
    estimatingFn Mh (gammaRep P h) (alphaRep M hP hprob h) (repFunctional Mh h P) (h p.1, p.2)
  have hφh_eq : φh = fun p ↦ Mh (gammaRep P h) (h p.1) +
      alphaRep M hP hprob h (h p.1) * (p.2 - gammaRep P h (h p.1)) - repFunctional Mh h P := by
    ext p; simp only [φh, estimatingFn_apply]
  have hφh_lp : MemLp φh 2 P := by rw [hφh_eq]; exact (hMhγh_lp.add hprodh_lp).sub (memLp_const _)
  let RP := rieszAdaptedResidual M Mh h hP hprob
  have hRP_eq : RP = fun p ↦ φh p - φX p := by
    ext p; simp only [RP, rieszAdaptedResidual_apply, φh, φX, estimatingFn_apply, hψ_eq]
  have hR_lp : MemLp RP 2 P := by rw [hRP_eq]; exact hφh_lp.sub hφX_lp
  have hEX : ∫ p, φX p ∂P = 0 := doubleRobustness M hP hY hγ_m hγ_lp
    (measurable_rieszRep M hP hprob) (memLp_rieszRep M hP hprob)
    (Or.inl (Filter.EventuallyEq.refl _ _))
  have hEh : ∫ p, φh p ∂P = 0 := by
    have hM_push := prop_rep_functional_operator (calP := calP) M Mh h hrep
    have hDR := doubleRobustness Mh (pushMeasure_mem_pushModel hP) (memLp_snd_pushMeasure hh hY)
      hγh_m hγh_lp (measurable_alphaRep M hP hprob h) (memLp_alphaRep M hP hprob h hh)
      (Or.inl (by rw [gammaRep_def]))
    have hφh_q : AEStronglyMeasurable (estimatingFn Mh (gammaRep P h) (alphaRep M hP hprob h)
        (repFunctional Mh h P)) (pushMeasure h P) :=
      ((((hrep.measurable_map hγh_m).comp measurable_fst).add
        (((measurable_alphaRep M hP hprob h).comp measurable_fst).mul
          (measurable_snd.sub (hγh_m.comp measurable_fst)))).sub
        measurable_const).aestronglyMeasurable
    rw [← integral_pushMeasure hh hφh_q]; simpa only [gammaRep_def, repFunctional_def] using hDR
  have hER : ∫ p, RP p ∂P = 0 := by
    rw [hRP_eq, integral_sub (hφh_lp.integrable one_le_two) (hφX_lp.integrable one_le_two),
      hEh, hEX, sub_zero]
  let R₀ : 𝒰 × 𝒲 → ℝ := fun x ↦ Mh (gammaRep P h) (h x) - M (regressionFn P) x +
    rieszRep M hP hprob x * (regressionFn P x - gammaRep P h (h x))
  have hR₀_m : Measurable R₀ := (((hrep.measurable_map hγh_m).comp hh).sub hMγ_m).add
    ((measurable_rieszRep M hP hprob).mul (hγ_m.sub (hγh_m.comp hh)))
  have hR₀_lp : MemLp R₀ 2 (marginalX P) := by
    have h1 : MemLp (fun x ↦ Mh (gammaRep P h) (h x)) 2 (marginalX P) := by
      rw [show (fun x ↦ Mh (gammaRep P h) (h x)) = M (gammaRep P h ∘ h) from
        funext fun x ↦ hrep.comp_apply hγh_m x]
      exact hM.memLp_apply hP (hγh_m.comp hh) hγhc_lp
    exact ((h1.sub (hM.memLp_apply hP hγ_m hγ_lp)).add (memLp_mul_of_ae_bound
      (measurable_rieszRep M hP hprob) (hγ_m.sub (hγh_m.comp hh)) hκ.le hα_bdd_x
      (hγ_lp.sub hγhc_lp)))
  have hR_ae : RP =ᵐ[P] fun p ↦ R₀ p.1 := hα'.mono fun p hp ↦ by
    dsimp only at hp
    simp only [RP, rieszAdaptedResidual_apply, estimatingFn_def, R₀]; rw [hp]; ring
  have hcross : ∫ p, RP p * φX p ∂P = 0 := by
    have hRφ_ae : (fun p ↦ RP p * φX p) =ᵐ[P] fun p ↦ R₀ p.1 * φX p :=
      hR_ae.mono fun p hp ↦ congrArg (· * φX p) hp
    rw [integral_congr_ae hRφ_ae]
    have hR₀P_lp := memLp_comp_fst hR₀_m hR₀_lp
    have hR₀α_lp : MemLp (fun p : (𝒰 × 𝒲) × ℝ ↦ R₀ p.1 * rieszRep M hP hprob p.1) 2 P :=
      (memLp_mul_of_ae_bound ((measurable_rieszRep M hP hprob).comp measurable_fst)
        (hR₀_m.comp measurable_fst) hκ.le hα_bdd_P hR₀P_lp).ae_eq
        (Filter.Eventually.of_forall fun _ ↦ mul_comm _ _)
    have hsplit : (fun p : (𝒰 × 𝒲) × ℝ ↦ R₀ p.1 * φX p) =
        fun p ↦ (R₀ p.1 * M (regressionFn P) p.1 - R₀ p.1 * autoDMLFunctional M P) +
          (R₀ p.1 * rieszRep M hP hprob p.1) * (p.2 - regressionFn P p.1) := by
      ext p; rw [hφX_eq]; ring
    have hi1 : Integrable (fun p : (𝒰 × 𝒲) × ℝ ↦ R₀ p.1 * M (regressionFn P) p.1) P :=
      hR₀P_lp.integrable_mul hMγ_lp
    have hi2 := (hR₀P_lp.integrable one_le_two).mul_const (autoDMLFunctional M P)
    have hi3 : Integrable (fun p : (𝒰 × 𝒲) × ℝ ↦
        (R₀ p.1 * rieszRep M hP hprob p.1) * (p.2 - regressionFn P p.1)) P :=
      hR₀α_lp.integrable_mul hres_lp
    have hterm2 : ∫ p : (𝒰 × 𝒲) × ℝ, R₀ p.1 * autoDMLFunctional M P ∂P = 0 := by
      rw [integral_mul_const, ← integral_congr_ae hR_ae, hER, zero_mul]
    have hterm3 : ∫ p : (𝒰 × 𝒲) × ℝ,
        (R₀ p.1 * rieszRep M hP hprob p.1) * (p.2 - regressionFn P p.1) ∂P = 0 :=
      integral_mul_sub_regressionFn_eq_zero_of_integrable hY
        (hR₀_m.mul (measurable_rieszRep M hP hprob)) hi3
    have hterm1 : ∫ p : (𝒰 × 𝒲) × ℝ, R₀ p.1 * M (regressionFn P) p.1 ∂P = 0 := by
      have : IsFiniteMeasure ((marginalX P).map Prod.snd) := by rw [marginalX_def]; infer_instance
      have hmap : ∫ p : (𝒰 × 𝒲) × ℝ, R₀ p.1 * M (regressionFn P) p.1 ∂P =
          ∫ x, R₀ x * M (regressionFn P) x ∂(marginalX P) := by
        rw [marginalX_def]
        exact (integral_map (f := fun x ↦ R₀ x * M (regressionFn P) x)
          measurable_fst.aemeasurable (hR₀_m.mul hMγ_m).aestronglyMeasurable).symm
      rw [hmap, hfP.integral_eq (φ := fun x ↦ R₀ x * M (regressionFn P) x)
        (hR₀_lp.integrable_mul (hM.memLp_apply hP hγ_m hγ_lp))]
      have hint_γ := (lintegral_abs_mul_le_sq hfP hg hκ.le hbdd hγ_m hγ_lp).1
      have hint_γh := (lintegral_abs_mul_le_sq hfP hg hκ.le hbdd (hγh_m.comp hh) hγhc_lp).1
      have hmul_α := hfP.ae_mul_eq_of_ae_marginalX (measurable_rieszRep M hP hprob)
        ((hg.comp measurable_fst).div hfP.measurable_uncurry) hα_riesz
      refine integral_eq_zero_of_ae ?_
      filter_upwards [hint_γ, hint_γh, hmul_α, Measure.ae_ae_of_ae_prod hbdd.1] with
        w hwγ hwγh hmα hwg
      let cW : ℝ := ∫ u, g u * regressionFn P (u, w) ∂μ
      let cWh : ℝ := ∫ u, g u * (gammaRep P h ∘ h) (u, w) ∂μ
      have hint_d := hfP.integrable_density w
      have hw_zero : (fun u ↦ fP P u w * (R₀ (u, w) * M (regressionFn P) (u, w))) =ᵐ[μ]
          fun u ↦ ((cWh - cW) * fP P u w +
            (g u * regressionFn P (u, w) - g u * (gammaRep P h ∘ h) (u, w))) * cW := by
        filter_upwards [hmα, hwg] with u huα hug
        have h1 : M (regressionFn P) (u, w) = cW := by
          simp only [M, integralKernelOp_eq_integral, cW]
        have h2 : Mh (gammaRep P h) (h (u, w)) = cWh := by
          rw [hrep.comp_apply hγh_m (u, w)]; simp only [M, integralKernelOp_eq_integral, cWh]
        have h3 : fP P u w * rieszRep M hP hprob (u, w) = g u := by
          rw [huα]; by_cases hf0 : fP P u w = 0
          · simp only [hf0, hug hf0, zero_mul]
          · exact mul_div_cancel₀ _ hf0
        simp only [R₀] at *; rw [h1, h2]
        rw [show gammaRep P h (h (u, w)) = (gammaRep P h ∘ h) (u, w) from rfl]
        calc fP P u w * ((cWh - cW + rieszRep M hP hprob (u, w) *
                (regressionFn P (u, w) - (gammaRep P h ∘ h) (u, w))) * cW)
            = (fP P u w * (cWh - cW) + (fP P u w * rieszRep M hP hprob (u, w)) *
                (regressionFn P (u, w) - (gammaRep P h ∘ h) (u, w))) * cW := by ring
          _ = ((cWh - cW) * fP P u w + (g u * regressionFn P (u, w) -
                g u * (gammaRep P h ∘ h) (u, w))) * cW := by rw [h3]; ring
      have ha_add := integral_add (hint_d.1.const_mul (cWh - cW)) (hwγ.sub hwγh)
      have ha_sub := integral_sub hwγ hwγh
      dsimp only [Pi.add_apply, Pi.sub_apply] at ha_add ha_sub
      rw [integral_congr_ae hw_zero, integral_mul_const, ha_add, integral_const_mul, hint_d.2,
        ha_sub]
      change ((cWh - cW) * 1 + (cW - cWh)) * cW = 0; ring
    have ha1 := integral_add (hi1.sub hi2) hi3
    have ha2 := integral_sub hi1 hi2
    dsimp only [Pi.add_apply, Pi.sub_apply] at ha1 ha2
    rw [hsplit, ha1, ha2, hterm1, hterm2, hterm3, sub_zero, zero_add]
  have hvar_eq : Var[RP; P] = ∫ p, RP p ^ 2 ∂P := by
    rw [variance_eq_integral hR_lp.aemeasurable, hER]; simp only [sub_zero]
  have hdiff_eq : asymptoticVarRep M Mh h hP hprob - asymptoticVar M hP hprob = Var[RP; P] := by
    rw [asymptoticVarRep_def, asymptoticVar_def, hvar_eq]
    have hrew : (fun p : (𝒰 × 𝒲) × ℝ ↦ φh p ^ 2 - φX p ^ 2) =
        fun p ↦ RP p ^ 2 + 2 * (RP p * φX p) := by ext p; rw [hRP_eq]; ring
    have ha := integral_add hR_lp.integrable_sq ((hR_lp.integrable_mul hφX_lp).const_mul 2)
    dsimp only [Pi.mul_apply] at ha
    rw [← integral_sub hφh_lp.integrable_sq hφX_lp.integrable_sq]
    change ∫ p, φh p ^ 2 - φX p ^ 2 ∂P = ∫ p, RP p ^ 2 ∂P
    rw [hrew, ha, integral_const_mul, hcross, mul_zero, add_zero]
  refine ⟨hR_lp, hφX_lp, hφh_lp, hER, hdiff_eq, ?_⟩
  rw [hdiff_eq]; exact variance_nonneg _ _

end RieszAdaptedTheorem

end Papers.arxiv_2607_03351
