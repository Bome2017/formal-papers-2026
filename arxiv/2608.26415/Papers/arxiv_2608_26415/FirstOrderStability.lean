module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Razvan C. Fetecau, Hansol Park, "Stability
   of equilibria of an aggregation-diffusion energy on sphere", arXiv:2608.26415v1,
   https://arxiv.org/abs/2608.26415v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_26415.AxialProfiles

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Connected.Basic

/-!
# First-Order Stability of Equilibria (`S^d`)

First-order variational instability of disconnected-support and sub-maximal-support equilibria,
first-order directional stability of canonical equilibria outside the support, and concrete
non-vacuity witnesses for Section 4 on `S^2 ⊆ ℝ^3`, under standard Lean axioms.

## Main declarations

* **Variational calculus helpers**: `integrable_of_continuous_sphere`, `integrable_continuous_mul`,
  `energy_add_mul_sub`.
* **General equilibria and Section 4 instability criteria**: `IsGeneralEquilibrium`,
  `isGeneralEquilibrium_def`, `isGeneralEquilibrium_iff`,
  `IsGeneralEquilibrium.isFiniteEnergyDensity`, `IsGeneralEquilibrium.isProbDensity`,
  `IsGeneralEquilibrium.firstVarExpr_eq_of_mem_connectedComponentIn`,
  `IsCanonicalEquilibrium.isGeneralEquilibrium`, `unstable_of_firstVarExpr_ne_on_tsupport`,
  `lemma_constant_lambda`, `tsupport_subset_nonneg_sublevel`, `lemma_support_condition`.
* **First-order stability outside the support**: `firstVarExpr_integral_eq_setIntegral_compl`,
  `firstVarExpr_integral_eq_zero_of_ae_compl`, `prop_firstOrder_stability`,
  `prop_firstOrder_stability_of_continuous`.
* **Non-vacuity witnesses (`UnitSphere 2`)**: `lemma_constant_lambda_nonvacuity_witness`,
  `lemma_support_condition_nonvacuity_witness`.

## Source correspondence

* `main.tex` (`arXiv:2608.26415v1`), Section 4: `\label{eqn:FV}`, Lemma 4.1, Lemma 4.2,
  Proposition 4.1.

## Formalization Notes

None in Section 4 (`lem:constant-lambda`, `lem:supportcondi`, `prop:fo-stab`).
-/

@[expose] public section
noncomputable section

namespace Papers.arxiv_2608_26415

open MeasureTheory ProbabilityTheory Metric Set Filter
open scoped ENNReal NNReal Topology RealInnerProductSpace

/-! ### 1. Variational Calculus and Perturbed Energy Helpers -/

/-- Continuous real-valued functions on `UnitSphere d` are integrable against `sphereMeasure d`. -/
theorem integrable_of_continuous_sphere {d : ℕ} {f : UnitSphere d → ℝ}
    (hf : Continuous f) : Integrable f (sphereMeasure d) :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

/-- Product of a continuous function and an integrable function on `UnitSphere d` is integrable. -/
theorem integrable_continuous_mul {d : ℕ} {f g : UnitSphere d → ℝ}
    (hf : Continuous f) (hg : Integrable g (sphereMeasure d)) :
    Integrable (fun x ↦ f x * g x) (sphereMeasure d) := by
  have : Nonempty (UnitSphere d) := ⟨northPole d⟩
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hf.continuousOn
  refine (hg.norm.const_mul (max C 0)).mono' (hf.aestronglyMeasurable.mul hg.aestronglyMeasurable)
    (ae_of_all _ fun x ↦ ?_)
  change ‖f x * g x‖ ≤ max C 0 * ‖g x‖; rw [norm_mul]
  exact mul_le_mul_of_nonneg_right ((hC x (mem_univ x)).trans (le_max_left C 0)) (norm_nonneg _)

private theorem support_nonempty_of_isProbDensity {d : ℕ} {ρ : UnitSphere d → ℝ}
    (hρ : IsProbDensity d ρ) : (Function.support ρ).Nonempty := by
  by_contra hemp; rw [not_nonempty_iff_eq_empty, Function.support_eq_empty_iff] at hemp
  linarith [hρ.integral_eq_one, show ∫ x, ρ x ∂sphereMeasure d = 0 by simp [hemp]]

/-- Exact finite-difference energy identity `E[ρ + ε ψ] - E[ρ]` along an admissible finite-energy
perturbation `ψ` on `[0, ε₀]`. -/
theorem energy_add_mul_sub {d : ℕ} {m κ ε₀ ε : ℝ} {ρ ψ : UnitSphere d → ℝ}
    (hρ : IsFiniteEnergyDensity d m ρ) (hψ : IsFiniteEnergyPerturbation d m ρ ε₀ ψ)
    (hε : ε ∈ Icc 0 ε₀) :
    energy d m κ (fun x ↦ ρ x + ε * ψ x) - energy d m κ ρ =
      (1 / (m - 1)) * (∫ x, ((ρ x + ε * ψ x) ^ m - ρ x ^ m) ∂sphereMeasure d) -
        ε * (κ * ⟪centerOfMass d ρ, firstMoment d ψ⟫) -
        (κ / 2) * ε ^ 2 * ‖firstMoment d ψ‖ ^ 2 := by
  have hprob_ε := hψ.isAdmissiblePerturbation.isProbDensity_add_mul hρ.isProbDensity hε
  have hint_sub := integral_sub (hψ.integrable_rpow hε) hρ.integrable_rpow
  have hcm : centerOfMass d (fun x ↦ ρ x + ε * ψ x) = centerOfMass d ρ + ε • firstMoment d ψ := by
    rw [centerOfMass_def, centerOfMass_def, firstMoment_add hρ.isProbDensity.integrable
      (hψ.isAdmissiblePerturbation.integrable.const_mul ε), firstMoment_smul]
  have hsq : ‖centerOfMass d (fun x ↦ ρ x + ε * ψ x)‖ ^ 2 = ‖centerOfMass d ρ‖ ^ 2 +
      2 * ε * ⟪centerOfMass d ρ, firstMoment d ψ⟫ + ε ^ 2 * ‖firstMoment d ψ‖ ^ 2 := by
    rw [hcm, norm_add_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow,
      sq_abs]; ring
  rw [energy_eq_entropy_sub_centerOfMass_sq m κ hprob_ε,
    energy_eq_entropy_sub_centerOfMass_sq m κ hρ.isProbDensity, hint_sub, hsq]; ring

private theorem firstVar_mul_self_setIntegral {d : ℕ} {m κ lam : ℝ} (hm : 1 < m)
    {ρ : UnitSphere d → ℝ} (hfe : IsFiniteEnergyDensity d m ρ) {C : Set (UnitSphere d)}
    (hCm : MeasurableSet C) (hCfv : ∀ x ∈ C, x ∈ tsupport ρ → firstVarExpr d m κ ρ x = lam) :
    (m / (m - 1)) * (∫ x in C, ρ x ^ m ∂sphereMeasure d) -
      (∫ x in C, ρ x * (κ * ⟪centerOfMass d ρ, (x : AmbientSpace d)⟫) ∂sphereMeasure d) =
      lam * ∫ x in C, ρ x ∂sphereMeasure d := by
  have hint_in : Integrable (fun x : UnitSphere d ↦ ρ x * (κ * ⟪centerOfMass d ρ, x.1⟫))
      (sphereMeasure d) := by
    simpa [mul_comm] using integrable_continuous_mul
      (continuous_const.mul (continuous_const.inner continuous_subtype_val))
      hfe.isProbDensity.integrable
  rw [← integral_const_mul, ← integral_const_mul,
    ← integral_sub (hfe.integrable_rpow.const_mul _).integrableOn hint_in.integrableOn]
  refine setIntegral_congr_fun hCm fun x hx ↦ ?_
  by_cases hts : x ∈ tsupport ρ
  · have hfv := hCfv x hx hts; rw [firstVarExpr_def] at hfv
    have hrpow : ρ x ^ (m - 1) * ρ x = ρ x ^ m := by
      rcases eq_or_lt_of_le (hfe.isProbDensity.nonneg x) with h0 | hpos
      · rw [← h0, mul_zero, Real.zero_rpow (by linarith)]
      · rw [← Real.rpow_add_one hpos.ne', sub_add_cancel]
    calc (m / (m - 1)) * ρ x ^ m - ρ x * (κ * ⟪centerOfMass d ρ, (x : AmbientSpace d)⟫)
        = ((m / (m - 1)) * ρ x ^ (m - 1) - κ * ⟪centerOfMass d ρ, x.1⟫) * ρ x := by
          rw [sub_mul, mul_assoc, hrpow, mul_comm (ρ x)]
      _ = lam * ρ x := by rw [hfv]
  · simp [Function.notMem_support.mp fun hs ↦ hts (subset_tsupport ρ hs),
      Real.zero_rpow (by linarith : m ≠ 0)]

private theorem exists_Ioc_lt_zero_of_hasDerivAt_neg {g : ℝ → ℝ} {L ε₀ : ℝ}
    (hg0 : g 0 = 0) (hd : HasDerivAt g L 0) (hL : L < 0) (hε₀ : 0 < ε₀) :
    ∃ δ ∈ Ioc 0 ε₀, ∀ ε ∈ Ioo 0 δ, g ε < 0 := by
  have hslope : Tendsto (fun ε ↦ ε⁻¹ * g ε) (𝓝[>] 0) (𝓝 L) := by
    simpa [hg0, smul_eq_mul] using hd.tendsto_slope_zero_right
  obtain ⟨r, hr_pos, hr⟩ := Metric.eventually_nhds_iff.mp
    (eventually_nhdsWithin_iff.mp (hslope.eventually (gt_mem_nhds hL)))
  refine ⟨min r ε₀, ⟨lt_min hr_pos hε₀, min_le_right _ _⟩, fun ε hε ↦ ?_⟩
  have hdist : dist ε 0 < r := by
    rw [Real.dist_0_eq_abs, abs_of_pos hε.1]; exact hε.2.trans_le (min_le_left _ _)
  have hpos := mul_lt_mul_of_pos_left (hr hdist hε.1) hε.1
  rwa [← mul_assoc, mul_inv_cancel₀ hε.1.ne', one_mul, mul_zero] at hpos

private theorem continuous_firstVarExpr {d : ℕ} {m : ℝ} (κ : ℝ) (hm : 1 < m)
    {ρ : UnitSphere d → ℝ} (hcont : Continuous ρ) : Continuous (firstVarExpr d m κ ρ) := by
  rw [funext (firstVarExpr_def d m κ ρ)]
  exact (continuous_const.mul (hcont.rpow_const fun _ ↦ Or.inr (sub_pos.mpr hm).le)).sub
    (continuous_const.mul (continuous_const.inner continuous_subtype_val))

private theorem hasDerivAt_one_add_mul_rpow_sub_one {m c : ℝ} (hm : 1 ≤ m) :
    HasDerivAt (fun ε : ℝ ↦ (1 + ε * c) ^ m - 1) (m * c) 0 :=
  (((((hasDerivAt_id (0 : ℝ)).mul_const c).const_add 1).rpow_const
    (p := m) (Or.inr hm)).sub_const 1).congr_deriv (by simp; ring)

private theorem hasDerivAt_mul_sq_zero (a b : ℝ) :
    HasDerivAt (fun ε : ℝ ↦ a * ε ^ 2 * b) 0 0 :=
  (((hasDerivAt_pow 2 (0 : ℝ)).const_mul a).mul_const b).congr_deriv (by simp)

private theorem not_ae_zero_of_setIntegral_ne_zero {d : ℕ} {ψ : UnitSphere d → ℝ}
    {S : Set (UnitSphere d)} (hSm : MeasurableSet S)
    (hne : ∫ x in S, ψ x ∂sphereMeasure d ≠ 0) : ¬ (ψ =ᵐ[sphereMeasure d] 0) := fun hae ↦
  hne ((setIntegral_congr_ae hSm (hae.mono fun _ hx _ ↦ hx)).trans (by simp))

private theorem rpow_sub_ge_deriv_mul {m r s : ℝ} (hm : 1 < m) (hr : 0 ≤ r) (hs : 0 ≤ s) :
    (m / (m - 1)) * r ^ (m - 1) * (s - r) ≤ (1 / (m - 1)) * (s ^ m - r ^ m) := by
  have hm1 : 0 < m - 1 := sub_pos.mpr hm; have hm0 : 0 < m / (m - 1) := div_pos (by linarith) hm1
  let f : ℝ → ℝ := fun t ↦ (1 / (m - 1)) * (t ^ m - r ^ m) - (m / (m - 1)) * r ^ (m - 1) * (t - r)
  let f' : ℝ → ℝ := fun t ↦ (m / (m - 1)) * (t ^ (m - 1) - r ^ (m - 1))
  have hdf : ∀ t : ℝ, HasDerivAt f (f' t) t := fun t ↦
    ((((Real.hasDerivAt_rpow_const (x := t) (p := m) (Or.inr hm.le)).sub_const
      (r ^ m)).const_mul (1 / (m - 1))).sub (((hasDerivAt_id t).sub_const r).const_mul
      ((m / (m - 1)) * r ^ (m - 1)))).congr_deriv (by simp only [f']; ring)
  suffices 0 ≤ f s by simp only [f] at this; linarith
  have hfr : f r = 0 := by simp [f]
  rcases le_total r s with hrs | hsr
  · simpa [hfr] using monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc r s)
      (fun t _ ↦ (hdf t).continuousAt.continuousWithinAt) (fun t _ ↦ (hdf t).hasDerivWithinAt)
      (fun t ht ↦ mul_nonneg hm0.le (sub_nonneg.mpr
        (Real.rpow_le_rpow hr (interior_subset ht).1 hm1.le))) ⟨le_rfl, hrs⟩ ⟨hrs, le_rfl⟩ hrs
  · have hle : (-f) s ≤ (-f) r := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc s r)
      (fun t _ ↦ (hdf t).neg.continuousAt.continuousWithinAt)
      (fun t _ ↦ (hdf t).neg.hasDerivWithinAt)
      (fun t ht ↦ neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos hm0.le (sub_nonpos.mpr
        (Real.rpow_le_rpow (hs.trans (interior_subset ht).1) (interior_subset ht).2 hm1.le))))
      ⟨le_rfl, hsr⟩ ⟨hsr, le_rfl⟩ hsr
    change -f s ≤ -f r at hle; linarith

/-! ### 2. General Equilibria and Instability for Distinct Component Multipliers -/

/-- General Euler–Lagrange equilibrium density on `UnitSphere d`: finite-energy probability
density whose first-variation expression is constant on each connected component of
`tsupport ρ`. -/
def IsGeneralEquilibrium (d : ℕ) (m κ : ℝ) (ρ : UnitSphere d → ℝ) : Prop :=
  IsFiniteEnergyDensity d m ρ ∧
    ∀ x ∈ tsupport ρ, ∀ y ∈ connectedComponentIn (tsupport ρ) x,
      firstVarExpr d m κ ρ y = firstVarExpr d m κ ρ x

/-- Definitional unfolding of `IsGeneralEquilibrium`. -/
theorem isGeneralEquilibrium_def (d : ℕ) (m κ : ℝ) (ρ : UnitSphere d → ℝ) :
    IsGeneralEquilibrium d m κ ρ = (IsFiniteEnergyDensity d m ρ ∧
      ∀ x ∈ tsupport ρ, ∀ y ∈ connectedComponentIn (tsupport ρ) x,
        firstVarExpr d m κ ρ y = firstVarExpr d m κ ρ x) := (rfl)

/-- Equivalence characterization of `IsGeneralEquilibrium`. -/
@[simp, grind =] theorem isGeneralEquilibrium_iff {d : ℕ} {m κ : ℝ} {ρ : UnitSphere d → ℝ} :
    IsGeneralEquilibrium d m κ ρ ↔ IsFiniteEnergyDensity d m ρ ∧
      ∀ x ∈ tsupport ρ, ∀ y ∈ connectedComponentIn (tsupport ρ) x,
        firstVarExpr d m κ ρ y = firstVarExpr d m κ ρ x := Iff.rfl

/-- Finite-energy projection for `IsGeneralEquilibrium`. -/
theorem IsGeneralEquilibrium.isFiniteEnergyDensity {d : ℕ} {m κ : ℝ} {ρ : UnitSphere d → ℝ}
    (h : IsGeneralEquilibrium d m κ ρ) : IsFiniteEnergyDensity d m ρ := h.1

/-- Probability-density projection for `IsGeneralEquilibrium`. -/
theorem IsGeneralEquilibrium.isProbDensity {d : ℕ} {m κ : ℝ} {ρ : UnitSphere d → ℝ}
    (h : IsGeneralEquilibrium d m κ ρ) : IsProbDensity d ρ := h.1.isProbDensity

/-- Constancy of `firstVarExpr` on connected components of `tsupport ρ` for an equilibrium. -/
theorem IsGeneralEquilibrium.firstVarExpr_eq_of_mem_connectedComponentIn {d : ℕ} {m κ : ℝ}
    {ρ : UnitSphere d → ℝ} (h : IsGeneralEquilibrium d m κ ρ) {x y : UnitSphere d}
    (hx : x ∈ tsupport ρ) (hy : y ∈ connectedComponentIn (tsupport ρ) x) :
    firstVarExpr d m κ ρ y = firstVarExpr d m κ ρ x := h.2 x hx y hy

/-- Every canonical equilibrium (`0 ≤ m`) is a general equilibrium. -/
theorem IsCanonicalEquilibrium.isGeneralEquilibrium {d : ℕ} {m κ lam : ℝ} (hm : 0 ≤ m)
    {ρ : UnitSphere d → ℝ} (h : IsCanonicalEquilibrium d m κ ρ lam) :
    IsGeneralEquilibrium d m κ ρ :=
  ⟨h.isFiniteEnergyDensity hm, fun _ hx _ hy ↦
    (h.firstVarExpr_eq (connectedComponentIn_subset _ _ hy)).trans (h.firstVarExpr_eq hx).symm⟩

private theorem isClosed_connectedComponentIn_of_isClosed {α : Type*} [TopologicalSpace α]
    {F : Set α} (hF : IsClosed F) (x : α) : IsClosed (connectedComponentIn F x) := by
  by_cases hx : x ∈ F
  · exact closure_subset_iff_isClosed.mp
      (isPreconnected_connectedComponentIn.closure.subset_connectedComponentIn
        (subset_closure (mem_connectedComponentIn hx))
        (closure_minimal (connectedComponentIn_subset F x) hF))
  · rw [connectedComponentIn_eq_empty hx]; exact isClosed_empty

private theorem unstable_of_ordered_component_ne {d : ℕ} {m κ : ℝ} (hm : 1 < m)
    {ρ : UnitSphere d → ℝ} (hρ : IsGeneralEquilibrium d m κ ρ)
    {y₁ y₂ : UnitSphere d} (hy₁ : y₁ ∈ tsupport ρ) (hy₂ : y₂ ∈ tsupport ρ)
    (hM₁ : 0 < ∫ x in connectedComponentIn (tsupport ρ) y₁, ρ x ∂sphereMeasure d)
    (hM₂ : 0 < ∫ x in connectedComponentIn (tsupport ρ) y₂, ρ x ∂sphereMeasure d)
    (hlt : firstVarExpr d m κ ρ y₁ < firstVarExpr d m κ ρ y₂) : IsUnstable d m κ ρ := by
  have hfe : IsFiniteEnergyDensity d m ρ := hρ.isFiniteEnergyDensity
  let C₁ := connectedComponentIn (tsupport ρ) y₁
  let C₂ := connectedComponentIn (tsupport ρ) y₂
  let lam₁ := firstVarExpr d m κ ρ y₁
  let lam₂ := firstVarExpr d m κ ρ y₂
  have hC₁_fv : ∀ x ∈ C₁, firstVarExpr d m κ ρ x = lam₁ :=
    fun x hx ↦ hρ.firstVarExpr_eq_of_mem_connectedComponentIn hy₁ hx
  have hC₂_fv : ∀ x ∈ C₂, firstVarExpr d m κ ρ x = lam₂ :=
    fun x hx ↦ hρ.firstVarExpr_eq_of_mem_connectedComponentIn hy₂ hx
  have hdisj : Disjoint C₁ C₂ :=
    disjoint_left.mpr fun x hx1 hx2 ↦ hlt.ne ((hC₁_fv x hx1).symm.trans (hC₂_fv x hx2))
  have hC₁_m : MeasurableSet C₁ :=
    (isClosed_connectedComponentIn_of_isClosed (isClosed_tsupport ρ) y₁).measurableSet
  have hC₂_m : MeasurableSet C₂ :=
    (isClosed_connectedComponentIn_of_isClosed (isClosed_tsupport ρ) y₂).measurableSet
  let M₁ : ℝ := ∫ x in C₁, ρ x ∂sphereMeasure d
  let M₂ : ℝ := ∫ x in C₂, ρ x ∂sphereMeasure d
  let ε₀ : ℝ := min M₁ M₂ / 2
  have hε₀ : 0 < ε₀ := half_pos (lt_min hM₁ hM₂)
  let ψ : UnitSphere d → ℝ := fun x ↦ M₁⁻¹ * C₁.indicator ρ x - M₂⁻¹ * C₂.indicator ρ x
  have hint_ψ : Integrable ψ (sphereMeasure d) :=
    ((hρ.isProbDensity.integrable.indicator hC₁_m).const_mul M₁⁻¹).sub
      ((hρ.isProbDensity.integrable.indicator hC₂_m).const_mul M₂⁻¹)
  have hψ_adm : IsAdmissiblePerturbation d ρ ε₀ ψ := by
    refine ⟨hε₀, hint_ψ, not_ae_zero_of_setIntegral_ne_zero hC₁_m ?_, ?_,
      fun x _ ↦ ?_, fun x hx ↦ ?_⟩
    · rw [setIntegral_congr_fun hC₁_m (g := fun x ↦ M₁⁻¹ * ρ x) fun x hx ↦ by
          simp [ψ, hx, disjoint_left.mp hdisj hx],
        integral_const_mul, inv_mul_cancel₀ hM₁.ne']; exact one_ne_zero
    · change ∫ x, (M₁⁻¹ * C₁.indicator ρ x - M₂⁻¹ * C₂.indicator ρ x) ∂sphereMeasure d = 0
      rw [integral_sub ((hρ.isProbDensity.integrable.indicator hC₁_m).const_mul M₁⁻¹)
          ((hρ.isProbDensity.integrable.indicator hC₂_m).const_mul M₂⁻¹),
        integral_const_mul, integral_const_mul, integral_indicator hC₁_m,
        integral_indicator hC₂_m, inv_mul_cancel₀ hM₁.ne', inv_mul_cancel₀ hM₂.ne', sub_self]
    · have hinv : M₂⁻¹ ≤ 1 / ε₀ := one_div ε₀ ▸
        inv_anti₀ hε₀ ((half_lt_self (lt_min hM₁ hM₂)).le.trans (min_le_right M₁ M₂))
      have h1 := mul_nonneg (inv_nonneg.mpr hM₁.le)
        (indicator_nonneg (s := C₁) (fun z _ ↦ hρ.isProbDensity.nonneg z) x)
      have h3 := (mul_le_mul_of_nonneg_left (indicator_le_self' (s := C₂)
        (fun z _ ↦ hρ.isProbDensity.nonneg z) x) (inv_nonneg.mpr hM₂.le)).trans
        (mul_le_mul_of_nonneg_right hinv (hρ.isProbDensity.nonneg x))
      change -((1 / ε₀) * ρ x) ≤ M₁⁻¹ * C₁.indicator ρ x - M₂⁻¹ * C₂.indicator ρ x; linarith
    · simp [ψ, indicator_apply_eq_zero.mpr fun _ ↦
        Function.notMem_support.mp fun hs ↦ hx (subset_tsupport ρ hs)]
  have hψ_fe : IsFiniteEnergyPerturbation d m ρ ε₀ ψ :=
    hψ_adm.isFiniteEnergyPerturbation_of_le_mul_self (by linarith) hfe ⟨M₁⁻¹, fun x ↦ by
      have h1 := mul_le_mul_of_nonneg_left (indicator_le_self' (s := C₁)
        (fun z _ ↦ hρ.isProbDensity.nonneg z) x) (inv_nonneg.mpr hM₁.le)
      have h2 := mul_nonneg (inv_nonneg.mpr hM₂.le)
        (indicator_nonneg (s := C₂) (fun z _ ↦ hρ.isProbDensity.nonneg z) x)
      change M₁⁻¹ * C₁.indicator ρ x - M₂⁻¹ * C₂.indicator ρ x ≤ M₁⁻¹ * ρ x; linarith⟩
  let E₁ := ∫ x in C₁, ρ x ^ m ∂sphereMeasure d
  let E₂ := ∫ x in C₂, ρ x ^ m ∂sphereMeasure d
  let g : ℝ → ℝ := fun ε ↦
    (1 / (m - 1)) * (((1 + ε * M₁⁻¹) ^ m - 1) * E₁ + ((1 - ε * M₂⁻¹) ^ m - 1) * E₂) -
      ε * (κ * ⟪centerOfMass d ρ, firstMoment d ψ⟫) - (κ / 2) * ε ^ 2 * ‖firstMoment d ψ‖ ^ 2
  have hg_eq : ∀ ε ∈ Icc 0 ε₀, energy d m κ (fun x ↦ ρ x + ε * ψ x) - energy d m κ ρ = g ε := by
    intro ε hε; rw [energy_add_mul_sub hfe hψ_fe hε]
    have hpt : (fun x ↦ (ρ x + ε * ψ x) ^ m - ρ x ^ m) = fun x ↦
        ((1 + ε * M₁⁻¹) ^ m - 1) * C₁.indicator (fun z ↦ ρ z ^ m) x +
          ((1 - ε * M₂⁻¹) ^ m - 1) * C₂.indicator (fun z ↦ ρ z ^ m) x := by
      ext x; by_cases hx1 : x ∈ C₁
      · have hx2 : x ∉ C₂ := disjoint_left.mp hdisj hx1
        rw [show ρ x + ε * ψ x = (1 + ε * M₁⁻¹) * ρ x by simp [ψ, hx1, hx2]; ring,
          Real.mul_rpow (add_nonneg zero_le_one (mul_nonneg hε.1 (inv_nonneg.mpr hM₁.le)))
            (hρ.isProbDensity.nonneg x), indicator_of_mem hx1, indicator_of_notMem hx2]; ring
      · by_cases hx2 : x ∈ C₂
        · have hmul : ε * M₂⁻¹ ≤ (M₂ / 2) * M₂⁻¹ := mul_le_mul_of_nonneg_right
            (hε.2.trans (div_le_div_of_nonneg_right (min_le_right M₁ M₂) zero_le_two))
            (inv_nonneg.mpr hM₂.le)
          rw [show (M₂ / 2) * M₂⁻¹ = 1 / 2 by
            rw [div_eq_mul_inv, mul_right_comm, mul_inv_cancel₀ hM₂.ne', one_mul, one_div]] at hmul
          rw [show ρ x + ε * ψ x = (1 - ε * M₂⁻¹) * ρ x by simp [ψ, hx1, hx2]; ring,
            Real.mul_rpow (by linarith) (hρ.isProbDensity.nonneg x), indicator_of_notMem hx1,
            indicator_of_mem hx2]; ring
        · simp [ψ, hx1, hx2]
    rw [hpt, integral_add ((hfe.integrable_rpow.indicator hC₁_m).const_mul _)
        ((hfe.integrable_rpow.indicator hC₂_m).const_mul _),
      integral_const_mul, integral_const_mul, integral_indicator hC₁_m, integral_indicator hC₂_m]
  have hL_eq : (m / (m - 1)) * M₁⁻¹ * E₁ - (m / (m - 1)) * M₂⁻¹ * E₂ -
      κ * ⟪centerOfMass d ρ, firstMoment d ψ⟫ = lam₁ - lam₂ := by
    have hc : Continuous (fun x : UnitSphere d ↦ κ * ⟪centerOfMass d ρ, x.1⟫) :=
      continuous_const.mul (continuous_const.inner continuous_subtype_val)
    have hintC {C : Set (UnitSphere d)} (hCm : MeasurableSet C) :
        Integrable (fun x : UnitSphere d ↦ C.indicator ρ x * (κ * ⟪centerOfMass d ρ, x.1⟫))
          (sphereMeasure d) := by
      simpa [mul_comm] using
        integrable_continuous_mul hc (hρ.isProbDensity.integrable.indicator hCm)
    have hindC (C : Set (UnitSphere d)) :
        (fun x : UnitSphere d ↦ C.indicator ρ x * (κ * ⟪centerOfMass d ρ, x.1⟫)) =
          C.indicator (fun x ↦ ρ x * (κ * ⟪centerOfMass d ρ, x.1⟫)) := by
      ext x; by_cases hx : x ∈ C <;> simp [hx]
    rw [inner_firstMoment_left (centerOfMass d ρ) hint_ψ, ← integral_const_mul κ,
      show (fun x : UnitSphere d ↦ κ * (ψ x * ⟪centerOfMass d ρ, x.1⟫)) = fun x ↦
        M₁⁻¹ * (C₁.indicator ρ x * (κ * ⟪centerOfMass d ρ, x.1⟫)) -
          M₂⁻¹ * (C₂.indicator ρ x * (κ * ⟪centerOfMass d ρ, x.1⟫)) by ext x; simp only [ψ]; ring,
      integral_sub ((hintC hC₁_m).const_mul M₁⁻¹) ((hintC hC₂_m).const_mul M₂⁻¹),
      integral_const_mul, integral_const_mul, hindC C₁, hindC C₂, integral_indicator hC₁_m,
      integral_indicator hC₂_m]
    have hcomp {C : Set (UnitSphere d)} {lam : ℝ} (hCm : MeasurableSet C)
        (hCfv : ∀ x ∈ C, firstVarExpr d m κ ρ x = lam)
        (hM : 0 < ∫ x in C, ρ x ∂sphereMeasure d) :
        (∫ x in C, ρ x ∂sphereMeasure d)⁻¹ *
          ((m / (m - 1)) * (∫ x in C, ρ x ^ m ∂sphereMeasure d) -
            ∫ x in C, ρ x * (κ * ⟪centerOfMass d ρ, x.1⟫) ∂sphereMeasure d) = lam := by
      rw [firstVar_mul_self_setIntegral hm hfe hCm fun x hx _ ↦ hCfv x hx, mul_comm lam,
        ← mul_assoc, inv_mul_cancel₀ hM.ne', one_mul]
    have h1 := hcomp hC₁_m hC₁_fv hM₁; have h2 := hcomp hC₂_m hC₂_fv hM₂
    dsimp only [M₁, M₂, E₁, E₂] at h1 h2 ⊢; linarith
  have hdg : HasDerivAt g (lam₁ - lam₂) 0 := by
    have hd2 : HasDerivAt (fun ε : ℝ ↦ (1 - ε * M₂⁻¹) ^ m - 1) (m * -M₂⁻¹) 0 :=
      (hasDerivAt_one_add_mul_rpow_sub_one (c := -M₂⁻¹) hm.le).congr_of_eventuallyEq
        (Eventually.of_forall fun ε ↦ by dsimp only; rw [mul_neg, ← sub_eq_add_neg])
    exact ((((((hasDerivAt_one_add_mul_rpow_sub_one hm.le).mul_const E₁).add
      (hd2.mul_const E₂)).const_mul (1 / (m - 1))).sub
      ((hasDerivAt_id (0 : ℝ)).mul_const (κ * ⟪centerOfMass d ρ, firstMoment d ψ⟫))).sub
      (hasDerivAt_mul_sq_zero (κ / 2) (‖firstMoment d ψ‖ ^ 2))).congr_deriv
      (by rw [← hL_eq]; ring)
  obtain ⟨δ, hδ, hneg⟩ :=
    exists_Ioc_lt_zero_of_hasDerivAt_neg (by simp [g]) hdg (sub_neg.mpr hlt) hε₀
  exact isUnstable_of_exists_energy_lt hfe ⟨ε₀, ψ, hψ_fe, δ, hδ, fun ε hε ↦ by
    linarith [hg_eq ε ⟨hε.1.le, (hε.2.trans_le hδ.2).le⟩, hneg ε hε]⟩

/-- Any general equilibrium (`1 < m`) whose first-variation expression takes distinct values on
two positive-mass connected components of `tsupport ρ` is directionally unstable. -/
theorem unstable_of_firstVarExpr_ne_on_tsupport {d : ℕ} {m κ : ℝ} (hm : 1 < m)
    {ρ : UnitSphere d → ℝ} (hρ : IsGeneralEquilibrium d m κ ρ)
    (hne : ∃ x₁ ∈ tsupport ρ, ∃ x₂ ∈ tsupport ρ,
      0 < (∫ x in connectedComponentIn (tsupport ρ) x₁, ρ x ∂sphereMeasure d) ∧
      0 < (∫ x in connectedComponentIn (tsupport ρ) x₂, ρ x ∂sphereMeasure d) ∧
      firstVarExpr d m κ ρ x₁ ≠ firstVarExpr d m κ ρ x₂) : IsUnstable d m κ ρ := by
  obtain ⟨x₁, hx₁, x₂, hx₂, hM₁, hM₂, hne12⟩ := hne
  rcases lt_or_gt_of_ne hne12 with hlt | hgt
  · exact unstable_of_ordered_component_ne hm hρ hx₁ hx₂ hM₁ hM₂ hlt
  · exact unstable_of_ordered_component_ne hm hρ hx₂ hx₁ hM₂ hM₁ hgt

/-- Indexed connected-component form: if a general equilibrium (`1 < m`) takes Lagrange constants
`lam i` on connected components `C i` of `tsupport ρ`, with positive masses on components `j₁`
and `j₂` satisfying `lam j₁ ≠ lam j₂`, then `ρ` is directionally unstable. -/
theorem lemma_constant_lambda {d : ℕ} {m κ : ℝ} (hm : 1 < m) {ρ : UnitSphere d → ℝ}
    (hρ : IsGeneralEquilibrium d m κ ρ) {I : Type*} {C : I → Set (UnitSphere d)}
    {lam : I → ℝ} (hC : ∀ i, ∃ x ∈ tsupport ρ, C i = connectedComponentIn (tsupport ρ) x)
    (hfv : ∀ i, ∀ x ∈ C i, firstVarExpr d m κ ρ x = lam i) {j₁ j₂ : I}
    (hM₁ : 0 < ∫ x in C j₁, ρ x ∂sphereMeasure d)
    (hM₂ : 0 < ∫ x in C j₂, ρ x ∂sphereMeasure d)
    (hne : lam j₁ ≠ lam j₂) : IsUnstable d m κ ρ := by
  obtain ⟨x₁, hx₁, hC₁⟩ := hC j₁
  obtain ⟨x₂, hx₂, hC₂⟩ := hC j₂
  refine unstable_of_firstVarExpr_ne_on_tsupport hm hρ ⟨x₁, hx₁, x₂, hx₂, ?_, ?_, ?_⟩
  · rwa [← hC₁]
  · rwa [← hC₂]
  · rwa [hfv j₁ x₁ (hC₁ ▸ mem_connectedComponentIn hx₁),
      hfv j₂ x₂ (hC₂ ▸ mem_connectedComponentIn hx₂)]

/-! ### 3. Support Inclusion and Instability under Strict Inclusion -/

/-- Any probability density `ρ` (`1 < m`) with constant first variation `lam` on `tsupport ρ`
automatically satisfies `tsupport ρ ⊆ {x | 0 ≤ κ ⟪c_ρ, x⟫ + lam}`. -/
theorem tsupport_subset_nonneg_sublevel {d : ℕ} {m κ lam : ℝ} (hm : 1 < m)
    {ρ : UnitSphere d → ℝ} (hρ : IsProbDensity d ρ)
    (hfv : ∀ x ∈ tsupport ρ, firstVarExpr d m κ ρ x = lam) :
    tsupport ρ ⊆ {x : UnitSphere d | 0 ≤ κ * ⟪centerOfMass d ρ, (x : AmbientSpace d)⟫ + lam} := by
  intro x hx; have heq := hfv x hx; rw [firstVarExpr_def] at heq; simp only [Set.mem_ofPred_eq]
  linarith [mul_nonneg (div_nonneg (by linarith : (0 : ℝ) ≤ m) (sub_pos.mpr hm).le)
    (Real.rpow_nonneg (hρ.nonneg x) (m - 1))]

private theorem isFiniteEnergyDensity_of_firstVarExpr_eq {d : ℕ} {m κ lam : ℝ} (hm : 1 < m)
    {ρ : UnitSphere d → ℝ} (hρ : IsProbDensity d ρ)
    (hfv : ∀ x ∈ tsupport ρ, firstVarExpr d m κ ρ x = lam) :
    IsFiniteEnergyDensity d m ρ := by
  have hm1 : 0 < m - 1 := sub_pos.mpr hm
  have hmc : 0 < m / (m - 1) := div_pos (by linarith) hm1
  have : Nonempty (UnitSphere d) := ⟨northPole d⟩
  let g : UnitSphere d → ℝ := fun x ↦ κ * ⟪centerOfMass d ρ, x.1⟫ + lam
  have hg_cont : Continuous g :=
    (continuous_const.mul (continuous_const.inner continuous_subtype_val)).add continuous_const
  obtain ⟨B, hB⟩ := isCompact_univ.exists_bound_of_continuousOn hg_cont.continuousOn
  let B₀ : ℝ := max B 0
  let M : ℝ := ((m - 1) / m * B₀) ^ (1 / (m - 1))
  have hM_nn : 0 ≤ M := Real.rpow_nonneg (mul_nonneg (div_nonneg hm1.le (by linarith))
    (le_max_right B 0)) _
  have hle : ∀ x : UnitSphere d, ρ x ≤ M := fun x ↦ by
    by_cases hx : x ∈ tsupport ρ
    · have heq := hfv x hx; rw [firstVarExpr_def] at heq
      have hgx : g x ≤ B₀ := (le_abs_self _).trans ((hB x (mem_univ x)).trans (le_max_left B 0))
      have hrpow_le : ρ x ^ (m - 1) ≤ (m - 1) / m * B₀ := by
        have h1 : (m / (m - 1)) * ρ x ^ (m - 1) ≤ B₀ := by linarith
        have h2 := mul_le_mul_of_nonneg_left h1 (div_pos hm1 (by linarith : (0 : ℝ) < m)).le
        have hmul : ((m - 1) / m) * (m / (m - 1)) = 1 := by
          field_simp [hm1.ne', (by linarith : m ≠ 0)]
        rwa [← mul_assoc, hmul, one_mul] at h2
      have hrpow_eq : (ρ x ^ (m - 1)) ^ (1 / (m - 1)) = ρ x := by
        rw [← Real.rpow_mul (hρ.nonneg x), mul_one_div_cancel hm1.ne', Real.rpow_one]
      rw [← hrpow_eq]
      exact Real.rpow_le_rpow (Real.rpow_nonneg (hρ.nonneg x) _) hrpow_le (one_div_pos.mpr hm1).le
    · rw [Function.notMem_support.mp fun hs ↦ hx (subset_tsupport ρ hs)]
      exact hM_nn
  refine ⟨hρ, (integrable_const (M ^ m)).mono'
    ((measurable_id.pow_const m).comp_aemeasurable
      hρ.integrable.aestronglyMeasurable.aemeasurable).aestronglyMeasurable
    (ae_of_all _ fun x ↦ ?_)⟩
  change ‖ρ x ^ m‖ ≤ M ^ m
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (hρ.nonneg x) m)]
  exact Real.rpow_le_rpow (hρ.nonneg x) (hle x) (by linarith)

/-- If a probability density `ρ` on `UnitSphere d` (`d ≥ 1`, `1 < m`) has constant first
variation `lam` on `tsupport ρ` and `tsupport ρ` is strictly contained in
`{x | 0 ≤ κ ⟪c_ρ, x⟫ + lam}`, then `ρ` is directionally unstable. -/
theorem lemma_support_condition {d : ℕ} (hd : 1 ≤ d) {m κ lam : ℝ} (hm : 1 < m)
    {ρ : UnitSphere d → ℝ} (hρ : IsProbDensity d ρ)
    (hfv : ∀ x ∈ tsupport ρ, firstVarExpr d m κ ρ x = lam)
    (hss : tsupport ρ ⊂
      {x : UnitSphere d | 0 ≤ κ * ⟪centerOfMass d ρ, (x : AmbientSpace d)⟫ + lam}) :
    IsUnstable d m κ ρ := by
  have hm1 : 0 < m - 1 := sub_pos.mpr hm
  have hfe := isFiniteEnergyDensity_of_firstVarExpr_eq hm hρ hfv
  obtain ⟨x₁, hx₁⟩ := support_nonempty_of_isProbDensity hρ
  have hx₁_pos : 0 < ρ x₁ := (hρ.nonneg x₁).lt_of_ne' (Function.mem_support.mp hx₁)
  have hx₁_sub : 0 < κ * ⟪centerOfMass d ρ, x₁.1⟫ + lam := by
    have heq := hfv x₁ (subset_tsupport ρ hx₁); rw [firstVarExpr_def] at heq
    linarith [mul_pos (div_pos (by linarith : (0 : ℝ) < m) hm1)
      (Real.rpow_pos_of_pos hx₁_pos (m - 1))]
  have hcl : closure {x : UnitSphere d | 0 < κ * ⟪centerOfMass d ρ, x.1⟫ + lam} =
      {x : UnitSphere d | 0 ≤ κ * ⟪centerOfMass d ρ, x.1⟫ + lam} := by
    let v : AmbientSpace d := κ • centerOfMass d ρ
    have hv_eq : ∀ x : UnitSphere d, κ * ⟪centerOfMass d ρ, x.1⟫ = ⟪v, x.1⟫ :=
      fun _ ↦ (real_inner_smul_left _ _ _).symm
    simp_rw [hv_eq] at hx₁_sub ⊢; rcases eq_or_ne v 0 with hv0 | hv0
    · simp only [hv0, inner_zero_left, zero_add] at hx₁_sub ⊢
      rw [show {x : UnitSphere d | 0 < lam} = univ from eq_univ_of_forall fun _ ↦ hx₁_sub,
        show {x : UnitSphere d | 0 ≤ lam} = univ from eq_univ_of_forall fun _ ↦ hx₁_sub.le,
        closure_univ]
    · have hnv : 0 < ‖v‖ := norm_pos_iff.mpr hv0
      let u : UnitSphere d := ⟨‖v‖⁻¹ • v, by
        rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, Real.norm_of_nonneg hnv.le,
          inv_mul_cancel₀ hnv.ne']⟩
      have hu_in : ∀ x : UnitSphere d, ⟪v, x.1⟫ = ‖v‖ * ⟪u.1, x.1⟫ := fun x ↦ by
        conv_lhs => rw [show v = ‖v‖ • u.1 by simp [u, smul_inv_smul₀ hnv.ne']]
        exact real_inner_smul_left _ _ _
      have ht_lt : -lam / ‖v‖ < 1 := (div_lt_one hnv).mpr
        (by rw [hu_in] at hx₁_sub; nlinarith [(inner_unitSphere_mem_Icc u x₁).2])
      have hs1 : {x : UnitSphere d | 0 < ⟪v, x.1⟫ + lam} = {x | -lam / ‖v‖ < ⟪u.1, x.1⟫} := by
        ext x; simp only [Set.mem_ofPred_eq, hu_in, div_lt_iff₀ hnv]
        exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
      have hs2 : {x : UnitSphere d | 0 ≤ ⟪v, x.1⟫ + lam} = {x | -lam / ‖v‖ ≤ ⟪u.1, x.1⟫} := by
        ext x; simp only [Set.mem_ofPred_eq, hu_in, div_le_iff₀ hnv]
        exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
      rw [hs1, hs2]; exact closure_lt_inner_eq_le_inner hd u ht_lt
  have hne_open :
      ((tsupport ρ)ᶜ ∩ {x : UnitSphere d | 0 < κ * ⟪centerOfMass d ρ, x.1⟫ + lam}).Nonempty := by
    by_contra hemp; rw [not_nonempty_iff_eq_empty] at hemp
    have hsub : {x : UnitSphere d | 0 < κ * ⟪centerOfMass d ρ, x.1⟫ + lam} ⊆ tsupport ρ :=
      fun x hx ↦ by by_contra hnx; exact eq_empty_iff_forall_notMem.mp hemp x ⟨hnx, hx⟩
    exact hss.2 (hcl ▸ closure_minimal hsub (isClosed_tsupport ρ))
  obtain ⟨z₀, hz₀_compl, hz₀_pos⟩ := hne_open; simp only [Set.mem_ofPred_eq] at hz₀_pos
  let δ : ℝ := (κ * ⟪centerOfMass d ρ, z₀.1⟫ + lam) / 2; have hδ_pos : 0 < δ := half_pos hz₀_pos
  let U : Set (UnitSphere d) :=
    (tsupport ρ)ᶜ ∩ {x : UnitSphere d | δ < κ * ⟪centerOfMass d ρ, x.1⟫ + lam}
  have hU_open : IsOpen U := (isClosed_tsupport ρ).isOpen_compl.inter (isOpen_lt continuous_const
    ((continuous_const.mul (continuous_const.inner continuous_subtype_val)).add continuous_const))
  let A : ℝ := (sphereMeasure d).real U
  have hA : 0 < A := ENNReal.toReal_pos
    (hU_open.measure_pos (sphereMeasure d) ⟨z₀, hz₀_compl, half_lt_self hz₀_pos⟩).ne'
    (measure_ne_top _ _)
  let η : UnitSphere d → ℝ := U.indicator (fun _ ↦ A⁻¹); let ψ := fun x ↦ -ρ x + η x
  have hint_neg_ρ : Integrable (fun x ↦ -ρ x) (sphereMeasure d) := hρ.integrable.neg
  have hint_η : Integrable η (sphereMeasure d) :=
    (integrable_const A⁻¹).indicator hU_open.measurableSet
  have hη_int : ∫ x, η x ∂sphereMeasure d = 1 := by
    rw [integral_indicator hU_open.measurableSet, setIntegral_const, smul_eq_mul,
      mul_inv_cancel₀ hA.ne']
  have hψ_adm : IsAdmissiblePerturbation d ρ (1 / 2) ψ := by
    refine ⟨by norm_num, hint_neg_ρ.add hint_η,
      not_ae_zero_of_setIntegral_ne_zero hU_open.measurableSet ?_, ?_,
      fun x _ ↦ ?_, fun x hx ↦ ?_⟩
    · rw [setIntegral_congr_fun hU_open.measurableSet (g := fun _ ↦ A⁻¹) fun x hx ↦ by
          simp [ψ, η, hx, Function.notMem_support.mp fun hs ↦ hx.1 (subset_tsupport ρ hs)],
        setIntegral_const, smul_eq_mul, mul_inv_cancel₀ hA.ne']; exact one_ne_zero
    · change ∫ x, (-ρ x + η x) ∂sphereMeasure d = 0
      rw [integral_add hint_neg_ρ hint_η, integral_neg, hρ.integral_eq_one, hη_int]; ring
    · change -((1 / (1 / 2 : ℝ)) * ρ x) ≤ -ρ x + η x
      linarith [hρ.nonneg x, indicator_nonneg (s := U) (fun _ _ ↦ inv_nonneg.mpr hA.le) x]
    · simp only [ψ, Function.notMem_support.mp fun hs ↦ hx (subset_tsupport ρ hs), neg_zero,
        zero_add]; exact indicator_nonneg (fun _ _ ↦ inv_nonneg.mpr hA.le) x
  have hψ_fe : IsFiniteEnergyPerturbation d m ρ (1 / 2) ψ :=
    hψ_adm.isFiniteEnergyPerturbation_of_le (by linarith) hfe (g := fun _ ↦ A⁻¹)
      (fun _ ↦ inv_nonneg.mpr hA.le) (integrable_const _) fun x ↦ by
        change -ρ x + η x ≤ A⁻¹
        linarith [hρ.nonneg x, indicator_le_self' (s := U) (fun _ _ ↦ inv_nonneg.mpr hA.le) x]
  let E₀ : ℝ := ∫ x, ρ x ^ m ∂sphereMeasure d; let E_η : ℝ := ∫ x, η x ^ m ∂sphereMeasure d
  have hint_ηm : Integrable (fun x ↦ η x ^ m) (sphereMeasure d) := by
    rw [show (fun x ↦ η x ^ m) = U.indicator (fun _ ↦ (A⁻¹) ^ m) by
      ext x; by_cases hx : x ∈ U <;> simp [η, hx, Real.zero_rpow (by linarith : m ≠ 0)]]
    exact (integrable_const _).indicator hU_open.measurableSet
  let g : ℝ → ℝ := fun ε ↦
    (1 / (m - 1)) * (((1 - ε) ^ m - 1) * E₀ + ε ^ m * E_η) -
      ε * (κ * ⟪centerOfMass d ρ, firstMoment d ψ⟫) - (κ / 2) * ε ^ 2 * ‖firstMoment d ψ‖ ^ 2
  have hg_eq : ∀ ε ∈ Icc (0 : ℝ) (1 / 2),
      energy d m κ (fun x ↦ ρ x + ε * ψ x) - energy d m κ ρ = g ε := fun ε hε ↦ by
    rw [energy_add_mul_sub hfe hψ_fe hε]
    have hpt : (fun x ↦ (ρ x + ε * ψ x) ^ m - ρ x ^ m) =
        fun x ↦ ((1 - ε) ^ m - 1) * ρ x ^ m + ε ^ m * η x ^ m := by
      ext x; by_cases hx : x ∈ tsupport ρ
      · have hη0 : η x = 0 := indicator_of_notMem (fun hU : x ∈ U ↦ hU.1 hx) _
        rw [show ρ x + ε * ψ x = (1 - ε) * ρ x by simp [ψ, hη0]; ring,
          Real.mul_rpow (by linarith [hε.2]) (hρ.nonneg x), hη0,
          Real.zero_rpow (by linarith : m ≠ 0), mul_zero, add_zero]; ring
      · simp only [ψ, Function.notMem_support.mp fun hs ↦ hx (subset_tsupport ρ hs), neg_zero,
          zero_add, Real.zero_rpow (by linarith : m ≠ 0), sub_zero, mul_zero]
        exact Real.mul_rpow hε.1 (indicator_nonneg (fun _ _ ↦ inv_nonneg.mpr hA.le) x)
    rw [hpt, integral_add (hfe.integrable_rpow.const_mul _) (hint_ηm.const_mul _),
      integral_const_mul, integral_const_mul]
  let L : ℝ := -(m / (m - 1)) * E₀ - κ * ⟪centerOfMass d ρ, firstMoment d ψ⟫
  have hdg : HasDerivAt g L 0 := by
    have hd1 : HasDerivAt (fun ε : ℝ ↦ (1 - ε) ^ m - 1) (m * -1) 0 :=
      (hasDerivAt_one_add_mul_rpow_sub_one (c := -1) hm.le).congr_of_eventuallyEq
        (Eventually.of_forall fun ε ↦ by dsimp only; rw [mul_neg_one, ← sub_eq_add_neg])
    have hd2 : HasDerivAt (fun ε : ℝ ↦ ε ^ m) 0 0 :=
      (Real.hasDerivAt_rpow_const (x := 0) (p := m) (Or.inr hm.le)).congr_deriv
        (by rw [Real.zero_rpow hm1.ne', mul_zero])
    exact (((((hd1.mul_const E₀).add (hd2.mul_const E_η)).const_mul (1 / (m - 1))).sub
      ((hasDerivAt_id (0 : ℝ)).mul_const (κ * ⟪centerOfMass d ρ, firstMoment d ψ⟫))).sub
      (hasDerivAt_mul_sq_zero (κ / 2) (‖firstMoment d ψ‖ ^ 2))).congr_deriv (by ring)
  have hL_neg : L < 0 := by
    have hid := firstVar_mul_self_setIntegral hm hfe MeasurableSet.univ fun x _ ↦ hfv x
    rw [setIntegral_univ, setIntegral_univ, setIntegral_univ, hρ.integral_eq_one, mul_one,
      show (fun x : UnitSphere d ↦ ρ x * (κ * ⟪centerOfMass d ρ, x.1⟫)) =
        fun x ↦ κ * (ρ x * ⟪centerOfMass d ρ, x.1⟫) by ext x; ring,
      integral_const_mul, ← inner_firstMoment_left (centerOfMass d ρ) hρ.integrable,
      ← centerOfMass_def, real_inner_self_eq_norm_sq] at hid
    have hfm : firstMoment d ψ = -centerOfMass d ρ + firstMoment d η := by
      change firstMoment d (fun x ↦ -ρ x + η x) = _
      rw [firstMoment_add hint_neg_ρ hint_η, firstMoment_neg, centerOfMass_def]
    have hη_ge : -lam + δ ≤ κ * ⟪centerOfMass d ρ, firstMoment d η⟫ := by
      rw [inner_firstMoment_left (centerOfMass d ρ) hint_η, ← integral_const_mul,
        show (fun x : UnitSphere d ↦ κ * (η x * ⟪centerOfMass d ρ, x.1⟫)) =
          U.indicator (fun x ↦ A⁻¹ * (κ * ⟪centerOfMass d ρ, x.1⟫)) by
          ext x; by_cases hx : x ∈ U; · simp [η, hx]; ring
          · simp [η, hx], integral_indicator hU_open.measurableSet]
      calc -lam + δ = A * (A⁻¹ * (-lam + δ)) := by field_simp [hA.ne']
        _ = ∫ _ in U, A⁻¹ * (-lam + δ) ∂sphereMeasure d := by rw [setIntegral_const, smul_eq_mul]
        _ ≤ ∫ x in U, A⁻¹ * (κ * ⟪centerOfMass d ρ, x.1⟫) ∂sphereMeasure d :=
            setIntegral_mono_on (integrableOn_const (measure_ne_top _ _))
              (integrable_of_continuous_sphere (continuous_const.mul (continuous_const.mul
                (continuous_const.inner continuous_subtype_val)))).integrableOn
              hU_open.measurableSet fun x hx ↦ by
                have hx2 : δ < κ * ⟪centerOfMass d ρ, x.1⟫ + lam := hx.2
                exact mul_le_mul_of_nonneg_left (by linarith) (inv_nonneg.mpr hA.le)
    simp only [L, E₀, hfm, inner_add_right, inner_neg_right, real_inner_self_eq_norm_sq]; linarith
  obtain ⟨δ₁, hδ₁, hneg⟩ := exists_Ioc_lt_zero_of_hasDerivAt_neg
    (by simp [g, Real.zero_rpow (by linarith : m ≠ 0)]) hdg hL_neg (by norm_num : (0 : ℝ) < 1 / 2)
  exact isUnstable_of_exists_energy_lt hfe ⟨1 / 2, ψ, hψ_fe, δ₁, hδ₁, fun ε hε ↦ by
    linarith [hg_eq ε ⟨hε.1.le, (hε.2.trans_le hδ₁.2).le⟩, hneg ε hε]⟩

/-! ### 4. First-Order Directional Stability Outside the Equilibrium Support -/

/-- Exact rewrite of the first variation `∫ firstVarExpr(x) ψ(x) dS(x)` at a canonical equilibrium
(`1 < m`) as a set integral over the complement `(tsupport ρ)ᶜ`. -/
theorem firstVarExpr_integral_eq_setIntegral_compl {d : ℕ} {m κ lam ε₀ : ℝ} (hm : 1 < m)
    {ρ ψ : UnitSphere d → ℝ} (hρ : IsCanonicalEquilibrium d m κ ρ lam)
    (hψ : IsAdmissiblePerturbation d ρ ε₀ ψ) :
    ∫ x, firstVarExpr d m κ ρ x * ψ x ∂sphereMeasure d =
      ∫ x in (tsupport ρ)ᶜ,
        (-κ * ⟪centerOfMass d ρ, (x : AmbientSpace d)⟫ - lam) * ψ x ∂sphereMeasure d := by
  have hm1 : 0 < m - 1 := sub_pos.mpr hm
  have hS_m : MeasurableSet (tsupport ρ) := (isClosed_tsupport ρ).measurableSet
  rw [← integral_add_compl hS_m
    (integrable_continuous_mul (continuous_firstVarExpr κ hm hρ.continuous) hψ.integrable)]
  have hS_eq : ∫ x in tsupport ρ, firstVarExpr d m κ ρ x * ψ x ∂sphereMeasure d =
      ∫ x in (tsupport ρ)ᶜ, (-lam) * ψ x ∂sphereMeasure d := by
    have hψ_split : (∫ x in tsupport ρ, ψ x ∂sphereMeasure d) +
        (∫ x in (tsupport ρ)ᶜ, ψ x ∂sphereMeasure d) = 0 := by
      rw [integral_add_compl hS_m hψ.integrable, hψ.integral_eq_zero]
    rw [setIntegral_congr_fun hS_m (g := fun x ↦ lam * ψ x) fun x hx ↦ by
          dsimp only; rw [hρ.firstVarExpr_eq hx],
      integral_const_mul, integral_const_mul, eq_neg_of_add_eq_zero_left hψ_split]; ring
  have hcompl_eq : ∫ x in (tsupport ρ)ᶜ, firstVarExpr d m κ ρ x * ψ x ∂sphereMeasure d =
      ∫ x in (tsupport ρ)ᶜ, (-κ * ⟪centerOfMass d ρ, x.1⟫ * ψ x) ∂sphereMeasure d :=
    setIntegral_congr_fun hS_m.compl fun x hx ↦ by
      rw [firstVarExpr_def, Function.notMem_support.mp fun hs ↦ hx (subset_tsupport ρ hs),
        Real.zero_rpow hm1.ne']; ring
  have hint_c1 : IntegrableOn (fun x ↦ (-lam) * ψ x) (tsupport ρ)ᶜ (sphereMeasure d) :=
    (hψ.integrable.const_mul (-lam)).integrableOn
  have hint_c2 : IntegrableOn (fun x : UnitSphere d ↦ -κ * ⟪centerOfMass d ρ, x.1⟫ * ψ x)
      (tsupport ρ)ᶜ (sphereMeasure d) :=
    (integrable_continuous_mul (continuous_const.mul
      (continuous_const.inner continuous_subtype_val)) hψ.integrable).integrableOn
  rw [hS_eq, hcompl_eq, ← integral_add hint_c1 hint_c2]
  exact setIntegral_congr_fun hS_m.compl fun _ _ ↦ by ring

/-- When an admissible perturbation vanishes almost everywhere outside `tsupport ρ`, the first
variation at a canonical equilibrium vanishes identically. -/
theorem firstVarExpr_integral_eq_zero_of_ae_compl {d : ℕ} {m κ lam ε₀ : ℝ} (hm : 1 < m)
    {ρ ψ : UnitSphere d → ℝ} (hρ : IsCanonicalEquilibrium d m κ ρ lam)
    (hψ : IsAdmissiblePerturbation d ρ ε₀ ψ)
    (hsupp : ∀ᵐ x ∂sphereMeasure d, x ∉ tsupport ρ → ψ x = 0) :
    ∫ x, firstVarExpr d m κ ρ x * ψ x ∂sphereMeasure d = 0 := by
  rw [firstVarExpr_integral_eq_setIntegral_compl hm hρ hψ,
    setIntegral_congr_ae (isClosed_tsupport ρ).measurableSet.compl (g := fun _ ↦ (0 : ℝ))
      (hsupp.mono fun _ hx hmem ↦ by simp [hx hmem])]; simp

/-- First-order directional stability: for any canonical equilibrium `ρ` (`1 < m`) and any
finite-energy perturbation `ψ` that does not vanish almost everywhere outside `tsupport ρ`,
`energy d m κ ρ < energy d m κ (fun x ↦ ρ x + ε * ψ x)` for all sufficiently small `ε > 0`. -/
theorem prop_firstOrder_stability {d : ℕ} {m κ lam ε₀ : ℝ} (hm : 1 < m)
    {ρ ψ : UnitSphere d → ℝ} (hρ : IsCanonicalEquilibrium d m κ ρ lam)
    (hψ : IsFiniteEnergyPerturbation d m ρ ε₀ ψ)
    (hsupp : ¬ (∀ᵐ x ∂sphereMeasure d, x ∉ tsupport ρ → ψ x = 0)) :
    ∃ δ ∈ Ioc 0 ε₀, ∀ ε ∈ Ioo 0 δ, energy d m κ ρ < energy d m κ (fun x ↦ ρ x + ε * ψ x) := by
  have hm1 : 0 < m - 1 := sub_pos.mpr hm
  have hfe : IsFiniteEnergyDensity d m ρ := hρ.isFiniteEnergyDensity (by linarith)
  have hadm := hψ.isAdmissiblePerturbation
  let w : UnitSphere d → ℝ := fun x ↦ -κ * ⟪centerOfMass d ρ, x.1⟫ - lam
  have hw_cont : Continuous w :=
    (continuous_const.mul (continuous_const.inner continuous_subtype_val)).sub continuous_const
  have hw_pos : ∀ x ∉ tsupport ρ, 0 < w x := fun x hx ↦ by
    have hx' : x ∉ {y : UnitSphere d | 0 ≤ κ * ⟪centerOfMass d ρ, y.1⟫ + lam} :=
      hρ.tsupport_eq ▸ hx
    simp only [Set.mem_ofPred_eq, not_le] at hx'; change 0 < -κ * ⟪centerOfMass d ρ, x.1⟫ - lam
    linarith
  have hint_wψ : Integrable (fun x ↦ w x * ψ x) (sphereMeasure d) :=
    integrable_continuous_mul hw_cont hadm.integrable
  let I₁ : ℝ := ∫ x in (tsupport ρ)ᶜ, w x * ψ x ∂sphereMeasure d
  have hI₁_pos : 0 < I₁ := by
    have hnn : 0 ≤ᵐ[(sphereMeasure d).restrict (tsupport ρ)ᶜ] fun x ↦ w x * ψ x :=
      ae_restrict_of_forall_mem (isClosed_tsupport ρ).measurableSet.compl fun x hx ↦
        mul_nonneg (hw_pos x hx).le (hadm.nonneg_of_notMem_tsupport hx)
    rw [setIntegral_pos_iff_support_of_nonneg_ae hnn hint_wψ.integrableOn, pos_iff_ne_zero]
    intro hnull; apply hsupp; rw [ae_iff]; refine measure_mono_null (fun x hx ↦ ?_) hnull
    push Not at hx; exact ⟨mul_ne_zero (hw_pos x hx.1).ne' hx.2, hx.1⟩
  let K : ℝ := |(κ / 2) * ‖firstMoment d ψ‖ ^ 2| + 1; have hK_pos : 0 < K := by positivity
  refine ⟨min ε₀ (I₁ / K), ⟨lt_min hadm.eps_pos (div_pos hI₁_pos hK_pos), min_le_left _ _⟩,
    fun ε hε ↦ ?_⟩
  have hε_Icc : ε ∈ Icc 0 ε₀ := ⟨hε.1.le, (hε.2.trans_le (min_le_left _ _)).le⟩
  have hint_lin : Integrable (fun x : UnitSphere d ↦ (m / (m - 1)) * ρ x ^ (m - 1) * ψ x)
      (sphereMeasure d) := integrable_continuous_mul
    (continuous_const.mul (hρ.continuous.rpow_const fun _ ↦ Or.inr hm1.le)) hadm.integrable
  have hconv_int : ε * (∫ x, (m / (m - 1)) * ρ x ^ (m - 1) * ψ x ∂sphereMeasure d) ≤
      (1 / (m - 1)) * ∫ x, ((ρ x + ε * ψ x) ^ m - ρ x ^ m) ∂sphereMeasure d := by
    rw [← integral_const_mul, ← integral_const_mul]
    refine integral_mono (hint_lin.const_mul ε)
      (((hψ.integrable_rpow hε_Icc).sub hfe.integrable_rpow).const_mul (1 / (m - 1))) fun x ↦ ?_
    linarith [rpow_sub_ge_deriv_mul hm (hρ.isProbDensity.nonneg x)
      (hadm.add_mul_nonneg hρ.isProbDensity.nonneg hε_Icc x),
      show (m / (m - 1)) * ρ x ^ (m - 1) * (ρ x + ε * ψ x - ρ x) =
        ε * ((m / (m - 1)) * ρ x ^ (m - 1) * ψ x) by ring]
  have hfv_split : (∫ x, (m / (m - 1)) * ρ x ^ (m - 1) * ψ x ∂sphereMeasure d) -
      κ * ⟪centerOfMass d ρ, firstMoment d ψ⟫ = I₁ := by
    change _ = ∫ x in (tsupport ρ)ᶜ, (-κ * ⟪centerOfMass d ρ, x.1⟫ - lam) * ψ x ∂sphereMeasure d
    rw [← firstVarExpr_integral_eq_setIntegral_compl hm hρ hadm,
      inner_firstMoment_left (centerOfMass d ρ) hadm.integrable, ← integral_const_mul]
    have hint_in : Integrable (fun x : UnitSphere d ↦ κ * (ψ x * ⟪centerOfMass d ρ, x.1⟫))
        (sphereMeasure d) := (integrable_continuous_mul (continuous_const.mul
      (continuous_const.inner continuous_subtype_val)) hadm.integrable).congr
        (ae_of_all _ fun x ↦ by change κ * ⟪centerOfMass d ρ, x.1⟫ * ψ x = _; ring)
    rw [← integral_sub hint_lin hint_in]
    exact integral_congr_ae (ae_of_all _ fun x ↦ by dsimp only; rw [firstVarExpr_def]; ring)
  have hK_bd : (κ / 2) * ‖firstMoment d ψ‖ ^ 2 * ε < I₁ :=
    calc (κ / 2) * ‖firstMoment d ψ‖ ^ 2 * ε
        ≤ K * ε := mul_le_mul_of_nonneg_right ((le_abs_self _).trans (by simp [K])) hε.1.le
      _ < K * (I₁ / K) := mul_lt_mul_of_pos_left (hε.2.trans_le (min_le_right _ _)) hK_pos
      _ = I₁ := mul_div_cancel₀ I₁ hK_pos.ne'
  have hpos : 0 < ε * I₁ - (κ / 2) * ε ^ 2 * ‖firstMoment d ψ‖ ^ 2 := by
    rw [show ε * I₁ - (κ / 2) * ε ^ 2 * ‖firstMoment d ψ‖ ^ 2 =
      ε * (I₁ - (κ / 2) * ‖firstMoment d ψ‖ ^ 2 * ε) by ring]
    exact mul_pos hε.1 (sub_pos.mpr hK_bd)
  have hlin : ε * I₁ = ε * (∫ x, (m / (m - 1)) * ρ x ^ (m - 1) * ψ x ∂sphereMeasure d) -
      ε * (κ * ⟪centerOfMass d ρ, firstMoment d ψ⟫) := by rw [← hfv_split]; ring
  rw [← sub_pos, energy_add_mul_sub hfe hψ hε_Icc]; linarith

/-- Topological-support corollary for continuous perturbations: if `Continuous ψ` and
`¬ (tsupport ψ ⊆ tsupport ρ)`, then `energy d m κ ρ < energy d m κ (fun x ↦ ρ x + ε * ψ x)` for
all sufficiently small `ε > 0`. -/
theorem prop_firstOrder_stability_of_continuous {d : ℕ} {m κ lam ε₀ : ℝ} (hm : 1 < m)
    {ρ ψ : UnitSphere d → ℝ} (hρ : IsCanonicalEquilibrium d m κ ρ lam)
    (hψ : IsFiniteEnergyPerturbation d m ρ ε₀ ψ) (hcont : Continuous ψ)
    (hsupp : ¬ (tsupport ψ ⊆ tsupport ρ)) :
    ∃ δ ∈ Ioc 0 ε₀, ∀ ε ∈ Ioo 0 δ, energy d m κ ρ < energy d m κ (fun x ↦ ρ x + ε * ψ x) := by
  refine prop_firstOrder_stability hm hρ hψ fun hae ↦
    hsupp (closure_minimal (fun x₀ hx₀ ↦ ?_) (isClosed_tsupport ρ))
  by_contra hx₀_not
  have hV_open : IsOpen ((tsupport ρ)ᶜ ∩ Function.support ψ) :=
    (isClosed_tsupport ρ).isOpen_compl.inter hcont.isOpen_support
  exact (hV_open.measure_pos (sphereMeasure d) ⟨x₀, hx₀_not, hx₀⟩).ne'
    (measure_mono_null (fun _ hx ↦ by push Not; exact ⟨hx.1, hx.2⟩) (ae_iff.mp hae))

/-! ### 5. Non-Vacuity Witnesses on `UnitSphere 2` -/

private theorem unitSphereArea_two : Metric.unitSphereArea 2 = 2 * Real.pi := by
  rw [Metric.unitSphereArea_def, Metric.unitBallVolume_def]
  norm_num [Real.Gamma_two]

private theorem integral_unitSphere_two_inner_Icc (a b : ℝ) (ha : -1 ≤ a) (hab : a ≤ b)
    (hb : b ≤ 1) (c₀ c₁ c₂ : ℝ) :
    ∫ x : UnitSphere 2,
        (Icc a b).indicator (fun z : ℝ ↦ c₀ + c₁ * z + c₂ * z ^ 2)
          ⟪(northPole 2 : AmbientSpace 2), (x : AmbientSpace 2)⟫ ∂sphereMeasure 2 =
      (2 * Real.pi) *
        (c₀ * (b - a) + c₁ * ((b ^ 2 - a ^ 2) / 2) + c₂ * ((b ^ 3 - a ^ 3) / 3)) := by
  let p : ℝ → ℝ := fun z ↦ c₀ + c₁ * z + c₂ * z ^ 2
  have hp_meas : Measurable p := by fun_prop
  have hg_aem : AEStronglyMeasurable ((Icc a b).indicator p) (volume.restrict (Ioo (-1 : ℝ) 1)) :=
    (hp_meas.indicator measurableSet_Icc).aestronglyMeasurable
  rw [integral_sphereMeasure_inner (by decide : 1 ≤ 2) (northPole 2) hg_aem, unitSphereArea_two,
    show (((2 : ℕ) : ℝ) - 2) / 2 = 0 by norm_num]
  simp_rw [Real.rpow_zero, mul_one]
  rw [setIntegral_indicator measurableSet_Icc]
  have hae : (Ioo (-1 : ℝ) 1 ∩ Icc a b : Set ℝ) =ᵐ[volume] Ioc a b := by
    have hdiff1 : ((Ioo (-1 : ℝ) 1 ∩ Icc a b) \ Ioc a b : Set ℝ) ⊆ {a} := by
      rintro z ⟨⟨_, hzI⟩, hnot⟩; simp only [mem_singleton_iff]
      by_contra hne; exact hnot ⟨lt_of_le_of_ne hzI.1 (Ne.symm hne), hzI.2⟩
    have hdiff2 : (Ioc a b \ (Ioo (-1 : ℝ) 1 ∩ Icc a b) : Set ℝ) ⊆ {b} := by
      rintro z ⟨hzI, hnot⟩; simp only [mem_singleton_iff]
      by_contra hne
      exact hnot ⟨⟨ha.trans_lt hzI.1, (lt_of_le_of_ne hzI.2 hne).trans_le hb⟩, hzI.1.le, hzI.2⟩
    exact ae_eq_set.mpr
      ⟨measure_mono_null hdiff1 (measure_singleton a),
        measure_mono_null hdiff2 (measure_singleton b)⟩
  rw [setIntegral_congr_set hae, ← intervalIntegral.integral_of_le hab]
  have h0 : IntervalIntegrable (fun _ : ℝ ↦ c₀) volume a b := intervalIntegrable_const
  have h1 : IntervalIntegrable (fun z : ℝ ↦ c₁ * z) volume a b :=
    (continuous_const.mul continuous_id).intervalIntegrable a b
  have h2 : IntervalIntegrable (fun z : ℝ ↦ c₂ * z ^ 2) volume a b :=
    (continuous_const.mul (continuous_id.pow 2)).intervalIntegrable a b
  change (2 * Real.pi) * ∫ z in a..b, (c₀ + c₁ * z + c₂ * z ^ 2) = _
  rw [intervalIntegral.integral_add (h0.add h1) h2, intervalIntegral.integral_add h0 h1,
    intervalIntegral.integral_const, smul_eq_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, integral_id, integral_pow]
  norm_num; ring

private theorem isPreconnected_ge_inner {d : ℕ} (u : UnitSphere d) {c : ℝ} (hc : 0 < c) :
    IsPreconnected {x : UnitSphere d | c ≤ ⟪(u : AmbientSpace d), (x : AmbientSpace d)⟫} := by
  let S : Set (UnitSphere d) := {x | c ≤ ⟪(u : AmbientSpace d), (x : AmbientSpace d)⟫}
  change IsPreconnected S
  rcases lt_or_ge 1 c with hc1 | hc1
  · have hemp : S = ∅ := eq_empty_iff_forall_notMem.mpr fun x hx ↦
      not_le_of_gt hc1 ((inner_unitSphere_mem_Icc u x).2.trans' hx)
    rw [hemp]; exact isPreconnected_empty
  · have hu : u ∈ S := by change c ≤ ⟪u.1, u.1⟫; rw [inner_self_unitSphere]; exact hc1
    suffices hsub : S ⊆ connectedComponentIn S u by
      rw [show S = connectedComponentIn S u from
        Subset.antisymm hsub (connectedComponentIn_subset S u)]
      exact isPreconnected_connectedComponentIn
    intro x hx
    let cl : ℝ → ℝ := fun s ↦ max 0 (min 1 s)
    let w : ℝ → AmbientSpace d := fun s ↦ (1 - cl s) • u.1 + cl s • x.1
    have hcl : ∀ s, cl s ∈ Icc (0 : ℝ) 1 :=
      fun s ↦ ⟨le_max_left 0 _, max_le zero_le_one (min_le_left 1 s)⟩
    have hw_in : ∀ s, c ≤ ⟪u.1, w s⟫ := fun s ↦ by
      obtain ⟨hs0, hs1⟩ := hcl s; change c ≤ ⟪u.1, (1 - cl s) • u.1 + cl s • x.1⟫
      rw [inner_add_right, real_inner_smul_right, real_inner_smul_right, inner_self_unitSphere]
      change c ≤ _ at hx; nlinarith [sub_nonneg.mpr hs1]
    have hw_pos : ∀ s, 0 < ‖w s‖ := fun s ↦ (hc.trans_le (hw_in s)).trans_le
      ((real_inner_le_norm u.1 (w s)).trans_eq (by rw [norm_coe_unitSphere, one_mul]))
    have hw_le : ∀ s, ‖w s‖ ≤ 1 := fun s ↦ (norm_add_le _ _).trans_eq <| by
      obtain ⟨hs0, hs1⟩ := hcl s
      rw [norm_smul, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr hs1), Real.norm_of_nonneg hs0,
        norm_coe_unitSphere, norm_coe_unitSphere, mul_one, mul_one, sub_add_cancel]
    let γ : ℝ → UnitSphere d := fun s ↦ ⟨‖w s‖⁻¹ • w s, by
      rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, Real.norm_of_nonneg (hw_pos s).le,
        inv_mul_cancel₀ (hw_pos s).ne']⟩
    have hcl_c : Continuous cl := continuous_const.max (continuous_const.min continuous_id)
    have hw_c : Continuous w :=
      ((continuous_const.sub hcl_c).smul continuous_const).add (hcl_c.smul continuous_const)
    have hγ_c : Continuous γ :=
      Continuous.subtype_mk ((hw_c.norm.inv₀ fun s ↦ (hw_pos s).ne').smul hw_c) _
    have hγ_S : ∀ s, γ s ∈ S := fun s ↦ by
      change c ≤ ⟪u.1, ‖w s‖⁻¹ • w s⟫; rw [real_inner_smul_right]
      nlinarith [(one_le_inv₀ (hw_pos s)).mpr (hw_le s), hw_in s, hc]
    exact (convex_Icc (0 : ℝ) 1).isPreconnected.image γ hγ_c.continuousOn
      |>.subset_connectedComponentIn ⟨0, ⟨le_rfl, zero_le_one⟩, by ext1; simp [γ, w, cl]⟩
        (fun _ ⟨s, _, hs⟩ ↦ hs ▸ hγ_S s) ⟨1, ⟨zero_le_one, le_rfl⟩, by ext1; simp [γ, w, cl]⟩

/-- Concrete non-vacuity witness on `UnitSphere 2` (`m = 2`, `κ = 12 / (25π)`) for
`lemma_constant_lambda` and `unstable_of_firstVarExpr_ne_on_tsupport`, given by a discontinuous
two-cap equilibrium with distinct multipliers `3 / (2π)` and `1 / (2π)` and positive component
masses `27 / 32` and `5 / 32`. -/
theorem lemma_constant_lambda_nonvacuity_witness :
    let κ : ℝ := 12 / (25 * Real.pi)
    let n : UnitSphere 2 := northPole 2
    let C₁ : Set (UnitSphere 2) := {x | (1 / 2 : ℝ) ≤ ⟪(n : AmbientSpace 2), (x : AmbientSpace 2)⟫}
    let C₂ : Set (UnitSphere 2) := {x | ⟪(n : AmbientSpace 2), (x : AmbientSpace 2)⟫ ≤ -(1 / 2 : ℝ)}
    let ρ : UnitSphere 2 → ℝ := fun x ↦
      if x ∈ C₁ then 3 / (4 * Real.pi) + (1 / (8 * Real.pi)) * ⟪(n : AmbientSpace 2), x.1⟫
      else if x ∈ C₂ then 1 / (4 * Real.pi) + (1 / (8 * Real.pi)) * ⟪(n : AmbientSpace 2), x.1⟫
      else 0
    IsGeneralEquilibrium 2 2 κ ρ ∧
      tsupport ρ = C₁ ∪ C₂ ∧
      connectedComponentIn (tsupport ρ) n = C₁ ∧
      connectedComponentIn (tsupport ρ) (-n) = C₂ ∧
      ∫ x in C₁, ρ x ∂sphereMeasure 2 = 27 / 32 ∧
      ∫ x in C₂, ρ x ∂sphereMeasure 2 = 5 / 32 ∧
      (∀ x ∈ C₁, firstVarExpr 2 2 κ ρ x = 3 / (2 * Real.pi)) ∧
      (∀ x ∈ C₂, firstVarExpr 2 2 κ ρ x = 1 / (2 * Real.pi)) ∧
      IsUnstable 2 2 κ ρ := by
  intro κ n C₁ C₂ ρ
  have hpi : 0 < Real.pi := Real.pi_pos
  let f₁ : UnitSphere 2 → ℝ := fun x ↦
    (Icc (1 / 2 : ℝ) 1).indicator (fun z ↦ 3 / (4 * Real.pi) + (1 / (8 * Real.pi)) * z)
      ⟪n.1, x.1⟫
  let f₂ : UnitSphere 2 → ℝ := fun x ↦
    (Icc (-1 : ℝ) (-(1 / 2 : ℝ))).indicator (fun z ↦ 1 / (4 * Real.pi) + (1 / (8 * Real.pi)) * z)
      ⟪n.1, x.1⟫
  have hC₁_mem : ∀ x : UnitSphere 2, x ∈ C₁ ↔ ⟪n.1, x.1⟫ ∈ Icc (1 / 2 : ℝ) 1 :=
    fun x ↦ ⟨fun hx ↦ ⟨hx, (inner_unitSphere_mem_Icc n x).2⟩, fun hx ↦ hx.1⟩
  have hC₂_mem : ∀ x : UnitSphere 2, x ∈ C₂ ↔ ⟪n.1, x.1⟫ ∈ Icc (-1 : ℝ) (-(1 / 2 : ℝ)) :=
    fun x ↦ ⟨fun hx ↦ ⟨(inner_unitSphere_mem_Icc n x).1, hx⟩, fun hx ↦ hx.2⟩
  have hC₁_eq : ∀ x, C₁.indicator ρ x = f₁ x := fun x ↦ by
    dsimp only [ρ, f₁]; by_cases hx : x ∈ C₁
    · rw [indicator_of_mem hx, indicator_of_mem ((hC₁_mem x).mp hx), ite_eq_left hx]
    · rw [indicator_of_notMem hx, indicator_of_notMem (mt (hC₁_mem x).mpr hx)]
  have hC₂_eq : ∀ x, C₂.indicator ρ x = f₂ x := fun x ↦ by
    dsimp only [ρ, f₂]; by_cases hx : x ∈ C₂
    · have hx1 : x ∉ C₁ := fun h1 ↦ by
        change (1 / 2 : ℝ) ≤ _ at h1; change _ ≤ -(1 / 2 : ℝ) at hx; linarith
      rw [indicator_of_mem hx, indicator_of_mem ((hC₂_mem x).mp hx), ite_eq_right hx1,
        ite_eq_left hx]
    · rw [indicator_of_notMem hx, indicator_of_notMem (mt (hC₂_mem x).mpr hx)]
  have hρ_eq : ρ = fun x ↦ f₁ x + f₂ x := by
    ext x; dsimp only [f₁, f₂]
    by_cases h1 : x ∈ C₁
    · have h2 : x ∉ C₂ := fun h2 ↦ by
        change (1 / 2 : ℝ) ≤ _ at h1; change _ ≤ -(1 / 2 : ℝ) at h2; linarith
      rw [indicator_of_mem ((hC₁_mem x).mp h1), indicator_of_notMem (mt (hC₂_mem x).mpr h2),
        add_zero]; simp [ρ, h1]
    · by_cases h2 : x ∈ C₂
      · rw [indicator_of_notMem (mt (hC₁_mem x).mpr h1), indicator_of_mem ((hC₂_mem x).mp h2),
          zero_add]; simp [ρ, h1, h2]
      · rw [indicator_of_notMem (mt (hC₁_mem x).mpr h1),
          indicator_of_notMem (mt (hC₂_mem x).mpr h2), add_zero]; simp [ρ, h1, h2]
  have hρ_nn : ∀ x, 0 ≤ ρ x := fun x ↦ by
    dsimp only [ρ]; split_ifs with h1 h2
    · change (1 / 2 : ℝ) ≤ _ at h1
      have : 0 ≤ (3 / (4 * Real.pi) + (1 / (8 * Real.pi)) * ⟪n.1, x.1⟫) * (8 * Real.pi) := by
        nlinarith [show (3 / (4 * Real.pi) + (1 / (8 * Real.pi)) * ⟪n.1, x.1⟫) *
          (8 * Real.pi) = 6 + ⟪n.1, x.1⟫ by field_simp [hpi.ne']; ring]
      exact nonneg_of_mul_nonneg_left this (by positivity)
    · have hlow := (inner_unitSphere_mem_Icc n x).1
      have : 0 ≤ (1 / (4 * Real.pi) + (1 / (8 * Real.pi)) * ⟪n.1, x.1⟫) * (8 * Real.pi) := by
        nlinarith [show (1 / (4 * Real.pi) + (1 / (8 * Real.pi)) * ⟪n.1, x.1⟫) *
          (8 * Real.pi) = 2 + ⟪n.1, x.1⟫ by field_simp [hpi.ne']; ring]
      exact nonneg_of_mul_nonneg_left this (by positivity)
    · exact le_rfl
  have hρ_pos_mem : ∀ x ∈ C₁ ∪ C₂, 0 < ρ x := fun x hx ↦ by
    rcases hx with h1 | h2
    · dsimp only [ρ]; rw [ite_eq_left h1]; change (1 / 2 : ℝ) ≤ _ at h1
      have : 0 < (3 / (4 * Real.pi) + (1 / (8 * Real.pi)) * ⟪n.1, x.1⟫) * (8 * Real.pi) := by
        nlinarith [show (3 / (4 * Real.pi) + (1 / (8 * Real.pi)) * ⟪n.1, x.1⟫) *
          (8 * Real.pi) = 6 + ⟪n.1, x.1⟫ by field_simp [hpi.ne']; ring]
      exact pos_of_mul_pos_left this (by positivity)
    · have h1 : x ∉ C₁ := fun h1 ↦ by
        change (1 / 2 : ℝ) ≤ _ at h1; change _ ≤ -(1 / 2 : ℝ) at h2; linarith
      have hlow := (inner_unitSphere_mem_Icc n x).1
      dsimp only [ρ]; rw [ite_eq_right h1, ite_eq_left h2]
      have : 0 < (1 / (4 * Real.pi) + (1 / (8 * Real.pi)) * ⟪n.1, x.1⟫) * (8 * Real.pi) := by
        nlinarith [show (1 / (4 * Real.pi) + (1 / (8 * Real.pi)) * ⟪n.1, x.1⟫) *
          (8 * Real.pi) = 2 + ⟪n.1, x.1⟫ by field_simp [hpi.ne']; ring]
      exact pos_of_mul_pos_left this (by positivity)
  have hC₁_closed : IsClosed C₁ := isClosed_le continuous_const
    (continuous_const.inner continuous_subtype_val)
  have hC₂_closed : IsClosed C₂ := isClosed_le (continuous_const.inner continuous_subtype_val)
    continuous_const
  have htsupp : tsupport ρ = C₁ ∪ C₂ := by
    have hsupp : Function.support ρ = C₁ ∪ C₂ := by
      ext x; rw [Function.mem_support]; constructor
      · intro hne; by_contra hnot; apply hne; simp only [mem_union, not_or] at hnot
        simp [ρ, hnot.1, hnot.2]
      · exact fun hx ↦ (hρ_pos_mem x hx).ne'
    rw [tsupport, hsupp, (hC₁_closed.union hC₂_closed).closure_eq]
  have hf₁_int : Integrable f₁ (sphereMeasure 2) := by
    have hbd : ∀ x : UnitSphere 2, ‖f₁ x‖ ≤ 1 / Real.pi := fun x ↦ by
      dsimp only [f₁]; by_cases hx : ⟪n.1, x.1⟫ ∈ Icc (1 / 2 : ℝ) 1
      · rw [indicator_of_mem hx, Real.norm_of_nonneg]
        · have : (3 / (4 * Real.pi) + (1 / (8 * Real.pi)) * ⟪n.1, x.1⟫) * (8 * Real.pi) ≤
              (1 / Real.pi) * (8 * Real.pi) := by
            rw [show (3 / (4 * Real.pi) + (1 / (8 * Real.pi)) * ⟪n.1, x.1⟫) * (8 * Real.pi) =
                6 + ⟪n.1, x.1⟫ by field_simp [hpi.ne']; ring,
              show (1 / Real.pi) * (8 * Real.pi) = 8 by field_simp [hpi.ne']]
            linarith [hx.2]
          exact le_of_mul_le_mul_right this (by positivity)
        · have h0 : 0 ≤ f₁ x := hC₁_eq x ▸ indicator_nonneg (fun _ _ ↦ hρ_nn _) x
          dsimp only [f₁] at h0; rwa [indicator_of_mem hx] at h0
      · rw [indicator_of_notMem hx, norm_zero]; positivity
    exact (integrable_const (1 / Real.pi)).mono'
      (((Measurable.indicator (by fun_prop) measurableSet_Icc).comp
        (continuous_const.inner continuous_subtype_val).measurable).aestronglyMeasurable)
      (ae_of_all _ hbd)
  have hf₂_int : Integrable f₂ (sphereMeasure 2) := by
    have hbd : ∀ x : UnitSphere 2, ‖f₂ x‖ ≤ 1 / Real.pi := fun x ↦ by
      dsimp only [f₂]; by_cases hx : ⟪n.1, x.1⟫ ∈ Icc (-1 : ℝ) (-(1 / 2 : ℝ))
      · rw [indicator_of_mem hx, Real.norm_of_nonneg]
        · have : (1 / (4 * Real.pi) + (1 / (8 * Real.pi)) * ⟪n.1, x.1⟫) * (8 * Real.pi) ≤
              (1 / Real.pi) * (8 * Real.pi) := by
            rw [show (1 / (4 * Real.pi) + (1 / (8 * Real.pi)) * ⟪n.1, x.1⟫) * (8 * Real.pi) =
                2 + ⟪n.1, x.1⟫ by field_simp [hpi.ne']; ring,
              show (1 / Real.pi) * (8 * Real.pi) = 8 by field_simp [hpi.ne']]
            linarith [hx.2]
          exact le_of_mul_le_mul_right this (by positivity)
        · have h0 : 0 ≤ f₂ x := hC₂_eq x ▸ indicator_nonneg (fun _ _ ↦ hρ_nn _) x
          dsimp only [f₂] at h0; rwa [indicator_of_mem hx] at h0
      · rw [indicator_of_notMem hx, norm_zero]; positivity
    exact (integrable_const (1 / Real.pi)).mono'
      (((Measurable.indicator (by fun_prop) measurableSet_Icc).comp
        (continuous_const.inner continuous_subtype_val).measurable).aestronglyMeasurable)
      (ae_of_all _ hbd)
  have hM₁_val : ∫ x in C₁, ρ x ∂sphereMeasure 2 = 27 / 32 := by
    rw [← integral_indicator hC₁_closed.measurableSet, show C₁.indicator ρ = f₁ from funext hC₁_eq]
    simpa [f₁] using (integral_unitSphere_two_inner_Icc (1 / 2) 1 (by norm_num) (by norm_num) le_rfl
      (3 / (4 * Real.pi)) (1 / (8 * Real.pi)) 0).trans (by field_simp [hpi.ne']; norm_num)
  have hM₂_val : ∫ x in C₂, ρ x ∂sphereMeasure 2 = 5 / 32 := by
    rw [← integral_indicator hC₂_closed.measurableSet, show C₂.indicator ρ = f₂ from funext hC₂_eq]
    simpa [f₂] using (integral_unitSphere_two_inner_Icc (-1) (-(1 / 2)) le_rfl (by norm_num)
      (by norm_num) (1 / (4 * Real.pi)) (1 / (8 * Real.pi)) 0).trans
      (by field_simp [hpi.ne']; norm_num)
  have hρ_int : Integrable ρ (sphereMeasure 2) := hρ_eq ▸ hf₁_int.add hf₂_int
  have hρ_mass : ∫ x, ρ x ∂sphereMeasure 2 = 1 := by
    rw [hρ_eq, integral_add hf₁_int hf₂_int]
    have h1 : ∫ x, f₁ x ∂sphereMeasure 2 = 27 / 32 :=
      (integral_congr_ae (ae_of_all _ fun x ↦ (hC₁_eq x).symm)).trans
        ((integral_indicator hC₁_closed.measurableSet).trans hM₁_val)
    have h2 : ∫ x, f₂ x ∂sphereMeasure 2 = 5 / 32 :=
      (integral_congr_ae (ae_of_all _ fun x ↦ (hC₂_eq x).symm)).trans
        ((integral_indicator hC₂_closed.measurableSet).trans hM₂_val)
    rw [h1, h2]; norm_num
  have hprob : IsProbDensity 2 ρ := ⟨hρ_int, hρ_nn, hρ_mass⟩
  have hfe : IsFiniteEnergyDensity 2 2 ρ := by
    have hbd : ∀ x : UnitSphere 2, ‖ρ x ^ 2‖ ≤ (1 / Real.pi) ^ 2 := fun x ↦ by
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      refine sq_le_sq' (by linarith [hρ_nn x, show (0 : ℝ) ≤ 1 / Real.pi by positivity]) ?_
      dsimp only [ρ]; split_ifs with h1 h2
      · have hup := (inner_unitSphere_mem_Icc n x).2
        have : (3 / (4 * Real.pi) + (1 / (8 * Real.pi)) * ⟪n.1, x.1⟫) * (8 * Real.pi) ≤
            (1 / Real.pi) * (8 * Real.pi) := by
          rw [show (3 / (4 * Real.pi) + (1 / (8 * Real.pi)) * ⟪n.1, x.1⟫) * (8 * Real.pi) =
              6 + ⟪n.1, x.1⟫ by field_simp [hpi.ne']; ring,
            show (1 / Real.pi) * (8 * Real.pi) = 8 by field_simp [hpi.ne']]; linarith
        exact le_of_mul_le_mul_right this (by positivity)
      · have : (1 / (4 * Real.pi) + (1 / (8 * Real.pi)) * ⟪n.1, x.1⟫) * (8 * Real.pi) ≤
            (1 / Real.pi) * (8 * Real.pi) := by
          change _ ≤ -(1 / 2 : ℝ) at h2
          rw [show (1 / (4 * Real.pi) + (1 / (8 * Real.pi)) * ⟪n.1, x.1⟫) * (8 * Real.pi) =
              2 + ⟪n.1, x.1⟫ by field_simp [hpi.ne']; ring,
            show (1 / Real.pi) * (8 * Real.pi) = 8 by field_simp [hpi.ne']]; linarith
        exact le_of_mul_le_mul_right this (by positivity)
      · positivity
    have h2 : (fun x : UnitSphere 2 ↦ ρ x ^ (2 : ℝ)) = fun x ↦ ρ x ^ 2 := by
      ext x; exact Real.rpow_two (ρ x)
    refine ⟨hprob, h2 ▸ (integrable_const ((1 / Real.pi) ^ 2)).mono'
      (hρ_int.aestronglyMeasurable.pow 2) (ae_of_all _ hbd)⟩
  have hcm : centerOfMass 2 ρ = (25 / 48 : ℝ) • (n : AmbientSpace 2) := by
    have hm1 : firstMoment 2 f₁ = (61 / 96 : ℝ) • (n : AmbientSpace 2) := by
      have hz : f₁ = fun x : UnitSphere 2 ↦
          (Icc (1 / 2 : ℝ) 1).indicator (fun z ↦ 3 / (4 * Real.pi) + (1 / (8 * Real.pi)) * z)
            ⟪n.1, x.1⟫ := rfl
      rw [hz, firstMoment_zonal n hf₁_int]; congr 1
      have hprod : (fun x : UnitSphere 2 ↦
          (Icc (1 / 2 : ℝ) 1).indicator (fun z ↦ 3 / (4 * Real.pi) + (1 / (8 * Real.pi)) * z)
            ⟪n.1, x.1⟫ * ⟪n.1, x.1⟫) = fun x : UnitSphere 2 ↦
          (Icc (1 / 2 : ℝ) 1).indicator
            (fun z ↦ 0 + (3 / (4 * Real.pi)) * z + (1 / (8 * Real.pi)) * z ^ 2) ⟪n.1, x.1⟫ := by
        ext x; by_cases hx : ⟪n.1, x.1⟫ ∈ Icc (1 / 2 : ℝ) 1
        · rw [indicator_of_mem hx, indicator_of_mem hx]; ring
        · rw [indicator_of_notMem hx, indicator_of_notMem hx, zero_mul]
      rw [hprod]; exact (integral_unitSphere_two_inner_Icc (1 / 2) 1 (by norm_num) (by norm_num)
        le_rfl 0 (3 / (4 * Real.pi)) (1 / (8 * Real.pi))).trans (by field_simp [hpi.ne']; norm_num)
    have hm2 : firstMoment 2 f₂ = -(11 / 96 : ℝ) • (n : AmbientSpace 2) := by
      have hz : f₂ = fun x : UnitSphere 2 ↦
          (Icc (-1 : ℝ) (-(1 / 2 : ℝ))).indicator
            (fun z ↦ 1 / (4 * Real.pi) + (1 / (8 * Real.pi)) * z) ⟪n.1, x.1⟫ := rfl
      rw [hz, firstMoment_zonal n hf₂_int]; congr 1
      have hprod : (fun x : UnitSphere 2 ↦
          (Icc (-1 : ℝ) (-(1 / 2 : ℝ))).indicator
            (fun z ↦ 1 / (4 * Real.pi) + (1 / (8 * Real.pi)) * z) ⟪n.1, x.1⟫ * ⟪n.1, x.1⟫) =
          fun x : UnitSphere 2 ↦ (Icc (-1 : ℝ) (-(1 / 2 : ℝ))).indicator
            (fun z ↦ 0 + (1 / (4 * Real.pi)) * z + (1 / (8 * Real.pi)) * z ^ 2) ⟪n.1, x.1⟫ := by
        ext x; by_cases hx : ⟪n.1, x.1⟫ ∈ Icc (-1 : ℝ) (-(1 / 2 : ℝ))
        · rw [indicator_of_mem hx, indicator_of_mem hx]; ring
        · rw [indicator_of_notMem hx, indicator_of_notMem hx, zero_mul]
      rw [hprod]; exact (integral_unitSphere_two_inner_Icc (-1) (-(1 / 2)) le_rfl (by norm_num)
        (by norm_num) 0 (1 / (4 * Real.pi)) (1 / (8 * Real.pi))).trans
        (by field_simp [hpi.ne']; norm_num)
    rw [centerOfMass_def, hρ_eq, firstMoment_add hf₁_int hf₂_int, hm1, hm2, ← add_smul]
    norm_num
  have hfv₁ : ∀ x ∈ C₁, firstVarExpr 2 2 κ ρ x = 3 / (2 * Real.pi) := fun x hx ↦ by
    rw [firstVarExpr_def, hcm, real_inner_smul_left]
    have hρx : ρ x = 3 / (4 * Real.pi) + (1 / (8 * Real.pi)) * ⟪n.1, x.1⟫ := by
      dsimp only [ρ]; rw [ite_eq_left hx]
    rw [show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one, hρx]
    dsimp only [κ]; field_simp [hpi.ne']; ring
  have hfv₂ : ∀ x ∈ C₂, firstVarExpr 2 2 κ ρ x = 1 / (2 * Real.pi) := fun x hx ↦ by
    have hx1 : x ∉ C₁ := fun h1 ↦ by
      change (1 / 2 : ℝ) ≤ _ at h1; change _ ≤ -(1 / 2 : ℝ) at hx; linarith
    rw [firstVarExpr_def, hcm, real_inner_smul_left]
    have hρx : ρ x = 1 / (4 * Real.pi) + (1 / (8 * Real.pi)) * ⟪n.1, x.1⟫ := by
      dsimp only [ρ]; rw [ite_eq_right hx1, ite_eq_left hx]
    rw [show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one, hρx]
    dsimp only [κ]; field_simp [hpi.ne']; ring
  have hC₁_pre : IsPreconnected C₁ := isPreconnected_ge_inner n (by norm_num)
  have hC₂_pre : IsPreconnected C₂ := by
    have hset : C₂ = {x : UnitSphere 2 | (1 / 2 : ℝ) ≤ ⟪((-n : UnitSphere 2) : AmbientSpace 2),
        (x : AmbientSpace 2)⟫} := by
      ext x; simp only [C₂, Set.mem_ofPred_eq, coe_neg_sphere, inner_neg_left]
      exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
    rw [hset]; exact isPreconnected_ge_inner (-n) (by norm_num)
  have hdisj : Disjoint C₁ C₂ := disjoint_left.mpr fun x h1 h2 ↦ by
    change (1 / 2 : ℝ) ≤ _ at h1; change _ ≤ -(1 / 2 : ℝ) at h2; linarith
  have hcomp₁ : ∀ y ∈ C₁, connectedComponentIn (tsupport ρ) y = C₁ := fun y hy ↦ by
    rw [htsupp]; refine Subset.antisymm ?_
      (hC₁_pre.subset_connectedComponentIn hy subset_union_left)
    rcases isPreconnected_iff_subset_of_disjoint_closed.mp
        (isPreconnected_connectedComponentIn (F := C₁ ∪ C₂) (x := y))
        C₁ C₂ hC₁_closed hC₂_closed (connectedComponentIn_subset _ _)
        (by rw [hdisj.inter_eq, inter_empty]) with hsub | hsub
    · exact hsub
    · exact absurd (hsub (mem_connectedComponentIn (Or.inl hy)))
        (disjoint_left.mp hdisj hy)
  have hcomp₂ : ∀ y ∈ C₂, connectedComponentIn (tsupport ρ) y = C₂ := fun y hy ↦ by
    rw [htsupp]; refine Subset.antisymm ?_
      (hC₂_pre.subset_connectedComponentIn hy subset_union_right)
    rcases isPreconnected_iff_subset_of_disjoint_closed.mp
        (isPreconnected_connectedComponentIn (F := C₁ ∪ C₂) (x := y))
        C₁ C₂ hC₁_closed hC₂_closed (connectedComponentIn_subset _ _)
        (by rw [hdisj.inter_eq, inter_empty]) with hsub | hsub
    · exact absurd (hsub (mem_connectedComponentIn (Or.inr hy)))
        (disjoint_right.mp hdisj hy)
    · exact hsub
  have hn1 : n ∈ C₁ := by change (1 / 2 : ℝ) ≤ ⟪n.1, n.1⟫; rw [inner_self_unitSphere]; norm_num
  have hn2 : -n ∈ C₂ := by
    change ⟪n.1, ((-n : UnitSphere 2) : AmbientSpace 2)⟫ ≤ -(1 / 2 : ℝ)
    rw [coe_neg_sphere, inner_neg_right, inner_self_unitSphere]; norm_num
  have hge : IsGeneralEquilibrium 2 2 κ ρ := by
    refine ⟨hfe, fun x hx y hy ↦ ?_⟩
    rw [htsupp] at hx; rcases hx with hx1 | hx2
    · rw [hcomp₁ x hx1] at hy; exact (hfv₁ y hy).trans (hfv₁ x hx1).symm
    · rw [hcomp₂ x hx2] at hy; exact (hfv₂ y hy).trans (hfv₂ x hx2).symm
  let Cfn : Bool → Set (UnitSphere 2) := fun b ↦ if b then C₁ else C₂
  let lamfn : Bool → ℝ := fun b ↦ if b then 3 / (2 * Real.pi) else 1 / (2 * Real.pi)
  have hunst : IsUnstable 2 2 κ ρ := by
    refine lemma_constant_lambda (d := 2) (m := 2) (κ := κ) one_lt_two hge
      (I := Bool) (C := Cfn) (lam := lamfn)
      (fun b ↦ by cases b with
        | true => exact ⟨n, htsupp ▸ Or.inl hn1, (hcomp₁ n hn1).symm⟩
        | false => exact ⟨-n, htsupp ▸ Or.inr hn2, (hcomp₂ (-n) hn2).symm⟩)
      (fun b x hx ↦ by cases b with
        | true => exact hfv₁ x hx
        | false => exact hfv₂ x hx)
      (j₁ := true) (j₂ := false)
      (by simp [Cfn, hM₁_val])
      (by simp [Cfn, hM₂_val])
      (by dsimp only [lamfn]; simp only [↓reduceIte]; intro heq
          have h1 : (3 / (2 * Real.pi)) * (2 * Real.pi) = (1 / (2 * Real.pi)) * (2 * Real.pi) :=
            congrArg (· * (2 * Real.pi)) heq
          field_simp [hpi.ne'] at h1; norm_num at h1)
  exact ⟨hge, htsupp, hcomp₁ n hn1, hcomp₂ (-n) hn2, hM₁_val, hM₂_val, hfv₁, hfv₂, hunst⟩

/-- Concrete non-vacuity witness on `UnitSphere 2` (`m = 2`, `κ = 3 / (4π)`, `lam = 4 / (5π)`)
for `lemma_support_condition`, given by a discontinuous hemisphere-cap density with constant first
variation `lam` on its support and strict inclusion in `{x | 0 ≤ κ ⟪c_ρ, x⟫ + lam}`. -/
theorem lemma_support_condition_nonvacuity_witness :
    let κ : ℝ := 3 / (4 * Real.pi)
    let lam : ℝ := 4 / (5 * Real.pi)
    let n : UnitSphere 2 := northPole 2
    let H : Set (UnitSphere 2) := {x | (0 : ℝ) ≤ ⟪(n : AmbientSpace 2), (x : AmbientSpace 2)⟫}
    let ρ : UnitSphere 2 → ℝ := H.indicator fun x ↦
      2 / (5 * Real.pi) + (1 / (5 * Real.pi)) * ⟪(n : AmbientSpace 2), x.1⟫
    IsProbDensity 2 ρ ∧
      tsupport ρ = H ∧
      (∀ x ∈ tsupport ρ, firstVarExpr 2 2 κ ρ x = lam) ∧
      (tsupport ρ ⊂ {x : UnitSphere 2 | 0 ≤ κ * ⟪centerOfMass 2 ρ, x.1⟫ + lam}) ∧
      IsUnstable 2 2 κ ρ := by
  intro κ lam n H ρ
  have hpi : 0 < Real.pi := Real.pi_pos
  let f : UnitSphere 2 → ℝ := fun x ↦
    (Icc (0 : ℝ) 1).indicator (fun z ↦ 2 / (5 * Real.pi) + (1 / (5 * Real.pi)) * z) ⟪n.1, x.1⟫
  have hH_mem : ∀ x : UnitSphere 2, x ∈ H ↔ ⟪n.1, x.1⟫ ∈ Icc (0 : ℝ) 1 :=
    fun x ↦ ⟨fun hx ↦ ⟨hx, (inner_unitSphere_mem_Icc n x).2⟩, fun hx ↦ hx.1⟩
  have hρ_eq : ρ = f := by
    ext x; dsimp only [ρ, f]
    by_cases hx : x ∈ H
    · rw [indicator_of_mem hx, indicator_of_mem ((hH_mem x).mp hx)]
    · rw [indicator_of_notMem hx, indicator_of_notMem (mt (hH_mem x).mpr hx)]
  have hρ_nn : ∀ x, 0 ≤ ρ x := fun x ↦ indicator_nonneg (fun z hz ↦ by
    change (0 : ℝ) ≤ ⟪n.1, z.1⟫ at hz
    have : 0 ≤ (2 / (5 * Real.pi) + (1 / (5 * Real.pi)) * ⟪n.1, z.1⟫) * (5 * Real.pi) := by
      nlinarith [show (2 / (5 * Real.pi) + (1 / (5 * Real.pi)) * ⟪n.1, z.1⟫) * (5 * Real.pi) =
        2 + ⟪n.1, z.1⟫ by field_simp [hpi.ne']]
    exact nonneg_of_mul_nonneg_left this (by positivity)) x
  have hρ_pos_mem : ∀ x ∈ H, 0 < ρ x := fun x hx ↦ by
    dsimp only [ρ]; rw [indicator_of_mem hx]; change (0 : ℝ) ≤ ⟪n.1, x.1⟫ at hx
    have : 0 < (2 / (5 * Real.pi) + (1 / (5 * Real.pi)) * ⟪n.1, x.1⟫) * (5 * Real.pi) := by
      nlinarith [show (2 / (5 * Real.pi) + (1 / (5 * Real.pi)) * ⟪n.1, x.1⟫) * (5 * Real.pi) =
        2 + ⟪n.1, x.1⟫ by field_simp [hpi.ne']]
    exact pos_of_mul_pos_left this (by positivity)
  have hH_closed : IsClosed H := isClosed_le continuous_const
    (continuous_const.inner continuous_subtype_val)
  have htsupp : tsupport ρ = H := by
    have hsupp : Function.support ρ = H := by
      ext x; rw [Function.mem_support]; constructor
      · intro hne; by_contra hx; exact hne (indicator_of_notMem hx _)
      · exact fun hx ↦ (hρ_pos_mem x hx).ne'
    rw [tsupport, hsupp, hH_closed.closure_eq]
  have hf_int : Integrable f (sphereMeasure 2) := by
    have hbd : ∀ x : UnitSphere 2, ‖f x‖ ≤ 3 / (5 * Real.pi) := fun x ↦ by
      dsimp only [f]; by_cases hx : ⟪n.1, x.1⟫ ∈ Icc (0 : ℝ) 1
      · rw [indicator_of_mem hx, Real.norm_of_nonneg]
        · have : (2 / (5 * Real.pi) + (1 / (5 * Real.pi)) * ⟪n.1, x.1⟫) * (5 * Real.pi) ≤
              (3 / (5 * Real.pi)) * (5 * Real.pi) := by
            rw [show (2 / (5 * Real.pi) + (1 / (5 * Real.pi)) * ⟪n.1, x.1⟫) * (5 * Real.pi) =
                2 + ⟪n.1, x.1⟫ by field_simp [hpi.ne'],
              show (3 / (5 * Real.pi)) * (5 * Real.pi) = 3 by field_simp [hpi.ne']]; linarith [hx.2]
          exact le_of_mul_le_mul_right this (by positivity)
        · have h0 : 0 ≤ f x := hρ_eq ▸ hρ_nn x
          dsimp only [f] at h0; rwa [indicator_of_mem hx] at h0
      · rw [indicator_of_notMem hx, norm_zero]; positivity
    exact (integrable_const (3 / (5 * Real.pi))).mono'
      (((Measurable.indicator (by fun_prop) measurableSet_Icc).comp
        (continuous_const.inner continuous_subtype_val).measurable).aestronglyMeasurable)
      (ae_of_all _ hbd)
  have hρ_int : Integrable ρ (sphereMeasure 2) := hρ_eq ▸ hf_int
  have hρ_mass : ∫ x, ρ x ∂sphereMeasure 2 = 1 := by
    rw [hρ_eq]; simpa [f] using (integral_unitSphere_two_inner_Icc 0 1 (by norm_num) zero_le_one
      le_rfl (2 / (5 * Real.pi)) (1 / (5 * Real.pi)) 0).trans (by field_simp [hpi.ne']; norm_num)
  have hprob : IsProbDensity 2 ρ := ⟨hρ_int, hρ_nn, hρ_mass⟩
  have hcm : centerOfMass 2 ρ = (8 / 15 : ℝ) • (n : AmbientSpace 2) := by
    rw [centerOfMass_def, hρ_eq, show f = fun x : UnitSphere 2 ↦
      (Icc (0 : ℝ) 1).indicator (fun z ↦ 2 / (5 * Real.pi) + (1 / (5 * Real.pi)) * z)
        ⟪n.1, x.1⟫ from rfl, firstMoment_zonal n hf_int]
    congr 1
    have hprod : (fun x : UnitSphere 2 ↦
        (Icc (0 : ℝ) 1).indicator (fun z ↦ 2 / (5 * Real.pi) + (1 / (5 * Real.pi)) * z)
          ⟪n.1, x.1⟫ * ⟪n.1, x.1⟫) = fun x : UnitSphere 2 ↦
        (Icc (0 : ℝ) 1).indicator
          (fun z ↦ 0 + (2 / (5 * Real.pi)) * z + (1 / (5 * Real.pi)) * z ^ 2) ⟪n.1, x.1⟫ := by
      ext x; by_cases hx : ⟪n.1, x.1⟫ ∈ Icc (0 : ℝ) 1
      · rw [indicator_of_mem hx, indicator_of_mem hx]; ring
      · rw [indicator_of_notMem hx, indicator_of_notMem hx, zero_mul]
    rw [hprod]; exact (integral_unitSphere_two_inner_Icc 0 1 (by norm_num) zero_le_one le_rfl 0
      (2 / (5 * Real.pi)) (1 / (5 * Real.pi))).trans (by field_simp [hpi.ne']; norm_num)
  have hfv : ∀ x ∈ tsupport ρ, firstVarExpr 2 2 κ ρ x = lam := fun x hx ↦ by
    rw [htsupp] at hx; rw [firstVarExpr_def, hcm, real_inner_smul_left]
    have hρx : ρ x = 2 / (5 * Real.pi) + (1 / (5 * Real.pi)) * ⟪n.1, x.1⟫ := indicator_of_mem hx _
    rw [show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one, hρx]
    dsimp only [κ, lam]; field_simp [hpi.ne']; ring
  have hss : tsupport ρ ⊂ {x : UnitSphere 2 | 0 ≤ κ * ⟪centerOfMass 2 ρ, x.1⟫ + lam} := by
    refine ⟨tsupport_subset_nonneg_sublevel one_lt_two hprob hfv, ?_⟩
    intro hsub
    have hmem : -n ∈ tsupport ρ := hsub <| by
      simp only [Set.mem_ofPred_eq, hcm, coe_neg_sphere, real_inner_smul_left, inner_neg_right,
        inner_self_unitSphere]
      have : 0 ≤ (κ * ((8 / 15 : ℝ) * (-1)) + lam) * (5 * Real.pi) := by
        dsimp only [κ, lam]; field_simp [hpi.ne']; norm_num
      exact nonneg_of_mul_nonneg_left this (by positivity)
    rw [htsupp] at hmem
    change (0 : ℝ) ≤ ⟪n.1, ((-n : UnitSphere 2) : AmbientSpace 2)⟫ at hmem
    rw [coe_neg_sphere, inner_neg_right, inner_self_unitSphere] at hmem; norm_num at hmem
  exact ⟨hprob, htsupp, hfv, hss, lemma_support_condition (by decide) one_lt_two hprob hfv hss⟩

end Papers.arxiv_2608_26415
