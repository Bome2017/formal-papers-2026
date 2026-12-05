module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andre Bertolace, Konstantinos Gatsis,
   Kostas Margellos, "Transport, Entropy, and the Cost of Dependence: Maximum Conditional
   Entropy under Transport Constraints", arXiv:2611.12752 (v1),
   https://arxiv.org/abs/2611.12752. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2611_12752.Defs

import Mathlib.Analysis.Normed.Module.WeakDual
import Mathlib.MeasureTheory.Measure.FiniteMeasure
import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.Topology.Sion
import TauCeti.InformationTheory.KullbackLeibler.Tilted
import TauCeti.InformationTheory.KullbackLeibler.Variational
import TauCeti.MeasureTheory.Measure.LowerSemicontinuousLintegral
import TauCeti.MeasureTheory.OptimalTransport.Compactness

/-!
# W-MEP Primal Attainment and Strong Duality

Primal attainment and strong duality for W-MEP (`proposition:WMEP`) and Lipschitz-potential
`W₁`-MEP (`corollary:WMEP1`), proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real InformationTheory Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2611_12752

variable {d : ℕ}

/-- Dual objective for W-MEP:
`log (∫ v, exp (-φ v)) - ∫ x, φ^{c_α}(x) ∂μ + α * ζ ^ p`. -/
def wmepDualObj (μ : Measure (Fin d → ℝ)) (p ζ α : ℝ)
    (φ : (Fin d → ℝ) → ℝ) : ℝ :=
  Real.log (∫ v : Fin d → ℝ, Real.exp (-φ v)) -
    ∫ x, cAlphaTransform p α φ x ∂μ + α * ζ ^ p

theorem wmepDualObj_def (μ : Measure (Fin d → ℝ)) (p ζ α : ℝ)
    (φ : (Fin d → ℝ) → ℝ) :
    wmepDualObj μ p ζ α φ =
      Real.log (∫ v : Fin d → ℝ, Real.exp (-φ v)) -
        ∫ x, cAlphaTransform p α φ x ∂μ + α * ζ ^ p := by
  rw [wmepDualObj]

@[simp] theorem wmepDualObj_apply (μ : Measure (Fin d → ℝ)) (p ζ α : ℝ)
    (φ : (Fin d → ℝ) → ℝ) :
    wmepDualObj μ p ζ α φ =
      Real.log (∫ v : Fin d → ℝ, Real.exp (-φ v)) -
        ∫ x, cAlphaTransform p α φ x ∂μ + α * ζ ^ p := by
  rw [wmepDualObj]

/-- Admissibility predicate for a W-MEP dual potential `φ` at multiplier `α` and nominal `μ`. -/
def WMEPAdmissible (μ : Measure (Fin d → ℝ)) (p α : ℝ)
    (φ : (Fin d → ℝ) → ℝ) : Prop :=
  Measurable φ ∧
    Integrable (fun v ↦ Real.exp (-φ v)) volume ∧
    (∀ᵐ x ∂μ, BddBelow (Set.range fun v ↦ α * lpVecNormPow p (x - v) - φ v)) ∧
    Integrable (cAlphaTransform p α φ) μ

theorem wmepAdmissible_def (μ : Measure (Fin d → ℝ)) (p α : ℝ) (φ : (Fin d → ℝ) → ℝ) :
    WMEPAdmissible μ p α φ ↔
      Measurable φ ∧
        Integrable (fun v ↦ Real.exp (-φ v)) volume ∧
        (∀ᵐ x ∂μ, BddBelow (Set.range fun v ↦ α * lpVecNormPow p (x - v) - φ v)) ∧
        Integrable (cAlphaTransform p α φ) μ := by
  rw [WMEPAdmissible]

@[simp] theorem wmepAdmissible_iff {μ : Measure (Fin d → ℝ)} {p α : ℝ}
    {φ : (Fin d → ℝ) → ℝ} :
    WMEPAdmissible μ p α φ ↔
      Measurable φ ∧
        Integrable (fun v ↦ Real.exp (-φ v)) volume ∧
        (∀ᵐ x ∂μ, BddBelow (Set.range fun v ↦ α * lpVecNormPow p (x - v) - φ v)) ∧
        Integrable (cAlphaTransform p α φ) μ := by
  rw [WMEPAdmissible]

/-- Wasserstein-feasible probability measures `WassFeasible μ p ζ` viewed inside
`ProbabilityMeasure (Fin d → ℝ)`. -/
def wassFeasibleProba (μ : Measure (Fin d → ℝ)) (p ζ : ℝ) :
    Set (ProbabilityMeasure (Fin d → ℝ)) :=
  {ν | (ν : Measure (Fin d → ℝ)) ∈ WassFeasible μ p ζ}

theorem wassFeasibleProba_def (μ : Measure (Fin d → ℝ)) (p ζ : ℝ) :
    wassFeasibleProba μ p ζ =
      {ν : ProbabilityMeasure (Fin d → ℝ) | (ν : Measure (Fin d → ℝ)) ∈ WassFeasible μ p ζ} := by
  rw [wassFeasibleProba]

@[simp] theorem mem_wassFeasibleProba_iff {μ : Measure (Fin d → ℝ)} {p ζ : ℝ}
    {ν : ProbabilityMeasure (Fin d → ℝ)} :
    ν ∈ wassFeasibleProba μ p ζ ↔ (ν : Measure (Fin d → ℝ)) ∈ WassFeasible μ p ζ := by
  rw [wassFeasibleProba]; rfl

section WassersteinBallCompactness

theorem mem_wassFeasibleProba_self {p ζ : ℝ} (hp : 1 ≤ p) {μ : Measure (Fin d → ℝ)}
    (hμ : HasLpMoment p μ) :
    (⟨μ, hμ.isProbabilityMeasure⟩ : ProbabilityMeasure (Fin d → ℝ)) ∈
      wassFeasibleProba μ p ζ := by
  have hq : 1 ≤ ENNReal.ofReal p := by simpa using ENNReal.ofReal_le_ofReal hp
  let _ : Fact (1 ≤ ENNReal.ofReal p) := ⟨hq⟩
  refine mem_wassFeasibleProba_iff.mpr (mem_wassFeasible_iff.mpr ⟨hμ, ?_⟩)
  change wpDist p μ μ ≤ ENNReal.ofReal ζ
  rw [wpDist_def, TauCeti.wassersteinEDist_self]
  exact zero_le

theorem wassFeasibleProba_nonempty {p ζ : ℝ} (hp : 1 ≤ p) {μ : Measure (Fin d → ℝ)}
    (hμ : HasLpMoment p μ) : (wassFeasibleProba μ p ζ).Nonempty :=
  ⟨⟨μ, hμ.isProbabilityMeasure⟩, mem_wassFeasibleProba_self hp hμ⟩

private theorem wpDist_rpow_convex_comb_le {p a b : ℝ} (hp : 1 ≤ p)
    {μ ν₁ ν₂ : Measure (Fin d → ℝ)} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν₁] [IsProbabilityMeasure ν₂]
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    wpDist p μ (ENNReal.ofReal a • ν₁ + ENNReal.ofReal b • ν₂) ^ p ≤
      ENNReal.ofReal a * wpDist p μ ν₁ ^ p + ENNReal.ofReal b * wpDist p μ ν₂ ^ p := by
  have habE : ENNReal.ofReal a + ENNReal.ofReal b = 1 := by
    rw [← ENNReal.ofReal_add ha hb, hab, ENNReal.ofReal_one]
  obtain ⟨γ₁, hγ₁, hγ₁_opt⟩ := exists_optimal_coupling_fin hp (μ := μ) (ν := ν₁)
  obtain ⟨γ₂, hγ₂, hγ₂_opt⟩ := exists_optimal_coupling_fin hp (μ := μ) (ν := ν₂)
  let γ : Measure ((Fin d → ℝ) × (Fin d → ℝ)) := ENNReal.ofReal a • γ₁ + ENNReal.ofReal b • γ₂
  have hγ : TauCeti.IsCoupling γ μ (ENNReal.ofReal a • ν₁ + ENNReal.ofReal b • ν₂) := by
    constructor
    · rw [Measure.fst, Measure.map_add _ _ measurable_fst,
        Measure.map_smul _ measurable_fst.aemeasurable,
        Measure.map_smul _ measurable_fst.aemeasurable,
        ← Measure.fst, ← Measure.fst,
        hγ₁.fst_eq, hγ₂.fst_eq, ← add_smul, habE, one_smul]
    · rw [Measure.snd, Measure.map_add _ _ measurable_snd,
        Measure.map_smul _ measurable_snd.aemeasurable,
        Measure.map_smul _ measurable_snd.aemeasurable,
        ← Measure.snd, ← Measure.snd,
        hγ₁.snd_eq, hγ₂.snd_eq]
  rw [wpDist_rpow_eq_transportCost hp]
  refine (TauCeti.transportCost_le_lintegral hγ _).trans_eq ?_
  dsimp only [γ]
  rw [lintegral_add_measure, lintegral_smul_measure, lintegral_smul_measure,
    smul_eq_mul, smul_eq_mul, hγ₁_opt, hγ₂_opt]

theorem convex_wassFeasible_measure {p ζ a b : ℝ} (hp : 1 ≤ p)
    {μ ν₁ ν₂ : Measure (Fin d → ℝ)} (hμ : HasLpMoment p μ)
    (hν₁ : ν₁ ∈ WassFeasible μ p ζ) (hν₂ : ν₂ ∈ WassFeasible μ p ζ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    ENNReal.ofReal a • ν₁ + ENNReal.ofReal b • ν₂ ∈ WassFeasible μ p ζ := by
  have hp0 : 0 < p := by linarith
  obtain ⟨hν₁_mom, hν₁_w⟩ := mem_wassFeasible_iff.mp hν₁
  obtain ⟨hν₂_mom, hν₂_w⟩ := mem_wassFeasible_iff.mp hν₂
  have hμP : IsProbabilityMeasure μ := hμ.isProbabilityMeasure
  have hν₁P : IsProbabilityMeasure ν₁ := hν₁_mom.isProbabilityMeasure
  have hν₂P : IsProbabilityMeasure ν₂ := hν₂_mom.isProbabilityMeasure
  have habE : ENNReal.ofReal a + ENNReal.ofReal b = 1 := by
    rw [← ENNReal.ofReal_add ha hb, hab, ENNReal.ofReal_one]
  let ν : Measure (Fin d → ℝ) := ENNReal.ofReal a • ν₁ + ENNReal.ofReal b • ν₂
  have hνP : IsProbabilityMeasure ν := ⟨by simp [ν, habE]⟩
  have hν_mom : HasLpMoment p ν :=
    hasLpMoment_iff.mpr ⟨hνP,
      (hν₁_mom.integrable_lpVecNormPow.smul_measure ENNReal.ofReal_ne_top).add_measure
        (hν₂_mom.integrable_lpVecNormPow.smul_measure ENNReal.ofReal_ne_top)⟩
  refine mem_wassFeasible_iff.mpr ⟨hν_mom, (ENNReal.rpow_le_rpow_iff hp0).mp ?_⟩
  calc wpDist p μ ν ^ p
      ≤ ENNReal.ofReal a * wpDist p μ ν₁ ^ p + ENNReal.ofReal b * wpDist p μ ν₂ ^ p :=
        wpDist_rpow_convex_comb_le hp ha hb hab
    _ ≤ ENNReal.ofReal a * ENNReal.ofReal ζ ^ p + ENNReal.ofReal b * ENNReal.ofReal ζ ^ p :=
        add_le_add (mul_le_mul_of_nonneg_left (ENNReal.rpow_le_rpow hν₁_w hp0.le) zero_le)
          (mul_le_mul_of_nonneg_left (ENNReal.rpow_le_rpow hν₂_w hp0.le) zero_le)
    _ = (ENNReal.ofReal a + ENNReal.ofReal b) * ENNReal.ofReal ζ ^ p := (add_mul _ _ _).symm
    _ = ENNReal.ofReal ζ ^ p := by rw [habE, one_mul]

private theorem lpVecNormPow_one_le_lpVecNormPow_add {p : ℝ} (hp : 1 ≤ p) (x : Fin d → ℝ) :
    lpVecNormPow 1 x ≤ lpVecNormPow p x + (d : ℝ) := by
  simp only [lpVecNormPow_def]
  have hterm : ∀ i : Fin d, |x i| ^ (1 : ℝ) ≤ |x i| ^ p + 1 := fun i ↦ by
    rw [Real.rpow_one]
    rcases le_or_gt |x i| 1 with hle | hgt
    · linarith [Real.rpow_nonneg (abs_nonneg (x i)) p]
    · have hpow := Real.rpow_le_rpow_of_exponent_le hgt.le hp
      rw [Real.rpow_one] at hpow
      linarith
  calc ∑ i : Fin d, |x i| ^ (1 : ℝ) ≤ ∑ i : Fin d, (|x i| ^ p + 1) :=
        Finset.sum_le_sum fun i _ ↦ hterm i
    _ = (∑ i : Fin d, |x i| ^ p) + (d : ℝ) := by simp [Finset.sum_add_distrib]

private theorem integrable_lpVecNormPow_one_of_hasLpMoment {p : ℝ} (hp : 1 ≤ p)
    {ν : Measure (Fin d → ℝ)} (hν : HasLpMoment p ν) :
    Integrable (lpVecNormPow 1) ν := by
  have hνP : IsProbabilityMeasure ν := hν.isProbabilityMeasure
  refine (hν.integrable_lpVecNormPow.add (integrable_const (d : ℝ))).mono'
    (measurable_lpVecNormPow 1).aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
  rw [Real.norm_of_nonneg (lpVecNormPow_nonneg 1 _)]
  exact lpVecNormPow_one_le_lpVecNormPow_add hp x

theorem lpVecNormPow_one_le_of_mem_wassFeasible {p ζ : ℝ} (hp : 1 ≤ p) (hζ : 0 ≤ ζ)
    {μ ν : Measure (Fin d → ℝ)} (hμ : HasLpMoment p μ) (hν : ν ∈ WassFeasible μ p ζ) :
    Integrable (lpVecNormPow 1) ν ∧
      ∫ v, lpVecNormPow 1 v ∂ν ≤
        (2 : ℝ) ^ p * (ζ ^ p + ∫ x, lpVecNormPow p x ∂μ) + (d : ℝ) := by
  have hp0 : 0 ≤ p := by linarith
  obtain ⟨hν_mom, hν_w⟩ := mem_wassFeasible_iff.mp hν
  have hμP : IsProbabilityMeasure μ := hμ.isProbabilityMeasure
  have hνP : IsProbabilityMeasure ν := hν_mom.isProbabilityMeasure
  have h1_int := integrable_lpVecNormPow_one_of_hasLpMoment hp hν_mom
  refine ⟨h1_int, ?_⟩
  obtain ⟨γ, hγ, hγ_opt⟩ := exists_optimal_coupling_fin hp (μ := μ) (ν := ν)
  have hγP : IsProbabilityMeasure γ := hγ.isProbabilityMeasure
  have hsub_int := integrable_lpVecNormPow_sub_of_coupling hp0 hγ hμ hν_mom
  have hcost_le : ∫ z, lpVecNormPow p (z.1 - z.2) ∂γ ≤ ζ ^ p := by
    refine (ENNReal.ofReal_le_ofReal_iff (Real.rpow_nonneg hζ p)).mp ?_
    rw [ofReal_integral_eq_lintegral_ofReal hsub_int
      (ae_of_all _ fun _ ↦ lpVecNormPow_nonneg p _), hγ_opt,
      ← ENNReal.ofReal_rpow_of_nonneg hζ hp0]
    exact ENNReal.rpow_le_rpow hν_w hp0
  have hfst_int : Integrable (fun z : (Fin d → ℝ) × (Fin d → ℝ) ↦ lpVecNormPow p z.1) γ :=
    (integrable_map_measure (measurable_lpVecNormPow p).aestronglyMeasurable
      measurable_fst.aemeasurable).mp
      (by change Integrable _ γ.fst; rw [hγ.fst_eq]; exact hμ.integrable_lpVecNormPow)
  have hsnd_int : Integrable (fun z : (Fin d → ℝ) × (Fin d → ℝ) ↦ lpVecNormPow p z.2) γ :=
    (integrable_map_measure (measurable_lpVecNormPow p).aestronglyMeasurable
      measurable_snd.aemeasurable).mp
      (by change Integrable _ γ.snd; rw [hγ.snd_eq]; exact hν_mom.integrable_lpVecNormPow)
  have hfst_eq : ∫ z, lpVecNormPow p z.1 ∂γ = ∫ x, lpVecNormPow p x ∂μ := by
    have h := integral_map (μ := γ) measurable_fst.aemeasurable
      (measurable_lpVecNormPow p).aestronglyMeasurable
    change ∫ x, lpVecNormPow p x ∂γ.fst = _ at h; rw [hγ.fst_eq] at h; exact h.symm
  have hsnd_eq : ∫ z, lpVecNormPow p z.2 ∂γ = ∫ v, lpVecNormPow p v ∂ν := by
    have h := integral_map (μ := γ) measurable_snd.aemeasurable
      (measurable_lpVecNormPow p).aestronglyMeasurable
    change ∫ v, lpVecNormPow p v ∂γ.snd = _ at h; rw [hγ.snd_eq] at h; exact h.symm
  have hp_le : ∫ v, lpVecNormPow p v ∂ν ≤ (2 : ℝ) ^ p * (ζ ^ p + ∫ x, lpVecNormPow p x ∂μ) := by
    rw [← hsnd_eq]
    calc ∫ z, lpVecNormPow p z.2 ∂γ
        ≤ ∫ z, (2 : ℝ) ^ p * (lpVecNormPow p (z.1 - z.2) + lpVecNormPow p z.1) ∂γ :=
          integral_mono hsnd_int ((hsub_int.add hfst_int).const_mul _) fun z ↦ by
            rw [← lpVecNormPow_sub_comm p z.2 z.1]
            simpa [sub_add_cancel] using lpVecNormPow_add_le hp0 (z.2 - z.1) z.1
      _ = (2 : ℝ) ^ p * (∫ z, lpVecNormPow p (z.1 - z.2) ∂γ + ∫ z, lpVecNormPow p z.1 ∂γ) := by
          rw [integral_const_mul, integral_add hsub_int hfst_int]
      _ ≤ (2 : ℝ) ^ p * (ζ ^ p + ∫ x, lpVecNormPow p x ∂μ) := by
          rw [hfst_eq]; exact mul_le_mul_of_nonneg_left (add_le_add hcost_le le_rfl) (by positivity)
  have h1_le_p : ∫ v, lpVecNormPow 1 v ∂ν ≤ ∫ v, lpVecNormPow p v ∂ν + (d : ℝ) := by
    calc ∫ v, lpVecNormPow 1 v ∂ν
        ≤ ∫ v, (lpVecNormPow p v + (d : ℝ)) ∂ν :=
          integral_mono h1_int (hν_mom.integrable_lpVecNormPow.add (integrable_const _))
            (lpVecNormPow_one_le_lpVecNormPow_add hp)
      _ = ∫ v, lpVecNormPow p v ∂ν + (d : ℝ) := by
          rw [integral_add hν_mom.integrable_lpVecNormPow (integrable_const _),
            integral_const]; simp
  linarith

theorem isTightMeasureSet_wassFeasible {p ζ : ℝ} (hp : 1 ≤ p) (hζ : 0 ≤ ζ)
    {μ : Measure (Fin d → ℝ)} (hμ : HasLpMoment p μ) :
    IsTightMeasureSet {ν : Measure (Fin d → ℝ) | ν ∈ WassFeasible μ p ζ} := by
  rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le]
  intro ε hε
  rcases eq_or_ne ε ⊤ with rfl | hεtop
  · exact ⟨∅, isCompact_empty, fun _ _ ↦ le_top⟩
  have hδ : 0 < ε.toReal := ENNReal.toReal_pos hε.ne' hεtop
  set C₁ : ℝ := (2 : ℝ) ^ p * (ζ ^ p + ∫ x, lpVecNormPow p x ∂μ) + (d : ℝ)
  have hC₁_nn : 0 ≤ C₁ := by
    have h1 : 0 ≤ ∫ x, lpVecNormPow p x ∂μ := integral_nonneg fun _ ↦ lpVecNormPow_nonneg p _
    positivity
  set R : ℝ := (C₁ + 1) / ε.toReal
  have hR_pos : 0 < R := by positivity
  let K : Set (Fin d → ℝ) := Set.pi Set.univ fun _ : Fin d ↦ Set.Icc (-R) R
  refine ⟨K, isCompact_univ_pi fun _ ↦ isCompact_Icc, fun ν hν ↦ ?_⟩
  obtain ⟨h1_int, h1_le⟩ := lpVecNormPow_one_le_of_mem_wassFeasible hp hζ hμ hν
  have hsub : Kᶜ ⊆ {v : Fin d → ℝ | ENNReal.ofReal R ≤ ENNReal.ofReal (lpVecNormPow 1 v)} := by
    intro v hv
    simp only [K, Set.mem_compl_iff, Set.mem_pi, Set.mem_univ, Set.mem_Icc,
      forall_const, not_forall] at hv
    obtain ⟨i, hi⟩ := hv
    have habs : R ≤ |v i| := by
      rcases lt_or_ge (v i) (-R) with hlt | hge
      · rw [abs_of_neg (by linarith)]; linarith
      · have hgt : R < v i := by by_contra hle; exact hi ⟨hge, not_lt.mp hle⟩
        rw [abs_of_pos (by linarith)]; linarith
    exact ENNReal.ofReal_le_ofReal (by
      rw [lpVecNormPow_eq_sum_abs]
      exact habs.trans (Finset.single_le_sum (f := fun j ↦ |v j|)
        (fun j _ ↦ abs_nonneg (v j)) (Finset.mem_univ i)))
  have hmul : ENNReal.ofReal R * ν Kᶜ ≤ ENNReal.ofReal R * ε := by
    calc ENNReal.ofReal R * ν Kᶜ
        ≤ ENNReal.ofReal R *
            ν {v : Fin d → ℝ | ENNReal.ofReal R ≤ ENNReal.ofReal (lpVecNormPow 1 v)} :=
          mul_le_mul_of_nonneg_left (measure_mono hsub) zero_le
      _ ≤ ∫⁻ v, ENNReal.ofReal (lpVecNormPow 1 v) ∂ν :=
          mul_meas_ge_le_lintegral₀ ((measurable_lpVecNormPow 1).ennreal_ofReal.aemeasurable) _
      _ = ENNReal.ofReal (∫ v, lpVecNormPow 1 v ∂ν) :=
          (ofReal_integral_eq_lintegral_ofReal h1_int
            (ae_of_all _ fun _ ↦ lpVecNormPow_nonneg 1 _)).symm
      _ ≤ ENNReal.ofReal (C₁ + 1) := ENNReal.ofReal_le_ofReal (by linarith)
      _ = ENNReal.ofReal (R * ε.toReal) := by congr 1; simp only [R]; field_simp [hδ.ne']
      _ = ENNReal.ofReal R * ε := by rw [ENNReal.ofReal_mul hR_pos.le, ENNReal.ofReal_toReal hεtop]
  exact (ENNReal.mul_le_mul_iff_right (ENNReal.ofReal_pos.mpr hR_pos).ne'
    ENNReal.ofReal_ne_top).mp hmul

theorem isClosed_wassFeasibleProba {p ζ : ℝ} (hp : 1 ≤ p) (hζ : 0 ≤ ζ)
    {μ : Measure (Fin d → ℝ)} (hμ : HasLpMoment p μ) :
    IsClosed (wassFeasibleProba μ p ζ) := by
  have hp0 : 0 < p := by linarith
  have hμP : IsProbabilityMeasure μ := hμ.isProbabilityMeasure
  rw [isClosed_iff_clusterPt]
  intro ν hcl
  let S : Set (ProbabilityMeasure (Fin d → ℝ)) := wassFeasibleProba μ p ζ
  let l : Filter (ProbabilityMeasure (Fin d → ℝ)) := 𝓝[S] ν
  have hl_ne : l.NeBot := hcl
  let μP : ProbabilityMeasure (Fin d → ℝ) := ⟨μ, hμP⟩
  let γs : ProbabilityMeasure (Fin d → ℝ) → ProbabilityMeasure ((Fin d → ℝ) × (Fin d → ℝ)) :=
    fun ρ ↦
      let h := exists_optimal_coupling_fin hp (μ := μ) (ν := (ρ : Measure (Fin d → ℝ)))
      ⟨Classical.choose h, (Classical.choose_spec h).1.isProbabilityMeasure⟩
  have hγ_coup : ∀ ρ : ProbabilityMeasure (Fin d → ℝ),
      TauCeti.IsCoupling (γs ρ : Measure ((Fin d → ℝ) × (Fin d → ℝ)))
        (μP : Measure (Fin d → ℝ)) (ρ : Measure (Fin d → ℝ)) := fun ρ ↦ by
    simpa [γs, μP] using (Classical.choose_spec (exists_optimal_coupling_fin hp (μ := μ)
      (ν := (ρ : Measure (Fin d → ℝ))))).1
  have hγ_opt : ∀ ρ : ProbabilityMeasure (Fin d → ℝ),
      ∫⁻ z, ENNReal.ofReal (lpVecNormPow p (z.1 - z.2))
          ∂(γs ρ : Measure ((Fin d → ℝ) × (Fin d → ℝ))) =
        wpDist p μ (ρ : Measure (Fin d → ℝ)) ^ p := fun ρ ↦ by
    simpa [γs] using (Classical.choose_spec (exists_optimal_coupling_fin hp (μ := μ)
      (ν := (ρ : Measure (Fin d → ℝ))))).2
  have hμ_tight : ∃ s ∈ l, IsTightMeasureSet ((fun _ : ProbabilityMeasure (Fin d → ℝ) ↦
      (μP : Measure (Fin d → ℝ))) '' s) :=
    ⟨S, self_mem_nhdsWithin, (isTightMeasureSet_singleton (μ := μ)).subset
      (by rintro _ ⟨_, _, rfl⟩; rfl)⟩
  have hν_tight : ∃ s ∈ l, IsTightMeasureSet ((fun ρ : ProbabilityMeasure (Fin d → ℝ) ↦
      (ρ : Measure (Fin d → ℝ))) '' s) :=
    ⟨S, self_mem_nhdsWithin, (isTightMeasureSet_wassFeasible hp hζ hμ).subset
      (by rintro _ ⟨ρ, hρ, rfl⟩; exact mem_wassFeasibleProba_iff.mp hρ)⟩
  obtain ⟨l'', γ₀, hl''_ne, hl''_le, hγ_tend, hγ₀_coup⟩ :=
    TauCeti.exists_isCoupling_tendsto_of_isTightMeasureSet hμ_tight hν_tight
      tendsto_const_nhds (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id)
      (Filter.Eventually.of_forall hγ_coup)
  let c : (Fin d → ℝ) × (Fin d → ℝ) → ℝ≥0∞ :=
    fun z ↦ ENNReal.ofReal (lpVecNormPow p (z.1 - z.2))
  have hc_cont : Continuous c :=
    ENNReal.continuous_ofReal.comp
      ((continuous_lpVecNormPow p hp0.le).comp (continuous_fst.sub continuous_snd))
  have hliminf := TauCeti.le_liminf_lintegral_of_tendsto_probabilityMeasure
    hc_cont.lowerSemicontinuous hγ_tend
  have hfreq : ∃ᶠ ρ in l'',
      ∫⁻ z, c z ∂(γs ρ : Measure ((Fin d → ℝ) × (Fin d → ℝ))) ≤ ENNReal.ofReal ζ ^ p :=
    (show ∀ᶠ ρ in l'', ρ ∈ S from hl''_le self_mem_nhdsWithin).frequently.mono fun ρ hρ ↦ by
      change ∫⁻ z : (Fin d → ℝ) × (Fin d → ℝ),
        ENNReal.ofReal (lpVecNormPow p (z.1 - z.2))
          ∂(γs ρ : Measure ((Fin d → ℝ) × (Fin d → ℝ))) ≤ _
      rw [hγ_opt ρ]
      exact ENNReal.rpow_le_rpow
        (mem_wassFeasible_iff.mp (mem_wassFeasibleProba_iff.mp hρ)).2 hp0.le
  have hcost : ∫⁻ z, c z ∂(γ₀ : Measure ((Fin d → ℝ) × (Fin d → ℝ))) ≤ ENNReal.ofReal ζ ^ p :=
    hliminf.trans (Filter.liminf_le_of_frequently_le' hfreq)
  have hw : wpDist p μ (ν : Measure (Fin d → ℝ)) ≤ ENNReal.ofReal ζ := by
    refine (ENNReal.rpow_le_rpow_iff hp0).mp ?_
    rw [wpDist_rpow_eq_transportCost hp]
    exact (TauCeti.transportCost_le_lintegral hγ₀_coup _).trans hcost
  have hsub_int : Integrable (fun z : (Fin d → ℝ) × (Fin d → ℝ) ↦
      lpVecNormPow p (z.1 - z.2)) (γ₀ : Measure ((Fin d → ℝ) × (Fin d → ℝ))) := by
    refine ⟨((measurable_lpVecNormPow p).comp
      (measurable_fst.sub measurable_snd)).aestronglyMeasurable, ?_⟩
    refine lt_of_eq_of_lt (lintegral_congr fun z ↦
      Real.eNorm_eq_ofReal (lpVecNormPow_nonneg p _)) ?_
    exact hcost.trans_lt (ENNReal.rpow_lt_top_of_nonneg hp0.le ENNReal.ofReal_ne_top)
  have hfst_int : Integrable (fun z : (Fin d → ℝ) × (Fin d → ℝ) ↦ lpVecNormPow p z.1)
      (γ₀ : Measure ((Fin d → ℝ) × (Fin d → ℝ))) :=
    (integrable_map_measure (measurable_lpVecNormPow p).aestronglyMeasurable
      measurable_fst.aemeasurable).mp (by
        change Integrable _ (γ₀ : Measure ((Fin d → ℝ) × (Fin d → ℝ))).fst
        rw [hγ₀_coup.fst_eq]; exact hμ.integrable_lpVecNormPow)
  have hν_mom : HasLpMoment p (ν : Measure (Fin d → ℝ)) := by
    refine hasLpMoment_iff.mpr ⟨ν.prop, ?_⟩
    rw [← hγ₀_coup.snd_eq, Measure.snd]
    refine (integrable_map_measure (measurable_lpVecNormPow p).aestronglyMeasurable
      measurable_snd.aemeasurable).mpr
      (((hsub_int.add hfst_int).const_mul ((2 : ℝ) ^ p)).mono'
        ((measurable_lpVecNormPow p).comp measurable_snd).aestronglyMeasurable
        (ae_of_all _ fun z ↦ by
          dsimp only [Function.comp_apply, Pi.add_apply]
          rw [Real.norm_of_nonneg (lpVecNormPow_nonneg p _), ← lpVecNormPow_sub_comm p z.2 z.1]
          simpa [sub_add_cancel] using lpVecNormPow_add_le hp0.le (z.2 - z.1) z.1))
  exact mem_wassFeasibleProba_iff.mpr (mem_wassFeasible_iff.mpr ⟨hν_mom, hw⟩)

theorem isCompact_wassFeasibleProba {p ζ : ℝ} (hp : 1 ≤ p) (hζ : 0 ≤ ζ)
    {μ : Measure (Fin d → ℝ)} (hμ : HasLpMoment p μ) :
    IsCompact (wassFeasibleProba μ p ζ) := by
  have hcl := isClosed_wassFeasibleProba hp hζ hμ
  rw [← hcl.closure_eq]
  refine isCompact_closure_of_isTightMeasureSet ?_
  refine (isTightMeasureSet_wassFeasible hp hζ hμ).subset ?_
  rintro _ ⟨ν, hν, rfl⟩
  exact mem_wassFeasibleProba_iff.mp hν

end WassersteinBallCompactness

section PrimalAttainment

private theorem lpVecNormPow_one_smul {ε : ℝ} (hε : 0 ≤ ε) (x : Fin d → ℝ) :
    lpVecNormPow 1 (ε • x) = ε * lpVecNormPow 1 x := by
  simp only [lpVecNormPow_eq_sum_abs, Pi.smul_apply, smul_eq_mul, abs_mul,
    abs_of_nonneg hε, Finset.mul_sum]

private theorem integrable_exp_neg_mul_lpVecNormPow_one {ε : ℝ} (hε : 0 < ε) :
    Integrable (fun v : Fin d → ℝ ↦ Real.exp (-ε * lpVecNormPow 1 v)) volume := by
  have h := integrable_exp_neg_lpVecNormPow (d := d).comp_smul hε.ne'
  refine h.congr (ae_of_all _ fun v ↦ ?_)
  dsimp only
  rw [lpVecNormPow_one_smul hε.le, neg_mul]

private theorem diffEnt_eq_tilted_sub_klDiv {ε : ℝ} (hε : 0 < ε)
    {ν : Measure (Fin d → ℝ)} (hν : HasLpMoment 1 ν) :
    diffEnt ν =
      ((ε * ∫ v, lpVecNormPow 1 v ∂ν +
          Real.log (∫ v : Fin d → ℝ, Real.exp (-ε * lpVecNormPow 1 v)) : ℝ) : EReal) -
        (klDiv ν (volume.tilted fun v : Fin d → ℝ ↦ -ε * lpVecNormPow 1 v) : EReal) := by
  have hνP : IsProbabilityMeasure ν := hν.isProbabilityMeasure
  have hf_vol : Integrable (fun v : Fin d → ℝ ↦ Real.exp (-ε * lpVecNormPow 1 v)) volume :=
    integrable_exp_neg_mul_lpVecNormPow_one hε
  have hf_ν : Integrable (fun v : Fin d → ℝ ↦ -ε * lpVecNormPow 1 v) ν :=
    hν.integrable_lpVecNormPow.const_mul (-ε)
  rw [diffEnt_def, relDiffEntropy_eq_sub_klDiv_tilted hf_vol hf_ν]
  congr 2
  rw [integral_const_mul, neg_mul, neg_neg]

private theorem diffEnt_lt_of_tilted_bound {ε C M r : ℝ} (hε : 0 < ε)
    {ν : Measure (Fin d → ℝ)} (hν : HasLpMoment 1 ν)
    (hI : ∫ v, lpVecNormPow 1 v ∂ν ≤ C)
    (hkl : ENNReal.ofReal M < klDiv ν (volume.tilted fun v : Fin d → ℝ ↦ -ε * lpVecNormPow 1 v))
    (hr : ε * C + Real.log (∫ v : Fin d → ℝ, Real.exp (-ε * lpVecNormPow 1 v)) - M ≤ r) :
    diffEnt ν < (r : EReal) := by
  rw [diffEnt_eq_tilted_sub_klDiv hε hν]
  set R : Measure (Fin d → ℝ) := volume.tilted fun v : Fin d → ℝ ↦ -ε * lpVecNormPow 1 v
  rcases eq_or_ne (klDiv ν R) ⊤ with htop | hne
  · rw [htop, EReal.coe_ennreal_top, EReal.sub_top]; exact EReal.bot_lt_coe r
  · rw [← EReal.coe_ennreal_toReal hne, ← EReal.coe_sub, EReal.coe_lt_coe_iff]
    have hM_lt : M < (klDiv ν R).toReal := by
      rw [← ENNReal.ofReal_toReal hne] at hkl
      by_contra hle; push Not at hle
      exact not_lt_of_ge (ENNReal.ofReal_le_ofReal hle) hkl
    have hI_le : ε * ∫ v, lpVecNormPow 1 v ∂ν ≤ ε * C := mul_le_mul_of_nonneg_left hI hε.le
    linarith

theorem upperSemicontinuousOn_diffEnt_of_integral_le
    {S : Set (ProbabilityMeasure (Fin d → ℝ))} {C : ℝ}
    (hS : ∀ ν ∈ S, HasLpMoment 1 (ν : Measure (Fin d → ℝ)) ∧
      ∫ v, lpVecNormPow 1 v ∂(ν : Measure (Fin d → ℝ)) ≤ C) :
    UpperSemicontinuousOn (fun ν : ProbabilityMeasure (Fin d → ℝ) ↦
      diffEnt (ν : Measure (Fin d → ℝ))) S := by
  intro ν₀ hν₀ y hy
  induction y using EReal.rec with
  | bot => exact absurd hy not_lt_bot
  | top =>
      filter_upwards [self_mem_nhdsWithin] with ν hν
      exact diffEnt_lt_top_of_hasLpMoment le_rfl (hS ν hν).1
  | coe r =>
      have hν₀_mom := (hS ν₀ hν₀).1
      have hdiff_lt_top : diffEnt (ν₀ : Measure (Fin d → ℝ)) < ⊤ :=
        diffEnt_lt_top_of_hasLpMoment le_rfl hν₀_mom
      induction h0_eq : diffEnt (ν₀ : Measure (Fin d → ℝ)) using EReal.rec with
      | bot =>
        set Z₁ : ℝ := Real.log (∫ v : Fin d → ℝ, Real.exp (-1 * lpVecNormPow 1 v))
        let R₁ : ProbabilityMeasure (Fin d → ℝ) := ⟨volume.tilted (fun v ↦ -1 * lpVecNormPow 1 v),
          isProbabilityMeasure_tilted (integrable_exp_neg_mul_lpVecNormPow_one zero_lt_one)⟩
        have hkl₀ : klDiv ν₀.toMeasure R₁.toMeasure = ⊤ := by
          have heq := diffEnt_eq_tilted_sub_klDiv zero_lt_one hν₀_mom; rw [h0_eq] at heq
          by_contra hne
          change (⊥ : EReal) = _ - (klDiv ν₀.toMeasure R₁.toMeasure : EReal) at heq
          rw [← EReal.coe_ennreal_toReal hne, ← EReal.coe_sub] at heq
          exact EReal.bot_ne_coe _ heq
        set M : ℝ := max (C + Z₁ - r + 1) 1
        have hlsc : LowerSemicontinuous fun ν : ProbabilityMeasure (Fin d → ℝ) ↦
            klDiv ν.toMeasure R₁.toMeasure :=
          TauCeti.lowerSemicontinuous_klDiv_probabilityMeasure.comp
            (continuous_id.prodMk continuous_const)
        have hnhds := hlsc ν₀ (ENNReal.ofReal M)
          (by dsimp only; rw [hkl₀]; exact ENNReal.ofReal_lt_top)
        filter_upwards [nhdsWithin_le_nhds hnhds, self_mem_nhdsWithin] with ν hkl hν
        exact diffEnt_lt_of_tilted_bound zero_lt_one (hS ν hν).1 (hS ν hν).2 hkl
          (by linarith [le_max_left (C + Z₁ - r + 1) 1])
      | coe a =>
        change diffEnt ν₀.toMeasure < (r : EReal) at hy
        rw [h0_eq, EReal.coe_lt_coe_iff] at hy
        set δ : ℝ := (r - a) / 2 with hδ_def
        have hδ : 0 < δ := by linarith
        set ε : ℝ := δ / (2 * (max C 0 + 1))
        have hden : 0 < max C 0 + 1 := by linarith [le_max_right C 0]
        have hε : 0 < ε := by positivity
        have hεC : ε * C < δ := by
          have h1 : ε * C ≤ ε * max C 0 := mul_le_mul_of_nonneg_left (le_max_left C 0) hε.le
          have h2 : ε * (max C 0 + 1) = δ / 2 := by simp only [ε]; field_simp [hden.ne']
          linarith
        set Zε : ℝ := Real.log (∫ v : Fin d → ℝ, Real.exp (-ε * lpVecNormPow 1 v))
        let Rε : ProbabilityMeasure (Fin d → ℝ) := ⟨volume.tilted (fun v ↦ -ε * lpVecNormPow 1 v),
          isProbabilityMeasure_tilted (integrable_exp_neg_mul_lpVecNormPow_one hε)⟩
        have h0_tilt := diffEnt_eq_tilted_sub_klDiv hε hν₀_mom; rw [h0_eq] at h0_tilt
        change (a : EReal) = ((ε * ∫ v, lpVecNormPow 1 v ∂ν₀.toMeasure + Zε : ℝ) : EReal) -
          (klDiv ν₀.toMeasure Rε.toMeasure : EReal) at h0_tilt
        have hkl₀_ne : klDiv ν₀.toMeasure Rε.toMeasure ≠ ⊤ := by
          intro htop; rw [htop, EReal.coe_ennreal_top, EReal.sub_top] at h0_tilt
          exact EReal.coe_ne_bot a h0_tilt
        set k₀ : ℝ := (klDiv ν₀.toMeasure Rε.toMeasure).toReal
        have hk₀_eq : a = ε * ∫ v, lpVecNormPow 1 v ∂ν₀.toMeasure + Zε - k₀ := by
          rwa [← EReal.coe_ennreal_toReal hkl₀_ne, ← EReal.coe_sub, EReal.coe_eq_coe_iff] at h0_tilt
        have hI₀_mul : 0 ≤ ε * ∫ v, lpVecNormPow 1 v ∂ν₀.toMeasure :=
          mul_nonneg hε.le (integral_nonneg fun _ ↦ lpVecNormPow_nonneg 1 _)
        rcases le_or_gt k₀ δ with hk₀_le | hk₀_gt
        · filter_upwards [self_mem_nhdsWithin] with ν hν
          rw [diffEnt_eq_tilted_sub_klDiv hε (hS ν hν).1]
          rcases eq_or_ne (klDiv ν.toMeasure Rε.toMeasure) ⊤ with htop | hne
          · change _ - (klDiv ν.toMeasure Rε.toMeasure : EReal) < _
            rw [htop, EReal.coe_ennreal_top, EReal.sub_top]; exact EReal.bot_lt_coe r
          · change _ - (klDiv ν.toMeasure Rε.toMeasure : EReal) < _
            rw [← EReal.coe_ennreal_toReal hne, ← EReal.coe_sub, EReal.coe_lt_coe_iff]
            have := ENNReal.toReal_nonneg (a := klDiv ν.toMeasure Rε.toMeasure)
            linarith [mul_le_mul_of_nonneg_left (hS ν hν).2 hε.le]
        · have hlsc : LowerSemicontinuous fun ν : ProbabilityMeasure (Fin d → ℝ) ↦
              klDiv ν.toMeasure Rε.toMeasure :=
            TauCeti.lowerSemicontinuous_klDiv_probabilityMeasure.comp
              (continuous_id.prodMk continuous_const)
          have hlt₀ : ENNReal.ofReal (k₀ - δ) < klDiv ν₀.toMeasure Rε.toMeasure := by
            rw [← ENNReal.ofReal_toReal hkl₀_ne]
            exact (ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr (by linarith)
          filter_upwards [nhdsWithin_le_nhds (hlsc ν₀ (ENNReal.ofReal (k₀ - δ)) hlt₀),
            self_mem_nhdsWithin] with ν hkl hν
          exact diffEnt_lt_of_tilted_bound hε (hS ν hν).1 (hS ν hν).2 hkl (by linarith)
      | top => rw [h0_eq] at hdiff_lt_top; exact absurd hdiff_lt_top (lt_irrefl _)

theorem exists_wmep_primal_optimal {p ζ : ℝ} (hp : 1 ≤ p) (hζ : 0 ≤ ζ)
    {μ : Measure (Fin d → ℝ)} (hμ : HasLpMoment p μ) :
    ∃ νW ∈ WassFeasible μ p ζ, diffEnt νW = wmepValue μ p ζ := by
  have hμP : IsProbabilityMeasure μ := hμ.isProbabilityMeasure
  have hne := wassFeasibleProba_nonempty (ζ := ζ) hp hμ
  have hcomp := isCompact_wassFeasibleProba hp hζ hμ
  have husc : UpperSemicontinuousOn (fun ν : ProbabilityMeasure (Fin d → ℝ) ↦
      diffEnt (ν : Measure (Fin d → ℝ))) (wassFeasibleProba μ p ζ) := by
    refine upperSemicontinuousOn_diffEnt_of_integral_le
      (C := (2 : ℝ) ^ p * (ζ ^ p + ∫ x, lpVecNormPow p x ∂μ) + (d : ℝ)) ?_
    intro ν hν
    obtain ⟨h1_int, h1_le⟩ :=
      lpVecNormPow_one_le_of_mem_wassFeasible hp hζ hμ (mem_wassFeasibleProba_iff.mp hν)
    exact ⟨hasLpMoment_iff.mpr ⟨ν.prop, h1_int⟩, h1_le⟩
  obtain ⟨νW, hνW_mem, hνW_max⟩ := husc.exists_isMaxOn hne hcomp
  refine ⟨(νW : Measure (Fin d → ℝ)), mem_wassFeasibleProba_iff.mp hνW_mem, ?_⟩
  rw [wmepValue_eq_wmepMarginalValue hp μ, wmepMarginalValue_def]
  refine le_antisymm ?_ ?_
  · exact le_trans (le_iSup (fun _ : (νW : Measure (Fin d → ℝ)) ∈ WassFeasible μ p ζ ↦
        diffEnt (νW : Measure (Fin d → ℝ))) (mem_wassFeasibleProba_iff.mp hνW_mem))
      (le_iSup (fun ν ↦ ⨆ _ : ν ∈ WassFeasible μ p ζ, diffEnt ν) (νW : Measure (Fin d → ℝ)))
  · refine iSup₂_le fun ν hν ↦ ?_
    let νP : ProbabilityMeasure (Fin d → ℝ) :=
      ⟨ν, (mem_wassFeasible_iff.mp hν).1.isProbabilityMeasure⟩
    exact hνW_max (mem_wassFeasibleProba_iff.mpr hν : νP ∈ wassFeasibleProba μ p ζ)

theorem exists_wmep_primal_optimal_kernel {p ζ : ℝ} (hp : 1 ≤ p) (hζ : 0 ≤ ζ)
    {μ : Measure (Fin d → ℝ)} (hμ : HasLpMoment p μ) :
    ∃ κW ∈ WassMarginalFeasible μ p ζ,
      condDiffEnt μ κW = wmepValue μ p ζ ∧ jointMutualInfo μ κW = 0 := by
  have hμP : IsProbabilityMeasure μ := hμ.isProbabilityMeasure
  obtain ⟨νW, hνW_feas, hνW_eq⟩ := exists_wmep_primal_optimal hp hζ hμ
  have hνW_mom := (mem_wassFeasible_iff.mp hνW_feas).1
  have hνWP : IsProbabilityMeasure νW := hνW_mom.isProbabilityMeasure
  let κW : Kernel (Fin d → ℝ) (Fin d → ℝ) := Kernel.const (Fin d → ℝ) νW
  refine ⟨κW, ?_, ?_, ?_⟩
  · refine mem_wassMarginalFeasible_iff.mpr ⟨hasKernelLpMoment_iff.mpr ⟨inferInstance, ?_⟩, ?_⟩
    · simpa [κW] using hνW_mom
    · simpa [κW] using (mem_wassFeasible_iff.mp hνW_feas).2
  · rw [condDiffEnt_const, hνW_eq]
  · exact jointMutualInfo_const μ νW

end PrimalAttainment

section StrongDuality

private def probaToWeakDual (ν : ProbabilityMeasure (Fin d → ℝ)) :
    WeakDual ℝ (BoundedContinuousFunction (Fin d → ℝ) ℝ) :=
  StrongDual.toWeakDual
    (LinearMap.mkContinuous
      { toFun := fun g ↦ ∫ v, g v ∂(ν : Measure (Fin d → ℝ))
        map_add' := fun g₁ g₂ ↦ integral_add (g₁.integrable _) (g₂.integrable _)
        map_smul' := fun c g ↦ by
          simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
            integral_const_mul, RingHom.id_apply] }
      1 fun g ↦ by
        rw [one_mul, Real.norm_eq_abs]
        calc |∫ v, g v ∂(ν : Measure (Fin d → ℝ))|
            ≤ ∫ v, |g v| ∂(ν : Measure (Fin d → ℝ)) := abs_integral_le_integral_abs
          _ ≤ ∫ _v, ‖g‖ ∂(ν : Measure (Fin d → ℝ)) :=
              integral_mono (g.integrable _).abs (integrable_const _)
                fun v ↦ g.norm_coe_le_norm v
          _ = ‖g‖ := by simp)

private theorem probaToWeakDual_apply (ν : ProbabilityMeasure (Fin d → ℝ))
    (g : BoundedContinuousFunction (Fin d → ℝ) ℝ) :
    probaToWeakDual ν g = ∫ v, g v ∂(ν : Measure (Fin d → ℝ)) := rfl

private theorem continuous_probaToWeakDual :
    Continuous (probaToWeakDual (d := d)) :=
  WeakDual.continuous_of_continuous_eval fun g ↦
    ProbabilityMeasure.continuous_integral_boundedContinuousFunction g

private theorem convex_probaToWeakDual_wassFeasibleProba {p ζ : ℝ} (hp : 1 ≤ p)
    {μ : Measure (Fin d → ℝ)} (hμ : HasLpMoment p μ) :
    Convex ℝ (probaToWeakDual '' wassFeasibleProba μ p ζ) := by
  rintro _ ⟨ν₁, hν₁, rfl⟩ _ ⟨ν₂, hν₂, rfl⟩ a b ha hb hab
  have hfeas := convex_wassFeasible_measure hp hμ (mem_wassFeasibleProba_iff.mp hν₁)
    (mem_wassFeasibleProba_iff.mp hν₂) ha hb hab
  let ν : Measure (Fin d → ℝ) :=
    ENNReal.ofReal a • (ν₁ : Measure (Fin d → ℝ)) +
      ENNReal.ofReal b • (ν₂ : Measure (Fin d → ℝ))
  let νP : ProbabilityMeasure (Fin d → ℝ) :=
    ⟨ν, (mem_wassFeasible_iff.mp hfeas).1.isProbabilityMeasure⟩
  refine ⟨νP, mem_wassFeasibleProba_iff.mpr hfeas, ?_⟩
  refine DFunLike.ext _ _ fun g ↦ ?_
  change ∫ v, g v ∂ν = a * ∫ v, g v ∂(ν₁ : Measure (Fin d → ℝ)) +
    b * ∫ v, g v ∂(ν₂ : Measure (Fin d → ℝ))
  dsimp only [ν]
  rw [integral_add_measure ((g.integrable _).smul_measure ENNReal.ofReal_ne_top)
      ((g.integrable _).smul_measure ENNReal.ofReal_ne_top),
    integral_smul_measure, integral_smul_measure,
    ENNReal.toReal_ofReal ha, ENNReal.toReal_ofReal hb, smul_eq_mul, smul_eq_mul]

private theorem integrable_exp_bcf_sub_mul_lpVecNormPow_one {ε : ℝ} (hε : 0 < ε)
    (g : BoundedContinuousFunction (Fin d → ℝ) ℝ) :
    Integrable (fun v : Fin d → ℝ ↦ Real.exp (g v - ε * lpVecNormPow 1 v)) volume := by
  refine ((integrable_exp_neg_mul_lpVecNormPow_one (d := d) hε).const_mul (Real.exp ‖g‖)).mono'
    (Real.continuous_exp.comp
      (g.continuous.sub (continuous_const.mul (continuous_lpVecNormPow 1 zero_le_one)))
      |>.aestronglyMeasurable)
    (ae_of_all _ fun v ↦ ?_)
  rw [Real.norm_of_nonneg (Real.exp_pos _).le, ← Real.exp_add]
  refine Real.exp_le_exp.mpr ?_
  have hgv : g v ≤ ‖g‖ := (le_abs_self (g v)).trans (g.norm_coe_le_norm v)
  linarith

private theorem integral_exp_bcf_sub_pos {ε : ℝ} (hε : 0 < ε)
    (g : BoundedContinuousFunction (Fin d → ℝ) ℝ) :
    0 < ∫ v : Fin d → ℝ, Real.exp (g v - ε * lpVecNormPow 1 v) := by
  rw [integral_pos_iff_support_of_nonneg (fun v ↦ (Real.exp_pos _).le)
    (integrable_exp_bcf_sub_mul_lpVecNormPow_one hε g)]
  have hsupp : Function.support (fun v : Fin d → ℝ ↦ Real.exp (g v - ε * lpVecNormPow 1 v)) =
      Set.univ := by
    ext v
    simp [(Real.exp_pos _).ne']
  rw [hsupp]
  exact Measure.measure_univ_pos.mpr (NeZero.ne _)

private theorem convexOn_log_integral_exp {ε : ℝ} (hε : 0 < ε) :
    ConvexOn ℝ Set.univ (fun g : BoundedContinuousFunction (Fin d → ℝ) ℝ ↦
      Real.log (∫ v : Fin d → ℝ, Real.exp (g v - ε * lpVecNormPow 1 v))) := by
  refine ⟨convex_univ, fun g₁ _ g₂ _ a b ha hb hab ↦ ?_⟩
  set I₁ : ℝ := ∫ v : Fin d → ℝ, Real.exp (g₁ v - ε * lpVecNormPow 1 v)
  set I₂ : ℝ := ∫ v : Fin d → ℝ, Real.exp (g₂ v - ε * lpVecNormPow 1 v)
  set Iab : ℝ := ∫ v : Fin d → ℝ, Real.exp ((a • g₁ + b • g₂) v - ε * lpVecNormPow 1 v)
  have hI₁ : 0 < I₁ := integral_exp_bcf_sub_pos hε g₁
  have hI₂ : 0 < I₂ := integral_exp_bcf_sub_pos hε g₂
  have hIab : 0 < Iab := integral_exp_bcf_sub_pos hε (a • g₁ + b • g₂)
  have hpt : ∀ v : Fin d → ℝ,
      Real.exp ((a • g₁ + b • g₂) v - ε * lpVecNormPow 1 v) / (I₁ ^ a * I₂ ^ b) ≤
        a * (Real.exp (g₁ v - ε * lpVecNormPow 1 v) / I₁) +
          b * (Real.exp (g₂ v - ε * lpVecNormPow 1 v) / I₂) := fun v ↦ by
    have hyoung := Real.geom_mean_le_arith_mean2_weighted ha hb
      (div_nonneg (Real.exp_pos (g₁ v - ε * lpVecNormPow 1 v)).le hI₁.le)
      (div_nonneg (Real.exp_pos (g₂ v - ε * lpVecNormPow 1 v)).le hI₂.le) hab
    refine le_trans (le_of_eq ?_) hyoung
    rw [Real.div_rpow (Real.exp_pos _).le hI₁.le, Real.div_rpow (Real.exp_pos _).le hI₂.le,
      div_mul_div_comm, ← Real.exp_mul, ← Real.exp_mul, ← Real.exp_add]
    congr 2; change a * g₁ v + b * g₂ v - ε * lpVecNormPow 1 v = _
    calc a * g₁ v + b * g₂ v - ε * lpVecNormPow 1 v
        = a * g₁ v + b * g₂ v - (a + b) * (ε * lpVecNormPow 1 v) := by rw [hab, one_mul]
      _ = (g₁ v - ε * lpVecNormPow 1 v) * a + (g₂ v - ε * lpVecNormPow 1 v) * b := by ring
  have hi₁ := ((integrable_exp_bcf_sub_mul_lpVecNormPow_one hε g₁).div_const I₁).const_mul a
  have hi₂ := ((integrable_exp_bcf_sub_mul_lpVecNormPow_one hε g₂).div_const I₂).const_mul b
  have hint_le : Iab / (I₁ ^ a * I₂ ^ b) ≤ 1 := by
    calc Iab / (I₁ ^ a * I₂ ^ b)
        = ∫ v : Fin d → ℝ,
            Real.exp ((a • g₁ + b • g₂) v - ε * lpVecNormPow 1 v) / (I₁ ^ a * I₂ ^ b) :=
          (integral_div _ _).symm
      _ ≤ ∫ v : Fin d → ℝ, (a * (Real.exp (g₁ v - ε * lpVecNormPow 1 v) / I₁) +
            b * (Real.exp (g₂ v - ε * lpVecNormPow 1 v) / I₂)) :=
          integral_mono ((integrable_exp_bcf_sub_mul_lpVecNormPow_one hε _).div_const _)
            (hi₁.add hi₂) hpt
      _ = a * (I₁ / I₁) + b * (I₂ / I₂) := by
          rw [integral_add hi₁ hi₂, integral_const_mul, integral_const_mul,
            integral_div, integral_div]
      _ = 1 := by rw [div_self hI₁.ne', div_self hI₂.ne', mul_one, mul_one, hab]
  have hIab_le : Iab ≤ I₁ ^ a * I₂ ^ b :=
    (div_le_one (mul_pos (Real.rpow_pos_of_pos hI₁ a) (Real.rpow_pos_of_pos hI₂ b))).mp hint_le
  have hlog := Real.log_le_log hIab hIab_le
  rw [Real.log_mul (Real.rpow_pos_of_pos hI₁ a).ne' (Real.rpow_pos_of_pos hI₂ b).ne',
    Real.log_rpow hI₁, Real.log_rpow hI₂] at hlog
  simpa only [smul_eq_mul] using hlog

private theorem continuous_log_integral_exp {ε : ℝ} (hε : 0 < ε) :
    Continuous (fun g : BoundedContinuousFunction (Fin d → ℝ) ℝ ↦
      Real.log (∫ v : Fin d → ℝ, Real.exp (g v - ε * lpVecNormPow 1 v))) := by
  refine LipschitzWith.continuous (K := 1) (lipschitzWith_iff_dist_le_mul.mpr fun g₁ g₂ ↦ ?_)
  rw [NNReal.coe_one, one_mul, Real.dist_eq]
  have hside : ∀ f₁ f₂ : BoundedContinuousFunction (Fin d → ℝ) ℝ,
      Real.log (∫ v : Fin d → ℝ, Real.exp (f₁ v - ε * lpVecNormPow 1 v)) -
        Real.log (∫ v : Fin d → ℝ, Real.exp (f₂ v - ε * lpVecNormPow 1 v)) ≤ dist f₁ f₂ := by
    intro f₁ f₂
    have hle : ∫ v : Fin d → ℝ, Real.exp (f₁ v - ε * lpVecNormPow 1 v) ≤
        Real.exp (dist f₁ f₂) * ∫ v : Fin d → ℝ, Real.exp (f₂ v - ε * lpVecNormPow 1 v) := by
      rw [← integral_const_mul]
      refine integral_mono (integrable_exp_bcf_sub_mul_lpVecNormPow_one hε f₁)
        ((integrable_exp_bcf_sub_mul_lpVecNormPow_one hε f₂).const_mul _) fun v ↦ ?_
      rw [← Real.exp_add]
      have hd : |f₁ v - f₂ v| ≤ dist f₁ f₂ := by
        rw [← Real.dist_eq]; exact BoundedContinuousFunction.dist_coe_le_dist v
      exact Real.exp_le_exp.mpr (by linarith [(le_abs_self (f₁ v - f₂ v)).trans hd])
    have hlog := Real.log_le_log (integral_exp_bcf_sub_pos hε f₁) hle
    rw [Real.log_mul (Real.exp_pos _).ne' (integral_exp_bcf_sub_pos hε f₂).ne',
      Real.log_exp] at hlog
    linarith
  exact abs_sub_le_iff.mpr ⟨hside g₁ g₂, by rw [dist_comm]; exact hside g₂ g₁⟩

private theorem quasiconvexOn_coe_ereal {E : Type*} [AddCommGroup E] [Module ℝ E]
    {s : Set E} {f : E → ℝ} (hf : ConvexOn ℝ s f) :
    QuasiconvexOn ℝ s (fun x ↦ (f x : EReal)) := fun c ↦ by
  induction c using EReal.rec with
  | bot => convert convex_empty; simp [EReal.coe_ne_bot]
  | top => convert hf.1; simp
  | coe r => convert hf.quasiconvexOn r; simp [EReal.coe_le_coe_iff]

private theorem quasiconcaveOn_coe_ereal {E : Type*} [AddCommGroup E] [Module ℝ E]
    {s : Set E} {f : E → ℝ} (hf : ConcaveOn ℝ s f) :
    QuasiconcaveOn ℝ s (fun x ↦ (f x : EReal)) := fun c ↦ by
  induction c using EReal.rec with
  | bot => convert hf.1; simp
  | top => convert convex_empty; simp [EReal.coe_ne_top]
  | coe r => convert hf.quasiconcaveOn r; simp [EReal.coe_le_coe_iff]

private theorem coe_ennreal_iSup_le {ι : Type*} [Nonempty ι] {f : ι → ℝ≥0∞} {c : EReal}
    (h : ∀ i, (f i : EReal) ≤ c) : ((⨆ i, f i : ℝ≥0∞) : EReal) ≤ c := by
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  induction c using EReal.rec with
  | bot => exact absurd (h i₀) (not_le.mpr (EReal.bot_lt_coe_ennreal _))
  | top => exact le_top
  | coe r =>
      have hr0 : 0 ≤ r :=
        EReal.coe_le_coe_iff.mp (le_trans (EReal.coe_ennreal_nonneg (f i₀)) (h i₀))
      have hle_enn : ⨆ i, f i ≤ ENNReal.ofReal r := iSup_le fun i ↦ by
        have hi := h i
        rcases eq_or_ne (f i) ⊤ with htop | hne
        · rw [htop, EReal.coe_ennreal_top] at hi; exact absurd hi (not_le.mpr (EReal.coe_lt_top r))
        · rw [← EReal.coe_ennreal_toReal hne, EReal.coe_le_coe_iff] at hi
          rw [← ENNReal.ofReal_toReal hne]; exact ENNReal.ofReal_le_ofReal hi
      calc ((⨆ i, f i : ℝ≥0∞) : EReal)
          ≤ (ENNReal.ofReal r : EReal) := EReal.coe_ennreal_le_coe_ennreal_iff.mpr hle_enn
        _ = (max r 0 : ℝ) := EReal.coe_ennreal_ofReal
        _ = (r : EReal) := by rw [max_eq_left hr0]

private theorem neg_wmepValue_le_iSup_L {p ζ ε : ℝ} (hp : 1 ≤ p) (hε : 0 < ε)
    {μ : Measure (Fin d → ℝ)} (hμ : HasLpMoment p μ)
    {ν : ProbabilityMeasure (Fin d → ℝ)} (hν : ν ∈ wassFeasibleProba μ p ζ) :
    -wmepValue μ p ζ ≤
      ⨆ g : BoundedContinuousFunction (Fin d → ℝ) ℝ,
        ((probaToWeakDual ν g -
          Real.log (∫ v : Fin d → ℝ, Real.exp (g v - ε * lpVecNormPow 1 v)) : ℝ) : EReal) := by
  have hμP : IsProbabilityMeasure μ := hμ.isProbabilityMeasure
  let fε : (Fin d → ℝ) → ℝ := fun v ↦ -ε * lpVecNormPow 1 v
  have hRεP : IsProbabilityMeasure ((volume : Measure (Fin d → ℝ)).tilted fε) :=
    isProbabilityMeasure_tilted (integrable_exp_neg_mul_lpVecNormPow_one hε)
  set Zε : ℝ := ∫ v : Fin d → ℝ, Real.exp (fε v)
  have hZε_pos : 0 < Zε := lt_of_lt_of_eq
    (integral_exp_bcf_sub_pos hε (0 : BoundedContinuousFunction (Fin d → ℝ) ℝ))
    (integral_congr_ae (ae_of_all _ fun v ↦ by simp [fε]))
  have hν_mom1 : HasLpMoment 1 ν.toMeasure := hasLpMoment_iff.mpr ⟨ν.prop,
    integrable_lpVecNormPow_one_of_hasLpMoment hp
      (mem_wassFeasible_iff.mp (mem_wassFeasibleProba_iff.mp hν)).1⟩
  have hdiff_le : ((Real.log Zε : ℝ) : EReal) -
      (klDiv ν.toMeasure (volume.tilted fε) : EReal) ≤ wmepValue μ p ζ := by
    have hI_nn : 0 ≤ ε * ∫ v, lpVecNormPow 1 v ∂ν.toMeasure :=
      mul_nonneg hε.le (integral_nonneg fun _ ↦ lpVecNormPow_nonneg 1 _)
    have h1 : ((Real.log Zε : ℝ) : EReal) -
        (klDiv ν.toMeasure (volume.tilted fε) : EReal) ≤ diffEnt ν.toMeasure := by
      rw [diffEnt_eq_tilted_sub_klDiv hε hν_mom1]
      exact EReal.sub_le_sub (EReal.coe_le_coe_iff.mpr (by linarith)) le_rfl
    refine h1.trans ?_; rw [wmepValue_eq_wmepMarginalValue hp μ, wmepMarginalValue_def]
    exact le_iSup_of_le ν.toMeasure (le_iSup_of_le (mem_wassFeasibleProba_iff.mp hν) le_rfl)
  have hkl_le : (klDiv ν.toMeasure (volume.tilted fε) : EReal) ≤
      (⨆ g : BoundedContinuousFunction (Fin d → ℝ) ℝ,
        ((probaToWeakDual ν g -
          Real.log (∫ v : Fin d → ℝ, Real.exp (g v - ε * lpVecNormPow 1 v)) : ℝ) : EReal)) +
        (Real.log Zε : EReal) := by
    rw [TauCeti.klDiv_eq_iSup_boundedContinuousFunction_integral_sub_log_integral_exp]
    refine coe_ennreal_iSup_le fun g ↦ ?_
    have htilted_int : ∫ v : Fin d → ℝ, Real.exp (g v) ∂(volume.tilted fε) =
        (∫ v : Fin d → ℝ, Real.exp (g v - ε * lpVecNormPow 1 v)) / Zε := by
      rw [MeasureTheory.integral_tilted]
      change ∫ v : Fin d → ℝ, (Real.exp (fε v) / Zε) • Real.exp (g v) = _
      rw [show (fun v : Fin d → ℝ ↦ (Real.exp (fε v) / Zε) • Real.exp (g v)) =
          fun v : Fin d → ℝ ↦ Real.exp (g v - ε * lpVecNormPow 1 v) / Zε from funext fun v ↦ by
            rw [smul_eq_mul, div_mul_eq_mul_div, ← Real.exp_add]; congr 2; dsimp only [fε]; ring,
        integral_div]
    have hlog_eq : Real.log (∫ v : Fin d → ℝ, Real.exp (g v) ∂(volume.tilted fε)) =
        Real.log (∫ v : Fin d → ℝ, Real.exp (g v - ε * lpVecNormPow 1 v)) - Real.log Zε := by
      rw [htilted_int, Real.log_div (integral_exp_bcf_sub_pos hε g).ne' hZε_pos.ne']
    have h0_le : (0 : EReal) ≤
        (⨆ g' : BoundedContinuousFunction (Fin d → ℝ) ℝ,
          ((probaToWeakDual ν g' -
            Real.log (∫ v : Fin d → ℝ, Real.exp (g' v - ε * lpVecNormPow 1 v)) : ℝ) : EReal)) +
          (Real.log Zε : EReal) := by
      have h0_term : ((probaToWeakDual ν 0 - Real.log (∫ v : Fin d → ℝ,
          Real.exp ((0 : BoundedContinuousFunction (Fin d → ℝ) ℝ) v -
            ε * lpVecNormPow 1 v)) : ℝ) : EReal) = (-(Real.log Zε) : ℝ) := by
        rw [probaToWeakDual_apply, show ∫ v : Fin d → ℝ,
            (0 : BoundedContinuousFunction (Fin d → ℝ) ℝ) v ∂ν.toMeasure = 0 by simp,
          show ∫ v : Fin d → ℝ, Real.exp ((0 : BoundedContinuousFunction (Fin d → ℝ) ℝ) v -
            ε * lpVecNormPow 1 v) = Zε from integral_congr_ae (ae_of_all _ fun v ↦ by simp [fε]),
          zero_sub]
      have hle0 := le_iSup (fun g' : BoundedContinuousFunction (Fin d → ℝ) ℝ ↦
        ((probaToWeakDual ν g' -
          Real.log (∫ v : Fin d → ℝ, Real.exp (g' v - ε * lpVecNormPow 1 v)) : ℝ) : EReal)) 0
      rw [h0_term] at hle0
      calc (0 : EReal) = ((-Real.log Zε : ℝ) : EReal) + (Real.log Zε : EReal) := by
            rw [← EReal.coe_add, neg_add_cancel, EReal.coe_zero]
        _ ≤ _ := add_le_add_left hle0 _
    rw [EReal.coe_ennreal_ofReal]
    rcases le_total 0 (∫ v, g v ∂(ν : Measure (Fin d → ℝ)) -
        Real.log (∫ v, Real.exp (g v) ∂(volume.tilted fε))) with hpos | hneg
    · rw [max_eq_left hpos]
      have hval : ((∫ v, g v ∂(ν : Measure (Fin d → ℝ)) -
          Real.log (∫ v, Real.exp (g v) ∂(volume.tilted fε)) : ℝ) : EReal) =
          ((probaToWeakDual ν g -
            Real.log (∫ v : Fin d → ℝ, Real.exp (g v - ε * lpVecNormPow 1 v)) : ℝ) : EReal) +
            (Real.log Zε : EReal) := by
        rw [probaToWeakDual_apply, hlog_eq, ← EReal.coe_add]; congr 1; ring
      rw [hval]
      exact add_le_add_left (le_iSup (fun g' : BoundedContinuousFunction (Fin d → ℝ) ℝ ↦
        ((probaToWeakDual ν g' -
          Real.log (∫ v : Fin d → ℝ, Real.exp (g' v - ε * lpVecNormPow 1 v)) : ℝ) : EReal)) g) _
    · rw [max_eq_right hneg, EReal.coe_zero]; exact h0_le
  have hneg : -wmepValue μ p ζ ≤
      (klDiv (ν : Measure (Fin d → ℝ)) (volume.tilted fε) : EReal) - (Real.log Zε : EReal) := by
    refine (EReal.neg_le_neg_iff.mpr hdiff_le).trans (le_of_eq ?_)
    rcases eq_or_ne (klDiv (ν : Measure (Fin d → ℝ)) (volume.tilted fε)) ⊤ with htop | hne
    · rw [htop, EReal.coe_ennreal_top, EReal.sub_top, EReal.top_sub_coe, EReal.neg_bot]
    · rw [← EReal.coe_ennreal_toReal hne, ← EReal.coe_sub, ← EReal.coe_neg, ← EReal.coe_sub]
      congr 1; ring
  exact hneg.trans (EReal.sub_le_of_le_add hkl_le)

private theorem exists_bcf_sup_le_of_wmepValue_lt {p ζ ε r : ℝ}
    (hp : 1 ≤ p) (hζ : 0 ≤ ζ) (hε : 0 < ε) {μ : Measure (Fin d → ℝ)} (hμ : HasLpMoment p μ)
    (hr : wmepValue μ p ζ < (r : EReal)) :
    ∃ g : BoundedContinuousFunction (Fin d → ℝ) ℝ,
      ∀ ν ∈ wassFeasibleProba μ p ζ,
        Real.log (∫ v : Fin d → ℝ, Real.exp (g v - ε * lpVecNormPow 1 v)) +
          ∫ v, -g v ∂(ν : Measure (Fin d → ℝ)) ≤ r := by
  let X : Set (WeakDual ℝ (BoundedContinuousFunction (Fin d → ℝ) ℝ)) :=
    probaToWeakDual '' wassFeasibleProba μ p ζ
  let Y : Set (BoundedContinuousFunction (Fin d → ℝ) ℝ) := Set.univ
  let L : WeakDual ℝ (BoundedContinuousFunction (Fin d → ℝ) ℝ) →
      BoundedContinuousFunction (Fin d → ℝ) ℝ → EReal :=
    fun ℓ g ↦
      ((ℓ g - Real.log (∫ v : Fin d → ℝ, Real.exp (g v - ε * lpVecNormPow 1 v)) : ℝ) : EReal)
  have hX_ne : X.Nonempty := (wassFeasibleProba_nonempty (ζ := ζ) hp hμ).image probaToWeakDual
  have hX_conv : Convex ℝ X := convex_probaToWeakDual_wassFeasibleProba hp hμ
  have hX_comp : IsCompact X :=
    (isCompact_wassFeasibleProba hp hζ hμ).image continuous_probaToWeakDual
  have hL_lsc : ∀ g ∈ Y, LowerSemicontinuousOn (fun ℓ ↦ L ℓ g) X := fun g _ ↦
    (EReal.continuous_coe_iff.mpr
      ((WeakDual.eval_continuous g).sub continuous_const)).continuousOn.lowerSemicontinuousOn
  have hL_qconv : ∀ g ∈ Y, QuasiconvexOn ℝ X (fun ℓ ↦ L ℓ g) := fun g _ ↦ by
    refine quasiconvexOn_coe_ereal ⟨hX_conv, fun ℓ₁ _ ℓ₂ _ a b _ _ hab ↦ le_of_eq ?_⟩
    set c : ℝ := Real.log (∫ v : Fin d → ℝ, Real.exp (g v - ε * lpVecNormPow 1 v))
    change a * ℓ₁ g + b * ℓ₂ g - c = a * (ℓ₁ g - c) + b * (ℓ₂ g - c)
    calc a * ℓ₁ g + b * ℓ₂ g - c = a * ℓ₁ g + b * ℓ₂ g - (a + b) * c := by rw [hab, one_mul]
      _ = a * (ℓ₁ g - c) + b * (ℓ₂ g - c) := by ring
  have hL_usc : ∀ ℓ ∈ X, UpperSemicontinuousOn (fun g ↦ L ℓ g) Y := fun ℓ _ ↦
    (EReal.continuous_coe_iff.mpr
      (ℓ.continuous.sub (continuous_log_integral_exp hε))).continuousOn.upperSemicontinuousOn
  have hL_qconc : ∀ ℓ ∈ X, QuasiconcaveOn ℝ Y (fun g ↦ L ℓ g) := fun ℓ _ ↦ by
    refine quasiconcaveOn_coe_ereal ⟨convex_univ, fun g₁ _ g₂ _ a b ha hb hab ↦ ?_⟩
    have hcvx := (convexOn_log_integral_exp (d := d) hε).2 (Set.mem_univ g₁) (Set.mem_univ g₂)
      ha hb hab
    simp only [map_add, map_smul, smul_eq_mul] at hcvx ⊢
    linarith
  have hsion := Sion.minimax' hX_ne hX_conv hX_comp hL_lsc hL_qconv convex_univ hL_usc hL_qconc
  have hle : -wmepValue μ p ζ ≤ ⨆ g : BoundedContinuousFunction (Fin d → ℝ) ℝ, ⨅ ℓ ∈ X, L ℓ g := by
    have h1 : -wmepValue μ p ζ ≤ ⨅ ℓ ∈ X, ⨆ g ∈ Y, L ℓ g := by
      refine le_iInf₂ fun ℓ hℓ ↦ ?_
      rcases hℓ with ⟨ν, hν, rfl⟩
      simpa only [Y, iSup_univ] using neg_wmepValue_le_iSup_L hp hε hμ hν
    rw [hsion] at h1
    simpa only [Y, iSup_univ] using h1
  have hlt : ((-r : ℝ) : EReal) <
      ⨆ g : BoundedContinuousFunction (Fin d → ℝ) ℝ, ⨅ ℓ ∈ X, L ℓ g :=
    lt_of_lt_of_le (by rw [EReal.coe_neg]; exact EReal.neg_lt_neg_iff.mpr hr) hle
  obtain ⟨g, hg⟩ := lt_iSup_iff.mp hlt
  refine ⟨g, fun ν hν ↦ ?_⟩
  have hbound : ((-r : ℝ) : EReal) ≤ L (probaToWeakDual ν) g :=
    le_trans hg.le (iInf₂_le (probaToWeakDual ν) ⟨ν, hν, rfl⟩)
  rw [EReal.coe_le_coe_iff, probaToWeakDual_apply] at hbound
  rw [integral_neg]
  linarith

private theorem cAlphaTransform_eq_iInf_denseSeq {p α : ℝ} (hp : 0 ≤ p)
    {φ : (Fin d → ℝ) → ℝ} (hφ : Continuous φ) (x : Fin d → ℝ)
    (hbdd : BddBelow (Set.range fun v ↦ α * lpVecNormPow p (x - v) - φ v)) :
    cAlphaTransform p α φ x =
      ⨅ n : ℕ, (α * lpVecNormPow p (x - TopologicalSpace.denseSeq (Fin d → ℝ) n) -
        φ (TopologicalSpace.denseSeq (Fin d → ℝ) n)) := by
  let q := TopologicalSpace.denseSeq (Fin d → ℝ)
  have hbdd_q : BddBelow (Set.range fun n : ℕ ↦ α * lpVecNormPow p (x - q n) - φ (q n)) := by
    obtain ⟨m, hm⟩ := hbdd
    exact ⟨m, fun _ ⟨n, hn⟩ ↦ hn ▸ hm ⟨q n, rfl⟩⟩
  rw [cAlphaTransform_def]
  refine le_antisymm (le_ciInf fun n ↦ ciInf_le hbdd (q n)) (le_ciInf fun v ↦ ?_)
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  have hcont : Continuous (fun u : Fin d → ℝ ↦ α * lpVecNormPow p (x - u) - φ u) :=
    (continuous_const.mul ((continuous_lpVecNormPow p hp).comp
      (continuous_const.sub continuous_id))).sub hφ
  obtain ⟨n, hn⟩ := (TopologicalSpace.denseRange_denseSeq (Fin d → ℝ)).exists_mem_open
    (isOpen_lt hcont (continuous_const (y := α * lpVecNormPow p (x - v) - φ v + ε)))
    ⟨v, lt_add_of_pos_right _ hε⟩
  exact (ciInf_le hbdd_q n).trans hn.le

private theorem bddBelow_cAlphaTransform_neg_bcf {p α : ℝ} (hα : 0 ≤ α)
    (g : BoundedContinuousFunction (Fin d → ℝ) ℝ) (x : Fin d → ℝ) :
    BddBelow (Set.range fun v : Fin d → ℝ ↦ α * lpVecNormPow p (x - v) - -g v) := by
  refine ⟨-‖g‖, fun _ ⟨v, hv⟩ ↦ ?_⟩
  rw [← hv]; dsimp only; rw [sub_neg_eq_add]
  linarith [mul_nonneg hα (lpVecNormPow_nonneg p (x - v)), neg_le_of_abs_le (g.norm_coe_le_norm v)]

private theorem cAlphaTransform_neg_bcf_le_self {p α : ℝ} (hp : p ≠ 0) (hα : 0 ≤ α)
    (g : BoundedContinuousFunction (Fin d → ℝ) ℝ) (x : Fin d → ℝ) :
    cAlphaTransform p α (fun v ↦ -g v) x ≤ g x := by
  have h := cAlphaTransform_le p α (φ := fun v ↦ -g v) x x (bddBelow_cAlphaTransform_neg_bcf hα g x)
  rwa [sub_self, lpVecNormPow_zero p hp, mul_zero, zero_sub, neg_neg] at h

private theorem neg_norm_le_cAlphaTransform_neg_bcf {p α : ℝ} (hα : 0 ≤ α)
    (g : BoundedContinuousFunction (Fin d → ℝ) ℝ) (x : Fin d → ℝ) :
    -‖g‖ ≤ cAlphaTransform p α (fun v ↦ -g v) x := by
  rw [cAlphaTransform_def]
  refine le_ciInf fun v ↦ ?_; rw [sub_neg_eq_add]
  linarith [mul_nonneg hα (lpVecNormPow_nonneg p (x - v)), neg_le_of_abs_le (g.norm_coe_le_norm v)]

private theorem measurable_cAlphaTransform_neg_bcf {p α : ℝ} (hp : 0 ≤ p) (hα : 0 ≤ α)
    (g : BoundedContinuousFunction (Fin d → ℝ) ℝ) :
    Measurable (cAlphaTransform p α fun v ↦ -g v) := by
  rw [show (cAlphaTransform p α fun v ↦ -g v) = fun x ↦
      ⨅ n : ℕ, (α * lpVecNormPow p (x - TopologicalSpace.denseSeq (Fin d → ℝ) n) -
        -g (TopologicalSpace.denseSeq (Fin d → ℝ) n)) from
    funext fun x ↦ cAlphaTransform_eq_iInf_denseSeq hp (φ := fun v ↦ -g v) g.continuous.neg x
      (bddBelow_cAlphaTransform_neg_bcf hα g x)]
  exact Measurable.iInf fun n ↦
    ((measurable_lpVecNormPow p).comp (measurable_id.sub_const _)).const_mul α |>.sub
      measurable_const

private theorem integrable_cAlphaTransform_neg_bcf {p α : ℝ} (hp : 0 < p) (hα : 0 ≤ α)
    (g : BoundedContinuousFunction (Fin d → ℝ) ℝ) {μ : Measure (Fin d → ℝ)}
    [IsProbabilityMeasure μ] :
    Integrable (cAlphaTransform p α fun v ↦ -g v) μ :=
  (integrable_const ‖g‖).mono' (measurable_cAlphaTransform_neg_bcf hp.le hα g).aestronglyMeasurable
    (ae_of_all _ fun x ↦ by
      rw [Real.norm_eq_abs, abs_le]
      exact ⟨neg_norm_le_cAlphaTransform_neg_bcf hα g x,
        (cAlphaTransform_neg_bcf_le_self hp.ne' hα g x).trans
          ((le_abs_self (g x)).trans (g.norm_coe_le_norm x))⟩)

private theorem exists_nonneg_supergradient_of_concaveOn_Ici {F : ℝ → ℝ}
    (hmono : MonotoneOn F (Set.Ici 0)) (hconc : ConcaveOn ℝ (Set.Ici 0) F)
    {t₀ : ℝ} (ht₀ : 0 < t₀) :
    ∃ α : ℝ, 0 ≤ α ∧ ∀ t ≥ 0, F t ≤ F t₀ + α * (t - t₀) := by
  have hslope : ∀ s t : ℝ, 0 ≤ s → s < t₀ → t₀ < t →
      (F t - F t₀) / (t - t₀) ≤ (F t₀ - F s) / (t₀ - s) := by
    intro s t hs hst₀ ht₀t
    have hts : 0 < t - s := by linarith
    set a : ℝ := (t - t₀) / (t - s)
    set b : ℝ := (t₀ - s) / (t - s)
    have ha : 0 ≤ a := div_nonneg (by linarith) hts.le
    have hb : 0 ≤ b := div_nonneg (by linarith) hts.le
    have hab : a + b = 1 := by simp only [a, b]; field_simp [hts.ne']; ring
    have hle := hconc.2 hs (by linarith : (0 : ℝ) ≤ t) ha hb hab
    have hcomb : a • s + b • t = t₀ := by simp only [a, b, smul_eq_mul]; field_simp [hts.ne']; ring
    rw [hcomb, smul_eq_mul, smul_eq_mul] at hle
    rw [div_le_div_iff₀ (by linarith) (by linarith)]
    have hmul := mul_le_mul_of_nonneg_left hle hts.le
    have hsimp : (t - s) * (a * F s + b * F t) = (t - t₀) * F s + (t₀ - s) * F t := by
      simp only [a, b]; field_simp [hts.ne']
    linarith
  let Q : Set ℝ := {q : ℝ | ∃ t > t₀, q = (F t - F t₀) / (t - t₀)}
  have hQ_ne : Q.Nonempty := ⟨(F (t₀ + 1) - F t₀) / ((t₀ + 1) - t₀), t₀ + 1, by linarith, rfl⟩
  have hQ_bdd : BddAbove Q :=
    ⟨(F t₀ - F 0) / (t₀ - 0), by rintro q ⟨t, ht, rfl⟩; exact hslope 0 t le_rfl ht₀ ht⟩
  refine ⟨sSup Q, ?_, fun t ht ↦ ?_⟩
  · have hnn : 0 ≤ (F (t₀ + 1) - F t₀) / ((t₀ + 1) - t₀) :=
      div_nonneg (sub_nonneg.mpr (hmono (Set.mem_Ici.mpr ht₀.le)
        (Set.mem_Ici.mpr (by linarith)) (by linarith))) (by linarith)
    exact hnn.trans (le_csSup hQ_bdd ⟨t₀ + 1, by linarith, rfl⟩)
  · rcases lt_trichotomy t t₀ with hlt | rfl | hgt
    · have hmul := (le_div_iff₀ (by linarith : 0 < t₀ - t)).mp
        (csSup_le hQ_ne (by rintro q ⟨u, hu, rfl⟩; exact hslope t u ht hlt hu))
      linarith
    · simp
    · have hmul := (div_le_iff₀ (by linarith : 0 < t - t₀)).mp (le_csSup hQ_bdd ⟨t, hgt, rfl⟩)
      linarith

private theorem exists_alpha_cAlphaTransform_le {p ζ δ : ℝ}
    (hp : 1 ≤ p) (hζ : 0 ≤ ζ) (hδ : 0 < δ) {μ : Measure (Fin d → ℝ)} (hμ : HasLpMoment p μ)
    (g : BoundedContinuousFunction (Fin d → ℝ) ℝ) {M : ℝ}
    (hM : ∀ ν ∈ wassFeasibleProba μ p ζ, ∫ v, -g v ∂(ν : Measure (Fin d → ℝ)) ≤ M) :
    ∃ α : ℝ, 0 ≤ α ∧
      -∫ x, cAlphaTransform p α (fun v ↦ -g v) x ∂μ + α * ζ ^ p ≤ M + δ := by
  have hp0 : 0 < p := by linarith
  have hμP : IsProbabilityMeasure μ := hμ.isProbabilityMeasure
  rcases eq_or_lt_of_le hζ with rfl | hζ_pos
  · let F : ℕ → (Fin d → ℝ) → ℝ := fun n x ↦ cAlphaTransform p (n : ℝ) (fun v ↦ -g v) x
    have hF_tend : ∀ x : Fin d → ℝ, Tendsto (fun n : ℕ ↦ F n x) atTop (𝓝 (g x)) := fun x ↦ by
      rw [Metric.tendsto_atTop]; intro ε hε
      obtain ⟨ρ, hρ_pos, hρ⟩ :=
        Metric.continuousAt_iff.mp g.continuous.continuousAt (ε / 2) (half_pos hε)
      obtain ⟨N, hN⟩ := exists_nat_gt ((2 * ‖g‖) / ρ ^ p)
      refine ⟨N, fun n hn ↦ ?_⟩
      rw [Real.dist_eq, abs_lt]
      refine ⟨?_, by linarith [cAlphaTransform_neg_bcf_le_self hp0.ne' (Nat.cast_nonneg n) g x]⟩
      have hlb : g x - ε / 2 ≤ F n x := by
        rw [show F n x = ⨅ v : Fin d → ℝ, (n : ℝ) * lpVecNormPow p (x - v) - -g v from
          cAlphaTransform_def _ _ _ _]
        refine le_ciInf fun v ↦ ?_; rw [sub_neg_eq_add]
        by_cases hdv : dist v x < ρ
        · have hgv : |g v - g x| < ε / 2 := by simpa [Real.dist_eq] using hρ hdv
          linarith [abs_lt.mp hgv, mul_nonneg (Nat.cast_nonneg n) (lpVecNormPow_nonneg p (x - v))]
        · have hex : ∃ i : Fin d, ρ ≤ |v i - x i| := by
            by_contra hall; push Not at hall
            exact hdv ((dist_pi_lt_iff hρ_pos).mpr fun i ↦ by simpa [Real.dist_eq] using hall i)
          obtain ⟨i, hi⟩ := hex
          have hpow : ρ ^ p ≤ lpVecNormPow p (x - v) := by
            rw [lpVecNormPow_def]
            have hi' : ρ ^ p ≤ |x i - v i| ^ p := by
              rw [abs_sub_comm]; exact Real.rpow_le_rpow hρ_pos.le hi hp0.le
            exact hi'.trans (Finset.single_le_sum (f := fun j ↦ |(x - v) j| ^ p)
              (fun j _ ↦ Real.rpow_nonneg (abs_nonneg _) p) (Finset.mem_univ i))
          have hmul : 2 * ‖g‖ ≤ (n : ℝ) * ρ ^ p :=
            (div_le_iff₀ (Real.rpow_pos_of_pos hρ_pos p)).mp (hN.le.trans (Nat.cast_le.mpr hn))
          have h2 := mul_le_mul_of_nonneg_left hpow (Nat.cast_nonneg n)
          linarith [neg_le_of_abs_le (g.norm_coe_le_norm v),
            (le_abs_self (g x)).trans (g.norm_coe_le_norm x)]
      linarith
    have hint_tend : Tendsto (fun n : ℕ ↦ ∫ x, F n x ∂μ) atTop (𝓝 (∫ x, g x ∂μ)) :=
      tendsto_integral_of_dominated_convergence (fun _ ↦ ‖g‖)
        (fun n ↦ (measurable_cAlphaTransform_neg_bcf hp0.le
          (Nat.cast_nonneg n) g).aestronglyMeasurable)
        (integrable_const ‖g‖) (fun n ↦ ae_of_all _ fun x ↦ by
          rw [Real.norm_eq_abs, abs_le]
          exact ⟨neg_norm_le_cAlphaTransform_neg_bcf (Nat.cast_nonneg n) g x,
            (cAlphaTransform_neg_bcf_le_self hp0.ne' (Nat.cast_nonneg n) g x).trans
              ((le_abs_self (g x)).trans (g.norm_coe_le_norm x))⟩)
        (ae_of_all _ hF_tend)
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hint_tend) δ hδ
    refine ⟨(N : ℝ), Nat.cast_nonneg N, ?_⟩
    rw [Real.zero_rpow hp0.ne', mul_zero, add_zero]
    have hμM := hM ⟨μ, hμP⟩ (mem_wassFeasibleProba_self hp hμ)
    change ∫ v, -g v ∂μ ≤ M at hμM; rw [integral_neg] at hμM
    have hdist := abs_lt.mp (by simpa [Real.dist_eq] using hN N le_rfl)
    linarith
  · let feas (t : ℝ) : Set (ProbabilityMeasure (Fin d → ℝ)) :=
      {ν | HasLpMoment p (ν : Measure (Fin d → ℝ)) ∧
        wpDist p μ (ν : Measure (Fin d → ℝ)) ^ p ≤ ENNReal.ofReal t}
    let Sg (t : ℝ) : ℝ :=
      sSup ((fun ν : ProbabilityMeasure (Fin d → ℝ) ↦
        ∫ v, -g v ∂(ν : Measure (Fin d → ℝ))) '' feas t)
    have hfeas_ne : ∀ t ≥ 0, (feas t).Nonempty := fun t _ ↦ by
      refine ⟨⟨μ, hμP⟩, hμ, ?_⟩
      have hq : 1 ≤ ENNReal.ofReal p := by simpa using ENNReal.ofReal_le_ofReal hp
      let _ : Fact (1 ≤ ENNReal.ofReal p) := ⟨hq⟩
      change wpDist p μ μ ^ p ≤ ENNReal.ofReal t
      rw [wpDist_def, TauCeti.wassersteinEDist_self, ENNReal.zero_rpow_of_pos hp0]; exact zero_le
    have hSg_bdd : ∀ t : ℝ, BddAbove ((fun ν : ProbabilityMeasure (Fin d → ℝ) ↦
        ∫ v, -g v ∂(ν : Measure (Fin d → ℝ))) '' feas t) := fun t ↦
      ⟨‖g‖, by
        rintro _ ⟨ν, _, rfl⟩
        calc ∫ v, -g v ∂(ν : Measure (Fin d → ℝ))
            ≤ ∫ _v, ‖g‖ ∂(ν : Measure (Fin d → ℝ)) :=
              integral_mono (g.integrable _).neg (integrable_const _) fun v ↦
                (neg_le_abs (g v)).trans (g.norm_coe_le_norm v)
          _ = ‖g‖ := by simp⟩
    have hSg_mono : MonotoneOn Sg (Set.Ici 0) := fun t₁ ht₁ t₂ _ hle ↦
      csSup_le_csSup (hSg_bdd t₂) ((hfeas_ne t₁ ht₁).image _)
        (Set.image_mono fun _ hν ↦ ⟨hν.1, hν.2.trans (ENNReal.ofReal_le_ofReal hle)⟩)
    have hSg_conc : ConcaveOn ℝ (Set.Ici 0) Sg := by
      refine ⟨convex_Ici 0, fun t₁ ht₁ t₂ ht₂ a b ha hb hab ↦ ?_⟩
      simp only [smul_eq_mul]
      rcases eq_or_lt_of_le ha with rfl | ha_pos
      · have hb1 : b = 1 := by linarith
        subst hb1; simp
      rcases eq_or_lt_of_le hb with rfl | hb_pos
      · have ha1 : a = 1 := by linarith
        subst ha1; simp
      have hpair : ∀ ν₁ ∈ feas t₁, ∀ ν₂ ∈ feas t₂,
          a * ∫ v, -g v ∂(ν₁ : Measure (Fin d → ℝ)) +
            b * ∫ v, -g v ∂(ν₂ : Measure (Fin d → ℝ)) ≤ Sg (a * t₁ + b * t₂) := by
        intro ν₁ hν₁ ν₂ hν₂
        have habE : ENNReal.ofReal a + ENNReal.ofReal b = 1 := by
          rw [← ENNReal.ofReal_add ha hb, hab, ENNReal.ofReal_one]
        let ν : Measure (Fin d → ℝ) :=
          ENNReal.ofReal a • (ν₁ : Measure (Fin d → ℝ)) +
            ENNReal.ofReal b • (ν₂ : Measure (Fin d → ℝ))
        have hνP : IsProbabilityMeasure ν := ⟨by simp [ν, habE]⟩
        let νP : ProbabilityMeasure (Fin d → ℝ) := ⟨ν, hνP⟩
        have hνP_mem : νP ∈ feas (a * t₁ + b * t₂) := by
          refine ⟨hasLpMoment_iff.mpr ⟨hνP,
            (hν₁.1.integrable_lpVecNormPow.smul_measure ENNReal.ofReal_ne_top).add_measure
              (hν₂.1.integrable_lpVecNormPow.smul_measure ENNReal.ofReal_ne_top)⟩, ?_⟩
          calc wpDist p μ ν ^ p
              ≤ ENNReal.ofReal a * wpDist p μ (ν₁ : Measure (Fin d → ℝ)) ^ p +
                  ENNReal.ofReal b * wpDist p μ (ν₂ : Measure (Fin d → ℝ)) ^ p :=
                wpDist_rpow_convex_comb_le hp ha hb hab
            _ ≤ ENNReal.ofReal a * ENNReal.ofReal t₁ + ENNReal.ofReal b * ENNReal.ofReal t₂ :=
                add_le_add (mul_le_mul_of_nonneg_left hν₁.2 zero_le)
                  (mul_le_mul_of_nonneg_left hν₂.2 zero_le)
            _ = ENNReal.ofReal (a * t₁ + b * t₂) := by
                rw [← ENNReal.ofReal_mul ha, ← ENNReal.ofReal_mul hb,
                  ← ENNReal.ofReal_add (mul_nonneg ha ht₁) (mul_nonneg hb ht₂)]
        have hint_eq : ∫ v, -g v ∂ν =
            a * ∫ v, -g v ∂(ν₁ : Measure (Fin d → ℝ)) +
              b * ∫ v, -g v ∂(ν₂ : Measure (Fin d → ℝ)) := by
          dsimp only [ν]
          rw [integral_neg,
            integral_add_measure ((g.integrable _).smul_measure ENNReal.ofReal_ne_top)
              ((g.integrable _).smul_measure ENNReal.ofReal_ne_top),
            integral_smul_measure, integral_smul_measure, ENNReal.toReal_ofReal ha,
            ENNReal.toReal_ofReal hb, smul_eq_mul, smul_eq_mul, integral_neg, integral_neg]
          ring
        rw [← hint_eq]; exact le_csSup (hSg_bdd _) ⟨νP, hνP_mem, rfl⟩
      have hsup2 : Sg t₂ ≤ (Sg (a * t₁ + b * t₂) - a * Sg t₁) / b := by
        refine csSup_le ((hfeas_ne t₂ ht₂).image _) ?_
        rintro _ ⟨ν₂, hν₂, rfl⟩
        have hsup1 : Sg t₁ ≤
            (Sg (a * t₁ + b * t₂) - b * ∫ v, -g v ∂(ν₂ : Measure (Fin d → ℝ))) / a :=
          csSup_le ((hfeas_ne t₁ ht₁).image _) (by
            rintro _ ⟨ν₁, hν₁, rfl⟩; rw [le_div_iff₀ ha_pos]; linarith [hpair ν₁ hν₁ ν₂ hν₂])
        have hmul1 := (le_div_iff₀ ha_pos).mp hsup1
        rw [le_div_iff₀ hb_pos]; linarith
      have hmul2 := (le_div_iff₀ hb_pos).mp hsup2; linarith
    set t₀ : ℝ := ζ ^ p
    have ht₀_pos : 0 < t₀ := Real.rpow_pos_of_pos hζ_pos p
    have hSg_t₀_le : Sg t₀ ≤ M := by
      refine csSup_le ((hfeas_ne t₀ ht₀_pos.le).image _) ?_
      rintro _ ⟨ν, hν, rfl⟩
      refine hM ν (mem_wassFeasibleProba_iff.mpr (mem_wassFeasible_iff.mpr ⟨hν.1, ?_⟩))
      refine (ENNReal.rpow_le_rpow_iff hp0).mp ?_
      rw [ENNReal.ofReal_rpow_of_nonneg hζ_pos.le hp0.le]; exact hν.2
    obtain ⟨α, hα_nn, hα_sg⟩ :=
      exists_nonneg_supergradient_of_concaveOn_Ici hSg_mono hSg_conc ht₀_pos
    refine ⟨α, hα_nn, ?_⟩
    rcases eq_or_lt_of_le hα_nn with rfl | hα_pos
    · set m : ℝ := ⨅ v : Fin d → ℝ, g v
      obtain ⟨v₀, hv₀⟩ : ∃ v₀ : Fin d → ℝ, g v₀ < m + δ := by
        by_contra hall; push Not at hall; linarith [le_ciInf hall]
      have hsub_int : Integrable (fun x : Fin d → ℝ ↦ lpVecNormPow p (x - v₀)) μ :=
        ((hμ.integrable_lpVecNormPow.add
            (integrable_const (lpVecNormPow p v₀))).const_mul ((2 : ℝ) ^ p)).mono'
          ((measurable_lpVecNormPow p).comp (measurable_id.sub_const v₀)).aestronglyMeasurable
          (ae_of_all _ fun x ↦ by
            rw [Real.norm_of_nonneg (lpVecNormPow_nonneg p _)]
            exact lpVecNormPow_sub_le hp0.le x v₀)
      set t₁ : ℝ := ∫ x, lpVecNormPow p (x - v₀) ∂μ
      have ht₁_nn : 0 ≤ t₁ := integral_nonneg fun _ ↦ lpVecNormPow_nonneg p _
      let δv : ProbabilityMeasure (Fin d → ℝ) := ⟨Measure.dirac v₀, inferInstance⟩
      have hδv_mem : δv ∈ feas t₁ := by
        refine ⟨hasLpMoment_iff.mpr ⟨inferInstance, integrable_dirac (by simp)⟩, ?_⟩
        rw [wpDist_rpow_eq_transportCost hp]
        refine (TauCeti.transportCost_le_lintegral
          (⟨Measure.fst_prod, Measure.snd_prod⟩ :
            TauCeti.IsCoupling (μ.prod (Measure.dirac v₀)) μ (Measure.dirac v₀)) _).trans_eq ?_
        have hmeas : Measurable fun z : (Fin d → ℝ) × (Fin d → ℝ) ↦
            ENNReal.ofReal (lpVecNormPow p (z.1 - z.2)) :=
          ((measurable_lpVecNormPow p).comp (measurable_fst.sub measurable_snd)).ennreal_ofReal
        rw [lintegral_prod _ hmeas.aemeasurable]
        refine (lintegral_congr fun x ↦ lintegral_dirac' v₀
          (hmeas.comp measurable_prodMk_left)).trans ?_
        exact (ofReal_integral_eq_lintegral_ofReal hsub_int
          (ae_of_all _ fun _ ↦ lpVecNormPow_nonneg p _)).symm
      have hle_m : -g v₀ ≤ Sg t₁ := by
        rw [← integral_dirac' (fun v ↦ -g v) v₀ g.continuous.neg.stronglyMeasurable]
        exact le_csSup (hSg_bdd t₁) ⟨δv, hδv_mem, rfl⟩
      have hsg1 : Sg t₁ ≤ Sg t₀ := by simpa using hα_sg t₁ ht₁_nn
      have hc0 : ∀ x, cAlphaTransform p 0 (fun v ↦ -g v) x = m := fun x ↦ by
        simp [cAlphaTransform_def, m]
      simp_rw [hc0, integral_const, probReal_univ, one_smul, zero_mul, add_zero]; linarith
    · let q := TopologicalSpace.denseSeq (Fin d → ℝ)
      have hα_ex : ∀ x : Fin d → ℝ,
          ∃ n : ℕ, α * lpVecNormPow p (x - q n) + g (q n) <
            cAlphaTransform p α (fun v ↦ -g v) x + δ := fun x ↦ by
        have hinf := cAlphaTransform_eq_iInf_denseSeq hp0.le (φ := fun v ↦ -g v) g.continuous.neg x
          (bddBelow_cAlphaTransform_neg_bcf hα_nn g x)
        by_contra hall; push Not at hall
        have hle : cAlphaTransform p α (fun v ↦ -g v) x + δ ≤
            cAlphaTransform p α (fun v ↦ -g v) x := by
          conv_rhs => rw [hinf]
          exact le_ciInf fun n ↦ by simpa [sub_neg_eq_add] using hall n
        linarith
      classical
      let N : (Fin d → ℝ) → ℕ := fun x ↦ Nat.find (hα_ex x)
      let T : (Fin d → ℝ) → (Fin d → ℝ) := fun x ↦ q (N x)
      have hT_spec : ∀ x : Fin d → ℝ,
          α * lpVecNormPow p (x - T x) + g (T x) <
            cAlphaTransform p α (fun v ↦ -g v) x + δ := fun x ↦ Nat.find_spec (hα_ex x)
      have hN_meas : Measurable N := by
        refine measurable_to_countable' fun n ↦ ?_
        let A : ℕ → Set (Fin d → ℝ) := fun k ↦
          {x | α * lpVecNormPow p (x - q k) + g (q k) <
            cAlphaTransform p α (fun v ↦ -g v) x + δ}
        have hA_meas : ∀ k, MeasurableSet (A k) := fun k ↦
          measurableSet_lt
            (((measurable_lpVecNormPow p).comp (measurable_id.sub_const (q k))).const_mul α |>.add
              measurable_const)
            ((measurable_cAlphaTransform_neg_bcf hp0.le hα_nn g).add measurable_const)
        rw [show N ⁻¹' {n} = A n ∩ ⋂ k < n, (A k)ᶜ by
          ext x; simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_inter_iff,
            Set.mem_iInter, Set.mem_compl_iff, N, Nat.find_eq_iff, A, Set.mem_ofPred_eq]]
        exact (hA_meas n).inter
          (MeasurableSet.biInter (Set.to_countable _) fun k _ ↦ (hA_meas k).compl)
      have hT_meas : Measurable T := measurable_from_top.comp hN_meas
      have hcost_int : Integrable (fun x : Fin d → ℝ ↦ lpVecNormPow p (x - T x)) μ :=
        (integrable_const ((2 * ‖g‖ + δ) / α)).mono'
          ((measurable_lpVecNormPow p).comp (measurable_id.sub hT_meas)).aestronglyMeasurable
          (ae_of_all _ fun x ↦ by
            rw [Real.norm_of_nonneg (lpVecNormPow_nonneg p _), le_div_iff₀ hα_pos]
            linarith [hT_spec x, cAlphaTransform_neg_bcf_le_self hp0.ne' hα_nn g x,
              (le_abs_self (g x)).trans (g.norm_coe_le_norm x),
              neg_le_of_abs_le (g.norm_coe_le_norm (T x))])
      set t₁ : ℝ := ∫ x, lpVecNormPow p (x - T x) ∂μ
      have ht₁_nn : 0 ≤ t₁ := integral_nonneg fun _ ↦ lpVecNormPow_nonneg p _
      have hνP : IsProbabilityMeasure (μ.map T) := ⟨by
        rw [Measure.map_apply hT_meas MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
      let νT : ProbabilityMeasure (Fin d → ℝ) := ⟨μ.map T, hνP⟩
      have hνT_mem : νT ∈ feas t₁ := by
        refine ⟨hasLpMoment_iff.mpr ⟨hνP,
          (integrable_map_measure (measurable_lpVecNormPow p).aestronglyMeasurable
            hT_meas.aemeasurable).mpr
            (((hcost_int.add hμ.integrable_lpVecNormPow).const_mul ((2 : ℝ) ^ p)).mono'
              ((measurable_lpVecNormPow p).comp hT_meas).aestronglyMeasurable
              (ae_of_all _ fun x ↦ by
                dsimp only [Function.comp_apply, Pi.add_apply]
                rw [Real.norm_of_nonneg (lpVecNormPow_nonneg p _),
                  ← lpVecNormPow_sub_comm p (T x) x]
                simpa [sub_add_cancel] using lpVecNormPow_add_le hp0.le (T x - x) x))⟩, ?_⟩
        rw [wpDist_rpow_eq_transportCost hp]
        have hpair_meas : Measurable (fun x : Fin d → ℝ ↦ (x, T x)) := measurable_id.prodMk hT_meas
        let γ : Measure ((Fin d → ℝ) × (Fin d → ℝ)) := μ.map fun x ↦ (x, T x)
        have hγ : TauCeti.IsCoupling γ μ (μ.map T) := by
          constructor
          · dsimp only [γ]; rw [Measure.fst, Measure.map_map measurable_fst hpair_meas]
            exact Measure.map_id
          · dsimp only [γ]; rw [Measure.snd, Measure.map_map measurable_snd hpair_meas]; rfl
        refine (TauCeti.transportCost_le_lintegral hγ _).trans_eq ?_
        have hmeas : Measurable fun z : (Fin d → ℝ) × (Fin d → ℝ) ↦
            ENNReal.ofReal (lpVecNormPow p (z.1 - z.2)) :=
          ((measurable_lpVecNormPow p).comp (measurable_fst.sub measurable_snd)).ennreal_ofReal
        dsimp only [γ]; rw [lintegral_map hmeas hpair_meas]
        exact (ofReal_integral_eq_lintegral_ofReal hcost_int
          (ae_of_all _ fun _ ↦ lpVecNormPow_nonneg p _)).symm
      have hνT_le : ∫ x, -g (T x) ∂μ ≤ Sg t₁ := by
        have hmap : ∫ v, -g v ∂(μ.map T) = ∫ x, -g (T x) ∂μ :=
          integral_map hT_meas.aemeasurable g.continuous.neg.aestronglyMeasurable
        rw [← hmap]; exact le_csSup (hSg_bdd t₁) ⟨νT, hνT_mem, rfl⟩
      have hsg1 : Sg t₁ ≤ Sg t₀ + α * (t₁ - t₀) := hα_sg t₁ ht₁_nn
      have hca_int := integrable_cAlphaTransform_neg_bcf hp0 hα_nn g (μ := μ)
      have hgT_int : Integrable (fun x ↦ g (T x)) μ :=
        (integrable_const ‖g‖).mono' (g.continuous.measurable.comp hT_meas).aestronglyMeasurable
          (ae_of_all _ fun x ↦ g.norm_coe_le_norm (T x))
      have hint_spec : α * t₁ + ∫ x, g (T x) ∂μ ≤
          ∫ x, cAlphaTransform p α (fun v ↦ -g v) x ∂μ + δ := by
        calc α * t₁ + ∫ x, g (T x) ∂μ
            = ∫ x, (α * lpVecNormPow p (x - T x) + g (T x)) ∂μ := by
              rw [integral_add (hcost_int.const_mul α) hgT_int, integral_const_mul]
          _ ≤ ∫ x, (cAlphaTransform p α (fun v ↦ -g v) x + δ) ∂μ :=
              integral_mono ((hcost_int.const_mul α).add hgT_int)
                (hca_int.add (integrable_const δ)) fun x ↦ (hT_spec x).le
          _ = ∫ x, cAlphaTransform p α (fun v ↦ -g v) x ∂μ + δ := by
              rw [integral_add hca_int (integrable_const δ), integral_const]; simp
      rw [integral_neg] at hνT_le; linarith

private theorem lpVecNormPow_one_triangle (x v : Fin d → ℝ) :
    lpVecNormPow 1 v ≤ lpVecNormPow 1 x + lpVecNormPow 1 (x - v) := by
  simp only [lpVecNormPow_eq_sum_abs, Pi.sub_apply]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  calc |v i| = |x i - (x i - v i)| := by ring_nf
    _ ≤ |x i| + |x i - v i| := abs_sub _ _

/-- **W-MEP strong duality** (`proposition:WMEP`): the infimum of the dual objective over
nonnegative multipliers `α ≥ 0` and admissible potentials `φ` is at most the primal W-MEP value
`wmepValue μ p ζ`. -/
theorem wmep_dual_strong_duality_le {p ζ : ℝ} (hp : 1 ≤ p) (hζ : 0 ≤ ζ)
    {μ : Measure (Fin d → ℝ)} (hμ : HasLpMoment p μ) :
    (⨅ (α : ℝ) (_ : 0 ≤ α) (φ : (Fin d → ℝ) → ℝ) (_ : WMEPAdmissible μ p α φ),
      (wmepDualObj μ p ζ α φ : EReal)) ≤ wmepValue μ p ζ := by
  have hp0 : 0 < p := by linarith
  have hμP : IsProbabilityMeasure μ := hμ.isProbabilityMeasure
  have h1_int_μ := integrable_lpVecNormPow_one_of_hasLpMoment hp hμ
  by_contra hlt; push Not at hlt
  obtain ⟨r, hr_gt, hr_lt⟩ := EReal.exists_between_coe_real hlt
  obtain ⟨r', hr'_gt, hr'_lt⟩ := EReal.exists_between_coe_real hr_gt
  have hrr' : r' < r := EReal.coe_lt_coe_iff.mp hr'_lt
  set Δ : ℝ := r - r'
  set M₀ : ℝ := ∫ x, lpVecNormPow 1 x ∂μ + (d : ℝ) + ζ ^ p + 1
  have hM₀_pos : 0 < M₀ := by
    have : 0 ≤ ∫ x, lpVecNormPow 1 x ∂μ := integral_nonneg fun x ↦ lpVecNormPow_nonneg 1 x
    have := Real.rpow_nonneg hζ p; positivity
  set ε : ℝ := Δ / (2 * M₀)
  have hε : 0 < ε := div_pos (by linarith) (by positivity)
  obtain ⟨g, hg⟩ := exists_bcf_sup_le_of_wmepValue_lt hp hζ hε hμ hr'_gt
  set LogZ : ℝ := Real.log (∫ v : Fin d → ℝ, Real.exp (g v - ε * lpVecNormPow 1 v))
  obtain ⟨α, hα_nn, hα_le⟩ := exists_alpha_cAlphaTransform_le hp hζ (by linarith : 0 < Δ / 2)
    hμ g (M := r' - LogZ) fun ν hν ↦ by linarith [hg ν hν]
  let α' : ℝ := α + ε
  let φ : (Fin d → ℝ) → ℝ := fun v ↦ -g v + ε * lpVecNormPow 1 v
  have hφ_cont : Continuous φ :=
    g.continuous.neg.add (continuous_const.mul (continuous_lpVecNormPow 1 zero_le_one))
  have hpt_lb : ∀ x v : Fin d → ℝ,
      α * lpVecNormPow p (x - v) + g v - ε * (lpVecNormPow 1 x + (d : ℝ)) ≤
        α' * lpVecNormPow p (x - v) - φ v := fun x v ↦ by
    have htri : lpVecNormPow 1 v ≤ lpVecNormPow 1 x + lpVecNormPow p (x - v) + (d : ℝ) :=
      (lpVecNormPow_one_triangle x v).trans
        (by linarith [lpVecNormPow_one_le_lpVecNormPow_add hp (x - v)])
    have hmul := mul_le_mul_of_nonneg_left htri hε.le; dsimp only [α', φ]; linarith
  have hbdd_φ : ∀ x : Fin d → ℝ,
      BddBelow (Set.range fun v ↦ α' * lpVecNormPow p (x - v) - φ v) := fun x ↦
    ⟨-‖g‖ - ε * (lpVecNormPow 1 x + (d : ℝ)), fun _ ⟨v, hv⟩ ↦ by
      rw [← hv]; linarith [hpt_lb x v, mul_nonneg hα_nn (lpVecNormPow_nonneg p (x - v)),
        neg_le_of_abs_le (g.norm_coe_le_norm v)]⟩
  have hca_ge : ∀ x : Fin d → ℝ,
      cAlphaTransform p α (fun v ↦ -g v) x - ε * (lpVecNormPow 1 x + (d : ℝ)) ≤
        cAlphaTransform p α' φ x := fun x ↦ by
    conv_rhs => rw [cAlphaTransform_def]
    refine le_ciInf fun (v : Fin d → ℝ) ↦ ?_
    have h1 := cAlphaTransform_le p α (φ := fun u ↦ -g u) x v
      (bddBelow_cAlphaTransform_neg_bcf hα_nn g x)
    rw [sub_neg_eq_add] at h1; linarith [hpt_lb x v]
  have hca_meas : Measurable (cAlphaTransform p α' φ) := by
    rw [show cAlphaTransform p α' φ = fun x ↦
        ⨅ n : ℕ, (α' * lpVecNormPow p (x - TopologicalSpace.denseSeq (Fin d → ℝ) n) -
          φ (TopologicalSpace.denseSeq (Fin d → ℝ) n)) from
      funext fun x ↦ cAlphaTransform_eq_iInf_denseSeq hp0.le hφ_cont x (hbdd_φ x)]
    exact Measurable.iInf fun n ↦
      ((measurable_lpVecNormPow p).comp (measurable_id.sub_const _)).const_mul α' |>.sub
        measurable_const
  have hε_int : Integrable (fun x : Fin d → ℝ ↦ ε * (lpVecNormPow 1 x + (d : ℝ))) μ :=
    (h1_int_μ.add (integrable_const (d : ℝ))).const_mul ε
  have hca_int : Integrable (cAlphaTransform p α' φ) μ := by
    refine ((integrable_const ‖g‖).add hε_int).mono'
      hca_meas.aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
    rw [Real.norm_eq_abs, abs_le]; dsimp only [Pi.add_apply]
    have hup : cAlphaTransform p α' φ x ≤ ‖g‖ := by
      have hle := cAlphaTransform_le p α' x x (hbdd_φ x)
      rw [sub_self, lpVecNormPow_zero p hp0.ne', mul_zero, zero_sub] at hle; dsimp only [φ] at hle
      linarith [(le_abs_self (g x)).trans (g.norm_coe_le_norm x),
        mul_nonneg hε.le (lpVecNormPow_nonneg 1 x)]
    have hlo : -(‖g‖ + ε * (lpVecNormPow 1 x + (d : ℝ))) ≤ cAlphaTransform p α' φ x := by
      rw [cAlphaTransform_def]; refine le_ciInf fun (v : Fin d → ℝ) ↦ ?_
      linarith [hpt_lb x v, mul_nonneg hα_nn (lpVecNormPow_nonneg p (x - v)),
        neg_le_of_abs_le (g.norm_coe_le_norm v)]
    have := mul_nonneg hε.le (add_nonneg (lpVecNormPow_nonneg 1 x) (Nat.cast_nonneg d))
    exact ⟨by linarith, by linarith⟩
  have hca_g_int := integrable_cAlphaTransform_neg_bcf hp0 hα_nn g (μ := μ)
  have hadm : WMEPAdmissible μ p α' φ := wmepAdmissible_iff.mpr ⟨hφ_cont.measurable,
    (integrable_exp_bcf_sub_mul_lpVecNormPow_one hε g).congr
      (ae_of_all _ fun v ↦ by dsimp only [φ]; ring_nf), ae_of_all _ hbdd_φ, hca_int⟩
  have hobj_le : wmepDualObj μ p ζ α' φ ≤ r := by
    rw [wmepDualObj_def]
    have hlog_eq : Real.log (∫ v : Fin d → ℝ, Real.exp (-φ v)) = LogZ := by
      congr 1; exact integral_congr_ae (ae_of_all _ fun v ↦ by dsimp only [φ]; ring_nf)
    have hint_ge : ∫ x, cAlphaTransform p α (fun v ↦ -g v) x ∂μ -
        ε * (∫ x, lpVecNormPow 1 x ∂μ + (d : ℝ)) ≤ ∫ x, cAlphaTransform p α' φ x ∂μ := by
      have hlin : ∫ x, (cAlphaTransform p α (fun v ↦ -g v) x -
          ε * (lpVecNormPow 1 x + (d : ℝ))) ∂μ =
          ∫ x, cAlphaTransform p α (fun v ↦ -g v) x ∂μ -
            ε * (∫ x, lpVecNormPow 1 x ∂μ + (d : ℝ)) := by
        rw [integral_sub hca_g_int hε_int, integral_const_mul,
          integral_add h1_int_μ (integrable_const (d : ℝ)), integral_const]; simp
      rw [← hlin]; exact integral_mono (hca_g_int.sub hε_int) hca_int hca_ge
    have hεM : ε * (∫ x, lpVecNormPow 1 x ∂μ + (d : ℝ) + ζ ^ p) < Δ / 2 := by
      have h2 : ε * M₀ = Δ / 2 := by simp only [ε]; field_simp [hM₀_pos.ne']
      have h3 : ∫ x, lpVecNormPow 1 x ∂μ + (d : ℝ) + ζ ^ p = M₀ - 1 := by simp only [M₀]; ring
      linarith
    rw [hlog_eq]; dsimp only [α']; linarith
  have hle_inf : (⨅ (α : ℝ) (_ : 0 ≤ α) (φ : (Fin d → ℝ) → ℝ) (_ : WMEPAdmissible μ p α φ),
      (wmepDualObj μ p ζ α φ : EReal)) ≤ (wmepDualObj μ p ζ α' φ : EReal) :=
    iInf_le_of_le α' (iInf_le_of_le (by linarith : 0 ≤ α') (iInf_le_of_le φ (iInf_le _ hadm)))
  exact not_le.mpr hr_lt (hle_inf.trans (EReal.coe_le_coe_iff.mpr hobj_le))

/-- **Lipschitz-potential `W₁`-MEP strong duality** (`corollary:WMEP1`): for every upper bound
`b > wmepValue μ 1 ζ`, there exist `α ≥ 0` and an `α`-Lipschitz (for `ℓ₁`) measurable potential `φ`
with `exp(-φ) ∈ L¹(volume)`, `φ ∈ L¹(μ)`, and dual value `< b`. -/
theorem wmep1_dual_strong_duality_approx {ζ : ℝ} (hζ : 0 ≤ ζ)
    {μ : Measure (Fin d → ℝ)} (hμ : HasLpMoment 1 μ) :
    ∀ b : EReal, wmepValue μ 1 ζ < b →
      ∃ (α : ℝ) (φ : (Fin d → ℝ) → ℝ),
        0 ≤ α ∧ (∀ x v : Fin d → ℝ, |φ v - φ x| ≤ α * lpVecDist 1 v x) ∧ Measurable φ ∧
        Integrable (fun v ↦ Real.exp (-φ v)) volume ∧ Integrable φ μ ∧
        ((Real.log (∫ v : Fin d → ℝ, Real.exp (-φ v)) + ∫ x, φ x ∂μ + α * ζ : ℝ) : EReal) < b := by
  have hμP : IsProbabilityMeasure μ := hμ.isProbabilityMeasure
  intro b hb
  obtain ⟨r, hr_gt, hr_lt⟩ := EReal.exists_between_coe_real hb
  obtain ⟨r', hr'_gt, hr'_lt⟩ := EReal.exists_between_coe_real hr_gt
  have hrr' : r' < r := EReal.coe_lt_coe_iff.mp hr'_lt
  set Δ : ℝ := r - r'
  set M₀ : ℝ := ∫ x, lpVecNormPow 1 x ∂μ + ζ + 1
  have hM₀_pos : 0 < M₀ := by
    have : 0 ≤ ∫ x, lpVecNormPow 1 x ∂μ := integral_nonneg fun x ↦ lpVecNormPow_nonneg 1 x
    positivity
  set ε : ℝ := Δ / (2 * M₀)
  have hε : 0 < ε := div_pos (by linarith) (by positivity)
  obtain ⟨g, hg⟩ := exists_bcf_sup_le_of_wmepValue_lt le_rfl hζ hε hμ hr'_gt
  set LogZ : ℝ := Real.log (∫ v : Fin d → ℝ, Real.exp (g v - ε * lpVecNormPow 1 v))
  obtain ⟨α, hα_nn, hα_le⟩ := exists_alpha_cAlphaTransform_le le_rfl hζ (by linarith : 0 < Δ / 2)
    hμ g (M := r' - LogZ) fun ν hν ↦ by linarith [hg ν hν]
  let ψ : (Fin d → ℝ) → ℝ := cAlphaTransform 1 α (fun u ↦ -g u)
  let α' : ℝ := α + ε
  let φ : (Fin d → ℝ) → ℝ := fun v ↦ -ψ v + ε * lpVecNormPow 1 v
  have hψ_lip : ∀ x v : Fin d → ℝ, |ψ v - ψ x| ≤ α * lpVecNormPow 1 (v - x) := by
    have hone : ∀ x v : Fin d → ℝ, ψ v - ψ x ≤ α * lpVecNormPow 1 (v - x) := fun x v ↦ by
      have hle : ψ v - α * lpVecNormPow 1 (v - x) ≤ ψ x := by
        rw [show ψ x = ⨅ u, (α * lpVecNormPow 1 (x - u) - -g u) from cAlphaTransform_def _ _ _ _]
        refine le_ciInf fun u ↦ ?_
        have h1 := cAlphaTransform_le 1 α (φ := fun w ↦ -g w) v u
          (bddBelow_cAlphaTransform_neg_bcf hα_nn g v)
        have htri : lpVecNormPow 1 (v - u) ≤ lpVecNormPow 1 (v - x) + lpVecNormPow 1 (x - u) := by
          have h0 := lpVecNormPow_one_triangle (v - x) (v - u)
          have hsub : (v - x) - (v - u) = u - x := by ext i; simp
          rw [hsub, lpVecNormPow_sub_comm 1 u x] at h0; exact h0
        have hmul := mul_le_mul_of_nonneg_left htri hα_nn; dsimp only [ψ]; linarith
      linarith
    exact fun x v ↦ abs_sub_le_iff.mpr ⟨hone x v, by rw [lpVecNormPow_sub_comm]; exact hone v x⟩
  have hφ_lip : ∀ x v : Fin d → ℝ, |φ v - φ x| ≤ α' * lpVecDist 1 v x := fun x v ↦ by
    rw [show lpVecDist 1 v x = lpVecNormPow 1 (v - x) by simp]
    have hnorm_lip : |lpVecNormPow 1 v - lpVecNormPow 1 x| ≤ lpVecNormPow 1 (v - x) :=
      abs_sub_le_iff.mpr ⟨by linarith [lpVecNormPow_one_triangle x v, lpVecNormPow_sub_comm 1 x v],
        by linarith [lpVecNormPow_one_triangle v x]⟩
    calc |φ v - φ x|
        = |-(ψ v - ψ x) + ε * (lpVecNormPow 1 v - lpVecNormPow 1 x)| := by dsimp only [φ]; ring_nf
      _ ≤ |-(ψ v - ψ x)| + |ε * (lpVecNormPow 1 v - lpVecNormPow 1 x)| := abs_add_le _ _
      _ = |ψ v - ψ x| + ε * |lpVecNormPow 1 v - lpVecNormPow 1 x| := by
          rw [abs_neg, abs_mul, abs_of_pos hε]
      _ ≤ α * lpVecNormPow 1 (v - x) + ε * lpVecNormPow 1 (v - x) :=
          add_le_add (hψ_lip x v) (mul_le_mul_of_nonneg_left hnorm_lip hε.le)
      _ = α' * lpVecNormPow 1 (v - x) := by dsimp only [α']; ring
  have hφ_meas : Measurable φ :=
    (measurable_cAlphaTransform_neg_bcf zero_le_one hα_nn g).neg.add
      ((measurable_lpVecNormPow 1).const_mul ε)
  have hψ_le_g : ∀ v : Fin d → ℝ, ψ v ≤ g v :=
    fun v ↦ cAlphaTransform_neg_bcf_le_self one_ne_zero hα_nn g v
  have hexp_int : Integrable (fun v : Fin d → ℝ ↦ Real.exp (-φ v)) volume :=
    (integrable_exp_bcf_sub_mul_lpVecNormPow_one hε g).mono' hφ_meas.neg.exp.aestronglyMeasurable
      (ae_of_all _ fun v ↦ by
        rw [Real.norm_of_nonneg (Real.exp_pos _).le]
        exact Real.exp_le_exp.mpr (by dsimp only [φ]; linarith [hψ_le_g v]))
  have hψ_int : Integrable ψ μ := integrable_cAlphaTransform_neg_bcf zero_lt_one hα_nn g
  have hφ_int : Integrable φ μ := hψ_int.neg.add (hμ.integrable_lpVecNormPow.const_mul ε)
  have hexp_pos : 0 < ∫ v : Fin d → ℝ, Real.exp (-φ v) := by
    rw [integral_pos_iff_support_of_nonneg (fun _ ↦ (Real.exp_pos _).le) hexp_int,
      show Function.support (fun v : Fin d → ℝ ↦ Real.exp (-φ v)) = Set.univ by
        ext v; simp [(Real.exp_pos _).ne']]
    exact Measure.measure_univ_pos.mpr (NeZero.ne _)
  have hlog_le : Real.log (∫ v : Fin d → ℝ, Real.exp (-φ v)) ≤ LogZ :=
    Real.log_le_log hexp_pos (integral_mono hexp_int
      (integrable_exp_bcf_sub_mul_lpVecNormPow_one hε g) fun v ↦
        Real.exp_le_exp.mpr (by dsimp only [φ]; linarith [hψ_le_g v]))
  have hobj_le : Real.log (∫ v : Fin d → ℝ, Real.exp (-φ v)) + ∫ x, φ x ∂μ + α' * ζ ≤ r := by
    have hφ_eq : ∫ x, φ x ∂μ = -∫ x, ψ x ∂μ + ε * ∫ x, lpVecNormPow 1 x ∂μ := by
      dsimp only [φ]
      rw [integral_add (f := fun x ↦ -ψ x) hψ_int.neg
        (hμ.integrable_lpVecNormPow.const_mul ε), integral_neg, integral_const_mul]
    rw [Real.rpow_one] at hα_le
    have hεM : ε * (∫ x, lpVecNormPow 1 x ∂μ + ζ) < Δ / 2 := by
      have h2' : ε * M₀ = Δ / 2 := by simp only [ε]; field_simp [hM₀_pos.ne']
      have h3' : ∫ x, lpVecNormPow 1 x ∂μ + ζ = M₀ - 1 := by simp only [M₀]; ring
      linarith
    rw [hφ_eq]; dsimp only [α']; linarith
  exact ⟨α', φ, by linarith, hφ_lip, hφ_meas, hexp_int, hφ_int,
    lt_of_le_of_lt (EReal.coe_le_coe_iff.mpr hobj_le) hr_lt⟩

end StrongDuality

end Papers.arxiv_2611_12752
