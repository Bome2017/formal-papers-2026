module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yaping Mao, Qinghong Zhao, "Gap spectra and
   densities of slow Fibonacci walks", arXiv:2608.19886, https://arxiv.org/abs/2608.19886.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Additive.ProgressionDensity
public import PaperLib.Dynamics.LinearDynamics.UpperDensity.Basic
public import PaperLib.Probability.Exchangeability.AsymptoticDensity
public import Papers.arxiv_2608_19886.PhaseDensity

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.NumberTheory.AbelSummation
import Papers.arxiv_2608_19886.FirstDensityIntegral
import Papers.arxiv_2608_19886.SmallSpectra

/-!
# Natural Densities, Logarithmic Densities, and First-Order Density Corollaries

Real-variable density definitions bridged to canonical `PaperLib` asymptotic-density carriers,
Corollary `cor:density-consequences` (`\eqref{eq:log-density}`), and Corollary `cor:first-density`
from Sections 1 and 4 of Yaping Mao and Qinghong Zhao, *Gap spectra and densities of slow Fibonacci
walks* (`Manuscript.tex`, `arXiv:2608.19886`). All proofs use
standard Lean axioms only.

## Main declarations

* `lowerDensity`, `upperDensity`, `HasNaturalDensity`, `logDensityPartial`, `HasLogDensity`,
  `logDensityValue`, and bridges to `ProbabilityTheory.lowerAsymptoticDensity`,
  `Dynamics.upperNaturalDensity`, and `ProbabilityTheory.HasAsymptoticDensity`.
* `phaseProfileMin`, `phaseProfileMax`, `partial_summation_inv`,
  `hasLogDensity_{down,up}Occurrences`, `cor_density_consequences`, and `cor_first_density`.

## Source correspondence & errata

`Manuscript.tex` (`arXiv:2608.19886`), Sections 1 and 4
(`\label{cor:first-density}`, `\eqref{eq:log-density}`).
Source discrepancies: None.
-/

public section

namespace Papers.arxiv_2608_19886

open Filter MeasureTheory Set
open scoped Topology goldenRatio

/-! ### 1. Density definitions and bridges to canonical `PaperLib` carriers -/
/-- Real-variable lower density `liminf_{X → ∞} |E ∩ [1, X]| / X`. -/
noncomputable def lowerDensity (E : Set ℕ) : ℝ :=
  Filter.liminf (fun X : ℝ ↦ (countUpTo E X : ℝ) / X) Filter.atTop
/-- Unfolding equation for `lowerDensity`. -/
theorem lowerDensity_def (E : Set ℕ) :
    lowerDensity E = Filter.liminf (fun X : ℝ ↦ (countUpTo E X : ℝ) / X) Filter.atTop := by rfl
/-- Real-variable upper density `limsup_{X → ∞} |E ∩ [1, X]| / X`. -/
noncomputable def upperDensity (E : Set ℕ) : ℝ :=
  Filter.limsup (fun X : ℝ ↦ (countUpTo E X : ℝ) / X) Filter.atTop
/-- Unfolding equation for `upperDensity`. -/
theorem upperDensity_def (E : Set ℕ) :
    upperDensity E = Filter.limsup (fun X : ℝ ↦ (countUpTo E X : ℝ) / X) Filter.atTop := by rfl
/-- Real-variable natural density `lim_{X → ∞} |E ∩ [1, X]| / X = d`. -/
def HasNaturalDensity (E : Set ℕ) (d : ℝ) : Prop :=
  Filter.Tendsto (fun X : ℝ ↦ (countUpTo E X : ℝ) / X) Filter.atTop (𝓝 d)
/-- Unfolding equation for `HasNaturalDensity`. -/
theorem hasNaturalDensity_def (E : Set ℕ) (d : ℝ) :
    HasNaturalDensity E d ↔
      Filter.Tendsto (fun X : ℝ ↦ (countUpTo E X : ℝ) / X) Filter.atTop (𝓝 d) := by rfl
/-- Natural density is unique when it exists. -/
theorem HasNaturalDensity.unique {E : Set ℕ} {d₁ d₂ : ℝ}
    (h₁ : HasNaturalDensity E d₁) (h₂ : HasNaturalDensity E d₂) : d₁ = d₂ :=
  tendsto_nhds_unique h₁ h₂
/-- Normalized logarithmic-density partial sum `(1 / log X) ∑_{1 ≤ n ≤ X, n ∈ E} 1 / n`. -/
noncomputable def logDensityPartial (E : Set ℕ) (X : ℝ) : ℝ :=
  (1 / Real.log X) * ∑ n ∈ Finset.Icc 1 ⌊X⌋₊, E.indicator (fun k ↦ (1 : ℝ) / (k : ℝ)) n
/-- Unfolding equation for `logDensityPartial`. -/
theorem logDensityPartial_def (E : Set ℕ) (X : ℝ) :
    logDensityPartial E X = (1 / Real.log X) * ∑ n ∈ Finset.Icc 1 ⌊X⌋₊,
      E.indicator (fun k ↦ (1 : ℝ) / (k : ℝ)) n := by rfl
/-- Predicate expressing that `E ⊆ ℕ` has logarithmic density `d`. -/
def HasLogDensity (E : Set ℕ) (d : ℝ) : Prop :=
  Filter.Tendsto (logDensityPartial E) Filter.atTop (𝓝 d)
/-- Unfolding equation for `HasLogDensity`. -/
theorem hasLogDensity_def (E : Set ℕ) (d : ℝ) :
    HasLogDensity E d ↔ Filter.Tendsto (logDensityPartial E) Filter.atTop (𝓝 d) := by rfl
/-- Logarithmic density is unique when it exists. -/
theorem HasLogDensity.unique {E : Set ℕ} {d₁ d₂ : ℝ}
    (h₁ : HasLogDensity E d₁) (h₂ : HasLogDensity E d₂) : d₁ = d₂ :=
  tendsto_nhds_unique h₁ h₂
/-- Closed-form logarithmic density value
`(1 / (4 log φ)) ∫_α^β g_{ℓ, m}(θ) / (θ (1 - θ)) dθ`. -/
noncomputable def logDensityValue (ℓ m : ℕ) : ℝ :=
  (1 / (4 * Real.log Real.goldenRatio)) *
    ∫ θ in alphaConst..betaConst, localDensity ℓ m θ / (θ * (1 - θ))
/-- Unfolding equation for `logDensityValue`. -/
theorem logDensityValue_def (ℓ m : ℕ) :
    logDensityValue ℓ m = (1 / (4 * Real.log Real.goldenRatio)) *
      ∫ θ in alphaConst..betaConst, localDensity ℓ m θ / (θ * (1 - θ)) := by rfl
private lemma countUpTo_eq_prefixCardIcc (E : Set ℕ) {X : ℝ} (hX : 0 ≤ X) :
    countUpTo E X = Dynamics.prefixCardIcc E ⌊X⌋₊ := by
  rw [countUpTo_eq_Icc_floor E hX, Dynamics.prefixCardIcc_def]
private lemma countUpTo_div_le_one (E : Set ℕ) {X : ℝ} (hX : 1 ≤ X) :
    (countUpTo E X : ℝ) / X ≤ 1 := by
  rw [countUpTo_eq_prefixCardIcc E (by linarith)]
  exact (div_le_one (by linarith)).mpr
    ((Nat.cast_le.mpr (Dynamics.prefixCardIcc_le E ⌊X⌋₊)).trans (Nat.floor_le (by linarith)))
private lemma eventually_countUpTo_div_Icc (E : Set ℕ) :
    ∀ᶠ X : ℝ in atTop, 0 ≤ (countUpTo E X : ℝ) / X ∧ (countUpTo E X : ℝ) / X ≤ 1 :=
  (eventually_ge_atTop (1 : ℝ)).mono fun X hX ↦ ⟨by positivity, countUpTo_div_le_one E hX⟩
private lemma eventually_prefixCardIcc_div_Icc (E : Set ℕ) :
    ∀ᶠ N : ℕ in atTop, 0 ≤ (Dynamics.prefixCardIcc E N : ℝ) / (N : ℝ) ∧
      (Dynamics.prefixCardIcc E N : ℝ) / (N : ℝ) ≤ 1 :=
  Filter.Eventually.of_forall fun N ↦
    ⟨Dynamics.prefixCardIcc_div_nonneg E N, Dynamics.prefixCardIcc_div_le_one E N⟩
private lemma tendsto_natInitialDensity_sub_prefixCardIcc_div (E : Set ℕ) :
    Tendsto (fun N : ℕ ↦
      ProbabilityTheory.natInitialDensity E N - (Dynamics.prefixCardIcc E N : ℝ) / (N : ℝ))
      atTop (𝓝 0) := by
  refine squeeze_zero_norm' (a := fun N : ℕ ↦ (1 : ℝ) / (N : ℝ)) ?_
    ((tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).congr fun _ ↦ by simp [one_div])
  filter_upwards [eventually_ge_atTop 1] with N hN
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hcard : ProbabilityTheory.natInitialCount E N = Dynamics.prefixCard E N := by
    classical
    rw [ProbabilityTheory.natInitialCount_eq_card_filter, Dynamics.prefixCard_eq_card_filter]
  rw [ProbabilityTheory.natInitialDensity_def, hcard, Real.norm_eq_abs, ← sub_div, abs_div,
    abs_of_pos hNpos]
  exact div_le_div_of_nonneg_right (Dynamics.abs_prefixCard_sub_prefixCardIcc_le_one E N) hNpos.le
private lemma tendsto_countUpTo_div_sub_floor (E : Set ℕ) :
    Tendsto (fun X : ℝ ↦
      (countUpTo E X : ℝ) / X - (Dynamics.prefixCardIcc E ⌊X⌋₊ : ℝ) / (⌊X⌋₊ : ℝ))
      atTop (𝓝 0) := by
  refine squeeze_zero_norm' (a := fun X : ℝ ↦ (1 : ℝ) / X) ?_
    (by simpa [one_div] using tendsto_inv_atTop_zero)
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with X hX
  have hfl_pos : (0 : ℝ) < (⌊X⌋₊ : ℝ) := by exact_mod_cast (Nat.one_le_floor_iff X).mpr hX
  have hXpos : (0 : ℝ) < X := lt_of_lt_of_le zero_lt_one hX
  have hfl_le := Nat.floor_le hXpos.le; have hlt := Nat.lt_floor_add_one X
  set cX : ℝ := (Dynamics.prefixCardIcc E ⌊X⌋₊ : ℝ)
  rw [countUpTo_eq_prefixCardIcc E hXpos.le, Real.norm_eq_abs,
    show cX / X - cX / (⌊X⌋₊ : ℝ) = -(cX / (⌊X⌋₊ : ℝ) * ((X - (⌊X⌋₊ : ℝ)) / X)) by
      field_simp [hXpos.ne', hfl_pos.ne']; ring,
    abs_neg, abs_mul, abs_of_nonneg (by positivity),
    abs_of_nonneg (div_nonneg (sub_nonneg.mpr hfl_le) hXpos.le)]
  exact (mul_le_mul ((div_le_one hfl_pos).mpr (Nat.cast_le.mpr (Dynamics.prefixCardIcc_le E ⌊X⌋₊)))
    (div_le_div_of_nonneg_right (by linarith) hXpos.le)
    (div_nonneg (sub_nonneg.mpr hfl_le) hXpos.le) zero_le_one).trans_eq (one_mul _)
private lemma bounded_of_eventually_Icc {α : Type*} {l : Filter α} [NeBot l] {f : α → ℝ}
    (hf : ∀ᶠ x in l, 0 ≤ f x ∧ f x ≤ 1) :
    IsBoundedUnder (· ≤ ·) l f ∧ IsCoboundedUnder (· ≤ ·) l f ∧
    IsBoundedUnder (· ≥ ·) l f ∧ IsCoboundedUnder (· ≥ ·) l f :=
  ⟨⟨1, eventually_map.mpr (hf.mono fun _ h ↦ h.2)⟩,
   ⟨0, fun _ hb ↦ let ⟨_, h1, h2, _⟩ := ((eventually_map.mp hb).and hf).exists; h2.trans h1⟩,
   ⟨0, eventually_map.mpr (hf.mono fun _ h ↦ h.1)⟩,
   ⟨1, fun _ hb ↦ let ⟨_, h1, _, h2⟩ := ((eventually_map.mp hb).and hf).exists; h1.trans h2⟩⟩
private lemma liminf_eq_of_tendsto_sub_zero {α : Type*} {l : Filter α} [NeBot l] {f g : α → ℝ}
    (hf : ∀ᶠ x in l, 0 ≤ f x ∧ f x ≤ 1) (hg : ∀ᶠ x in l, 0 ≤ g x ∧ g x ≤ 1)
    (hdiff : Tendsto (fun x ↦ f x - g x) l (𝓝 0)) : liminf f l = liminf g l := by
  have hle : ∀ {u v : α → ℝ}, (∀ᶠ x in l, 0 ≤ u x ∧ u x ≤ 1) → (∀ᶠ x in l, 0 ≤ v x ∧ v x ≤ 1) →
      Tendsto (fun x ↦ u x - v x) l (𝓝 0) → liminf u l ≤ liminf v l := fun {u v} hu hv huv ↦
    le_of_forall_pos_le_add fun ε hε ↦ by
      conv_lhs => rw [liminf_eq]
      refine csSup_le ⟨0, eventually_map.mpr (hu.mono fun _ h ↦ h.1)⟩ fun a ha ↦ ?_
      have hv' : ∀ᶠ x in l, a - ε ≤ v x := by
        filter_upwards [eventually_map.mp ha, huv.eventually (Metric.ball_mem_nhds 0 hε)]
          with x h1 h2
        rw [Real.dist_eq, sub_zero] at h2; linarith [(abs_lt.mp h2).2, show a ≤ u x from h1]
      linarith [le_liminf_of_le (bounded_of_eventually_Icc hv).2.2.2 hv']
  exact le_antisymm (hle hf hg hdiff) (hle hg hf (by simpa using hdiff.neg))
private lemma limsup_eq_of_tendsto_sub_zero {α : Type*} {l : Filter α} [NeBot l] {f g : α → ℝ}
    (hf : ∀ᶠ x in l, 0 ≤ f x ∧ f x ≤ 1) (hg : ∀ᶠ x in l, 0 ≤ g x ∧ g x ≤ 1)
    (hdiff : Tendsto (fun x ↦ f x - g x) l (𝓝 0)) : limsup f l = limsup g l := by
  have hle : ∀ {u v : α → ℝ}, (∀ᶠ x in l, 0 ≤ u x ∧ u x ≤ 1) → (∀ᶠ x in l, 0 ≤ v x ∧ v x ≤ 1) →
      Tendsto (fun x ↦ u x - v x) l (𝓝 0) → limsup u l ≤ limsup v l := fun {u v} hu hv huv ↦
    le_of_forall_pos_le_add fun ε hε ↦ by
      have hsub : limsup u l - ε ≤ limsup v l := by
        conv_rhs => rw [limsup_eq]
        refine le_csInf ⟨1, eventually_map.mpr (hv.mono fun _ h ↦ h.2)⟩ fun b hb ↦ ?_
        have hu' : ∀ᶠ x in l, u x ≤ b + ε := by
          filter_upwards [hb, huv.eventually (Metric.ball_mem_nhds 0 hε)] with x h1 h2
          rw [Real.dist_eq, sub_zero] at h2; linarith [(abs_lt.mp h2).2, show v x ≤ b from h1]
        linarith [limsup_le_of_le (bounded_of_eventually_Icc hu).2.1 hu']
      linarith
  exact le_antisymm (hle hf hg hdiff) (hle hg hf (by simpa using hdiff.neg))
/-- The real-variable lower density coincides with `ProbabilityTheory.lowerAsymptoticDensity`. -/
theorem lowerDensity_eq_lowerAsymptoticDensity (E : Set ℕ) :
    lowerDensity E = ProbabilityTheory.lowerAsymptoticDensity E := by
  let f : ℝ → ℝ := fun X ↦ (countUpTo E X : ℝ) / X
  let a : ℕ → ℝ := fun N ↦ (Dynamics.prefixCardIcc E N : ℝ) / (N : ℝ)
  have hf := eventually_countUpTo_div_Icc E; have ha := eventually_prefixCardIcc_div_Icc E
  have h1 : liminf f atTop = liminf a atTop := le_antisymm
    (by
      have hc := liminf_le_liminf_of_le (f := map (Nat.cast : ℕ → ℝ) atTop) (g := atTop)
        tendsto_natCast_atTop_atTop (bounded_of_eventually_Icc hf).2.2.1
        (bounded_of_eventually_Icc (tendsto_natCast_atTop_atTop.eventually hf)).2.2.2
      rwa [show liminf f (map (Nat.cast : ℕ → ℝ) atTop) = liminf a atTop by
        simp only [liminf_eq, eventually_map, f, a, countUpTo_natCast,
          Dynamics.prefixCardIcc_def]] at hc)
    (by
      have hc := liminf_le_liminf_of_le (f := map (fun X : ℝ ↦ ⌊X⌋₊) atTop) (g := atTop)
        tendsto_nat_floor_atTop (bounded_of_eventually_Icc ha).2.2.1
        (bounded_of_eventually_Icc (tendsto_nat_floor_atTop.eventually ha)).2.2.2
      rw [show liminf a (map (fun X : ℝ ↦ ⌊X⌋₊) atTop) = liminf (fun X : ℝ ↦ a ⌊X⌋₊) atTop by
        simp only [liminf_eq, eventually_map]] at hc
      linarith [liminf_eq_of_tendsto_sub_zero hf (tendsto_nat_floor_atTop.eventually ha)
        (tendsto_countUpTo_div_sub_floor E)])
  rw [lowerDensity_def, ProbabilityTheory.lowerAsymptoticDensity_def, h1,
    liminf_eq_of_tendsto_sub_zero (Filter.Eventually.of_forall fun N ↦
      ⟨ProbabilityTheory.natInitialDensity_nonneg E N,
       ProbabilityTheory.natInitialDensity_le_one E N⟩)
      ha (tendsto_natInitialDensity_sub_prefixCardIcc_div E)]
/-- The real-variable upper density coincides with `Dynamics.upperNaturalDensity`. -/
theorem upperDensity_eq_upperNaturalDensity (E : Set ℕ) :
    upperDensity E = Dynamics.upperNaturalDensity E := by
  let f : ℝ → ℝ := fun X ↦ (countUpTo E X : ℝ) / X
  let a : ℕ → ℝ := fun N ↦ (Dynamics.prefixCardIcc E N : ℝ) / (N : ℝ)
  have hf := eventually_countUpTo_div_Icc E; have ha := eventually_prefixCardIcc_div_Icc E
  rw [upperDensity_def, Dynamics.upperNaturalDensity_def]
  exact le_antisymm
    ((limsup_eq_of_tendsto_sub_zero hf (tendsto_nat_floor_atTop.eventually ha)
      (tendsto_countUpTo_div_sub_floor E)).le.trans <| by
        have hc := limsup_le_limsup_of_le (f := map (fun X : ℝ ↦ ⌊X⌋₊) atTop) (g := atTop)
          tendsto_nat_floor_atTop
          (bounded_of_eventually_Icc (tendsto_nat_floor_atTop.eventually ha)).2.1
          (bounded_of_eventually_Icc ha).1
        rwa [← Filter.limsup_comp] at hc)
    (by
      have hc := limsup_le_limsup_of_le (f := map (Nat.cast : ℕ → ℝ) atTop) (g := atTop)
        tendsto_natCast_atTop_atTop
        (bounded_of_eventually_Icc (tendsto_natCast_atTop_atTop.eventually hf)).2.1
        (bounded_of_eventually_Icc hf).1
      rw [← Filter.limsup_comp] at hc
      rwa [show f ∘ (Nat.cast : ℕ → ℝ) = a from funext fun N ↦ by
        simp only [Function.comp_apply, f, a, countUpTo_natCast, Dynamics.prefixCardIcc_def]] at hc)
/-- Real-variable natural density is equivalent to `ProbabilityTheory.HasAsymptoticDensity`. -/
theorem hasNaturalDensity_iff_hasAsymptoticDensity (E : Set ℕ) (d : ℝ) :
    HasNaturalDensity E d ↔ ProbabilityTheory.HasAsymptoticDensity E d := by
  rw [hasNaturalDensity_def, ProbabilityTheory.hasAsymptoticDensity_iff]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have h2 : Tendsto (fun N : ℕ ↦ (Dynamics.prefixCardIcc E N : ℝ) / (N : ℝ)) atTop (𝓝 d) :=
      (h.comp tendsto_natCast_atTop_atTop).congr fun N ↦ by
        simp only [Function.comp_apply, countUpTo_natCast, ← Dynamics.prefixCardIcc_def]
    simpa only [zero_add, sub_add_cancel] using
      (tendsto_natInitialDensity_sub_prefixCardIcc_div E).add h2
  · have h2 : Tendsto (fun N : ℕ ↦ (Dynamics.prefixCardIcc E N : ℝ) / (N : ℝ)) atTop (𝓝 d) := by
      simpa only [sub_zero, sub_sub_cancel] using
        h.sub (tendsto_natInitialDensity_sub_prefixCardIcc_div E)
    simpa only [Function.comp_apply, zero_add, sub_add_cancel] using
      (tendsto_countUpTo_div_sub_floor E).add (h2.comp tendsto_nat_floor_atTop)

/-! ### 2. Lower/upper densities, natural-density criterion, and positive lower density -/
/-- Minimum of the phase profile `P_{ℓ, m}` on `[1, φ ^ 4]`. -/
noncomputable def phaseProfileMin (ℓ m : ℕ) : ℝ :=
  sInf (phaseProfile ℓ m '' Set.Icc 1 (Real.goldenRatio ^ 4))
/-- Unfolding equation for `phaseProfileMin`. -/
theorem phaseProfileMin_def (ℓ m : ℕ) :
    phaseProfileMin ℓ m = sInf (phaseProfile ℓ m '' Set.Icc 1 (Real.goldenRatio ^ 4)) := by rfl
/-- Maximum of the phase profile `P_{ℓ, m}` on `[1, φ ^ 4]`. -/
noncomputable def phaseProfileMax (ℓ m : ℕ) : ℝ :=
  sSup (phaseProfile ℓ m '' Set.Icc 1 (Real.goldenRatio ^ 4))
/-- Unfolding equation for `phaseProfileMax`. -/
theorem phaseProfileMax_def (ℓ m : ℕ) :
    phaseProfileMax ℓ m = sSup (phaseProfile ℓ m '' Set.Icc 1 (Real.goldenRatio ^ 4)) := by rfl
private lemma phaseProfile_image_compact (ℓ m : ℕ) :
    IsCompact (phaseProfile ℓ m '' Set.Icc (1 : ℝ) (φ ^ 4)) :=
  isCompact_Icc.image_of_continuousOn
    ((phaseProfile_continuousOn ℓ m).mono fun _ hx ↦ lt_of_lt_of_le zero_lt_one hx.1)
private lemma phaseProfile_image_nonempty (ℓ m : ℕ) :
    (phaseProfile ℓ m '' Set.Icc (1 : ℝ) (φ ^ 4)).Nonempty :=
  ⟨phaseProfile ℓ m 1, 1, ⟨le_rfl, one_le_pow₀ Real.one_lt_goldenRatio.le⟩, rfl⟩
/-- `phaseProfileMin ℓ m` is attained as the minimum of `phaseProfile ℓ m` on `[1, φ ^ 4]`. -/
theorem phaseProfileMin_mem (ℓ m : ℕ) :
    phaseProfileMin ℓ m ∈ phaseProfile ℓ m '' Set.Icc 1 (Real.goldenRatio ^ 4) :=
  (phaseProfile_image_compact ℓ m).sInf_mem (phaseProfile_image_nonempty ℓ m)
/-- `phaseProfileMax ℓ m` is attained as the maximum of `phaseProfile ℓ m` on `[1, φ ^ 4]`. -/
theorem phaseProfileMax_mem (ℓ m : ℕ) :
    phaseProfileMax ℓ m ∈ phaseProfile ℓ m '' Set.Icc 1 (Real.goldenRatio ^ 4) :=
  (phaseProfile_image_compact ℓ m).sSup_mem (phaseProfile_image_nonempty ℓ m)
private lemma exists_phi_zpow_four_mul_mem_Ico {x : ℝ} (hx : 0 < x) :
    ∃ k : ℤ, φ ^ (4 * k) * x ∈ Set.Ico (1 : ℝ) (φ ^ 4) := by
  have hlog_pos : 0 < Real.log (φ ^ 4) :=
    Real.log_pos (one_lt_pow₀ Real.one_lt_goldenRatio (by norm_num))
  let k : ℤ := -⌊Real.log x / Real.log (φ ^ 4)⌋
  have hprod_pos : 0 < φ ^ (4 * k) * x := mul_pos (zpow_pos Real.goldenRatio_pos _) hx
  have hlog_eq : Real.log (φ ^ (4 * k) * x) = (k : ℝ) * Real.log (φ ^ 4) + Real.log x := by
    rw [Real.log_mul (zpow_pos Real.goldenRatio_pos _).ne' hx.ne', Real.log_zpow, Real.log_pow]
    push_cast; ring
  have hlo := (le_div_iff₀ hlog_pos).mp (Int.floor_le (Real.log x / Real.log (φ ^ 4)))
  have hhi := (div_lt_iff₀ hlog_pos).mp (Int.lt_floor_add_one (Real.log x / Real.log (φ ^ 4)))
  exact ⟨k, (Real.log_nonneg_iff hprod_pos).mp (by rw [hlog_eq]; dsimp [k]; push_cast; linarith),
    (Real.log_lt_log_iff hprod_pos (by positivity)).mp
      (by rw [hlog_eq]; dsimp [k]; push_cast; linarith)⟩
private lemma phaseProfile_mem_image_of_pos (ℓ m : ℕ) {v : ℝ} (hv : 0 < v) :
    phaseProfile ℓ m v ∈ phaseProfile ℓ m '' Set.Icc (1 : ℝ) (φ ^ 4) :=
  let ⟨k, hk1, hk2⟩ := exists_phi_zpow_four_mul_mem_Ico hv
  ⟨φ ^ (4 * k) * v, ⟨hk1, hk2.le⟩, phaseProfile_mul_phi_zpow_four ℓ m k hv⟩
private lemma lower_and_upper_of_asymptotic {ℓ m : ℕ} {E : Set ℕ} {c : ℝ} (hc : 0 < c)
    (hasym : Tendsto (fun X : ℝ ↦ (countUpTo E X : ℝ) / X -
      phaseProfile ℓ m (c * scaleParam X)) atTop (𝓝 0))
    (hsubseq : subseqLimits (fun X : ℝ ↦ (countUpTo E X : ℝ) / X) =
      phaseProfile ℓ m '' Set.Icc 1 (φ ^ 4)) :
    ProbabilityTheory.lowerAsymptoticDensity E = phaseProfileMin ℓ m ∧
      Dynamics.upperNaturalDensity E = phaseProfileMax ℓ m := by
  let f : ℝ → ℝ := fun X ↦ (countUpTo E X : ℝ) / X
  let K : Set ℝ := phaseProfile ℓ m '' Set.Icc (1 : ℝ) (φ ^ 4)
  have hf := eventually_countUpTo_div_Icc E; have hbf := bounded_of_eventually_Icc hf
  have hmem : ∀ X : ℝ, 1 ≤ X → phaseProfile ℓ m (c * scaleParam X) ∈ K := fun _ hX ↦
    phaseProfile_mem_image_of_pos ℓ m (mul_pos hc (by linarith [one_le_scaleParam hX]))
  rw [← lowerDensity_eq_lowerAsymptoticDensity, ← upperDensity_eq_upperNaturalDensity,
    lowerDensity_def, upperDensity_def, phaseProfileMin_def, phaseProfileMax_def]
  refine ⟨le_antisymm ?_ ?_, le_antisymm ?_ ?_⟩
  · obtain ⟨X, hX_top, hX_lim⟩ := (subseqLimits_def f ▸ hsubseq ▸ phaseProfileMin_mem ℓ m)
    exact (liminf_le_liminf_of_le (f := map X atTop) (g := atTop) hX_top hbf.2.2.1
      (bounded_of_eventually_Icc (hX_top.eventually hf)).2.2.2).trans_eq hX_lim.liminf_eq
  · refine le_of_forall_pos_le_add fun ε hε ↦ by
      linarith [le_liminf_of_le hbf.2.2.2 (show ∀ᶠ X : ℝ in atTop, sInf K - ε ≤ f X by
        filter_upwards [eventually_ge_atTop (1 : ℝ), hasym.eventually (Metric.ball_mem_nhds 0 hε)]
          with X hX hball
        rw [Real.dist_eq, sub_zero] at hball
        linarith [(abs_lt.mp hball).1,
          csInf_le (phaseProfile_image_compact ℓ m).bddBelow (hmem X hX)])]
  · refine le_of_forall_pos_le_add fun ε hε ↦ limsup_le_of_le hbf.2.1 ?_
    filter_upwards [eventually_ge_atTop (1 : ℝ), hasym.eventually (Metric.ball_mem_nhds 0 hε)]
      with X hX hball
    rw [Real.dist_eq, sub_zero] at hball
    linarith [(abs_lt.mp hball).2, le_csSup (phaseProfile_image_compact ℓ m).bddAbove (hmem X hX)]
  · obtain ⟨X, hX_top, hX_lim⟩ := (subseqLimits_def f ▸ hsubseq ▸ phaseProfileMax_mem ℓ m)
    exact hX_lim.limsup_eq.symm.trans_le (limsup_le_limsup_of_le (f := map X atTop) (g := atTop)
      hX_top (bounded_of_eventually_Icc (hX_top.eventually hf)).2.1 hbf.1)
private lemma down_lower_upper {ℓ m : ℕ} (hℓ : 1 ≤ ℓ) (hm : 1 ≤ m) :
    ProbabilityTheory.lowerAsymptoticDensity (downOccurrences ℓ m) = phaseProfileMin ℓ m ∧
    Dynamics.upperNaturalDensity (downOccurrences ℓ m) = phaseProfileMax ℓ m :=
  lower_and_upper_of_asymptotic (c := 1) one_pos
    (by simpa only [one_mul] using tendsto_downOccurrences_density_sub_phaseProfile hℓ hm)
    (subseqLimits_downOccurrences_density hℓ hm)
private lemma up_lower_upper {ℓ m : ℕ} (hℓ : 1 ≤ ℓ) (hm : 1 ≤ m) :
    ProbabilityTheory.lowerAsymptoticDensity (upOccurrences ℓ m) = phaseProfileMin ℓ m ∧
    Dynamics.upperNaturalDensity (upOccurrences ℓ m) = phaseProfileMax ℓ m :=
  lower_and_upper_of_asymptotic (c := φ ^ 2) (by positivity)
    (tendsto_upOccurrences_density_sub_phaseProfile hℓ hm)
    (subseqLimits_upOccurrences_density hℓ hm)
/-- Lower asymptotic density of `D_ℓ(m)` equals `min_{[1, φ^4]} P_{ℓ, m}`. -/
theorem lowerAsymptoticDensity_downOccurrences_eq {ℓ m : ℕ} (hℓ : 1 ≤ ℓ) (hm : 1 ≤ m) :
    ProbabilityTheory.lowerAsymptoticDensity (downOccurrences ℓ m) = phaseProfileMin ℓ m :=
  (down_lower_upper hℓ hm).1
/-- Lower asymptotic density of `U_ℓ(m)` equals `min_{[1, φ^4]} P_{ℓ, m}`. -/
theorem lowerAsymptoticDensity_upOccurrences_eq {ℓ m : ℕ} (hℓ : 1 ≤ ℓ) (hm : 1 ≤ m) :
    ProbabilityTheory.lowerAsymptoticDensity (upOccurrences ℓ m) = phaseProfileMin ℓ m :=
  (up_lower_upper hℓ hm).1
/-- Upper natural density of `D_ℓ(m)` equals `max_{[1, φ^4]} P_{ℓ, m}`. -/
theorem upperNaturalDensity_downOccurrences_eq {ℓ m : ℕ} (hℓ : 1 ≤ ℓ) (hm : 1 ≤ m) :
    Dynamics.upperNaturalDensity (downOccurrences ℓ m) = phaseProfileMax ℓ m :=
  (down_lower_upper hℓ hm).2
/-- Upper natural density of `U_ℓ(m)` equals `max_{[1, φ^4]} P_{ℓ, m}`. -/
theorem upperNaturalDensity_upOccurrences_eq {ℓ m : ℕ} (hℓ : 1 ≤ ℓ) (hm : 1 ≤ m) :
    Dynamics.upperNaturalDensity (upOccurrences ℓ m) = phaseProfileMax ℓ m :=
  (up_lower_upper hℓ hm).2
private lemma phaseProfileMin_eq_max_iff_localDensity_const (ℓ m : ℕ) :
    phaseProfileMin ℓ m = phaseProfileMax ℓ m ↔
      ∃ c : ℝ, ∀ θ ∈ JInterval, localDensity ℓ m θ = c := by
  refine ⟨fun heq ↦ ⟨phaseProfileMin ℓ m, fun θ hθ ↦ ?_⟩, fun ⟨c, hc⟩ ↦ ?_⟩
  · have hP_const : ∀ v : ℝ, 0 < v → phaseProfile ℓ m v = phaseProfileMin ℓ m := fun v hv ↦
      le_antisymm ((le_csSup (phaseProfile_image_compact ℓ m).bddAbove
        (phaseProfile_mem_image_of_pos ℓ m hv)).trans heq.symm.le)
        (csInf_le (phaseProfile_image_compact ℓ m).bddBelow (phaseProfile_mem_image_of_pos ℓ m hv))
    obtain ⟨v, hv, rfl⟩ := (thetaFn_image_Ioi.symm ▸ hθ : θ ∈ thetaFn '' Set.Ioi 0)
    have hd2 : HasDerivAt (fun x ↦ x * phaseProfile ℓ m x) (phaseProfileMin ℓ m) v :=
      (by simpa using (hasDerivAt_id' v).mul_const (phaseProfileMin ℓ m) :
        HasDerivAt (fun x ↦ x * phaseProfileMin ℓ m) (phaseProfileMin ℓ m) v).congr_of_eventuallyEq
        (Filter.eventually_of_mem (isOpen_Ioi.mem_nhds hv) fun x hx ↦ by dsimp; rw [hP_const x hx])
    rw [← phaseIntegrand_def]; exact (hasDerivAt_mul_phaseProfile ℓ m hv).unique hd2
  · have hP_const : ∀ lam : ℝ, 0 < lam → phaseProfile ℓ m lam = c := fun lam hlam ↦ by
      have hcongr : ∫ v in Set.Ioc (0 : ℝ) lam, phaseIntegrand ℓ m v =
          ∫ _v in Set.Ioc (0 : ℝ) lam, c := setIntegral_congr_fun measurableSet_Ioc fun v hv ↦ by
        rw [phaseIntegrand_def]; exact hc _ (thetaFn_mem_JInterval hv.1)
      rw [phaseProfile_def, intervalIntegral.integral_of_le hlam.le, hcongr, setIntegral_const,
        smul_eq_mul, Measure.real, Real.volume_Ioc, ENNReal.toReal_ofReal (sub_nonneg.mpr hlam.le),
        sub_zero]; field_simp [hlam.ne']
    have hK : phaseProfile ℓ m '' Set.Icc (1 : ℝ) (φ ^ 4) = {c} := Set.ext fun y ↦ by
      simp only [Set.mem_image, Set.mem_Icc, Set.mem_singleton_iff]
      exact ⟨fun ⟨x, ⟨hx1, _⟩, hy⟩ ↦ hy ▸ hP_const x (lt_of_lt_of_le zero_lt_one hx1),
        fun hy ↦ ⟨1, ⟨le_rfl, one_le_pow₀ Real.one_lt_goldenRatio.le⟩, hy ▸ hP_const 1 one_pos⟩⟩
    rw [phaseProfileMin_def, phaseProfileMax_def, hK, csInf_singleton, csSup_singleton]
/-- `D_ℓ(m)` has a natural density iff `localDensity ℓ m` is constant on `J`. -/
theorem exists_hasAsymptoticDensity_downOccurrences_iff {ℓ m : ℕ} (hℓ : 1 ≤ ℓ) (hm : 1 ≤ m) :
    (∃ d : ℝ, ProbabilityTheory.HasAsymptoticDensity (downOccurrences ℓ m) d) ↔
      ∃ c : ℝ, ∀ θ ∈ JInterval, localDensity ℓ m θ = c := by
  rw [ProbabilityTheory.exists_hasAsymptoticDensity_iff_lower_eq_upper,
    lowerAsymptoticDensity_downOccurrences_eq hℓ hm,
    upperNaturalDensity_downOccurrences_eq hℓ hm, phaseProfileMin_eq_max_iff_localDensity_const]
/-- `U_ℓ(m)` has a natural density iff `localDensity ℓ m` is constant on `J`. -/
theorem exists_hasAsymptoticDensity_upOccurrences_iff {ℓ m : ℕ} (hℓ : 1 ≤ ℓ) (hm : 1 ≤ m) :
    (∃ d : ℝ, ProbabilityTheory.HasAsymptoticDensity (upOccurrences ℓ m) d) ↔
      ∃ c : ℝ, ∀ θ ∈ JInterval, localDensity ℓ m θ = c := by
  rw [ProbabilityTheory.exists_hasAsymptoticDensity_iff_lower_eq_upper,
    lowerAsymptoticDensity_upOccurrences_eq hℓ hm,
    upperNaturalDensity_upOccurrences_eq hℓ hm, phaseProfileMin_eq_max_iff_localDensity_const]
/-- For `ℓ, m ≥ 1`, `D_ℓ(m)` and `U_ℓ(m)` have identical natural-density statements. -/
theorem hasAsymptoticDensity_downOccurrences_iff_upOccurrences {ℓ m : ℕ}
    (hℓ : 1 ≤ ℓ) (hm : 1 ≤ m) (d : ℝ) :
    ProbabilityTheory.HasAsymptoticDensity (downOccurrences ℓ m) d ↔
      ProbabilityTheory.HasAsymptoticDensity (upOccurrences ℓ m) d := by
  rw [ProbabilityTheory.hasAsymptoticDensity_iff_lower_eq_upper,
    ProbabilityTheory.hasAsymptoticDensity_iff_lower_eq_upper,
    lowerAsymptoticDensity_downOccurrences_eq hℓ hm, lowerAsymptoticDensity_upOccurrences_eq hℓ hm,
    upperNaturalDensity_downOccurrences_eq hℓ hm, upperNaturalDensity_upOccurrences_eq hℓ hm]
private lemma pos_phaseProfileMin_iff (ℓ m : ℕ) :
    0 < phaseProfileMin ℓ m ↔ ∃ θ ∈ JInterval, localDensity ℓ m θ ≠ 0 := by
  refine ⟨fun hpos ↦ ?_, fun ⟨θ₀, hθ₀, hne⟩ ↦ ?_⟩
  · by_contra hzero; push Not at hzero
    have hP1 : phaseProfile ℓ m 1 = 0 := by
      have hcongr : ∫ v in Set.Ioc (0 : ℝ) 1, phaseIntegrand ℓ m v =
          ∫ _v in Set.Ioc (0 : ℝ) 1, (0 : ℝ) :=
        setIntegral_congr_fun measurableSet_Ioc fun v hv ↦ by
          rw [phaseIntegrand_def]; exact hzero _ (thetaFn_mem_JInterval hv.1)
      rw [phaseProfile_def, intervalIntegral.integral_of_le zero_le_one, hcongr, integral_zero,
        mul_zero]
    rw [phaseProfileMin_def] at hpos
    linarith [hP1 ▸ csInf_le (phaseProfile_image_compact ℓ m).bddBelow
      ⟨1, ⟨le_rfl, one_le_pow₀ Real.one_lt_goldenRatio.le⟩, rfl⟩]
  · have hθ_pos : 0 < localDensity ℓ m θ₀ := lt_of_le_of_ne (localDensity_nonneg ℓ m θ₀) hne.symm
    obtain ⟨v₀, hv₀, rfl⟩ := (thetaFn_image_Ioi.symm ▸ hθ₀ : θ₀ ∈ thetaFn '' Set.Ioi 0)
    obtain ⟨lam₀, ⟨hlam1, _⟩, hmin_eq⟩ := phaseProfileMin_mem ℓ m
    have hlam : 0 < lam₀ := lt_of_lt_of_le zero_lt_one hlam1
    rw [← hmin_eq, phaseProfile_eq_cycle_average ℓ m hlam]
    have hq_lt1 : φ ^ (-4 : ℤ) < 1 := by
      rw [← zpow_zero φ]; exact (zpow_lt_zpow_iff_right₀ Real.one_lt_goldenRatio).mpr (by norm_num)
    have hlo_pos : 0 < φ ^ (-4 : ℤ) * lam₀ := mul_pos (zpow_pos Real.goldenRatio_pos _) hlam
    obtain ⟨k, hk1, hk2⟩ := exists_phi_zpow_four_mul_mem_Ico (div_pos hv₀ hlo_pos)
    have hv₁_mem : φ ^ (4 * k) * v₀ ∈ Set.Icc (φ ^ (-4 : ℤ) * lam₀) lam₀ := by
      have hm : φ ^ (4 * k) * (v₀ / (φ ^ (-4 : ℤ) * lam₀)) =
          φ ^ (4 * k) * v₀ / (φ ^ (-4 : ℤ) * lam₀) := by ring
      rw [hm, one_le_div hlo_pos] at hk1; rw [hm, div_lt_iff₀ hlo_pos] at hk2
      exact ⟨hk1, (hk2.trans_eq (by
        rw [show (φ ^ 4 : ℝ) = φ ^ (4 : ℤ) from (zpow_natCast φ 4).symm, ← mul_assoc,
          ← zpow_add₀ Real.goldenRatio_ne_zero, add_neg_cancel, zpow_zero, one_mul])).le⟩
    exact mul_pos (div_pos one_pos (mul_pos hlam (sub_pos.mpr hq_lt1)))
      (intervalIntegral.integral_pos (by nlinarith)
        ((phaseIntegrand_continuousOn ℓ m).mono fun _ hx ↦ lt_of_lt_of_le hlo_pos hx.1)
        (fun v _ ↦ phaseIntegrand_nonneg ℓ m v)
        ⟨φ ^ (4 * k) * v₀, hv₁_mem, by
          rwa [phaseIntegrand_mul_phi_zpow_four ℓ m k hv₀, phaseIntegrand_def]⟩)

/-- `D_ℓ(m)` has positive lower asymptotic density iff `g_{ℓ, m}` does not vanish on `J`. -/
theorem pos_lowerAsymptoticDensity_downOccurrences_iff {ℓ m : ℕ} (hℓ : 1 ≤ ℓ) (hm : 1 ≤ m) :
    0 < ProbabilityTheory.lowerAsymptoticDensity (downOccurrences ℓ m) ↔
      ∃ θ ∈ JInterval, localDensity ℓ m θ ≠ 0 := by
  rw [lowerAsymptoticDensity_downOccurrences_eq hℓ hm, pos_phaseProfileMin_iff]
/-- `U_ℓ(m)` has positive lower asymptotic density iff `g_{ℓ, m}` does not vanish on `J`. -/
theorem pos_lowerAsymptoticDensity_upOccurrences_iff {ℓ m : ℕ} (hℓ : 1 ≤ ℓ) (hm : 1 ≤ m) :
    0 < ProbabilityTheory.lowerAsymptoticDensity (upOccurrences ℓ m) ↔
      ∃ θ ∈ JInterval, localDensity ℓ m θ ≠ 0 := by
  rw [lowerAsymptoticDensity_upOccurrences_eq hℓ hm, pos_phaseProfileMin_iff]

/-! ### 3. Abel summation, block integration, and logarithmic density (`eq:log-density`) -/
/-- Partial summation identity for the reciprocal sum over `E ∩ [1, X]`. -/
theorem partial_summation_inv (E : Set ℕ) {X : ℝ} (hX : 1 ≤ X) :
    ∑ n ∈ Finset.Icc 1 ⌊X⌋₊, E.indicator (fun k ↦ (1 : ℝ) / (k : ℝ)) n =
      (countUpTo E X : ℝ) / X + ∫ t in (1 : ℝ)..X, (countUpTo E t : ℝ) / t ^ 2 := by
  classical
  let c : ℕ → ℝ := fun k ↦ (E ∩ Set.Ici 1).indicator (fun _ ↦ (1 : ℝ)) k
  have hc0 : c 0 = 0 := Set.indicator_of_notMem (fun h ↦ by simpa using h.2) _
  have hf_deriv : ∀ t ∈ Set.Icc (1 : ℝ) X, HasDerivAt (fun u : ℝ ↦ 1 / u) (-(1 / t ^ 2)) t :=
    fun t ht ↦ by simpa [one_div, neg_div] using hasDerivAt_inv (by linarith [ht.1] : t ≠ 0)
  have hf_int : IntegrableOn (deriv fun u : ℝ ↦ 1 / u) (Set.Icc (1 : ℝ) X) :=
    ((continuousOn_const.div (continuousOn_id.pow 2) fun t (ht : t ∈ Set.Icc (1 : ℝ) X) ↦
      pow_ne_zero 2 (by linarith [ht.1] : t ≠ 0)).neg).integrableOn_Icc.congr_fun
      (fun t ht ↦ (hf_deriv t ht).deriv.symm) measurableSet_Icc
  have herase : ∀ N : ℕ, (Finset.Icc 0 N).erase 0 = Finset.Icc 1 N := fun _ ↦ by
    ext; simp only [Finset.mem_erase, Finset.mem_Icc]; omega
  have hsum_c : ∀ t : ℝ, 0 ≤ t → (∑ k ∈ Finset.Icc 0 ⌊t⌋₊, c k) = (countUpTo E t : ℝ) :=
    fun t ht ↦ by
      rw [countUpTo_eq_prefixCardIcc E ht, Dynamics.prefixCardIcc_eq_card_filter,
        ← Finset.add_sum_erase _ _ (Finset.mem_Icc.mpr ⟨le_rfl, Nat.zero_le _⟩), hc0, zero_add,
        herase, Finset.card_eq_sum_ones, Nat.cast_sum, Nat.cast_one, Finset.sum_filter]
      exact Finset.sum_congr rfl fun k hk ↦ by
        simp [c, Set.indicator, (Finset.mem_Icc.mp hk).1]
  have hab := sum_mul_eq_sub_integral_mul₀ c hc0 X
    (fun t ht ↦ (hf_deriv t ht).differentiableAt) hf_int
  have hlhs : (∑ k ∈ Finset.Icc 0 ⌊X⌋₊, (1 / (k : ℝ)) * c k) =
      ∑ n ∈ Finset.Icc 1 ⌊X⌋₊, E.indicator (fun k ↦ (1 : ℝ) / (k : ℝ)) n := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_Icc.mpr ⟨le_rfl, Nat.zero_le _⟩), hc0, mul_zero,
      zero_add, herase]
    exact Finset.sum_congr rfl fun k hk ↦ by
      simp [c, Set.indicator, (Finset.mem_Icc.mp hk).1, mul_ite]
  have hint_eq : (∫ t in Set.Ioc (1 : ℝ) X,
      deriv (fun u : ℝ ↦ 1 / u) t * ∑ k ∈ Finset.Icc 0 ⌊t⌋₊, c k) =
      -(∫ t in (1 : ℝ)..X, (countUpTo E t : ℝ) / t ^ 2) := by
    rw [intervalIntegral.integral_of_le hX, ← integral_neg]
    exact setIntegral_congr_fun measurableSet_Ioc fun t ht ↦ by
      rw [(hf_deriv t ⟨ht.1.le, ht.2⟩).deriv, hsum_c t (by linarith [ht.1])]; ring
  rw [hlhs, hsum_c X (by linarith), hint_eq] at hab
  linarith [show (1 / X) * (countUpTo E X : ℝ) = (countUpTo E X : ℝ) / X by ring]
private lemma intervalIntegrable_one_div {a b : ℝ} (ha : 1 ≤ a) (hab : a ≤ b) :
    IntervalIntegrable (fun t : ℝ ↦ (1 : ℝ) / t) volume a b :=
  ContinuousOn.intervalIntegrable_of_Icc hab
    (continuousOn_const.div continuousOn_id fun _ ht ↦ by linarith [ht.1])
private lemma integral_one_div_eq_log {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ∫ t in a..b, (1 : ℝ) / t = Real.log b - Real.log a := by
  simpa [one_div, Real.log_div hb.ne' ha.ne'] using integral_inv_of_pos ha hb
private lemma intervalIntegrable_countUpTo_div_sq (E : Set ℕ) {a b : ℝ} (ha : 1 ≤ a) (hab : a ≤ b) :
    IntervalIntegrable (fun t : ℝ ↦ (countUpTo E t : ℝ) / t ^ 2) volume a b := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
  have hmono : Monotone (fun t : ℝ ↦ (countUpTo E t : ℝ)) := fun _ y hxy ↦ by
    dsimp only; rw [countUpTo_def, countUpTo_def]
    exact Nat.cast_le.mpr (Set.ncard_le_ncard
      (Set.inter_subset_inter_right E fun _ ⟨h1, h2⟩ ↦ ⟨h1, h2.trans hxy⟩)
      ((Set.finite_Icc 1 ⌊max y 0⌋₊).subset fun _ ⟨_, h1, h2⟩ ↦
        ⟨h1, Nat.le_floor (h2.trans (le_max_left y 0))⟩))
  refine MeasureTheory.IntegrableOn.of_bound (by simp [Real.volume_Ioc])
    (hmono.measurable.div (measurable_id.pow_const 2)).aestronglyMeasurable 1 ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  have ht1 : 1 ≤ t := ha.trans ht.1.le
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity),
    show (countUpTo E t : ℝ) / t ^ 2 = ((countUpTo E t : ℝ) / t) / t by ring]
  exact (div_le_div₀ zero_le_one (countUpTo_div_le_one E ht1) zero_lt_one ht1).trans_eq (div_one 1)
private lemma evenScaleIndex_eq_of_mem_Ico {r : ℕ} (hr : 1 ≤ r) {t : ℝ}
    (hlo : (Nat.fib (2 * r) : ℝ) ^ 2 ≤ t) (hhi : t < (Nat.fib (2 * r + 2) : ℝ) ^ 2) :
    evenScaleIndex t = 2 * r := by
  have ht1 : 1 ≤ t := le_trans (by exact_mod_cast Nat.one_le_pow 2 _ (Nat.fib_pos.mpr (by omega)))
    hlo
  have hle : 2 * r ≤ evenScaleIndex t := by
    rw [evenScaleIndex_def]
    refine le_csSup ⟨max 5 ⌊t⌋₊, fun s hs ↦ ?_⟩ ⟨by omega, even_two_mul r, hlo⟩
    rcases lt_or_ge s 5 with hs5 | hs5
    · exact le_trans hs5.le (le_max_left _ _)
    · have hfib : (s : ℝ) ≤ Nat.fib s := by exact_mod_cast Nat.le_fib_self hs5
      have h1 : (1 : ℝ) ≤ Nat.fib s := by linarith [show (5 : ℝ) ≤ s by exact_mod_cast hs5]
      exact le_trans (Nat.le_floor (le_trans (by nlinarith) hs.2.2)) (le_max_right _ _)
  have hge : evenScaleIndex t ≤ 2 * r := by
    by_contra hgt; push Not at hgt; obtain ⟨k, hk⟩ := even_evenScaleIndex ht1
    have hmono : (Nat.fib (2 * r + 2) : ℝ) ^ 2 ≤ (Nat.fib (evenScaleIndex t) : ℝ) ^ 2 :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast Nat.fib_mono (by omega)) 2
    linarith [fib_sq_evenScaleIndex_le ht1]
  omega
private lemma integral_mul_periodic_div_eq {h : ℝ → ℝ} (hcont : ContinuousOn h (Set.Ioi 0))
    (hper : ∀ v : ℝ, 0 < v → h (φ ^ 4 * v) = h v) {a : ℝ} (ha : 0 < a) :
    ∫ v in a..(φ ^ 4 * a), h v / v = ∫ v in (1 : ℝ)..(φ ^ 4), h v / v := by
  have hdiv : ContinuousOn (fun v ↦ h v / v) (Set.Ioi 0) :=
    hcont.div continuousOn_id fun _ hv ↦ hv.ne'
  have hint : ∀ x y : ℝ, 0 < x → 0 < y → IntervalIntegrable (fun v ↦ h v / v) volume x y :=
    fun _ _ hx hy ↦ ContinuousOn.intervalIntegrable (hdiv.mono fun _ hv ↦
      (Set.mem_uIcc.mp hv).elim (fun h1 ↦ lt_of_lt_of_le hx h1.1) (fun h1 ↦ lt_of_lt_of_le hy h1.1))
  let G : ℝ → ℝ := fun x ↦ ∫ v in (1 : ℝ)..x, h v / v
  have hG : ∀ x : ℝ, 0 < x → HasDerivAt G (h x / x) x := fun x hx ↦
    intervalIntegral.integral_hasDerivAt_right (hint 1 x one_pos hx)
      (hdiv.stronglyMeasurableAtFilter isOpen_Ioi x hx) (hdiv.continuousAt (isOpen_Ioi.mem_nhds hx))
  let F : ℝ → ℝ := fun x ↦ G (φ ^ 4 * x) - G x
  have hF_eq : ∀ x : ℝ, 0 < x → F x = ∫ v in x..(φ ^ 4 * x), h v / v := fun x hx ↦ by
    dsimp [F, G]; linarith [intervalIntegral.integral_add_adjacent_intervals
      (hint 1 x one_pos hx) (hint x (φ ^ 4 * x) hx (mul_pos (by positivity) hx))]
  have hF_deriv : ∀ x ∈ Set.Ioi (0 : ℝ), HasDerivAt F 0 x := fun x hx ↦ by
    have h1 := (hG (φ ^ 4 * x) (mul_pos (by positivity) hx)).comp x
      (by simpa using (hasDerivAt_id' x).const_mul (φ ^ 4))
    exact (show h (φ ^ 4 * x) / (φ ^ 4 * x) * φ ^ 4 - h x / x = 0 by
      rw [hper x hx]; field_simp [Real.goldenRatio_ne_zero, hx.ne']; ring) ▸ h1.sub (hG x hx)
  rw [← hF_eq a ha, isOpen_Ioi.is_const_of_deriv_eq_zero isPreconnected_Ioi
    (fun x hx ↦ (hF_deriv x hx).differentiableAt.differentiableWithinAt)
    (fun x hx ↦ (hF_deriv x hx).deriv) ha one_pos, hF_eq 1 one_pos, mul_one]
private lemma intervalIntegral_comp_scale_div {Q : ℝ → ℝ} {c a b : ℝ} (hc : 0 < c) :
    ∫ t in (c * a)..(c * b), Q (t / c) / t = ∫ lam in a..b, Q lam / lam := by
  have h := intervalIntegral.integral_comp_mul_left (fun t ↦ Q (t / c) / t) (a := a) (b := b) hc.ne'
  rw [show (fun x : ℝ ↦ Q (c * x / c) / (c * x)) = fun x ↦ c⁻¹ * (Q x / x) from funext fun x ↦ by
    rw [mul_div_cancel_left₀ _ hc.ne']; ring, intervalIntegral.integral_const_mul, smul_eq_mul] at h
  exact (mul_left_cancel₀ (inv_ne_zero hc.ne') h).symm
private lemma intervalIntegrable_Q_scaleParam_block (ℓ m : ℕ) {c : ℝ} (hc : 0 < c) {r : ℕ}
    (hr : 1 ≤ r) {b : ℝ} (hlo : (Nat.fib (2 * r) : ℝ) ^ 2 ≤ b)
    (hhi : b ≤ (Nat.fib (2 * r + 2) : ℝ) ^ 2) :
    IntervalIntegrable (fun t ↦ phaseProfile ℓ m (c * scaleParam t) / t)
      volume ((Nat.fib (2 * r) : ℝ) ^ 2) b ∧
    ∫ t in ((Nat.fib (2 * r) : ℝ) ^ 2)..b, phaseProfile ℓ m (c * scaleParam t) / t =
      ∫ lam in (1 : ℝ)..(b / (Nat.fib (2 * r) : ℝ) ^ 2), phaseProfile ℓ m (c * lam) / lam := by
  set Fsq : ℝ := (Nat.fib (2 * r) : ℝ) ^ 2
  have hFsq_pos : 0 < Fsq := by have := Nat.fib_pos.mpr (show 0 < 2 * r by omega); positivity
  let g : ℝ → ℝ := fun t ↦ phaseProfile ℓ m (c * (t / Fsq)) / t
  have hg_int : IntervalIntegrable g volume Fsq b := ContinuousOn.intervalIntegrable_of_Icc hlo <|
    ((phaseProfile_continuousOn ℓ m).comp (continuousOn_const.mul (continuousOn_id.div_const Fsq))
      fun _ (ht : _ ∈ Set.Icc Fsq b) ↦ mul_pos hc (div_pos (lt_of_lt_of_le hFsq_pos ht.1) hFsq_pos))
      |>.div continuousOn_id fun _ (ht : _ ∈ Set.Icc Fsq b) ↦ (lt_of_lt_of_le hFsq_pos ht.1).ne'
  have hae : ∀ᵐ t ∂volume, t ∈ Set.uIoc Fsq b → phaseProfile ℓ m (c * scaleParam t) / t = g t := by
    filter_upwards [(ae_iff.mpr (by simp : volume {t : ℝ | ¬ t ≠ b} = 0))] with t htb htmem
    rw [Set.uIoc_of_le hlo] at htmem; dsimp [g]
    rw [scaleParam_def, evenScaleIndex_eq_of_mem_Ico hr htmem.1.le
      (lt_of_lt_of_le (lt_of_le_of_ne htmem.2 htb) hhi)]
  refine ⟨hg_int.congr_ae ((ae_restrict_iff' measurableSet_uIoc).mpr
    (hae.mono fun _ h hx ↦ (h hx).symm)), ?_⟩
  rw [intervalIntegral.integral_congr_ae hae]
  have hcomp := intervalIntegral_comp_scale_div (Q := fun lam ↦ phaseProfile ℓ m (c * lam))
    (a := 1) (b := b / Fsq) hFsq_pos
  rwa [mul_one, mul_div_cancel₀ _ hFsq_pos.ne'] at hcomp
private lemma block_decomp_Q_scaleParam (ℓ m : ℕ) {c : ℝ} (hc : 0 < c) {X : ℝ} (hX : 1 ≤ X) :
    let R := evenScaleIndex X / 2
    IntervalIntegrable (fun t ↦ phaseProfile ℓ m (c * scaleParam t) / t) volume (1 : ℝ) X ∧
    ∫ t in (1 : ℝ)..X, phaseProfile ℓ m (c * scaleParam t) / t =
      (∑ r ∈ Finset.Ico 1 R,
        ∫ lam in (1 : ℝ)..((Nat.fib (2 * r + 2) : ℝ) ^ 2 / (Nat.fib (2 * r) : ℝ) ^ 2),
          phaseProfile ℓ m (c * lam) / lam) +
      ∫ t in ((Nat.fib (2 * R) : ℝ) ^ 2)..X, phaseProfile ℓ m (c * scaleParam t) / t := by
  intro R
  have h2R : 2 * R = evenScaleIndex X := by
    obtain ⟨_, hk⟩ := even_evenScaleIndex hX; dsimp [R]; omega
  have hR1 : 1 ≤ R := by have := two_le_evenScaleIndex hX; omega
  let fn : ℝ → ℝ := fun t ↦ phaseProfile ℓ m (c * scaleParam t) / t
  have hprefix : ∀ k : ℕ, 1 ≤ k → IntervalIntegrable fn volume 1 ((Nat.fib (2 * k) : ℝ) ^ 2) ∧
      ∫ t in (1 : ℝ)..((Nat.fib (2 * k) : ℝ) ^ 2), fn t = ∑ r ∈ Finset.Ico 1 k,
        ∫ lam in (1 : ℝ)..((Nat.fib (2 * r + 2) : ℝ) ^ 2 / (Nat.fib (2 * r) : ℝ) ^ 2),
          phaseProfile ℓ m (c * lam) / lam := fun k hk ↦ by
    induction k, hk using Nat.le_induction with
    | base =>
      simp only [mul_one, Nat.fib_two, Nat.cast_one, one_pow, Finset.Ico_self, Finset.sum_empty,
        intervalIntegral.integral_same]; exact ⟨IntervalIntegrable.refl, trivial⟩
    | succ k hk ih =>
      have hblk := intervalIntegrable_Q_scaleParam_block ℓ m hc hk
        (pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr (Nat.fib_mono (by omega))) 2) le_rfl
      rw [show 2 * (k + 1) = 2 * k + 2 by omega, Finset.sum_Ico_succ_top hk]
      exact ⟨ih.1.trans hblk.1,
        (intervalIntegral.integral_add_adjacent_intervals ih.1 hblk.1).symm.trans
          (by rw [ih.2, hblk.2])⟩
  have hpre := hprefix R hR1
  have htail := intervalIntegrable_Q_scaleParam_block ℓ m hc hR1 (b := X)
    (h2R ▸ fib_sq_evenScaleIndex_le hX) (h2R ▸ (lt_fib_sq_evenScaleIndex_add_two hX).le)
  exact ⟨hpre.1.trans htail.1,
    (intervalIntegral.integral_add_adjacent_intervals hpre.1 htail.1).symm.trans (by rw [hpre.2])⟩
private lemma tendsto_two_mul_atTop : Tendsto (fun r : ℕ ↦ 2 * r) atTop atTop :=
  tendsto_atTop_atTop.mpr fun M ↦ ⟨M, fun _ hr ↦ by omega⟩
private lemma tendsto_fib_even_ratio_sq :
    Tendsto (fun r : ℕ ↦ (Nat.fib (2 * r + 2) : ℝ) ^ 2 / (Nat.fib (2 * r) : ℝ) ^ 2)
      atTop (𝓝 (φ ^ 4)) := by
  have hsqrt_ne : (1 / √5 : ℝ) ≠ 0 := by positivity
  have hdiv := (((tendsto_kappa.comp ((tendsto_add_atTop_nat 2).comp tendsto_two_mul_atTop)).div
    (tendsto_kappa.comp tendsto_two_mul_atTop) hsqrt_ne).pow 2).mul_const (φ ^ 4)
  rw [div_self hsqrt_ne, one_pow, one_mul] at hdiv
  refine hdiv.congr' ((eventually_ge_atTop 1).mono fun r hr ↦ ?_)
  have hFne : (Nat.fib (2 * r) : ℝ) ≠ 0 := by exact_mod_cast (Nat.fib_pos.mpr (by omega)).ne'
  have hne := Real.goldenRatio_ne_zero; simp only [Pi.div_apply, Function.comp_apply, kappa_def]
  have hz : φ ^ (-((2 * r + 2 : ℕ) : ℤ)) / φ ^ (-((2 * r : ℕ) : ℤ)) = (φ ^ 2)⁻¹ := by
    rw [← zpow_sub₀ hne, show -((2 * r + 2 : ℕ) : ℤ) - -((2 * r : ℕ) : ℤ) = -(2 : ℤ) by omega,
      zpow_neg]; norm_cast
  rw [show (Nat.fib (2 * r + 2) : ℝ) * φ ^ (-((2 * r + 2 : ℕ) : ℤ)) /
      ((Nat.fib (2 * r) : ℝ) * φ ^ (-((2 * r : ℕ) : ℤ))) =
      (Nat.fib (2 * r + 2) : ℝ) / (Nat.fib (2 * r) : ℝ) * (φ ^ 2)⁻¹ by rw [← hz]; ring]
  field_simp [hFne, hne]
private lemma tendsto_log_fib_even_sq_div :
    Tendsto (fun r : ℕ ↦ Real.log ((Nat.fib (2 * r) : ℝ) ^ 2) / (r : ℝ))
      atTop (𝓝 (4 * Real.log φ)) := by
  have hsum := ((((Real.continuousAt_log (by positivity : (1 / √5 : ℝ) ≠ 0)).tendsto.comp
    (tendsto_kappa.comp tendsto_two_mul_atTop)).const_mul 2).mul
    (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)).add_const (4 * Real.log φ)
  rw [mul_zero, zero_add] at hsum
  refine hsum.congr' ((eventually_ge_atTop 1).mono fun r hr ↦ ?_)
  have hF_pos : (0 : ℝ) < Nat.fib (2 * r) := by exact_mod_cast Nat.fib_pos.mpr (by omega)
  have hk_pos : 0 < kappa (2 * r) := by
    rw [kappa_def]; exact mul_pos hF_pos (zpow_pos Real.goldenRatio_pos _)
  have hF_eq : (Nat.fib (2 * r) : ℝ) = kappa (2 * r) * φ ^ (2 * r) := by
    rw [kappa_def, zpow_neg, zpow_natCast, mul_assoc,
      inv_mul_cancel₀ (pow_ne_zero _ Real.goldenRatio_ne_zero), mul_one]
  simp only [Function.comp_apply]
  rw [Real.log_pow, hF_eq, Real.log_mul hk_pos.ne' (pow_ne_zero _ Real.goldenRatio_ne_zero),
    Real.log_pow]; push_cast; field_simp [Nat.cast_ne_zero.mpr (show r ≠ 0 by omega)]; ring

private lemma tendsto_cesaro_Ico {a : ℕ → ℝ} {L : ℝ} (ha : Tendsto a atTop (𝓝 L)) :
    Tendsto (fun R : ℕ ↦ (∑ r ∈ Finset.Ico 1 R, a r) / (R : ℝ)) atTop (𝓝 L) := by
  rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨N₀, hN₀⟩ := (Metric.tendsto_atTop.mp ha) (ε / 2) (half_pos hε)
  let M : ℕ := max N₀ 1; let C : ℝ := |L| + ∑ r ∈ Finset.Ico 1 M, |a r - L|
  obtain ⟨K, hK⟩ := exists_nat_gt (2 * C / ε)
  refine ⟨max M (max K 1), fun R hR ↦ ?_⟩
  have hMR : M ≤ R := le_trans (le_max_left _ _) hR
  have hKR : K ≤ R := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hR)
  have hR1 : 1 ≤ R := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hR)
  have hRpos : (0 : ℝ) < (R : ℝ) := by exact_mod_cast hR1
  have hdiff : (∑ r ∈ Finset.Ico 1 R, a r) / (R : ℝ) - L =
      (((∑ r ∈ Finset.Ico 1 M, (a r - L)) - L) + ∑ r ∈ Finset.Ico M R, (a r - L)) / (R : ℝ) := by
    have := Finset.sum_Ico_consecutive (fun r ↦ a r - L) (le_max_right N₀ 1) hMR
    rw [show (∑ r ∈ Finset.Ico 1 M, (a r - L)) - L + ∑ r ∈ Finset.Ico M R, (a r - L) =
        (∑ r ∈ Finset.Ico 1 R, (a r - L)) - L by linarith, Finset.sum_sub_distrib,
      Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, Nat.cast_sub hR1, Nat.cast_one]
    field_simp [hRpos.ne']; ring
  have htail : |∑ r ∈ Finset.Ico M R, (a r - L)| ≤ (R : ℝ) * (ε / 2) :=
    ((Finset.abs_sum_le_sum_abs _ _).trans <| Finset.sum_le_sum fun r hr ↦ by
      simpa [Real.dist_eq] using (hN₀ r ((le_max_left N₀ 1).trans (Finset.mem_Ico.mp hr).1)).le
    ).trans <| by
      rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.sub_le R M) (half_pos hε).le
  have hhead : |(∑ r ∈ Finset.Ico 1 M, (a r - L)) - L| ≤ C :=
    (abs_sub _ _).trans (by linarith [Finset.abs_sum_le_sum_abs (fun r ↦ a r - L) (Finset.Ico 1 M)])
  have hC_lt : C / (R : ℝ) < ε / 2 := (div_lt_iff₀ hRpos).mpr <| by
    linarith [(div_lt_iff₀ hε).mp (hK.trans_le (by exact_mod_cast hKR : (K : ℝ) ≤ R))]
  rw [Real.dist_eq, hdiff, abs_div, abs_of_pos hRpos]
  exact ((div_le_div_of_nonneg_right ((abs_add_le _ _).trans (add_le_add hhead htail))
    hRpos.le).trans_eq (by rw [add_div, mul_div_cancel_left₀ _ hRpos.ne'])).trans_lt (by linarith)
private lemma tendsto_half_evenScaleIndex_atTop :
    Tendsto (fun X : ℝ ↦ evenScaleIndex X / 2) atTop atTop :=
  tendsto_atTop_atTop.mpr fun M ↦
    let ⟨X₀, hX₀⟩ := tendsto_atTop_atTop.mp tendsto_evenScaleIndex_atTop (2 * M)
    ⟨X₀, fun X hX ↦ by have := hX₀ X hX; omega⟩
private lemma tendsto_half_evenScaleIndex_div_log :
    Tendsto (fun X : ℝ ↦ ((evenScaleIndex X / 2 : ℕ) : ℝ) / Real.log X)
      atTop (𝓝 (1 / (4 * Real.log φ))) := by
  have hlogφ : 0 < Real.log φ := Real.log_pos Real.one_lt_goldenRatio
  have hR_top := tendsto_half_evenScaleIndex_atTop
  have h2R_eq : ∀ {X : ℝ}, 1 ≤ X → 2 * (evenScaleIndex X / 2) = evenScaleIndex X := fun hX ↦ by
    obtain ⟨_, hk⟩ := even_evenScaleIndex hX; omega
  have hhi : Tendsto (fun X : ℝ ↦ Real.log ((Nat.fib (2 * (evenScaleIndex X / 2 + 1)) : ℝ) ^ 2) /
      ((evenScaleIndex X / 2 : ℕ) : ℝ)) atTop (𝓝 (4 * Real.log φ)) := by
    have hratio : Tendsto (fun r : ℕ ↦ ((r + 1 : ℕ) : ℝ) / (r : ℝ)) atTop (𝓝 1) := by
      have h := (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).const_add (1 : ℝ)
      rw [add_zero] at h
      exact h.congr' ((eventually_ge_atTop 1).mono fun r hr ↦ by
        simp only [Function.comp_apply]; push_cast
        field_simp [Nat.cast_ne_zero.mpr (show r ≠ 0 by omega)])
    have hmul := ((tendsto_log_fib_even_sq_div.comp (tendsto_add_atTop_nat 1)).comp hR_top).mul
      (hratio.comp hR_top)
    rw [mul_one] at hmul
    exact hmul.congr' ((hR_top.eventually (eventually_ge_atTop 1)).mono fun X _ ↦ by
      simp only [Function.comp_apply]
      field_simp [show ((evenScaleIndex X / 2 + 1 : ℕ) : ℝ) ≠ 0 by positivity])
  have hmid : Tendsto (fun X : ℝ ↦ Real.log X / ((evenScaleIndex X / 2 : ℕ) : ℝ))
      atTop (𝓝 (4 * Real.log φ)) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' (tendsto_log_fib_even_sq_div.comp hR_top) hhi
      ((eventually_ge_atTop (1 : ℝ)).mono fun X hX ↦ div_le_div_of_nonneg_right
        (Real.log_le_log (by
          have := Nat.fib_pos.mpr (show 0 < 2 * (evenScaleIndex X / 2) by
            have := two_le_evenScaleIndex hX; omega); positivity)
          (by rw [h2R_eq hX]; exact fib_sq_evenScaleIndex_le hX)) (Nat.cast_nonneg _))
      ((eventually_ge_atTop (1 : ℝ)).mono fun X hX ↦ div_le_div_of_nonneg_right
        (Real.log_le_log (by linarith) (by
          rw [show 2 * (evenScaleIndex X / 2 + 1) = evenScaleIndex X + 2 by linarith [h2R_eq hX]]
          exact (lt_fib_sq_evenScaleIndex_add_two hX).le)) (Nat.cast_nonneg _))
  have hinv := hmid.inv₀ (by positivity : (4 * Real.log φ) ≠ 0)
  rw [← one_div] at hinv; exact hinv.congr fun X ↦ inv_div _ _
private lemma tendsto_err_integral_div_log {E : Set ℕ} {ℓ m : ℕ} {c : ℝ} (hc : 0 < c)
    (hasym : Tendsto (fun X : ℝ ↦ (countUpTo E X : ℝ) / X -
      phaseProfile ℓ m (c * scaleParam X)) atTop (𝓝 0)) :
    Tendsto (fun X : ℝ ↦ (1 / Real.log X) *
      ∫ t in (1 : ℝ)..X, ((countUpTo E t : ℝ) / t - phaseProfile ℓ m (c * scaleParam t)) / t)
      atTop (𝓝 0) := by
  let err : ℝ → ℝ := fun t ↦ (countUpTo E t : ℝ) / t - phaseProfile ℓ m (c * scaleParam t)
  have hint_err : ∀ {a b : ℝ}, 1 ≤ a → a ≤ b →
      IntervalIntegrable (fun t ↦ err t / t) volume a b := fun {a b} ha hab ↦ by
    rw [show (fun t ↦ err t / t) = fun t ↦ (countUpTo E t : ℝ) / t ^ 2 -
      phaseProfile ℓ m (c * scaleParam t) / t from funext fun t ↦ by dsimp [err]; ring]
    exact (intervalIntegrable_countUpTo_div_sq E ha hab).sub
      ((block_decomp_Q_scaleParam ℓ m hc (ha.trans hab)).1.mono_set (by
        rw [Set.uIcc_of_le hab, Set.uIcc_of_le (ha.trans hab)]; exact Set.Icc_subset_Icc ha le_rfl))
  rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨T₀, hT₀⟩ := (Metric.tendsto_atTop.mp hasym) (ε / 2) (half_pos hε)
  let T : ℝ := max T₀ 1; have hT1 : 1 ≤ T := le_max_right T₀ 1
  obtain ⟨X₀, hX₀⟩ := eventually_atTop.mp
    (tendsto_atTop.mp Real.tendsto_log_atTop (max 1 (2 * Real.log T / ε + 1)))
  refine ⟨max X₀ T, fun X hX ↦ ?_⟩
  have hTX : T ≤ X := le_trans (le_max_right _ _) hX
  have hlogX_ge := hX₀ X (le_trans (le_max_left _ _) hX)
  have hlogX_pos : 0 < Real.log X :=
    lt_of_lt_of_le zero_lt_one (le_trans (le_max_left _ _) hlogX_ge)
  have hhead : |∫ t in (1 : ℝ)..T, err t / t| ≤ Real.log T := by
    have hb := intervalIntegral.norm_integral_le_of_norm_le (f := fun t ↦ err t / t) hT1
      (Filter.Eventually.of_forall fun t ht ↦ by
        have hpos : 0 < c * scaleParam t := mul_pos hc (by linarith [one_le_scaleParam ht.1.le])
        have ht_pos : 0 < t := lt_trans zero_lt_one ht.1
        rw [Real.norm_eq_abs, abs_div, abs_of_pos ht_pos]
        exact div_le_div_of_nonneg_right (abs_le.mpr
          ⟨by linarith [show (0 : ℝ) ≤ (countUpTo E t : ℝ) / t by positivity,
              phaseProfile_le_one ℓ m hpos],
           by linarith [countUpTo_div_le_one E ht.1.le, phaseProfile_nonneg ℓ m hpos]⟩) ht_pos.le)
      (intervalIntegrable_one_div le_rfl hT1)
    rwa [Real.norm_eq_abs, integral_one_div_eq_log zero_lt_one (by linarith), Real.log_one,
      sub_zero] at hb
  have htail : |∫ t in T..X, err t / t| ≤ (ε / 2) * Real.log X := by
    have hb := intervalIntegral.norm_integral_le_of_norm_le (f := fun t ↦ err t / t) hTX
      (Filter.Eventually.of_forall fun t ht ↦ by
        have ht_pos : 0 < t := by linarith [ht.1]
        have hball := hT₀ t ((le_max_left T₀ 1).trans ht.1.le); rw [Real.dist_eq, sub_zero] at hball
        rw [Real.norm_eq_abs, abs_div, abs_of_pos ht_pos,
          show ε / 2 * (1 / t) = (ε / 2) / t by ring]
        exact div_le_div_of_nonneg_right hball.le ht_pos.le)
      ((intervalIntegrable_one_div hT1 hTX).const_mul (ε / 2))
    rw [Real.norm_eq_abs, intervalIntegral.integral_const_mul,
      integral_one_div_eq_log (by linarith) (by linarith)] at hb
    nlinarith [Real.log_nonneg hT1]
  rw [Real.dist_eq, sub_zero, abs_mul, abs_of_pos (one_div_pos.mpr hlogX_pos),
    ← intervalIntegral.integral_add_adjacent_intervals (hint_err le_rfl hT1) (hint_err hT1 hTX)]
  have hlogT_div : Real.log T / Real.log X < ε / 2 := (div_lt_iff₀ hlogX_pos).mpr <| by
    linarith [(div_lt_iff₀ hε).mp (by linarith [le_trans (le_max_right 1 _) hlogX_ge] :
      2 * Real.log T / ε < Real.log X)]
  exact ((mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (add_le_add hhead htail))
    (one_div_pos.mpr hlogX_pos).le).trans_eq
      (show _ = Real.log T / Real.log X + ε / 2 by field_simp [hlogX_pos.ne'])).trans_lt
      (by linarith)
private lemma hasLogDensity_of_asymptotic {ℓ m : ℕ} {E : Set ℕ} {c : ℝ} (hc : 0 < c)
    (hasym : Tendsto (fun X : ℝ ↦ (countUpTo E X : ℝ) / X -
      phaseProfile ℓ m (c * scaleParam X)) atTop (𝓝 0)) :
    HasLogDensity E ((1 / (4 * Real.log φ)) *
      ∫ lam in (1 : ℝ)..(φ ^ 4), phaseProfile ℓ m lam / lam) := by
  let I : ℝ := ∫ lam in (1 : ℝ)..(φ ^ 4), phaseProfile ℓ m lam / lam
  let Q : ℝ → ℝ := fun lam ↦ phaseProfile ℓ m (c * lam)
  let G : ℝ → ℝ := fun x ↦ ∫ lam in (1 : ℝ)..x, Q lam / lam
  have hQdiv_cont : ContinuousOn (fun lam ↦ Q lam / lam) (Set.Ioi 0) :=
    ((phaseProfile_continuousOn ℓ m).comp (continuousOn_const.mul continuousOn_id)
      fun _ hv ↦ mul_pos hc hv).div continuousOn_id fun _ hv ↦ hv.ne'
  have hQ_int : G (φ ^ 4) = I := by
    have hcomp := intervalIntegral_comp_scale_div (Q := fun u ↦ phaseProfile ℓ m (c * u))
      (a := (1 : ℝ)) (b := φ ^ 4) hc
    simp only [mul_one, mul_div_cancel₀ _ hc.ne', mul_comm c (φ ^ 4)] at hcomp
    exact hcomp.symm.trans (integral_mul_periodic_div_eq (phaseProfile_continuousOn ℓ m)
      (fun _ hv ↦ phaseProfile_mul_phi_pow_four ℓ m hv) hc)
  have hG_cont : ContinuousAt G (φ ^ 4) := by
    have h4 : (0 : ℝ) < φ ^ 4 := by positivity
    exact (intervalIntegral.integral_hasDerivAt_right
      (ContinuousOn.intervalIntegrable_of_Icc (one_le_pow₀ Real.one_lt_goldenRatio.le)
        (hQdiv_cont.mono fun _ hv ↦ lt_of_lt_of_le zero_lt_one hv.1))
      (hQdiv_cont.stronglyMeasurableAtFilter isOpen_Ioi (φ ^ 4) h4)
      (hQdiv_cont.continuousAt (isOpen_Ioi.mem_nhds h4))).continuousAt
  have hmain_lim : Tendsto (fun X : ℝ ↦
      (1 / Real.log X) * ∑ r ∈ Finset.Ico 1 (evenScaleIndex X / 2),
        G ((Nat.fib (2 * r + 2) : ℝ) ^ 2 / (Nat.fib (2 * r) : ℝ) ^ 2))
      atTop (𝓝 ((1 / (4 * Real.log φ)) * I)) :=
    (tendsto_half_evenScaleIndex_div_log.mul ((tendsto_cesaro_Ico
      (hQ_int ▸ hG_cont.tendsto.comp tendsto_fib_even_ratio_sq)).comp
        tendsto_half_evenScaleIndex_atTop)).congr' <|
      (eventually_ge_atTop (1 : ℝ)).mono fun X hX ↦ by
        have hRpos : ((evenScaleIndex X / 2 : ℕ) : ℝ) ≠ 0 :=
          Nat.cast_ne_zero.mpr (by have := two_le_evenScaleIndex hX; omega)
        simp only [Function.comp_apply]; field_simp [hRpos]
  have hinv_log : Tendsto (fun X : ℝ ↦ 1 / Real.log X) atTop (𝓝 0) :=
    (tendsto_inv_atTop_zero.comp Real.tendsto_log_atTop).congr fun _ ↦ by simp [one_div]
  have htail_lim : Tendsto (fun X : ℝ ↦ (1 / Real.log X) *
      ∫ t in ((Nat.fib (2 * (evenScaleIndex X / 2)) : ℝ) ^ 2)..X, Q (scaleParam t) / t)
      atTop (𝓝 0) := by
    refine squeeze_zero_norm' (a := fun X : ℝ ↦ Real.log 9 * (1 / Real.log X)) ?_
      (by simpa [mul_zero] using hinv_log.const_mul (Real.log 9))
    filter_upwards [eventually_ge_atTop (2 : ℝ)] with X hX2
    have hX1 : 1 ≤ X := by linarith
    have hlogX : 0 < Real.log X := Real.log_pos (by linarith)
    have h2R : 2 * (evenScaleIndex X / 2) = evenScaleIndex X := by
      obtain ⟨_, hk⟩ := even_evenScaleIndex hX1; omega
    have hR1 : 1 ≤ evenScaleIndex X / 2 := by have := two_le_evenScaleIndex hX1; omega
    rw [(intervalIntegrable_Q_scaleParam_block ℓ m hc hR1 (b := X)
        (by rw [h2R]; exact fib_sq_evenScaleIndex_le hX1)
        (by rw [h2R]; exact (lt_fib_sq_evenScaleIndex_add_two hX1).le)).2,
      show X / (Nat.fib (2 * (evenScaleIndex X / 2)) : ℝ) ^ 2 = scaleParam X by
        rw [scaleParam_def, h2R]]
    have h1sc : 1 ≤ scaleParam X := one_le_scaleParam hX1
    have hnn : 0 ≤ ∫ lam in (1 : ℝ)..(scaleParam X), Q lam / lam :=
      intervalIntegral.integral_nonneg h1sc fun _ hlam ↦
        div_nonneg (phaseProfile_nonneg ℓ m (mul_pos hc (by linarith [hlam.1])))
          (by linarith [hlam.1])
    have hle : ∫ lam in (1 : ℝ)..(scaleParam X), Q lam / lam ≤ Real.log 9 := by
      have hm := intervalIntegral.integral_mono_on h1sc
        (ContinuousOn.intervalIntegrable_of_Icc (μ := volume) h1sc
          (hQdiv_cont.mono fun _ hv ↦ lt_of_lt_of_le zero_lt_one hv.1))
        (intervalIntegrable_one_div le_rfl h1sc) fun _ hlam ↦ div_le_div_of_nonneg_right
          (phaseProfile_le_one ℓ m (mul_pos hc (by linarith [hlam.1]))) (by linarith [hlam.1])
      rw [integral_one_div_eq_log zero_lt_one (by linarith), Real.log_one, sub_zero] at hm
      exact hm.trans (Real.log_le_log (by linarith) (scaleParam_lt_nine hX1).le)
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (one_div_pos.mpr hlogX), abs_of_nonneg hnn, mul_comm]
    exact mul_le_mul_of_nonneg_right hle (one_div_pos.mpr hlogX).le
  have hbdry_lim : Tendsto (fun X : ℝ ↦ (1 / Real.log X) * ((countUpTo E X : ℝ) / X))
      atTop (𝓝 0) :=
    squeeze_zero_norm' (a := fun X : ℝ ↦ 1 / Real.log X) ((eventually_ge_atTop (2 : ℝ)).mono
      fun X hX2 ↦ by
        have hlogX : 0 < Real.log X := Real.log_pos (by linarith)
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (one_div_pos.mpr hlogX),
          abs_of_nonneg (by positivity)]
        exact mul_le_of_le_one_right (one_div_pos.mpr hlogX).le
          (countUpTo_div_le_one E (by linarith))) hinv_log
  have htot := ((hbdry_lim.add (tendsto_err_integral_div_log hc hasym)).add hmain_lim).add htail_lim
  rw [zero_add, zero_add, add_zero] at htot; rw [hasLogDensity_def]
  refine htot.congr' ((eventually_ge_atTop (1 : ℝ)).mono fun X hX ↦ ?_)
  rw [logDensityPartial_def, partial_summation_inv E hX]
  have hdec := block_decomp_Q_scaleParam ℓ m hc hX
  rw [show ∫ t in (1 : ℝ)..X, ((countUpTo E t : ℝ) / t - Q (scaleParam t)) / t =
      (∫ t in (1 : ℝ)..X, (countUpTo E t : ℝ) / t ^ 2) - ∫ t in (1 : ℝ)..X, Q (scaleParam t) / t by
        rw [← intervalIntegral.integral_sub
          (intervalIntegrable_countUpTo_div_sq E le_rfl hX) hdec.1]
        exact intervalIntegral.integral_congr fun _ _ ↦ by ring, hdec.2]
  dsimp only [G, Q]; ring
private lemma integral_phaseProfile_div_eq_localDensity (ℓ m : ℕ) :
    ∫ lam in (1 : ℝ)..(φ ^ 4), phaseProfile ℓ m lam / lam =
      ∫ θ in alphaConst..betaConst, localDensity ℓ m θ / (θ * (1 - θ)) := by
  have hphi_pos := Real.goldenRatio_pos; have hphi_ne := Real.goldenRatio_ne_zero
  have hphi_m3_pos : 0 < φ ^ (-3 : ℤ) := zpow_pos hphi_pos _
  have hphi4_mul : φ ^ 4 * φ ^ (-3 : ℤ) = φ := by
    rw [show (φ ^ 4 : ℝ) = φ ^ (4 : ℤ) from (zpow_natCast φ 4).symm, ← zpow_add₀ hphi_ne]; norm_num
  have hle_m3_inv : φ ^ (-3 : ℤ) ≤ φ⁻¹ := by
    rw [← zpow_neg_one]; exact (zpow_le_zpow_iff_right₀ Real.one_lt_goldenRatio).mpr (by norm_num)
  have hle_inv_phi : φ⁻¹ ≤ φ :=
    (inv_lt_one_of_one_lt₀ Real.one_lt_goldenRatio).le.trans Real.one_lt_goldenRatio.le
  have hle := hle_m3_inv.trans hle_inv_phi
  have hstep1 := (integral_mul_periodic_div_eq (phaseProfile_continuousOn ℓ m)
    (fun _ hv ↦ phaseProfile_mul_phi_pow_four ℓ m hv) hphi_m3_pos).symm
  rw [hphi4_mul] at hstep1
  have hdiv_int : ∀ {F : ℝ → ℝ}, ContinuousOn F (Set.Ioi 0) → ∀ {a b : ℝ}, 0 < a → a ≤ b →
      IntervalIntegrable (fun v ↦ F v / v) volume a b := fun {_} hF {_ _} ha hab ↦
    ContinuousOn.intervalIntegrable_of_Icc hab
      ((hF.div continuousOn_id fun _ hv ↦ hv.ne').mono fun _ hv ↦ lt_of_lt_of_le ha hv.1)
  have hP_int := hdiv_int (phaseProfile_continuousOn ℓ m) hphi_m3_pos hle
  have hF_int := hdiv_int (phaseIntegrand_continuousOn ℓ m) hphi_m3_pos hle
  have hstep2 : ∫ v in (φ ^ (-3 : ℤ))..φ, phaseProfile ℓ m v / v =
      ∫ v in (φ ^ (-3 : ℤ))..φ, phaseIntegrand ℓ m v / v := by
    have hderiv : ∀ v ∈ Set.uIcc (φ ^ (-3 : ℤ)) φ,
        HasDerivAt (phaseProfile ℓ m) ((phaseIntegrand ℓ m v - phaseProfile ℓ m v) / v) v := by
      intro v hv; rw [Set.uIcc_of_le hle] at hv
      have hv_pos : 0 < v := lt_of_lt_of_le hphi_m3_pos hv.1
      have hd := ((hasDerivAt_mul_phaseProfile ℓ m hv_pos).div (hasDerivAt_id' v) hv_pos.ne')
        |>.congr_of_eventuallyEq (Filter.eventually_of_mem (isOpen_Ioi.mem_nhds hv_pos) fun x hx ↦
          (mul_div_cancel_left₀ _ hx.ne').symm)
      convert hd using 1; field_simp [hv_pos.ne']
    have hsub : (fun v ↦ (phaseIntegrand ℓ m v - phaseProfile ℓ m v) / v) =
        fun v ↦ phaseIntegrand ℓ m v / v - phaseProfile ℓ m v / v := funext fun _ ↦ sub_div _ _ _
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hsub ▸ hF_int.sub hP_int)
    have hper_eq := phaseProfile_mul_phi_pow_four ℓ m hphi_m3_pos; rw [hphi4_mul] at hper_eq
    rw [hper_eq, sub_self, hsub, intervalIntegral.integral_sub hF_int hP_int] at hftc; linarith
  have hleft : ∫ v in (φ ^ (-3 : ℤ))..φ⁻¹, phaseIntegrand ℓ m v / v =
      ∫ θ in alphaConst..betaConst, localDensity ℓ m θ / θ := by
    have hsqrt_ne : (√5 : ℝ) ≠ 0 := by positivity
    rw [intervalIntegral.integral_congr (g := fun v ↦ localDensity ℓ m (v / (√5 / φ ^ 2)) / v)
      fun v hv ↦ by
        rw [Set.uIcc_of_le hle_m3_inv] at hv; dsimp only
        rw [phaseIntegrand_def, thetaFn_eq_left hv.1 hv.2, div_div_eq_mul_div, mul_comm v (φ ^ 2)],
      show φ ^ (-3 : ℤ) = (√5 / φ ^ 2) * alphaConst by
        rw [alphaConst_def, show (φ ^ 2 : ℝ) = φ ^ (2 : ℤ) from (zpow_natCast φ 2).symm,
          show φ ^ (-3 : ℤ) = φ⁻¹ / φ ^ (2 : ℤ) by
            rw [← zpow_neg_one, ← zpow_sub₀ hphi_ne]; norm_num]
        field_simp [hsqrt_ne],
      show φ⁻¹ = (√5 / φ ^ 2) * betaConst by rw [betaConst_def]; field_simp [hsqrt_ne, hphi_ne]]
    exact intervalIntegral_comp_scale_div (Q := localDensity ℓ m) (by positivity)
  have hright : ∫ v in φ⁻¹..φ, phaseIntegrand ℓ m v / v =
      ∫ θ in alphaConst..betaConst, localDensity ℓ m θ / (1 - θ) := by
    have hsqrt_pos : (0 : ℝ) < √5 := by positivity
    rw [intervalIntegral.integral_congr (g := fun v ↦ localDensity ℓ m (1 - v / √5) / v)
      fun v hv ↦ by
        rw [Set.uIcc_of_le hle_inv_phi] at hv; dsimp only
        rcases hv.2.eq_or_lt with rfl | hlt
        · have h1 := thetaFn_mul_phi_pow_four hphi_m3_pos; rw [hphi4_mul] at h1
          rw [phaseIntegrand_def, h1, thetaFn_eq_left le_rfl hle_m3_inv,
            show (φ ^ 2 : ℝ) = φ ^ (2 : ℤ) from (zpow_natCast φ 2).symm, ← zpow_add₀ hphi_ne,
            show (2 : ℤ) + -3 = -1 by norm_num, zpow_neg_one, ← alphaConst_def,
            show 1 - φ / √5 = alphaConst by
              have := alphaConst_add_betaConst; rw [betaConst_def] at this; linarith]
        · rw [phaseIntegrand_def, thetaFn_eq_right hv.1 hlt],
      show φ⁻¹ = √5 * alphaConst by rw [alphaConst_def, mul_div_cancel₀ _ hsqrt_pos.ne'],
      show φ = √5 * betaConst by rw [betaConst_def, mul_div_cancel₀ _ hsqrt_pos.ne'],
      intervalIntegral_comp_scale_div (Q := fun u ↦ localDensity ℓ m (1 - u))
        (a := alphaConst) (b := betaConst) hsqrt_pos]
    have hsub := intervalIntegral.integral_comp_sub_left
      (fun θ ↦ localDensity ℓ m θ / (1 - θ)) (1 : ℝ) (a := alphaConst) (b := betaConst)
    rw [show 1 - alphaConst = betaConst by linarith [alphaConst_add_betaConst],
      show 1 - betaConst = alphaConst by linarith [alphaConst_add_betaConst]] at hsub
    simpa only [sub_sub_cancel] using hsub
  have hg_cont : ContinuousOn (localDensity ℓ m) (Set.Icc alphaConst betaConst) :=
    JInterval_def ▸ localDensity_continuousOn_J ℓ m
  have hg_int1 : IntervalIntegrable (fun θ ↦ localDensity ℓ m θ / θ) volume alphaConst betaConst :=
    ContinuousOn.intervalIntegrable_of_Icc alphaConst_lt_betaConst.le
      (hg_cont.div continuousOn_id fun _ hθ ↦ (lt_of_lt_of_le alphaConst_pos hθ.1).ne')
  have hg_int2 : IntervalIntegrable (fun θ ↦ localDensity ℓ m θ / (1 - θ))
      volume alphaConst betaConst :=
    ContinuousOn.intervalIntegrable_of_Icc alphaConst_lt_betaConst.le
      (hg_cont.div (continuousOn_const.sub continuousOn_id) fun _ hθ ↦
        sub_ne_zero.mpr (hθ.2.trans_lt betaConst_lt_one).ne')
  rw [hstep1, hstep2, ← intervalIntegral.integral_add_adjacent_intervals
      (hdiv_int (phaseIntegrand_continuousOn ℓ m) hphi_m3_pos hle_m3_inv)
      (hdiv_int (phaseIntegrand_continuousOn ℓ m) (inv_pos.mpr hphi_pos) hle_inv_phi),
    hleft, hright, ← intervalIntegral.integral_add hg_int1 hg_int2]
  exact intervalIntegral.integral_congr fun θ hθ ↦ by
    rw [Set.uIcc_of_le alphaConst_lt_betaConst.le] at hθ
    field_simp [(lt_of_lt_of_le alphaConst_pos hθ.1).ne',
      sub_ne_zero.mpr (hθ.2.trans_lt betaConst_lt_one).ne']; ring
/-- Exact logarithmic density of `D_ℓ(m)` for `ℓ, m ≥ 1`. -/
theorem hasLogDensity_downOccurrences {ℓ m : ℕ} (hℓ : 1 ≤ ℓ) (hm : 1 ≤ m) :
    HasLogDensity (downOccurrences ℓ m) (logDensityValue ℓ m) := by
  rw [logDensityValue_def, ← integral_phaseProfile_div_eq_localDensity]
  exact hasLogDensity_of_asymptotic (c := 1) one_pos
    (by simpa only [one_mul] using tendsto_downOccurrences_density_sub_phaseProfile hℓ hm)
/-- Exact logarithmic density of `U_ℓ(m)` for `ℓ, m ≥ 1`. -/
theorem hasLogDensity_upOccurrences {ℓ m : ℕ} (hℓ : 1 ≤ ℓ) (hm : 1 ≤ m) :
    HasLogDensity (upOccurrences ℓ m) (logDensityValue ℓ m) := by
  rw [logDensityValue_def, ← integral_phaseProfile_div_eq_localDensity]
  exact hasLogDensity_of_asymptotic (c := φ ^ 2) (by positivity)
    (tendsto_upOccurrences_density_sub_phaseProfile hℓ hm)
/-- **Corollary `cor:density-consequences`**: lower/upper density formulas, natural-density
criterion, positive lower-density criterion, and exact common logarithmic density for `D_ℓ(m)` and
`U_ℓ(m)`. -/
theorem cor_density_consequences {ℓ m : ℕ} (hℓ : 1 ≤ ℓ) (hm : 1 ≤ m) :
    ProbabilityTheory.lowerAsymptoticDensity (downOccurrences ℓ m) = phaseProfileMin ℓ m ∧
    ProbabilityTheory.lowerAsymptoticDensity (upOccurrences ℓ m) = phaseProfileMin ℓ m ∧
    Dynamics.upperNaturalDensity (downOccurrences ℓ m) = phaseProfileMax ℓ m ∧
    Dynamics.upperNaturalDensity (upOccurrences ℓ m) = phaseProfileMax ℓ m ∧
    ((∃ d : ℝ, ProbabilityTheory.HasAsymptoticDensity (downOccurrences ℓ m) d) ↔
      ∃ c : ℝ, ∀ θ ∈ JInterval, localDensity ℓ m θ = c) ∧
    ((∃ d : ℝ, ProbabilityTheory.HasAsymptoticDensity (upOccurrences ℓ m) d) ↔
      ∃ c : ℝ, ∀ θ ∈ JInterval, localDensity ℓ m θ = c) ∧
    (∀ d : ℝ, ProbabilityTheory.HasAsymptoticDensity (downOccurrences ℓ m) d ↔
      ProbabilityTheory.HasAsymptoticDensity (upOccurrences ℓ m) d) ∧
    (0 < ProbabilityTheory.lowerAsymptoticDensity (downOccurrences ℓ m) ↔
      ∃ θ ∈ JInterval, localDensity ℓ m θ ≠ 0) ∧
    (0 < ProbabilityTheory.lowerAsymptoticDensity (upOccurrences ℓ m) ↔
      ∃ θ ∈ JInterval, localDensity ℓ m θ ≠ 0) ∧
    HasLogDensity (downOccurrences ℓ m) (logDensityValue ℓ m) ∧
    HasLogDensity (upOccurrences ℓ m) (logDensityValue ℓ m) :=
  ⟨lowerAsymptoticDensity_downOccurrences_eq hℓ hm, lowerAsymptoticDensity_upOccurrences_eq hℓ hm,
   upperNaturalDensity_downOccurrences_eq hℓ hm, upperNaturalDensity_upOccurrences_eq hℓ hm,
   exists_hasAsymptoticDensity_downOccurrences_iff hℓ hm,
   exists_hasAsymptoticDensity_upOccurrences_iff hℓ hm,
   hasAsymptoticDensity_downOccurrences_iff_upOccurrences hℓ hm,
   pos_lowerAsymptoticDensity_downOccurrences_iff hℓ hm,
   pos_lowerAsymptoticDensity_upOccurrences_iff hℓ hm,
   hasLogDensity_downOccurrences hℓ hm, hasLogDensity_upOccurrences hℓ hm⟩

/-! ### 4. First-order density consequences (`cor:first-density`) -/
/-- For `m ∉ D₁`, both first-order refined occurrence sets `D₁(m)` and `U₁(m)` are empty. -/
theorem first_order_empty_of_notMem {m : ℕ} (hm : m ∉ downSpectrum 1) :
    downOccurrences 1 m = ∅ ∧ upOccurrences 1 m = ∅ := by
  rcases eq_or_ne m 0 with rfl | hm0
  · constructor <;> (ext n; simp [downOccurrences_def, upOccurrences_def, gapOccurrences_def])
  · have hm1 : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr hm0
    have hmU : m ∉ upSpectrum 1 := by rwa [upSpectrum_one_eq, ← downSpectrum_one_eq]
    exact ⟨Set.not_nonempty_iff_eq_empty.mp fun h ↦
        hm ((mem_downSpectrum_iff_nonempty le_rfl hm1).mpr h),
      Set.not_nonempty_iff_eq_empty.mp fun h ↦
        hmU ((mem_upSpectrum_iff_nonempty le_rfl hm1).mpr h)⟩
/-- For every `m ∈ D₁`, both `D₁(m)` and `U₁(m)` have positive lower density, no natural density,
and common logarithmic density `logDensityValue 1 m`. -/
theorem first_order_density_properties {m : ℕ} (hm : m ∈ downSpectrum 1) :
    0 < ProbabilityTheory.lowerAsymptoticDensity (downOccurrences 1 m) ∧
    0 < ProbabilityTheory.lowerAsymptoticDensity (upOccurrences 1 m) ∧
    (¬ ∃ d : ℝ, ProbabilityTheory.HasAsymptoticDensity (downOccurrences 1 m) d) ∧
    (¬ ∃ d : ℝ, ProbabilityTheory.HasAsymptoticDensity (upOccurrences 1 m) d) ∧
    HasLogDensity (downOccurrences 1 m) (logDensityValue 1 m) ∧
    HasLogDensity (upOccurrences 1 m) (logDensityValue 1 m) := by
  have hm_set : m ∈ ({1, 2, 3, 5} : Set ℕ) := by rwa [downSpectrum_one_eq, Gamma1_def] at hm
  have hm1 : 1 ≤ m := by rcases hm_set with rfl | rfl | rfl | rfl <;> decide
  have hne := localDensity_one_ne_zero_on_J hm_set
  have hnc : ¬ ∃ c : ℝ, ∀ θ ∈ JInterval, localDensity 1 m θ = c := fun ⟨c, hc⟩ ↦
    let ⟨θ₁, h₁, θ₂, h₂, hneq⟩ := localDensity_one_not_const_on_J hm_set
    hneq ((hc θ₁ h₁).trans (hc θ₂ h₂).symm)
  exact ⟨(pos_lowerAsymptoticDensity_downOccurrences_iff le_rfl hm1).mpr hne,
    (pos_lowerAsymptoticDensity_upOccurrences_iff le_rfl hm1).mpr hne,
    mt (exists_hasAsymptoticDensity_downOccurrences_iff le_rfl hm1).mp hnc,
    mt (exists_hasAsymptoticDensity_upOccurrences_iff le_rfl hm1).mp hnc,
    hasLogDensity_downOccurrences le_rfl hm1, hasLogDensity_upOccurrences le_rfl hm1⟩
private lemma four_mul_logDensityValue_mul_log_phi (ℓ m : ℕ) :
    4 * logDensityValue ℓ m * Real.log Real.goldenRatio =
      ∫ θ in alphaConst..betaConst, localDensity ℓ m θ / (θ * (1 - θ)) := by
  rw [logDensityValue_def]; field_simp [(Real.log_pos Real.one_lt_goldenRatio).ne']
/-- Exact closed form `4 d₁ log φ = 2 log √5 + (√5 - 5) log φ`. -/
theorem four_mul_logDensityValue_one_one :
    4 * logDensityValue 1 1 * Real.log Real.goldenRatio =
      2 * Real.log √5 + (√5 - 5) * Real.log Real.goldenRatio := by
  rw [four_mul_logDensityValue_mul_log_phi, integral_localDensity_one_one]
/-- Exact closed form `4 d₂ log φ = -2 log √5 + (11 - 3 √5) log φ`. -/
theorem four_mul_logDensityValue_one_two :
    4 * logDensityValue 1 2 * Real.log Real.goldenRatio =
      -2 * Real.log √5 + (11 - 3 * √5) * Real.log Real.goldenRatio := by
  rw [four_mul_logDensityValue_mul_log_phi, integral_localDensity_one_two]
/-- Exact closed form `4 d₃ log φ = -log √5 + ((5 √5 - 7) / 2) log φ`. -/
theorem four_mul_logDensityValue_one_three :
    4 * logDensityValue 1 3 * Real.log Real.goldenRatio =
      -Real.log √5 + ((5 * √5 - 7) / 2) * Real.log Real.goldenRatio := by
  rw [four_mul_logDensityValue_mul_log_phi, integral_localDensity_one_three]
/-- Exact closed form `4 d₅ log φ = log √5 - φ log φ`. -/
theorem four_mul_logDensityValue_one_five :
    4 * logDensityValue 1 5 * Real.log Real.goldenRatio =
      Real.log √5 - Real.goldenRatio * Real.log Real.goldenRatio := by
  rw [four_mul_logDensityValue_mul_log_phi, integral_localDensity_one_five]
/-- **Corollary `cor:first-density`**: complete first-order density classification and exact
logarithmic-density table for `m ∈ D₁ = {1, 2, 3, 5}`. -/
theorem cor_first_density :
    (∀ m : ℕ, m ∉ downSpectrum 1 → downOccurrences 1 m = ∅ ∧ upOccurrences 1 m = ∅) ∧
    (∀ m : ℕ, m ∈ downSpectrum 1 →
      0 < ProbabilityTheory.lowerAsymptoticDensity (downOccurrences 1 m) ∧
      0 < ProbabilityTheory.lowerAsymptoticDensity (upOccurrences 1 m) ∧
      (¬ ∃ d : ℝ, ProbabilityTheory.HasAsymptoticDensity (downOccurrences 1 m) d) ∧
      (¬ ∃ d : ℝ, ProbabilityTheory.HasAsymptoticDensity (upOccurrences 1 m) d) ∧
      HasLogDensity (downOccurrences 1 m) (logDensityValue 1 m) ∧
      HasLogDensity (upOccurrences 1 m) (logDensityValue 1 m)) ∧
    4 * logDensityValue 1 1 * Real.log Real.goldenRatio =
      2 * Real.log √5 + (√5 - 5) * Real.log Real.goldenRatio ∧
    4 * logDensityValue 1 2 * Real.log Real.goldenRatio =
      -2 * Real.log √5 + (11 - 3 * √5) * Real.log Real.goldenRatio ∧
    4 * logDensityValue 1 3 * Real.log Real.goldenRatio =
      -Real.log √5 + ((5 * √5 - 7) / 2) * Real.log Real.goldenRatio ∧
    4 * logDensityValue 1 5 * Real.log Real.goldenRatio =
      Real.log √5 - Real.goldenRatio * Real.log Real.goldenRatio :=
  ⟨fun _ hm ↦ first_order_empty_of_notMem hm, fun _ hm ↦ first_order_density_properties hm,
   four_mul_logDensityValue_one_one, four_mul_logDensityValue_one_two,
   four_mul_logDensityValue_one_three, four_mul_logDensityValue_one_five⟩

end Papers.arxiv_2608_19886
