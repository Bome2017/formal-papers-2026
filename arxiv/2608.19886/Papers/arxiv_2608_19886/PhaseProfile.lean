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

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Papers.arxiv_2608_19886.PhaseMap

import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Local Phase Density, Phase Integrand, and Phase Profile

Local phase density `g_{ℓ, m}(θ)`, phase integrand `f_{ℓ, m}(v) = g_{ℓ, m}(Θ(v))`,
phase profile `P_{ℓ, m}(λ)`, Lipschitz continuity, multiplicative `φ^4`-periodicity, and the
cycle-average representation from Section 4 of Yaping Mao and Qinghong Zhao, *Gap spectra and
densities of slow Fibonacci walks* (`Manuscript.tex`,
`arXiv:2608.19886`).

## Main declarations

* **Local density**: `rotInterval`, `shiftEndpoint`, `phaseEvent`, `localDensity`,
  `volume_rotInterval`, `volume_symmDiff_rotInterval`, `localDensity_lipschitz`,
  `localDensity_continuousOn`, `localDensity_continuousOn_J`.
* **Phase integrand and profile (`eq:phase-profile`, `eq:cycle-average`)**: `phaseIntegrand`,
  `phaseProfile`, `phaseIntegrand_continuousOn`, `phaseIntegrand_mul_phi_pow_four`,
  `phaseIntegrand_intervalIntegrable`, `hasDerivAt_mul_phaseProfile`, `phaseProfile_continuousOn`,
  `phaseProfile_mul_phi_pow_four`, `phaseProfile_mul_phi_zpow_four`,
  `phaseProfile_eq_cycle_average`.

## Source correspondence

* `Manuscript.tex` (`arXiv:2608.19886`):
  * Section 4 (`\eqref{eq:phase-profile}`): `rotInterval`, `phaseEvent`, `localDensity`,
    `localDensity_lipschitz`, `phaseIntegrand`, `phaseProfile`.
  * Section 4 (`\eqref{eq:cycle-average}`): `phaseProfile_mul_phi_pow_four`,
    `phaseProfile_mul_phi_zpow_four`, `hasDerivAt_mul_phaseProfile`,
    `phaseProfile_eq_cycle_average`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2608_19886

open Filter MeasureTheory Set
open scoped Topology goldenRatio

/-! ### 1. Rotation intervals, local phase density, and Lipschitz continuity -/
section LocalDensity

/-- Shifted fractional-part interval `I_h(θ) = {z ∈ [0, 1) | {z + h φ⁻¹} < θ}`. -/
noncomputable def rotInterval (h : ℕ) (θ : ℝ) : Set ℝ :=
  {z ∈ Set.Ico (0 : ℝ) 1 | Int.fract (z + (h : ℝ) * Real.goldenRatio⁻¹) < θ}

theorem rotInterval_def (h : ℕ) (θ : ℝ) :
    rotInterval h θ =
      {z ∈ Set.Ico (0 : ℝ) 1 | Int.fract (z + (h : ℝ) * Real.goldenRatio⁻¹) < θ} := by rfl

@[simp] theorem mem_rotInterval_iff {h : ℕ} {θ z : ℝ} :
    z ∈ rotInterval h θ ↔
      z ∈ Set.Ico (0 : ℝ) 1 ∧ Int.fract (z + (h : ℝ) * Real.goldenRatio⁻¹) < θ := by rfl

theorem rotInterval_subset_Ico (h : ℕ) (θ : ℝ) : rotInterval h θ ⊆ Set.Ico (0 : ℝ) 1 :=
  fun _ hz ↦ hz.1

theorem measurableSet_rotInterval (h : ℕ) (θ : ℝ) : MeasurableSet (rotInterval h θ) :=
  measurableSet_Ico.inter
    ((measurable_fract.comp (measurable_id.add_const _)) measurableSet_Iio)

/-- Shifted endpoint `{-h φ⁻¹} ∈ [0, 1)` for the rotated interval `I_h(θ)`. -/
noncomputable def shiftEndpoint (h : ℕ) : ℝ :=
  Int.fract (-((h : ℝ) * Real.goldenRatio⁻¹))

theorem shiftEndpoint_def (h : ℕ) :
    shiftEndpoint h = Int.fract (-((h : ℝ) * Real.goldenRatio⁻¹)) := by rfl

theorem shiftEndpoint_mem_Ico (h : ℕ) : shiftEndpoint h ∈ Set.Ico (0 : ℝ) 1 :=
  ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩

theorem fract_add_shift_eq {h : ℕ} {z : ℝ} (hz0 : 0 ≤ z) (hz1 : z < 1) :
    Int.fract (z + (h : ℝ) * φ⁻¹) =
      if shiftEndpoint h ≤ z then z - shiftEndpoint h else z - shiftEndpoint h + 1 := by
  set p := shiftEndpoint h
  have hp0 : 0 ≤ p := (shiftEndpoint_mem_Ico h).1
  have hp1 : p < 1 := (shiftEndpoint_mem_Ico h).2
  have hsum : p + (h : ℝ) * φ⁻¹ = ((-⌊-((h : ℝ) * φ⁻¹)⌋ : ℤ) : ℝ) := by
    simp only [p, shiftEndpoint, Int.fract]; push_cast; ring
  have hfr : Int.fract (z + (h : ℝ) * φ⁻¹) = Int.fract (z - p) := by
    rw [show z + (h : ℝ) * φ⁻¹ = (z - p) + ((-⌊-((h : ℝ) * φ⁻¹)⌋ : ℤ) : ℝ) by linarith,
      Int.fract_add_intCast]
  rw [hfr]; split_ifs with hpz
  · exact Int.fract_eq_self.mpr ⟨by linarith, by linarith⟩
  · have hzp : z < p := lt_of_not_ge hpz
    conv_lhs => rw [show z - p = (z - p + 1) + ((-1 : ℤ) : ℝ) by push_cast; ring,
      Int.fract_add_intCast]
    exact Int.fract_eq_self.mpr ⟨by linarith, by linarith⟩

theorem rotInterval_eq_Ico_of_le {h : ℕ} {θ : ℝ} (hle : shiftEndpoint h + θ ≤ 1) :
    rotInterval h θ = Set.Ico (shiftEndpoint h) (shiftEndpoint h + θ) := by
  have hp0 := (shiftEndpoint_mem_Ico h).1
  ext z; rw [mem_rotInterval_iff, Set.mem_Ico, Set.mem_Ico]; constructor
  · rintro ⟨⟨hz0, hz1⟩, hlt⟩
    rw [fract_add_shift_eq hz0 hz1] at hlt
    split_ifs at hlt with hpz
    · exact ⟨hpz, by linarith⟩
    · linarith
  · rintro ⟨hpz, hz⟩
    refine ⟨⟨hp0.trans hpz, hz.trans_le hle⟩, ?_⟩
    rw [fract_add_shift_eq (hp0.trans hpz) (hz.trans_le hle)]
    simp only [hpz, ↓reduceIte]; linarith

theorem rotInterval_eq_union_of_gt {h : ℕ} {θ : ℝ} (hθ1 : θ ≤ 1)
    (hgt : 1 < shiftEndpoint h + θ) :
    rotInterval h θ =
      Set.Ico (0 : ℝ) (shiftEndpoint h + θ - 1) ∪ Set.Ico (shiftEndpoint h) 1 := by
  have hp := shiftEndpoint_mem_Ico h
  ext z; rw [mem_rotInterval_iff, Set.mem_union, Set.mem_Ico, Set.mem_Ico, Set.mem_Ico]; constructor
  · rintro ⟨⟨hz0, hz1⟩, hlt⟩
    rw [fract_add_shift_eq hz0 hz1] at hlt
    split_ifs at hlt with hpz
    · exact Or.inr ⟨hpz, hz1⟩
    · exact Or.inl ⟨hz0, by linarith⟩
  · rintro (⟨hz0, hz⟩ | ⟨hpz, hz1⟩)
    · have hpz : ¬ shiftEndpoint h ≤ z := by linarith
      refine ⟨⟨hz0, hz.trans_le (by linarith [hp.2])⟩, ?_⟩
      rw [fract_add_shift_eq hz0 (hz.trans_le (by linarith [hp.2]))]
      simp only [hpz, ↓reduceIte]; linarith
    · refine ⟨⟨hp.1.trans hpz, hz1⟩, ?_⟩
      rw [fract_add_shift_eq (hp.1.trans hpz) hz1]; simp only [hpz, ↓reduceIte]; linarith

theorem volume_rotInterval (h : ℕ) {θ : ℝ} (hθ : θ ∈ Set.Icc 0 1) :
    MeasureTheory.volume (rotInterval h θ) = ENNReal.ofReal θ := by
  rcases le_or_gt (shiftEndpoint h + θ) 1 with hle | hgt
  · rw [rotInterval_eq_Ico_of_le hle, Real.volume_Ico, add_sub_cancel_left]
  · rw [rotInterval_eq_union_of_gt hθ.2 hgt, measure_union]
    · rw [Real.volume_Ico, Real.volume_Ico, sub_zero,
        ← ENNReal.ofReal_add (by linarith) (sub_nonneg.mpr (shiftEndpoint_mem_Ico h).2.le)]
      congr 1; ring
    · exact Set.disjoint_left.mpr fun z h1 h2 ↦ by
        rw [Set.mem_Ico] at h1 h2; linarith [hθ.2]
    · exact measurableSet_Ico

theorem volume_symmDiff_rotInterval (h : ℕ) {θ θ' : ℝ}
    (hθ : θ ∈ Set.Icc 0 1) (hθ' : θ' ∈ Set.Icc 0 1) :
    MeasureTheory.volume (symmDiff (rotInterval h θ) (rotInterval h θ')) =
      ENNReal.ofReal |θ - θ'| := by
  wlog hle : θ ≤ θ' generalizing θ θ' with H
  · rw [symmDiff_comm, abs_sub_comm]; exact H hθ' hθ (le_of_not_ge hle)
  have hsub : rotInterval h θ ⊆ rotInterval h θ' := fun _ hz ↦ ⟨hz.1, hz.2.trans_le hle⟩
  have hsd : symmDiff (rotInterval h θ) (rotInterval h θ') =
      rotInterval h θ' \ rotInterval h θ := by
    ext z; simp only [Set.mem_symmDiff, Set.mem_sdiff]
    exact ⟨fun hz ↦ hz.elim (fun h1 ↦ absurd (hsub h1.1) h1.2) id, Or.inr⟩
  rw [hsd, measure_sdiff hsub (measurableSet_rotInterval h θ).nullMeasurableSet
    (by rw [volume_rotInterval h hθ]; exact ENNReal.ofReal_ne_top),
    volume_rotInterval h hθ', volume_rotInterval h hθ, ← ENNReal.ofReal_sub _ hθ.1,
    abs_of_nonpos (sub_nonpos.mpr hle), neg_sub]

/-- Local phase event for `ℓ`-th gaps of size `m` at phase `θ`:
`z ∈ I_0(θ) ∩ I_m(θ)` and `∑_{h = 0}^m 1_{I_h(θ)}(z) = ℓ + 1`. -/
noncomputable def phaseEvent (ℓ m : ℕ) (θ : ℝ) : Set ℝ :=
  {z | z ∈ rotInterval 0 θ ∧ z ∈ rotInterval m θ ∧
    (∑ h ∈ Finset.range (m + 1), (rotInterval h θ).indicator (fun _ ↦ (1 : ℕ)) z) = ℓ + 1}

theorem phaseEvent_def (ℓ m : ℕ) (θ : ℝ) :
    phaseEvent ℓ m θ = {z | z ∈ rotInterval 0 θ ∧ z ∈ rotInterval m θ ∧
      (∑ h ∈ Finset.range (m + 1),
        (rotInterval h θ).indicator (fun _ ↦ (1 : ℕ)) z) = ℓ + 1} := by rfl

@[simp] theorem mem_phaseEvent_iff {ℓ m : ℕ} {θ z : ℝ} :
    z ∈ phaseEvent ℓ m θ ↔ z ∈ rotInterval 0 θ ∧ z ∈ rotInterval m θ ∧
      (∑ h ∈ Finset.range (m + 1),
        (rotInterval h θ).indicator (fun _ ↦ (1 : ℕ)) z) = ℓ + 1 := by rfl

theorem phaseEvent_subset_Ico (ℓ m : ℕ) (θ : ℝ) : phaseEvent ℓ m θ ⊆ Set.Ico (0 : ℝ) 1 :=
  fun _ hz ↦ (rotInterval_subset_Ico 0 θ) hz.1

theorem measurableSet_phaseEvent (ℓ m : ℕ) (θ : ℝ) : MeasurableSet (phaseEvent ℓ m θ) := by
  have hsum : Measurable (fun z : ℝ ↦
      ∑ h ∈ Finset.range (m + 1), (rotInterval h θ).indicator (fun _ ↦ (1 : ℕ)) z) :=
    Finset.measurable_sum _ fun h _ ↦ measurable_const.indicator (measurableSet_rotInterval h θ)
  exact (measurableSet_rotInterval 0 θ).inter
    ((measurableSet_rotInterval m θ).inter (hsum (measurableSet_singleton (ℓ + 1))))

theorem volume_phaseEvent_le_one (ℓ m : ℕ) (θ : ℝ) :
    MeasureTheory.volume (phaseEvent ℓ m θ) ≤ 1 :=
  (measure_mono (phaseEvent_subset_Ico ℓ m θ)).trans_eq (by simp [Real.volume_Ico])

theorem volume_phaseEvent_ne_top (ℓ m : ℕ) (θ : ℝ) :
    MeasureTheory.volume (phaseEvent ℓ m θ) ≠ ⊤ :=
  ((volume_phaseEvent_le_one ℓ m θ).trans_lt ENNReal.one_lt_top).ne

/-- Local phase density `g_{ℓ, m}(θ) = Leb(phaseEvent ℓ m θ)`. -/
noncomputable def localDensity (ℓ m : ℕ) (θ : ℝ) : ℝ :=
  (MeasureTheory.volume (phaseEvent ℓ m θ)).toReal

theorem localDensity_def (ℓ m : ℕ) (θ : ℝ) :
    localDensity ℓ m θ = (MeasureTheory.volume (phaseEvent ℓ m θ)).toReal := by rfl

theorem localDensity_nonneg (ℓ m : ℕ) (θ : ℝ) : 0 ≤ localDensity ℓ m θ :=
  ENNReal.toReal_nonneg

theorem localDensity_le_one (ℓ m : ℕ) (θ : ℝ) : localDensity ℓ m θ ≤ 1 := by
  rw [localDensity_def]
  exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using volume_phaseEvent_le_one ℓ m θ)

private lemma symmDiff_phaseEvent_subset (ℓ m : ℕ) (θ θ' : ℝ) :
    symmDiff (phaseEvent ℓ m θ) (phaseEvent ℓ m θ') ⊆
      ⋃ h ∈ Finset.range (m + 1), symmDiff (rotInterval h θ) (rotInterval h θ') := by
  classical
  intro z hz; by_contra hnot
  simp only [Set.mem_iUnion, Finset.mem_range, not_exists] at hnot
  have heqv : ∀ h ∈ Finset.range (m + 1), (z ∈ rotInterval h θ ↔ z ∈ rotInterval h θ') :=
    fun h hh ↦ by
      have hnh : z ∉ symmDiff (rotInterval h θ) (rotInterval h θ') :=
        hnot h (Finset.mem_range.mp hh)
      constructor
      · intro h1; by_contra h2; exact hnh (Or.inl ⟨h1, h2⟩)
      · intro h2; by_contra h1; exact hnh (Or.inr ⟨h2, h1⟩)
  have hsum : (∑ h ∈ Finset.range (m + 1), (rotInterval h θ).indicator (fun _ ↦ (1 : ℕ)) z) =
      ∑ h ∈ Finset.range (m + 1), (rotInterval h θ').indicator (fun _ ↦ (1 : ℕ)) z :=
    Finset.sum_congr rfl fun h hh ↦ by simp only [Set.indicator_apply, heqv h hh]
  have hev : z ∈ phaseEvent ℓ m θ ↔ z ∈ phaseEvent ℓ m θ' := by
    simp only [mem_phaseEvent_iff, heqv 0 (Finset.mem_range.mpr (Nat.zero_lt_succ m)),
      heqv m (Finset.mem_range.mpr (Nat.lt_succ_self m)), hsum]
  rcases hz with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> [exact h2 (hev.mp h1); exact h2 (hev.mpr h1)]

/-- Lipschitz bound `|g_{ℓ, m}(θ) - g_{ℓ, m}(θ')| ≤ (m + 1) |θ - θ'|` for `θ, θ' ∈ [0, 1]`. -/
theorem localDensity_lipschitz (ℓ m : ℕ) {θ θ' : ℝ}
    (hθ : θ ∈ Set.Icc 0 1) (hθ' : θ' ∈ Set.Icc 0 1) :
    |localDensity ℓ m θ - localDensity ℓ m θ'| ≤ (m + 1 : ℝ) * |θ - θ'| := by
  classical
  wlog hle : localDensity ℓ m θ' ≤ localDensity ℓ m θ generalizing θ θ' with H
  · rw [abs_sub_comm, abs_sub_comm θ]; exact H hθ' hθ (le_of_not_ge hle)
  have hvol : MeasureTheory.volume (symmDiff (phaseEvent ℓ m θ) (phaseEvent ℓ m θ')) ≤
      ((m + 1 : ℕ) : ENNReal) * ENNReal.ofReal |θ - θ'| :=
    calc MeasureTheory.volume (symmDiff (phaseEvent ℓ m θ) (phaseEvent ℓ m θ'))
        ≤ MeasureTheory.volume
            (⋃ h ∈ Finset.range (m + 1), symmDiff (rotInterval h θ) (rotInterval h θ')) :=
          measure_mono (symmDiff_phaseEvent_subset ℓ m θ θ')
      _ ≤ ∑ h ∈ Finset.range (m + 1),
            MeasureTheory.volume (symmDiff (rotInterval h θ) (rotInterval h θ')) :=
          measure_biUnion_finset_le _ _
      _ = ∑ _h ∈ Finset.range (m + 1), ENNReal.ofReal |θ - θ'| :=
          Finset.sum_congr rfl fun h _ ↦ volume_symmDiff_rotInterval h hθ hθ'
      _ = ((m + 1 : ℕ) : ENNReal) * ENNReal.ofReal |θ - θ'| := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hsd_ne : MeasureTheory.volume (symmDiff (phaseEvent ℓ m θ) (phaseEvent ℓ m θ')) ≠ ⊤ :=
    measure_symmDiff_ne_top (volume_phaseEvent_ne_top ℓ m θ) (volume_phaseEvent_ne_top ℓ m θ')
  have hsub : phaseEvent ℓ m θ ⊆
      phaseEvent ℓ m θ' ∪ symmDiff (phaseEvent ℓ m θ) (phaseEvent ℓ m θ') := fun z hz ↦
    if hz' : z ∈ phaseEvent ℓ m θ' then Or.inl hz' else Or.inr (Or.inl ⟨hz, hz'⟩)
  have hle1 : localDensity ℓ m θ ≤ localDensity ℓ m θ' +
      (MeasureTheory.volume (symmDiff (phaseEvent ℓ m θ) (phaseEvent ℓ m θ'))).toReal := by
    rw [localDensity_def, localDensity_def,
      ← ENNReal.toReal_add (volume_phaseEvent_ne_top ℓ m θ') hsd_ne]
    exact ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨volume_phaseEvent_ne_top ℓ m θ', hsd_ne⟩)
      ((measure_mono hsub).trans (measure_union_le _ _))
  have hreal : (MeasureTheory.volume (symmDiff (phaseEvent ℓ m θ) (phaseEvent ℓ m θ'))).toReal ≤
      (m + 1 : ℝ) * |θ - θ'| := by
    calc (MeasureTheory.volume (symmDiff (phaseEvent ℓ m θ) (phaseEvent ℓ m θ'))).toReal
        ≤ (((m + 1 : ℕ) : ENNReal) * ENNReal.ofReal |θ - θ'|).toReal :=
          ENNReal.toReal_mono (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) ENNReal.ofReal_ne_top)
            hvol
      _ = (m + 1 : ℝ) * |θ - θ'| := by
          rw [ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_ofReal (abs_nonneg _)]
          push_cast; rfl
  rw [abs_of_nonneg (sub_nonneg.mpr hle)]; linarith

theorem localDensity_continuousOn (ℓ m : ℕ) : ContinuousOn (localDensity ℓ m) (Set.Icc 0 1) := by
  rw [Metric.continuousOn_iff]
  intro θ hθ ε hε
  have hm_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  refine ⟨ε / ((m : ℝ) + 1), div_pos hε hm_pos, fun θ' hθ' hdist ↦ ?_⟩
  rw [Real.dist_eq] at hdist ⊢
  calc |localDensity ℓ m θ' - localDensity ℓ m θ|
      ≤ (m + 1 : ℝ) * |θ' - θ| := localDensity_lipschitz ℓ m hθ' hθ
    _ < (m + 1 : ℝ) * (ε / ((m : ℝ) + 1)) := by gcongr
    _ = ε := mul_div_cancel₀ ε hm_pos.ne'

theorem localDensity_continuousOn_J (ℓ m : ℕ) : ContinuousOn (localDensity ℓ m) JInterval :=
  (localDensity_continuousOn ℓ m).mono fun _ hx ↦
    ⟨alphaConst_pos.le.trans (mem_JInterval_iff.mp hx).1,
      (mem_JInterval_iff.mp hx).2.trans betaConst_lt_one.le⟩

end LocalDensity

/-! ### 2. Phase integrand `f_{ℓ, m}`, phase profile `P_{ℓ, m}`, and cycle average -/
section PhaseProfileSection

/-- Phase integrand `f_{ℓ, m}(v) = g_{ℓ, m}(Θ(v))`. -/
noncomputable def phaseIntegrand (ℓ m : ℕ) (v : ℝ) : ℝ := localDensity ℓ m (thetaFn v)

theorem phaseIntegrand_def (ℓ m : ℕ) (v : ℝ) :
    phaseIntegrand ℓ m v = localDensity ℓ m (thetaFn v) := by rfl

theorem phaseIntegrand_nonneg (ℓ m : ℕ) (v : ℝ) : 0 ≤ phaseIntegrand ℓ m v :=
  localDensity_nonneg ℓ m _

theorem phaseIntegrand_le_one (ℓ m : ℕ) (v : ℝ) : phaseIntegrand ℓ m v ≤ 1 :=
  localDensity_le_one ℓ m _

theorem phaseIntegrand_continuousOn (ℓ m : ℕ) :
    ContinuousOn (phaseIntegrand ℓ m) (Set.Ioi 0) :=
  (localDensity_continuousOn_J ℓ m).comp thetaFn_continuousOn fun _ hv ↦ thetaFn_mem_JInterval hv

theorem phaseIntegrand_mul_phi_pow_four (ℓ m : ℕ) {v : ℝ} (hv : 0 < v) :
    phaseIntegrand ℓ m (Real.goldenRatio ^ 4 * v) = phaseIntegrand ℓ m v := by
  rw [phaseIntegrand_def, phaseIntegrand_def, thetaFn_mul_phi_pow_four hv]

theorem phaseIntegrand_mul_phi_zpow_four (ℓ m : ℕ) (k : ℤ) {v : ℝ} (hv : 0 < v) :
    phaseIntegrand ℓ m (Real.goldenRatio ^ (4 * k) * v) = phaseIntegrand ℓ m v := by
  rw [phaseIntegrand_def, phaseIntegrand_def, thetaFn_mul_phi_zpow_four k hv]

theorem phaseIntegrand_intervalIntegrable (ℓ m : ℕ) (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    IntervalIntegrable (phaseIntegrand ℓ m) MeasureTheory.volume a b := by
  wlog hle : a ≤ b generalizing a b with H
  · exact (H b a hb ha (le_of_not_ge hle)).symm
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hle]
  have haes : AEStronglyMeasurable (phaseIntegrand ℓ m) (volume.restrict (Set.Ioc a b)) :=
    ((phaseIntegrand_continuousOn ℓ m).mono
      fun _ (hx : _ ∈ Set.Ioc a b) ↦ lt_of_le_of_lt ha hx.1).aestronglyMeasurable measurableSet_Ioc
  refine MeasureTheory.IntegrableOn.of_bound (by simp [Real.volume_Ioc]) haes 1 ?_
  filter_upwards with x
  rw [Real.norm_eq_abs, abs_of_nonneg (phaseIntegrand_nonneg ℓ m x)]
  exact phaseIntegrand_le_one ℓ m x

/-- Phase profile `P_{ℓ, m}(λ) = (1 / λ) * ∫_0^λ f_{ℓ, m}(v) dv`. -/
noncomputable def phaseProfile (ℓ m : ℕ) (lam : ℝ) : ℝ :=
  (1 / lam) * ∫ v in (0 : ℝ)..lam, phaseIntegrand ℓ m v

theorem phaseProfile_def (ℓ m : ℕ) (lam : ℝ) :
    phaseProfile ℓ m lam = (1 / lam) * ∫ v in (0 : ℝ)..lam, phaseIntegrand ℓ m v := by rfl

theorem phaseProfile_nonneg (ℓ m : ℕ) {lam : ℝ} (hlam : 0 < lam) :
    0 ≤ phaseProfile ℓ m lam :=
  mul_nonneg (by positivity)
    (intervalIntegral.integral_nonneg hlam.le fun _ _ ↦ phaseIntegrand_nonneg ℓ m _)

theorem phaseProfile_le_one (ℓ m : ℕ) {lam : ℝ} (hlam : 0 < lam) :
    phaseProfile ℓ m lam ≤ 1 := by
  rw [phaseProfile_def]
  have hint : (∫ v in (0 : ℝ)..lam, phaseIntegrand ℓ m v) ≤ ∫ _v in (0 : ℝ)..lam, (1 : ℝ) :=
    intervalIntegral.integral_mono_on hlam.le (phaseIntegrand_intervalIntegrable ℓ m 0 lam le_rfl
      hlam.le) intervalIntegrable_const fun v _ ↦ phaseIntegrand_le_one ℓ m v
  simp only [intervalIntegral.integral_const, smul_eq_mul, mul_one, sub_zero] at hint
  calc (1 / lam) * ∫ v in (0 : ℝ)..lam, phaseIntegrand ℓ m v
      ≤ (1 / lam) * lam := mul_le_mul_of_nonneg_left hint (by positivity)
    _ = 1 := one_div_mul_cancel hlam.ne'

theorem hasDerivAt_mul_phaseProfile (ℓ m : ℕ) {lam : ℝ} (hlam : 0 < lam) :
    HasDerivAt (fun v ↦ v * phaseProfile ℓ m v) (phaseIntegrand ℓ m lam) lam := by
  have hmeas : StronglyMeasurableAtFilter (phaseIntegrand ℓ m) (𝓝 lam) volume :=
    (phaseIntegrand_continuousOn ℓ m).stronglyMeasurableAtFilter isOpen_Ioi lam hlam
  have hderiv := intervalIntegral.integral_hasDerivAt_right
    (phaseIntegrand_intervalIntegrable ℓ m 0 lam le_rfl hlam.le) hmeas
    ((phaseIntegrand_continuousOn ℓ m).continuousAt (isOpen_Ioi.mem_nhds hlam))
  refine hderiv.congr_of_eventuallyEq ?_
  filter_upwards [isOpen_Ioi.mem_nhds hlam] with v hv
  rw [phaseProfile_def, ← mul_assoc, mul_one_div_cancel hv.ne', one_mul]

theorem phaseProfile_continuousOn (ℓ m : ℕ) : ContinuousOn (phaseProfile ℓ m) (Set.Ioi 0) := by
  intro lam hlam
  have hdiv : ContinuousAt (fun v ↦ (1 / v) * (v * phaseProfile ℓ m v)) lam :=
    (continuousAt_const.div continuousAt_id hlam.ne').mul
      (hasDerivAt_mul_phaseProfile ℓ m hlam).continuousAt
  refine (hdiv.congr ?_).continuousWithinAt
  filter_upwards [isOpen_Ioi.mem_nhds hlam] with v hv
  rw [← mul_assoc, one_div_mul_cancel hv.ne', one_mul]

theorem phaseProfile_mul_phi_zpow_four (ℓ m : ℕ) (k : ℤ) {lam : ℝ} (hlam : 0 < lam) :
    phaseProfile ℓ m (Real.goldenRatio ^ (4 * k) * lam) = phaseProfile ℓ m lam := by
  set c := Real.goldenRatio ^ (4 * k)
  have hc_ne : c ≠ 0 := (zpow_pos Real.goldenRatio_pos _).ne'
  have hcongr : ∀ w ∈ Set.uIcc 0 lam, phaseIntegrand ℓ m (c * w) = phaseIntegrand ℓ m w := by
    intro w hw; rw [Set.uIcc_of_le hlam.le] at hw
    rcases eq_or_lt_of_le hw.1 with rfl | hw_pos
    · rw [mul_zero]
    · exact phaseIntegrand_mul_phi_zpow_four ℓ m k hw_pos
  have hint : (∫ v in (0 : ℝ)..(c * lam), phaseIntegrand ℓ m v) =
      c * ∫ w in (0 : ℝ)..lam, phaseIntegrand ℓ m w := by
    have hcomp := intervalIntegral.smul_integral_comp_mul_left (phaseIntegrand ℓ m) c (a := (0 : ℝ))
      (b := lam)
    rw [mul_zero, smul_eq_mul, intervalIntegral.integral_congr hcongr] at hcomp
    exact hcomp.symm
  rw [phaseProfile_def, phaseProfile_def, hint]
  have hlam_ne : lam ≠ 0 := hlam.ne'; field_simp

theorem phaseProfile_mul_phi_pow_four (ℓ m : ℕ) {lam : ℝ} (hlam : 0 < lam) :
    phaseProfile ℓ m (Real.goldenRatio ^ 4 * lam) = phaseProfile ℓ m lam := by
  simpa using phaseProfile_mul_phi_zpow_four ℓ m 1 hlam

theorem phaseProfile_eq_cycle_average (ℓ m : ℕ) {lam : ℝ} (hlam : 0 < lam) :
    phaseProfile ℓ m lam =
      (1 / (lam * (1 - Real.goldenRatio ^ (-4 : ℤ)))) *
        ∫ v in (Real.goldenRatio ^ (-4 : ℤ) * lam)..lam, phaseIntegrand ℓ m v := by
  set q := Real.goldenRatio ^ (-4 : ℤ)
  have hq_pos : 0 < q := zpow_pos Real.goldenRatio_pos _
  have h1q_ne : 1 - q ≠ 0 := sub_ne_zero.mpr (ne_of_gt <| by
    rw [← zpow_zero φ]; exact (zpow_lt_zpow_iff_right₀ Real.one_lt_goldenRatio).mpr (by norm_num))
  have hscale : (∫ v in (0 : ℝ)..(q * lam), phaseIntegrand ℓ m v) =
      q * ∫ v in (0 : ℝ)..lam, phaseIntegrand ℓ m v := by
    have hp := phaseProfile_mul_phi_zpow_four ℓ m (-1) hlam
    rw [show (4 * (-1 : ℤ)) = -4 by norm_num, phaseProfile_def, phaseProfile_def] at hp
    have hmul := congrArg (fun t ↦ (q * lam) * t) hp
    rw [← mul_assoc, mul_one_div_cancel (mul_pos hq_pos hlam).ne', one_mul] at hmul
    rw [hmul]; have hlam_ne : lam ≠ 0 := hlam.ne'; field_simp
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
    (phaseIntegrand_intervalIntegrable ℓ m 0 (q * lam) le_rfl (mul_pos hq_pos hlam).le)
    (phaseIntegrand_intervalIntegrable ℓ m (q * lam) lam (mul_pos hq_pos hlam).le hlam.le)
  have hint : (1 - q) * ∫ v in (0 : ℝ)..lam, phaseIntegrand ℓ m v =
      ∫ v in (q * lam)..lam, phaseIntegrand ℓ m v := by linarith
  rw [phaseProfile_def, ← hint]; have hlam_ne : lam ≠ 0 := hlam.ne'; field_simp

end PhaseProfileSection

end Papers.arxiv_2608_19886
