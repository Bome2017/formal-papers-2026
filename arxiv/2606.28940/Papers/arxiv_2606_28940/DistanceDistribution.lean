module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kaushlendra Pandey, Nithin V Sabu, Abhishek
   K. Gupta, "Modeling and Analysis of Sensing Assisted UAV Networks for Urban Vehicular
   Communications", arXiv:2606.28940 (v1), https://arxiv.org/abs/2606.28940. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2606_28940/README.md.
-/

public import Papers.arxiv_2606_28940.SectorLoadPMF

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Probability.Density

/-!
# Order-Statistic Distance Distributions in a Sensing Sector

This module formalizes the order-statistic horizontal distance distributions of LoS-detectable
vehicles in an angular sensing sector under standard Lean axioms:

1. **Order-statistic distance random variable $R_n(\omega) \in \mathbb{R}_{\ge 0}^\infty$**:
   `nthNearestDetectableDist`, measurability `measurable_nthNearestDetectableDist`, and
   right-continuous level-set equivalence `nthNearestDetectableDist_le_ofReal_iff`.
2. **Closed-form CDF & PDF and Cox-process distance laws**:
   `nthNearestVehicleCDF`, `nthNearestVehiclePDF`, `nearestVehicleCDF`, `nearestVehiclePDF`,
   `measureReal_nthNearestDetectableDist_le`, `measureReal_nearestDetectableDist_le`,
   `measureReal_nearest_and_nthNearest_in_sensingZone`, monotonicity, $[0, 1]$-bounds, strict
   upper/lower bounds, and tail-sum representation `nthNearestVehicleCDF_eq_tsum_tail`.
3. **Unconditional $C^1$ smoothness via scaling, PDF nonnegativity, FTC & pushforward density**:
   radial/chord scaling removing $r$-dependent integration limits, unconditional `ContinuousOn`,
   `DifferentiableAt`, `HasDerivAt`, and `deriv` identities on $(0, \infty)$, PDF nonnegativity,
   `integrableOn_nthNearestVehiclePDF_Ioc`, `integral_nthNearestVehiclePDF_eq_cdf`,
   `map_toReal_nthNearestDetectableDist_restrict_eq_withDensity`, and
   `setIntegral_nthNearestDetectableDist_le_eq`.

## Main declarations

- `Papers.arxiv_2606_28940.nthNearestDetectableDist`,
  `Papers.arxiv_2606_28940.measurable_nthNearestDetectableDist`,
  `Papers.arxiv_2606_28940.nthNearestDetectableDist_le_ofReal_iff`:
  order-statistic distance functional $R_n(\Psi_{\mathrm{th}})$ and level-set characterization.
- `Papers.arxiv_2606_28940.nthNearestVehicleCDF`,
  `Papers.arxiv_2606_28940.nthNearestVehiclePDF`,
  `Papers.arxiv_2606_28940.nearestVehicleCDF`,
  `Papers.arxiv_2606_28940.nearestVehiclePDF`,
  `Papers.arxiv_2606_28940.measureReal_nthNearestDetectableDist_le`,
  `Papers.arxiv_2606_28940.measureReal_nearest_and_nthNearest_in_sensingZone`:
  closed-form CDF/PDF and Cox-process distance distribution theorems.
- `Papers.arxiv_2606_28940.hasDerivAt_nthNearestVehicleCDF`,
  `Papers.arxiv_2606_28940.deriv_nthNearestVehicleCDF`,
  `Papers.arxiv_2606_28940.nthNearestVehiclePDF_nonneg`,
  `Papers.arxiv_2606_28940.integral_nthNearestVehiclePDF_eq_cdf`,
  `Papers.arxiv_2606_28940.map_toReal_nthNearestDetectableDist_restrict_eq_withDensity`,
  `Papers.arxiv_2606_28940.setIntegral_nthNearestDetectableDist_le_eq`:
  unconditional derivative laws, fundamental theorem of calculus, and deconditioning integral.

## Source correspondence

- `uav_isac_f.tex` (`arXiv:2606.28940v1`), Section III,
  Corollaries 3.2–3.4 (`\label{CDFRn}`, lines 901–959).

## Formalization notes

See `Papers/arxiv_2606_28940/README.md#formalization-notes` (item 4):
- In `arXiv:2606.28940v1` Corollary 3.2 eq. `\label{CDFRn}` (line 905), the outer summation
  upper limit is typeset as $k - 1$ (reusing the summation index $k$) instead of $n - 1$
  (cf. eq. `\label{PDFRn}`, line 912); `nthNearestVehicleCDF` sums over `Finset.range n`.
-/

public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Topology Nat

namespace Papers.arxiv_2606_28940

/-! ### Order-statistic distance random variable $R_n$ (`nthNearestDetectableDist`) -/

/-- Monotonicity of `cartesianSectorRegion r γ` in the nonnegative radius $r$. -/
theorem cartesianSectorRegion_mono {r₁ r₂ : ℝ} (hr₁ : 0 ≤ r₁) (hr₁₂ : r₁ ≤ r₂) (γ : ℝ) :
    cartesianSectorRegion r₁ γ ⊆ cartesianSectorRegion r₂ γ := fun _ hp ↦ by
  rw [mem_cartesianSectorRegion_iff] at hp ⊢
  exact ⟨hp.1, hp.2.1.trans (pow_le_pow_left₀ hr₁ hr₁₂ 2), hp.2.2⟩

private lemma iInter_cartesianSectorRegion_add_inv_succ {r : ℝ} (hr : 0 ≤ r) (γ : ℝ) :
    (⋂ m : ℕ, cartesianSectorRegion (r + 1 / (m + 1 : ℝ)) γ) = cartesianSectorRegion r γ := by
  refine Subset.antisymm (fun p hp ↦ ?_) (subset_iInter fun m ↦
    cartesianSectorRegion_mono hr (le_add_of_nonneg_right (by positivity)) γ)
  rw [mem_iInter] at hp
  have hp0 := mem_cartesianSectorRegion_iff.mp (hp 0)
  have htend : Tendsto (fun m : ℕ ↦ (r + 1 / (m + 1 : ℝ)) ^ 2) atTop (𝓝 (r ^ 2)) := by
    simpa using ((tendsto_const_nhds (x := r)).add tendsto_one_div_add_atTop_nhds_zero_nat).pow 2
  exact mem_cartesianSectorRegion_iff.mpr ⟨hp0.1,
    ge_of_tendsto' htend fun m ↦ (mem_cartesianSectorRegion_iff.mp (hp m)).2.1, hp0.2.2⟩

/-- Horizontal distance $R_n(\Psi_{\mathrm{th}}) \in [0, \infty]$ from the UAV ground projection
to the $n$th-nearest LoS-detectable vehicle in the angular sector of beamwidth $\gamma$. -/
def nthNearestDetectableDist (Ψth : Measure (ℝ × ℝ)) (γ : ℝ) (n : ℕ) : ℝ≥0∞ :=
  sInf {r : ℝ≥0∞ | ∃ r₀ : ℝ, 0 ≤ r₀ ∧ r = ENNReal.ofReal r₀ ∧
    (n : ℝ≥0∞) ≤ Ψth (cartesianSectorRegion r₀ γ)}

theorem nthNearestDetectableDist_def (Ψth : Measure (ℝ × ℝ)) (γ : ℝ) (n : ℕ) :
    nthNearestDetectableDist Ψth γ n =
      sInf {r : ℝ≥0∞ | ∃ r₀ : ℝ, 0 ≤ r₀ ∧ r = ENNReal.ofReal r₀ ∧
        (n : ℝ≥0∞) ≤ Ψth (cartesianSectorRegion r₀ γ)} := (rfl)

@[simp, grind =]
theorem nthNearestDetectableDist_zero (Ψth : Measure (ℝ × ℝ)) (γ : ℝ) :
    nthNearestDetectableDist Ψth γ 0 = 0 :=
  le_zero_iff.mp (sInf_le ⟨0, le_rfl, ENNReal.ofReal_zero.symm, by simp⟩)

/-- Monotonicity of `nthNearestDetectableDist` in the order index $n$. -/
theorem nthNearestDetectableDist_mono (Ψth : Measure (ℝ × ℝ)) (γ : ℝ) {m n : ℕ} (hmn : m ≤ n) :
    nthNearestDetectableDist Ψth γ m ≤ nthNearestDetectableDist Ψth γ n :=
  sInf_le_sInf fun _ ⟨r₀, hr₀, hr_eq, hcnt⟩ ↦
    ⟨r₀, hr₀, hr_eq, (Nat.cast_le.mpr hmn).trans hcnt⟩

/-- Measurability of the $n$th-nearest detectable distance functional on `Measure (ℝ × ℝ)`. -/
@[fun_prop]
theorem measurable_nthNearestDetectableDist (γ : ℝ) (n : ℕ) :
    Measurable fun ξ : Measure (ℝ × ℝ) ↦ nthNearestDetectableDist ξ γ n := by
  refine measurable_of_Iio fun y ↦ ?_
  have h_eq : {ξ : Measure (ℝ × ℝ) | nthNearestDetectableDist ξ γ n < y} =
      ⋃ (q : ℚ) (_ : 0 ≤ (q : ℝ) ∧ ENNReal.ofReal (q : ℝ) < y),
        {ξ : Measure (ℝ × ℝ) | (n : ℝ≥0∞) ≤ ξ (cartesianSectorRegion (q : ℝ) γ)} := by
    ext ξ
    simp only [mem_ofPred_eq, mem_iUnion, exists_prop, nthNearestDetectableDist_def, sInf_lt_iff]
    refine ⟨?_, fun ⟨q, ⟨hq0, hqy⟩, hcnt⟩ ↦ ⟨ENNReal.ofReal (q : ℝ), ⟨q, hq0, rfl, hcnt⟩, hqy⟩⟩
    rintro ⟨_, ⟨r₀, hr₀, rfl, hcnt⟩, hlt⟩
    by_cases hy_top : y = ∞
    · subst hy_top
      obtain ⟨q, hq⟩ := exists_rat_gt r₀
      exact ⟨q, ⟨hr₀.trans hq.le, ENNReal.ofReal_lt_top⟩,
        hcnt.trans (measure_mono (cartesianSectorRegion_mono hr₀ hq.le γ))⟩
    · have hy_pos : 0 < y.toReal := ENNReal.toReal_pos (zero_le.trans_lt hlt).ne' hy_top
      have hlt_real : r₀ < y.toReal := by
        rwa [← ENNReal.ofReal_toReal hy_top, ENNReal.ofReal_lt_ofReal_iff hy_pos] at hlt
      obtain ⟨q, hr₀q, hqy⟩ := exists_rat_btwn hlt_real
      refine ⟨q, ⟨hr₀.trans hr₀q.le, ?_⟩,
        hcnt.trans (measure_mono (cartesianSectorRegion_mono hr₀ hr₀q.le γ))⟩
      rwa [← ENNReal.ofReal_toReal hy_top, ENNReal.ofReal_lt_ofReal_iff hy_pos]
  change MeasurableSet {ξ : Measure (ℝ × ℝ) | nthNearestDetectableDist ξ γ n < y}
  rw [h_eq]
  exact MeasurableSet.iUnion fun q ↦ MeasurableSet.iUnion fun _ ↦ measurableSet_le
    measurable_const (Measure.measurable_coe (measurableSet_cartesianSectorRegion (q : ℝ) γ))

/-- Right-continuous level-set equivalence $R_n(\xi) \le r \iff n \le
\xi(\mathcal{S}_{\mathrm{cart}}(r, \gamma))$ for $r \ge 0$ when $\xi$ is finite on
$\mathcal{S}_{\mathrm{cart}}(r + 1, \gamma)$. -/
theorem nthNearestDetectableDist_le_ofReal_iff {ξ : Measure (ℝ × ℝ)} {γ : ℝ} {n : ℕ} {r : ℝ}
    (hr : 0 ≤ r) (hfin : ξ (cartesianSectorRegion (r + 1) γ) < ∞) :
    nthNearestDetectableDist ξ γ n ≤ ENNReal.ofReal r ↔
      (n : ℝ≥0∞) ≤ ξ (cartesianSectorRegion r γ) := by
  refine ⟨fun hle ↦ ?_, fun hcnt ↦ sInf_le ⟨r, hr, rfl, hcnt⟩⟩
  have hseq (m : ℕ) : (n : ℝ≥0∞) ≤ ξ (cartesianSectorRegion (r + 1 / (m + 1 : ℝ)) γ) := by
    let rm : ℝ := r + 1 / (m + 1 : ℝ)
    have hrm_pos : 0 < rm := by dsimp [rm]; positivity
    have hs : nthNearestDetectableDist ξ γ n < ENNReal.ofReal rm := hle.trans_lt
      ((ENNReal.ofReal_lt_ofReal_iff hrm_pos).mpr (lt_add_of_pos_right r (by positivity)))
    obtain ⟨_, ⟨r₀, hr₀, rfl, hcnt⟩, hr₀_lt⟩ := sInf_lt_iff.mp hs
    exact hcnt.trans (measure_mono (cartesianSectorRegion_mono hr₀
      ((ENNReal.ofReal_lt_ofReal_iff hrm_pos).mp hr₀_lt).le γ))
  have hanti : Antitone (fun m : ℕ ↦ cartesianSectorRegion (r + 1 / (m + 1 : ℝ)) γ) :=
    fun _ _ h₁₂ ↦ cartesianSectorRegion_mono (by positivity) (by gcongr) γ
  have htend := MeasureTheory.tendsto_measure_iInter_atTop
    (fun m : ℕ ↦ (measurableSet_cartesianSectorRegion (r + 1 / (m + 1 : ℝ)) γ).nullMeasurableSet)
    hanti ⟨0, by simpa using hfin.ne⟩
  rw [iInter_cartesianSectorRegion_add_inv_succ hr γ] at htend
  exact ge_of_tendsto' htend hseq

/-! ### Closed-form CDF and PDF definitions and Cox-process distance laws -/

/-- Cumulative distribution function $F_{R_n}(r) = 1 - \sum_{k=0}^{n-1} p_k(r)$ of the horizontal
distance to the $n$th-nearest detectable vehicle in a sensing sector of beamwidth $\gamma$. -/
def nthNearestVehicleCDF (a b H γ lamL lamV : ℝ) (n : ℕ) (r : ℝ) : ℝ :=
  1 - ∑ k ∈ Finset.range n, sectorLoadPMF a b H γ lamL lamV k r

theorem nthNearestVehicleCDF_def (a b H γ lamL lamV : ℝ) (n : ℕ) (r : ℝ) :
    nthNearestVehicleCDF a b H γ lamL lamV n r =
      1 - ∑ k ∈ Finset.range n, sectorLoadPMF a b H γ lamL lamV k r := (rfl)

/-- Probability density function $f_{R_n}(r) = -\sum_{k=0}^{n-1} \frac{\mathrm{d}}{\mathrm{d}r}
p_k(r)$ of the horizontal distance to the $n$th-nearest detectable vehicle. -/
def nthNearestVehiclePDF (a b H γ lamL lamV : ℝ) (n : ℕ) (r : ℝ) : ℝ :=
  -∑ k ∈ Finset.range n, deriv (sectorLoadPMF a b H γ lamL lamV k) r

theorem nthNearestVehiclePDF_def (a b H γ lamL lamV : ℝ) (n : ℕ) (r : ℝ) :
    nthNearestVehiclePDF a b H γ lamL lamV n r =
      -∑ k ∈ Finset.range n, deriv (sectorLoadPMF a b H γ lamL lamV k) r := (rfl)

/-- Cumulative distribution function $F_{R_1}(r) = 1 - \exp(f_0(r))$ of the horizontal distance
to the nearest detectable vehicle in the sensing sector. -/
def nearestVehicleCDF (a b H γ lamL lamV r : ℝ) : ℝ :=
  1 - Real.exp (sectorZeroCumulant a b H γ lamL lamV r)

theorem nearestVehicleCDF_def (a b H γ lamL lamV r : ℝ) :
    nearestVehicleCDF a b H γ lamL lamV r =
      1 - Real.exp (sectorZeroCumulant a b H γ lamL lamV r) := (rfl)

/-- Probability density function $f_{R_1}(r) = -f_0^{(1)}(r)\exp(f_0(r))$ of the horizontal
distance to the nearest detectable vehicle in the sensing sector. -/
def nearestVehiclePDF (a b H γ lamL lamV r : ℝ) : ℝ :=
  -deriv (sectorZeroCumulant a b H γ lamL lamV) r *
    Real.exp (sectorZeroCumulant a b H γ lamL lamV r)

theorem nearestVehiclePDF_def (a b H γ lamL lamV r : ℝ) :
    nearestVehiclePDF a b H γ lamL lamV r =
      -deriv (sectorZeroCumulant a b H γ lamL lamV) r *
        Real.exp (sectorZeroCumulant a b H γ lamL lamV r) := (rfl)

@[simp, grind =]
theorem nthNearestVehicleCDF_zero (a b H γ lamL lamV r : ℝ) :
    nthNearestVehicleCDF a b H γ lamL lamV 0 r = 1 := by
  simp [nthNearestVehicleCDF_def]

@[simp, grind =]
theorem nthNearestVehicleCDF_one (a b H γ lamL lamV r : ℝ) :
    nthNearestVehicleCDF a b H γ lamL lamV 1 r = nearestVehicleCDF a b H γ lamL lamV r := by
  simp [nthNearestVehicleCDF_def, nearestVehicleCDF_def]

@[simp]
theorem nthNearestVehicleCDF_zero_radius (a b H γ lamL lamV : ℝ) {n : ℕ} (hn : 1 ≤ n) :
    nthNearestVehicleCDF a b H γ lamL lamV n 0 = 0 := by
  rw [nthNearestVehicleCDF_def, Finset.sum_eq_single 0]
  · simp
  · intro k _ hk0; simp [hk0]
  · intro h0; exact False.elim (h0 (Finset.mem_range.mpr hn))

@[simp, grind =]
theorem nearestVehicleCDF_zero_radius (a b H γ lamL lamV : ℝ) :
    nearestVehicleCDF a b H γ lamL lamV 0 = 0 := by
  simp [nearestVehicleCDF_def]

@[simp, grind =]
theorem nthNearestVehiclePDF_zero (a b H γ lamL lamV r : ℝ) :
    nthNearestVehiclePDF a b H γ lamL lamV 0 r = 0 := by
  simp [nthNearestVehiclePDF_def]

/-- At $n = 1$, `nthNearestVehiclePDF` coincides with `nearestVehiclePDF`. -/
@[simp, grind =]
theorem nthNearestVehiclePDF_one (a b H γ lamL lamV r : ℝ) :
    nthNearestVehiclePDF a b H γ lamL lamV 1 r = nearestVehiclePDF a b H γ lamL lamV r := by
  rw [nthNearestVehiclePDF_def, Finset.sum_range_one, nearestVehiclePDF_def,
    funext (sectorLoadPMF_zero a b H γ lamL lamV)]
  let f : ℝ → ℝ := sectorZeroCumulant a b H γ lamL lamV
  by_cases hdf : DifferentiableAt ℝ f r
  · rw [(hdf.hasDerivAt.exp).deriv]; ring
  · have hnot_exp : ¬ DifferentiableAt ℝ (fun x ↦ Real.exp (f x)) r := fun hexp ↦ by
      have hlog := hexp.hasDerivAt.log (Real.exp_ne_zero (f r))
      rw [show (fun x ↦ Real.log (Real.exp (f x))) = f from funext fun x ↦ Real.log_exp (f x)]
        at hlog
      exact hdf hlog.differentiableAt
    rw [deriv_zero_of_not_differentiableAt hdf, deriv_zero_of_not_differentiableAt hnot_exp]; ring

/-- On any probability space supporting independent horizontal and vertical MPLP road Poisson
random measures `Φh, Φv` of rate `lamL` and an LoS-thinned Cox process `Ψth` with directing
intensity `mplpLosIntensity a b H lamV (Φh ω) (Φv ω)`, the distribution function of the
$n$th-nearest detectable distance satisfies $\mathbb{P}(R_n \le r) = F_{R_n}(r)$. -/
theorem measureReal_nthNearestDetectableDist_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Φh Φv : Ω → Measure ℝ} {Ψth : Ω → Measure (ℝ × ℝ)}
    {a b H r γ : ℝ} {lamL lamV : ℝ≥0} (ha : 0 ≤ a) (hr : 0 ≤ r) (hγ0 : 0 < γ) (hγπ : γ < Real.pi)
    (hind : IndepFun Φh Φv P)
    (hΦh : TauCeti.Probability.IsPoissonRandomMeasure P Φh ((lamL : ℝ≥0∞) • volume))
    (hΦv : TauCeti.Probability.IsPoissonRandomMeasure P Φv ((lamL : ℝ≥0∞) • volume))
    (hCox : IsCoxProcess P Ψth fun ω ↦ mplpLosIntensity a b H lamV (Φh ω) (Φv ω)) (n : ℕ) :
    P.real {ω | nthNearestDetectableDist (Ψth ω) γ n ≤ ENNReal.ofReal r} =
      nthNearestVehicleCDF a b H γ (lamL : ℝ) (lamV : ℝ) n r := by
  have hfin_r1 := ae_mplpLosIntensity_cartesianSectorRegion_lt_top
    (b := b) (H := H) (lamV := lamV) ha (by linarith : 0 ≤ r + 1) hγ0 hγπ hΦh hΦv
  have hae_r1 := hCox.ae_exists_eq_natCast (measurableSet_cartesianSectorRegion (r + 1) γ) hfin_r1
  have hfin_r := ae_mplpLosIntensity_cartesianSectorRegion_lt_top
    (b := b) (H := H) (lamV := lamV) ha hr hγ0 hγπ hΦh hΦv
  have hae_r := hCox.ae_exists_eq_natCast (measurableSet_cartesianSectorRegion r γ) hfin_r
  let E : ℕ → Set Ω := fun k ↦ {ω | Ψth ω (cartesianSectorRegion r γ) = (k : ℝ≥0∞)}
  have hcnt_meas : Measurable fun ω ↦ Ψth ω (cartesianSectorRegion r γ) :=
    (Measure.measurable_coe (measurableSet_cartesianSectorRegion r γ)).comp
      (isCoxProcess_iff.mp hCox).2.1
  have hE_meas (k : ℕ) : MeasurableSet (E k) := hcnt_meas (measurableSet_singleton (k : ℝ≥0∞))
  have hae_eq : ({ω | nthNearestDetectableDist (Ψth ω) γ n ≤ ENNReal.ofReal r} : Set Ω) =ᵐ[P]
      (⋃ k ∈ Finset.range n, E k)ᶜ := by
    filter_upwards [hae_r1, hae_r] with ω ⟨m₁, hm₁⟩ ⟨m, hm⟩
    have hlt_top : Ψth ω (cartesianSectorRegion (r + 1) γ) < ∞ :=
      hm₁ ▸ ENNReal.natCast_lt_top m₁
    simp only [mem_ofPred_eq, Set.mem_compl_iff, Set.mem_iUnion, Finset.mem_range, E]
    rw [nthNearestDetectableDist_le_ofReal_iff hr hlt_top, hm, Nat.cast_le]
    push Not
    constructor
    · intro h k hk
      exact Nat.cast_injective.ne (by omega)
    · intro hall
      by_contra hlt
      exact hall m (not_le.mp hlt) rfl
  have hdisj : (↑(Finset.range n) : Set ℕ).PairwiseDisjoint E := fun _ _ _ _ hne ↦
    Set.disjoint_left.mpr fun _ h1 h2 ↦ hne (Nat.cast_injective (h1.symm.trans h2))
  rw [measureReal_congr hae_eq,
    MeasureTheory.measureReal_compl (Finset.measurableSet_biUnion _ fun k _ ↦ hE_meas k),
    probReal_univ, MeasureTheory.measureReal_biUnion_finset hdisj (fun k _ ↦ hE_meas k),
    nthNearestVehicleCDF_def]
  exact congrArg (1 - ·) (Finset.sum_congr rfl fun k _ ↦
    measureReal_sectorVehicleCount_natCast_eq_sectorLoadPMF ha hr hγ0 hγπ hind hΦh hΦv hCox k)

/-- `ℝ≥0∞`-valued measure identity for `{ω | R_n(Ψth ω) ≤ ENNReal.ofReal r}` on an LoS-thinned
MPLP-PPP Cox process. -/
theorem measure_nthNearestDetectableDist_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Φh Φv : Ω → Measure ℝ} {Ψth : Ω → Measure (ℝ × ℝ)}
    {a b H r γ : ℝ} {lamL lamV : ℝ≥0} (ha : 0 ≤ a) (hr : 0 ≤ r) (hγ0 : 0 < γ) (hγπ : γ < Real.pi)
    (hind : IndepFun Φh Φv P)
    (hΦh : TauCeti.Probability.IsPoissonRandomMeasure P Φh ((lamL : ℝ≥0∞) • volume))
    (hΦv : TauCeti.Probability.IsPoissonRandomMeasure P Φv ((lamL : ℝ≥0∞) • volume))
    (hCox : IsCoxProcess P Ψth fun ω ↦ mplpLosIntensity a b H lamV (Φh ω) (Φv ω)) (n : ℕ) :
    P {ω | nthNearestDetectableDist (Ψth ω) γ n ≤ ENNReal.ofReal r} =
      ENNReal.ofReal (nthNearestVehicleCDF a b H γ (lamL : ℝ) (lamV : ℝ) n r) := by
  rw [← measureReal_nthNearestDetectableDist_le ha hr hγ0 hγπ hind hΦh hΦv hCox n,
    measureReal_def, ENNReal.ofReal_toReal (measure_ne_top P _)]

/-- Distribution function of the nearest detectable vehicle distance $R_1$ on an LoS-thinned
MPLP-PPP Cox process: $\mathbb{P}(R_1 \le r) = 1 - \exp(f_0(r))$. -/
theorem measureReal_nearestDetectableDist_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Φh Φv : Ω → Measure ℝ} {Ψth : Ω → Measure (ℝ × ℝ)}
    {a b H r γ : ℝ} {lamL lamV : ℝ≥0} (ha : 0 ≤ a) (hr : 0 ≤ r) (hγ0 : 0 < γ) (hγπ : γ < Real.pi)
    (hind : IndepFun Φh Φv P)
    (hΦh : TauCeti.Probability.IsPoissonRandomMeasure P Φh ((lamL : ℝ≥0∞) • volume))
    (hΦv : TauCeti.Probability.IsPoissonRandomMeasure P Φv ((lamL : ℝ≥0∞) • volume))
    (hCox : IsCoxProcess P Ψth fun ω ↦ mplpLosIntensity a b H lamV (Φh ω) (Φv ω)) :
    P.real {ω | nthNearestDetectableDist (Ψth ω) γ 1 ≤ ENNReal.ofReal r} =
      nearestVehicleCDF a b H γ (lamL : ℝ) (lamV : ℝ) r := by
  simpa using measureReal_nthNearestDetectableDist_le ha hr hγ0 hγπ hind hΦh hΦv hCox 1

/-- Probabilities that the nearest and $n$th-nearest detectable vehicles lie within the sensing
zone of horizontal radius $r_{\mathrm{s}}$ on an LoS-thinned MPLP-PPP Cox process. -/
theorem measureReal_nearest_and_nthNearest_in_sensingZone {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Φh Φv : Ω → Measure ℝ}
    {Ψth : Ω → Measure (ℝ × ℝ)} {a b H rs γ : ℝ} {lamL lamV : ℝ≥0}
    (ha : 0 ≤ a) (hrs : 0 ≤ rs) (hγ0 : 0 < γ) (hγπ : γ < Real.pi)
    (hind : IndepFun Φh Φv P)
    (hΦh : TauCeti.Probability.IsPoissonRandomMeasure P Φh ((lamL : ℝ≥0∞) • volume))
    (hΦv : TauCeti.Probability.IsPoissonRandomMeasure P Φv ((lamL : ℝ≥0∞) • volume))
    (hCox : IsCoxProcess P Ψth fun ω ↦ mplpLosIntensity a b H lamV (Φh ω) (Φv ω)) (n : ℕ) :
    P.real {ω | nthNearestDetectableDist (Ψth ω) γ 1 ≤ ENNReal.ofReal rs} =
        nearestVehicleCDF a b H γ (lamL : ℝ) (lamV : ℝ) rs ∧
      P.real {ω | nthNearestDetectableDist (Ψth ω) γ n ≤ ENNReal.ofReal rs} =
        nthNearestVehicleCDF a b H γ (lamL : ℝ) (lamV : ℝ) n rs :=
  ⟨measureReal_nearestDetectableDist_le ha hrs hγ0 hγπ hind hΦh hΦv hCox,
    measureReal_nthNearestDetectableDist_le ha hrs hγ0 hγπ hind hΦh hΦv hCox n⟩

/-- Monotonicity of `nthNearestVehicleCDF` on $[0, \infty)$ for nonnegative parameters. -/
theorem monotoneOn_nthNearestVehicleCDF {a : ℝ} (ha : 0 ≤ a) (b H : ℝ) {γ lamL lamV : ℝ}
    (hγ0 : 0 < γ) (hγπ : γ < Real.pi) (hlamL : 0 ≤ lamL) (hlamV : 0 ≤ lamV) (n : ℕ) :
    MonotoneOn (nthNearestVehicleCDF a b H γ lamL lamV n) (Ici 0) := by
  intro r₁ hr₁ r₂ hr₂ hr₁₂
  obtain ⟨Ω, _, P, Φh, Φv, _, Ψth, _, hind, hΦh, hΦv, _, hCox, _, _⟩ :=
    exists_sectorVehicleCount_realization (Real.toNNReal lamL) (Real.toNNReal lamV)
      ha b H hr₂ hγ0 hγπ
  have heq1 := measureReal_nthNearestDetectableDist_le ha hr₁ hγ0 hγπ hind hΦh hΦv hCox n
  have heq2 := measureReal_nthNearestDetectableDist_le ha hr₂ hγ0 hγπ hind hΦh hΦv hCox n
  rw [Real.coe_toNNReal lamL hlamL, Real.coe_toNNReal lamV hlamV] at heq1 heq2
  rw [← heq1, ← heq2]
  exact measureReal_mono
    (fun _ hω ↦ hω.trans (ENNReal.ofReal_le_ofReal hr₁₂)) (measure_ne_top P _)

/-- Monotonicity of `nearestVehicleCDF` on $[0, \infty)$ for nonnegative physical parameters. -/
theorem monotoneOn_nearestVehicleCDF {a : ℝ} (ha : 0 ≤ a) (b H : ℝ) {γ lamL lamV : ℝ}
    (hγ0 : 0 < γ) (hγπ : γ < Real.pi) (hlamL : 0 ≤ lamL) (hlamV : 0 ≤ lamV) :
    MonotoneOn (nearestVehicleCDF a b H γ lamL lamV) (Ici 0) := by
  simpa [funext (nthNearestVehicleCDF_one a b H γ lamL lamV)] using
    monotoneOn_nthNearestVehicleCDF ha b H hγ0 hγπ hlamL hlamV 1

/-- Range bounds $0 \le F_{R_n}(r) \le 1$ on `nthNearestVehicleCDF`. -/
theorem nthNearestVehicleCDF_mem_Icc {a : ℝ} (ha : 0 ≤ a) (b H : ℝ) {γ lamL lamV r : ℝ}
    (hr : 0 ≤ r) (hγ0 : 0 < γ) (hγπ : γ < Real.pi) (hlamL : 0 ≤ lamL) (hlamV : 0 ≤ lamV)
    (n : ℕ) :
    0 ≤ nthNearestVehicleCDF a b H γ lamL lamV n r ∧
      nthNearestVehicleCDF a b H γ lamL lamV n r ≤ 1 := by
  obtain ⟨Ω, _, P, Φh, Φv, _, Ψth, _, hind, hΦh, hΦv, _, hCox, _, _⟩ :=
    exists_sectorVehicleCount_realization (Real.toNNReal lamL) (Real.toNNReal lamV)
      ha b H hr hγ0 hγπ
  have heq := measureReal_nthNearestDetectableDist_le ha hr hγ0 hγπ hind hΦh hΦv hCox n
  rw [Real.coe_toNNReal lamL hlamL, Real.coe_toNNReal lamV hlamV] at heq
  rw [← heq]
  exact ⟨measureReal_nonneg, measureReal_le_one⟩

/-- Range bounds $0 \le F_{R_1}(r) \le 1$ on `nearestVehicleCDF`. -/
theorem nearestVehicleCDF_mem_Icc {a : ℝ} (ha : 0 ≤ a) (b H : ℝ) {γ lamL lamV r : ℝ}
    (hr : 0 ≤ r) (hγ0 : 0 < γ) (hγπ : γ < Real.pi) (hlamL : 0 ≤ lamL) (hlamV : 0 ≤ lamV) :
    0 ≤ nearestVehicleCDF a b H γ lamL lamV r ∧ nearestVehicleCDF a b H γ lamL lamV r ≤ 1 := by
  simpa using nthNearestVehicleCDF_mem_Icc ha b H hr hγ0 hγπ hlamL hlamV 1

/-- Strict upper bound $F_{R_1}(r) < 1$ on `nearestVehicleCDF`. -/
theorem nearestVehicleCDF_lt_one (a b H γ lamL lamV r : ℝ) :
    nearestVehicleCDF a b H γ lamL lamV r < 1 := by
  rw [nearestVehicleCDF_def]
  linarith [Real.exp_pos (sectorZeroCumulant a b H γ lamL lamV r)]

/-- Antitonicity of `nthNearestVehicleCDF` in the order index $n$. -/
theorem antitone_nthNearestVehicleCDF {a : ℝ} (ha : 0 ≤ a) (b H : ℝ) {γ lamL lamV r : ℝ}
    (hr : 0 ≤ r) (hγ0 : 0 < γ) (hγπ : γ < Real.pi) (hlamL : 0 ≤ lamL) (hlamV : 0 ≤ lamV) :
    Antitone fun n : ℕ ↦ nthNearestVehicleCDF a b H γ lamL lamV n r := fun m n hmn ↦ by
  simp only [nthNearestVehicleCDF_def]
  linarith [Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hmn)
    fun k _ _ ↦ sectorLoadPMF_nonneg ha b H hr hγ0 hγπ hlamL hlamV k]

/-- Strict upper bound $F_{R_n}(r) < 1$ for $n \ge 1$ and nonnegative physical parameters. -/
theorem nthNearestVehicleCDF_lt_one {a : ℝ} (ha : 0 ≤ a) (b H : ℝ) {γ lamL lamV r : ℝ} {n : ℕ}
    (hn : 1 ≤ n) (hr : 0 ≤ r) (hγ0 : 0 < γ) (hγπ : γ < Real.pi)
    (hlamL : 0 ≤ lamL) (hlamV : 0 ≤ lamV) :
    nthNearestVehicleCDF a b H γ lamL lamV n r < 1 :=
  (antitone_nthNearestVehicleCDF ha b H hr hγ0 hγπ hlamL hlamV hn).trans_lt
    (by simp [nearestVehicleCDF_lt_one])

/-- Tail-sum identity $F_{R_n}(r_{\mathrm{s}}) = \sum_{j=0}^\infty p_{j+n}(r_{\mathrm{s}})$. -/
theorem nthNearestVehicleCDF_eq_tsum_tail {a : ℝ} (ha : 0 ≤ a) (b H : ℝ) {γ lamL lamV rs : ℝ}
    (hrs : 0 ≤ rs) (hγ0 : 0 < γ) (hγπ : γ < Real.pi) (hlamL : 0 ≤ lamL) (hlamV : 0 ≤ lamV)
    (n : ℕ) :
    nthNearestVehicleCDF a b H γ lamL lamV n rs =
      ∑' j : ℕ, sectorLoadPMF a b H γ lamL lamV (j + n) rs := by
  have htail := (hasSum_nat_add_iff' n).mpr
    (hasSum_sectorLoadPMF ha b H hrs hγ0 hγπ hlamL hlamV)
  rw [nthNearestVehicleCDF_def, ← htail.tsum_eq]

/-- Strict positivity $F_{R_n}(r_{\mathrm{s}}) > 0$ for strictly positive sensing radius and
intensities. -/
theorem nthNearestVehicleCDF_pos {a : ℝ} (ha : 0 ≤ a) (b H : ℝ) {γ lamL lamV rs : ℝ}
    (hrs : 0 < rs) (hγ0 : 0 < γ) (hγπ : γ < Real.pi) (hlamL : 0 < lamL) (hlamV : 0 < lamV)
    (n : ℕ) :
    0 < nthNearestVehicleCDF a b H γ lamL lamV n rs := by
  rw [nthNearestVehicleCDF_eq_tsum_tail ha b H hrs.le hγ0 hγπ hlamL.le hlamV.le n]
  refine Summable.tsum_pos ((summable_nat_add_iff n).mpr
    (hasSum_sectorLoadPMF ha b H hrs.le hγ0 hγπ hlamL.le hlamV.le).summable)
    (fun j ↦ sectorLoadPMF_nonneg ha b H hrs.le hγ0 hγπ hlamL.le hlamV.le (j + n)) 0 ?_
  simpa using sectorLoadPMF_pos ha b H hrs hγ0 hγπ hlamL hlamV n

/-- Strict positivity $F_{R_1}(r_{\mathrm{s}}) > 0$ for strictly positive sensing radius and
intensities. -/
theorem nearestVehicleCDF_pos {a : ℝ} (ha : 0 ≤ a) (b H : ℝ) {γ lamL lamV rs : ℝ}
    (hrs : 0 < rs) (hγ0 : 0 < γ) (hγπ : γ < Real.pi) (hlamL : 0 < lamL) (hlamV : 0 < lamV) :
    0 < nearestVehicleCDF a b H γ lamL lamV rs := by
  simpa using nthNearestVehicleCDF_pos ha b H hrs hγ0 hγπ hlamL hlamV 1

/-! ### Scaling substitutions and unconditional $C^1$ regularity on $[0, \infty)$ -/

private def losProbSmooth (a b z H : ℝ) : ℝ :=
  1 / (1 + a * Real.exp (-b * (90 - (180 / Real.pi) * Real.arctan (z / H) - a)))

private lemma losProb_eq_losProbSmooth {a b z H : ℝ} (hH : 0 < H) :
    losProb a b z H = losProbSmooth a b z H := by
  have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
  have hdeg : (180 / Real.pi) * (Real.pi / 2 - Real.arctan (z / H)) =
      90 - (180 / Real.pi) * Real.arctan (z / H) := by
    field_simp [hpi]; ring
  rw [losProb_def, elevationAngle_eq_of_pos hH, losProbSmooth, hdeg]

private lemma contDiff_losProbSmooth {a : ℝ} (ha : 0 ≤ a) (b H : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (fun z ↦ losProbSmooth a b z H) := by
  unfold losProbSmooth
  have harc : ContDiff ℝ (⊤ : ℕ∞) (fun z : ℝ ↦ Real.arctan (z / H)) :=
    Real.contDiff_arctan.comp (contDiff_id.div_const H)
  have hden : ContDiff ℝ (⊤ : ℕ∞)
      (fun z : ℝ ↦ 1 + a * Real.exp (-b * (90 - (180 / Real.pi) * Real.arctan (z / H) - a))) :=
    contDiff_const.add (contDiff_const.mul (Real.contDiff_exp.comp
      (contDiff_const.mul ((contDiff_const.sub (contDiff_const.mul harc)).sub contDiff_const))))
  exact contDiff_const.div hden fun z ↦ by
    linarith [mul_nonneg ha (Real.exp_nonneg (-b * (90 - (180 / Real.pi) *
      Real.arctan (z / H) - a)))]

private lemma abs_losProbSmooth_le_one {a : ℝ} (ha : 0 ≤ a) (b z H : ℝ) :
    |losProbSmooth a b z H| ≤ 1 := by
  have hnn : 0 ≤ a * Real.exp (-b * (90 - (180 / Real.pi) * Real.arctan (z / H) - a)) :=
    mul_nonneg ha (Real.exp_nonneg _)
  have hpos : 0 < losProbSmooth a b z H := by unfold losProbSmooth; positivity
  have hle : losProbSmooth a b z H ≤ 1 := by
    unfold losProbSmooth; rw [div_le_iff₀ (by linarith)]; linarith
  exact abs_le.mpr ⟨by linarith, hle⟩

private lemma measurable_parametric_setIntegral_Ioc {u v : ℝ → ℝ} (hu : Measurable u)
    (hv : Measurable v) {f : ℝ × ℝ → ℝ} (hf : Measurable f) :
    Measurable fun ρ : ℝ ↦ ∫ x in Ioc (u ρ) (v ρ), f (ρ, x) := by
  have hind (ρ : ℝ) : (∫ x in Ioc (u ρ) (v ρ), f (ρ, x)) =
      ∫ x : ℝ, if u ρ < x ∧ x ≤ v ρ then f (ρ, x) else 0 := by
    rw [← integral_indicator measurableSet_Ioc]
    exact integral_congr_ae (Filter.Eventually.of_forall fun x ↦ by simp [indicator, mem_Ioc])
  simp_rw [hind]
  have hS : MeasurableSet {p : ℝ × ℝ | u p.1 < p.2 ∧ p.2 ≤ v p.1} :=
    (measurableSet_lt (hu.comp measurable_fst) measurable_snd).inter
      (measurableSet_le measurable_snd (hv.comp measurable_fst))
  exact (Measurable.ite hS hf measurable_const).stronglyMeasurable.integral_prod_right.measurable

private lemma measurable_parametric_intervalIntegral' {u v : ℝ → ℝ} (hu : Measurable u)
    (hv : Measurable v) {f : ℝ × ℝ → ℝ} (hf : Measurable f) :
    Measurable fun ρ : ℝ ↦ ∫ x in u ρ..v ρ, f (ρ, x) :=
  (measurable_parametric_setIntegral_Ioc hu hv hf).sub
    (measurable_parametric_setIntegral_Ioc hv hu hf)

private lemma hasDerivAt_and_continuous_intervalIntegral {α β : ℝ} (hαβ : α ≤ β)
    {K K' : ℝ → ℝ → ℝ} (hK_meas : ∀ r, Measurable (K r))
    (hK_bnd : ∀ r, ∃ C, ∀ t ∈ Icc α β, |K r t| ≤ C) (hK'_meas : ∀ r, Measurable (K' r))
    (hK'_cont : ∀ t ∈ Icc α β, Continuous fun r ↦ K' r t)
    (hK'_loc : ∀ r₀, ∃ B, ∀ r ∈ Metric.ball r₀ 1, ∀ t ∈ Icc α β, |K' r t| ≤ B)
    (hderiv : ∀ r, ∀ t ∈ Icc α β, HasDerivAt (fun r ↦ K r t) (K' r t) r) :
    (∀ r, HasDerivAt (fun r ↦ ∫ t in α..β, K r t) (∫ t in α..β, K' r t) r) ∧
      Continuous (fun r ↦ ∫ t in α..β, K' r t) := by
  let μ : Measure ℝ := volume.restrict (Ioc α β)
  have : IsFiniteMeasure μ :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioc]; exact ENNReal.ofReal_lt_top⟩
  simp_rw [fun f : ℝ → ℝ ↦ intervalIntegral.integral_of_le (μ := volume) (f := f) hαβ]
  refine ⟨fun r₀ ↦ ?_, continuous_iff_continuousAt.mpr fun r₀ ↦ ?_⟩
  · obtain ⟨C₀, hC₀⟩ := hK_bnd r₀
    obtain ⟨B, hB⟩ := hK'_loc r₀
    have hint₀ : Integrable (K r₀) μ := (integrable_const C₀).mono'
      (hK_meas r₀).aestronglyMeasurable (ae_restrict_of_forall_mem measurableSet_Ioc fun t ht ↦ by
        simpa only [Real.norm_eq_abs] using hC₀ t (Ioc_subset_Icc_self ht))
    exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds r₀ zero_lt_one)
      (Filter.Eventually.of_forall fun r ↦ (hK_meas r).aestronglyMeasurable) hint₀
      (hK'_meas r₀).aestronglyMeasurable
      (ae_restrict_of_forall_mem measurableSet_Ioc fun t ht r hr ↦ by
        simpa only [Real.norm_eq_abs] using hB r hr t (Ioc_subset_Icc_self ht))
      (integrable_const B)
      (ae_restrict_of_forall_mem measurableSet_Ioc fun t ht r _ ↦
        hderiv r t (Ioc_subset_Icc_self ht))).2
  · obtain ⟨B, hB⟩ := hK'_loc r₀
    exact MeasureTheory.continuousAt_of_dominated
      (Filter.Eventually.of_forall fun r ↦ (hK'_meas r).aestronglyMeasurable)
      (Filter.eventually_of_mem (Metric.ball_mem_nhds r₀ zero_lt_one) fun r hr ↦
        ae_restrict_of_forall_mem measurableSet_Ioc fun t ht ↦ by
          simpa only [Real.norm_eq_abs] using hB r hr t (Ioc_subset_Icc_self ht))
      (integrable_const B) (ae_restrict_of_forall_mem measurableSet_Ioc fun t ht ↦
        (hK'_cont t (Ioc_subset_Icc_self ht)).continuousAt)

private def scaledChordIntegral (a b H lamV α β u r : ℝ) : ℝ :=
  r * ∫ v in α..β, lamV * losProbSmooth a b (r * √(v ^ 2 + u ^ 2)) H

private def scaledChordIntegralDeriv (a b H lamV α β u r : ℝ) : ℝ :=
  (∫ v in α..β, lamV * losProbSmooth a b (r * √(v ^ 2 + u ^ 2)) H) +
    r * ∫ v in α..β,
      lamV * deriv (fun z ↦ losProbSmooth a b z H) (r * √(v ^ 2 + u ^ 2)) * √(v ^ 2 + u ^ 2)

private lemma abs_intervalIntegral_le {α β C : ℝ} (hαβ : α ≤ β) {f : ℝ → ℝ}
    (hbnd : ∀ t ∈ Icc α β, |f t| ≤ C) : |∫ t in α..β, f t| ≤ (β - α) * C := by
  have h1 := intervalIntegral.norm_integral_le_of_norm_le_const (a := α) (b := β) (C := C)
    (f := f) fun t ht ↦ by
      rw [uIoc_of_le hαβ] at ht
      simpa only [Real.norm_eq_abs] using hbnd t (Ioc_subset_Icc_self ht)
  simpa only [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hαβ), mul_comm C] using h1

private lemma scaledChordIntegral_regularity {a : ℝ} (ha : 0 ≤ a) (b H lamV : ℝ)
    {L : ℝ} (hL1 : L ≤ 1) {α β : ℝ → ℝ} (hα_meas : Measurable α) (hβ_meas : Measurable β)
    (hαβ : ∀ u ∈ Icc 0 L, α u ≤ β u)
    (hα_le : ∀ u ∈ Icc 0 L, |α u| ≤ 1) (hβ_le : ∀ u ∈ Icc 0 L, |β u| ≤ 1) :
    (∀ r, Measurable fun u ↦ scaledChordIntegral a b H lamV (α u) (β u) u r) ∧
    (∀ r, Measurable fun u ↦ scaledChordIntegralDeriv a b H lamV (α u) (β u) u r) ∧
    (∀ r, ∀ u ∈ Icc 0 L, |scaledChordIntegral a b H lamV (α u) (β u) u r| ≤ 2 * |r| * |lamV|) ∧
    (∀ r₀, ∃ B₁ ≥ 0, ∀ r ∈ Metric.ball r₀ 1, ∀ u ∈ Icc 0 L,
      |scaledChordIntegralDeriv a b H lamV (α u) (β u) u r| ≤ B₁) ∧
    (∀ u ∈ Icc 0 L,
      (∀ r, HasDerivAt (scaledChordIntegral a b H lamV (α u) (β u) u)
        (scaledChordIntegralDeriv a b H lamV (α u) (β u) u r) r) ∧
      Continuous (scaledChordIntegralDeriv a b H lamV (α u) (β u) u)) := by
  let pSm : ℝ → ℝ := fun z ↦ losProbSmooth a b z H
  have hp_cd : ContDiff ℝ (⊤ : ℕ∞) pSm := contDiff_losProbSmooth ha b H
  have hp_cont : Continuous pSm := hp_cd.continuous
  have hp'_cont : Continuous (deriv pSm) := hp_cd.continuous_deriv (by simp)
  have hp_deriv (z : ℝ) : HasDerivAt pSm (deriv pSm z) z :=
    (hp_cd.differentiable (by simp) z).hasDerivAt
  have hrad_meas : Measurable fun p : ℝ × ℝ ↦ √(p.2 ^ 2 + p.1 ^ 2) :=
    ((measurable_snd.pow_const 2).add (measurable_fst.pow_const 2)).sqrt
  have hC_meas (r : ℝ) : Measurable fun u ↦ scaledChordIntegral a b H lamV (α u) (β u) u r :=
    measurable_const.mul (measurable_parametric_intervalIntegral' hα_meas hβ_meas
      (measurable_const.mul (hp_cont.measurable.comp (measurable_const.mul hrad_meas))))
  have hC'_meas (r : ℝ) :
      Measurable fun u ↦ scaledChordIntegralDeriv a b H lamV (α u) (β u) u r :=
    (measurable_parametric_intervalIntegral' hα_meas hβ_meas
      (measurable_const.mul (hp_cont.measurable.comp (measurable_const.mul hrad_meas)))).add
      (measurable_const.mul (measurable_parametric_intervalIntegral' hα_meas hβ_meas
        ((measurable_const.mul (hp'_cont.measurable.comp
          (measurable_const.mul hrad_meas))).mul hrad_meas)))
  have hrad2 (u : ℝ) (hu : u ∈ Icc 0 L) (v : ℝ) (hv : v ∈ Icc (α u) (β u)) :
      √(v ^ 2 + u ^ 2) ≤ 2 := by
    have hv1 : |v| ≤ 1 := abs_le.mpr ⟨(abs_le.mp (hα_le u hu)).1.trans hv.1,
      hv.2.trans (abs_le.mp (hβ_le u hu)).2⟩
    have hu1 : |u| ≤ 1 := abs_le.mpr ⟨by linarith [hu.1], hu.2.trans hL1⟩
    calc √(v ^ 2 + u ^ 2) ≤ √(2 ^ 2) := Real.sqrt_le_sqrt (by
          nlinarith [(abs_le.mp hv1).1, (abs_le.mp hv1).2, (abs_le.mp hu1).1, (abs_le.mp hu1).2])
      _ = 2 := Real.sqrt_sq zero_le_two
  have hlen2 (u : ℝ) (hu : u ∈ Icc 0 L) : β u - α u ≤ 2 := by
    linarith [(abs_le.mp (hα_le u hu)).1, (abs_le.mp (hβ_le u hu)).2]
  have hball (r r₀ : ℝ) (hr : r ∈ Metric.ball r₀ 1) : |r| ≤ |r₀| + 1 := by
    rw [Metric.mem_ball, Real.dist_eq] at hr; linarith [abs_sub_abs_le_abs_sub r r₀]
  have hJ'_loc (r₀ : ℝ) : ∃ M₀ ≥ 0, ∀ r ∈ Metric.ball r₀ 1, ∀ u ∈ Icc 0 L,
      ∀ v ∈ Icc (α u) (β u),
        |lamV * deriv pSm (r * √(v ^ 2 + u ^ 2)) * √(v ^ 2 + u ^ 2)| ≤ 2 * |lamV| * M₀ := by
    let R₀ : ℝ := 2 * (|r₀| + 1)
    obtain ⟨Mp, hMp⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (s := Icc (-R₀) R₀) hp'_cont.continuousOn
    refine ⟨max Mp 0, le_max_right _ _, fun r hr u hu v hv ↦ ?_⟩
    have hz : r * √(v ^ 2 + u ^ 2) ∈ Icc (-R₀) R₀ := by
      rw [mem_Icc, ← abs_le, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
      dsimp [R₀]; nlinarith [hball r r₀ hr, hrad2 u hu v hv, abs_nonneg r,
        Real.sqrt_nonneg (v ^ 2 + u ^ 2)]
    have hd : |deriv pSm (r * √(v ^ 2 + u ^ 2))| ≤ max Mp 0 :=
      (Real.norm_eq_abs _ ▸ hMp _ hz).trans (le_max_left _ _)
    rw [abs_mul, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
    calc |lamV| * |deriv pSm (r * √(v ^ 2 + u ^ 2))| * √(v ^ 2 + u ^ 2)
        ≤ |lamV| * max Mp 0 * 2 := mul_le_mul (mul_le_mul_of_nonneg_left hd (abs_nonneg _))
          (hrad2 u hu v hv) (Real.sqrt_nonneg _) (by positivity)
      _ = 2 * |lamV| * max Mp 0 := by ring
  have hC_bnd (r : ℝ) (u : ℝ) (hu : u ∈ Icc 0 L) :
      |scaledChordIntegral a b H lamV (α u) (β u) u r| ≤ 2 * |r| * |lamV| := by
    rw [scaledChordIntegral, abs_mul, mul_comm 2 |r|, mul_assoc]
    have hi := (abs_intervalIntegral_le (hαβ u hu) (C := |lamV|)
      (f := fun v ↦ lamV * losProbSmooth a b (r * √(v ^ 2 + u ^ 2)) H) fun v _ ↦ by
        rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _)
          (abs_losProbSmooth_le_one ha b _ H)).trans
      (mul_le_mul_of_nonneg_right (hlen2 u hu) (abs_nonneg _))
    exact mul_le_mul_of_nonneg_left hi (abs_nonneg _)
  have hC'_loc (r₀ : ℝ) : ∃ B₁ ≥ 0, ∀ r ∈ Metric.ball r₀ 1, ∀ u ∈ Icc 0 L,
      |scaledChordIntegralDeriv a b H lamV (α u) (β u) u r| ≤ B₁ := by
    obtain ⟨M₀, hM₀_nn, hM₀⟩ := hJ'_loc r₀
    refine ⟨2 * |lamV| + (|r₀| + 1) * (4 * |lamV| * M₀), by positivity, fun r hr u hu ↦ ?_⟩
    have hi1 : |∫ v in α u..β u, lamV * pSm (r * √(v ^ 2 + u ^ 2))| ≤ 2 * |lamV| :=
      (abs_intervalIntegral_le (hαβ u hu) (C := |lamV|)
        (f := fun v ↦ lamV * pSm (r * √(v ^ 2 + u ^ 2))) fun v _ ↦ by
          rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _)
            (abs_losProbSmooth_le_one ha b _ H)).trans
        (by nlinarith [hlen2 u hu, abs_nonneg lamV])
    have hi2 : |∫ v in α u..β u,
        lamV * deriv pSm (r * √(v ^ 2 + u ^ 2)) * √(v ^ 2 + u ^ 2)| ≤ 4 * |lamV| * M₀ := by
      simpa [← mul_assoc, show (2 : ℝ) * 2 = 4 by norm_num] using
        (abs_intervalIntegral_le (hαβ u hu) (C := 2 * |lamV| * M₀)
          (fun v hv ↦ hM₀ r hr u hu v hv)).trans
          (mul_le_mul_of_nonneg_right (hlen2 u hu) (by positivity))
    rw [scaledChordIntegralDeriv]
    exact (abs_add_le _ _).trans (add_le_add hi1 (by
      rw [abs_mul]; exact mul_le_mul (hball r r₀ hr) hi2 (abs_nonneg _) (by positivity)))
  refine ⟨hC_meas, hC'_meas, hC_bnd, hC'_loc, fun u hu ↦ ?_⟩
  let J : ℝ → ℝ → ℝ := fun r v ↦ lamV * pSm (r * √(v ^ 2 + u ^ 2))
  let J' : ℝ → ℝ → ℝ := fun r v ↦ lamV * deriv pSm (r * √(v ^ 2 + u ^ 2)) * √(v ^ 2 + u ^ 2)
  have hJ := hasDerivAt_and_continuous_intervalIntegral (hαβ u hu) (K := J) (K' := J')
    (fun r ↦ by dsimp [J]; fun_prop)
    (fun r ↦ ⟨|lamV|, fun v _ ↦ by
      dsimp [J]; rw [abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg _) (abs_losProbSmooth_le_one ha b _ H)⟩)
    (fun r ↦ by dsimp [J']; fun_prop) (fun v _ ↦ by dsimp [J']; fun_prop)
    (fun r₀ ↦ let ⟨M₀, _, hM₀⟩ := hJ'_loc r₀
      ⟨2 * |lamV| * M₀, fun r hr v hv ↦ hM₀ r hr u hu v hv⟩)
    (fun r v _ ↦ by
      have h1 : HasDerivAt (fun r : ℝ ↦ r * √(v ^ 2 + u ^ 2)) (√(v ^ 2 + u ^ 2)) r := by
        simpa using (hasDerivAt_id r).mul_const (√(v ^ 2 + u ^ 2))
      simpa [J, J', mul_assoc] using ((hp_deriv _).comp r h1).const_mul lamV)
  refine ⟨fun r ↦ ?_,
    (Differentiable.continuous fun r ↦ (hJ.1 r).differentiableAt).add (continuous_id.mul hJ.2)⟩
  have hm := (hasDerivAt_id' r).mul (hJ.1 r)
  rw [one_mul] at hm
  exact hm

private lemma contDiff_one_scaledOuterIntegral {a : ℝ} (ha : 0 ≤ a) (b H lamV : ℝ)
    {L : ℝ} (hL0 : 0 ≤ L) (hL1 : L ≤ 1) {α β : ℝ → ℝ}
    (hα_meas : Measurable α) (hβ_meas : Measurable β) (hαβ : ∀ u ∈ Icc 0 L, α u ≤ β u)
    (hα_le : ∀ u ∈ Icc 0 L, |α u| ≤ 1) (hβ_le : ∀ u ∈ Icc 0 L, |β u| ≤ 1)
    {G : ℝ → ℝ} (hG : ContDiff ℝ (⊤ : ℕ∞) G) :
    ContDiff ℝ 1
      (fun r ↦ r * ∫ u in (0 : ℝ)..L, G (scaledChordIntegral a b H lamV (α u) (β u) u r)) := by
  obtain ⟨hC_meas, hC'_meas, hC_bnd, hC'_loc, hC_in⟩ :=
    scaledChordIntegral_regularity ha b H lamV hL1 hα_meas hβ_meas hαβ hα_le hβ_le
  have hG_cont : Continuous G := hG.continuous
  have hG'_cont : Continuous (deriv G) := hG.continuous_deriv (by simp)
  have hG_deriv (x : ℝ) : HasDerivAt G (deriv G x) x := (hG.differentiable (by simp) x).hasDerivAt
  let Cfn : ℝ → ℝ → ℝ := fun u r ↦ scaledChordIntegral a b H lamV (α u) (β u) u r
  let Cfn' : ℝ → ℝ → ℝ := fun u r ↦ scaledChordIntegralDeriv a b H lamV (α u) (β u) u r
  let K : ℝ → ℝ → ℝ := fun r u ↦ G (Cfn u r)
  let K' : ℝ → ℝ → ℝ := fun r u ↦ deriv G (Cfn u r) * Cfn' u r
  have houter := hasDerivAt_and_continuous_intervalIntegral hL0 (K := K) (K' := K')
    (fun r ↦ hG_cont.measurable.comp (hC_meas r))
    (fun r ↦ by
      obtain ⟨MG, hMG⟩ := isCompact_Icc.exists_bound_of_continuousOn
        (s := Icc (-(2 * |r| * |lamV|)) (2 * |r| * |lamV|)) hG_cont.continuousOn
      exact ⟨MG, fun u hu ↦ by
        simpa only [Real.norm_eq_abs] using hMG _ (abs_le.mp (hC_bnd r u hu))⟩)
    (fun r ↦ (hG'_cont.measurable.comp (hC_meas r)).mul (hC'_meas r))
    (fun u hu ↦ (hG'_cont.comp
      (Differentiable.continuous fun r ↦ ((hC_in u hu).1 r).differentiableAt)).mul (hC_in u hu).2)
    (fun r₀ ↦ by
      obtain ⟨B₁, _, hB₁⟩ := hC'_loc r₀
      let R₂ : ℝ := 2 * (|r₀| + 1) * |lamV|
      obtain ⟨MG', hMG'⟩ := isCompact_Icc.exists_bound_of_continuousOn
        (s := Icc (-R₂) R₂) hG'_cont.continuousOn
      refine ⟨max MG' 0 * B₁, fun r hr u hu ↦ ?_⟩
      rw [Metric.mem_ball, Real.dist_eq] at hr
      have hC_mem : Cfn u r ∈ Icc (-R₂) R₂ := abs_le.mp ((hC_bnd r u hu).trans
        (by dsimp [R₂]; nlinarith [abs_sub_abs_le_abs_sub r r₀, abs_nonneg lamV]))
      have hdG : |deriv G (Cfn u r)| ≤ max MG' 0 :=
        (Real.norm_eq_abs _ ▸ hMG' _ hC_mem).trans (le_max_left _ _)
      dsimp [K']; rw [abs_mul]
      exact mul_le_mul hdG (hB₁ r hr u hu) (abs_nonneg _) (le_max_right _ _))
    (fun r u hu ↦ (hG_deriv (Cfn u r)).comp r ((hC_in u hu).1 r))
  let outFn : ℝ → ℝ := fun r ↦ ∫ u in (0 : ℝ)..L, K r u
  let outFn' : ℝ → ℝ := fun r ↦ ∫ u in (0 : ℝ)..L, K' r u
  have hprod (r : ℝ) : HasDerivAt (fun r ↦ r * outFn r) (outFn r + r * outFn' r) r := by
    simpa only [Pi.mul_def, one_mul, outFn, outFn'] using (hasDerivAt_id' r).mul (houter.1 r)
  rw [contDiff_one_iff_deriv]
  refine ⟨fun r ↦ (hprod r).differentiableAt, ?_⟩
  rw [show deriv (fun r ↦ r * outFn r) = fun r ↦ outFn r + r * outFn' r from
    funext fun r ↦ (hprod r).deriv]
  exact (Differentiable.continuous fun r ↦ (houter.1 r).differentiableAt).add
    (continuous_id.mul houter.2)

private def smoothSectorProfile (a b H γ lamL lamV : ℝ) (G : ℝ → ℝ) (r : ℝ) : ℝ :=
  lamL *
    (2 * (r * ∫ u in (0 : ℝ)..Real.sin (γ / 2),
        G (scaledChordIntegral a b H lamV
          (|u| * (Real.cos (γ / 2) / Real.sin (γ / 2))) (√(1 - u ^ 2)) u r)) +
      r * ∫ u in (0 : ℝ)..1,
        G (scaledChordIntegral a b H lamV
          (-vertChordHalfLength 1 γ u) (vertChordHalfLength 1 γ u) u r))

private lemma contDiff_one_smoothSectorProfile {a : ℝ} (ha : 0 ≤ a) (b H : ℝ) {γ : ℝ}
    (hγ0 : 0 < γ) (hγπ : γ < Real.pi) (lamL lamV : ℝ) {G : ℝ → ℝ} (hG : ContDiff ℝ (⊤ : ℕ∞) G) :
    ContDiff ℝ 1 (smoothSectorProfile a b H γ lamL lamV G) := by
  have hsin0 : 0 ≤ Real.sin (γ / 2) :=
    (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)).le
  have hcos0 : 0 ≤ Real.cos (γ / 2) := (Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩).le
  have htan0 : 0 ≤ Real.tan (γ / 2) :=
    (Real.tan_pos_of_pos_of_lt_pi_div_two (by linarith) (by linarith)).le
  have hh_le (u : ℝ) (hu : u ∈ Icc 0 (Real.sin (γ / 2))) :
      |u| * (Real.cos (γ / 2) / Real.sin (γ / 2)) ≤ √(1 - u ^ 2) := by
    have hlen := horizChordLength_nonneg zero_le_one hγ0 hγπ (ρ := u)
      (by rw [one_mul, abs_of_nonneg hu.1]; exact hu.2)
    rwa [horizChordLength_def, one_pow, sub_nonneg] at hlen
  have hsq1 (u : ℝ) : √(1 - u ^ 2) ≤ 1 :=
    (Real.sqrt_le_sqrt (by linarith [sq_nonneg u])).trans_eq (Real.sqrt_sq zero_le_one)
  have hh_cd := contDiff_one_scaledOuterIntegral ha b H lamV hsin0 (Real.sin_le_one _)
    (α := fun u ↦ |u| * (Real.cos (γ / 2) / Real.sin (γ / 2))) (β := fun u ↦ √(1 - u ^ 2))
    (continuous_abs.measurable.mul measurable_const)
    ((measurable_const.sub (measurable_id.pow_const 2)).sqrt) hh_le
    (fun u hu ↦ abs_le.mpr
      ⟨by linarith [mul_nonneg (abs_nonneg u) (div_nonneg hcos0 hsin0)],
        (hh_le u hu).trans (hsq1 u)⟩)
    (fun u _ ↦ abs_le.mpr ⟨by linarith [Real.sqrt_nonneg (1 - u ^ 2)], hsq1 u⟩) hG
  have hv_nn (u : ℝ) (hu : u ∈ Icc (0 : ℝ) 1) : 0 ≤ vertChordHalfLength 1 γ u := by
    rw [vertChordHalfLength_def]; exact le_min (Real.sqrt_nonneg _) (mul_nonneg hu.1 htan0)
  have hv_le1 (u : ℝ) : vertChordHalfLength 1 γ u ≤ 1 := by
    rw [vertChordHalfLength_def, one_pow]; exact (min_le_left _ _).trans (hsq1 u)
  have hv_meas : Measurable (vertChordHalfLength 1 γ) := by
    change Measurable fun u ↦ vertChordHalfLength 1 γ u
    simp only [vertChordHalfLength_def]
    exact (measurable_const.sub (measurable_id.pow_const 2)).sqrt.min
      (measurable_id.mul measurable_const)
  have hv_cd := contDiff_one_scaledOuterIntegral ha b H lamV zero_le_one le_rfl
    (α := fun u ↦ -vertChordHalfLength 1 γ u) (β := fun u ↦ vertChordHalfLength 1 γ u)
    hv_meas.neg hv_meas (fun u hu ↦ by linarith [hv_nn u hu])
    (fun u hu ↦ by rw [abs_neg, abs_of_nonneg (hv_nn u hu)]; exact hv_le1 u)
    (fun u hu ↦ by rw [abs_of_nonneg (hv_nn u hu)]; exact hv_le1 u) hG
  exact contDiff_const.mul ((contDiff_const.mul hh_cd).add hv_cd)

private lemma scaled_double_integral_eq (a b : ℝ) {H r L : ℝ} (hH : 0 < H) (hr : 0 < r)
    (hL : 0 ≤ L) (lamV : ℝ) (G C_orig α β : ℝ → ℝ)
    (hC : ∀ u : ℝ, 0 < u → C_orig (r * u) =
      ∫ x in (r * α u)..(r * β u), lamV * losProb a b (√(x ^ 2 + (r * u) ^ 2)) H) :
    (∫ ρ in (0 : ℝ)..(r * L), G (C_orig ρ)) =
      r * ∫ u in (0 : ℝ)..L, G (scaledChordIntegral a b H lamV (α u) (β u) u r) := by
  have hc_out := intervalIntegral.integral_comp_mul_left (a := 0) (b := L) (c := r)
    (fun ρ ↦ G (C_orig ρ)) hr.ne'
  rw [mul_zero, smul_eq_mul] at hc_out
  have hm_out : (∫ ρ in (0 : ℝ)..(r * L), G (C_orig ρ)) =
      r * ∫ u in (0 : ℝ)..L, G (C_orig (r * u)) := by
    rw [hc_out, mul_inv_cancel_left₀ hr.ne']
  rw [hm_out, intervalIntegral.integral_of_le hL, intervalIntegral.integral_of_le hL]
  refine congrArg (r * ·) (setIntegral_congr_fun measurableSet_Ioc fun u hu ↦ congrArg G ?_)
  have hc_in := intervalIntegral.integral_comp_mul_left (a := α u) (b := β u) (c := r)
    (fun x ↦ lamV * losProb a b (√(x ^ 2 + (r * u) ^ 2)) H) hr.ne'
  rw [smul_eq_mul] at hc_in
  rw [hC u hu.1, show (∫ x in (r * α u)..(r * β u),
        lamV * losProb a b (√(x ^ 2 + (r * u) ^ 2)) H) =
      r * ∫ v in α u..β u, lamV * losProb a b (√((r * v) ^ 2 + (r * u) ^ 2)) H by
        rw [hc_in, mul_inv_cancel_left₀ hr.ne'], scaledChordIntegral]
  refine congrArg (r * ·) (intervalIntegral.integral_congr fun v _ ↦ congrArg (lamV * ·) ?_)
  have hrad : √((r * v) ^ 2 + (r * u) ^ 2) = r * √(v ^ 2 + u ^ 2) := by
    rw [show (r * v) ^ 2 + (r * u) ^ 2 = r ^ 2 * (v ^ 2 + u ^ 2) by ring,
      Real.sqrt_mul (sq_nonneg r), Real.sqrt_sq hr.le]
  have hu_pos : 0 < u := hu.1
  rw [hrad, losProb_eq_losProbSmooth hH]

private lemma smoothSectorProfile_eq_of_nonneg (a b : ℝ) {H γ : ℝ} (hH : 0 < H)
    (hγ0 : 0 < γ) (hγπ : γ < Real.pi) (lamL lamV : ℝ) (G : ℝ → ℝ) {r : ℝ} (hr : 0 ≤ r) :
    lamL * (2 * (∫ ρ in (0 : ℝ)..(r * Real.sin (γ / 2)),
          G (horizChordIntensity a b H r γ lamV ρ)) +
        ∫ ρ in (0 : ℝ)..r, G (vertChordIntensity a b H r γ lamV ρ)) =
      smoothSectorProfile a b H γ lamL lamV G r := by
  rcases hr.eq_or_lt with rfl | hr_pos
  · simp [smoothSectorProfile]
  · have hsin0 : 0 ≤ Real.sin (γ / 2) :=
      (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)).le
    have hsqrt_ru (u : ℝ) : √(r ^ 2 - (r * u) ^ 2) = r * √(1 - u ^ 2) := by
      rw [show r ^ 2 - (r * u) ^ 2 = r ^ 2 * (1 - u ^ 2) by ring,
        Real.sqrt_mul (sq_nonneg r), Real.sqrt_sq hr_pos.le]
    have hh := scaled_double_integral_eq a b hH hr_pos hsin0 lamV G
      (horizChordIntensity a b H r γ lamV)
      (fun u ↦ |u| * (Real.cos (γ / 2) / Real.sin (γ / 2))) (fun u ↦ √(1 - u ^ 2)) fun u _ ↦ by
        rw [horizChordIntensity_def, abs_mul, abs_of_pos hr_pos, mul_assoc, hsqrt_ru]
    have hv := scaled_double_integral_eq a b hH hr_pos zero_le_one lamV G
      (vertChordIntensity a b H r γ lamV)
      (fun u ↦ -vertChordHalfLength 1 γ u) (vertChordHalfLength 1 γ) fun u _ ↦ by
        have hhalf : vertChordHalfLength r γ (r * u) = r * vertChordHalfLength 1 γ u := by
          rw [vertChordHalfLength_def, vertChordHalfLength_def, one_pow, hsqrt_ru, mul_assoc,
            ← mul_min_of_nonneg _ _ hr_pos.le]
        rw [vertChordIntensity_def, hhalf, mul_neg]
        exact intervalIntegral.integral_congr fun y _ ↦ by rw [add_comm ((r * u) ^ 2)]
    rw [mul_one] at hv
    rw [hh, hv, smoothSectorProfile]

private def smoothZeroCumulant (a b H γ lamL lamV : ℝ) : ℝ → ℝ :=
  smoothSectorProfile a b H γ lamL lamV (fun x ↦ Real.exp (-x) - 1)

private def smoothTaylorCoeff (a b H γ lamL lamV : ℝ) (m : ℕ) (r : ℝ) : ℝ :=
  if m = 0 then smoothZeroCumulant a b H γ lamL lamV r
  else smoothSectorProfile a b H γ lamL lamV (fun x ↦ x ^ m * Real.exp (-x)) r / (m ! : ℝ)

private def smoothLoadPMF (a b H γ lamL lamV : ℝ) (k : ℕ) (r : ℝ) : ℝ :=
  Real.exp (smoothZeroCumulant a b H γ lamL lamV r) *
    ∑ n ∈ partitionTuples k,
      ∏ i : Fin k, smoothTaylorCoeff a b H γ lamL lamV (i.1 + 1) r ^ n i / ((n i)! : ℝ)

private def smoothNthNearestCDF (a b H γ lamL lamV : ℝ) (n : ℕ) (r : ℝ) : ℝ :=
  1 - ∑ k ∈ Finset.range n, smoothLoadPMF a b H γ lamL lamV k r

private lemma contDiff_one_smoothZeroCumulant {a : ℝ} (ha : 0 ≤ a) (b H : ℝ) {γ : ℝ}
    (hγ0 : 0 < γ) (hγπ : γ < Real.pi) (lamL lamV : ℝ) :
    ContDiff ℝ 1 (smoothZeroCumulant a b H γ lamL lamV) :=
  contDiff_one_smoothSectorProfile ha b H hγ0 hγπ lamL lamV (by fun_prop)

private lemma contDiff_one_smoothLoadPMF {a : ℝ} (ha : 0 ≤ a) (b H : ℝ) {γ : ℝ}
    (hγ0 : 0 < γ) (hγπ : γ < Real.pi) (lamL lamV : ℝ) (k : ℕ) :
    ContDiff ℝ 1 (smoothLoadPMF a b H γ lamL lamV k) := by
  have hz := contDiff_one_smoothZeroCumulant ha b H hγ0 hγπ lamL lamV
  have ht (i : Fin k) : ContDiff ℝ 1 (smoothTaylorCoeff a b H γ lamL lamV (i.1 + 1)) := by
    have hcd := contDiff_one_smoothSectorProfile ha b H hγ0 hγπ lamL lamV
      (G := fun x ↦ x ^ (i.1 + 1) * Real.exp (-x)) (by fun_prop)
    have heq : smoothTaylorCoeff a b H γ lamL lamV (i.1 + 1) = fun r ↦
        smoothSectorProfile a b H γ lamL lamV (fun x ↦ x ^ (i.1 + 1) * Real.exp (-x)) r /
          ((i.1 + 1)! : ℝ) := funext fun r ↦ by simp [smoothTaylorCoeff]
    rw [heq]
    exact hcd.div_const _
  unfold smoothLoadPMF
  fun_prop

private lemma contDiff_one_smoothNthNearestCDF {a : ℝ} (ha : 0 ≤ a) (b H : ℝ) {γ : ℝ}
    (hγ0 : 0 < γ) (hγπ : γ < Real.pi) (lamL lamV : ℝ) (n : ℕ) :
    ContDiff ℝ 1 (smoothNthNearestCDF a b H γ lamL lamV n) :=
  contDiff_const.sub (ContDiff.sum fun k _ ↦
    contDiff_one_smoothLoadPMF ha b H hγ0 hγπ lamL lamV k)

private lemma sectorZeroCumulant_eq_smooth {a b H γ lamL lamV r : ℝ} (hH : 0 < H)
    (hγ0 : 0 < γ) (hγπ : γ < Real.pi) (hr : 0 ≤ r) :
    sectorZeroCumulant a b H γ lamL lamV r = smoothZeroCumulant a b H γ lamL lamV r := by
  rw [sectorZeroCumulant_eq_integral]
  exact smoothSectorProfile_eq_of_nonneg a b hH hγ0 hγπ lamL lamV (fun x ↦ Real.exp (-x) - 1) hr

private lemma sectorLoadPMF_eq_smooth {a b H γ lamL lamV : ℝ} (hH : 0 < H)
    (hγ0 : 0 < γ) (hγπ : γ < Real.pi) (k : ℕ) {r : ℝ} (hr : 0 ≤ r) :
    sectorLoadPMF a b H γ lamL lamV k r = smoothLoadPMF a b H γ lamL lamV k r := by
  rw [sectorLoadPMF_def, smoothLoadPMF, sectorZeroCumulant_eq_smooth hH hγ0 hγπ hr]
  refine congrArg (_ * ·) (Finset.sum_congr rfl fun n _ ↦ Finset.prod_congr rfl fun i _ ↦ ?_)
  simp only [sectorTaylorCoeff_succ, smoothTaylorCoeff, Nat.add_eq_zero_iff, one_ne_zero,
    and_false, ↓reduceIte, sectorDerivZero_def]
  rw [smoothSectorProfile_eq_of_nonneg a b hH hγ0 hγπ lamL lamV
    (fun x ↦ x ^ (i.1 + 1) * Real.exp (-x)) hr]

private lemma nthNearestVehicleCDF_eq_smooth {a b H γ lamL lamV : ℝ} (hH : 0 < H)
    (hγ0 : 0 < γ) (hγπ : γ < Real.pi) (n : ℕ) {r : ℝ} (hr : 0 ≤ r) :
    nthNearestVehicleCDF a b H γ lamL lamV n r = smoothNthNearestCDF a b H γ lamL lamV n r :=
  congrArg (1 - ·) (Finset.sum_congr rfl fun k _ ↦ sectorLoadPMF_eq_smooth hH hγ0 hγπ k hr)

/-! ### Unconditional smoothness, PDF nonnegativity, FTC, and pushforward density -/

/-- Continuity of `sectorZeroCumulant` on $[0, \infty)$. -/
theorem continuousOn_sectorZeroCumulant {a : ℝ} (ha : 0 ≤ a) (b : ℝ) {H γ : ℝ} (hH : 0 < H)
    (hγ0 : 0 < γ) (hγπ : γ < Real.pi) (lamL lamV : ℝ) :
    ContinuousOn (sectorZeroCumulant a b H γ lamL lamV) (Ici 0) :=
  (contDiff_one_smoothZeroCumulant ha b H hγ0 hγπ lamL lamV).continuous.continuousOn.congr
    fun _ hr ↦ sectorZeroCumulant_eq_smooth hH hγ0 hγπ hr

/-- Unconditional differentiability of `sectorZeroCumulant` at every $r > 0$. -/
theorem differentiableAt_sectorZeroCumulant {a : ℝ} (ha : 0 ≤ a) (b : ℝ) {H γ r : ℝ}
    (hH : 0 < H) (hγ0 : 0 < γ) (hγπ : γ < Real.pi) (lamL lamV : ℝ) (hr : 0 < r) :
    DifferentiableAt ℝ (sectorZeroCumulant a b H γ lamL lamV) r :=
  ((contDiff_one_smoothZeroCumulant ha b H hγ0 hγπ lamL lamV).differentiable
    one_ne_zero r).congr_of_eventuallyEq
    (Filter.eventually_of_mem (Ioi_mem_nhds hr) fun _ hx ↦
      sectorZeroCumulant_eq_smooth hH hγ0 hγπ hx.le)

/-- Continuity of `sectorLoadPMF` on $[0, \infty)$ for every load $k \in \mathbb{N}$. -/
theorem continuousOn_sectorLoadPMF {a : ℝ} (ha : 0 ≤ a) (b : ℝ) {H γ : ℝ} (hH : 0 < H)
    (hγ0 : 0 < γ) (hγπ : γ < Real.pi) (lamL lamV : ℝ) (k : ℕ) :
    ContinuousOn (sectorLoadPMF a b H γ lamL lamV k) (Ici 0) :=
  (contDiff_one_smoothLoadPMF ha b H hγ0 hγπ lamL lamV k).continuous.continuousOn.congr
    fun _ hr ↦ sectorLoadPMF_eq_smooth hH hγ0 hγπ k hr

/-- Unconditional differentiability of `sectorLoadPMF` at every $r > 0$. -/
theorem differentiableAt_sectorLoadPMF {a : ℝ} (ha : 0 ≤ a) (b : ℝ) {H γ r : ℝ} (hH : 0 < H)
    (hγ0 : 0 < γ) (hγπ : γ < Real.pi) (lamL lamV : ℝ) (k : ℕ) (hr : 0 < r) :
    DifferentiableAt ℝ (sectorLoadPMF a b H γ lamL lamV k) r :=
  ((contDiff_one_smoothLoadPMF ha b H hγ0 hγπ lamL lamV k).differentiable
    one_ne_zero r).congr_of_eventuallyEq
    (Filter.eventually_of_mem (Ioi_mem_nhds hr) fun _ hx ↦
      sectorLoadPMF_eq_smooth hH hγ0 hγπ k hx.le)

/-- Continuity of `nthNearestVehicleCDF` on $[0, \infty)$. -/
theorem continuousOn_nthNearestVehicleCDF {a : ℝ} (ha : 0 ≤ a) (b : ℝ) {H γ : ℝ} (hH : 0 < H)
    (hγ0 : 0 < γ) (hγπ : γ < Real.pi) (lamL lamV : ℝ) (n : ℕ) :
    ContinuousOn (nthNearestVehicleCDF a b H γ lamL lamV n) (Ici 0) :=
  (contDiff_one_smoothNthNearestCDF ha b H hγ0 hγπ lamL lamV n).continuous.continuousOn.congr
    fun _ hr ↦ nthNearestVehicleCDF_eq_smooth hH hγ0 hγπ n hr

/-- Unconditional `HasDerivAt` identity for `nthNearestVehicleCDF` at every $r > 0$. -/
theorem hasDerivAt_nthNearestVehicleCDF {a : ℝ} (ha : 0 ≤ a) (b : ℝ) {H γ r : ℝ} (hH : 0 < H)
    (hγ0 : 0 < γ) (hγπ : γ < Real.pi) (lamL lamV : ℝ) (n : ℕ) (hr : 0 < r) :
    HasDerivAt (nthNearestVehicleCDF a b H γ lamL lamV n)
      (nthNearestVehiclePDF a b H γ lamL lamV n r) r := by
  have hs := HasDerivAt.sum (u := Finset.range n)
    (A := fun k ↦ sectorLoadPMF a b H γ lamL lamV k)
    fun k _ ↦ (differentiableAt_sectorLoadPMF ha b hH hγ0 hγπ lamL lamV k hr).hasDerivAt
  rw [show (∑ k ∈ Finset.range n, sectorLoadPMF a b H γ lamL lamV k) =
    fun x ↦ ∑ k ∈ Finset.range n, sectorLoadPMF a b H γ lamL lamV k x from
      funext fun x ↦ Finset.sum_apply x (Finset.range n) _] at hs
  have hsub := hs.const_sub 1
  rwa [← funext (nthNearestVehicleCDF_def a b H γ lamL lamV n), ← nthNearestVehiclePDF_def]
    at hsub

/-- Unconditional differentiability of `nthNearestVehicleCDF` at every $r > 0$. -/
theorem differentiableAt_nthNearestVehicleCDF {a : ℝ} (ha : 0 ≤ a) (b : ℝ) {H γ r : ℝ}
    (hH : 0 < H) (hγ0 : 0 < γ) (hγπ : γ < Real.pi) (lamL lamV : ℝ) (n : ℕ) (hr : 0 < r) :
    DifferentiableAt ℝ (nthNearestVehicleCDF a b H γ lamL lamV n) r :=
  (hasDerivAt_nthNearestVehicleCDF ha b hH hγ0 hγπ lamL lamV n hr).differentiableAt

/-- Unconditional derivative identity $\frac{\mathrm{d}}{\mathrm{d}r} F_{R_n}(r) = f_{R_n}(r)$
for $r > 0$. -/
theorem deriv_nthNearestVehicleCDF {a : ℝ} (ha : 0 ≤ a) (b : ℝ) {H γ r : ℝ} (hH : 0 < H)
    (hγ0 : 0 < γ) (hγπ : γ < Real.pi) (lamL lamV : ℝ) (n : ℕ) (hr : 0 < r) :
    deriv (nthNearestVehicleCDF a b H γ lamL lamV n) r =
      nthNearestVehiclePDF a b H γ lamL lamV n r :=
  (hasDerivAt_nthNearestVehicleCDF ha b hH hγ0 hγπ lamL lamV n hr).deriv

/-- Unconditional `HasDerivAt` identity for `nearestVehicleCDF` at every $r > 0$. -/
theorem hasDerivAt_nearestVehicleCDF {a : ℝ} (ha : 0 ≤ a) (b : ℝ) {H γ r : ℝ} (hH : 0 < H)
    (hγ0 : 0 < γ) (hγπ : γ < Real.pi) (lamL lamV : ℝ) (hr : 0 < r) :
    HasDerivAt (nearestVehicleCDF a b H γ lamL lamV)
      (nearestVehiclePDF a b H γ lamL lamV r) r := by
  have h1 := hasDerivAt_nthNearestVehicleCDF ha b hH hγ0 hγπ lamL lamV 1 hr
  rwa [funext (nthNearestVehicleCDF_one a b H γ lamL lamV), nthNearestVehiclePDF_one] at h1

/-- Unconditional derivative identity $\frac{\mathrm{d}}{\mathrm{d}r} F_{R_1}(r) = f_{R_1}(r)$
for $r > 0$. -/
theorem deriv_nearestVehicleCDF {a : ℝ} (ha : 0 ≤ a) (b : ℝ) {H γ r : ℝ} (hH : 0 < H)
    (hγ0 : 0 < γ) (hγπ : γ < Real.pi) (lamL lamV : ℝ) (hr : 0 < r) :
    deriv (nearestVehicleCDF a b H γ lamL lamV) r = nearestVehiclePDF a b H γ lamL lamV r :=
  (hasDerivAt_nearestVehicleCDF ha b hH hγ0 hγπ lamL lamV hr).deriv

/-- Continuity of `nthNearestVehiclePDF` on $(0, \infty)$. -/
theorem continuousOn_nthNearestVehiclePDF_Ioi {a : ℝ} (ha : 0 ≤ a) (b : ℝ) {H γ : ℝ}
    (hH : 0 < H) (hγ0 : 0 < γ) (hγπ : γ < Real.pi) (lamL lamV : ℝ) (n : ℕ) :
    ContinuousOn (nthNearestVehiclePDF a b H γ lamL lamV n) (Ioi 0) := by
  refine (contDiff_one_iff_deriv.mp
    (contDiff_one_smoothNthNearestCDF ha b H hγ0 hγπ lamL lamV n)).2.continuousOn.congr
    fun r hr ↦ ?_
  have hev : nthNearestVehicleCDF a b H γ lamL lamV n =ᶠ[𝓝 r]
      smoothNthNearestCDF a b H γ lamL lamV n :=
    Filter.eventually_of_mem (Ioi_mem_nhds hr) fun _ hx ↦
      nthNearestVehicleCDF_eq_smooth hH hγ0 hγπ n hx.le
  rw [← deriv_nthNearestVehicleCDF ha b hH hγ0 hγπ lamL lamV n hr, hev.deriv_eq]

/-- Nonnegativity $f_{R_n}(r) \ge 0$ of `nthNearestVehiclePDF` on $(0, \infty)$. -/
theorem nthNearestVehiclePDF_nonneg {a : ℝ} (ha : 0 ≤ a) (b : ℝ) {H γ lamL lamV r : ℝ}
    (hH : 0 < H) (hγ0 : 0 < γ) (hγπ : γ < Real.pi) (hlamL : 0 ≤ lamL) (hlamV : 0 ≤ lamV)
    (n : ℕ) (hr : 0 < r) :
    0 ≤ nthNearestVehiclePDF a b H γ lamL lamV n r := by
  refine ge_of_tendsto
    (hasDerivAt_nthNearestVehicleCDF ha b hH hγ0 hγπ lamL lamV n hr).tendsto_slope_zero_right ?_
  filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
  have hle := monotoneOn_nthNearestVehicleCDF ha b H hγ0 hγπ hlamL hlamV n
    (mem_Ici.mpr hr.le) (mem_Ici.mpr (by linarith)) (by linarith : r ≤ r + t)
  rw [smul_eq_mul]
  exact mul_nonneg (inv_nonneg.mpr ht.le) (sub_nonneg.mpr hle)

/-- Integrability of `nthNearestVehiclePDF` on $(0, r_{\mathrm{s}}]$. -/
theorem integrableOn_nthNearestVehiclePDF_Ioc {a : ℝ} (ha : 0 ≤ a) (b : ℝ) {H γ lamL lamV : ℝ}
    (hH : 0 < H) (hγ0 : 0 < γ) (hγπ : γ < Real.pi) (hlamL : 0 ≤ lamL) (hlamV : 0 ≤ lamV)
    (n : ℕ) (rs : ℝ) :
    IntegrableOn (nthNearestVehiclePDF a b H γ lamL lamV n) (Ioc 0 rs) volume :=
  intervalIntegral.integrableOn_deriv_of_nonneg
    ((continuousOn_nthNearestVehicleCDF ha b hH hγ0 hγπ lamL lamV n).mono Icc_subset_Ici_self)
    (fun _ hr ↦ hasDerivAt_nthNearestVehicleCDF ha b hH hγ0 hγπ lamL lamV n hr.1)
    (fun _ hr ↦ nthNearestVehiclePDF_nonneg ha b hH hγ0 hγπ hlamL hlamV n hr.1)

/-- Fundamental theorem of calculus for `nthNearestVehiclePDF` ($n \ge 1$):
$\int_0^{r_{\mathrm{s}}} f_{R_n}(r)\,\mathrm{d}r = F_{R_n}(r_{\mathrm{s}})$. -/
theorem integral_nthNearestVehiclePDF_eq_cdf {a : ℝ} (ha : 0 ≤ a) (b : ℝ)
    {H γ lamL lamV rs : ℝ} {n : ℕ} (hn : 1 ≤ n) (hH : 0 < H) (hγ0 : 0 < γ) (hγπ : γ < Real.pi)
    (hlamL : 0 ≤ lamL) (hlamV : 0 ≤ lamV) (hrs : 0 ≤ rs) :
    (∫ r in (0 : ℝ)..rs, nthNearestVehiclePDF a b H γ lamL lamV n r) =
      nthNearestVehicleCDF a b H γ lamL lamV n rs := by
  rw [TauCeti.intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le_of_nonneg hrs
    ((continuousOn_nthNearestVehicleCDF ha b hH hγ0 hγπ lamL lamV n).mono Icc_subset_Ici_self)
    (fun _ hr ↦ hasDerivAt_nthNearestVehicleCDF ha b hH hγ0 hγπ lamL lamV n hr.1)
    (fun _ hr ↦ nthNearestVehiclePDF_nonneg ha b hH hγ0 hγπ hlamL hlamV n hr.1),
    nthNearestVehicleCDF_zero_radius a b H γ lamL lamV hn, sub_zero]

/-- Interval integrability of $r \mapsto g(r)\, f_{R_n}(r)$ on `0..rs` for any measurable bounded
function `g`. -/
theorem intervalIntegrable_mul_nthNearestVehiclePDF {a : ℝ} (ha : 0 ≤ a) (b : ℝ)
    {H γ lamL lamV rs C : ℝ} {g : ℝ → ℝ} (hH : 0 < H) (hγ0 : 0 < γ) (hγπ : γ < Real.pi)
    (hlamL : 0 ≤ lamL) (hlamV : 0 ≤ lamV) (n : ℕ) (hrs : 0 ≤ rs)
    (hg : Measurable g) (hbnd : ∀ r ∈ Icc 0 rs, |g r| ≤ C) :
    IntervalIntegrable
      (fun r ↦ g r * nthNearestVehiclePDF a b H γ lamL lamV n r) volume 0 rs := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hrs]
  have hf_int := integrableOn_nthNearestVehiclePDF_Ioc ha b hH hγ0 hγπ hlamL hlamV n rs
  refine (hf_int.const_mul (max C 0)).mono'
    (hg.aestronglyMeasurable.mul hf_int.aestronglyMeasurable)
    (ae_restrict_of_forall_mem measurableSet_Ioc fun r hr ↦ ?_)
  have hf_nn := nthNearestVehiclePDF_nonneg ha b hH hγ0 hγπ hlamL hlamV n hr.1
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hf_nn]
  exact mul_le_mul_of_nonneg_right
    ((hbnd r (Ioc_subset_Icc_self hr)).trans (le_max_left _ _)) hf_nn

/-- Restricted pushforward measure identity for $R_n(\omega).\mathrm{toReal}$ on
$\{R_n \le r_{\mathrm{s}}\}$ ($n \ge 1$): the pushforward of
`P.restrict {ω | R_n ω ≤ ENNReal.ofReal rs}` along `ω ↦ (R_n ω).toReal` has Lebesgue density
`nthNearestVehiclePDF` on `(0, rs]`. -/
theorem map_toReal_nthNearestDetectableDist_restrict_eq_withDensity
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {Φh Φv : Ω → Measure ℝ} {Ψth : Ω → Measure (ℝ × ℝ)}
    {a b H rs γ : ℝ} {lamL lamV : ℝ≥0} {n : ℕ}
    (hn : 1 ≤ n) (ha : 0 ≤ a) (hH : 0 < H) (hrs : 0 ≤ rs) (hγ0 : 0 < γ) (hγπ : γ < Real.pi)
    (hind : IndepFun Φh Φv P)
    (hΦh : TauCeti.Probability.IsPoissonRandomMeasure P Φh ((lamL : ℝ≥0∞) • volume))
    (hΦv : TauCeti.Probability.IsPoissonRandomMeasure P Φv ((lamL : ℝ≥0∞) • volume))
    (hCox : IsCoxProcess P Ψth fun ω ↦ mplpLosIntensity a b H lamV (Φh ω) (Φv ω)) :
    (P.restrict {ω | nthNearestDetectableDist (Ψth ω) γ n ≤ ENNReal.ofReal rs}).map
        (fun ω ↦ (nthNearestDetectableDist (Ψth ω) γ n).toReal) =
      (volume.restrict (Ioc 0 rs)).withDensity
        (fun r ↦ ENNReal.ofReal (nthNearestVehiclePDF a b H γ (lamL : ℝ) (lamV : ℝ) n r)) := by
  let R : Ω → ℝ≥0∞ := fun ω ↦ nthNearestDetectableDist (Ψth ω) γ n
  let X : Ω → ℝ := fun ω ↦ (R ω).toReal
  let S : Set Ω := {ω | R ω ≤ ENNReal.ofReal rs}
  let f : ℝ → ℝ := nthNearestVehiclePDF a b H γ (lamL : ℝ) (lamV : ℝ) n
  have hX_meas : Measurable X := ENNReal.measurable_toReal.comp
    ((measurable_nthNearestDetectableDist γ n).comp (isCoxProcess_iff.mp hCox).2.1)
  have : IsFiniteMeasure ((P.restrict S).map X) :=
    ⟨by rw [Measure.map_apply hX_meas MeasurableSet.univ]; exact measure_lt_top _ _⟩
  refine MeasureTheory.Measure.ext_of_Iic _ _ fun t ↦ ?_
  rw [Measure.map_apply hX_meas measurableSet_Iic,
    Measure.restrict_apply (hX_meas measurableSet_Iic),
    withDensity_apply _ measurableSet_Iic, Measure.restrict_restrict measurableSet_Iic]
  by_cases ht : 0 ≤ t
  · let u : ℝ := min t rs
    have hu0 : 0 ≤ u := le_min ht hrs
    have hset_ω : X ⁻¹' Iic t ∩ S = {ω | R ω ≤ ENNReal.ofReal u} := by
      ext ω; simp only [mem_inter_iff, mem_preimage, mem_Iic, mem_ofPred_eq, X, S, u]
      refine ⟨fun ⟨hXt, hRrs⟩ ↦ ?_, fun hRu ↦ ?_⟩
      · rw [ENNReal.ofReal_min]
        refine le_min ?_ hRrs
        rw [← ENNReal.ofReal_toReal (hRrs.trans_lt ENNReal.ofReal_lt_top).ne]
        exact ENNReal.ofReal_le_ofReal hXt
      · refine ⟨?_, hRu.trans (ENNReal.ofReal_le_ofReal (min_le_right t rs))⟩
        have hle := ENNReal.toReal_mono ENNReal.ofReal_ne_top hRu
        rw [ENNReal.toReal_ofReal hu0] at hle
        exact hle.trans (min_le_left t rs)
    have hset_r : Iic t ∩ Ioc 0 rs = Ioc 0 u := by
      ext r; simp only [mem_inter_iff, mem_Iic, mem_Ioc, u, le_min_iff]; tauto
    have hint_u :=
      integrableOn_nthNearestVehiclePDF_Ioc ha b hH hγ0 hγπ lamL.coe_nonneg lamV.coe_nonneg n u
    have hnn_u : 0 ≤ᵐ[volume.restrict (Ioc 0 u)] f :=
      ae_restrict_of_forall_mem measurableSet_Ioc fun r hr ↦
        nthNearestVehiclePDF_nonneg ha b hH hγ0 hγπ lamL.coe_nonneg lamV.coe_nonneg n hr.1
    rw [hset_ω, hset_r, measure_nthNearestDetectableDist_le ha hu0 hγ0 hγπ hind hΦh hΦv hCox n,
      ← ofReal_integral_eq_lintegral_ofReal hint_u hnn_u, ← intervalIntegral.integral_of_le hu0,
      integral_nthNearestVehiclePDF_eq_cdf ha b hn hH hγ0 hγπ lamL.coe_nonneg lamV.coe_nonneg hu0]
  · have hω0 : X ⁻¹' Iic t ∩ S = ∅ := eq_empty_of_forall_notMem fun ω h ↦
      ht (ENNReal.toReal_nonneg.trans h.1)
    have hr0 : Iic t ∩ Ioc 0 rs = ∅ := eq_empty_of_forall_notMem fun r h ↦
      ht (h.2.1.le.trans h.1)
    rw [hω0, hr0]
    simp

/-- Deconditioning integral identity on $\{R_n \le r_{\mathrm{s}}\}$ ($n \ge 1$) against
`nthNearestVehiclePDF`: for any measurable function $g : \mathbb{R} \to \mathbb{R}$,
$\int_{\{R_n \le r_{\mathrm{s}}\}} g(R_n(\omega).\mathrm{toReal})\,\mathrm{d}\mathbb{P}(\omega)
= \int_0^{r_{\mathrm{s}}} g(r)\, f_{R_n}(r)\,\mathrm{d}r$. -/
theorem setIntegral_nthNearestDetectableDist_le_eq
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {Φh Φv : Ω → Measure ℝ} {Ψth : Ω → Measure (ℝ × ℝ)}
    {a b H rs γ : ℝ} {lamL lamV : ℝ≥0} {n : ℕ} {g : ℝ → ℝ}
    (hn : 1 ≤ n) (ha : 0 ≤ a) (hH : 0 < H) (hrs : 0 ≤ rs) (hγ0 : 0 < γ) (hγπ : γ < Real.pi)
    (hind : IndepFun Φh Φv P)
    (hΦh : TauCeti.Probability.IsPoissonRandomMeasure P Φh ((lamL : ℝ≥0∞) • volume))
    (hΦv : TauCeti.Probability.IsPoissonRandomMeasure P Φv ((lamL : ℝ≥0∞) • volume))
    (hCox : IsCoxProcess P Ψth fun ω ↦ mplpLosIntensity a b H lamV (Φh ω) (Φv ω))
    (hg : Measurable g) :
    ∫ ω in {ω | nthNearestDetectableDist (Ψth ω) γ n ≤ ENNReal.ofReal rs},
        g (nthNearestDetectableDist (Ψth ω) γ n).toReal ∂P =
      ∫ r in (0 : ℝ)..rs,
        g r * nthNearestVehiclePDF a b H γ (lamL : ℝ) (lamV : ℝ) n r := by
  let X : Ω → ℝ := fun ω ↦ (nthNearestDetectableDist (Ψth ω) γ n).toReal
  let f : ℝ → ℝ := nthNearestVehiclePDF a b H γ (lamL : ℝ) (lamV : ℝ) n
  have hX_meas : Measurable X := ENNReal.measurable_toReal.comp
    ((measurable_nthNearestDetectableDist γ n).comp (isCoxProcess_iff.mp hCox).2.1)
  have hf_meas : AEMeasurable f (volume.restrict (Ioc 0 rs)) :=
    ((continuousOn_nthNearestVehiclePDF_Ioi ha b hH hγ0 hγπ (lamL : ℝ) (lamV : ℝ) n).mono
      Ioc_subset_Ioi_self).aemeasurable measurableSet_Ioc
  have hf_nn : 0 ≤ᵐ[volume.restrict (Ioc 0 rs)] f :=
    ae_restrict_of_forall_mem measurableSet_Ioc fun r hr ↦
      nthNearestVehiclePDF_nonneg ha b hH hγ0 hγπ lamL.coe_nonneg lamV.coe_nonneg n hr.1
  change ∫ ω, g (X ω) ∂(P.restrict _) = ∫ r in (0 : ℝ)..rs, g r * f r
  rw [← MeasureTheory.integral_map hX_meas.aemeasurable hg.aestronglyMeasurable,
    map_toReal_nthNearestDetectableDist_restrict_eq_withDensity
      hn ha hH hrs hγ0 hγπ hind hΦh hΦv hCox,
    TauCeti.Probability.integral_withDensity_ofReal hf_meas hf_nn,
    intervalIntegral.integral_of_le hrs]
  exact setIntegral_congr_fun measurableSet_Ioc fun _ _ ↦ by simp [smul_eq_mul, mul_comm]

end Papers.arxiv_2606_28940
