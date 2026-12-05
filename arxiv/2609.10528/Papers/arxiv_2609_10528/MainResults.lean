module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fu-Hsuan Ho, "The Ding--Song--Sun
   inequality via a maximum principle", arXiv:2609.10528, https://arxiv.org/abs/2609.10528.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_10528.BoundedSpinDSS

/-!
# The Ding--Song--Sun Inequality, Zero-Field Covariance Majorant, and Benchmark Models

This module completes the formalization of the main results of Fu-Hsuan Ho, *The Ding--Song--Sun
inequality via a maximum principle* (`arXiv:2609.10528`):

1. **Theorem 1.3 (Ding--Song--Sun inequality, `\label{thm:dss}`, lines 142--157, and Section 3.1,
   lines 270--289)**:
   - `dss_midpoint_nonneg` (`\eqref{eq:midpoint}`, line 155):
     `2 m_o(h) - m_o(h + g) - m_o(h - g) ≥ 0` for all finite ferromagnetic graphs `(V, J)` and
     single-site measures in the Ellis--Monroe--Newman class of Definition 1.1 with finite
     partition functions `Z(f) < ∞`, proved by symmetric truncation `[-M, M]^V` and passing to the
     limit `M → ∞`.
   - `ding_song_sun_sub_le_two_mul` and `ding_song_sun_inequality` (`\eqref{eq:dss}`,
     lines 149--150):
     `m_o(g + h) - m_o(g - h) ≤ m_o(h) - m_o(-h) = 2 m_o(h)`.
2. **Corollary 1.4 (Zero-field covariance majorant, `\label{cor:covariance}`, lines 174--195)**:
   - `spinCov_le_spinCov_zero`, `spinCov_nonneg_and_le_zero` (`\eqref{eq:covariance-majorant}`,
     line 180), and `spinCov_le_zero_field_twoPoint` (lines 192--194):
     `0 ≤ \Cov_g(x_o, x_v) ≤ \Cov_0(x_o, x_v) = \int x_o x_v \mu_0(dx)` for every external field
     `g ∈ ℝ^V` and `o, v ∈ V`.
3. **Remark 1.2 Benchmark Models (`\varphi^4` and sinh-Gordon, lines 131--140)**:
   - `ding_song_sun_phiFourPotential`, `spinCov_majorant_phiFourPotential`,
     `ding_song_sun_sinhGordonPotential`, and `spinCov_majorant_sinhGordonPotential`: unconditional
     Ding--Song--Sun and covariance majorant theorems for multi-site ferromagnetic `\varphi^4` and
     sinh-Gordon field theories on arbitrary finite graphs.
-/

public section

namespace Papers.arxiv_2609_10528

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal

/-! ### 1. Theorem 1.3: The Ding--Song--Sun Inequality via Symmetric Truncation -/

/-- **Theorem 1.3 (Ding--Song--Sun inequality, midpoint form `\eqref{eq:midpoint}`,
`\label{thm:dss}`, lines 142--157)**:
Suppose that all single-site measures `ν_v` satisfy Definition 1.1 (`IsEMNSingleSiteMeasure`) and
that `Z(f) < ∞` (`Integrable (gibbsWeight J f) (Measure.pi ν)`) for every `f ∈ ℝ^V`. Then, for
every `o ∈ V`, `g ∈ ℝ^V`, and `h ∈ [0, ∞)^V`,
`2 m_o(h) - m_o(h + g) - m_o(h - g) ≥ 0`. -/
theorem dss_midpoint_nonneg {V : Type*} [Fintype V]
    {J : Matrix V V ℝ} (hJ : IsFerromagneticCoupling J)
    {ν : V → Measure ℝ} (hν : ∀ v : V, IsEMNSingleSiteMeasure (ν v))
    (hZ : ∀ f : V → ℝ, Integrable (gibbsWeight J f) (Measure.pi ν))
    (o : V) (g : V → ℝ) {h : V → ℝ} (hh : ∀ v : V, 0 ≤ h v) :
    0 ≤ 2 * magnetization J ν o h -
      magnetization J ν o (h + g) - magnetization J ν o (h - g) := by
  have htend_h := tendsto_magnetization_symmetricRestrictMeasure J hν hZ o h
  have htend_add := tendsto_magnetization_symmetricRestrictMeasure J hν hZ o (h + g)
  have htend_sub := tendsto_magnetization_symmetricRestrictMeasure J hν hZ o (h - g)
  have htend := ((htend_h.const_mul 2).sub htend_add).sub htend_sub
  refine ge_of_tendsto htend ?_
  filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with M hM
  exact dss_midpoint_nonneg_of_boundedSupport hM.le hJ
    (fun v ↦ (hν v).symmetricRestrictMeasure hM)
    (fun v ↦ isBoundedSupportMeasure_iff.mpr
      ⟨(hν v).isProbabilityMeasure_symmetricRestrictMeasure hM,
        symmetricRestrictMeasure_compl_Icc (ν v) M⟩)
    o g hh

/-- **Theorem 1.3 (Ding--Song--Sun inequality, difference form `\eqref{eq:dss}`,
`\label{thm:dss}`, lines 142--151)**:
Under the hypotheses of Theorem 1.3, for every `o ∈ V`, `g ∈ ℝ^V`, and `h ∈ [0, ∞)^V`,
`m_o(g + h) - m_o(g - h) ≤ 2 m_o(h)`. -/
theorem ding_song_sun_sub_le_two_mul {V : Type*} [Fintype V]
    {J : Matrix V V ℝ} (hJ : IsFerromagneticCoupling J)
    {ν : V → Measure ℝ} (hν : ∀ v : V, IsEMNSingleSiteMeasure (ν v))
    (hZ : ∀ f : V → ℝ, Integrable (gibbsWeight J f) (Measure.pi ν))
    (o : V) (g : V → ℝ) {h : V → ℝ} (hh : ∀ v : V, 0 ≤ h v) :
    magnetization J ν o (g + h) - magnetization J ν o (g - h) ≤
      2 * magnetization J ν o h := by
  have hmid := dss_midpoint_nonneg hJ hν hZ o g hh
  have hadd : g + h = h + g := add_comm g h
  have hsub : g - h = -(h - g) := by ext v; simp
  rw [hadd, hsub, magnetization_neg J hν o (h - g)]
  linarith

/-- **Theorem 1.3 (Ding--Song--Sun inequality, full statement `\eqref{eq:dss}`,
`\label{thm:dss}`, lines 142--157)**:
Under the hypotheses of Theorem 1.3, for every `o ∈ V`, `g ∈ ℝ^V`, and `h ∈ [0, ∞)^V`,
`m_o(g + h) - m_o(g - h) ≤ m_o(h) - m_o(-h) = 2 m_o(h)`. -/
theorem ding_song_sun_inequality {V : Type*} [Fintype V]
    {J : Matrix V V ℝ} (hJ : IsFerromagneticCoupling J)
    {ν : V → Measure ℝ} (hν : ∀ v : V, IsEMNSingleSiteMeasure (ν v))
    (hZ : ∀ f : V → ℝ, Integrable (gibbsWeight J f) (Measure.pi ν))
    (o : V) (g : V → ℝ) {h : V → ℝ} (hh : ∀ v : V, 0 ≤ h v) :
    magnetization J ν o (g + h) - magnetization J ν o (g - h) ≤
      magnetization J ν o h - magnetization J ν o (-h) ∧
    magnetization J ν o h - magnetization J ν o (-h) =
      2 * magnetization J ν o h ∧
    magnetization J ν o (g + h) - magnetization J ν o (g - h) ≤
      2 * magnetization J ν o h := by
  have hsymm : magnetization J ν o h - magnetization J ν o (-h) = 2 * magnetization J ν o h := by
    rw [magnetization_neg J hν o h]; ring
  have hle := ding_song_sun_sub_le_two_mul hJ hν hZ o g hh
  exact ⟨by linarith, hsymm, hle⟩

/-! ### 2. Corollary 1.4: Zero-Field Covariance Majorant -/

private theorem tendsto_magnetization_sub_div_single
    {V : Type*} [Fintype V] [DecidableEq V]
    (J : Matrix V V ℝ) {ν : V → Measure ℝ} (hν : ∀ v : V, IsEMNSingleSiteMeasure (ν v))
    (hZ : ∀ f : V → ℝ, Integrable (gibbsWeight J f) (Measure.pi ν))
    (f : V → ℝ) (o v : V) :
    Tendsto
      (fun η : ℝ ↦
        (magnetization J ν o (f + η • Pi.single v 1) -
          magnetization J ν o (f - η • Pi.single v 1)) / (2 * η))
      (𝓝[>] 0) (𝓝 (spinCov J ν f o v)) := by
  have : ∀ u, IsProbabilityMeasure (ν u) := fun u ↦ (hν u).isProbabilityMeasure
  let Φ : ℝ → ℝ := fun s ↦
    magnetization J ν o (f + s • Pi.single v 1) -
      magnetization J ν o (f - s • Pi.single v 1)
  have hplus : HasDerivAt (fun s : ℝ ↦ magnetization J ν o (f + s • Pi.single v 1))
      (spinCov J ν f o v) 0 :=
    hasDerivAt_magnetization_single J ν hZ f o v
  have hminus : HasDerivAt (fun s : ℝ ↦ magnetization J ν o (f - s • Pi.single v 1))
      (-spinCov J ν f o v) 0 := by
    have hplus_neg0 :
        HasDerivAt (fun s : ℝ ↦ magnetization J ν o (f + s • Pi.single v 1))
          (spinCov J ν f o v) (-(0 : ℝ)) := by
      simpa using hplus
    have hcomp := HasDerivAt.comp (0 : ℝ) hplus_neg0 (hasDerivAt_neg (0 : ℝ))
    have hfun :
        ((fun s : ℝ ↦ magnetization J ν o (f + s • Pi.single v 1)) ∘ Neg.neg) =
          fun s : ℝ ↦ magnetization J ν o (f - s • Pi.single v 1) := by
      ext s
      simp [sub_eq_add_neg, neg_smul]
    rw [hfun] at hcomp
    convert hcomp using 1
    ring
  have hΦ_deriv : HasDerivAt Φ (2 * spinCov J ν f o v) 0 := by
    convert hplus.sub hminus using 1
    ring
  have hΦ_zero : Φ 0 = 0 := by simp [Φ]
  have hslope : Tendsto (fun η : ℝ ↦ η⁻¹ * Φ η) (𝓝[≠] 0) (𝓝 (2 * spinCov J ν f o v)) := by
    simpa [hΦ_zero, sub_zero, smul_eq_mul] using hasDerivAt_iff_tendsto_slope_zero.mp hΦ_deriv
  have hslope_pos : Tendsto (fun η : ℝ ↦ η⁻¹ * Φ η) (𝓝[>] 0) (𝓝 (2 * spinCov J ν f o v)) :=
    hslope.mono_left (nhdsWithin_mono 0 fun η hη ↦ ne_of_gt hη)
  have hhalf := hslope_pos.const_mul (1 / 2 : ℝ)
  have htarget : (1 / 2 : ℝ) * (2 * spinCov J ν f o v) = spinCov J ν f o v := by ring
  rw [htarget] at hhalf
  refine hhalf.congr fun η ↦ ?_
  dsimp [Φ]
  ring

/-- Upper bound in **Corollary 1.4** (`\eqref{eq:covariance-majorant}`, `\label{cor:covariance}`,
lines 174--190):
Under the hypotheses of Theorem 1.3, for every external field `g ∈ ℝ^V` and `o, v ∈ V`,
`\Cov_g(x_o, x_v) ≤ \Cov_0(x_o, x_v)`. -/
theorem spinCov_le_spinCov_zero {V : Type*} [Fintype V]
    {J : Matrix V V ℝ} (hJ : IsFerromagneticCoupling J)
    {ν : V → Measure ℝ} (hν : ∀ v : V, IsEMNSingleSiteMeasure (ν v))
    (hZ : ∀ f : V → ℝ, Integrable (gibbsWeight J f) (Measure.pi ν))
    (g : V → ℝ) (o v : V) :
    spinCov J ν g o v ≤ spinCov J ν 0 o v := by
  classical
  have : (𝓝[>] (0 : ℝ)).NeBot := nhdsWithin_Ioi_neBot le_rfl
  refine le_of_tendsto_of_tendsto
    (tendsto_magnetization_sub_div_single J hν hZ g o v)
    (tendsto_magnetization_sub_div_single J hν hZ 0 o v) ?_
  filter_upwards [self_mem_nhdsWithin] with η hη
  rw [Set.mem_Ioi] at hη
  have hh_nn : ∀ u : V, 0 ≤ (η • Pi.single v (1 : ℝ)) u := fun u ↦ by
    simp only [Pi.smul_apply, smul_eq_mul]
    refine mul_nonneg hη.le ?_
    by_cases huv : u = v <;> simp [huv]
  have hdss := (ding_song_sun_inequality hJ hν hZ o g hh_nn).1
  have h0_plus : (0 : V → ℝ) + η • Pi.single v 1 = η • Pi.single v 1 := zero_add _
  have h0_minus : (0 : V → ℝ) - η • Pi.single v 1 = -(η • Pi.single v 1) := zero_sub _
  rw [h0_plus, h0_minus]
  exact div_le_div_of_nonneg_right hdss (by positivity)

/-- **Corollary 1.4 (`\eqref{eq:covariance-majorant}`, `\label{cor:covariance}`, lines 174--190)**:
Under the hypotheses of Theorem 1.3, for every `g ∈ ℝ^V` and `o, v ∈ V`,
`0 ≤ \Cov_g(x_o, x_v) ≤ \Cov_0(x_o, x_v)`. -/
theorem spinCov_nonneg_and_le_zero {V : Type*} [Fintype V]
    {J : Matrix V V ℝ} (hJ : IsFerromagneticCoupling J)
    {ν : V → Measure ℝ} (hν : ∀ v : V, IsEMNSingleSiteMeasure (ν v))
    (hZ : ∀ f : V → ℝ, Integrable (gibbsWeight J f) (Measure.pi ν))
    (g : V → ℝ) (o v : V) :
    0 ≤ spinCov J ν g o v ∧ spinCov J ν g o v ≤ spinCov J ν 0 o v :=
  ⟨spinCov_nonneg hJ hν hZ g o v, spinCov_le_spinCov_zero hJ hν hZ g o v⟩

/-- Zero-field two-point majorant form of **Corollary 1.4** (Section 1.1, lines 192--194):
`0 ≤ \Cov_g(x_o, x_v) ≤ \int x_o x_v \mu_0(dx)`. -/
theorem spinCov_le_zero_field_twoPoint {V : Type*} [Fintype V]
    {J : Matrix V V ℝ} (hJ : IsFerromagneticCoupling J)
    {ν : V → Measure ℝ} (hν : ∀ v : V, IsEMNSingleSiteMeasure (ν v))
    (hZ : ∀ f : V → ℝ, Integrable (gibbsWeight J f) (Measure.pi ν))
    (g : V → ℝ) (o v : V) :
    0 ≤ spinCov J ν g o v ∧
      spinCov J ν g o v ≤ ∫ x, x o * x v ∂gibbsMeasure J ν 0 := by
  rw [← spinCov_zero_eq_integral J hν o v]
  exact spinCov_nonneg_and_le_zero hJ hν hZ g o v

/-! ### 3. Remark 1.2 Benchmark Models (`\varphi^4` and sinh-Gordon) -/

/-- Every `\varphi^4` single-site measure `emnPotentialMeasure ⊤ (phiFourPotential α β)` with
`α > 0` belongs to the Ellis--Monroe--Newman class `IsEMNSingleSiteMeasure`
(Remark 1.2, lines 131--139). -/
theorem isEMNSingleSiteMeasure_phiFourPotential {α : ℝ} (hα : 0 < α) (β : ℝ) :
    IsEMNSingleSiteMeasure (emnPotentialMeasure ⊤ (phiFourPotential α β)) :=
  isEMNSingleSiteMeasure_iff.mpr
    ⟨⊤, phiFourPotential α β, isEMNPotential_phiFourPotential hα β, rfl⟩

/-- Every sinh-Gordon single-site measure `emnPotentialMeasure ⊤ (sinhGordonPotential α β)` with
`α > 0` belongs to the Ellis--Monroe--Newman class `IsEMNSingleSiteMeasure`
(Remark 1.2, lines 131--139). -/
theorem isEMNSingleSiteMeasure_sinhGordonPotential {α : ℝ} (hα : 0 < α) (β : ℝ) :
    IsEMNSingleSiteMeasure (emnPotentialMeasure ⊤ (sinhGordonPotential α β)) :=
  isEMNSingleSiteMeasure_iff.mpr
    ⟨⊤, sinhGordonPotential α β, isEMNPotential_sinhGordonPotential hα β, rfl⟩

/-- **Unconditional Ding--Song--Sun inequality for multi-site ferromagnetic `\varphi^4` models**
(Theorem 1.3 + Remark 1.2, lines 131--157):
For any finite ferromagnetic graph `(V, J)`, parameters `α_v > 0` and `β_v ∈ ℝ`, external field
`g ∈ ℝ^V`, nonnegative increment `h ∈ [0, ∞)^V`, and vertex `o ∈ V`, the `\varphi^4` Gibbs model
with single-site potentials `V_v(x) = α_v x^4 + β_v x^2` satisfies both `\eqref{eq:dss}` and
`\eqref{eq:midpoint}`. -/
theorem ding_song_sun_phiFourPotential {V : Type*} [Fintype V]
    {J : Matrix V V ℝ} (hJ : IsFerromagneticCoupling J)
    {α : V → ℝ} (hα : ∀ v : V, 0 < α v) (β : V → ℝ)
    (o : V) (g : V → ℝ) {h : V → ℝ} (hh : ∀ v : V, 0 ≤ h v) :
    let ν : V → Measure ℝ := fun v ↦ emnPotentialMeasure ⊤ (phiFourPotential (α v) (β v))
    magnetization J ν o (g + h) - magnetization J ν o (g - h) ≤
      2 * magnetization J ν o h ∧
    0 ≤ 2 * magnetization J ν o h -
      magnetization J ν o (h + g) - magnetization J ν o (h - g) := by
  dsimp only
  have hν : ∀ v : V, IsEMNSingleSiteMeasure
      (emnPotentialMeasure ⊤ (phiFourPotential (α v) (β v))) :=
    fun v ↦ isEMNSingleSiteMeasure_phiFourPotential (hα v) (β v)
  have hZ : ∀ f : V → ℝ, Integrable (gibbsWeight J f)
      (Measure.pi fun v ↦ emnPotentialMeasure ⊤ (phiFourPotential (α v) (β v))) :=
    fun f ↦ integrable_gibbsWeight_of_phiFourPotential J f hα β
  exact ⟨ding_song_sun_sub_le_two_mul hJ hν hZ o g hh,
    dss_midpoint_nonneg hJ hν hZ o g hh⟩

/-- **Unconditional zero-field covariance majorant for multi-site ferromagnetic `\varphi^4` models**
(Corollary 1.4 + Remark 1.2, lines 131--140, 174--194). -/
theorem spinCov_majorant_phiFourPotential {V : Type*} [Fintype V]
    {J : Matrix V V ℝ} (hJ : IsFerromagneticCoupling J)
    {α : V → ℝ} (hα : ∀ v : V, 0 < α v) (β : V → ℝ)
    (g : V → ℝ) (o v : V) :
    let ν : V → Measure ℝ := fun u ↦ emnPotentialMeasure ⊤ (phiFourPotential (α u) (β u))
    0 ≤ spinCov J ν g o v ∧
    spinCov J ν g o v ≤ spinCov J ν 0 o v ∧
    spinCov J ν g o v ≤ ∫ x, x o * x v ∂gibbsMeasure J ν 0 := by
  dsimp only
  have hν : ∀ u : V, IsEMNSingleSiteMeasure
      (emnPotentialMeasure ⊤ (phiFourPotential (α u) (β u))) :=
    fun u ↦ isEMNSingleSiteMeasure_phiFourPotential (hα u) (β u)
  have hZ : ∀ f : V → ℝ, Integrable (gibbsWeight J f)
      (Measure.pi fun u ↦ emnPotentialMeasure ⊤ (phiFourPotential (α u) (β u))) :=
    fun f ↦ integrable_gibbsWeight_of_phiFourPotential J f hα β
  exact ⟨spinCov_nonneg hJ hν hZ g o v,
    spinCov_le_spinCov_zero hJ hν hZ g o v,
    (spinCov_le_zero_field_twoPoint hJ hν hZ g o v).2⟩

/-- **Unconditional Ding--Song--Sun inequality for multi-site ferromagnetic sinh-Gordon models**
(Theorem 1.3 + Remark 1.2, lines 131--157):
For any finite ferromagnetic graph `(V, J)`, parameters `α_v > 0` and `β_v ∈ ℝ`, external field
`g ∈ ℝ^V`, nonnegative increment `h ∈ [0, ∞)^V`, and vertex `o ∈ V`, the sinh-Gordon Gibbs model
with single-site potentials `V_v(x) = α_v \cosh x + β_v x^2` satisfies both `\eqref{eq:dss}` and
`\eqref{eq:midpoint}`. -/
theorem ding_song_sun_sinhGordonPotential {V : Type*} [Fintype V]
    {J : Matrix V V ℝ} (hJ : IsFerromagneticCoupling J)
    {α : V → ℝ} (hα : ∀ v : V, 0 < α v) (β : V → ℝ)
    (o : V) (g : V → ℝ) {h : V → ℝ} (hh : ∀ v : V, 0 ≤ h v) :
    let ν : V → Measure ℝ := fun v ↦ emnPotentialMeasure ⊤ (sinhGordonPotential (α v) (β v))
    magnetization J ν o (g + h) - magnetization J ν o (g - h) ≤
      2 * magnetization J ν o h ∧
    0 ≤ 2 * magnetization J ν o h -
      magnetization J ν o (h + g) - magnetization J ν o (h - g) := by
  dsimp only
  have hν : ∀ v : V, IsEMNSingleSiteMeasure
      (emnPotentialMeasure ⊤ (sinhGordonPotential (α v) (β v))) :=
    fun v ↦ isEMNSingleSiteMeasure_sinhGordonPotential (hα v) (β v)
  have hZ : ∀ f : V → ℝ, Integrable (gibbsWeight J f)
      (Measure.pi fun v ↦ emnPotentialMeasure ⊤ (sinhGordonPotential (α v) (β v))) :=
    fun f ↦ integrable_gibbsWeight_of_sinhGordonPotential J f hα β
  exact ⟨ding_song_sun_sub_le_two_mul hJ hν hZ o g hh,
    dss_midpoint_nonneg hJ hν hZ o g hh⟩

/-- **Unconditional zero-field covariance majorant for multi-site ferromagnetic sinh-Gordon models**
(Corollary 1.4 + Remark 1.2, lines 131--140, 174--194). -/
theorem spinCov_majorant_sinhGordonPotential {V : Type*} [Fintype V]
    {J : Matrix V V ℝ} (hJ : IsFerromagneticCoupling J)
    {α : V → ℝ} (hα : ∀ v : V, 0 < α v) (β : V → ℝ)
    (g : V → ℝ) (o v : V) :
    let ν : V → Measure ℝ := fun u ↦ emnPotentialMeasure ⊤ (sinhGordonPotential (α u) (β u))
    0 ≤ spinCov J ν g o v ∧
    spinCov J ν g o v ≤ spinCov J ν 0 o v ∧
    spinCov J ν g o v ≤ ∫ x, x o * x v ∂gibbsMeasure J ν 0 := by
  dsimp only
  have hν : ∀ u : V, IsEMNSingleSiteMeasure
      (emnPotentialMeasure ⊤ (sinhGordonPotential (α u) (β u))) :=
    fun u ↦ isEMNSingleSiteMeasure_sinhGordonPotential (hα u) (β u)
  have hZ : ∀ f : V → ℝ, Integrable (gibbsWeight J f)
      (Measure.pi fun u ↦ emnPotentialMeasure ⊤ (sinhGordonPotential (α u) (β u))) :=
    fun f ↦ integrable_gibbsWeight_of_sinhGordonPotential J f hα β
  exact ⟨spinCov_nonneg hJ hν hZ g o v,
    spinCov_le_spinCov_zero hJ hν hZ g o v,
    (spinCov_le_zero_field_twoPoint hJ hν hZ g o v).2⟩

end Papers.arxiv_2609_10528

end
