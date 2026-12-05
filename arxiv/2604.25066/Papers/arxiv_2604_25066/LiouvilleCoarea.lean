module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luis A. Cedeño-Pérez, Alexis E.
   López-Velázquez, "Invariant Measures in Hamiltonian Systems: The Analytical Foundations of
   Statistical Physics", arXiv:2604.25066 (v2), https://arxiv.org/abs/2604.25066. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Dynamics.Ergodic.MeasurePreserving
public import Papers.arxiv_2604_25066.Defs
public import TauCeti.Geometry.Manifold.Flow.Complete
public import TauCeti.Geometry.Symplectic.Hamiltonian.Flow
public import TauCeti.MeasureTheory.Function.Coarea.Real
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.InnerProductSpace.NormDet
import TauCeti.Geometry.Manifold.IntegralCurve.Basic
import TauCeti.Geometry.Symplectic.Darboux.Basis
import TauCeti.MeasureTheory.Function.Coarea.Critical

/-!
# Liouville's Theorem, Energy Conservation, and the Coarea Formula

This module establishes the analytical foundations from Section 2.1 (and equation `dg/dE = Ω` in
Section 2.3) of `arXiv:2604.25066v2` (*Invariant Measures in Hamiltonian Systems: The Analytical
Foundations of Statistical Physics* by Luis A. Cedeño-Pérez and Alexis E. López-Velázquez):

- Conservation of energy along the maximal Hamiltonian flow (`hamFlow_conserves`,
  `hamFlow_mapsTo_levelSet`, `hamFlow_image_levelSet_eq`, `hamFlow_image_subenergySet_eq`) and
  Lemma 2.1 (`hamFlow_image_inter_levelSet`, `hamFlow_image_inter_levelSet_eq`).
- Local agreement of the maximal Hamiltonian flow with the global flow of a compactly supported
  cutoff Hamiltonian (`hamFlow_eventuallyEq_compactCutoff`), yielding `C¹` regularity
  (`contDiffAt_hamFlow`, `differentiableAt_hamFlow`), symplecticity of the derivative
  (`apply_fderiv_hamFlow`), unit Jacobian determinant (`det_fderiv_hamFlow_eq_one`), measurability
  of images (`measurableSet_hamFlow_image`), Theorem 2.1 Liouville's theorem
  (`liouville_theorem`), and global measure preservation for complete flows
  (`measurePreserving_hamFlow_of_isComplete`).
- Theorem 2.2 Coarea formula in extended-nonnegative (`coarea_formula_lintegral`,
  `coarea_formula_measure`) and real Bochner (`coarea_formula`,
  `ae_integrableOn_div_norm_gradient_of_integrableOn`,
  `intervalIntegrable_setIntegral_div_norm_gradient`) forms, nullity of regular energy surfaces
  (`volume_levelSet_eq_zero`), and the differentiated coarea formulas for subenergy sets
  (`hasDerivAt_volume_inter_subenergySet`) and the state density (`hasDerivAt_stateDensity`).

## Main declarations

- `Papers.«arxiv-2604.25066».hamFlow_conserves`
- `Papers.«arxiv-2604.25066».hamFlow_mapsTo_levelSet`
- `Papers.«arxiv-2604.25066».hamFlow_image_levelSet_eq`
- `Papers.«arxiv-2604.25066».hamFlow_image_subenergySet_eq`
- `Papers.«arxiv-2604.25066».hamFlow_image_inter_levelSet`
- `Papers.«arxiv-2604.25066».hamFlow_image_inter_levelSet_eq`
- `Papers.«arxiv-2604.25066».hamFlow_eventuallyEq_compactCutoff`
- `Papers.«arxiv-2604.25066».contDiffAt_hamFlow`
- `Papers.«arxiv-2604.25066».differentiableAt_hamFlow`
- `Papers.«arxiv-2604.25066».apply_fderiv_hamFlow`
- `Papers.«arxiv-2604.25066».det_fderiv_hamFlow_eq_one`
- `Papers.«arxiv-2604.25066».measurableSet_hamFlow_image`
- `Papers.«arxiv-2604.25066».liouville_theorem`
- `Papers.«arxiv-2604.25066».measurePreserving_hamFlow_of_isComplete`
- `Papers.«arxiv-2604.25066».coarea_formula_lintegral`
- `Papers.«arxiv-2604.25066».coarea_formula_measure`
- `Papers.«arxiv-2604.25066».volume_levelSet_eq_zero`
- `Papers.«arxiv-2604.25066».coarea_formula`
- `Papers.«arxiv-2604.25066».hasDerivAt_volume_inter_subenergySet`
- `Papers.«arxiv-2604.25066».hasDerivAt_stateDensity`

## Source correspondence

- Section 2.1 (`\label{eq:cons.energia}`, Eq. (1)): conservation of energy
- Section 2.1, Theorem 2.1 (`\label{TeoLiouville}`): Liouville's theorem and nullity of regular
  energy level sets
- Section 2.1, Theorem 2.2 (`\label{CoareaFormula}`): coarea formula and differentiated coarea
  formula (`\label{MicroDerivada}`, Eq. (3))
- Section 2.1, Lemma 2.1 (`\label{lemaAbreInt}`): invariance of level and subenergy sets
- Section 2.3: `dg/dE = Ω` for the state density function
-/

public section

open Filter Function MeasureTheory Measure Metric Module Set TauCeti Topology
open scoped ENNReal NNReal Gradient Manifold

namespace Papers.arxiv_2604_25066

/-! ### 1. Conservation of Energy and Lemma 2.1 -/

section EnergyConservation

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Conservation of energy along the maximal Hamiltonian flow.** If `H` is `C²` and
`x ∈ hamFlowSlice ω H t`, then `H (hamFlow ω H t x) = H x`. -/
theorem hamFlow_conserves {ω : SymplecticForm E} {H : E → ℝ} (hH : ContDiff ℝ 2 H)
    {t : ℝ} {x : E} (hx : x ∈ hamFlowSlice ω H t) :
    H (hamFlow ω H t x) = H x := by
  have hv := contMDiff_hamiltonianVectorField_tangent (ω := ω) hH
  have hcurve : IsIntegralCurveOn (fun s ↦ hamFlow ω H s x)
      (fun _ y ↦ ω.hamiltonianVectorField H y)
      (maximalIntegralCurveInterval (I := 𝓘(ℝ, E)) (ω.hamiltonianVectorField H) x) := by
    have h1 := isMIntegralCurveOn_flowOf hv x
    have hdom : {s | (s, x) ∈ flowDomain (I := 𝓘(ℝ, E)) (ω.hamiltonianVectorField H)} =
        maximalIntegralCurveInterval (I := 𝓘(ℝ, E)) (ω.hamiltonianVectorField H) x := by
      ext s
      exact mem_flowDomain
    rw [hdom] at h1
    simpa only [hamFlow_def] using
      (isMIntegralCurveOn_iff_isIntegralCurveOn (v := ω.hamiltonianVectorField H)).mp h1
  have ht_mem : t ∈ maximalIntegralCurveInterval (I := 𝓘(ℝ, E)) (ω.hamiltonianVectorField H) x := by
    have h1 : (t, x) ∈ flowDomain (I := 𝓘(ℝ, E)) (ω.hamiltonianVectorField H) := by
      simpa only [mem_hamFlowSlice_iff, hamFlowDomain_def] using hx
    exact mem_flowDomain.mp h1
  have h0_mem : (0 : ℝ) ∈
      maximalIntegralCurveInterval (I := 𝓘(ℝ, E)) (ω.hamiltonianVectorField H) x :=
    zero_mem_maximalIntegralCurveInterval_of_mem ht_mem
  have hcons := ω.apply_eq_of_hasDerivWithinAt_hamiltonianVectorField
    (isPreconnected_maximalIntegralCurveInterval
      (I := 𝓘(ℝ, E)) (v := ω.hamiltonianVectorField H) (x := x))
    hcurve (fun s _ ↦ (hH.differentiable (by norm_num)).differentiableAt) h0_mem ht_mem
  simpa only [hamFlow_zero] using hcons

/-- **Conservation of energy on level sets**: the time-`t` Hamiltonian flow maps
`hamFlowSlice ω H t ∩ H⁻¹({E₀})` into `H⁻¹({E₀})`. -/
theorem hamFlow_mapsTo_levelSet {ω : SymplecticForm E} {H : E → ℝ} (hH : ContDiff ℝ 2 H)
    (t E₀ : ℝ) :
    MapsTo (hamFlow ω H t) (hamFlowSlice ω H t ∩ H ⁻¹' {E₀}) (H ⁻¹' {E₀}) := by
  rintro x ⟨hx_slice, hx_lvl⟩
  rw [mem_preimage, mem_singleton_iff] at hx_lvl ⊢
  rw [hamFlow_conserves hH hx_slice, hx_lvl]

/-- If the level set `H⁻¹({E₀})` lies in the domain of both `Φ_t` and `Φ_{-t}`, then
`Φ_t(H⁻¹({E₀})) = H⁻¹({E₀})`. -/
theorem hamFlow_image_levelSet_eq {ω : SymplecticForm E} {H : E → ℝ} (hH : ContDiff ℝ 2 H)
    {t E₀ : ℝ} (ht : H ⁻¹' {E₀} ⊆ hamFlowSlice ω H t)
    (hnt : H ⁻¹' {E₀} ⊆ hamFlowSlice ω H (-t)) :
    hamFlow ω H t '' (H ⁻¹' {E₀}) = H ⁻¹' {E₀} := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact hamFlow_mapsTo_levelSet hH t E₀ ⟨ht hx, hx⟩
  · intro hy
    have hny : hamFlow ω H (-t) y ∈ H ⁻¹' {E₀} :=
      hamFlow_mapsTo_levelSet hH (-t) E₀ ⟨hnt hy, hy⟩
    refine ⟨hamFlow ω H (-t) y, hny, ?_⟩
    simpa only [neg_neg] using hamFlow_neg_hamFlow hH (hnt hy)

/-- If the subenergy set `H_{E₀}` lies in the domain of both `Φ_t` and `Φ_{-t}`, then
`Φ_t(H_{E₀}) = H_{E₀}`. -/
theorem hamFlow_image_subenergySet_eq {ω : SymplecticForm E} {H : E → ℝ} (hH : ContDiff ℝ 2 H)
    {t E₀ : ℝ} (ht : subenergySet H E₀ ⊆ hamFlowSlice ω H t)
    (hnt : subenergySet H E₀ ⊆ hamFlowSlice ω H (-t)) :
    hamFlow ω H t '' (subenergySet H E₀) = subenergySet H E₀ := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    rw [mem_subenergySet_iff, hamFlow_conserves hH (ht hx)]
    exact mem_subenergySet_iff.mp hx
  · intro hy
    have hny : hamFlow ω H (-t) y ∈ subenergySet H E₀ := by
      rw [mem_subenergySet_iff, hamFlow_conserves hH (hnt hy)]
      exact mem_subenergySet_iff.mp hy
    refine ⟨hamFlow ω H (-t) y, hny, ?_⟩
    simpa only [neg_neg] using hamFlow_neg_hamFlow hH (hnt hy)

/-- **Relative-open flow image identity:** if `A_amb ⊆ hamFlowSlice ω H t`, then
`Φ_t(A_amb ∩ H⁻¹({E₀})) = Φ_t(A_amb) ∩ H⁻¹({E₀})`. -/
theorem hamFlow_image_inter_levelSet {ω : SymplecticForm E} {H : E → ℝ} (hH : ContDiff ℝ 2 H)
    {t E₀ : ℝ} {A_amb : Set E} (hsub : A_amb ⊆ hamFlowSlice ω H t) :
    hamFlow ω H t '' (A_amb ∩ H ⁻¹' {E₀}) = hamFlow ω H t '' A_amb ∩ H ⁻¹' {E₀} := by
  ext x
  constructor
  · rintro ⟨y, ⟨hyA, hyE⟩, rfl⟩
    exact ⟨⟨y, hyA, rfl⟩, hamFlow_mapsTo_levelSet hH t E₀ ⟨hsub hyA, hyE⟩⟩
  · rintro ⟨⟨y, hyA, rfl⟩, hxE⟩
    refine ⟨y, ⟨hyA, ?_⟩, rfl⟩
    rw [mem_preimage, mem_singleton_iff] at hxE ⊢
    rw [← hamFlow_conserves hH (hsub hyA), hxE]

/-- **Relative-open flow image identity (explicit decomposition):** if `A = A_amb ∩ H⁻¹({E₀})`
and `A_amb ⊆ hamFlowSlice ω H t`, then `Φ_t(A) = Φ_t(A_amb) ∩ H⁻¹({E₀})`. -/
theorem hamFlow_image_inter_levelSet_eq {ω : SymplecticForm E} {H : E → ℝ} (hH : ContDiff ℝ 2 H)
    {t E₀ : ℝ} {A A_amb : Set E} (hA : A = A_amb ∩ H ⁻¹' {E₀})
    (hsub : A_amb ⊆ hamFlowSlice ω H t) :
    hamFlow ω H t '' A = hamFlow ω H t '' A_amb ∩ H ⁻¹' {E₀} := by
  rw [hA]
  exact hamFlow_image_inter_levelSet hH hsub

end EnergyConservation

/-! ### 2. Local Symplecticity and Liouville's Theorem (Theorem 2.1) -/

section Liouville

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Local agreement with a compactly supported cutoff Hamiltonian flow.** For any `C²`
Hamiltonian `H` and `(t, x)` in its flow domain, there is a `C²` compactly supported Hamiltonian
`H'` with globally `K`-Lipschitz Hamiltonian vector field such that `hamFlow ω H t` agrees with
`ω.hamiltonianFlow H' hK t` on a neighborhood of `x`. -/
theorem hamFlow_eventuallyEq_compactCutoff {ω : SymplecticForm E} {H : E → ℝ}
    (hH : ContDiff ℝ 2 H) {t : ℝ} {x : E} (hx : x ∈ hamFlowSlice ω H t) :
    ∃ (H' : E → ℝ) (K : ℝ≥0) (hK : LipschitzWith K (ω.hamiltonianVectorField H')),
      ContDiff ℝ 2 H' ∧ hamFlow ω H t =ᶠ[𝓝 x] ω.hamiltonianFlow H' hK t := by
  have hv := contMDiff_hamiltonianVectorField_tangent (ω := ω) hH
  have ht_mem : t ∈ maximalIntegralCurveInterval (I := 𝓘(ℝ, E)) (ω.hamiltonianVectorField H) x := by
    have h1 : (t, x) ∈ flowDomain (I := 𝓘(ℝ, E)) (ω.hamiltonianVectorField H) := by
      simpa only [mem_hamFlowSlice_iff, hamFlowDomain_def] using hx
    exact mem_flowDomain.mp h1
  have h0_mem : (0 : ℝ) ∈
      maximalIntegralCurveInterval (I := 𝓘(ℝ, E)) (ω.hamiltonianVectorField H) x :=
    zero_mem_maximalIntegralCurveInterval_of_mem ht_mem
  have huIcc_sub : Set.uIcc (0 : ℝ) t ⊆
      maximalIntegralCurveInterval (I := 𝓘(ℝ, E)) (ω.hamiltonianVectorField H) x := by
    intro s hs
    exact (ordConnected_maximalIntegralCurveInterval
      (I := 𝓘(ℝ, E)) (v := ω.hamiltonianVectorField H) (x := x)).uIcc_subset h0_mem ht_mem hs
  have hcont_flow : ContinuousOn (fun p : ℝ × E ↦ hamFlow ω H p.1 p.2) (hamFlowDomain ω H) := by
    have h := (contMDiffOn_flowOf (I := 𝓘(ℝ, E)) (n := 1) le_rfl hv).continuousOn
    simpa only [hamFlow_def, hamFlowDomain_def] using h
  have hcont_orbit : ContinuousOn (fun s ↦ hamFlow ω H s x) (Set.uIcc 0 t) :=
    hcont_flow.comp (continuousOn_id.prodMk continuousOn_const) fun s hs ↦ by
      rw [hamFlowDomain_def]
      exact mem_flowDomain.mpr (huIcc_sub hs)
  have hK_orbit : IsCompact ((fun s ↦ hamFlow ω H s x) '' Set.uIcc 0 t) :=
    isCompact_uIcc.image_of_continuousOn hcont_orbit
  obtain ⟨R, hR⟩ := hK_orbit.isBounded.subset_ball (0 : E)
  let R' : ℝ := max R 1
  have hR'_pos : 0 < R' := lt_of_lt_of_le zero_lt_one (le_max_right R 1)
  let χ : ContDiffBump (0 : E) := ⟨R', R' + 1, hR'_pos, lt_add_one R'⟩
  let H' : E → ℝ := fun y ↦ χ y * H y
  have hH' : ContDiff ℝ 2 H' := (χ.contDiff (n := 2)).mul hH
  have hH'_supp : HasCompactSupport H' := χ.hasCompactSupport.mul_right
  obtain ⟨K, hK⟩ := ω.exists_lipschitzWith_hamiltonianVectorField hH' hH'_supp
  refine ⟨H', K, hK, hH', ?_⟩
  let W : Set (ℝ × E) :=
    hamFlowDomain ω H ∩ (fun p : ℝ × E ↦ hamFlow ω H p.1 p.2) ⁻¹' Metric.ball (0 : E) R'
  have hW_open : IsOpen W :=
    hcont_flow.isOpen_inter_preimage (isOpen_hamFlowDomain hH) Metric.isOpen_ball
  have hprod_sub : Set.uIcc 0 t ×ˢ ({x} : Set E) ⊆ W := by
    rintro ⟨s, y⟩ ⟨hs, hy⟩
    dsimp only at hs hy
    rw [mem_singleton_iff] at hy
    rw [hy]
    refine ⟨?_, ?_⟩
    · rw [hamFlowDomain_def]
      exact mem_flowDomain.mpr (huIcc_sub hs)
    · have hyR : hamFlow ω H s x ∈ Metric.ball (0 : E) R := hR ⟨s, hs, rfl⟩
      exact Metric.ball_subset_ball (le_max_left R 1) hyR
  obtain ⟨U, V, hU_open, hV_open, hU_sub, hV_sub, hUV_sub⟩ :=
    generalized_tube_lemma isCompact_uIcc isCompact_singleton hW_open hprod_sub
  have hIcc_U : Set.Icc (min 0 t) (max 0 t) ⊆ U := by
    simpa only [Set.uIcc] using hU_sub
  obtain ⟨δ, hδ_pos, hδ⟩ : ∃ δ > 0, Set.Ioo (min 0 t - δ) (max 0 t + δ) ⊆ U := by
    have hL : min 0 t ∈ U := hIcc_U (Set.left_mem_Icc.mpr min_le_max)
    have hR' : max 0 t ∈ U := hIcc_U (Set.right_mem_Icc.mpr min_le_max)
    obtain ⟨δ₁, hδ₁, hB₁⟩ := Metric.isOpen_iff.mp hU_open (min 0 t) hL
    obtain ⟨δ₂, hδ₂, hB₂⟩ := Metric.isOpen_iff.mp hU_open (max 0 t) hR'
    refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun s hs ↦ ?_⟩
    by_cases hsL : s < min 0 t
    · apply hB₁
      rw [Real.ball_eq_Ioo]
      exact ⟨by linarith [hs.1, min_le_left δ₁ δ₂], by linarith⟩
    · by_cases hsR : max 0 t < s
      · apply hB₂
        rw [Real.ball_eq_Ioo]
        exact ⟨by linarith, by linarith [hs.2, min_le_right δ₁ δ₂]⟩
      · exact hIcc_U ⟨le_of_not_gt hsL, le_of_not_gt hsR⟩
  let a : ℝ := min 0 t - δ / 2
  let b : ℝ := max 0 t + δ / 2
  have ha_def : a = min 0 t - δ / 2 := rfl
  have hb_def : b = max 0 t + δ / 2 := rfl
  have hIcc_ab_U : Set.Icc a b ⊆ U := fun s hs ↦
    hδ ⟨by linarith [hs.1, ha_def], by linarith [hs.2, hb_def]⟩
  have h0_ab : (0 : ℝ) ∈ Set.Ioo a b :=
    ⟨by linarith [min_le_left 0 t, ha_def], by linarith [le_max_left 0 t, hb_def]⟩
  have ht_ab : t ∈ Set.Icc a b :=
    ⟨by linarith [min_le_right 0 t, ha_def], by linarith [le_max_right 0 t, hb_def]⟩
  filter_upwards [hV_open.mem_nhds (hV_sub rfl)] with y hy
  have hball_eq : ∀ z ∈ Metric.ball (0 : E) R',
      ω.hamiltonianVectorField H z = ω.hamiltonianVectorField H' z := by
    intro z hz
    apply ω.hamiltonianVectorField_congr_of_eventuallyEq
    filter_upwards [χ.eventuallyEq_one_of_mem_ball hz] with w hw
    dsimp only [H']
    have hw1 : χ w = 1 := hw
    rw [hw1, one_mul]
  have hcurve_y : ∀ s ∈ Set.Icc a b, (s, y) ∈ W := fun s hs ↦ hUV_sub ⟨hIcc_ab_U hs, hy⟩
  have hderiv_H : ∀ s ∈ Set.Ioo a b,
      HasDerivAt (fun r ↦ hamFlow ω H r y)
        (ω.hamiltonianVectorField H' (hamFlow ω H s y)) s := by
    intro s hs
    have hsW : (s, y) ∈ W := hcurve_y s (Set.Ioo_subset_Icc_self hs)
    have hdom_eq : {r | (r, y) ∈ flowDomain (I := 𝓘(ℝ, E)) (ω.hamiltonianVectorField H)} =
        maximalIntegralCurveInterval (I := 𝓘(ℝ, E)) (ω.hamiltonianVectorField H) y := by
      ext r
      exact mem_flowDomain
    have hs_int : s ∈
        maximalIntegralCurveInterval (I := 𝓘(ℝ, E)) (ω.hamiltonianVectorField H) y := by
      have hmem : (s, y) ∈ flowDomain (I := 𝓘(ℝ, E)) (ω.hamiltonianVectorField H) := by
        simpa only [hamFlowDomain_def] using hsW.1
      exact mem_flowDomain.mp hmem
    have hdom_nhds : {r | (r, y) ∈ flowDomain (I := 𝓘(ℝ, E)) (ω.hamiltonianVectorField H)} ∈
        𝓝 s := by
      rw [hdom_eq]
      exact (isOpen_maximalIntegralCurveInterval
        (I := 𝓘(ℝ, E)) (v := ω.hamiltonianVectorField H) (x := y)).mem_nhds hs_int
    have h1 := (isMIntegralCurveOn_iff_isIntegralCurveOn
      (v := ω.hamiltonianVectorField H)).mp (isMIntegralCurveOn_flowOf hv y)
    have h2 : HasDerivAt (fun r ↦ hamFlow ω H r y)
        (ω.hamiltonianVectorField H (hamFlow ω H s y)) s := by
      have h3 := (h1 s (by rw [hdom_eq]; exact hs_int)).hasDerivAt hdom_nhds
      simpa only [hamFlow_def] using h3
    rw [hball_eq _ hsW.2] at h2
    exact h2
  have hcont_H : ContinuousOn (fun r ↦ hamFlow ω H r y) (Set.Icc a b) :=
    hcont_flow.comp (continuousOn_id.prodMk continuousOn_const) fun s hs ↦ (hcurve_y s hs).1
  have hderiv_H' : ∀ s ∈ Set.Ioo a b,
      HasDerivAt (fun r ↦ ω.hamiltonianFlow H' hK r y)
        (ω.hamiltonianVectorField H' (ω.hamiltonianFlow H' hK s y)) s :=
    fun s _ ↦ ω.hasDerivAt_hamiltonianFlow H' hK y s
  have hcont_H' : ContinuousOn (fun r ↦ ω.hamiltonianFlow H' hK r y) (Set.Icc a b) :=
    ((ω.hamiltonianFlow H' hK).continuous continuous_id continuous_const).continuousOn
  have heq_ab := ODE_solution_unique_of_mem_Icc
    (v := fun _ z ↦ ω.hamiltonianVectorField H' z) (s := fun _ ↦ Set.univ) (K := K)
    (fun _ _ ↦ hK.lipschitzOnWith) h0_ab hcont_H hderiv_H (fun _ _ ↦ trivial)
    hcont_H' hderiv_H' (fun _ _ ↦ trivial) (by simp [hamFlow_zero])
  exact heq_ab ht_ab

/-- The time-`t` maximal Hamiltonian flow of a `C²` Hamiltonian is `C¹` at every point in its
domain. -/
theorem contDiffAt_hamFlow {ω : SymplecticForm E} {H : E → ℝ} (hH : ContDiff ℝ 2 H)
    {t : ℝ} {x : E} (hx : x ∈ hamFlowSlice ω H t) :
    ContDiffAt ℝ 1 (hamFlow ω H t) x := by
  obtain ⟨H', K, hK, hH', heq⟩ := hamFlow_eventuallyEq_compactCutoff hH hx
  have hcd : ContDiff ℝ 1 (ω.hamiltonianFlow H' hK t) :=
    ω.contDiff_hamiltonianFlow_apply H' 0 hK (by simpa using hH') t
  exact hcd.contDiffAt.congr_of_eventuallyEq heq

/-- The time-`t` maximal Hamiltonian flow of a `C²` Hamiltonian is differentiable at every point
in its domain. -/
theorem differentiableAt_hamFlow {ω : SymplecticForm E} {H : E → ℝ} (hH : ContDiff ℝ 2 H)
    {t : ℝ} {x : E} (hx : x ∈ hamFlowSlice ω H t) :
    DifferentiableAt ℝ (hamFlow ω H t) x :=
  (contDiffAt_hamFlow hH hx).differentiableAt one_ne_zero

/-- **Symplecticity of the maximal Hamiltonian flow.** At every point `x ∈ hamFlowSlice ω H t`,
the derivative `DΦ_t(x)` preserves the symplectic form `ω`. -/
theorem apply_fderiv_hamFlow {ω : SymplecticForm E} {H : E → ℝ} (hH : ContDiff ℝ 2 H)
    {t : ℝ} {x : E} (hx : x ∈ hamFlowSlice ω H t) (u v : E) :
    ω (fderiv ℝ (hamFlow ω H t) x u) (fderiv ℝ (hamFlow ω H t) x v) = ω u v := by
  obtain ⟨H', K, hK, hH', heq⟩ := hamFlow_eventuallyEq_compactCutoff hH hx
  rw [heq.fderiv_eq]
  exact ω.apply_fderiv_hamiltonianFlow H' hK hH' t x u v

/-- **Unit Jacobian determinant of the maximal Hamiltonian flow.** At every point
`x ∈ hamFlowSlice ω H t`, the derivative `DΦ_t(x)` has determinant `1`. -/
theorem det_fderiv_hamFlow_eq_one {ω : SymplecticForm E} {H : E → ℝ} (hH : ContDiff ℝ 2 H)
    {t : ℝ} {x : E} (hx : x ∈ hamFlowSlice ω H t) :
    (fderiv ℝ (hamFlow ω H t) x).det = 1 := by
  obtain ⟨H', K, hK, hH', heq⟩ := hamFlow_eventuallyEq_compactCutoff hH hx
  rw [heq.fderiv_eq]
  set φ := ω.hamiltonianFlow H' hK
  have hdiff_t : DifferentiableAt ℝ (φ t) x :=
    ((ω.contDiff_hamiltonianFlow_apply H' 0 hK (by simpa using hH') t).differentiable
      one_ne_zero) x
  have hdiff_nt : DifferentiableAt ℝ (φ (-t)) (φ t x) :=
    ((ω.contDiff_hamiltonianFlow_apply H' 0 hK (by simpa using hH') (-t)).differentiable
      one_ne_zero) (φ t x)
  let e : E ≃ₗ[ℝ] E :=
    LinearEquiv.ofLinearMap (fderiv ℝ (φ t) x).toLinearMap (fderiv ℝ (φ (-t)) (φ t x)).toLinearMap
      (by
        ext v
        have h := congrArg (fun L : E →L[ℝ] E ↦ L v) (φ.fderiv_comp_neg hdiff_nt hdiff_t)
        simpa using h)
      (by
        ext v
        have h := congrArg (fun L : E →L[ℝ] E ↦ L v) (φ.fderiv_neg_comp hdiff_nt hdiff_t)
        simpa using h)
  have hsymp : SymplecticForm.IsSymplectomorphism ω ω e :=
    SymplecticForm.isSymplectomorphism_iff.mpr fun u v ↦
      ω.apply_fderiv_hamiltonianFlow H' hK hH' t x u v
  exact hsymp.det_eq_one

/-- For a `C²` Hamiltonian, the image of a measurable set inside `hamFlowSlice ω H t` under
`hamFlow ω H t` is measurable. -/
theorem measurableSet_hamFlow_image [MeasurableSpace E] [BorelSpace E]
    {ω : SymplecticForm E} {H : E → ℝ} (hH : ContDiff ℝ 2 H)
    {t : ℝ} {A : Set E} (hA : MeasurableSet A) (hsub : A ⊆ hamFlowSlice ω H t) :
    MeasurableSet (hamFlow ω H t '' A) :=
  measurable_image_of_fderivWithin hA
    (fun _ hx ↦ (differentiableAt_hamFlow hH (hsub hx)).hasFDerivAt.hasFDerivWithinAt)
    ((injOn_hamFlow hH t).mono hsub)

/-- **Liouville's theorem:** for a `C²` Hamiltonian `H`, every measurable set
`A ⊆ hamFlowSlice ω H t` satisfies `volume (Φ_t(A)) = volume A`. -/
theorem liouville_theorem [MeasurableSpace E] [BorelSpace E]
    {ω : SymplecticForm E} {H : E → ℝ} (hH : ContDiff ℝ 2 H)
    (t : ℝ) {A : Set E} (hA : MeasurableSet A) (hsub : A ⊆ hamFlowSlice ω H t) :
    volume (hamFlow ω H t '' A) = volume A := by
  have hjac := lintegral_abs_det_fderiv_eq_addHaar_image (μ := (volume : Measure E))
    (f := hamFlow ω H t) (f' := fun x ↦ fderiv ℝ (hamFlow ω H t) x) hA
    (fun _ hx ↦ (differentiableAt_hamFlow hH (hsub hx)).hasFDerivAt.hasFDerivWithinAt)
    ((injOn_hamFlow hH t).mono hsub)
  rw [← hjac]
  have hcongr : ∫⁻ x in A, ENNReal.ofReal |(fderiv ℝ (hamFlow ω H t) x).det| =
      ∫⁻ _ in A, (1 : ℝ≥0∞) := by
    refine setLIntegral_congr_fun hA fun x hx ↦ ?_
    rw [det_fderiv_hamFlow_eq_one hH (hsub hx), abs_one, ENNReal.ofReal_one]
  rw [hcongr, setLIntegral_one]

/-- When the Hamiltonian vector field of a `C²` Hamiltonian is complete, each time-`t` map
`hamFlow ω H t` is measure-preserving for Lebesgue measure. -/
theorem measurePreserving_hamFlow_of_isComplete [MeasurableSpace E] [BorelSpace E]
    {ω : SymplecticForm E} {H : E → ℝ} (hH : ContDiff ℝ 2 H)
    (hcomp : IsCompleteVectorField (I := 𝓘(ℝ, E)) (ω.hamiltonianVectorField H)) (t : ℝ) :
    MeasurePreserving (hamFlow ω H t) volume volume := by
  have hslice : ∀ s : ℝ, hamFlowSlice ω H s = Set.univ := fun s ↦ by
    ext x
    simp only [mem_hamFlowSlice_iff, hamFlowDomain_def, Set.mem_univ, iff_true]
    exact hcomp.mem_flowDomain s x
  have hcont : Continuous (hamFlow ω H t) :=
    continuous_iff_continuousAt.mpr fun x ↦
      (differentiableAt_hamFlow hH (hslice t ▸ Set.mem_univ x)).continuousAt
  refine ⟨hcont.measurable, ?_⟩
  ext A hA
  rw [Measure.map_apply hcont.measurable hA]
  have hpre : hamFlow ω H t ⁻¹' A = hamFlow ω H (-t) '' A := by
    ext x
    constructor
    · intro hx
      refine ⟨hamFlow ω H t x, hx, ?_⟩
      exact hamFlow_neg_hamFlow hH (hslice t ▸ Set.mem_univ x)
    · rintro ⟨y, hy, rfl⟩
      have hback : hamFlow ω H t (hamFlow ω H (-t) y) = y := by
        have h1 := hamFlow_neg_hamFlow hH (t := -t) (hslice (-t) ▸ Set.mem_univ y)
        rwa [neg_neg] at h1
      simpa only [Set.mem_preimage, hback] using hy
  rw [hpre]
  exact liouville_theorem hH (-t) hA (by rw [hslice]; exact Set.subset_univ A)

end Liouville

/-! ### 3. Coarea Formula (Theorem 2.2) and Differentiated Coarea Formulas -/

section Coarea

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

omit [MeasurableSpace E] [BorelSpace E] in
private lemma norm_gradient_eq_norm_fderiv' (H : E → ℝ) (x : E) :
    ‖gradient H x‖ = ‖fderiv ℝ H x‖ := by
  rw [gradient, LinearIsometryEquiv.norm_map]

omit [MeasurableSpace E] [BorelSpace E] in
private lemma enorm_gradient_eq_enorm_fderiv' (H : E → ℝ) (x : E) :
    ‖gradient H x‖ₑ = ‖fderiv ℝ H x‖ₑ := by
  rw [eNorm_eq_nnNorm, eNorm_eq_nnNorm]
  congr 1
  ext
  exact norm_gradient_eq_norm_fderiv' H x

omit [MeasurableSpace E] [BorelSpace E] in
private lemma gradient_eq_zero_iff_fderiv_eq_zero (H : E → ℝ) (x : E) :
    gradient H x = 0 ↔ fderiv ℝ H x = 0 := by
  rw [← norm_eq_zero, norm_gradient_eq_norm_fderiv', norm_eq_zero]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private lemma surjective_fderiv_of_ne_zero {H : E → ℝ} {x : E} (hx : fderiv ℝ H x ≠ 0) :
    Surjective (fderiv ℝ H x) :=
  surjective_of_ne_zero_of_finrank_eq_one (finrank_self ℝ) (f := (fderiv ℝ H x).toLinearMap)
    ((ContinuousLinearMap.coe_injective.ne_iff' ContinuousLinearMap.toLinearMap_zero).2 hx)

private lemma ae_euclideanHausdorffMeasure_critical_inter_fiber_eq_zero {H : E → ℝ}
    (hH : Differentiable ℝ H) (hdim : 1 ≤ finrank ℝ E) :
    ∀ᵐ E₀ : ℝ ∂volume,
      μHE[finrank ℝ E - 1] ({x | fderiv ℝ H x = 0} ∩ H ⁻¹' {E₀}) = 0 := by
  have h := Measure.ae_euclideanHausdorffMeasure_inter_preimage_eq_zero_of_hasFDerivWithinAt_zero
    (E := E) (F := ℝ) (volume : Measure ℝ) (f := H) (s := {x | fderiv ℝ H x = 0})
    (fun x hx ↦ by
      have h0 : fderiv ℝ H x = 0 := hx
      exact (h0 ▸ (hH x).hasFDerivAt).hasFDerivWithinAt)
    (by simpa only [finrank_self] using hdim)
  simpa only [finrank_self] using h

private lemma subsingleton_preimage_eq_empty_of_crit_null {H : E → ℝ}
    (hsub : Subsingleton E) {S : Set E}
    (hcrit : volume (S ∩ {x | gradient H x = 0}) = 0) : S = ∅ := by
  by_contra hne
  obtain ⟨x, hx⟩ := Set.nonempty_iff_ne_empty.mpr hne
  have hgrad : gradient H x = 0 := Subsingleton.elim _ _
  have hmem : x ∈ S ∩ {y | gradient H y = 0} := ⟨hx, hgrad⟩
  have huniv : S ∩ {y | gradient H y = 0} = Set.univ := by
    ext y
    simp only [Set.mem_univ, iff_true]
    rwa [Subsingleton.elim y x]
  rw [huniv] at hcrit
  have hne_zero : volume (Set.univ : Set E) ≠ 0 :=
    IsOpenPosMeasure.open_pos Set.univ isOpen_univ ⟨x, Set.mem_univ x⟩
  exact hne_zero hcrit

private lemma restrict_levelSet_ae_eq_regular {H : E → ℝ} (hH : Differentiable ℝ H)
    (hdim : 1 ≤ finrank ℝ E) :
    ∀ᵐ E₀ : ℝ ∂volume,
      μHE[finrank ℝ E - 1].restrict ({x | fderiv ℝ H x ≠ 0} ∩ H ⁻¹' {E₀}) =
        μHE[finrank ℝ E - 1].restrict (H ⁻¹' {E₀}) := by
  filter_upwards [ae_euclideanHausdorffMeasure_critical_inter_fiber_eq_zero hH hdim] with E₀ hnull
  refine Measure.restrict_congr_set ?_
  rw [ae_eq_set]
  refine ⟨?_, ?_⟩
  · simp [Set.sdiff_eq_empty.mpr Set.inter_subset_right]
  · have hsub : H ⁻¹' {E₀} \ ({x | fderiv ℝ H x ≠ 0} ∩ H ⁻¹' {E₀}) =
        {x | fderiv ℝ H x = 0} ∩ H ⁻¹' {E₀} := by
      ext x
      simp [Set.mem_sdiff, Set.mem_inter_iff, and_comm]
    rw [hsub]
    exact hnull

/-- **Extended-nonnegative coarea formula in terms of `unnormMicrocanonicalMeasure`.**
If `H` is differentiable, `I` is measurable, and the critical set inside `H⁻¹(I)` has Lebesgue
measure zero, then for every measurable `g : E → ℝ≥0∞`,
`∫⁻ x in H⁻¹(I), g x = ∫⁻ E₀ in I, ∫⁻ x in H⁻¹({E₀}), g x ∂unnormMicrocanonicalMeasure H E₀`. -/
theorem coarea_formula_lintegral {H : E → ℝ} (hH : Differentiable ℝ H)
    {I : Set ℝ} (hI : MeasurableSet I)
    (hcrit : volume (H ⁻¹' I ∩ {x | gradient H x = 0}) = 0)
    {g : E → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ x in H ⁻¹' I, g x =
      ∫⁻ E₀ in I, ∫⁻ x in H ⁻¹' {E₀}, g x ∂unnormMicrocanonicalMeasure H E₀ := by
  by_cases hdim : 1 ≤ finrank ℝ E
  · set R : Set E := {x | fderiv ℝ H x ≠ 0}
    have hR : MeasurableSet R :=
      (measurableSet_singleton 0).compl.preimage (measurable_fderiv ℝ H)
    have hHI : MeasurableSet (H ⁻¹' I) := hI.preimage hH.continuous.measurable
    have hcrit' : volume (H ⁻¹' I ∩ Rᶜ) = 0 := by
      have heq : Rᶜ = {x | gradient H x = 0} := by
        ext x
        simp only [R, mem_compl_iff, mem_ofPred_eq, not_not, gradient_eq_zero_iff_fderiv_eq_zero]
      rwa [heq]
    have hae_set : (H ⁻¹' I ∩ R : Set E) =ᵐ[volume] H ⁻¹' I := by
      rw [ae_eq_set]
      refine ⟨?_, ?_⟩
      · simp [Set.sdiff_eq_empty.mpr Set.inter_subset_left]
      · have hsub : H ⁻¹' I \ (H ⁻¹' I ∩ R) = H ⁻¹' I ∩ Rᶜ := by
          ext x
          simp [Set.mem_inter_iff]
        rw [hsub]
        exact hcrit'
    let w : E → ℝ≥0∞ := (H ⁻¹' I ∩ R).indicator fun x ↦ g x * ‖fderiv ℝ H x‖ₑ⁻¹
    have hw : Measurable w := (hg.mul (measurable_fderiv ℝ H).eNorm.inv).indicator (hHI.inter hR)
    have hcoarea := lintegral_normDet_adjoint_fderiv_mul_eq_lintegral_setLIntegral_fiber
      (f := H) hR.nullMeasurableSet (fun x _ ↦ hH x)
      (fun _ hx ↦ surjective_fderiv_of_ne_zero hx) hw
    rw [finrank_self] at hcoarea
    have hlhs : ∫⁻ x in R, ENNReal.ofReal (fderiv ℝ H x).adjoint.normDet * w x =
        ∫⁻ x in H ⁻¹' I, g x := by
      rw [← setLIntegral_congr hae_set]
      have h1 : ∫⁻ x in R, ENNReal.ofReal (fderiv ℝ H x).adjoint.normDet * w x =
          ∫⁻ x in R, (H ⁻¹' I ∩ R).indicator g x := by
        refine setLIntegral_congr_fun hR fun x hx ↦ ?_
        have hxne : fderiv ℝ H x ≠ 0 := hx
        dsimp only [w]
        by_cases hxI : x ∈ H ⁻¹' I ∩ R
        · rw [indicator_of_mem hxI, indicator_of_mem hxI,
            ContinuousLinearMap.normDet_adjoint_eq_norm, ofReal_norm, ← mul_assoc,
            mul_comm ‖fderiv ℝ H x‖ₑ (g x), mul_assoc,
            ENNReal.mul_inv_cancel (by simpa [eNorm_eq_nnNorm] using hxne) eNorm_ne_top,
            mul_one]
        · rw [indicator_of_notMem hxI, indicator_of_notMem hxI, mul_zero]
      rw [h1, lintegral_indicator (hHI.inter hR), Measure.restrict_restrict (hHI.inter hR)]
      congr 1
      ext x
      simp
    have hrhs_ind : ∫⁻ E₀, ∫⁻ x in R ∩ H ⁻¹' {E₀}, w x ∂μHE[finrank ℝ E - 1] =
        ∫⁻ E₀ in I, ∫⁻ x in R ∩ H ⁻¹' {E₀}, g x * ‖fderiv ℝ H x‖ₑ⁻¹
          ∂μHE[finrank ℝ E - 1] := by
      rw [← lintegral_indicator hI]
      refine lintegral_congr fun E₀ ↦ ?_
      have hfib : MeasurableSet (R ∩ H ⁻¹' {E₀}) :=
        hR.inter ((measurableSet_singleton E₀).preimage hH.continuous.measurable)
      dsimp only [w]
      by_cases hE₀ : E₀ ∈ I
      · rw [indicator_of_mem hE₀]
        refine setLIntegral_congr_fun hfib fun x hx ↦ ?_
        have hHx : H x = E₀ := hx.2
        have hxI : x ∈ H ⁻¹' I ∩ R := ⟨by rwa [mem_preimage, hHx], hx.1⟩
        exact indicator_of_mem hxI _
      · rw [indicator_of_notMem hE₀]
        refine (setLIntegral_congr_fun hfib fun x hx ↦ ?_).trans lintegral_zero
        have hHx : H x = E₀ := hx.2
        have hxI : x ∉ H ⁻¹' I ∩ R := fun h' ↦ hE₀ (hHx ▸ h'.1)
        exact indicator_of_notMem hxI _
    rw [hlhs, hrhs_ind] at hcoarea
    rw [hcoarea]
    refine lintegral_congr_ae ?_
    filter_upwards [ae_restrict_of_ae (restrict_levelSet_ae_eq_regular hH hdim)] with E₀ hrest
    rw [hrest, unnormMicrocanonicalMeasure_def]
    have hE₀m : MeasurableSet (H ⁻¹' {E₀}) :=
      (measurableSet_singleton E₀).preimage hH.continuous.measurable
    have hdens : Measurable (fun x : E ↦ ‖gradient H x‖ₑ⁻¹) := by
      have : (fun x : E ↦ ‖gradient H x‖ₑ⁻¹) = fun x ↦ ‖fderiv ℝ H x‖ₑ⁻¹ :=
        funext fun x ↦ by rw [enorm_gradient_eq_enorm_fderiv']
      rw [this]
      exact (measurable_fderiv ℝ H).eNorm.inv
    rw [setLIntegral_withDensity_eq_setLIntegral_mul _ hdens hg hE₀m,
      Measure.restrict_restrict hE₀m, Set.inter_self]
    refine lintegral_congr fun x ↦ ?_
    simp only [Pi.mul_apply, enorm_gradient_eq_enorm_fderiv', mul_comm]
  · have hrank : finrank ℝ E = 0 := by omega
    have hsub : Subsingleton E := Module.finrank_zero_iff.mp hrank
    have hempty : H ⁻¹' I = ∅ := subsingleton_preimage_eq_empty_of_crit_null hsub hcrit
    rw [hempty, setLIntegral_empty]
    symm
    have hzero : ∀ E₀ ∈ I,
        ∫⁻ x in H ⁻¹' {E₀}, g x ∂unnormMicrocanonicalMeasure H E₀ = 0 := by
      intro E₀ hE₀
      have hfib_empty : H ⁻¹' {E₀} = ∅ := by
        ext x
        simp only [mem_preimage, mem_singleton_iff, mem_empty_iff_false, iff_false]
        intro hx
        have : x ∈ H ⁻¹' I := by rwa [mem_preimage, hx]
        rw [hempty] at this
        exact this
      rw [hfib_empty, setLIntegral_empty]
    rw [setLIntegral_congr_fun hI hzero, lintegral_zero]

/-- **Set version of the coarea formula.** If `H` is differentiable, `I` and `A` are measurable,
and the critical points in `A ∩ H⁻¹(I)` have Lebesgue measure zero, then
`volume (A ∩ H⁻¹(I)) = ∫⁻ E₀ in I, unnormMicrocanonicalMeasure H E₀ A`. -/
theorem coarea_formula_measure {H : E → ℝ} (hH : Differentiable ℝ H)
    {I : Set ℝ} (hI : MeasurableSet I) {A : Set E} (hA : MeasurableSet A)
    (hcrit : volume (A ∩ H ⁻¹' I ∩ {x | gradient H x = 0}) = 0) :
    volume (A ∩ H ⁻¹' I) = ∫⁻ E₀ in I, unnormMicrocanonicalMeasure H E₀ A := by
  by_cases hdim : 1 ≤ finrank ℝ E
  · set R : Set E := {x | fderiv ℝ H x ≠ 0}
    have hR : MeasurableSet R :=
      (measurableSet_singleton 0).compl.preimage (measurable_fderiv ℝ H)
    have hHI : MeasurableSet (H ⁻¹' I) := hI.preimage hH.continuous.measurable
    have hAHI : MeasurableSet (A ∩ H ⁻¹' I) := hA.inter hHI
    have hcrit' : volume ((A ∩ H ⁻¹' I) ∩ Rᶜ) = 0 := by
      have heq : Rᶜ = {x | gradient H x = 0} := by
        ext x
        simp only [R, mem_compl_iff, mem_ofPred_eq, not_not, gradient_eq_zero_iff_fderiv_eq_zero]
      rwa [heq]
    have hae_set : ((A ∩ H ⁻¹' I) ∩ R : Set E) =ᵐ[volume] A ∩ H ⁻¹' I := by
      rw [ae_eq_set]
      refine ⟨?_, ?_⟩
      · simp [Set.sdiff_eq_empty.mpr Set.inter_subset_left]
      · have hsub : (A ∩ H ⁻¹' I) \ ((A ∩ H ⁻¹' I) ∩ R) = (A ∩ H ⁻¹' I) ∩ Rᶜ := by
          ext x
          simp [Set.mem_inter_iff]
        rw [hsub]
        exact hcrit'
    let w : E → ℝ≥0∞ := (A ∩ H ⁻¹' I ∩ R).indicator fun x ↦ ‖fderiv ℝ H x‖ₑ⁻¹
    have hw : Measurable w := (measurable_fderiv ℝ H).eNorm.inv.indicator (hAHI.inter hR)
    have hcoarea := lintegral_normDet_adjoint_fderiv_mul_eq_lintegral_setLIntegral_fiber
      (f := H) hR.nullMeasurableSet (fun x _ ↦ hH x)
      (fun _ hx ↦ surjective_fderiv_of_ne_zero hx) hw
    rw [finrank_self] at hcoarea
    have hlhs : ∫⁻ x in R, ENNReal.ofReal (fderiv ℝ H x).adjoint.normDet * w x =
        volume (A ∩ H ⁻¹' I) := by
      rw [← measure_congr hae_set]
      have h1 : ∫⁻ x in R, ENNReal.ofReal (fderiv ℝ H x).adjoint.normDet * w x =
          ∫⁻ x in R, (A ∩ H ⁻¹' I ∩ R).indicator 1 x := by
        refine setLIntegral_congr_fun hR fun x hx ↦ ?_
        have hxne : fderiv ℝ H x ≠ 0 := hx
        dsimp only [w]
        by_cases hxA : x ∈ A ∩ H ⁻¹' I ∩ R
        · rw [indicator_of_mem hxA, indicator_of_mem hxA, Pi.one_apply,
            ContinuousLinearMap.normDet_adjoint_eq_norm, ofReal_norm,
            ENNReal.mul_inv_cancel (by simpa [eNorm_eq_nnNorm] using hxne) eNorm_ne_top]
        · rw [indicator_of_notMem hxA, indicator_of_notMem hxA, mul_zero]
      rw [h1, lintegral_indicator_one (hAHI.inter hR),
        Measure.restrict_apply (hAHI.inter hR), Set.inter_assoc, Set.inter_self]
    have hrhs_ind : ∫⁻ E₀, ∫⁻ x in R ∩ H ⁻¹' {E₀}, w x ∂μHE[finrank ℝ E - 1] =
        ∫⁻ E₀ in I, ∫⁻ x in R ∩ H ⁻¹' {E₀}, A.indicator (fun x ↦ ‖fderiv ℝ H x‖ₑ⁻¹) x
          ∂μHE[finrank ℝ E - 1] := by
      rw [← lintegral_indicator hI]
      refine lintegral_congr fun E₀ ↦ ?_
      have hfib : MeasurableSet (R ∩ H ⁻¹' {E₀}) :=
        hR.inter ((measurableSet_singleton E₀).preimage hH.continuous.measurable)
      dsimp only [w]
      by_cases hE₀ : E₀ ∈ I
      · rw [indicator_of_mem hE₀]
        refine setLIntegral_congr_fun hfib fun x hx ↦ ?_
        have hHx : H x = E₀ := hx.2
        by_cases hxA : x ∈ A
        · have hx' : x ∈ A ∩ H ⁻¹' I ∩ R := ⟨⟨hxA, by rwa [mem_preimage, hHx]⟩, hx.1⟩
          rw [indicator_of_mem hx', indicator_of_mem hxA]
        · have hx' : x ∉ A ∩ H ⁻¹' I ∩ R := fun h' ↦ hxA h'.1.1
          rw [indicator_of_notMem hx', indicator_of_notMem hxA]
      · rw [indicator_of_notMem hE₀]
        refine (setLIntegral_congr_fun hfib fun x hx ↦ ?_).trans lintegral_zero
        have hHx : H x = E₀ := hx.2
        have hx' : x ∉ A ∩ H ⁻¹' I ∩ R := fun h' ↦ hE₀ (hHx ▸ h'.1.2)
        exact indicator_of_notMem hx' _
    rw [hlhs, hrhs_ind] at hcoarea
    rw [hcoarea]
    refine lintegral_congr_ae ?_
    filter_upwards [ae_restrict_of_ae (restrict_levelSet_ae_eq_regular hH hdim)] with E₀ hrest
    rw [hrest, lintegral_indicator hA, Measure.restrict_restrict hA,
      unnormMicrocanonicalMeasure_apply_fderiv H E₀ hA]
  · have hrank : finrank ℝ E = 0 := by omega
    have hsub : Subsingleton E := Module.finrank_zero_iff.mp hrank
    have hempty : A ∩ H ⁻¹' I = ∅ := subsingleton_preimage_eq_empty_of_crit_null hsub hcrit
    rw [hempty, measure_empty]
    symm
    have hzero : ∀ E₀ ∈ I, unnormMicrocanonicalMeasure H E₀ A = 0 := by
      intro E₀ hE₀
      rw [unnormMicrocanonicalMeasure_apply H E₀ hA]
      have hfib_empty : A ∩ H ⁻¹' {E₀} = ∅ := by
        ext x
        simp only [mem_inter_iff, mem_preimage, mem_singleton_iff, mem_empty_iff_false, iff_false]
        rintro ⟨hxA, hxE⟩
        have : x ∈ A ∩ H ⁻¹' I := ⟨hxA, by rwa [mem_preimage, hxE]⟩
        rw [hempty] at this
        exact this
      rw [hfib_empty, setLIntegral_empty]
    rw [setLIntegral_congr_fun hI hzero, lintegral_zero]

/-- **Nullity of regular energy level sets:** if `H` is differentiable and `∇H ≠ 0` everywhere on
`H⁻¹({E₀})`, then `volume (H⁻¹({E₀})) = 0`. -/
theorem volume_levelSet_eq_zero {H : E → ℝ} (hH : Differentiable ℝ H) {E₀ : ℝ}
    (hreg : ∀ x ∈ H ⁻¹' {E₀}, gradient H x ≠ 0) :
    volume (H ⁻¹' {E₀}) = 0 := by
  have hcrit : volume (Set.univ ∩ H ⁻¹' {E₀} ∩ {x | gradient H x = 0}) = 0 := by
    have hempty : Set.univ ∩ H ⁻¹' {E₀} ∩ {x | gradient H x = 0} = ∅ := by
      ext x
      simp only [mem_inter_iff, mem_univ, true_and, mem_ofPred_eq, mem_empty_iff_false, iff_false]
      rintro ⟨hxE, hx0⟩
      exact hreg x hxE hx0
    rw [hempty, measure_empty]
  have h := coarea_formula_measure hH (measurableSet_singleton E₀) MeasurableSet.univ hcrit
  rw [Set.univ_inter] at h
  rw [h, Measure.restrict_singleton, measure_singleton, zero_smul, lintegral_zero_measure]

/-- Auxiliary nonnegative real coarea formula on `H⁻¹([a, b])`: fiber integrability, outer
integrability, and the equality of integrals for a nonnegative measurable function. -/
private lemma coarea_formula_nonneg {H : E → ℝ} (hH : Differentiable ℝ H) {a b : ℝ} (hab : a ≤ b)
    (hcrit : volume (H ⁻¹' Set.Icc a b ∩ {x | gradient H x = 0}) = 0)
    {g : E → ℝ≥0} (hg : Measurable g)
    (hg_int : IntegrableOn (fun x ↦ (g x : ℝ)) (H ⁻¹' Set.Icc a b) volume) :
    (∀ᵐ E₀ ∂volume.restrict (Set.Icc a b),
      IntegrableOn (fun x ↦ (g x : ℝ) / ‖gradient H x‖) (H ⁻¹' {E₀}) μHE[finrank ℝ E - 1]) ∧
    IntervalIntegrable
      (fun E₀ ↦ ∫ x in H ⁻¹' {E₀}, (g x : ℝ) / ‖gradient H x‖ ∂μHE[finrank ℝ E - 1])
      volume a b ∧
    ∫ x in H ⁻¹' Set.Icc a b, (g x : ℝ) =
      ∫ E₀ in a..b, ∫ x in H ⁻¹' {E₀}, (g x : ℝ) / ‖gradient H x‖ ∂μHE[finrank ℝ E - 1] := by
  by_cases hdim : 1 ≤ finrank ℝ E
  · set R : Set E := {x | fderiv ℝ H x ≠ 0}
    have hR : MeasurableSet R :=
      (measurableSet_singleton 0).compl.preimage (measurable_fderiv ℝ H)
    have hHI : MeasurableSet (H ⁻¹' Set.Icc a b) :=
      measurableSet_Icc.preimage hH.continuous.measurable
    have hcrit' : volume (H ⁻¹' Set.Icc a b ∩ Rᶜ) = 0 := by
      have heq : Rᶜ = {x | gradient H x = 0} := by
        ext x
        simp only [R, mem_compl_iff, mem_ofPred_eq, not_not, gradient_eq_zero_iff_fderiv_eq_zero]
      rwa [heq]
    have hae_set : (H ⁻¹' Set.Icc a b ∩ R : Set E) =ᵐ[volume] H ⁻¹' Set.Icc a b := by
      rw [ae_eq_set]
      refine ⟨?_, ?_⟩
      · simp [Set.sdiff_eq_empty.mpr Set.inter_subset_left]
      · have hsub : H ⁻¹' Set.Icc a b \ (H ⁻¹' Set.Icc a b ∩ R) = H ⁻¹' Set.Icc a b ∩ Rᶜ := by
          ext x
          simp [Set.mem_inter_iff]
        rw [hsub]
        exact hcrit'
    let w : E → ℝ≥0 :=
      (H ⁻¹' Set.Icc a b ∩ R).indicator fun x ↦ g x / ‖fderiv ℝ H x‖₊
    have hw_meas : Measurable w :=
      (hg.div (measurable_fderiv ℝ H).nnNorm).indicator (hHI.inter hR)
    have hprod_eq : ∀ x ∈ R,
        (fderiv ℝ H x).adjoint.normDet * (w x : ℝ) =
          (H ⁻¹' Set.Icc a b ∩ R).indicator (fun y ↦ (g y : ℝ)) x := by
      intro x hx
      dsimp only [w]
      by_cases hxI : x ∈ H ⁻¹' Set.Icc a b ∩ R
      · rw [indicator_of_mem hxI, indicator_of_mem hxI,
          ContinuousLinearMap.normDet_adjoint_eq_norm, NNReal.coe_div, coe_nnNorm,
          mul_div_cancel₀ _ (norm_ne_zero_iff.mpr hx)]
      · rw [indicator_of_notMem hxI, indicator_of_notMem hxI, NNReal.coe_zero, mul_zero]
    have hw_int : IntegrableOn (fun x ↦ (fderiv ℝ H x).adjoint.normDet * (w x : ℝ)) R volume := by
      have hint_ind : IntegrableOn
          ((H ⁻¹' Set.Icc a b ∩ R).indicator (fun y ↦ (g y : ℝ))) R volume := by
        have h1 : IntegrableOn (fun y ↦ (g y : ℝ)) (H ⁻¹' Set.Icc a b ∩ R) volume :=
          hg_int.mono_set Set.inter_subset_left
        exact (h1.integrable_indicator (hHI.inter hR)).integrableOn
      exact hint_ind.congr_fun (fun x hx ↦ (hprod_eq x hx).symm) hR
    have hfiber_raw := ae_integrableOn_fiber_of_integrable_normDet_adjoint_fderiv_mul
      (f := H) hR.nullMeasurableSet (fun x _ ↦ hH x)
      (fun _ hx ↦ surjective_fderiv_of_ne_zero hx) hw_meas hw_int
    have houter_raw := integrable_setIntegral_fiber_of_integrable_normDet_adjoint_fderiv_mul
      (f := H) hR.nullMeasurableSet (fun x _ ↦ hH x)
      (fun _ hx ↦ surjective_fderiv_of_ne_zero hx) hw_meas hw_int
    have hcoarea := integral_normDet_adjoint_fderiv_mul_eq_integral_setIntegral_fiber
      (f := H) hR.nullMeasurableSet (fun x _ ↦ hH x)
      (fun _ hx ↦ surjective_fderiv_of_ne_zero hx) hw_meas hw_int
    rw [finrank_self] at hfiber_raw houter_raw hcoarea
    have hw_fiber_eq : ∀ E₀ ∈ Set.Icc a b, ∀ x ∈ R ∩ H ⁻¹' {E₀},
        (w x : ℝ) = (g x : ℝ) / ‖gradient H x‖ := by
      intro E₀ hE₀ x hx
      have hHx : H x = E₀ := hx.2
      have hxI : x ∈ H ⁻¹' Set.Icc a b ∩ R := ⟨by rwa [mem_preimage, hHx], hx.1⟩
      dsimp only [w]
      rw [indicator_of_mem hxI, NNReal.coe_div, coe_nnNorm, norm_gradient_eq_norm_fderiv']
    have hw_fiber_zero : ∀ E₀ ∉ Set.Icc a b, ∀ x ∈ R ∩ H ⁻¹' {E₀}, (w x : ℝ) = 0 := by
      intro E₀ hE₀ x hx
      have hHx : H x = E₀ := hx.2
      have hxI : x ∉ H ⁻¹' Set.Icc a b ∩ R := fun h' ↦ hE₀ (hHx ▸ h'.1)
      dsimp only [w]
      rw [indicator_of_notMem hxI, NNReal.coe_zero]
    have hfiber : ∀ᵐ E₀ ∂volume.restrict (Set.Icc a b),
        IntegrableOn (fun x ↦ (g x : ℝ) / ‖gradient H x‖) (H ⁻¹' {E₀})
          μHE[finrank ℝ E - 1] := by
      rw [ae_restrict_iff' measurableSet_Icc]
      filter_upwards [hfiber_raw, restrict_levelSet_ae_eq_regular hH hdim] with E₀ hE₀_int hrest hE₀
      have hfib : MeasurableSet (R ∩ H ⁻¹' {E₀}) :=
        hR.inter ((measurableSet_singleton E₀).preimage hH.continuous.measurable)
      have h1 : IntegrableOn (fun x ↦ (g x : ℝ) / ‖gradient H x‖) (R ∩ H ⁻¹' {E₀})
          μHE[finrank ℝ E - 1] :=
        hE₀_int.congr_fun (hw_fiber_eq E₀ hE₀) hfib
      rwa [IntegrableOn, hrest] at h1
    have houter_ae : (fun E₀ ↦ ∫ x in R ∩ H ⁻¹' {E₀}, (w x : ℝ) ∂μHE[finrank ℝ E - 1]) =ᵐ[volume]
        (Set.Icc a b).indicator
          (fun E₀ ↦ ∫ x in H ⁻¹' {E₀}, (g x : ℝ) / ‖gradient H x‖ ∂μHE[finrank ℝ E - 1]) := by
      filter_upwards [restrict_levelSet_ae_eq_regular hH hdim] with E₀ hrest
      have hfib : MeasurableSet (R ∩ H ⁻¹' {E₀}) :=
        hR.inter ((measurableSet_singleton E₀).preimage hH.continuous.measurable)
      by_cases hE₀ : E₀ ∈ Set.Icc a b
      · rw [indicator_of_mem hE₀, setIntegral_congr_fun hfib (hw_fiber_eq E₀ hE₀), hrest]
      · rw [indicator_of_notMem hE₀, setIntegral_congr_fun hfib (hw_fiber_zero E₀ hE₀),
          integral_zero]
    have houter_ind : Integrable
        ((Set.Icc a b).indicator
          (fun E₀ ↦ ∫ x in H ⁻¹' {E₀}, (g x : ℝ) / ‖gradient H x‖ ∂μHE[finrank ℝ E - 1]))
        volume :=
      houter_raw.congr houter_ae
    have houter_Icc : IntegrableOn
        (fun E₀ ↦ ∫ x in H ⁻¹' {E₀}, (g x : ℝ) / ‖gradient H x‖ ∂μHE[finrank ℝ E - 1])
        (Set.Icc a b) volume :=
      (integrable_indicator_iff measurableSet_Icc).mp houter_ind
    have houter_int : IntervalIntegrable
        (fun E₀ ↦ ∫ x in H ⁻¹' {E₀}, (g x : ℝ) / ‖gradient H x‖ ∂μHE[finrank ℝ E - 1])
        volume a b :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr houter_Icc
    have hlhs : ∫ x in R, (fderiv ℝ H x).adjoint.normDet * (w x : ℝ) =
        ∫ x in H ⁻¹' Set.Icc a b, (g x : ℝ) := by
      rw [setIntegral_congr_fun hR hprod_eq, integral_indicator (hHI.inter hR),
        Measure.restrict_restrict (hHI.inter hR)]
      have hset : (H ⁻¹' Set.Icc a b ∩ R) ∩ R = H ⁻¹' Set.Icc a b ∩ R := by
        rw [Set.inter_assoc, Set.inter_self]
      rw [hset]
      exact setIntegral_congr_set hae_set
    have hrhs : ∫ E₀, ∫ x in R ∩ H ⁻¹' {E₀}, (w x : ℝ) ∂μHE[finrank ℝ E - 1] =
        ∫ E₀ in a..b, ∫ x in H ⁻¹' {E₀}, (g x : ℝ) / ‖gradient H x‖ ∂μHE[finrank ℝ E - 1] := by
      rw [integral_congr_ae houter_ae, integral_indicator measurableSet_Icc,
        intervalIntegral.integral_of_le hab]
      exact setIntegral_congr_set Ioc_ae_eq_Icc.symm
    rw [hlhs, hrhs] at hcoarea
    exact ⟨hfiber, houter_int, hcoarea⟩
  · have hrank : finrank ℝ E = 0 := by omega
    have hsub : Subsingleton E := Module.finrank_zero_iff.mp hrank
    have hempty : H ⁻¹' Set.Icc a b = ∅ := subsingleton_preimage_eq_empty_of_crit_null hsub hcrit
    have hfib_empty : ∀ E₀ ∈ Set.Icc a b, H ⁻¹' {E₀} = ∅ := by
      intro E₀ hE₀
      ext x
      simp only [mem_preimage, mem_singleton_iff, mem_empty_iff_false, iff_false]
      intro hx
      have : x ∈ H ⁻¹' Set.Icc a b := by rwa [mem_preimage, hx]
      rw [hempty] at this
      exact this
    have hzero_on : EqOn
        (fun E₀ ↦ ∫ x in H ⁻¹' {E₀}, (g x : ℝ) / ‖gradient H x‖ ∂μHE[finrank ℝ E - 1])
        (fun _ ↦ (0 : ℝ)) (Set.Icc a b) := by
      intro E₀ hE₀
      simp [hfib_empty E₀ hE₀]
    refine ⟨?_, ?_, ?_⟩
    · rw [ae_restrict_iff' measurableSet_Icc]
      exact Eventually.of_forall fun E₀ hE₀ ↦ by simp [hfib_empty E₀ hE₀]
    · rw [intervalIntegrable_iff_integrableOn_Icc_of_le hab]
      exact (integrableOn_zero (μ := volume) (s := Set.Icc a b)).congr_fun
        (fun E₀ hE₀ ↦ (hzero_on hE₀).symm) measurableSet_Icc
    · rw [hempty, setIntegral_empty, intervalIntegral.integral_of_le hab,
        setIntegral_congr_fun measurableSet_Ioc (fun E₀ hE₀ ↦ hzero_on (Ioc_subset_Icc_self hE₀)),
        integral_zero]

/-- Combined signed real coarea formula on `H⁻¹([a, b])` by splitting `f = f⁺ - f⁻`. -/
private lemma coarea_formula_signed {H : E → ℝ} (hH : Differentiable ℝ H) {a b : ℝ} (hab : a ≤ b)
    (hcrit : volume (H ⁻¹' Set.Icc a b ∩ {x | gradient H x = 0}) = 0)
    {f : E → ℝ} (hf_meas : Measurable f)
    (hf_int : IntegrableOn f (H ⁻¹' Set.Icc a b) volume) :
    (∀ᵐ E₀ ∂volume.restrict (Set.Icc a b),
      IntegrableOn (fun x ↦ f x / ‖gradient H x‖) (H ⁻¹' {E₀}) μHE[finrank ℝ E - 1]) ∧
    IntervalIntegrable
      (fun E₀ ↦ ∫ x in H ⁻¹' {E₀}, f x / ‖gradient H x‖ ∂μHE[finrank ℝ E - 1])
      volume a b ∧
    ∫ x in H ⁻¹' Set.Icc a b, f x =
      ∫ E₀ in a..b, ∫ x in H ⁻¹' {E₀}, f x / ‖gradient H x‖ ∂μHE[finrank ℝ E - 1] := by
  let gpos : E → ℝ≥0 := fun x ↦ Real.toNNReal (f x)
  let gneg : E → ℝ≥0 := fun x ↦ Real.toNNReal (-f x)
  have hgp_m : Measurable gpos := hf_meas.real_toNNReal
  have hgn_m : Measurable gneg := hf_meas.neg.real_toNNReal
  have hgp_i : IntegrableOn (fun x ↦ (gpos x : ℝ)) (H ⁻¹' Set.Icc a b) volume := by
    rw [IntegrableOn]
    simpa only [gpos, Real.coe_toNNReal'] using hf_int.pos_part
  have hgn_i : IntegrableOn (fun x ↦ (gneg x : ℝ)) (H ⁻¹' Set.Icc a b) volume := by
    rw [IntegrableOn]
    have hneg : Integrable (fun x ↦ -f x) (volume.restrict (H ⁻¹' Set.Icc a b)) := hf_int.neg
    simpa only [gneg, Real.coe_toNNReal'] using hneg.pos_part
  obtain ⟨hp_fib, hp_out, hp_eq⟩ := coarea_formula_nonneg hH hab hcrit hgp_m hgp_i
  obtain ⟨hn_fib, hn_out, hn_eq⟩ := coarea_formula_nonneg hH hab hcrit hgn_m hgn_i
  have hf_split : ∀ x, f x = (gpos x : ℝ) - (gneg x : ℝ) := fun x ↦ by
    dsimp only [gpos, gneg]
    rw [Real.coe_toNNReal', Real.coe_toNNReal', max_zero_sub_max_neg_zero_eq_self]
  refine ⟨?_, ?_, ?_⟩
  · filter_upwards [hp_fib, hn_fib] with E₀ hpE hnE
    refine (hpE.sub hnE).congr (Eventually.of_forall fun x ↦ ?_)
    dsimp only [Pi.sub_apply]
    rw [← sub_div, ← hf_split x]
  · refine (hp_out.sub hn_out).congr_ae ?_
    rw [uIoc_of_le hab]
    have hsub := ae_restrict_of_ae_restrict_of_subset Ioc_subset_Icc_self (hp_fib.and hn_fib)
    filter_upwards [hsub] with E₀ ⟨hpE, hnE⟩
    rw [← integral_sub hpE hnE]
    refine setIntegral_congr_fun ((measurableSet_singleton E₀).preimage hH.continuous.measurable)
      fun x _ ↦ ?_
    rw [← sub_div, ← hf_split x]
  · calc
      ∫ x in H ⁻¹' Set.Icc a b, f x
          = ∫ x in H ⁻¹' Set.Icc a b, ((gpos x : ℝ) - (gneg x : ℝ)) := by
            refine setIntegral_congr_fun (measurableSet_Icc.preimage hH.continuous.measurable)
              fun x _ ↦ hf_split x
      _ = (∫ x in H ⁻¹' Set.Icc a b, (gpos x : ℝ)) -
            ∫ x in H ⁻¹' Set.Icc a b, (gneg x : ℝ) :=
            integral_sub hgp_i hgn_i
      _ = (∫ E₀ in a..b,
              ∫ x in H ⁻¹' {E₀}, (gpos x : ℝ) / ‖gradient H x‖ ∂μHE[finrank ℝ E - 1]) -
            ∫ E₀ in a..b,
              ∫ x in H ⁻¹' {E₀}, (gneg x : ℝ) / ‖gradient H x‖ ∂μHE[finrank ℝ E - 1] := by
            rw [hp_eq, hn_eq]
      _ = ∫ E₀ in a..b,
            ((∫ x in H ⁻¹' {E₀}, (gpos x : ℝ) / ‖gradient H x‖ ∂μHE[finrank ℝ E - 1]) -
              ∫ x in H ⁻¹' {E₀}, (gneg x : ℝ) / ‖gradient H x‖ ∂μHE[finrank ℝ E - 1]) :=
            (intervalIntegral.integral_sub hp_out hn_out).symm
      _ = ∫ E₀ in a..b, ∫ x in H ⁻¹' {E₀}, f x / ‖gradient H x‖ ∂μHE[finrank ℝ E - 1] := by
            refine intervalIntegral.integral_congr_ae ?_
            rw [uIoc_of_le hab]
            have hsub :=
              ae_restrict_of_ae_restrict_of_subset Ioc_subset_Icc_self (hp_fib.and hn_fib)
            rw [ae_restrict_iff' measurableSet_Ioc] at hsub
            filter_upwards [hsub] with E₀ hE₀ hmem
            obtain ⟨hpE, hnE⟩ := hE₀ hmem
            rw [← integral_sub hpE hnE]
            refine setIntegral_congr_fun
              ((measurableSet_singleton E₀).preimage hH.continuous.measurable) fun x _ ↦ ?_
            rw [← sub_div, ← hf_split x]

/-- Almost-everywhere fiber integrability of `f / ‖∇H‖` on `H⁻¹({E₀})` for `E₀ ∈ [a, b]` when
`f` is integrable on `H⁻¹([a, b])`. -/
theorem ae_integrableOn_div_norm_gradient_of_integrableOn {H : E → ℝ} (hH : Differentiable ℝ H)
    {a b : ℝ} (hab : a ≤ b)
    (hcrit : volume (H ⁻¹' Set.Icc a b ∩ {x | gradient H x = 0}) = 0)
    {f : E → ℝ} (hf_meas : Measurable f)
    (hf_int : IntegrableOn f (H ⁻¹' Set.Icc a b) volume) :
    ∀ᵐ E₀ ∂volume.restrict (Set.Icc a b),
      IntegrableOn (fun x ↦ f x / ‖gradient H x‖) (H ⁻¹' {E₀}) μHE[finrank ℝ E - 1] :=
  (coarea_formula_signed hH hab hcrit hf_meas hf_int).1

/-- Interval integrability of the fiber integrals `E₀ ↦ ∫_{H⁻¹({E₀})} f / ‖∇H‖ dμ_{E₀}` on
`[a, b]`. -/
theorem intervalIntegrable_setIntegral_div_norm_gradient {H : E → ℝ} (hH : Differentiable ℝ H)
    {a b : ℝ} (hab : a ≤ b)
    (hcrit : volume (H ⁻¹' Set.Icc a b ∩ {x | gradient H x = 0}) = 0)
    {f : E → ℝ} (hf_meas : Measurable f)
    (hf_int : IntegrableOn f (H ⁻¹' Set.Icc a b) volume) :
    IntervalIntegrable
      (fun E₀ ↦ ∫ x in H ⁻¹' {E₀}, f x / ‖gradient H x‖ ∂μHE[finrank ℝ E - 1])
      volume a b :=
  (coarea_formula_signed hH hab hcrit hf_meas hf_int).2.1

/-- **Coarea formula:** for a differentiable Hamiltonian `H`, `a ≤ b`, critical set of measure
zero inside `H⁻¹([a, b])`, and measurable `f : E → ℝ` integrable on `H⁻¹([a, b])`,
`∫ x in H⁻¹([a, b]), f x = ∫ E₀ in a..b, ∫ x in H⁻¹({E₀}), f x / ‖∇H x‖ ∂μHE[finrank ℝ E - 1]`. -/
theorem coarea_formula {H : E → ℝ} (hH : Differentiable ℝ H) {a b : ℝ} (hab : a ≤ b)
    (hcrit : volume (H ⁻¹' Set.Icc a b ∩ {x | gradient H x = 0}) = 0)
    {f : E → ℝ} (hf_meas : Measurable f)
    (hf_int : IntegrableOn f (H ⁻¹' Set.Icc a b) volume) :
    ∫ x in H ⁻¹' Set.Icc a b, f x =
      ∫ E₀ in a..b, ∫ x in H ⁻¹' {E₀}, f x / ‖gradient H x‖ ∂μHE[finrank ℝ E - 1] :=
  (coarea_formula_signed hH hab hcrit hf_meas hf_int).2.2

/-- **Differentiated coarea formula for subenergy sets:**
under continuity of `E ↦ (unnormMicrocanonicalMeasure H E).real A` at `E₀ > 0` and local
finiteness of `volume (A ∩ subenergySet H (E₀ + δ))`, the function
`E ↦ volume.real (A ∩ subenergySet H E)` has derivative
`(unnormMicrocanonicalMeasure H E₀).real A` at `E₀`. -/
theorem hasDerivAt_volume_inter_subenergySet {H : E → ℝ} (hH : Differentiable ℝ H)
    (hcrit : volume {x | gradient H x = 0} = 0)
    {E₀ : ℝ} (hE₀ : 0 < E₀) {A : Set E} (hA : MeasurableSet A)
    (hfin : ∃ δ > 0, volume (A ∩ subenergySet H (E₀ + δ)) ≠ ∞)
    (hcont : ContinuousAt (fun E ↦ (unnormMicrocanonicalMeasure H E).real A) E₀) :
    HasDerivAt (fun E ↦ volume.real (A ∩ subenergySet H E))
      ((unnormMicrocanonicalMeasure H E₀).real A) E₀ := by
  obtain ⟨δ, hδ_pos, hδ_fin⟩ := hfin
  set m : ℝ → ℝ≥0∞ := fun E ↦ unnormMicrocanonicalMeasure H E A
  set f : ℝ → ℝ := fun E ↦ (unnormMicrocanonicalMeasure H E).real A
  have hm_aemeas : AEMeasurable m volume := by
    by_cases hdim : 1 ≤ finrank ℝ E
    · set R : Set E := {x | fderiv ℝ H x ≠ 0}
      have hR : MeasurableSet R :=
        (measurableSet_singleton 0).compl.preimage (measurable_fderiv ℝ H)
      have h1 := aemeasurable_setLIntegral_fiber_of_hasFDerivWithinAt (F := ℝ) (f := H)
        (g := A.indicator fun x ↦ ‖fderiv ℝ H x‖ₑ⁻¹)
        (volume : Measure ℝ) hR.nullMeasurableSet
        (fun x _ ↦ (hH x).hasFDerivAt.hasFDerivWithinAt)
        ((measurable_fderiv ℝ H).eNorm.inv.indicator hA)
      rw [finrank_self] at h1
      refine h1.congr ?_
      filter_upwards [restrict_levelSet_ae_eq_regular hH hdim] with E hrest
      dsimp only [m]
      rw [hrest, lintegral_indicator hA, Measure.restrict_restrict hA,
        unnormMicrocanonicalMeasure_apply_fderiv H E hA]
    · have hrank : finrank ℝ E = 0 := by omega
      have hsub : Subsingleton E := Module.finrank_zero_iff.mp hrank
      have hempty : (Set.univ : Set E) = ∅ :=
        subsingleton_preimage_eq_empty_of_crit_null hsub (by simpa using hcrit)
      have hzero : m = 0 := by
        funext E
        dsimp only [m]
        have hAe : A = ∅ := Set.eq_empty_of_subset (Set.subset_univ A) hempty
        simp [hAe]
      rw [hzero]
      exact aemeasurable_const
  have hsub_eq : ∀ E : ℝ, subenergySet H E = H ⁻¹' Set.Icc 0 E := fun E ↦ by
    ext x
    simp [mem_subenergySet_iff]
  have hcoarea_Icc : ∀ E : ℝ, volume (A ∩ subenergySet H E) = ∫⁻ t in Set.Icc 0 E, m t := fun E ↦ by
    rw [hsub_eq E]
    have hcrit_E : volume (A ∩ H ⁻¹' Set.Icc 0 E ∩ {x | gradient H x = 0}) = 0 :=
      measure_mono_null Set.inter_subset_right hcrit
    exact coarea_formula_measure hH measurableSet_Icc hA hcrit_E
  have hint_top : ∫⁻ t in Set.Icc 0 (E₀ + δ), m t ≠ ∞ := by
    rw [← hcoarea_Icc (E₀ + δ)]
    exact hδ_fin
  have hae_fin : ∀ᵐ t ∂volume.restrict (Set.Icc 0 (E₀ + δ)), m t < ∞ :=
    ae_lt_top' hm_aemeas.restrict hint_top
  have hf_int_Icc : IntegrableOn f (Set.Icc 0 (E₀ + δ)) volume :=
    integrable_toReal_of_lintegral_ne_top hm_aemeas.restrict hint_top
  have hev_eq : (fun E ↦ volume.real (A ∩ subenergySet H E)) =ᶠ[𝓝 E₀]
      (fun E ↦ ∫ t in (0 : ℝ)..E, f t) := by
    have hmem : Set.Ioo (0 : ℝ) (E₀ + δ) ∈ 𝓝 E₀ :=
      Ioo_mem_nhds hE₀ (lt_add_of_pos_right E₀ hδ_pos)
    filter_upwards [hmem] with E ⟨hE_pos, hE_lt⟩
    rw [measureReal_def, hcoarea_Icc E, intervalIntegral.integral_of_le hE_pos.le]
    have hsub_Icc : Set.Icc (0 : ℝ) E ⊆ Set.Icc 0 (E₀ + δ) :=
      Set.Icc_subset_Icc_right hE_lt.le
    have hae_E : ∀ᵐ t ∂volume.restrict (Set.Icc 0 E), m t < ∞ :=
      ae_restrict_of_ae_restrict_of_subset hsub_Icc hae_fin
    rw [← integral_toReal hm_aemeas.restrict hae_E]
    exact setIntegral_congr_set Ioc_ae_eq_Icc.symm
  have hf_int_0E₀ : IntervalIntegrable f volume 0 E₀ := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le hE₀.le]
    exact hf_int_Icc.mono_set (Set.Icc_subset_Icc_right (le_of_lt (lt_add_of_pos_right E₀ hδ_pos)))
  have hmeas_nhds : StronglyMeasurableAtFilter f (𝓝 E₀) volume :=
    (hm_aemeas.ennreal_toReal.aestronglyMeasurable).stronglyMeasurableAtFilter
  have hftc : HasDerivAt (fun E ↦ ∫ t in (0 : ℝ)..E, f t) (f E₀) E₀ :=
    intervalIntegral.integral_hasDerivAt_right hf_int_0E₀ hmeas_nhds hcont
  exact hftc.congr_of_eventuallyEq hev_eq

/-- **Derivative of the state density function (`dg/dE = Ω`):**
when `H` is differentiable with null critical set, `volume (subenergySet H (E₀ + δ)) < ∞` for
some `δ > 0`, `unnormMicrocanonicalMeasure H E₀ Set.univ ≠ ∞`, and
`E ↦ (unnormMicrocanonicalMeasure H E).real Set.univ` is continuous at `E₀ > 0`, then
`HasDerivAt (stateDensity H) (microcanonicalPartition H E₀) E₀`. -/
theorem hasDerivAt_stateDensity {H : E → ℝ} (hH : Differentiable ℝ H)
    (hcrit : volume {x | gradient H x = 0} = 0)
    {E₀ : ℝ} (hE₀ : 0 < E₀)
    (hfin : ∃ δ > 0, volume (subenergySet H (E₀ + δ)) ≠ ∞)
    (hfin_E₀ : unnormMicrocanonicalMeasure H E₀ Set.univ ≠ ∞)
    (hcont : ContinuousAt (fun E ↦ (unnormMicrocanonicalMeasure H E).real Set.univ) E₀) :
    HasDerivAt (stateDensity H) (microcanonicalPartition H E₀) E₀ := by
  have hfin' : ∃ δ > 0, volume (Set.univ ∩ subenergySet H (E₀ + δ)) ≠ ∞ := by
    simpa only [Set.univ_inter] using hfin
  have h := hasDerivAt_volume_inter_subenergySet hH hcrit hE₀
    MeasurableSet.univ hfin' hcont
  rw [unnormMicrocanonicalMeasure_real_univ_eq_microcanonicalPartition hfin_E₀] at h
  have hfun : stateDensity H = fun E ↦ volume.real (Set.univ ∩ subenergySet H E) := by
    funext E
    rw [stateDensity_def, Set.univ_inter]
  rwa [← hfun] at h

end Coarea

end Papers.arxiv_2604_25066
