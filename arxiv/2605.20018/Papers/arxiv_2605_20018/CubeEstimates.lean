module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: José G. Llorente, Artur Nicolau, "The Law
   of the iterated logaritm for smooth functions", arXiv:2605.20018,
   https://arxiv.org/abs/2605.20018. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_20018.CubeGreen
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Section 2 Boundary Limits, Horizontal Oscillation, and Space-Scale Estimates

This module continues the formalization of Section 2 (`main.tex`, lines 293–299 and 502–556)
of Llorente and Nicolau (*The Law of the Iterated Logarithm for smooth functions*,
`arXiv:2605.20018`), building on `CubeGreen`:

* Corollary 2.1 (`cor2.1`, `TQ`): existence of the boundary limit `cubeLimitT`
  (`tendsto_cubeAvgT_cubeLimitT`) and dyadic averaging (`cubeLimitT_parent_eq_avg_children`).
* Corollary 2.2 (`corver`, `main3`, `main4`): vertical oscillation bounds for `cubeAvgT`
  (`abs_cubeAvgT_sub_le_const_mul`) and `cubeLimitT` (`abs_cubeAvgT_sub_cubeLimitT_le`) in terms
  of $\psi(l)$.
* Lemma 2.3 (`lemhor`, `Thoriz1`, `Thoriz2`) and Remark 1 (`HasKIntegralBound`): horizontal
  oscillation bounds for `operatorT` in $\mathcal{B}_{\psi,\varepsilon}$ (`abs_operatorT_sub_le`,
  `abs_operatorT_sub_le_of_dist_le`) and $\mathcal{K}_{\psi,\eta}$
  (`abs_operatorT_sub_le_of_inKClass`).
* Lemma 2.4 (`matlemcor`) and Corollary 2.3 (`corTQ`): combined space-scale comparison between
  cube averages/limits and `operatorT`, and adjacent-cube oscillation bounds in both classes.
-/

public section

namespace Papers.arxiv_2605_20018

open InnerProductSpace MeasureTheory Set Filter
open scoped InnerProductSpace Laplacian Topology Interval

/-! ### Boundary Limit and Dyadic Martingale Averaging (Corollary 2.1) -/

/-- Boundary limit $T_Q = \lim_{y \to 0^+} \fint_Q T(x, y) \, dx$ on a cube $Q$. -/
noncomputable def cubeLimitT {d : ℕ} (u : EuclideanSpace ℝ (Fin d) × ℝ → ℝ)
    (a : Fin d → ℝ) (l : ℝ) : ℝ :=
  Filter.limUnder (𝓝[>] (0 : ℝ)) (cubeAvgT u a l)

theorem cubeLimitT_def {d : ℕ} (u : EuclideanSpace ℝ (Fin d) × ℝ → ℝ)
    (a : Fin d → ℝ) (l : ℝ) :
    cubeLimitT u a l = Filter.limUnder (𝓝[>] (0 : ℝ)) (cubeAvgT u a l) := by
  rfl

/-- **Corollary 2.1 (`cor2.1`, `(2.6)`)**: for `u ∈ C²(ℝ^{d+1}_+) ∩ B_ψ` with `ψ` integrable on
`(0, l]`, the cube average `cubeAvgT u a l y` converges to `cubeLimitT u a l` as `y → 0⁺`. -/
theorem tendsto_cubeAvgT_cubeLimitT {d : ℕ} {ψ : ℝ → ℝ}
    {u : EuclideanSpace ℝ (Fin d) × ℝ → ℝ}
    (hu2 : ContDiffOn ℝ 2 u (UpperHalfSpaceRd d)) (huB : InBClass ψ u)
    (a : Fin d → ℝ) {l : ℝ} (hl : 0 < l) (hl1 : l ≤ 1)
    (hψ_int : IntervalIntegrable ψ volume 0 l)
    (hψ_nonneg : ∀ y ∈ Ioc (0 : ℝ) l, 0 ≤ ψ y) :
    Tendsto (cubeAvgT u a l) (𝓝[>] 0) (𝓝 (cubeLimitT u a l)) := by
  have hex : ∃ L : ℝ, Tendsto (cubeAvgT u a l) (𝓝[>] 0) (𝓝 L) := by
    rw [← cauchy_map_iff_exists_tendsto, Metric.cauchy_iff]
    refine ⟨inferInstance, fun ε hε ↦ ?_⟩
    let F : ℝ → ℝ := fun t ↦ ∫ y in (0 : ℝ)..t, ψ y
    have hint_icc : IntegrableOn ψ (Icc (0 : ℝ) l) := by
      have h1 := (intervalIntegrable_iff_integrableOn_Ioc_of_le hl.le).mp hψ_int
      exact h1.congr_set_ae Ioc_ae_eq_Icc.symm
    have hF_cont : ContinuousOn F (Icc 0 l) := by
      have hprim := intervalIntegral.continuousOn_primitive_Icc hint_icc
      refine hprim.congr fun t ht ↦ ?_
      simp only [F]
      rw [intervalIntegral.integral_of_le ht.1]
      exact setIntegral_congr_set Ioc_ae_eq_Icc
    have hF_tend : Tendsto F (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      have h0 : F 0 = 0 := intervalIntegral.integral_same
      have hcwa : ContinuousWithinAt F (Icc 0 l) 0 := hF_cont 0 ⟨le_rfl, hl.le⟩
      have h := hcwa.tendsto.mono_left
        (nhdsWithin_le_iff.mpr (mem_of_superset (Ioo_mem_nhdsGT hl) Ioo_subset_Icc_self))
      rwa [h0] at h
    let M : ℝ := 2 * (d : ℝ) / l + 1
    have hM : 0 < M := by positivity
    have hev : ∀ᶠ t in 𝓝[>] (0 : ℝ), F t < ε / M :=
      hF_tend.eventually (gt_mem_nhds (div_pos hε hM))
    have hIoo : ∀ᶠ t in 𝓝[>] (0 : ℝ), t ∈ Ioo (0 : ℝ) l :=
      Ioo_mem_nhdsGT hl
    obtain ⟨U, hU_mem, hU_sub⟩ := Filter.eventually_iff_exists_mem.mp (hev.and hIoo)
    refine ⟨cubeAvgT u a l '' U, image_mem_map hU_mem, ?_⟩
    rintro _ ⟨s, hsU, rfl⟩ _ ⟨t, htU, rfl⟩
    obtain ⟨hsF, hs_mem⟩ := hU_sub s hsU
    obtain ⟨htF, ht_mem⟩ := hU_sub t htU
    suffices hle : ∀ {p q : ℝ}, p ∈ Ioo (0 : ℝ) l → q ∈ Ioo (0 : ℝ) l →
        p ≤ q → F q < ε / M → dist (cubeAvgT u a l p) (cubeAvgT u a l q) < ε by
      rcases le_total s t with hst | hts
      · exact hle hs_mem ht_mem hst htF
      · rw [dist_comm]
        exact hle ht_mem hs_mem hts hsF
    intro p q hp hq hpq hqF
    have hq_uIcc : q ∈ [[(0 : ℝ), l]] := by
      rw [uIcc_of_le hl.le]
      exact ⟨hq.1.le, hq.2.le⟩
    have hp_uIcc : p ∈ [[(0 : ℝ), q]] := by
      rw [uIcc_of_le hq.1.le]
      exact ⟨hp.1.le, hpq⟩
    have hint_0q : IntervalIntegrable ψ volume 0 q :=
      hψ_int.mono_set (uIcc_subset_uIcc_left hq_uIcc)
    have hint_0p : IntervalIntegrable ψ volume 0 p :=
      hint_0q.mono_set (uIcc_subset_uIcc_left hp_uIcc)
    have hint_pq : IntervalIntegrable ψ volume p q :=
      hint_0q.mono_set (uIcc_subset_uIcc_right hp_uIcc)
    have hbound := abs_cubeAvgT_sub_le hu2 huB a hl hl1 hp.1 hpq hq.2.le hint_pq
    have hFp_nonneg : 0 ≤ F p := by
      simp only [F]
      rw [intervalIntegral.integral_of_le hp.1.le]
      exact MeasureTheory.setIntegral_nonneg measurableSet_Ioc fun y hy ↦
        hψ_nonneg y ⟨hy.1, hy.2.trans hp.2.le⟩
    have hsplit : ∫ y in p..q, ψ y = F q - F p := by
      have h := intervalIntegral.integral_add_adjacent_intervals hint_0p hint_pq
      simp only [F]
      linarith
    rw [Real.dist_eq, abs_sub_comm]
    calc
      |cubeAvgT u a l q - cubeAvgT u a l p|
          ≤ (2 * (d : ℝ) / l) * ∫ y in p..q, ψ y := hbound
      _ = (2 * (d : ℝ) / l) * (F q - F p) := by rw [hsplit]
      _ ≤ (2 * (d : ℝ) / l) * F q := by
            refine mul_le_mul_of_nonneg_left (sub_le_self _ hFp_nonneg) (by positivity)
      _ ≤ (2 * (d : ℝ) / l) * (ε / M) :=
            mul_le_mul_of_nonneg_left hqF.le (by positivity)
      _ < M * (ε / M) :=
            mul_lt_mul_of_pos_right (by linarith) (div_pos hε hM)
      _ = ε := mul_div_cancel₀ _ hM.ne'
  obtain ⟨L, hL⟩ := hex
  rwa [cubeLimitT_def, hL.limUnder_eq]

/-- Dyadic parent-to-children averaging identity for the boundary limit `cubeLimitT`. -/
theorem cubeLimitT_parent_eq_avg_children {d : ℕ} {ψ : ℝ → ℝ}
    {u : EuclideanSpace ℝ (Fin d) × ℝ → ℝ}
    (hu2 : ContDiffOn ℝ 2 u (UpperHalfSpaceRd d)) (huB : InBClass ψ u)
    (a : Fin d → ℝ) {l : ℝ} (hl : 0 < l) (h2l1 : 2 * l ≤ 1)
    (hψ_int : IntervalIntegrable ψ volume 0 (2 * l))
    (hψ_nonneg : ∀ y ∈ Ioc (0 : ℝ) (2 * l), 0 ≤ ψ y) :
    cubeLimitT u a (2 * l) =
      (2 ^ d : ℝ)⁻¹ * ∑ ε : Fin d → Fin 2,
        cubeLimitT u (fun j ↦ a j + (ε j : ℝ) * l) l := by
  have hl_uIcc : l ∈ [[(0 : ℝ), 2 * l]] := by
    rw [uIcc_of_le (by linarith)]
    exact ⟨hl.le, by linarith⟩
  have hψ_int_l : IntervalIntegrable ψ volume 0 l :=
    hψ_int.mono_set (uIcc_subset_uIcc_left hl_uIcc)
  have hψ_nonneg_l : ∀ y ∈ Ioc (0 : ℝ) l, 0 ≤ ψ y := fun y hy ↦
    hψ_nonneg y ⟨hy.1, hy.2.trans (by linarith)⟩
  have hlim_parent : Tendsto (cubeAvgT u a (2 * l)) (𝓝[>] 0) (𝓝 (cubeLimitT u a (2 * l))) :=
    tendsto_cubeAvgT_cubeLimitT hu2 huB a (by linarith) h2l1 hψ_int hψ_nonneg
  have hlim_children : Tendsto (fun t ↦ (2 ^ d : ℝ)⁻¹ * ∑ ε : Fin d → Fin 2,
        cubeAvgT u (fun j ↦ a j + (ε j : ℝ) * l) l t) (𝓝[>] 0)
      (𝓝 ((2 ^ d : ℝ)⁻¹ * ∑ ε : Fin d → Fin 2,
        cubeLimitT u (fun j ↦ a j + (ε j : ℝ) * l) l)) := by
    refine Tendsto.const_mul _ (tendsto_finsetSum Finset.univ fun ε _ ↦ ?_)
    exact tendsto_cubeAvgT_cubeLimitT hu2 huB _ hl (by linarith) hψ_int_l hψ_nonneg_l
  have hev : (cubeAvgT u a (2 * l)) =ᶠ[𝓝[>] (0 : ℝ)]
      (fun t ↦ (2 ^ d : ℝ)⁻¹ * ∑ ε : Fin d → Fin 2,
        cubeAvgT u (fun j ↦ a j + (ε j : ℝ) * l) l t) := by
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
    have hint : IntegrableOn (fun x ↦ operatorT u x t) (closedCubeRd a (2 * l)) :=
      (continuous_operatorT hu2 ht.1 ht.2.le).continuousOn.integrableOn_compact
        (isCompact_closedCubeRd a (2 * l))
    exact cubeAvgT_parent_eq_avg_children u a hl t hint
  exact tendsto_nhds_unique hlim_parent (hlim_children.congr' hev.symm)

/-! ### Vertical Oscillation Estimates on Cubes (Corollary 2.2) -/

/-- **Corollary 2.2 (`corver`, `(2.7)`)**: vertical oscillation bound
`|cubeAvgT u a l t - cubeAvgT u a l s| ≤ (2 * d * A) * ψ l`. -/
theorem abs_cubeAvgT_sub_le_const_mul {d : ℕ} {ψ : ℝ → ℝ} {A : ℝ}
    {u : EuclideanSpace ℝ (Fin d) × ℝ → ℝ}
    (hu2 : ContDiffOn ℝ 2 u (UpperHalfSpaceRd d)) (huB : InBClass ψ u)
    (hψ : IsNonincreasingGauge ψ) (hA : HasIntegralAverageBound ψ A)
    (a : Fin d → ℝ) {l s t : ℝ} (hl : 0 < l) (hl1 : l ≤ 1)
    (hs : 0 < s) (hst : s ≤ t) (htl : t ≤ l) :
    |cubeAvgT u a l t - cubeAvgT u a l s| ≤ (2 * (d : ℝ) * A) * ψ l := by
  obtain ⟨hψ_pos, _⟩ := (isNonincreasingGauge_iff ψ).mp hψ
  obtain ⟨_, hA_avg⟩ := (hasIntegralAverageBound_iff ψ A).mp hA
  obtain ⟨hint0l, havg⟩ := hA_avg l ⟨hl, hl1⟩
  have ht_uIcc : t ∈ [[(0 : ℝ), l]] := by
    rw [uIcc_of_le hl.le]
    exact ⟨hs.le.trans hst, htl⟩
  have hs_uIcc : s ∈ [[(0 : ℝ), t]] := by
    rw [uIcc_of_le (hs.le.trans hst)]
    exact ⟨hs.le, hst⟩
  have hint0t : IntervalIntegrable ψ volume 0 t :=
    hint0l.mono_set (uIcc_subset_uIcc_left ht_uIcc)
  have hint_tl : IntervalIntegrable ψ volume t l :=
    hint0l.mono_set (uIcc_subset_uIcc_right ht_uIcc)
  have hint0s : IntervalIntegrable ψ volume 0 s :=
    hint0t.mono_set (uIcc_subset_uIcc_left hs_uIcc)
  have hint_st : IntervalIntegrable ψ volume s t :=
    hint0t.mono_set (uIcc_subset_uIcc_right hs_uIcc)
  have hnonneg_all : ∀ y ∈ Ioc (0 : ℝ) l, 0 ≤ ψ y := fun y hy ↦
    (hψ_pos y ⟨hy.1, hy.2.trans hl1⟩).le
  have hbound := abs_cubeAvgT_sub_le hu2 huB a hl hl1 hs hst htl hint_st
  have h0s : 0 ≤ ∫ y in (0 : ℝ)..s, ψ y := by
    rw [intervalIntegral.integral_of_le hs.le]
    exact setIntegral_nonneg measurableSet_Ioc fun y hy ↦
      hnonneg_all y ⟨hy.1, hy.2.trans (hst.trans htl)⟩
  have htl_nonneg : 0 ≤ ∫ y in t..l, ψ y := by
    rw [intervalIntegral.integral_of_le htl]
    exact setIntegral_nonneg measurableSet_Ioc fun y hy ↦
      hnonneg_all y ⟨by linarith [hs, hst, hy.1], hy.2⟩
  have hsplit : ∫ y in (0 : ℝ)..l, ψ y =
      (∫ y in (0 : ℝ)..s, ψ y) + (∫ y in s..t, ψ y) + ∫ y in t..l, ψ y := by
    rw [intervalIntegral.integral_add_adjacent_intervals hint0s hint_st,
      intervalIntegral.integral_add_adjacent_intervals hint0t hint_tl]
  have hint_le : ∫ y in s..t, ψ y ≤ ∫ y in (0 : ℝ)..l, ψ y := by linarith
  calc
    |cubeAvgT u a l t - cubeAvgT u a l s|
        ≤ (2 * (d : ℝ) / l) * ∫ y in s..t, ψ y := hbound
    _ ≤ (2 * (d : ℝ) / l) * ∫ y in (0 : ℝ)..l, ψ y :=
          mul_le_mul_of_nonneg_left hint_le (by positivity)
    _ = (2 * (d : ℝ)) * ((1 / l) * ∫ y in (0 : ℝ)..l, ψ y) := by ring
    _ ≤ (2 * (d : ℝ)) * (A * ψ l) :=
          mul_le_mul_of_nonneg_left havg (by positivity)
    _ = (2 * (d : ℝ) * A) * ψ l := by ring

/-- **Corollary 2.2 (`corver`, `(2.8)`)**: vertical oscillation bound to the boundary limit
`|cubeAvgT u a l t - cubeLimitT u a l| ≤ (2 * d * A) * ψ l`. -/
theorem abs_cubeAvgT_sub_cubeLimitT_le {d : ℕ} {ψ : ℝ → ℝ} {A : ℝ}
    {u : EuclideanSpace ℝ (Fin d) × ℝ → ℝ}
    (hu2 : ContDiffOn ℝ 2 u (UpperHalfSpaceRd d)) (huB : InBClass ψ u)
    (hψ : IsNonincreasingGauge ψ) (hA : HasIntegralAverageBound ψ A)
    (a : Fin d → ℝ) {l t : ℝ} (hl : 0 < l) (hl1 : l ≤ 1)
    (ht : 0 < t) (htl : t ≤ l) :
    |cubeAvgT u a l t - cubeLimitT u a l| ≤ (2 * (d : ℝ) * A) * ψ l := by
  obtain ⟨hψ_pos, _⟩ := (isNonincreasingGauge_iff ψ).mp hψ
  obtain ⟨_, hA_avg⟩ := (hasIntegralAverageBound_iff ψ A).mp hA
  have hint0l : IntervalIntegrable ψ volume 0 l := (hA_avg l ⟨hl, hl1⟩).1
  have hnonneg : ∀ y ∈ Ioc (0 : ℝ) l, 0 ≤ ψ y := fun y hy ↦
    (hψ_pos y ⟨hy.1, hy.2.trans hl1⟩).le
  have hlim : Tendsto (fun s ↦ |cubeAvgT u a l t - cubeAvgT u a l s|) (𝓝[>] 0)
      (𝓝 |cubeAvgT u a l t - cubeLimitT u a l|) :=
    (tendsto_const_nhds.sub (tendsto_cubeAvgT_cubeLimitT hu2 huB a hl hl1 hint0l hnonneg)).abs
  refine le_of_tendsto hlim ?_
  filter_upwards [Ioo_mem_nhdsGT ht] with s hs
  exact abs_cubeAvgT_sub_le_const_mul hu2 huB hψ hA a hl hl1 hs.1 hs.2.le htl

/-! ### Horizontal Oscillation Estimates for `operatorT` (Lemma 2.3 and Remark 1) -/

private lemma abs_partialY_le_div_of_inBClass {d : ℕ} {ψ : ℝ → ℝ}
    {u : EuclideanSpace ℝ (Fin d) × ℝ → ℝ} (hu : InBClass ψ u)
    (x : EuclideanSpace ℝ (Fin d)) {y : ℝ} (hy : y ∈ Ioc (0 : ℝ) 1) :
    |partialY u x y| ≤ ψ y / y := by
  obtain ⟨h1, hB_all⟩ := (inBClass_iff ψ u).mp hu
  have hy0 : 0 < y := hy.1
  have hB := hB_all x hy
  have hopen : IsOpen (UpperHalfSpaceRd d) := isOpen_upperHalfSpaceRd d
  have hmem : (x, y) ∈ UpperHalfSpaceRd d := (mem_upperHalfSpaceRd).mpr hy0
  have hdiff_u : DifferentiableAt ℝ u (x, y) :=
    (h1.contDiffAt (hopen.mem_nhds hmem)).differentiableAt one_ne_zero
  have hcomp : HasFDerivAt (liftHalfSpace u)
      ((fderiv ℝ u (x, y)).comp ((halfSpaceEquiv d).symm :
        EuclideanSpace ℝ (Fin (d + 1)) →L[ℝ] EuclideanSpace ℝ (Fin d) × ℝ))
      (halfSpaceEquiv d (x, y)) := by
    have hdiff_u' : DifferentiableAt ℝ u ((halfSpaceEquiv d).symm (halfSpaceEquiv d (x, y))) := by
      simpa using hdiff_u
    simpa [liftHalfSpace_def, Function.comp_def] using
      hdiff_u'.hasFDerivAt.comp (halfSpaceEquiv d (x, y)) (halfSpaceEquiv d).symm.hasFDerivAt
  let v : EuclideanSpace ℝ (Fin (d + 1)) := halfSpaceEquiv d (0, 1)
  have hv_norm : ‖v‖ = 1 := by
    have hv_eq : v = EuclideanSpace.single (Fin.last d) (1 : ℝ) := halfSpaceEquiv_zero_one
    rw [hv_eq]
    simp [EuclideanSpace.single, PiLp.norm_single]
  have hval : fderiv ℝ (liftHalfSpace u) (halfSpaceEquiv d (x, y)) v = partialY u x y := by
    rw [hcomp.fderiv, ContinuousLinearMap.comp_apply, partialY_def]
    simp [v]
  have hle_grad : |partialY u x y| ≤ gradNormHalfSpace u x y := by
    rw [← hval, ← Real.norm_eq_abs, gradNormHalfSpace_def]
    simpa [hv_norm] using
      (fderiv ℝ (liftHalfSpace u) (halfSpaceEquiv d (x, y))).le_opNorm v
  rw [le_div_iff₀ hy0, mul_comm]
  exact (mul_le_mul_of_nonneg_left hle_grad hy0.le).trans hB

private lemma abs_u_sub_le_of_inBClass {d : ℕ} {ψ : ℝ → ℝ}
    {u : EuclideanSpace ℝ (Fin d) × ℝ → ℝ} (hu : InBClass ψ u) (hψ : IsNonincreasingGauge ψ)
    (x z : EuclideanSpace ℝ (Fin d)) {y : ℝ} (hy : y ∈ Ioc (0 : ℝ) 1) :
    |u (z, y) - u (x, y)| ≤ (‖z - x‖ / y) * ψ y := by
  obtain ⟨h1, hB_all⟩ := (inBClass_iff ψ u).mp hu
  obtain ⟨hψ_pos, _⟩ := (isNonincreasingGauge_iff ψ).mp hψ
  have hy0 : 0 < y := hy.1
  have hopen : IsOpen (UpperHalfSpaceRd d) := isOpen_upperHalfSpaceRd d
  let g : EuclideanSpace ℝ (Fin d) → ℝ := fun w ↦ u (w, y)
  have hdiff : ∀ w : EuclideanSpace ℝ (Fin d), DifferentiableAt ℝ g w := by
    intro w
    have hw_diff : DifferentiableAt ℝ u (w, y) :=
      (h1.contDiffAt (hopen.mem_nhds ((mem_upperHalfSpaceRd).mpr hy0))).differentiableAt one_ne_zero
    have hline : HasFDerivAt (fun q : EuclideanSpace ℝ (Fin d) ↦ (q, y))
        (ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin d)) ℝ) w :=
      (hasFDerivAt_id w).prodMk (hasFDerivAt_const y w)
    exact (hw_diff.hasFDerivAt.comp w hline).differentiableAt
  have hbound : ∀ w : EuclideanSpace ℝ (Fin d), ‖fderiv ℝ g w‖ ≤ ψ y / y := by
    intro w
    refine ContinuousLinearMap.opNorm_le_bound _ (div_nonneg (hψ_pos y hy).le hy0.le) fun dx ↦ ?_
    have hw_diff : DifferentiableAt ℝ u (w, y) :=
      (h1.contDiffAt (hopen.mem_nhds ((mem_upperHalfSpaceRd).mpr hy0))).differentiableAt one_ne_zero
    have hline : HasFDerivAt (fun q : EuclideanSpace ℝ (Fin d) ↦ (q, y))
        (ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin d)) ℝ) w :=
      (hasFDerivAt_id w).prodMk (hasFDerivAt_const y w)
    have hg_fderiv : fderiv ℝ g w dx = fderiv ℝ u (w, y) (dx, 0) := by
      have hcomp : HasFDerivAt g
          ((fderiv ℝ u (w, y)).comp (ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin d)) ℝ))
          w := hw_diff.hasFDerivAt.comp w hline
      rw [hcomp.fderiv, ContinuousLinearMap.comp_apply]
      rfl
    have hcomp : HasFDerivAt (liftHalfSpace u)
        ((fderiv ℝ u (w, y)).comp ((halfSpaceEquiv d).symm :
          EuclideanSpace ℝ (Fin (d + 1)) →L[ℝ] EuclideanSpace ℝ (Fin d) × ℝ))
        (halfSpaceEquiv d (w, y)) := by
      have hw' : DifferentiableAt ℝ u ((halfSpaceEquiv d).symm (halfSpaceEquiv d (w, y))) := by
        simpa using hw_diff
      simpa [liftHalfSpace_def, Function.comp_def] using
        hw'.hasFDerivAt.comp (halfSpaceEquiv d (w, y)) (halfSpaceEquiv d).symm.hasFDerivAt
    have hval : fderiv ℝ u (w, y) (dx, 0) =
        fderiv ℝ (liftHalfSpace u) (halfSpaceEquiv d (w, y)) (halfSpaceEquiv d (dx, 0)) := by
      rw [hcomp.fderiv, ContinuousLinearMap.comp_apply]
      simp
    have hle : ‖fderiv ℝ g w dx‖ ≤ gradNormHalfSpace u w y * ‖dx‖ := by
      rw [hg_fderiv, hval, gradNormHalfSpace_def, ← norm_halfSpaceEquiv_fst dx]
      exact (fderiv ℝ (liftHalfSpace u) (halfSpaceEquiv d (w, y))).le_opNorm _
    have hgrad : gradNormHalfSpace u w y ≤ ψ y / y := by
      rw [le_div_iff₀ hy0, mul_comm]
      exact hB_all w hy
    exact hle.trans (mul_le_mul_of_nonneg_right hgrad (norm_nonneg dx))
  have hmvt := convex_univ.norm_image_sub_le_of_norm_fderiv_le
    (fun w _ ↦ hdiff w) (fun w _ ↦ hbound w) (mem_univ x) (mem_univ z)
  calc
    |u (z, y) - u (x, y)| = ‖g z - g x‖ := (Real.norm_eq_abs _).symm
    _ ≤ (ψ y / y) * ‖z - x‖ := hmvt
    _ = (‖z - x‖ / y) * ψ y := by ring

private lemma abs_laplacianHalfSpace_sub_le_of_inBEClass {d : ℕ} {ψ ε : ℝ → ℝ}
    {u : EuclideanSpace ℝ (Fin d) × ℝ → ℝ}
    (hu : InBEClass ψ ε u) (hψ : IsNonincreasingGauge ψ) (hε : IsGaugeDominated ε ψ)
    (x z : EuclideanSpace ℝ (Fin d)) {y t : ℝ} (hy : y ∈ Ioc (0 : ℝ) 1) (ht : t ∈ Icc y 1) :
    |laplacianHalfSpace u z t - laplacianHalfSpace u x t| ≤ (ψ y / t ^ 3) * ‖z - x‖ := by
  obtain ⟨h3, _, hE_all⟩ := (inBEClass_iff ψ ε u).mp hu
  obtain ⟨hψ_pos, hψ_anti⟩ := (isNonincreasingGauge_iff ψ).mp hψ
  have hε_le := (isGaugeDominated_iff ε ψ).mp hε
  have hy0 : 0 < y := hy.1
  have ht0 : 0 < t := hy0.trans_le ht.1
  have ht_mem : t ∈ Ioc (0 : ℝ) 1 := ⟨ht0, ht.2⟩
  let e := halfSpaceEquiv d
  have hopen : IsOpen (UpperHalfSpaceRd d) := isOpen_upperHalfSpaceRd d
  have he_open : IsOpen (e '' UpperHalfSpaceRd d) := e.toHomeomorph.isOpenMap _ hopen
  have hΔ_cd : ContDiffOn ℝ 1 (Δ (liftHalfSpace u)) (e '' UpperHalfSpaceRd d) := by
    have hf2 : ContDiffOn ℝ 2 (fderiv ℝ (liftHalfSpace u)) (e '' UpperHalfSpaceRd d) :=
      (contDiffOn_liftHalfSpace h3).fderiv_of_isOpen he_open (by norm_num)
    have hf1 : ContDiffOn ℝ 1 (fderiv ℝ (fderiv ℝ (liftHalfSpace u)))
        (e '' UpperHalfSpaceRd d) :=
      hf2.fderiv_of_isOpen he_open (by norm_num)
    have hL : Δ (liftHalfSpace u) = TauCeti.traceL ∘ fderiv ℝ (fderiv ℝ (liftHalfSpace u)) :=
      funext (TauCeti.laplacian_eq_traceL _)
    rw [hL]
    exact (TauCeti.traceL.contDiff.of_le le_top).contDiffOn.comp hf1 (mapsTo_univ _ _)
  let h : EuclideanSpace ℝ (Fin d) → ℝ := fun w ↦ laplacianHalfSpace u w t
  have hdiff : ∀ w : EuclideanSpace ℝ (Fin d), DifferentiableAt ℝ h w := by
    intro w
    have hΔ_diff : DifferentiableAt ℝ (Δ (liftHalfSpace u)) (e (w, t)) :=
      (hΔ_cd.contDiffAt (he_open.mem_nhds (mem_image_of_mem e
        ((mem_upperHalfSpaceRd).mpr ht0)))).differentiableAt one_ne_zero
    have hline : HasFDerivAt (fun q : EuclideanSpace ℝ (Fin d) ↦ e (q, t))
        ((e : (EuclideanSpace ℝ (Fin d) × ℝ) →L[ℝ] EuclideanSpace ℝ (Fin (d + 1))).comp
          (ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin d)) ℝ)) w :=
      e.hasFDerivAt.comp w ((hasFDerivAt_id w).prodMk (hasFDerivAt_const t w))
    have hcomp : HasFDerivAt h
        ((fderiv ℝ (Δ (liftHalfSpace u)) (e (w, t))).comp
          ((e : (EuclideanSpace ℝ (Fin d) × ℝ) →L[ℝ] EuclideanSpace ℝ (Fin (d + 1))).comp
            (ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin d)) ℝ))) w := by
      simpa [h, laplacianHalfSpace_def, e, Function.comp_def] using
        hΔ_diff.hasFDerivAt.comp w hline
    exact hcomp.differentiableAt
  have hbound : ∀ w : EuclideanSpace ℝ (Fin d), ‖fderiv ℝ h w‖ ≤ ψ y / t ^ 3 := by
    intro w
    refine ContinuousLinearMap.opNorm_le_bound _ (div_nonneg (hψ_pos y hy).le (by positivity))
      fun dx ↦ ?_
    have hΔ_diff : DifferentiableAt ℝ (Δ (liftHalfSpace u)) (e (w, t)) :=
      (hΔ_cd.contDiffAt (he_open.mem_nhds (mem_image_of_mem e
        ((mem_upperHalfSpaceRd).mpr ht0)))).differentiableAt one_ne_zero
    have hline : HasFDerivAt (fun q : EuclideanSpace ℝ (Fin d) ↦ e (q, t))
        ((e : (EuclideanSpace ℝ (Fin d) × ℝ) →L[ℝ] EuclideanSpace ℝ (Fin (d + 1))).comp
          (ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin d)) ℝ)) w :=
      e.hasFDerivAt.comp w ((hasFDerivAt_id w).prodMk (hasFDerivAt_const t w))
    have hval : fderiv ℝ h w dx = fderiv ℝ (Δ (liftHalfSpace u)) (e (w, t)) (e (dx, 0)) := by
      have hcomp : HasFDerivAt h
          ((fderiv ℝ (Δ (liftHalfSpace u)) (e (w, t))).comp
            ((e : (EuclideanSpace ℝ (Fin d) × ℝ) →L[ℝ] EuclideanSpace ℝ (Fin (d + 1))).comp
              (ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin d)) ℝ))) w := by
        simpa [h, laplacianHalfSpace_def, e, Function.comp_def] using
          hΔ_diff.hasFDerivAt.comp w hline
      rw [hcomp.fderiv, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply]
      rfl
    have hle : ‖fderiv ℝ h w dx‖ ≤ gradLaplacianNormHalfSpace u w t * ‖dx‖ := by
      rw [hval, gradLaplacianNormHalfSpace_def, ← norm_halfSpaceEquiv_fst dx]
      exact (fderiv ℝ (Δ (liftHalfSpace u)) (e (w, t))).le_opNorm _
    have hgrad : gradLaplacianNormHalfSpace u w t ≤ ψ y / t ^ 3 := by
      have hE := hE_all w ht_mem
      have ht3 : 0 < t ^ 3 := by positivity
      calc
        gradLaplacianNormHalfSpace u w t
            ≤ ε t / t ^ 3 := by rwa [le_div_iff₀ ht3, mul_comm]
        _ ≤ ψ t / t ^ 3 := div_le_div_of_nonneg_right (hε_le t ht_mem) ht3.le
        _ ≤ ψ y / t ^ 3 := div_le_div_of_nonneg_right (hψ_anti hy ht_mem ht.1) ht3.le
    exact hle.trans (mul_le_mul_of_nonneg_right hgrad (norm_nonneg dx))
  have hmvt := convex_univ.norm_image_sub_le_of_norm_fderiv_le
    (fun w _ ↦ hdiff w) (fun w _ ↦ hbound w) (mem_univ x) (mem_univ z)
  simpa [h, Real.norm_eq_abs] using hmvt

/-- **Lemma 2.3 (`lemhor`, `(2.9)`)**: horizontal oscillation bound for `operatorT` in
`B_{ψ, ε}`: `|operatorT u z y - operatorT u x y| ≤ 2 * (‖z - x‖ / y + 1) * ψ y`. -/
theorem abs_operatorT_sub_le {d : ℕ} {ψ ε : ℝ → ℝ}
    {u : EuclideanSpace ℝ (Fin d) × ℝ → ℝ}
    (hu : InBEClass ψ ε u) (hψ : IsNonincreasingGauge ψ) (hε : IsGaugeDominated ε ψ)
    (x z : EuclideanSpace ℝ (Fin d)) {y : ℝ} (hy : y ∈ Ioc (0 : ℝ) 1) :
    |operatorT u z y - operatorT u x y| ≤ 2 * (‖z - x‖ / y + 1) * ψ y := by
  obtain ⟨h3, huB, _⟩ := (inBEClass_iff ψ ε u).mp hu
  obtain ⟨hψ_pos, _⟩ := (isNonincreasingGauge_iff ψ).mp hψ
  have hy0 : 0 < y := hy.1
  have hy1 : y ≤ 1 := hy.2
  have hu2 : ContDiffOn ℝ 2 u (UpperHalfSpaceRd d) := h3.of_le (by norm_num)
  have hI : |u (z, y) - u (x, y)| ≤ (‖z - x‖ / y) * ψ y :=
    abs_u_sub_le_of_inBClass huB hψ x z hy
  have hII : |y * partialY u z y - y * partialY u x y| ≤ 2 * ψ y := by
    have hz := abs_partialY_le_div_of_inBClass huB z hy
    have hx := abs_partialY_le_div_of_inBClass huB x hy
    calc
      |y * partialY u z y - y * partialY u x y|
          ≤ |y * partialY u z y| + |y * partialY u x y| := abs_sub _ _
      _ = y * |partialY u z y| + y * |partialY u x y| := by
            rw [abs_mul, abs_mul, abs_of_pos hy0]
      _ ≤ y * (ψ y / y) + y * (ψ y / y) :=
            add_le_add (mul_le_mul_of_nonneg_left hz hy0.le) (mul_le_mul_of_nonneg_left hx hy0.le)
      _ = 2 * ψ y := by
            rw [mul_div_cancel₀ _ hy0.ne']
            ring
  have hint_Δ : ∀ w : EuclideanSpace ℝ (Fin d),
      IntervalIntegrable (fun t ↦ t * laplacianHalfSpace u w t) volume y 1 := by
    intro w
    have hmap : MapsTo (fun t : ℝ ↦ (w, t)) (uIcc y 1) (UpperHalfSpaceRd d) := by
      rw [uIcc_of_le hy1]
      exact fun t ht ↦ (mem_upperHalfSpaceRd).mpr (hy0.trans_le ht.1)
    exact (continuousOn_id.mul ((continuousOn_laplacianHalfSpace hu2).comp
      (continuous_const.prodMk continuous_id).continuousOn hmap)).intervalIntegrable
  have hinv_sq_cont : ContinuousOn (fun t : ℝ ↦ t⁻¹ ^ 2) (uIcc y 1) := by
    rw [uIcc_of_le hy1]
    exact (continuousOn_inv₀.mono (t := Icc y 1) fun t ht ↦ (hy0.trans_le ht.1).ne').pow 2
  have hinv_sq_int : IntervalIntegrable (fun t : ℝ ↦ (‖z - x‖ * ψ y) * t⁻¹ ^ 2) volume y 1 :=
    hinv_sq_cont.intervalIntegrable.const_mul _
  have hinv_sq_eval : ∫ t in y..1, (t : ℝ)⁻¹ ^ 2 = 1 / y - 1 := by
    have hderiv : ∀ t ∈ uIcc y 1, HasDerivAt (fun s : ℝ ↦ -s⁻¹) (t⁻¹ ^ 2) t := by
      intro t ht
      rw [uIcc_of_le hy1] at ht
      have ht0 : t ≠ 0 := (hy0.trans_le ht.1).ne'
      exact (hasDerivAt_inv ht0).fun_neg.congr_deriv (by rw [neg_neg, inv_pow])
    have heq :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hinv_sq_cont.intervalIntegrable
    linarith [show -(1 : ℝ)⁻¹ - -y⁻¹ = 1 / y - 1 by ring]
  have hIII : |(∫ t in y..1, t * laplacianHalfSpace u z t) -
      ∫ t in y..1, t * laplacianHalfSpace u x t| ≤ (‖z - x‖ / y) * ψ y := by
    rw [← intervalIntegral.integral_sub (hint_Δ z) (hint_Δ x)]
    have hle1 : |∫ t in y..1, (t * laplacianHalfSpace u z t - t * laplacianHalfSpace u x t)| ≤
        ∫ t in y..1, |t * laplacianHalfSpace u z t - t * laplacianHalfSpace u x t| := by
      simpa [Real.norm_eq_abs] using intervalIntegral.norm_integral_le_integral_norm
        (f := fun t ↦ t * laplacianHalfSpace u z t - t * laplacianHalfSpace u x t)
        (μ := volume) hy1
    have hle2 : ∫ t in y..1, |t * laplacianHalfSpace u z t - t * laplacianHalfSpace u x t| ≤
        ∫ t in y..1, (‖z - x‖ * ψ y) * t⁻¹ ^ 2 := by
      refine intervalIntegral.integral_mono_on hy1 ((hint_Δ z).sub (hint_Δ x)).abs hinv_sq_int ?_
      intro t ht
      have ht0 : 0 < t := hy0.trans_le ht.1
      have hΔ := abs_laplacianHalfSpace_sub_le_of_inBEClass hu hψ hε x z hy ht
      calc
        |t * laplacianHalfSpace u z t - t * laplacianHalfSpace u x t|
            = t * |laplacianHalfSpace u z t - laplacianHalfSpace u x t| := by
              rw [← mul_sub, abs_mul, abs_of_pos ht0]
        _ ≤ t * ((ψ y / t ^ 3) * ‖z - x‖) := mul_le_mul_of_nonneg_left hΔ ht0.le
        _ = (‖z - x‖ * ψ y) * t⁻¹ ^ 2 := by
              field_simp [ht0.ne']
    have hle3 : ∫ t in y..1, (‖z - x‖ * ψ y) * t⁻¹ ^ 2 ≤ (‖z - x‖ / y) * ψ y := by
      rw [intervalIntegral.integral_const_mul, hinv_sq_eval]
      have h1y : 1 / y - 1 ≤ 1 / y := by linarith
      have hnonneg : 0 ≤ ‖z - x‖ * ψ y := mul_nonneg (norm_nonneg _) (hψ_pos y hy).le
      calc
        (‖z - x‖ * ψ y) * (1 / y - 1)
            ≤ (‖z - x‖ * ψ y) * (1 / y) := mul_le_mul_of_nonneg_left h1y hnonneg
        _ = (‖z - x‖ / y) * ψ y := by ring
    exact hle1.trans (hle2.trans hle3)
  have hsplit : operatorT u z y - operatorT u x y =
      (u (z, y) - u (x, y)) - (y * partialY u z y - y * partialY u x y) -
        ((∫ t in y..1, t * laplacianHalfSpace u z t) -
          ∫ t in y..1, t * laplacianHalfSpace u x t) := by
    simp only [operatorT_def]
    ring
  rw [hsplit]
  calc
    |(u (z, y) - u (x, y)) - (y * partialY u z y - y * partialY u x y) -
        ((∫ t in y..1, t * laplacianHalfSpace u z t) -
          ∫ t in y..1, t * laplacianHalfSpace u x t)|
        ≤ |(u (z, y) - u (x, y)) - (y * partialY u z y - y * partialY u x y)| +
            |(∫ t in y..1, t * laplacianHalfSpace u z t) -
              ∫ t in y..1, t * laplacianHalfSpace u x t| := abs_sub _ _
    _ ≤ (|u (z, y) - u (x, y)| + |y * partialY u z y - y * partialY u x y|) +
          |(∫ t in y..1, t * laplacianHalfSpace u z t) -
            ∫ t in y..1, t * laplacianHalfSpace u x t| := add_le_add_left (abs_sub _ _) _
    _ ≤ ((‖z - x‖ / y) * ψ y + 2 * ψ y) + (‖z - x‖ / y) * ψ y :=
          add_le_add (add_le_add hI hII) hIII
    _ = 2 * (‖z - x‖ / y + 1) * ψ y := by ring

/-- **Lemma 2.3 (`lemhor`, `(2.10)`)**: horizontal oscillation bound when `‖z - x‖ ≤ M * y`. -/
theorem abs_operatorT_sub_le_of_dist_le {d : ℕ} {ψ ε : ℝ → ℝ}
    {u : EuclideanSpace ℝ (Fin d) × ℝ → ℝ}
    (hu : InBEClass ψ ε u) (hψ : IsNonincreasingGauge ψ) (hε : IsGaugeDominated ε ψ)
    {x z : EuclideanSpace ℝ (Fin d)} {y M : ℝ} (hy : y ∈ Ioc (0 : ℝ) 1)
    (hdist : ‖z - x‖ ≤ M * y) :
    |operatorT u z y - operatorT u x y| ≤ 2 * (M + 1) * ψ y := by
  obtain ⟨hψ_pos, _⟩ := (isNonincreasingGauge_iff ψ).mp hψ
  have h1 := abs_operatorT_sub_le hu hψ hε x z hy
  have hdiv : ‖z - x‖ / y ≤ M := (div_le_iff₀ hy.1).mpr hdist
  have h2 : 2 * (‖z - x‖ / y + 1) * ψ y ≤ 2 * (M + 1) * ψ y := by
    gcongr
    exact (hψ_pos y hy).le
  exact h1.trans h2

/-- Integral bound $\int_y^1 \frac{\eta(t)}{t} \, dt \leq A' \psi(y)$ on `(0, 1]` for the class
$\mathcal{K}_{\psi,\eta}$ in Remark 1 (`main.tex`, line 296). -/
def HasKIntegralBound (ψ η : ℝ → ℝ) (A' : ℝ) : Prop :=
  0 < A' ∧ ∀ y ∈ Ioc (0 : ℝ) 1, IntervalIntegrable (fun t ↦ η t / t) volume y 1 ∧
    ∫ t in y..1, η t / t ≤ A' * ψ y

theorem hasKIntegralBound_iff (ψ η : ℝ → ℝ) (A' : ℝ) :
    HasKIntegralBound ψ η A' ↔
      0 < A' ∧ ∀ y ∈ Ioc (0 : ℝ) 1, IntervalIntegrable (fun t ↦ η t / t) volume y 1 ∧
        ∫ t in y..1, η t / t ≤ A' * ψ y := by
  exact Iff.rfl

/-- **Lemma 2.3 analog for $\mathcal{K}_{\psi,\eta}$ (Remark 1)**:
`|operatorT u z y - operatorT u x y| ≤ (‖z - x‖ / y + 2 + 2 * A') * ψ y`. -/
theorem abs_operatorT_sub_le_of_inKClass {d : ℕ} {ψ η : ℝ → ℝ} {A' : ℝ}
    {u : EuclideanSpace ℝ (Fin d) × ℝ → ℝ}
    (hu : InKClass ψ η u) (hψ : IsNonincreasingGauge ψ) (hK : HasKIntegralBound ψ η A')
    (x z : EuclideanSpace ℝ (Fin d)) {y : ℝ} (hy : y ∈ Ioc (0 : ℝ) 1) :
    |operatorT u z y - operatorT u x y| ≤ (‖z - x‖ / y + 2 + 2 * A') * ψ y := by
  obtain ⟨hu2, huB, hK_all⟩ := (inKClass_iff ψ η u).mp hu
  obtain ⟨_, hK_bound⟩ := (hasKIntegralBound_iff ψ η A').mp hK
  obtain ⟨hint_η, hη_le⟩ := hK_bound y hy
  have hy0 : 0 < y := hy.1
  have hy1 : y ≤ 1 := hy.2
  have hI : |u (z, y) - u (x, y)| ≤ (‖z - x‖ / y) * ψ y :=
    abs_u_sub_le_of_inBClass huB hψ x z hy
  have hII : |y * partialY u z y - y * partialY u x y| ≤ 2 * ψ y := by
    have hz := abs_partialY_le_div_of_inBClass huB z hy
    have hx := abs_partialY_le_div_of_inBClass huB x hy
    calc
      |y * partialY u z y - y * partialY u x y|
          ≤ |y * partialY u z y| + |y * partialY u x y| := abs_sub _ _
      _ = y * |partialY u z y| + y * |partialY u x y| := by
            rw [abs_mul, abs_mul, abs_of_pos hy0]
      _ ≤ y * (ψ y / y) + y * (ψ y / y) :=
            add_le_add (mul_le_mul_of_nonneg_left hz hy0.le) (mul_le_mul_of_nonneg_left hx hy0.le)
      _ = 2 * ψ y := by
            rw [mul_div_cancel₀ _ hy0.ne']
            ring
  have hint_Δ : ∀ w : EuclideanSpace ℝ (Fin d),
      IntervalIntegrable (fun t ↦ t * laplacianHalfSpace u w t) volume y 1 := by
    intro w
    have hmap : MapsTo (fun t : ℝ ↦ (w, t)) (uIcc y 1) (UpperHalfSpaceRd d) := by
      rw [uIcc_of_le hy1]
      exact fun t ht ↦ (mem_upperHalfSpaceRd).mpr (hy0.trans_le ht.1)
    exact (continuousOn_id.mul ((continuousOn_laplacianHalfSpace hu2).comp
      (continuous_const.prodMk continuous_id).continuousOn hmap)).intervalIntegrable
  have hIII : |(∫ t in y..1, t * laplacianHalfSpace u z t) -
      ∫ t in y..1, t * laplacianHalfSpace u x t| ≤ (2 * A') * ψ y := by
    rw [← intervalIntegral.integral_sub (hint_Δ z) (hint_Δ x)]
    have hle1 : |∫ t in y..1, (t * laplacianHalfSpace u z t - t * laplacianHalfSpace u x t)| ≤
        ∫ t in y..1, |t * laplacianHalfSpace u z t - t * laplacianHalfSpace u x t| := by
      simpa [Real.norm_eq_abs] using intervalIntegral.norm_integral_le_integral_norm
        (f := fun t ↦ t * laplacianHalfSpace u z t - t * laplacianHalfSpace u x t)
        (μ := volume) hy1
    have hle2 : ∫ t in y..1, |t * laplacianHalfSpace u z t - t * laplacianHalfSpace u x t| ≤
        ∫ t in y..1, 2 * (η t / t) := by
      refine intervalIntegral.integral_mono_on hy1 ((hint_Δ z).sub (hint_Δ x)).abs
        (hint_η.const_mul 2) ?_
      intro t ht
      have ht0 : 0 < t := hy0.trans_le ht.1
      have ht_mem : t ∈ Ioc (0 : ℝ) 1 := ⟨ht0, ht.2⟩
      have hz := hK_all z ht_mem
      have hx := hK_all x ht_mem
      have hsub : |t * laplacianHalfSpace u z t - t * laplacianHalfSpace u x t| ≤
          t * |laplacianHalfSpace u z t| + t * |laplacianHalfSpace u x t| := by
        calc
          |t * laplacianHalfSpace u z t - t * laplacianHalfSpace u x t|
              ≤ |t * laplacianHalfSpace u z t| + |t * laplacianHalfSpace u x t| := abs_sub _ _
          _ = t * |laplacianHalfSpace u z t| + t * |laplacianHalfSpace u x t| := by
                rw [abs_mul, abs_mul, abs_of_pos ht0]
      have hdiv_z : t * |laplacianHalfSpace u z t| ≤ η t / t := by
        calc
          t * |laplacianHalfSpace u z t|
              = (t ^ 2 * |laplacianHalfSpace u z t|) / t := by field_simp [ht0.ne']
          _ ≤ η t / t := div_le_div_of_nonneg_right hz ht0.le
      have hdiv_x : t * |laplacianHalfSpace u x t| ≤ η t / t := by
        calc
          t * |laplacianHalfSpace u x t|
              = (t ^ 2 * |laplacianHalfSpace u x t|) / t := by field_simp [ht0.ne']
          _ ≤ η t / t := div_le_div_of_nonneg_right hx ht0.le
      linarith
    have hle3 : ∫ t in y..1, 2 * (η t / t) ≤ (2 * A') * ψ y := by
      rw [intervalIntegral.integral_const_mul]
      linarith
    exact hle1.trans (hle2.trans hle3)
  have hsplit : operatorT u z y - operatorT u x y =
      (u (z, y) - u (x, y)) - (y * partialY u z y - y * partialY u x y) -
        ((∫ t in y..1, t * laplacianHalfSpace u z t) -
          ∫ t in y..1, t * laplacianHalfSpace u x t) := by
    simp only [operatorT_def]
    ring
  rw [hsplit]
  calc
    |(u (z, y) - u (x, y)) - (y * partialY u z y - y * partialY u x y) -
        ((∫ t in y..1, t * laplacianHalfSpace u z t) -
          ∫ t in y..1, t * laplacianHalfSpace u x t)|
        ≤ |(u (z, y) - u (x, y)) - (y * partialY u z y - y * partialY u x y)| +
            |(∫ t in y..1, t * laplacianHalfSpace u z t) -
              ∫ t in y..1, t * laplacianHalfSpace u x t| := abs_sub _ _
    _ ≤ (|u (z, y) - u (x, y)| + |y * partialY u z y - y * partialY u x y|) +
          |(∫ t in y..1, t * laplacianHalfSpace u z t) -
            ∫ t in y..1, t * laplacianHalfSpace u x t| := add_le_add_left (abs_sub _ _) _
    _ ≤ ((‖z - x‖ / y) * ψ y + 2 * ψ y) + (2 * A') * ψ y :=
          add_le_add (add_le_add hI hII) hIII
    _ = (‖z - x‖ / y + 2 + 2 * A') * ψ y := by ring

/-! ### Space-Scale Comparison and Adjacent-Cube Estimates (Lemma 2.4 and Corollary 2.3) -/

private lemma norm_sub_le_sqrt_dim_mul_of_mem_closedCubeRd {d : ℕ} {a : Fin d → ℝ} {l : ℝ}
    (hl : 0 ≤ l) {x z : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ closedCubeRd a l) (hz : z ∈ closedCubeRd a l) :
    ‖z - x‖ ≤ Real.sqrt d * l := by
  rw [mem_closedCubeRd] at hx hz
  have hsq : ‖z - x‖ ^ 2 ≤ (d : ℝ) * l ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    calc
      ∑ j : Fin d, ‖(z - x).ofLp j‖ ^ 2
          = ∑ j : Fin d, (z.ofLp j - x.ofLp j) ^ 2 := by
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            simp [Real.norm_eq_abs, sq_abs]
      _ ≤ ∑ _j : Fin d, l ^ 2 := by
            refine Finset.sum_le_sum fun j _ ↦ ?_
            have hxj := hx j
            have hzj := hz j
            simp only [mem_Icc] at hxj hzj
            have habs : |z.ofLp j - x.ofLp j| ≤ l :=
              abs_le.mpr ⟨by linarith, by linarith⟩
            simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) habs 2
      _ = (d : ℝ) * l ^ 2 := by
            simp [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  calc
    ‖z - x‖ = Real.sqrt (‖z - x‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
    _ ≤ Real.sqrt ((d : ℝ) * l ^ 2) := Real.sqrt_le_sqrt hsq
    _ = Real.sqrt d * l := by rw [Real.sqrt_mul (Nat.cast_nonneg d), Real.sqrt_sq hl]

private lemma abs_cubeAvgT_sub_operatorT_aux {d : ℕ} {ψ : ℝ → ℝ} {A C_hor : ℝ}
    {u : EuclideanSpace ℝ (Fin d) × ℝ → ℝ}
    (hu2 : ContDiffOn ℝ 2 u (UpperHalfSpaceRd d)) (huB : InBClass ψ u)
    (hψ : IsNonincreasingGauge ψ) (hA : HasIntegralAverageBound ψ A)
    (a : Fin d → ℝ) {l t y : ℝ} {x : EuclideanSpace ℝ (Fin d)}
    (hl : 0 < l) (hl1 : l ≤ 1)
    (ht : 0 < t) (hty : t ≤ l / 2) (hy : l / 2 ≤ y) (hyl : y ≤ l)
    (hC_hor : 0 ≤ C_hor)
    (hhor : ∀ z ∈ closedCubeRd a l, |operatorT u z y - operatorT u x y| ≤ C_hor * ψ y) :
    |cubeAvgT u a l t - operatorT u x y| ≤
      (2 * (d : ℝ) * A + 2 * A * C_hor) * ψ l := by
  obtain ⟨hψ_pos, hψ_anti⟩ := (isNonincreasingGauge_iff ψ).mp hψ
  have hy0 : 0 < y := (by linarith : 0 < l / 2).trans_le hy
  have hy1 : y ≤ 1 := hyl.trans hl1
  have hy_mem : y ∈ Ioc (0 : ℝ) 1 := ⟨hy0, hy1⟩
  have hl2_mem : l / 2 ∈ Ioc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have hl_mem : l ∈ Ioc (0 : ℝ) 1 := ⟨hl, hl1⟩
  have h1 : |cubeAvgT u a l t - cubeAvgT u a l y| ≤ (2 * (d : ℝ) * A) * ψ l := by
    rw [abs_sub_comm]
    exact abs_cubeAvgT_sub_le_const_mul hu2 huB hψ hA a hl hl1 ht (hty.trans hy) hyl
  have hdoub : ψ (l / 2) ≤ 2 * A * ψ l :=
    (hasDoublingBound_iff ψ A).mp (hasDoublingBound_of_integralAverageBound hψ hA) l hl_mem
  have hψy_le : ψ y ≤ 2 * A * ψ l :=
    (hψ_anti hl2_mem hy_mem hy).trans hdoub
  have h2 : |cubeAvgT u a l y - operatorT u x y| ≤ (2 * A * C_hor) * ψ l := by
    have hsub_eq : cubeAvgT u a l y - operatorT u x y =
        l⁻¹ ^ d * ∫ z in closedCubeRd a l, (operatorT u z y - operatorT u x y) := by
      have hint_z : IntegrableOn (fun z ↦ operatorT u z y) (closedCubeRd a l) :=
        (continuous_operatorT hu2 hy0 hy1).continuousOn.integrableOn_compact
          (isCompact_closedCubeRd a l)
      have hint_c : IntegrableOn (fun _z : EuclideanSpace ℝ (Fin d) ↦ operatorT u x y)
          (closedCubeRd a l) :=
        integrableOn_const (isCompact_closedCubeRd a l).measure_ne_top
      have hconst : l⁻¹ ^ d * ∫ _z in closedCubeRd a l, operatorT u x y = operatorT u x y := by
        rw [setIntegral_const, smul_eq_mul, Measure.real_def,
          volume_closedCubeRd a hl.le, ENNReal.toReal_ofReal (pow_nonneg hl.le d),
          ← mul_assoc, ← mul_pow, inv_mul_cancel₀ hl.ne', one_pow, one_mul]
      rw [integral_sub hint_z hint_c, mul_sub, hconst, cubeAvgT_def]
    have hint_diff : IntegrableOn (fun z ↦ |operatorT u z y - operatorT u x y|)
        (closedCubeRd a l) :=
      ((continuous_operatorT hu2 hy0 hy1).sub continuous_const).continuousOn.integrableOn_compact
        (isCompact_closedCubeRd a l) |>.norm
    rw [hsub_eq, abs_mul, abs_of_nonneg (by positivity)]
    calc
      l⁻¹ ^ d * |∫ z in closedCubeRd a l, (operatorT u z y - operatorT u x y)|
          ≤ l⁻¹ ^ d * ∫ z in closedCubeRd a l, |operatorT u z y - operatorT u x y| := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            simpa [Real.norm_eq_abs] using norm_integral_le_integral_norm
              (fun z ↦ operatorT u z y - operatorT u x y)
      _ ≤ l⁻¹ ^ d * ∫ _z in closedCubeRd a l, C_hor * ψ y := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            exact setIntegral_mono_on hint_diff
              (integrableOn_const (isCompact_closedCubeRd a l).measure_ne_top)
              (measurableSet_closedCubeRd a l) hhor
      _ = C_hor * ψ y := by
            rw [setIntegral_const, smul_eq_mul, Measure.real_def,
              volume_closedCubeRd a hl.le, ENNReal.toReal_ofReal (pow_nonneg hl.le d)]
            rw [← mul_assoc, ← mul_pow, inv_mul_cancel₀ hl.ne', one_pow, one_mul]
      _ ≤ C_hor * (2 * A * ψ l) := mul_le_mul_of_nonneg_left hψy_le hC_hor
      _ = (2 * A * C_hor) * ψ l := by ring
  calc
    |cubeAvgT u a l t - operatorT u x y|
        ≤ |cubeAvgT u a l t - cubeAvgT u a l y| + |cubeAvgT u a l y - operatorT u x y| :=
          abs_sub_le _ _ _
    _ ≤ (2 * (d : ℝ) * A) * ψ l + (2 * A * C_hor) * ψ l := add_le_add h1 h2
    _ = (2 * (d : ℝ) * A + 2 * A * C_hor) * ψ l := by ring

/-- **Lemma 2.4 (`matlemcor`, `(2.11)`)**: space-scale comparison between `cubeAvgT` and
`operatorT` for `u ∈ B_{ψ, ε}`. -/
theorem abs_cubeAvgT_sub_operatorT_le {d : ℕ} {ψ ε : ℝ → ℝ} {A : ℝ}
    {u : EuclideanSpace ℝ (Fin d) × ℝ → ℝ}
    (hu : InBEClass ψ ε u) (hψ : IsNonincreasingGauge ψ) (hε : IsGaugeDominated ε ψ)
    (hA : HasIntegralAverageBound ψ A)
    (a : Fin d → ℝ) {l t y : ℝ} (hl : 0 < l) (hl1 : l ≤ 1)
    (ht : 0 < t) (hty : t ≤ l / 2) (hy : l / 2 ≤ y) (hyl : y ≤ l)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ closedCubeRd a l) :
    |cubeAvgT u a l t - operatorT u x y| ≤
      (2 * (d : ℝ) * A + 4 * A * (2 * Real.sqrt d + 1)) * ψ l := by
  obtain ⟨h3, huB, _⟩ := (inBEClass_iff ψ ε u).mp hu
  have hu2 : ContDiffOn ℝ 2 u (UpperHalfSpaceRd d) := h3.of_le (by norm_num)
  have hy_mem : y ∈ Ioc (0 : ℝ) 1 := ⟨(by linarith : 0 < l / 2).trans_le hy, hyl.trans hl1⟩
  have hhor : ∀ z ∈ closedCubeRd a l,
      |operatorT u z y - operatorT u x y| ≤ (2 * (2 * Real.sqrt d + 1)) * ψ y := by
    intro z hz
    have hdist : ‖z - x‖ ≤ (2 * Real.sqrt d) * y := by
      calc
        ‖z - x‖ ≤ Real.sqrt d * l := norm_sub_le_sqrt_dim_mul_of_mem_closedCubeRd hl.le hx hz
        _ ≤ (2 * Real.sqrt d) * y := by
              have hsq : 0 ≤ Real.sqrt d := Real.sqrt_nonneg d
              nlinarith
    exact abs_operatorT_sub_le_of_dist_le hu hψ hε hy_mem hdist
  have hres := abs_cubeAvgT_sub_operatorT_aux hu2 huB hψ hA a hl hl1 ht hty hy hyl
    (by positivity) hhor
  linarith [show (2 * (d : ℝ) * A + 2 * A * (2 * (2 * Real.sqrt d + 1))) * ψ l =
    (2 * (d : ℝ) * A + 4 * A * (2 * Real.sqrt d + 1)) * ψ l by ring]

/-- **Lemma 2.4 (`matlemcor`, `(2.12)`)**: space-scale comparison between `cubeLimitT` and
`operatorT` for `u ∈ B_{ψ, ε}`. -/
theorem abs_cubeLimitT_sub_operatorT_le {d : ℕ} {ψ ε : ℝ → ℝ} {A : ℝ}
    {u : EuclideanSpace ℝ (Fin d) × ℝ → ℝ}
    (hu : InBEClass ψ ε u) (hψ : IsNonincreasingGauge ψ) (hε : IsGaugeDominated ε ψ)
    (hA : HasIntegralAverageBound ψ A)
    (a : Fin d → ℝ) {l y : ℝ} (hl : 0 < l) (hl1 : l ≤ 1)
    (hy : l / 2 ≤ y) (hyl : y ≤ l)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ closedCubeRd a l) :
    |cubeLimitT u a l - operatorT u x y| ≤
      (2 * (d : ℝ) * A + 4 * A * (2 * Real.sqrt d + 1)) * ψ l := by
  obtain ⟨h3, huB, _⟩ := (inBEClass_iff ψ ε u).mp hu
  obtain ⟨hψ_pos, _⟩ := (isNonincreasingGauge_iff ψ).mp hψ
  obtain ⟨_, hA_avg⟩ := (hasIntegralAverageBound_iff ψ A).mp hA
  have hu2 : ContDiffOn ℝ 2 u (UpperHalfSpaceRd d) := h3.of_le (by norm_num)
  have hint0l : IntervalIntegrable ψ volume 0 l := (hA_avg l ⟨hl, hl1⟩).1
  have hnonneg : ∀ r ∈ Ioc (0 : ℝ) l, 0 ≤ ψ r := fun r hr ↦
    (hψ_pos r ⟨hr.1, hr.2.trans hl1⟩).le
  have hlim : Tendsto (fun t ↦ |cubeAvgT u a l t - operatorT u x y|) (𝓝[>] 0)
      (𝓝 |cubeLimitT u a l - operatorT u x y|) :=
    ((tendsto_cubeAvgT_cubeLimitT hu2 huB a hl hl1 hint0l hnonneg).sub tendsto_const_nhds).abs
  refine le_of_tendsto hlim ?_
  filter_upwards [Ioo_mem_nhdsGT (by linarith : 0 < l / 2)] with t ht
  exact abs_cubeAvgT_sub_operatorT_le hu hψ hε hA a hl hl1 ht.1 ht.2.le hy hyl hx

/-- **Lemma 2.4 analog for $\mathcal{K}_{\psi,\eta}$**: space-scale comparison between
`cubeAvgT` and `operatorT`. -/
theorem abs_cubeAvgT_sub_operatorT_le_of_inKClass {d : ℕ} {ψ η : ℝ → ℝ} {A A' : ℝ}
    {u : EuclideanSpace ℝ (Fin d) × ℝ → ℝ}
    (hu : InKClass ψ η u) (hψ : IsNonincreasingGauge ψ)
    (hA : HasIntegralAverageBound ψ A) (hK : HasKIntegralBound ψ η A')
    (a : Fin d → ℝ) {l t y : ℝ} (hl : 0 < l) (hl1 : l ≤ 1)
    (ht : 0 < t) (hty : t ≤ l / 2) (hy : l / 2 ≤ y) (hyl : y ≤ l)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ closedCubeRd a l) :
    |cubeAvgT u a l t - operatorT u x y| ≤
      (2 * (d : ℝ) * A + 2 * A * (2 * Real.sqrt d + 2 + 2 * A')) * ψ l := by
  obtain ⟨hu2, huB, _⟩ := (inKClass_iff ψ η u).mp hu
  obtain ⟨hψ_pos, _⟩ := (isNonincreasingGauge_iff ψ).mp hψ
  obtain ⟨hA'_pos, _⟩ := (hasKIntegralBound_iff ψ η A').mp hK
  have hy0 : 0 < y := (by linarith : 0 < l / 2).trans_le hy
  have hy_mem : y ∈ Ioc (0 : ℝ) 1 := ⟨hy0, hyl.trans hl1⟩
  have hhor : ∀ z ∈ closedCubeRd a l,
      |operatorT u z y - operatorT u x y| ≤ (2 * Real.sqrt d + 2 + 2 * A') * ψ y := by
    intro z hz
    have hdist : ‖z - x‖ ≤ (2 * Real.sqrt d) * y := by
      calc
        ‖z - x‖ ≤ Real.sqrt d * l := norm_sub_le_sqrt_dim_mul_of_mem_closedCubeRd hl.le hx hz
        _ ≤ (2 * Real.sqrt d) * y := by
              have hsq : 0 ≤ Real.sqrt d := Real.sqrt_nonneg d
              nlinarith
    have h1 := abs_operatorT_sub_le_of_inKClass hu hψ hK x z hy_mem
    have hdiv : ‖z - x‖ / y ≤ 2 * Real.sqrt d := (div_le_iff₀ hy0).mpr hdist
    have h2 : (‖z - x‖ / y + 2 + 2 * A') * ψ y ≤ (2 * Real.sqrt d + 2 + 2 * A') * ψ y := by
      gcongr
      exact (hψ_pos y hy_mem).le
    exact h1.trans h2
  exact abs_cubeAvgT_sub_operatorT_aux hu2 huB hψ hA a hl hl1 ht hty hy hyl (by positivity) hhor

/-- **Lemma 2.4 analog for $\mathcal{K}_{\psi,\eta}$**: space-scale comparison between
`cubeLimitT` and `operatorT`. -/
theorem abs_cubeLimitT_sub_operatorT_le_of_inKClass {d : ℕ} {ψ η : ℝ → ℝ} {A A' : ℝ}
    {u : EuclideanSpace ℝ (Fin d) × ℝ → ℝ}
    (hu : InKClass ψ η u) (hψ : IsNonincreasingGauge ψ)
    (hA : HasIntegralAverageBound ψ A) (hK : HasKIntegralBound ψ η A')
    (a : Fin d → ℝ) {l y : ℝ} (hl : 0 < l) (hl1 : l ≤ 1)
    (hy : l / 2 ≤ y) (hyl : y ≤ l)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ closedCubeRd a l) :
    |cubeLimitT u a l - operatorT u x y| ≤
      (2 * (d : ℝ) * A + 2 * A * (2 * Real.sqrt d + 2 + 2 * A')) * ψ l := by
  obtain ⟨hu2, huB, _⟩ := (inKClass_iff ψ η u).mp hu
  obtain ⟨hψ_pos, _⟩ := (isNonincreasingGauge_iff ψ).mp hψ
  obtain ⟨_, hA_avg⟩ := (hasIntegralAverageBound_iff ψ A).mp hA
  have hint0l : IntervalIntegrable ψ volume 0 l := (hA_avg l ⟨hl, hl1⟩).1
  have hnonneg : ∀ r ∈ Ioc (0 : ℝ) l, 0 ≤ ψ r := fun r hr ↦
    (hψ_pos r ⟨hr.1, hr.2.trans hl1⟩).le
  have hlim : Tendsto (fun t ↦ |cubeAvgT u a l t - operatorT u x y|) (𝓝[>] 0)
      (𝓝 |cubeLimitT u a l - operatorT u x y|) :=
    ((tendsto_cubeAvgT_cubeLimitT hu2 huB a hl hl1 hint0l hnonneg).sub tendsto_const_nhds).abs
  refine le_of_tendsto hlim ?_
  filter_upwards [Ioo_mem_nhdsGT (by linarith : 0 < l / 2)] with t ht
  exact abs_cubeAvgT_sub_operatorT_le_of_inKClass hu hψ hA hK a hl hl1 ht.1 ht.2.le hy hyl hx

/-- **Corollary 2.3 (`corTQ`, `(2.13)`)**: oscillation of `cubeLimitT` between intersecting cubes
of sidelength `l` for `u ∈ B_{ψ, ε}`. -/
theorem abs_cubeLimitT_sub_cubeLimitT_le {d : ℕ} {ψ ε : ℝ → ℝ} {A : ℝ}
    {u : EuclideanSpace ℝ (Fin d) × ℝ → ℝ}
    (hu : InBEClass ψ ε u) (hψ : IsNonincreasingGauge ψ) (hε : IsGaugeDominated ε ψ)
    (hA : HasIntegralAverageBound ψ A)
    (a a' : Fin d → ℝ) {l : ℝ} (hl : 0 < l) (hl1 : l ≤ 1)
    (hne : (closedCubeRd a l ∩ closedCubeRd a' l).Nonempty) :
    |cubeLimitT u a l - cubeLimitT u a' l| ≤
      2 * (2 * (d : ℝ) * A + 4 * A * (2 * Real.sqrt d + 1)) * ψ l := by
  obtain ⟨x, hxa, hxa'⟩ := hne
  have h1 := abs_cubeLimitT_sub_operatorT_le hu hψ hε hA a hl hl1 (by linarith) le_rfl hxa
  have h2 := abs_cubeLimitT_sub_operatorT_le hu hψ hε hA a' hl hl1 (by linarith) le_rfl hxa'
  calc
    |cubeLimitT u a l - cubeLimitT u a' l|
        ≤ |cubeLimitT u a l - operatorT u x l| + |operatorT u x l - cubeLimitT u a' l| :=
          abs_sub_le _ _ _
    _ = |cubeLimitT u a l - operatorT u x l| + |cubeLimitT u a' l - operatorT u x l| := by
          rw [abs_sub_comm (operatorT u x l)]
    _ ≤ (2 * (d : ℝ) * A + 4 * A * (2 * Real.sqrt d + 1)) * ψ l +
          (2 * (d : ℝ) * A + 4 * A * (2 * Real.sqrt d + 1)) * ψ l := add_le_add h1 h2
    _ = 2 * (2 * (d : ℝ) * A + 4 * A * (2 * Real.sqrt d + 1)) * ψ l := by ring

/-- **Corollary 2.3 analog for $\mathcal{K}_{\psi,\eta}$**: oscillation of `cubeLimitT` between
intersecting cubes of sidelength `l`. -/
theorem abs_cubeLimitT_sub_cubeLimitT_le_of_inKClass {d : ℕ} {ψ η : ℝ → ℝ} {A A' : ℝ}
    {u : EuclideanSpace ℝ (Fin d) × ℝ → ℝ}
    (hu : InKClass ψ η u) (hψ : IsNonincreasingGauge ψ)
    (hA : HasIntegralAverageBound ψ A) (hK : HasKIntegralBound ψ η A')
    (a a' : Fin d → ℝ) {l : ℝ} (hl : 0 < l) (hl1 : l ≤ 1)
    (hne : (closedCubeRd a l ∩ closedCubeRd a' l).Nonempty) :
    |cubeLimitT u a l - cubeLimitT u a' l| ≤
      2 * (2 * (d : ℝ) * A + 2 * A * (2 * Real.sqrt d + 2 + 2 * A')) * ψ l := by
  obtain ⟨x, hxa, hxa'⟩ := hne
  have h1 := abs_cubeLimitT_sub_operatorT_le_of_inKClass hu hψ hA hK a hl hl1 (by linarith)
    le_rfl hxa
  have h2 := abs_cubeLimitT_sub_operatorT_le_of_inKClass hu hψ hA hK a' hl hl1 (by linarith)
    le_rfl hxa'
  calc
    |cubeLimitT u a l - cubeLimitT u a' l|
        ≤ |cubeLimitT u a l - operatorT u x l| + |operatorT u x l - cubeLimitT u a' l| :=
          abs_sub_le _ _ _
    _ = |cubeLimitT u a l - operatorT u x l| + |cubeLimitT u a' l - operatorT u x l| := by
          rw [abs_sub_comm (operatorT u x l)]
    _ ≤ (2 * (d : ℝ) * A + 2 * A * (2 * Real.sqrt d + 2 + 2 * A')) * ψ l +
          (2 * (d : ℝ) * A + 2 * A * (2 * Real.sqrt d + 2 + 2 * A')) * ψ l := add_le_add h1 h2
    _ = 2 * (2 * (d : ℝ) * A + 2 * A * (2 * Real.sqrt d + 2 + 2 * A')) * ψ l := by ring

end Papers.arxiv_2605_20018
