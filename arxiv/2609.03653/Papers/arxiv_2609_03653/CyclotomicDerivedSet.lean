module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiangtao Li, "The derived set of multiple
   star polylogarithms", arXiv:2609.03653, https://arxiv.org/abs/2609.03653. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.UnivalentFunctions.Subordination
public import Mathlib.Topology.DerivedSet
public import Papers.arxiv_2609_03653.Correspondence

import Mathlib.Analysis.PSeries
import Mathlib.Data.Set.Countable

/-!
# Cyclotomic Density, Derived Sets, and Open Subordination Conjecture

Formalizes Section 6 (`Theorem \ref{cyc}`), the $z = 1$ zeta-star real-slice corollary of
`Theorem \ref{one}`, the bridges between `cyclotomicStarSet` and `MultipleZeta.mvPolylogStar` /
`MultipleZeta.multipleZetaStar`, and the formal statement of the Introduction's open subordination
conjecture (`SubordinationConjecture`) from Jiangtao Li's paper *The derived set of multiple star
polylogarithms* (`arXiv:2609.03653`) under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`):

* Bridges on the unit circle and at $z = 1$: `tendsto_partialStarSum_cyclotomic`,
  `mem_cyclotomicStarSet_iff_eq_finH`, `finLi_eq_mvPolylogStar_of_unitCircle`, and
  `finH_mem_cyclotomicStarSet`.
* Countability and inclusion: `countable_cyclotomicStarSet` and
  `cyclotomicStarSet_subset_openRightHalfPlaneHo`.
* Density and higher derived sets (**Theorem `\ref{cyc}`**):
  `tendsto_finH_singleton_neg_one`, `openRightHalfPlaneHo_subset_closure_cyclotomicStarSet`,
  `closure_cyclotomicStarSet`, `derivedSet_cyclotomicStarSet`,
  `iterate_derivedSet_cyclotomicStarSet`, and the combined headline `thm_cyc`.
* Real slice at $z = 1$: `etaOne_bijOn`.
* Open conjecture from the Introduction (stated strictly as a `Prop` definition, never an axiom):
  `SubordinationConjecture`.

## Source correspondence

Corresponds to Theorem `\ref{cyc}` (Section 1 and Section 6), the $z = 1$ remark following
Theorem `\ref{one}` (Section 1), and the open Conjecture (Section 1) of
`The_derived_set_of_multiple_star_polylogarithms.tex`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set Topology
open scoped unitInterval BigOperators

namespace Papers.arxiv_2609_03653

/-! ### 1. Bridges for Cyclotomic Multiple Zeta-Star Values -/

section CyclotomicBridges

private lemma norm_eq_one_of_pow_eq_one {z : ℂ} {N : ℕ} (hN : 1 ≤ N) (hz : z ^ N = 1) :
    ‖z‖ = 1 := by
  have hpow : ‖z‖ ^ N = 1 := by rw [← norm_pow, hz, norm_one]
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg z) (by omega)).mp hpow

private lemma head_ge_two_of_head?_ne_some_one {k : List ℕ+} (hk : k ≠ [])
    (h1 : k.head? ≠ some 1) : 2 ≤ (k.head hk : ℕ) := by
  rcases k with _ | ⟨a, ks⟩
  · exact (hk rfl).elim
  · simp only [List.head?_cons, ne_eq, Option.some.injEq] at h1
    simp only [List.head_cons]
    have ha : 1 ≤ (a : ℕ) := a.2
    have hne : (a : ℕ) ≠ 1 := fun h ↦ h1 (Subtype.ext h)
    omega

/-- For any root of unity `z` and nonempty index `k` with `(k₁, z) ≠ (1, 1)`, the finite outer
partial sums `partialStarSum k z N` converge to `finH k z`. -/
theorem tendsto_partialStarSum_cyclotomic {N : ℕ} (hN : 1 ≤ N) {z : ℂ} (hz : z ^ N = 1)
    {k : List ℕ+} (hk : k ≠ []) (hadm : k.head? ≠ some 1 ∨ z ≠ 1) :
    Tendsto (partialStarSum k z) atTop (𝓝 (finH k z)) := by
  have hnorm : z ∈ unitCircleSet := mem_unitCircleSet_iff.mpr (norm_eq_one_of_pow_eq_one hN hz)
  by_cases hz1 : z = 1
  · subst hz1
    have hk2 : 2 ≤ (k.head hk : ℕ) :=
      head_ge_two_of_head?_ne_some_one hk (hadm.resolve_right fun h ↦ h rfl)
    have hhas : HasSum (fun n : ℕ ↦ (coeffA k n : ℂ) * (1 : ℂ) ^ n) (finH k 1) := by
      have hreal := hasSum_coeffA_one_of_head_ge_two hk hk2
      simpa only [one_pow, mul_one, Complex.ofRealCLM_apply,
        finH_one_eq_multipleZetaStar hk hk2] using Complex.ofRealCLM.hasSum hreal
    rw [show partialStarSum k 1 = fun N ↦ ∑ n ∈ Finset.range N, (coeffA k n : ℂ) * (1 : ℂ) ^ n from
      funext fun N ↦ partialStarSum_def k 1 N]
    exact hhas.tendsto_sum_nat
  · exact tendsto_partialStarSum_unitCircle hk ⟨hnorm, hz1⟩

/-- Identification of `finLi k z` with `MultipleZeta.mvPolylogStar` on `unitCircleSet` whenever
`(k₁, z) ≠ (1, 1)`. -/
theorem finLi_eq_mvPolylogStar_of_unitCircle {k : List ℕ+} (hk : k ≠ []) {z : ℂ}
    (hz : z ∈ unitCircleSet) (hadm : k.head? ≠ some 1 ∨ z ≠ 1) :
    finLi k z = MultipleZeta.mvPolylogStar (k.map PNat.val)
      (z :: List.replicate (k.length - 1) 1) := by
  rw [finLi_def]
  have hlen : (k.map PNat.val).length = (z :: List.replicate (k.length - 1) 1).length := by
    cases k with | nil => exact (hk rfl).elim | cons _ _ => simp
  have hk_ge1 : ∀ c ∈ k.map PNat.val, 1 ≤ c := pnat_map_ge_one k
  have hx_le1 : ∀ w ∈ z :: List.replicate (k.length - 1) 1, ‖w‖ ≤ 1 := by
    intro w hw
    rcases List.mem_cons.mp hw with rfl | hmem
    · exact (mem_unitCircleSet_iff.mp hz).le
    · rw [List.eq_of_mem_replicate hmem]; simp
  have hadm' : (k.map PNat.val).head? ≠ some 1 ∨
      (z :: List.replicate (k.length - 1) 1).head? ≠ some 1 := by
    rcases hadm with h1 | hz1
    · left
      cases k with
      | nil => exact (hk rfl).elim
      | cons a ks =>
        simp only [List.map_cons, List.head?_cons, ne_eq, Option.some.injEq] at h1 ⊢
        exact fun h ↦ h1 (Subtype.ext h)
    · right; simp [hz1]
  have ht2 := MultipleZeta.tendsto_mvHarmonicStarSum_of_norm_le_one hlen hk_ge1 hx_le1 hadm'
  simp_rw [← partialStarSum_eq_mvHarmonicStarSum hk z] at ht2
  have ht1 : Tendsto (fun N ↦ z * partialStarSum k z N) atTop (𝓝 (z * finH k z)) := by
    by_cases hz1 : z = 1
    · subst hz1
      exact tendsto_const_nhds.mul
        (tendsto_partialStarSum_cyclotomic (N := 1) le_rfl (by simp) hk hadm)
    · exact tendsto_const_nhds.mul (tendsto_partialStarSum_unitCircle hk ⟨hz, hz1⟩)
  exact tendsto_nhds_unique ht1 ht2

/-- Characterization of `cyclotomicStarSet` as values `finH k z` at roots of unity `z` with
`(k₁, z) ≠ (1, 1)`. -/
theorem mem_cyclotomicStarSet_iff_eq_finH {w : ℂ} :
    w ∈ cyclotomicStarSet ↔
      ∃ (N : ℕ) (_ : 1 ≤ N) (z : ℂ) (_ : z ^ N = 1) (k : List ℕ+) (_ : k ≠ []),
        (k.head? ≠ some 1 ∨ z ≠ 1) ∧ w = finH k z := by
  rw [mem_cyclotomicStarSet_iff]
  constructor
  · rintro ⟨N, hN, z, hz, k, hk, hadm, ht⟩
    exact ⟨N, hN, z, hz, k, hk, hadm,
      tendsto_nhds_unique ht (tendsto_partialStarSum_cyclotomic hN hz hk hadm)⟩
  · rintro ⟨N, hN, z, hz, k, hk, hadm, rfl⟩
    exact ⟨N, hN, z, hz, k, hk, hadm, tendsto_partialStarSum_cyclotomic hN hz hk hadm⟩

/-- Every admissible evaluation `finH k z` at a root of unity `z` belongs to `cyclotomicStarSet`. -/
theorem finH_mem_cyclotomicStarSet {N : ℕ} (hN : 1 ≤ N) {z : ℂ} (hz : z ^ N = 1)
    {k : List ℕ+} (hk : k ≠ []) (hadm : k.head? ≠ some 1 ∨ z ≠ 1) :
    finH k z ∈ cyclotomicStarSet :=
  mem_cyclotomicStarSet_iff_eq_finH.mpr ⟨N, hN, z, hz, k, hk, hadm, rfl⟩

end CyclotomicBridges

/-! ### 2. Countability and Containment in $\mathcal{H}^o$ -/

section CountabilityAndInclusion

private lemma exists_nat_int_exp_of_pow_eq_one {N : ℕ} (hN : 1 ≤ N) {z : ℂ} (hz : z ^ N = 1) :
    ∃ p : ℕ × ℤ, Complex.exp (Complex.I * (2 * Real.pi * (p.2 : ℝ) / ((p.1 : ℝ) + 1))) = z := by
  have hnorm : ‖z‖ = 1 := norm_eq_one_of_pow_eq_one hN hz
  have hexp : Complex.exp (Complex.I * z.arg) = z := by
    have h := Complex.norm_mul_exp_arg_mul_I z
    rw [hnorm, Complex.ofReal_one, one_mul, mul_comm] at h
    exact h
  have hpow : Complex.exp ((N : ℂ) * (Complex.I * z.arg)) = 1 := by
    rw [Complex.exp_nat_mul, hexp, hz]
  obtain ⟨m, hm⟩ := Complex.exp_eq_one_iff.mp hpow
  refine ⟨(N - 1, m), ?_⟩
  dsimp only
  have hN_cast : ((((N - 1 : ℕ) : ℝ) : ℂ) + 1) = (N : ℂ) := by
    have : (N - 1) + 1 = N := Nat.sub_add_cancel hN
    exact_mod_cast this
  rw [hN_cast]
  have hN_ne : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have harg : Complex.I * (2 * Real.pi * ((m : ℝ) : ℂ) / (N : ℂ)) = Complex.I * z.arg := by
    have h1 : (N : ℂ) * (Complex.I * z.arg) = Complex.I * ((m : ℂ) * (2 * Real.pi)) := by
      rw [hm]; ring
    have h2 : Complex.I * z.arg = Complex.I * ((m : ℂ) * (2 * Real.pi)) / (N : ℂ) :=
      eq_div_of_mul_eq hN_ne (by rw [mul_comm]; exact h1)
    rw [h2]; push_cast; ring
  rw [harg, hexp]

/-- The cyclotomic multiple zeta-star family $\mathcal{C}^\star$ is countable. -/
theorem countable_cyclotomicStarSet : cyclotomicStarSet.Countable := by
  let f : (ℕ × ℤ) × List ℕ+ → ℂ := fun p ↦
    finH p.2 (Complex.exp (Complex.I * (2 * Real.pi * (p.1.2 : ℝ) / ((p.1.1 : ℝ) + 1))))
  refine (Set.countable_range f).mono fun w hw ↦ ?_
  obtain ⟨N, hN, z, hz, k, hk, _, rfl⟩ := mem_cyclotomicStarSet_iff_eq_finH.mp hw
  obtain ⟨p, hp⟩ := exists_nat_int_exp_of_pow_eq_one hN hz
  exact ⟨(p, k), by dsimp only [f]; rw [hp]⟩

/-- For every nonempty finite index `k` and $z \in S^1 \setminus \{1\}$,
$\mathrm{Re}\, H_{\mathbf{k}}(z) > \frac{1}{2}$. -/
theorem one_half_lt_re_finH_unitCircle {k : List ℕ+} (hk : k ≠ []) {z : ℂ}
    (hz : z ∈ unitCircleSet \ {1}) : (1 / 2 : ℝ) < (finH k z).re := by
  have hz_slit : z ∈ slitOne :=
    halfPlaneD_subset_slitOne (unitCircleSet_sub_one_subset_halfPlaneD hz)
  have hcont_ker : ContinuousOn (fun t : ℝ ↦ (1 - (t : ℂ) * z)⁻¹) (Set.Icc 0 1) := by
    refine ContinuousOn.inv₀ (by fun_prop) fun t ht ↦ ?_
    rw [mul_comm]; exact one_sub_mul_ne_zero_of_mem_slitOne hz_slit t ht.1 ht.2
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont_ker
  have hint_prod : IntegrableOn (fun t : ℝ ↦ (sigmaDensity k t : ℂ) * (1 - (t : ℂ) * z)⁻¹)
      (Set.Ioo 0 1) volume := by
    refine ((sigmaDensity_integrableOn hk).norm.smul M).mono' ?_ ?_
    · exact ((Complex.continuous_ofReal.comp_continuousOn
          (sigmaDensity_continuousOn hk)).aestronglyMeasurable isOpen_Ioo.measurableSet).mul
        ((hcont_ker.mono Set.Ioo_subset_Icc_self).aestronglyMeasurable isOpen_Ioo.measurableSet)
    · refine (ae_restrict_iff' measurableSet_Ioo).mpr (ae_of_all _ fun t ht ↦ ?_)
      dsimp only [Pi.smul_apply]
      rw [norm_mul, Complex.norm_real, smul_eq_mul, mul_comm]
      exact mul_le_mul_of_nonneg_right (hM t (Set.Ioo_subset_Icc_self ht)) (norm_nonneg _)
  have hre_eq : (finH k z).re - 1 / 2 =
      ∫ t in Set.Ioo (0 : ℝ) 1, sigmaDensity k t * (((1 - (t : ℂ) * z)⁻¹).re - 1 / 2) := by
    rw [finH_eq_integral_sigmaDensity hk z hz_slit,
      show (∫ t in Set.Ioo (0 : ℝ) 1, (sigmaDensity k t : ℂ) / (1 - (t : ℂ) * z)) =
        ∫ t in Set.Ioo (0 : ℝ) 1, (sigmaDensity k t : ℂ) * (1 - (t : ℂ) * z)⁻¹ by
        simp_rw [div_eq_mul_inv]]
    have hre := integral_re hint_prod
    simp only [RCLike.re_to_complex] at hre
    rw [← hre]
    have hint_re : IntegrableOn
        (fun t : ℝ ↦ ((sigmaDensity k t : ℂ) * (1 - (t : ℂ) * z)⁻¹).re) (Set.Ioo 0 1) volume := by
      simpa only [RCLike.re_to_complex] using hint_prod.re
    have h1 : (1 / 2 : ℝ) = ∫ t in Set.Ioo (0 : ℝ) 1, sigmaDensity k t * (1 / 2 : ℝ) := by
      rw [integral_mul_const, integral_sigmaDensity_eq_one hk, one_mul]
    conv_lhs => rw [h1]
    rw [← integral_sub hint_re ((sigmaDensity_integrableOn hk).mul_const (1 / 2))]
    refine setIntegral_congr_fun measurableSet_Ioo fun t _ ↦ ?_
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    ring
  suffices hpos : 0 < ∫ t in Set.Ioo (0 : ℝ) 1,
      sigmaDensity k t * (((1 - (t : ℂ) * z)⁻¹).re - 1 / 2) by linarith
  have hnonneg : ∀ t ∈ Set.Ioo (0 : ℝ) 1,
      0 ≤ sigmaDensity k t * (((1 - (t : ℂ) * z)⁻¹).re - 1 / 2) := fun t ht ↦ by
    rw [re_inv_one_sub_mul_sub_half hz (Set.Ioo_subset_Icc_self ht)]
    have hden_pos : 0 < 2 * ‖1 - (t : ℂ) * z‖ ^ 2 := by
      have hne : 1 - (t : ℂ) * z ≠ 0 := by
        rw [mul_comm]
        exact one_sub_mul_ne_zero_of_mem_slitOne hz_slit t ht.1.le ht.2.le
      positivity
    have hnum_pos : 0 < 1 - t ^ 2 := by nlinarith [ht.1, ht.2]
    exact mul_nonneg (sigmaDensity_pos hk t ht).le (div_pos hnum_pos hden_pos).le
  have hcont_g : ContinuousOn (fun t : ℝ ↦ sigmaDensity k t * (((1 - (t : ℂ) * z)⁻¹).re - 1 / 2))
      (Set.Ioo 0 1) :=
    (sigmaDensity_continuousOn hk).mul
      (((Complex.continuous_re.comp_continuousOn (hcont_ker.mono Set.Ioo_subset_Icc_self)).sub
        continuousOn_const))
  have hint_g : IntegrableOn (fun t : ℝ ↦ sigmaDensity k t * (((1 - (t : ℂ) * z)⁻¹).re - 1 / 2))
      (Set.Ioo 0 1) volume := by
    refine ((hint_prod.re).sub ((sigmaDensity_integrableOn hk).mul_const (1 / 2))).congr_fun
      (fun t _ ↦ ?_) measurableSet_Ioo
    dsimp only [Pi.sub_apply]
    simp only [RCLike.re_to_complex, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero]
    ring
  have hpos_half : 0 < sigmaDensity k (1 / 2) * (((1 - ((1 / 2 : ℝ) : ℂ) * z)⁻¹).re - 1 / 2) := by
    have hhalf : (1 / 2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
    rw [re_inv_one_sub_mul_sub_half hz (Set.Ioo_subset_Icc_self hhalf)]
    have hne : 1 - ((1 / 2 : ℝ) : ℂ) * z ≠ 0 := by
      rw [mul_comm]
      exact one_sub_mul_ne_zero_of_mem_slitOne hz_slit (1 / 2) (by norm_num) (by norm_num)
    exact mul_pos (sigmaDensity_pos hk (1 / 2) hhalf)
      (div_pos (by norm_num) (by positivity))
  have hnhds : ∀ᶠ t in 𝓝 (1 / 2 : ℝ),
      0 < sigmaDensity k t * (((1 - (t : ℂ) * z)⁻¹).re - 1 / 2) :=
    (hcont_g.continuousAt (isOpen_Ioo.mem_nhds ⟨by norm_num, by norm_num⟩)).eventually
      (Ioi_mem_nhds hpos_half)
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp hnhds
  let ε := min δ (1 / 4 : ℝ)
  have hε : 0 < ε := lt_min hδ (by norm_num)
  have hsub : Set.Icc (1 / 2 - ε / 2) (1 / 2 + ε / 2) ⊆ Set.Ioo (0 : ℝ) 1 := fun t ht ↦
    ⟨by linarith [min_le_right δ (1 / 4 : ℝ), ht.1], by linarith [min_le_right δ (1 / 4 : ℝ), ht.2]⟩
  have hsub_ball : Set.Icc (1 / 2 - ε / 2) (1 / 2 + ε / 2) ⊆ Metric.ball (1 / 2 : ℝ) δ :=
    fun t ht ↦ by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      have hε_le : ε ≤ δ := min_le_left δ (1 / 4 : ℝ)
      constructor <;> linarith [ht.1, ht.2]
  have hne_Icc : (Set.Icc (1 / 2 - ε / 2) (1 / 2 + ε / 2)).Nonempty :=
    ⟨1 / 2, by linarith, by linarith⟩
  obtain ⟨t₀, ht₀, hmin⟩ := isCompact_Icc.exists_isMinOn hne_Icc (hcont_g.mono hsub)
  have hm_pos : 0 < sigmaDensity k t₀ * (((1 - (t₀ : ℂ) * z)⁻¹).re - 1 / 2) :=
    hball (hsub_ball ht₀)
  calc (0 : ℝ)
      < (sigmaDensity k t₀ * (((1 - (t₀ : ℂ) * z)⁻¹).re - 1 / 2)) * ε := mul_pos hm_pos hε
    _ = ∫ _ in Set.Icc (1 / 2 - ε / 2) (1 / 2 + ε / 2),
          (sigmaDensity k t₀ * (((1 - (t₀ : ℂ) * z)⁻¹).re - 1 / 2)) := by
        rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Icc,
          ENNReal.toReal_ofReal (by linarith)]
        ring
    _ ≤ ∫ t in Set.Icc (1 / 2 - ε / 2) (1 / 2 + ε / 2),
          sigmaDensity k t * (((1 - (t : ℂ) * z)⁻¹).re - 1 / 2) := by
        refine setIntegral_mono_on (integrableOn_const (by simp)) (hint_g.mono_set hsub)
          measurableSet_Icc fun t ht ↦ hmin ht
    _ ≤ ∫ t in Set.Ioo (0 : ℝ) 1,
          sigmaDensity k t * (((1 - (t : ℂ) * z)⁻¹).re - 1 / 2) := by
        exact setIntegral_mono_set hint_g
          ((ae_restrict_iff' measurableSet_Ioo).mpr (ae_of_all _ hnonneg))
          (Eventually.of_forall hsub)

/-- The cyclotomic multiple zeta-star family satisfies $\mathcal{C}^\star \subseteq \mathcal{H}^o$.
-/
theorem cyclotomicStarSet_subset_openRightHalfPlaneHo :
    cyclotomicStarSet ⊆ openRightHalfPlaneHo := by
  intro w hw
  obtain ⟨N, hN, z, hz, k, hk, hadm, rfl⟩ := mem_cyclotomicStarSet_iff_eq_finH.mp hw
  rw [mem_openRightHalfPlaneHo_iff]
  by_cases hz1 : z = 1
  · subst hz1
    have hk2 : 2 ≤ (k.head hk : ℕ) :=
      head_ge_two_of_head?_ne_some_one hk (hadm.resolve_right fun h ↦ h rfl)
    have hsum := hasSum_coeffA_one_of_head_ge_two hk hk2
    have hge : coeffA k 0 + coeffA k 1 ≤ MultipleZeta.multipleZetaStar (k.map PNat.val) := by
      have hpair : ∑ n ∈ ({0, 1} : Finset ℕ), coeffA k n = coeffA k 0 + coeffA k 1 :=
        Finset.sum_pair (by decide)
      rw [← hpair, ← hsum.tsum_eq]
      exact hsum.summable.sum_le_tsum ({0, 1} : Finset ℕ) (fun n _ ↦ coeffA_nonneg k n)
    rw [finH_one_eq_multipleZetaStar hk hk2, Complex.ofReal_re]
    linarith [coeffA_zero hk, coeffA_pos hk 1]
  · exact one_half_lt_re_finH_unitCircle hk
      ⟨mem_unitCircleSet_iff.mpr (norm_eq_one_of_pow_eq_one hN hz), hz1⟩

end CountabilityAndInclusion

/-! ### 3. Density in $\mathcal{H}^o$ and Higher Derived Sets (`Theorem \ref{cyc}`) -/

section DensityAndDerivedSets

/-- As $q \to +\infty$, $H_{(q)}(-1) = \sum_{m=1}^\infty \frac{(-1)^{m-1}}{m^q} \to 1$. -/
theorem tendsto_finH_singleton_neg_one :
    Tendsto (fun q : ℕ ↦ finH [⟨q + 1, Nat.succ_pos q⟩] (-1)) atTop (𝓝 (1 : ℂ)) := by
  have hsum2 : Summable fun n : ℕ ↦ 1 / ((n : ℝ) + 2) ^ 2 := by
    simpa [one_div, Function.comp_def, Nat.cast_add, Nat.cast_ofNat] using
      (Real.summable_one_div_nat_pow.mpr (by decide : 1 < 2)).comp_injective
        (add_left_injective 2)
  set C : ℝ := ∑' n : ℕ, 1 / ((n : ℝ) + 2) ^ 2
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero_norm' ?_ (by
    simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity)
      (by norm_num : (2 : ℝ)⁻¹ < 1)).comp (tendsto_sub_atTop_nat 1)).mul_const C)
  filter_upwards [eventually_ge_atTop 1] with q hq
  let qp : ℕ+ := ⟨q + 1, Nat.succ_pos q⟩
  have hterm_le (n : ℕ) : ‖(coeffA [qp] (n + 1) : ℂ) * (-1 : ℂ) ^ (n + 1)‖ ≤
      ((2 : ℝ)⁻¹) ^ (q - 1) * (1 / ((n : ℝ) + 2) ^ 2) := by
    rw [norm_mul, norm_pow, norm_neg, norm_one, one_pow, mul_one, Complex.norm_real,
      Real.norm_of_nonneg (coeffA_nonneg [qp] (n + 1)), coeffA_singleton]
    have hbase : ((n + 1 : ℕ) : ℝ) + 1 = (n : ℝ) + 2 := by push_cast; ring
    rw [hbase]
    have hexp : (qp : ℕ) = (q - 1) + 2 := by change q + 1 = (q - 1) + 2; omega
    rw [hexp, pow_add, inv_pow, one_div, one_div, ← mul_inv]
    exact inv_anti₀ (mul_pos (pow_pos (by norm_num) _) (sq_pos_of_pos (by positivity)))
      (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) (by linarith) _) (sq_nonneg _))
  have hnorm_sum_shift : Summable fun n : ℕ ↦ ‖(coeffA [qp] (n + 1) : ℂ) * (-1 : ℂ) ^ (n + 1)‖ :=
    (hsum2.mul_left (((2 : ℝ)⁻¹) ^ (q - 1))).of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm_le
  have hsum_full : Summable fun n : ℕ ↦ (coeffA [qp] n : ℂ) * (-1 : ℂ) ^ n :=
    (summable_nat_add_iff 1).mp hnorm_sum_shift.of_norm
  have hfinH_eq : finH [qp] (-1) = ∑' n : ℕ, (coeffA [qp] n : ℂ) * (-1 : ℂ) ^ n := by
    have ht1 : Tendsto (partialStarSum [qp] (-1)) atTop (𝓝 (finH [qp] (-1))) :=
      tendsto_partialStarSum_unitCircle (List.cons_ne_nil qp []) ⟨by simp, by norm_num⟩
    have ht2 : Tendsto (partialStarSum [qp] (-1)) atTop
        (𝓝 (∑' n : ℕ, (coeffA [qp] n : ℂ) * (-1 : ℂ) ^ n)) := by
      rw [show partialStarSum [qp] (-1) =
        fun N ↦ ∑ n ∈ Finset.range N, (coeffA [qp] n : ℂ) * (-1 : ℂ) ^ n from
        funext fun N ↦ partialStarSum_def [qp] (-1) N]
      exact hsum_full.hasSum.tendsto_sum_nat
    exact tendsto_nhds_unique ht1 ht2
  have hsub : finH [qp] (-1) - 1 = ∑' n : ℕ, (coeffA [qp] (n + 1) : ℂ) * (-1 : ℂ) ^ (n + 1) := by
    rw [hfinH_eq, hsum_full.tsum_eq_zero_add, pow_zero, mul_one,
      coeffA_zero (List.cons_ne_nil qp []), Complex.ofReal_one, add_sub_cancel_left]
  rw [Real.norm_of_nonneg (norm_nonneg _), hsub]
  exact (norm_tsum_le_tsum_norm hnorm_sum_shift).trans <|
    (hnorm_sum_shift.tsum_le_tsum hterm_le (hsum2.mul_left _)).trans_eq
      (by rw [tsum_mul_left, inv_pow])

private lemma exists_roots_of_unity_tendsto {z : ℂ} (hz : z ∈ unitCircleSet \ {1}) :
    ∃ (N : ℕ → ℕ) (ζ : ℕ → ℂ),
      (∀ r, 1 ≤ N r) ∧ (∀ r, ζ r ^ N r = 1) ∧ (∀ᶠ r in atTop, ζ r ≠ 1) ∧
        Tendsto ζ atTop (𝓝 z) := by
  have hnorm : ‖z‖ = 1 := mem_unitCircleSet_iff.mp hz.1
  have hexp_arg : Complex.exp (Complex.I * z.arg) = z := by
    have h := Complex.norm_mul_exp_arg_mul_I z
    rw [hnorm, Complex.ofReal_one, one_mul, mul_comm] at h; exact h
  have harg_ne : z.arg ≠ 0 := fun h0 ↦ hz.2 (by rw [← hexp_arg, h0]; simp)
  have hpi : (0 : ℝ) < 2 * Real.pi := by positivity
  let α : ℝ := z.arg / (2 * Real.pi)
  have hα_ne : α ≠ 0 := div_ne_zero harg_ne hpi.ne'
  have hα_range : -1 / 2 < α ∧ α ≤ 1 / 2 := by
    have h1 := Complex.neg_pi_lt_arg z
    have h2 := Complex.arg_le_pi z
    constructor
    · rw [div_lt_div_iff₀ (by norm_num) hpi]; linarith
    · rw [div_le_div_iff₀ hpi (by norm_num)]; linarith
  let N : ℕ → ℕ := fun r ↦ r + 3
  let m : ℕ → ℤ := fun r ↦ ⌊(N r : ℝ) * α⌋
  let ζ : ℕ → ℂ := fun r ↦ Complex.exp (Complex.I * (2 * Real.pi * (m r : ℝ) / (N r : ℝ)))
  have hfrac_tend : Tendsto (fun r : ℕ ↦ (m r : ℝ) / (N r : ℝ)) atTop (𝓝 α) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero_norm' (a := fun r : ℕ ↦ 1 / (N r : ℝ)) ?_ ?_
    · refine Eventually.of_forall fun r ↦ ?_
      have hN_pos : (0 : ℝ) < (N r : ℝ) := by dsimp only [N]; positivity
      have hle1 : (m r : ℝ) ≤ (N r : ℝ) * α := Int.floor_le _
      have hle2 : (N r : ℝ) * α < (m r : ℝ) + 1 := Int.lt_floor_add_one _
      have hdiv1 : (m r : ℝ) / (N r : ℝ) ≤ α := (div_le_iff₀ hN_pos).mpr (by linarith)
      have hdiv2 : α < ((m r : ℝ) + 1) / (N r : ℝ) := (lt_div_iff₀ hN_pos).mpr (by linarith)
      have hsplit : ((m r : ℝ) + 1) / (N r : ℝ) = (m r : ℝ) / (N r : ℝ) + 1 / (N r : ℝ) := by ring
      rw [Real.norm_of_nonneg (norm_nonneg _), Real.norm_eq_abs, abs_le]
      constructor <;> linarith [div_pos one_pos hN_pos]
    · simpa [N, one_div, Function.comp_def, Nat.cast_add, Nat.cast_ofNat] using
        tendsto_inv_atTop_zero.comp
          (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 3))
  refine ⟨N, ζ, fun r ↦ by dsimp only [N]; omega, fun r ↦ ?_, ?_, ?_⟩
  · dsimp only [ζ]
    rw [← Complex.exp_nat_mul]
    have hN_ne : (N r : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by dsimp only [N]; omega)
    rw [show (N r : ℂ) * (Complex.I * (2 * Real.pi * (m r : ℝ) / (N r : ℝ))) =
      (m r : ℂ) * (2 * Real.pi * Complex.I) by push_cast; field_simp [hN_ne]]
    exact Complex.exp_int_mul_two_pi_mul_I (m r)
  · have h_in : ∀ᶠ r in atTop, (m r : ℝ) / (N r : ℝ) ∈ Set.Ioo (-1 : ℝ) 1 \ {0} := by
      rcases lt_or_gt_of_ne hα_ne with hneg | hpos
      · filter_upwards [hfrac_tend.eventually (Ioo_mem_nhds (by linarith : (-1 : ℝ) < α) hneg)]
          with r hr
        exact ⟨⟨hr.1, hr.2.trans one_pos⟩, hr.2.ne⟩
      · filter_upwards [hfrac_tend.eventually (Ioo_mem_nhds hpos (by linarith : α < (1 : ℝ)))]
          with r hr
        exact ⟨⟨(by linarith : (-1 : ℝ) < 0).trans hr.1, hr.2⟩, hr.1.ne'⟩
    filter_upwards [h_in] with r ⟨⟨hgt, hlt⟩, hne0⟩ hζ1
    obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.mp hζ1
    have hpi_ne : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
      exact mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
        Complex.I_ne_zero
    have hEqC : (((m r : ℝ) / (N r : ℝ) : ℝ) : ℂ) = (k : ℂ) := by
      have h1 : (((m r : ℝ) / (N r : ℝ) : ℝ) : ℂ) * (2 * Real.pi * Complex.I) =
          (k : ℂ) * (2 * Real.pi * Complex.I) := by
        rw [← hk]; push_cast; ring
      exact mul_right_cancel₀ hpi_ne h1
    have hEqR : (m r : ℝ) / (N r : ℝ) = (k : ℝ) := by exact_mod_cast hEqC
    have hk0 : k = 0 := by
      have h1 : (-1 : ℤ) < k := by exact_mod_cast (hEqR ▸ hgt)
      have h2 : k < (1 : ℤ) := by exact_mod_cast (hEqR ▸ hlt)
      omega
    exact hne0 (by rw [hEqR, hk0]; simp)
  · have hθ_tend : Tendsto (fun r : ℕ ↦ 2 * Real.pi * ((m r : ℝ) / (N r : ℝ))) atTop (𝓝 z.arg) := by
      simpa [α, mul_div_cancel₀ _ hpi.ne'] using hfrac_tend.const_mul (2 * Real.pi)
    have harg_tend : Tendsto (fun r : ℕ ↦ Complex.I * (2 * Real.pi * (m r : ℝ) / (N r : ℝ)))
        atTop (𝓝 (Complex.I * z.arg)) := by
      simpa [mul_div_assoc, Function.comp_def] using
        ((Complex.continuous_ofReal.tendsto z.arg).comp hθ_tend).const_mul Complex.I
    simpa [ζ, hexp_arg, Function.comp_def] using (Complex.continuous_exp.tendsto _).comp harg_tend

/-- Every point of $\mathcal{H}^o$ lies in the closure of $\mathcal{C}^\star$. -/
theorem openRightHalfPlaneHo_subset_closure_cyclotomicStarSet :
    openRightHalfPlaneHo ⊆ closure cyclotomicStarSet := by
  intro w hw
  by_cases hw1 : w = 1
  · subst hw1
    refine mem_closure_of_tendsto tendsto_finH_singleton_neg_one (Eventually.of_forall fun q ↦ ?_)
    exact finH_mem_cyclotomicStarSet (N := 2) (by norm_num) (by norm_num)
      (List.cons_ne_nil _ _) (Or.inr (by norm_num))
  · have hwH : w ∈ rightHalfPlaneH \ {1} :=
      ⟨mem_rightHalfPlaneH_iff.mpr (mem_openRightHalfPlaneHo_iff.mp hw).le, hw1⟩
    obtain ⟨⟨z, k⟩, hp, hval⟩ := etaS_bijOn.surjOn hwH
    dsimp only at hval
    obtain ⟨hz_circ, hz1_imp⟩ := mem_tildeSTSet_iff.mp hp
    by_cases hz1 : z = 1
    · subst hz1
      have hk_adm : k ∈ admInfSet := hz1_imp rfl
      have hk2 : 2 ≤ (k 0 : ℕ) := (mem_admInfSet_iff.mp hk_adm).1
      obtain ⟨L, _, hL_tend, hL_eq⟩ := tendsto_multipleZetaStar_infPrefix_of_mem_admInfSet hk_adm
      have ht : Tendsto (fun r ↦ finH (infPrefix k (r + 1)) 1) atTop (𝓝 w) := by
        rw [← hval, hL_eq]
        have heq : (fun r ↦ finH (infPrefix k (r + 1)) 1) = fun r ↦
            ((MultipleZeta.multipleZetaStar ((infPrefix k (r + 1)).map PNat.val) : ℝ) : ℂ) :=
          funext fun r ↦ finH_one_eq_multipleZetaStar (infPrefix_succ_ne_nil k r) (by
            have hhead : (infPrefix k (r + 1)).head (infPrefix_succ_ne_nil k r) = k 0 := by
              rw [List.head_eq_getElem_zero, infPrefix_getElem]
            rw [hhead]; exact hk2)
        rw [heq]
        exact (Complex.continuous_ofReal.tendsto L).comp hL_tend
      refine mem_closure_of_tendsto ht (Eventually.of_forall fun r ↦ ?_)
      refine finH_mem_cyclotomicStarSet (N := 1) le_rfl (by simp) (infPrefix_succ_ne_nil k r)
        (Or.inl ?_)
      have hhead : (infPrefix k (r + 1)).head? = some (k 0) := by
        rw [List.head?_eq_some_head (infPrefix_succ_ne_nil k r), List.head_eq_getElem_zero,
          infPrefix_getElem]
      rw [hhead, ne_eq, Option.some.injEq]
      intro hEq; have : (k 0 : ℕ) = 1 := congrArg PNat.val hEq; omega
    · have hz_D : z ∈ halfPlaneD := unitCircleSet_sub_one_subset_halfPlaneD ⟨hz_circ, hz1⟩
      obtain ⟨N, ζ, hN, hζ_pow, hζ_ne1, hζ_tend⟩ := exists_roots_of_unity_tendsto ⟨hz_circ, hz1⟩
      have hterm1 : Tendsto (fun r ↦ finH (infPrefix k (r + 1)) (ζ r) - infH k (ζ r))
          atTop (𝓝 0) := by
        rw [Metric.tendsto_nhds]
        intro ε hε
        obtain ⟨t, ht_nhds, ht_unif⟩ :=
          tendstoLocallyUniformlyOn_finH_infPrefix_halfPlaneD k _ (Metric.dist_mem_uniformity hε)
            z hz_D
        have ht_full : t ∈ 𝓝 z := by
          rwa [isOpen_halfPlaneD.nhdsWithin_eq hz_D] at ht_nhds
        filter_upwards [ht_unif, hζ_tend.eventually ht_full] with r hr hmem
        simpa [dist_eq_norm, norm_sub_rev] using hr (ζ r) hmem
      have hterm2 : Tendsto (fun r ↦ infH k (ζ r)) atTop (𝓝 w) := by
        rw [← hval]
        exact ((differentiableOn_infH_halfPlaneD k).continuousOn.continuousAt
          (isOpen_halfPlaneD.mem_nhds hz_D)).tendsto.comp hζ_tend
      have hcomb : Tendsto (fun r ↦ finH (infPrefix k (r + 1)) (ζ r)) atTop (𝓝 w) := by
        simpa using hterm1.add hterm2
      refine mem_closure_of_tendsto hcomb ?_
      filter_upwards [hζ_ne1] with r hr
      exact finH_mem_cyclotomicStarSet (hN r) (hζ_pow r) (infPrefix_succ_ne_nil k r) (Or.inr hr)

/-- The closure of the open right half-plane $\mathcal{H}^o$ is $\mathcal{H}$. -/
theorem closure_openRightHalfPlaneHo : closure openRightHalfPlaneHo = rightHalfPlaneH := by
  have hclosed : IsClosed rightHalfPlaneH := by
    rw [rightHalfPlaneH_def]; exact isClosed_le continuous_const Complex.continuous_re
  refine Set.Subset.antisymm
    (closure_minimal (fun w hw ↦
      mem_rightHalfPlaneH_iff.mpr (mem_openRightHalfPlaneHo_iff.mp hw).le) hclosed)
    fun w hw ↦ ?_
  have ht : Tendsto (fun n : ℕ ↦ w + ((((n : ℝ) + 1)⁻¹ : ℝ) : ℂ)) atTop (𝓝 w) := by
    simpa [Function.comp_def, Nat.cast_add, Nat.cast_ofNat] using tendsto_const_nhds.add
      ((Complex.continuous_ofReal.tendsto 0).comp
        (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))))
  refine mem_closure_of_tendsto ht (Eventually.of_forall fun n ↦ ?_)
  rw [mem_openRightHalfPlaneHo_iff, Complex.add_re, Complex.ofReal_re]
  have hpos : (0 : ℝ) < ((n : ℝ) + 1)⁻¹ := by positivity
  linarith [mem_rightHalfPlaneH_iff.mp hw]

/-- The closure of $\mathcal{C}^\star$ is the closed right half-plane $\mathcal{H}$. -/
theorem closure_cyclotomicStarSet : closure cyclotomicStarSet = rightHalfPlaneH := by
  refine Set.Subset.antisymm ?_ ?_
  · calc closure cyclotomicStarSet
        ⊆ closure openRightHalfPlaneHo := closure_mono cyclotomicStarSet_subset_openRightHalfPlaneHo
      _ = rightHalfPlaneH := closure_openRightHalfPlaneHo
  · calc rightHalfPlaneH
        = closure openRightHalfPlaneHo := closure_openRightHalfPlaneHo.symm
      _ ⊆ closure (closure cyclotomicStarSet) :=
          closure_mono openRightHalfPlaneHo_subset_closure_cyclotomicStarSet
      _ = closure cyclotomicStarSet := closure_closure

/-- The closed right half-plane $\mathcal{H}$ has no isolated points: $\mathcal{H}' = \mathcal{H}$.
-/
theorem derivedSet_rightHalfPlaneH : derivedSet rightHalfPlaneH = rightHalfPlaneH := by
  have hclosed : IsClosed rightHalfPlaneH := by
    rw [rightHalfPlaneH_def]; exact isClosed_le continuous_const Complex.continuous_re
  refine Set.Subset.antisymm ((derivedSet_subset_closure _).trans hclosed.closure_eq.subset)
    fun w hw ↦ ?_
  rw [mem_derivedSet, accPt_iff_frequently, Filter.frequently_iff]
  intro U hU
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hU
  refine ⟨w + ((ε / 2 : ℝ) : ℂ), hball ?_, ?_, ?_⟩
  · simp only [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, Complex.norm_real,
      Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ ε / 2)]
    linarith
  · intro hEq
    have h0 : ((ε / 2 : ℝ) : ℂ) = 0 := by simpa using congrArg (· - w) hEq
    have : ε / 2 = 0 := Complex.ofReal_eq_zero.mp h0
    linarith
  · rw [mem_rightHalfPlaneH_iff, Complex.add_re, Complex.ofReal_re]
    linarith [mem_rightHalfPlaneH_iff.mp hw]

/-- The derived set of $\mathcal{C}^\star$ is $\mathcal{H}$. -/
theorem derivedSet_cyclotomicStarSet : derivedSet cyclotomicStarSet = rightHalfPlaneH := by
  rw [← derivedSet_closure, closure_cyclotomicStarSet, derivedSet_rightHalfPlaneH]

/-- Every higher derived set of $\mathcal{C}^\star$ equals $\mathcal{H}$:
$(\mathcal{C}^\star)^{(n)} = \mathcal{H}$ for all $n \ge 1$. -/
theorem iterate_derivedSet_cyclotomicStarSet {n : ℕ} (hn : 1 ≤ n) :
    derivedSet^[n] cyclotomicStarSet = rightHalfPlaneH := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  clear hn
  induction m with
  | zero => simpa using derivedSet_cyclotomicStarSet
  | succ m ih =>
    rw [Function.iterate_succ_apply', ih, derivedSet_rightHalfPlaneH]

/-- **Theorem `\ref{cyc}`**: $\mathcal{C}^\star$ is a countable dense subset of $\mathcal{H}^o$,
and $(\mathcal{C}^\star)^{(n)} = \mathcal{H}$ for every $n \ge 1$. -/
theorem thm_cyc :
    cyclotomicStarSet.Countable ∧
    cyclotomicStarSet ⊆ openRightHalfPlaneHo ∧
    openRightHalfPlaneHo ⊆ closure cyclotomicStarSet ∧
    ∀ n : ℕ, 1 ≤ n → derivedSet^[n] cyclotomicStarSet = rightHalfPlaneH :=
  ⟨countable_cyclotomicStarSet,
    cyclotomicStarSet_subset_openRightHalfPlaneHo,
    openRightHalfPlaneHo_subset_closure_cyclotomicStarSet,
    fun _ hn ↦ iterate_derivedSet_cyclotomicStarSet hn⟩

end DensityAndDerivedSets

/-! ### 4. Real Slice at $z = 1$ (Zeta-Star Correspondence) and Open Conjecture -/

section RealSliceAndConjecture

/-- **Real slice $z = 1$ of Theorem `\ref{one}` (zeta-star correspondence)**:
$\mathbf{k} \mapsto \lim_{r \to \infty} \zeta^\star(k_1, \ldots, k_r)$ is a bijection from
$\mathcal{T}$ (`admInfSet`) onto $(1, +\infty)$. -/
theorem etaOne_bijOn :
    Set.BijOn
      (fun k : ℕ → ℕ+ ↦
        Filter.limUnder Filter.atTop
          (fun r ↦ MultipleZeta.multipleZetaStar ((infPrefix k (r + 1)).map PNat.val)))
      admInfSet (Set.Ioi (1 : ℝ)) := by
  have heq : (fun k : ℕ → ℕ+ ↦
      Filter.limUnder Filter.atTop
        (fun r ↦ MultipleZeta.multipleZetaStar ((infPrefix k (r + 1)).map PNat.val))) =
      fun k : ℕ → ℕ+ ↦ (infH k 1).re := by
    ext k; rw [infH_one, Complex.ofReal_re]
  rw [heq]
  refine ⟨fun k hk ↦ one_lt_infH_one_of_mem_admInfSet hk,
    fun k₁ hk₁ k₂ hk₂ hEq ↦ injOn_infH_one_admInfSet hk₁ hk₂ (by
      dsimp only at hEq ⊢
      rw [infH_one_eq_real k₁, infH_one_eq_real k₂, hEq]),
    fun x hx ↦ ?_⟩
  have hx_mem : (x : ℂ) ∈ rightHalfPlaneH \ {1} :=
    ⟨mem_rightHalfPlaneH_iff.mpr (by rw [Complex.ofReal_re]; linarith [Set.mem_Ioi.mp hx]),
      fun h1 ↦ (Set.mem_Ioi.mp hx).ne' (Complex.ofReal_inj.mp (by simpa using h1))⟩
  obtain ⟨⟨z, k⟩, hp, hval⟩ := etaS_bijOn.surjOn hx_mem
  dsimp only at hval
  obtain ⟨hz_circ, hz1_imp⟩ := mem_tildeSTSet_iff.mp hp
  have hz1 : z = 1 := by
    by_contra hne
    have hz_im : z.im = 0 := by
      by_contra him
      exact im_infH_ne_zero_of_im_ne_zero k ⟨hz_circ, hne⟩ him (by rw [hval, Complex.ofReal_im])
    have hsq : z.re ^ 2 = 1 := by
      have hns : Complex.normSq z = 1 := by
        rw [Complex.normSq_eq_norm_sq, mem_unitCircleSet_iff.mp hz_circ]; norm_num
      rw [Complex.normSq_apply, hz_im, mul_zero, add_zero, ← sq] at hns; exact hns
    have hz_neg1 : z = -1 := by
      rcases sq_eq_one_iff.mp hsq with h1 | hm1
      · exact absurd (Complex.ext h1 hz_im) hne
      · exact Complex.ext (by simpa using hm1) (by simpa using hz_im)
    subst hz_neg1
    have hlt := (infH_neg_one_mem_Ico k).2.2
    rw [hval, Complex.ofReal_re] at hlt
    linarith [Set.mem_Ioi.mp hx]
  subst hz1
  exact ⟨k, hz1_imp rfl, by dsimp only; rw [hval, Complex.ofReal_re]⟩

/-- **Open Conjecture (Section 1 of `arXiv:2609.03653`)**:
For nonempty finite positive multi-indices $\mathbf{k} \succ \boldsymbol{\ell}$ (`revLexFinite`),
(i) $\widetilde{\mathrm{Li}}^\star_{\boldsymbol{\ell}}$ is subordinate to
$\widetilde{\mathrm{Li}}^\star_{\mathbf{k}}$ on $\mathcal{U}$ (`Complex.IsSubordinate`), and
(ii) every holomorphic map $p_{\mathbf{k}, \boldsymbol{\ell}} : \mathcal{U} \to \mathcal{U}$
satisfying $H_{\mathbf{k}}(p_{\mathbf{k}, \boldsymbol{\ell}}(z)) = H_{\boldsymbol{\ell}}(z)$ on
$\mathcal{U}$ has strictly positive real Taylor coefficients $c_n > 0$ ($n \ge 1$) summing to at
most $1$. Stated strictly as a `Prop` definition (not an axiom). -/
def SubordinationConjecture : Prop :=
  ∀ {k l : List ℕ+}, k ≠ [] → l ≠ [] → revLexFinite k l →
    Complex.IsSubordinate (finH l) (finH k) ∧
    ∀ p : ℂ → ℂ, DifferentiableOn ℂ p unitDiscU → Set.MapsTo p unitDiscU unitDiscU →
      Set.EqOn (finH k ∘ p) (finH l) unitDiscU →
      ∃ c : ℕ → ℝ,
        (∀ z ∈ unitDiscU, HasSum (fun n : ℕ ↦ (c (n + 1) : ℂ) * z ^ (n + 1)) (p z)) ∧
        (∀ n : ℕ, 1 ≤ n → 0 < c n) ∧
        Summable (fun n : ℕ ↦ c (n + 1)) ∧
        (∑' n : ℕ, c (n + 1)) ≤ 1

theorem subordinationConjecture_def :
    SubordinationConjecture =
      (∀ {k l : List ℕ+}, k ≠ [] → l ≠ [] → revLexFinite k l →
        Complex.IsSubordinate (finH l) (finH k) ∧
        ∀ p : ℂ → ℂ, DifferentiableOn ℂ p unitDiscU → Set.MapsTo p unitDiscU unitDiscU →
          Set.EqOn (finH k ∘ p) (finH l) unitDiscU →
          ∃ c : ℕ → ℝ,
            (∀ z ∈ unitDiscU, HasSum (fun n : ℕ ↦ (c (n + 1) : ℂ) * z ^ (n + 1)) (p z)) ∧
            (∀ n : ℕ, 1 ≤ n → 0 < c n) ∧
            Summable (fun n : ℕ ↦ c (n + 1)) ∧
            (∑' n : ℕ, c (n + 1)) ≤ 1) := by
  rw [SubordinationConjecture]

/-- Any holomorphic self-map `p : unitDiscU → unitDiscU` satisfying `finH k ∘ p = finH l` on
`unitDiscU` automatically satisfies `p 0 = 0`, hence is a Schwarz map (`Complex.IsSchwarzMap`). -/
theorem isSchwarzMap_of_finH_comp_eq {k l : List ℕ+} (hk : k ≠ []) (hl : l ≠ [])
    {p : ℂ → ℂ} (hp_diff : DifferentiableOn ℂ p unitDiscU)
    (hp_map : Set.MapsTo p unitDiscU unitDiscU)
    (hp_eq : Set.EqOn (finH k ∘ p) (finH l) unitDiscU) :
    Complex.IsSchwarzMap p := by
  rw [Complex.isSchwarzMap_iff, ← unitDiscU_def]
  refine ⟨hp_diff, hp_map, ?_⟩
  have h0U : (0 : ℂ) ∈ unitDiscU := mem_unitDiscU_iff.mpr (by simp)
  have hEq : finH k (p 0) = finH k 0 := by
    simpa [Function.comp_def, (inStieltjesT_finH hk).apply_zero,
      (inStieltjesT_finH hl).apply_zero] using hp_eq h0U
  exact finH_injOn_halfPlaneD hk (unitDiscU_subset_halfPlaneD (hp_map h0U))
    (unitDiscU_subset_halfPlaneD h0U) hEq

/-- Equivalence between `SubordinationConjecture` and the formulation assuming
`Complex.IsSchwarzMap p` in part (ii). -/
theorem subordinationConjecture_iff_isSchwarzMap :
    SubordinationConjecture ↔
      ∀ {k l : List ℕ+}, k ≠ [] → l ≠ [] → revLexFinite k l →
        Complex.IsSubordinate (finH l) (finH k) ∧
        ∀ p : ℂ → ℂ, Complex.IsSchwarzMap p → Set.EqOn (finH k ∘ p) (finH l) unitDiscU →
          ∃ c : ℕ → ℝ,
            (∀ z ∈ unitDiscU, HasSum (fun n : ℕ ↦ (c (n + 1) : ℂ) * z ^ (n + 1)) (p z)) ∧
            (∀ n : ℕ, 1 ≤ n → 0 < c n) ∧
            Summable (fun n : ℕ ↦ c (n + 1)) ∧
            (∑' n : ℕ, c (n + 1)) ≤ 1 := by
  rw [subordinationConjecture_def]
  constructor
  · intro h k l hk hl hkl
    refine ⟨(h hk hl hkl).1, fun p hp heq ↦ ?_⟩
    rw [Complex.isSchwarzMap_iff, ← unitDiscU_def] at hp
    exact (h hk hl hkl).2 p hp.1 hp.2.1 heq
  · intro h k l hk hl hkl
    refine ⟨(h hk hl hkl).1, fun p hp_diff hp_map heq ↦ ?_⟩
    exact (h hk hl hkl).2 p (isSchwarzMap_of_finH_comp_eq hk hl hp_diff hp_map heq) heq

end RealSliceAndConjecture

end Papers.arxiv_2609_03653

end
