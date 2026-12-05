module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Damjana Kokol Bukovšek, Tomaž Košir,
Blaž Mojškerc, and Matjaž Omladič, "The relation between non-exchangeability and radial
asymmetry of copulas", arXiv:2610.16631 (v1), https://arxiv.org/abs/2610.16631.
Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode, Section 5).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2610_16631.Defs

/-!
# Upper and Lower Asymmetry Bounds and Inclusion in the Non-Convex Hexagon

This module establishes the sharp linear inequalities relating the radial asymmetry `μ_R(C)` and
the non-exchangeability `μ_T(C)` of any bivariate copula `C : ProbabilityTheory.Copula`, proving
that every pair `(μ_R(C), μ_T(C))` lies in the non-convex hexagon `𝒜ℬ𝒞𝒟ℰℱ` (`asymmetryHexagon`):
* the unconditional upper bound `μ_T(C) ≤ 1 / 4 * μ_R(C) + 1 / 4` along the top edge `ℰℱ`, and the
  resulting impossibility of attaining `μ_R(C) = 0` simultaneously with `μ_T(C) = 1 / 3`;
* the lower notch bound `4 * μ_R(C) - 1 ≤ μ_T(C)` whenever radial asymmetry is attained in the
  upper-left triangle `Δ_{μ_R(C)}²` (`asymmetryTriangle2`);
* the upper notch bound `μ_T(C) ≤ 1 / 2 - μ_R(C)` whenever `1 / 4 ≤ μ_R(C)` and radial asymmetry
  is attained in the lower-left triangle `Δ_{μ_R(C)}¹` (`asymmetryTriangle1`);
* the inclusion `copulaAsymmetrySet ⊆ asymmetryHexagon` combining these bounds with central
  reflection `(u, v) ↦ (1 - u, 1 - v)` on the remaining attainment triangles `Δ_r³` and `Δ_r⁴`.

## Main declarations

* `Papers.arxiv_2610_16631.nonExchangeability_le_quarter_radialAsymmetry_add_quarter`,
  `Papers.arxiv_2610_16631.not_exists_copula_radialAsymmetry_zero_nonExchangeability_one_third`:
  global upper bound `μ_T(C) ≤ 1 / 4 * μ_R(C) + 1 / 4` and non-existence of a radially symmetric
  copula with non-exchangeability `1 / 3`.
* `Papers.arxiv_2610_16631.four_mul_radialAsymmetry_sub_one_le_nonExchangeability`:
  lower bound `4 * μ_R(C) - 1 ≤ μ_T(C)` when `μ_R(C)` is attained in `asymmetryTriangle2`.
* `Papers.arxiv_2610_16631.nonExchangeability_le_half_sub_radialAsymmetry_of_mem_triangle1`,
  `Papers.arxiv_2610_16631.nonExchangeability_le_half_sub_radialAsymmetry`:
  upper bound `μ_T(C) ≤ 1 / 2 - μ_R(C)` when `1 / 4 ≤ μ_R(C)` and `μ_R(C)` is attained in
  `asymmetryTriangle1`.
* `Papers.arxiv_2610_16631.mem_asymmetryHexagon_of_copula`,
  `Papers.arxiv_2610_16631.copulaAsymmetrySet_subset_asymmetryHexagon`:
  every bivariate copula's radial-asymmetry and non-exchangeability pair belongs to
  `asymmetryHexagon`, hence `copulaAsymmetrySet ⊆ asymmetryHexagon`.

## Source correspondence

Corresponds to Section 4 of `arXiv:2610.16631v1`:
* Section 3 (non-existence observation):
  `Papers.arxiv_2610_16631.not_exists_copula_radialAsymmetry_zero_nonExchangeability_one_third`.
* Proposition 4.1:
  `Papers.arxiv_2610_16631.nonExchangeability_le_quarter_radialAsymmetry_add_quarter`.
* Proposition 4.2:
  `Papers.arxiv_2610_16631.four_mul_radialAsymmetry_sub_one_le_nonExchangeability`.
* Proposition 4.3:
  `Papers.arxiv_2610_16631.nonExchangeability_le_half_sub_radialAsymmetry_of_mem_triangle1`,
  `Papers.arxiv_2610_16631.nonExchangeability_le_half_sub_radialAsymmetry`.
* Theorem 4.4:
  `Papers.arxiv_2610_16631.mem_asymmetryHexagon_of_copula`,
  `Papers.arxiv_2610_16631.copulaAsymmetrySet_subset_asymmetryHexagon`.
-/

public section

noncomputable section

open ProbabilityTheory

namespace Papers.arxiv_2610_16631

/-! ### 1. Pointwise Lipschitz and Survival Auxiliary Inequalities -/

private lemma sub_right_le (C : Copula) (u : unitInterval) {v₁ v₂ : unitInterval}
    (hv : v₁ ≤ v₂) : C u v₂ - C u v₁ ≤ (v₂ : ℝ) - v₁ := by
  have h := C.abs_sub_right u v₁ v₂
  rwa [abs_of_nonneg (sub_nonneg.mpr (C.mono_right u hv)),
    abs_of_nonneg (sub_nonneg.mpr (Subtype.coe_le_coe.mpr hv))] at h

private lemma sub_swap_le_diff_left (C : Copula) {u v : unitInterval} (huv : u ≤ v) :
    C u v - C v u ≤ (v : ℝ) - u := by
  linarith [sub_right_le C u huv, C.mono_left huv u]

private lemma sub_swap_le_diff_right (C : Copula) {u v : unitInterval} (hvu : v ≤ u) :
    C u v - C v u ≤ (u : ℝ) - v := by
  linarith [C.sub_le_left hvu v, C.mono_right v hvu]

private lemma sub_swap_le_of_add_le_one (C : Copula) {u v : unitInterval}
    (hsum : (u : ℝ) + v ≤ 1) :
    C u v - C v u ≤ C.radialAsymmetry + 1 - (u : ℝ) - v := by
  have hsurv := C.sub_survival_le_radialAsymmetry u v
  rw [Copula.survival_apply] at hsurv
  have hlip := (le_abs_self _).trans (C.abs_sub_le v (unitInterval.symm u) u (unitInterval.symm v))
  simp only [unitInterval.coe_symm_eq] at hlip
  rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)] at hlip
  linarith

private lemma sub_swap_le_of_one_le_add (C : Copula) {u v : unitInterval}
    (hsum : 1 ≤ (u : ℝ) + v) :
    C u v - C v u ≤ C.radialAsymmetry + (u : ℝ) + v - 1 := by
  have hsurv := (neg_le_abs _).trans (C.abs_sub_survival_le_radialAsymmetry v u)
  rw [neg_sub, Copula.survival_apply] at hsurv
  have hlip := (le_abs_self _).trans (C.abs_sub_le (unitInterval.symm v) u (unitInterval.symm u) v)
  simp only [unitInterval.coe_symm_eq] at hlip
  rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)] at hlip
  linarith

private lemma abs_sub_survival_symm (C : Copula) (u v : unitInterval) :
    |C (unitInterval.symm u) (unitInterval.symm v) -
      C.survival (unitInterval.symm u) (unitInterval.symm v)| =
      |C u v - C.survival u v| := by
  simp only [Copula.survival_apply, unitInterval.coe_symm_eq, unitInterval.symm_symm]
  rw [← abs_neg]
  congr 1
  ring

/-! ### 2. Global Upper Bound Along Edge `ℰℱ` -/

/-- For every bivariate copula `C`, its non-exchangeability satisfies
`μ_T(C) ≤ 1 / 4 * μ_R(C) + 1 / 4`. -/
theorem nonExchangeability_le_quarter_radialAsymmetry_add_quarter (C : Copula) :
    C.nonExchangeability ≤ 1 / 4 * C.radialAsymmetry + 1 / 4 := by
  refine C.nonExchangeability_le_iff_sub.mpr fun u v ↦ ?_
  have hCu : C u v ≤ u := C.le_left u v
  have hCv : C u v ≤ v := C.le_right u v
  have hCvu0 : 0 ≤ C v u := C.nonneg v u
  have hCvuW : (v : ℝ) + u - 1 ≤ C v u := (le_max_left _ _).trans (C.frechetLower_le v u)
  rcases le_total u v with huv | hvu <;> rcases le_total ((u : ℝ) + v) 1 with hsum | hsum
  · linarith [sub_swap_le_diff_left C huv, sub_swap_le_of_add_le_one C hsum]
  · linarith [sub_swap_le_diff_left C huv, sub_swap_le_of_one_le_add C hsum]
  · linarith [sub_swap_le_diff_right C hvu, sub_swap_le_of_add_le_one C hsum]
  · linarith [sub_swap_le_diff_right C hvu, sub_swap_le_of_one_le_add C hsum]

/-- No bivariate copula has radial asymmetry `0` and non-exchangeability `1 / 3` simultaneously. -/
theorem not_exists_copula_radialAsymmetry_zero_nonExchangeability_one_third :
    ¬ ∃ C : Copula, C.radialAsymmetry = 0 ∧ C.nonExchangeability = 1 / 3 := by
  rintro ⟨C, hr, ht⟩
  linarith [nonExchangeability_le_quarter_radialAsymmetry_add_quarter C]

/-! ### 3. Lower Notch Bound on `Δ_r²` -/

private lemma four_mul_radialAsymmetry_sub_one_le_of_sub_eq (C : Copula)
    {u v : unitInterval} (hΔ : (u, v) ∈ asymmetryTriangle2 C.radialAsymmetry)
    (huv : C u v - C.survival u v = C.radialAsymmetry) :
    4 * C.radialAsymmetry - 1 ≤ C.nonExchangeability := by
  rcases mem_asymmetryTriangle2_iff.mp hΔ with ⟨hru, hvr, hvu⟩
  rw [Copula.survival_apply] at huv
  have hswap := C.sub_swap_le_nonExchangeability (unitInterval.symm v) (unitInterval.symm u)
  rcases le_total ((u : ℝ) + v) 1 with hsum | hsum
  · have hu_symmv : u ≤ unitInterval.symm v :=
      Subtype.coe_le_coe.mp (by simp only [unitInterval.coe_symm_eq]; linarith)
    have hv_symmu : v ≤ unitInterval.symm u :=
      Subtype.coe_le_coe.mp (by simp only [unitInterval.coe_symm_eq]; linarith)
    have hmono := C.mono hu_symmv hv_symmu
    linarith
  · have hsymmu_v : unitInterval.symm u ≤ v :=
      Subtype.coe_le_coe.mp (by simp only [unitInterval.coe_symm_eq]; linarith)
    have hsymmv_u : unitInterval.symm v ≤ u :=
      Subtype.coe_le_coe.mp (by simp only [unitInterval.coe_symm_eq]; linarith)
    have hmono := C.survival.mono hsymmu_v hsymmv_u
    simp only [Copula.survival_apply, unitInterval.coe_symm_eq, unitInterval.symm_symm] at hmono
    linarith

/-- If the radial asymmetry `μ_R(C)` of a bivariate copula `C` is attained at a point `(u, v)` in
the upper-left triangle `asymmetryTriangle2 C.radialAsymmetry`, then
`4 * μ_R(C) - 1 ≤ μ_T(C)`. -/
theorem four_mul_radialAsymmetry_sub_one_le_nonExchangeability (C : Copula)
    {u v : unitInterval} (hΔ : (u, v) ∈ asymmetryTriangle2 C.radialAsymmetry)
    (huv : |C u v - C.survival u v| = C.radialAsymmetry) :
    4 * C.radialAsymmetry - 1 ≤ C.nonExchangeability := by
  rcases le_total 0 (C u v - C.survival u v) with hsign | hsign
  · rw [abs_of_nonneg hsign] at huv
    exact four_mul_radialAsymmetry_sub_one_le_of_sub_eq C hΔ huv
  · rw [abs_of_nonpos hsign] at huv
    have hΔ' : (u, v) ∈ asymmetryTriangle2 C.survival.radialAsymmetry := by
      rwa [C.radialAsymmetry_survival]
    have huv' : C.survival u v - C.survival.survival u v = C.survival.radialAsymmetry := by
      rw [C.survival_survival, C.radialAsymmetry_survival]
      linarith
    have hbound := four_mul_radialAsymmetry_sub_one_le_of_sub_eq C.survival hΔ' huv'
    rwa [C.radialAsymmetry_survival, C.nonExchangeability_survival] at hbound

/-! ### 4. Upper Notch Bound on `Δ_r¹` -/

private lemma sub_swap_le_half_sub_of_mem_triangle1_inner (C : Copula) {r : ℝ}
    {u₀ v₀ u v : unitInterval} (hru₀ : r ≤ u₀) (hrv₀ : r ≤ v₀)
    (hsum₀ : (u₀ : ℝ) + v₀ ≤ 1 - r) (huv₀ : C u₀ v₀ - C.survival u₀ v₀ = r)
    (hv₀u : v₀ ≤ u) (hu₀v : u₀ ≤ v) :
    C u v - C v u ≤ 1 / 2 - r := by
  have hs0 : 0 ≤ C.survival u₀ v₀ := C.survival.nonneg u₀ v₀
  have hCsymm₀ : C (unitInterval.symm u₀) (unitInterval.symm v₀) =
      C.survival u₀ v₀ + 1 - (u₀ : ℝ) - v₀ := by
    have h := C.survival_apply u₀ v₀; linarith
  have hCu : C u v ≤ u := C.le_left u v
  have hCv : C u v ≤ v := C.le_right u v
  have hCvuW : (v : ℝ) + u - 1 ≤ C v u := (le_max_left _ _).trans (C.frechetLower_le v u)
  have hmono₀ : C u₀ v₀ ≤ C v u := C.mono hu₀v hv₀u
  rcases le_total u (unitInterval.symm u₀) with hu1 | hu1 <;>
    rcases le_total v (unitInterval.symm v₀) with hv1 | hv1
  · have hu1' : (u : ℝ) ≤ 1 - u₀ := by
      simpa only [unitInterval.coe_symm_eq] using Subtype.coe_le_coe.mpr hu1
    have hv1' : (v : ℝ) ≤ 1 - v₀ := by
      simpa only [unitInterval.coe_symm_eq] using Subtype.coe_le_coe.mpr hv1
    rcases le_total u v with hord | hord
    · linarith [sub_swap_le_diff_left C hord]
    · linarith [sub_swap_le_diff_right C hord]
  · have h1 := C.mono_left hu1 v
    have h2 := sub_right_le C (unitInterval.symm u₀) hv1
    simp only [unitInterval.coe_symm_eq] at h2
    linarith
  · have h1 := C.mono_right u hv1
    have h2 := C.sub_le_left hu1 (unitInterval.symm v₀)
    simp only [unitInterval.coe_symm_eq] at h2
    linarith
  · have hu1' : 1 - (u₀ : ℝ) ≤ u := by
      simpa only [unitInterval.coe_symm_eq] using Subtype.coe_le_coe.mpr hu1
    have hv1' : 1 - (v₀ : ℝ) ≤ v := by
      simpa only [unitInterval.coe_symm_eq] using Subtype.coe_le_coe.mpr hv1
    rcases le_total u v with hord | hord
    · linarith [sub_swap_le_diff_left C hord]
    · linarith [sub_swap_le_diff_right C hord]

private lemma nonExchangeability_le_half_sub_of_sub_eq (C : Copula)
    (hr : 1 / 4 ≤ C.radialAsymmetry) {u₀ v₀ : unitInterval}
    (hΔ : (u₀, v₀) ∈ asymmetryTriangle1 C.radialAsymmetry)
    (huv : C u₀ v₀ - C.survival u₀ v₀ = C.radialAsymmetry) :
    C.nonExchangeability ≤ 1 / 2 - C.radialAsymmetry := by
  rcases mem_asymmetryTriangle1_iff.mp hΔ with ⟨hru₀, hrv₀, hsum₀⟩
  have hs0 : 0 ≤ C.survival u₀ v₀ := C.survival.nonneg u₀ v₀
  refine C.nonExchangeability_le_iff_sub.mpr fun u v ↦ ?_
  rcases le_total u v₀ with huv₀ | hv₀u
  · rcases le_total v u₀ with hvu₀ | hu₀v
    · have hlip := (le_abs_self _).trans (C.abs_sub_le v u₀ u v₀)
      rw [abs_of_nonneg (sub_nonneg.mpr (Subtype.coe_le_coe.mpr hvu₀)),
        abs_of_nonneg (sub_nonneg.mpr (Subtype.coe_le_coe.mpr huv₀))] at hlip
      linarith [C.le_left u v, C.le_right u v, C.nonneg v u]
    · linarith [C.mono_left hu₀v v₀, sub_right_le C v huv₀, C.le_left u v]
  · rcases le_total v u₀ with hvu₀ | hu₀v
    · linarith [C.mono_right u₀ hv₀u, C.sub_le_left hvu₀ u, C.le_right u v]
    · exact sub_swap_le_half_sub_of_mem_triangle1_inner C hru₀ hrv₀ hsum₀ huv hv₀u hu₀v

/-- If a bivariate copula `C` has radial asymmetry `1 / 4 ≤ μ_R(C)` attained at a point `(u₀, v₀)`
in the lower-left triangle `asymmetryTriangle1 C.radialAsymmetry`, then
`μ_T(C) ≤ 1 / 2 - μ_R(C)`. -/
theorem nonExchangeability_le_half_sub_radialAsymmetry_of_mem_triangle1 (C : Copula)
    (hr : 1 / 4 ≤ C.radialAsymmetry) {u₀ v₀ : unitInterval}
    (hΔ : (u₀, v₀) ∈ asymmetryTriangle1 C.radialAsymmetry)
    (huv : |C u₀ v₀ - C.survival u₀ v₀| = C.radialAsymmetry) :
    C.nonExchangeability ≤ 1 / 2 - C.radialAsymmetry := by
  rcases le_total 0 (C u₀ v₀ - C.survival u₀ v₀) with hsign | hsign
  · rw [abs_of_nonneg hsign] at huv
    exact nonExchangeability_le_half_sub_of_sub_eq C hr hΔ huv
  · rw [abs_of_nonpos hsign] at huv
    have hr' : 1 / 4 ≤ C.survival.radialAsymmetry := by rwa [C.radialAsymmetry_survival]
    have hΔ' : (u₀, v₀) ∈ asymmetryTriangle1 C.survival.radialAsymmetry := by
      rwa [C.radialAsymmetry_survival]
    have huv' : C.survival u₀ v₀ - C.survival.survival u₀ v₀ = C.survival.radialAsymmetry := by
      rw [C.survival_survival, C.radialAsymmetry_survival]
      linarith
    have hbound := nonExchangeability_le_half_sub_of_sub_eq C.survival hr' hΔ' huv'
    rwa [C.radialAsymmetry_survival, C.nonExchangeability_survival] at hbound

/-- If a bivariate copula `C` has radial asymmetry `1 / 4 ≤ μ_R(C)` attained at some point in
`asymmetryTriangle1 C.radialAsymmetry`, then `μ_T(C) ≤ 1 / 2 - μ_R(C)`. -/
theorem nonExchangeability_le_half_sub_radialAsymmetry (C : Copula)
    (hr : 1 / 4 ≤ C.radialAsymmetry)
    (hΔ : ∃ p ∈ asymmetryTriangle1 C.radialAsymmetry,
      |C p.1 p.2 - C.survival p.1 p.2| = C.radialAsymmetry) :
    C.nonExchangeability ≤ 1 / 2 - C.radialAsymmetry := by
  obtain ⟨⟨u₀, v₀⟩, hΔ₀, huv₀⟩ := hΔ
  exact nonExchangeability_le_half_sub_radialAsymmetry_of_mem_triangle1 C hr hΔ₀ huv₀

/-! ### 5. Inclusion of `(μ_R(C), μ_T(C))` in the Non-Convex Hexagon -/

/-- For every bivariate copula `C`, the pair `(μ_R(C), μ_T(C))` lies in the non-convex hexagon
`asymmetryHexagon`. -/
theorem mem_asymmetryHexagon_of_copula (C : Copula) :
    (C.radialAsymmetry, C.nonExchangeability) ∈ asymmetryHexagon := by
  rw [mem_asymmetryHexagon_iff]
  refine ⟨C.radialAsymmetry_nonneg, C.radialAsymmetry_le_one_third, C.nonExchangeability_nonneg,
    nonExchangeability_le_quarter_radialAsymmetry_add_quarter C, ?_⟩
  rcases le_or_gt C.radialAsymmetry (1 / 4) with hr | hr
  · exact Or.inr (by linarith [C.nonExchangeability_nonneg])
  · obtain ⟨u, v, huv⟩ := C.exists_abs_sub_survival_eq_radialAsymmetry
    have hsymm : |C (unitInterval.symm u) (unitInterval.symm v) -
        C.survival (unitInterval.symm u) (unitInterval.symm v)| = C.radialAsymmetry :=
      (abs_sub_survival_symm C u v).trans huv
    rcases mem_asymmetryTriangle_of_abs_sub_survival_eq C huv with (((h1 | h2) | h3) | h4)
    · exact Or.inl
        (nonExchangeability_le_half_sub_radialAsymmetry_of_mem_triangle1 C hr.le h1 huv)
    · exact Or.inr (four_mul_radialAsymmetry_sub_one_le_nonExchangeability C h2 huv)
    · exact Or.inl (nonExchangeability_le_half_sub_radialAsymmetry_of_mem_triangle1 C hr.le
        (symm_mem_asymmetryTriangle1_iff.mpr h3) hsymm)
    · exact Or.inr (four_mul_radialAsymmetry_sub_one_le_nonExchangeability C
        (symm_mem_asymmetryTriangle2_iff.mpr h4) hsymm)

/-- The joint asymmetry locus `copulaAsymmetrySet` of all bivariate copulas is contained in
`asymmetryHexagon`. -/
theorem copulaAsymmetrySet_subset_asymmetryHexagon :
    copulaAsymmetrySet ⊆ asymmetryHexagon := by
  intro P hP
  obtain ⟨C, rfl⟩ := mem_copulaAsymmetrySet_iff.mp hP
  exact mem_asymmetryHexagon_of_copula C

end Papers.arxiv_2610_16631
