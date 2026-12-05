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
# Boundary-Edge Shuffle Families and Radial Convexity of the Joint Asymmetry Locus

This module constructs the four explicit families of shuffles of the comonotonicity copula `M`
associated with the outer edges `ℬ𝒞`, `𝒞𝒟`, `𝒟ℰ`, and `ℰℱ` of the asymmetry hexagon `𝒜ℬ𝒞𝒟ℰℱ`,
evaluates their transpose and survival shuffle representations, computes their radial asymmetries
and transpose differences, establishes full realization of the edge `𝒟ℰ`, and proves radial
scaling of `(μ_R(C), μ_T(C))` toward the origin via convex mixtures with `M`.

## Main declarations

* `Papers.arxiv_2610_16631.copulaBC0`, `Papers.arxiv_2610_16631.copulaBC1`,
  `Papers.arxiv_2610_16631.copulaBC`: the `ℬ𝒞` shuffle family `C₀`, `C₁`, and
  `C_t = (1 - t) C₀ + t C₁`, together with transpose and survival identities,
  `radialAsymmetry_copulaBC`, `nonExchangeability_copulaBC`, and the midpoint transpose evaluation
  `copulaBC1_sub_swap_half_five_sixths`.
* `Papers.arxiv_2610_16631.copulaCD`: the `3`-piece `𝒞𝒟` shuffle family `D_r` for
  `r ∈ [3 / 10, 1 / 3]`, with `swap_copulaCD`, `survival_copulaCD`, `radialAsymmetry_copulaCD`,
  diagonal attainment in `asymmetryTriangle1 r`, and `sub_swap_copulaCD_half`.
* `Papers.arxiv_2610_16631.copulaDE`: the `5`-piece `𝒟ℰ` shuffle family `E_r` for
  `r ∈ [3 / 10, 1 / 3]`, with `swap_copulaDE`, `survival_copulaDE`, `radialAsymmetry_copulaDE`,
  `nonExchangeability_copulaDE`, and `exists_copula_of_mem_segment_DE`.
* `Papers.arxiv_2610_16631.copulaEF`, `Papers.arxiv_2610_16631.copulaEF7`: the `5`-piece `ℰℱ`
  shuffle family `F_r` for `r ∈ [0, 1 / 3]` and its `7`-piece refinement `copulaEF7`, with
  `copulaEF_eq_copulaEF7`, `swap_copulaEF7`, `survival_copulaEF7`, `radialAsymmetry_copulaEF`, and
  `sub_swap_copulaEF_quarter`.
* `Papers.arxiv_2610_16631.exists_copula_smul`: radial convexity of the joint asymmetry locus with
  respect to `(0, 0)` via `Copula.mix t Copula.frechetUpper C`.

## Source correspondence

Corresponds to Section 5 of `arXiv:2610.16631v1`:
* Proposition 5.1 (shuffle family and asymmetry evaluations):
  `Papers.arxiv_2610_16631.copulaBC0`, `Papers.arxiv_2610_16631.copulaBC1`,
  `Papers.arxiv_2610_16631.copulaBC`, `Papers.arxiv_2610_16631.swap_copulaBC0`,
  `Papers.arxiv_2610_16631.swap_copulaBC1`, `Papers.arxiv_2610_16631.survival_copulaBC0`,
  `Papers.arxiv_2610_16631.survival_copulaBC1`,
  `Papers.arxiv_2610_16631.one_third_mem_asymmetryTriangle1`,
  `Papers.arxiv_2610_16631.abs_sub_survival_copulaBC1_one_third`,
  `Papers.arxiv_2610_16631.radialAsymmetry_copulaBC`,
  `Papers.arxiv_2610_16631.radialAsymmetry_copulaBC1`,
  `Papers.arxiv_2610_16631.nonExchangeability_copulaBC`,
  `Papers.arxiv_2610_16631.copulaBC1_sub_swap_half_five_sixths`,
  `Papers.arxiv_2610_16631.one_sixth_le_nonExchangeability_copulaBC1`.
* Proposition 5.2 (shuffle family and asymmetry evaluations):
  `Papers.arxiv_2610_16631.copulaCD`, `Papers.arxiv_2610_16631.swap_copulaCD`,
  `Papers.arxiv_2610_16631.survival_copulaCD`,
  `Papers.arxiv_2610_16631.diag_mem_asymmetryTriangle1_of_mem_Icc`,
  `Papers.arxiv_2610_16631.abs_sub_survival_copulaCD_diag`,
  `Papers.arxiv_2610_16631.radialAsymmetry_copulaCD`,
  `Papers.arxiv_2610_16631.sub_swap_copulaCD_half`,
  `Papers.arxiv_2610_16631.half_sub_le_nonExchangeability_copulaCD`.
* Proposition 5.3:
  `Papers.arxiv_2610_16631.copulaDE`, `Papers.arxiv_2610_16631.swap_copulaDE`,
  `Papers.arxiv_2610_16631.survival_copulaDE`,
  `Papers.arxiv_2610_16631.r_two_mul_mem_asymmetryTriangle2`,
  `Papers.arxiv_2610_16631.abs_sub_survival_copulaDE_r_two_mul`,
  `Papers.arxiv_2610_16631.radialAsymmetry_copulaDE`,
  `Papers.arxiv_2610_16631.nonExchangeability_copulaDE`,
  `Papers.arxiv_2610_16631.exists_copula_of_mem_segment_DE`.
* Proposition 5.4 (shuffle family and asymmetry evaluations):
  `Papers.arxiv_2610_16631.copulaEF`, `Papers.arxiv_2610_16631.copulaEF7`,
  `Papers.arxiv_2610_16631.copulaEF_eq_copulaEF7`, `Papers.arxiv_2610_16631.swap_copulaEF7`,
  `Papers.arxiv_2610_16631.survival_copulaEF7`, `Papers.arxiv_2610_16631.radialAsymmetry_copulaEF`,
  `Papers.arxiv_2610_16631.sub_swap_copulaEF_quarter`,
  `Papers.arxiv_2610_16631.one_add_div_four_le_nonExchangeability_copulaEF`.
* Proposition 5.5:
  `Papers.arxiv_2610_16631.nonExchangeability_mix_frechetUpper`,
  `Papers.arxiv_2610_16631.radialAsymmetry_mix_frechetUpper`,
  `Papers.arxiv_2610_16631.exists_copula_smul`.
-/

public section

noncomputable section

open Function ProbabilityTheory Set

namespace Papers.arxiv_2610_16631

/-! ### 0. Convex Mixtures and Radial Scaling of Asymmetry Measures -/

private lemma swap_mix (t : unitInterval) (C₁ C₂ : Copula) :
    (Copula.mix t C₁ C₂).swap = Copula.mix t C₁.swap C₂.swap := by ext u v; simp

private lemma survival_mix (t : unitInterval) (C₁ C₂ : Copula) :
    (Copula.mix t C₁ C₂).survival = Copula.mix t C₁.survival C₂.survival := by
  ext u v; simp only [Copula.survival_apply, Copula.mix_apply]; ring

private lemma nonExchangeability_mix_of_isExchangeable (t : unitInterval) {C₀ : Copula}
    (hC₀ : C₀.IsExchangeable) (C₁ : Copula) :
    (Copula.mix t C₀ C₁).nonExchangeability = (t : ℝ) * C₁.nonExchangeability := by
  have hpt (u v : unitInterval) :
      |(Copula.mix t C₀ C₁) u v - (Copula.mix t C₀ C₁) v u| = (t : ℝ) * |C₁ u v - C₁ v u| := by
    have h0 : C₀ v u = C₀ u v := Copula.isExchangeable_iff_forall.mp hC₀ u v
    calc |(Copula.mix t C₀ C₁) u v - (Copula.mix t C₀ C₁) v u|
        = |(t : ℝ) * (C₁ u v - C₁ v u)| := by simp only [Copula.mix_apply, h0]; congr 1; ring
      _ = (t : ℝ) * |C₁ u v - C₁ v u| := by rw [abs_mul, abs_of_nonneg (unitInterval.nonneg t)]
  refine le_antisymm (Copula.nonExchangeability_le_iff.mpr fun u v ↦ ?_) ?_
  · rw [hpt]; exact mul_le_mul_of_nonneg_left (C₁.abs_sub_swap_le_nonExchangeability u v)
      (unitInterval.nonneg t)
  · obtain ⟨u, v, huv⟩ := C₁.exists_abs_sub_swap_eq_nonExchangeability
    exact (huv ▸ (hpt u v).symm).trans_le
      ((Copula.mix t C₀ C₁).abs_sub_swap_le_nonExchangeability u v)

private lemma radialAsymmetry_mix_of_isRadiallySymmetric (t : unitInterval) {C₀ : Copula}
    (hC₀ : C₀.IsRadiallySymmetric) (C₁ : Copula) :
    (Copula.mix t C₀ C₁).radialAsymmetry = (t : ℝ) * C₁.radialAsymmetry := by
  have hpt (u v : unitInterval) :
      |(Copula.mix t C₀ C₁) u v - (Copula.mix t C₀ C₁).survival u v| =
        (t : ℝ) * |C₁ u v - C₁.survival u v| := by
    have h0 : C₀.survival u v = C₀ u v := Copula.isRadiallySymmetric_iff_forall.mp hC₀ u v
    calc |(Copula.mix t C₀ C₁) u v - (Copula.mix t C₀ C₁).survival u v|
        = |(t : ℝ) * (C₁ u v - C₁.survival u v)| := by
          rw [survival_mix]; simp only [Copula.mix_apply, h0]; congr 1; ring
      _ = (t : ℝ) * |C₁ u v - C₁.survival u v| := by
          rw [abs_mul, abs_of_nonneg (unitInterval.nonneg t)]
  refine le_antisymm (Copula.radialAsymmetry_le_iff.mpr fun u v ↦ ?_) ?_
  · rw [hpt]; exact mul_le_mul_of_nonneg_left (C₁.abs_sub_survival_le_radialAsymmetry u v)
      (unitInterval.nonneg t)
  · obtain ⟨u, v, huv⟩ := C₁.exists_abs_sub_survival_eq_radialAsymmetry
    exact (huv ▸ (hpt u v).symm).trans_le
      ((Copula.mix t C₀ C₁).abs_sub_survival_le_radialAsymmetry u v)

/-- Mixing `Copula.frechetUpper` with `C` at weight `t ∈ [0, 1]` scales `nonExchangeability` by
`t`. -/
theorem nonExchangeability_mix_frechetUpper (t : unitInterval) (C : Copula) :
    (Copula.mix t Copula.frechetUpper C).nonExchangeability = (t : ℝ) * C.nonExchangeability :=
  nonExchangeability_mix_of_isExchangeable t Copula.isExchangeable_frechetUpper C

/-- Mixing `Copula.frechetUpper` with `C` at weight `t ∈ [0, 1]` scales `radialAsymmetry` by
`t`. -/
theorem radialAsymmetry_mix_frechetUpper (t : unitInterval) (C : Copula) :
    (Copula.mix t Copula.frechetUpper C).radialAsymmetry = (t : ℝ) * C.radialAsymmetry :=
  radialAsymmetry_mix_of_isRadiallySymmetric t Copula.isRadiallySymmetric_frechetUpper C

/-- **Radial convexity of the joint asymmetry locus**: if `(μ_R(C), μ_T(C)) = P`, then for every
`t ∈ [0, 1]` there exists a bivariate copula `C'` with `(μ_R(C'), μ_T(C')) = t • P`. -/
theorem exists_copula_smul (C : Copula) {P : ℝ × ℝ}
    (hC : (C.radialAsymmetry, C.nonExchangeability) = P) (t : unitInterval) :
    ∃ C' : Copula, (C'.radialAsymmetry, C'.nonExchangeability) = (t : ℝ) • P := by
  refine ⟨Copula.mix t Copula.frechetUpper C, ?_⟩
  rw [← hC, radialAsymmetry_mix_frechetUpper, nonExchangeability_mix_frechetUpper]; rfl

private lemma abs_sub_survival_symm (C : Copula) (u v : unitInterval) :
    |C u v - C.survival u v| =
      |C (unitInterval.symm u) (unitInterval.symm v) -
        C.survival (unitInterval.symm u) (unitInterval.symm v)| := by
  have h : C u v - C.survival u v =
      -(C (unitInterval.symm u) (unitInterval.symm v) -
        C.survival (unitInterval.symm u) (unitInterval.symm v)) := by
    simp only [Copula.survival_apply, unitInterval.coe_symm_eq, unitInterval.symm_symm]; ring
  rw [h, abs_neg]

/-! ### 1. The `ℬ𝒞` Shuffle Family (`C₀`, `C₁`, `C_t`) -/

private abbrev oneThirdUnit : unitInterval := ⟨1 / 3, by norm_num, by norm_num⟩
private abbrev twoThirdsUnit : unitInterval := ⟨2 / 3, by norm_num, by norm_num⟩

private lemma oneThirdUnit_le_twoThirdsUnit : oneThirdUnit ≤ twoThirdsUnit :=
  Subtype.coe_le_coe.mp (by norm_num)

/-- The `2`-piece shuffle copula `C₀ = M(2, (1 / 3), (1, 2), (1, -1))` realizing vertex
`ℬ(1 / 3, 0)`. -/
def copulaBC0 : Copula :=
  Copula.shuffleM (UnitPartition.two ⟨1 / 3, by norm_num, by norm_num⟩) 1 ![1, -1]

/-- Definitional `2`-piece shuffle formula for `copulaBC0`. -/
theorem copulaBC0_def : copulaBC0 =
    Copula.shuffleM (UnitPartition.two ⟨1 / 3, by norm_num, by norm_num⟩) 1 ![1, -1] := (rfl)

/-- The `3`-piece shuffle copula `C₁ = M(3, (1 / 3, 2 / 3), (1, 3, 2), (1, 1, -1))` realizing
vertex `𝒞(1 / 3, 1 / 6)`. -/
def copulaBC1 : Copula :=
  Copula.shuffleM (UnitPartition.three ⟨1 / 3, by norm_num, by norm_num⟩
    ⟨2 / 3, by norm_num, by norm_num⟩ (Subtype.coe_le_coe.mp (by norm_num)))
    (Equiv.swap 1 2) ![1, 1, -1]

/-- Definitional `3`-piece shuffle formula for `copulaBC1`. -/
theorem copulaBC1_def : copulaBC1 =
    Copula.shuffleM (UnitPartition.three ⟨1 / 3, by norm_num, by norm_num⟩
      ⟨2 / 3, by norm_num, by norm_num⟩ (Subtype.coe_le_coe.mp (by norm_num)))
      (Equiv.swap 1 2) ![1, 1, -1] := (rfl)

/-- Convex mixture family `C_t = (1 - t) C₀ + t C₁` parameterizing the boundary segment `ℬ𝒞`. -/
def copulaBC (t : unitInterval) : Copula := Copula.mix t copulaBC0 copulaBC1

/-- Definitional convex-mixture formula `copulaBC t = Copula.mix t copulaBC0 copulaBC1`. -/
theorem copulaBC_def (t : unitInterval) : copulaBC t = Copula.mix t copulaBC0 copulaBC1 := (rfl)

@[simp, grind =] theorem copulaBC_apply (t u v : unitInterval) :
    copulaBC t u v = (1 - (t : ℝ)) * copulaBC0 u v + (t : ℝ) * copulaBC1 u v := by
  rw [copulaBC_def, Copula.mix_apply]

/-- `copulaBC0` is exchangeable (`C₀ᵀ = C₀`). -/
@[simp] theorem swap_copulaBC0 : copulaBC0.swap = copulaBC0 := by
  rw [copulaBC0_def, Copula.swap_shuffleM, UnitPartition.reindex_one]; rfl

/-- Survival shuffle representation `Ĉ₀ = M(2, (2 / 3), (1, 2), (-1, 1))`. -/
theorem survival_copulaBC0 : copulaBC0.survival =
    Copula.shuffleM (UnitPartition.two ⟨2 / 3, by norm_num, by norm_num⟩) 1 ![-1, 1] := by
  rw [copulaBC0_def, Copula.survival_shuffleM, UnitPartition.rev_two]
  have hsymm : unitInterval.symm oneThirdUnit = twoThirdsUnit := by
    ext; simp [unitInterval.coe_symm_eq]; norm_num
  have hperm : Fin.revPerm.trans ((1 : Equiv.Perm (Fin 2)).trans Fin.revPerm) = 1 := by
    ext i; fin_cases i <;> rfl
  have hω : (![1, -1] : Fin 2 → ℤˣ) ∘ Fin.rev = ![-1, 1] := by ext i; fin_cases i <;> rfl
  rw [hsymm, hperm, hω]

private lemma pts_three_last (a b : unitInterval) (hab : a ≤ b) :
    (UnitPartition.three a b hab).pts 3 = 1 := (UnitPartition.three a b hab).pts_last_eq

private lemma reindex_three_thirds_swap :
    (UnitPartition.three oneThirdUnit twoThirdsUnit oneThirdUnit_le_twoThirdsUnit).reindex
      (Equiv.swap 1 2) =
      UnitPartition.three oneThirdUnit twoThirdsUnit oneThirdUnit_le_twoThirdsUnit := by
  refine UnitPartition.ext (funext fun k ↦ Subtype.ext ?_)
  rw [UnitPartition.coe_pts_reindex, Finset.sum_filter, Fin.sum_univ_three]
  fin_cases k <;> simp [UnitPartition.pieceLen_apply, pts_three_last, Equiv.swap_apply_def]
  norm_num

private lemma rev_three_thirds :
    (UnitPartition.three oneThirdUnit twoThirdsUnit oneThirdUnit_le_twoThirdsUnit).rev =
      UnitPartition.three oneThirdUnit twoThirdsUnit oneThirdUnit_le_twoThirdsUnit := by
  refine UnitPartition.ext (funext fun k ↦ Subtype.ext ?_)
  fin_cases k <;> simp [pts_three_last, unitInterval.coe_symm_eq] <;> norm_num

/-- Transpose shuffle representation `C₁ᵀ = M(3, (1 / 3, 2 / 3), (1, 3, 2), (1, -1, 1))`. -/
theorem swap_copulaBC1 : copulaBC1.swap =
    Copula.shuffleM (UnitPartition.three ⟨1 / 3, by norm_num, by norm_num⟩
      ⟨2 / 3, by norm_num, by norm_num⟩ (Subtype.coe_le_coe.mp (by norm_num)))
      (Equiv.swap 1 2) ![1, -1, 1] := by
  rw [copulaBC1_def, Copula.swap_shuffleM, reindex_three_thirds_swap, Equiv.symm_swap]
  have hω : (![1, 1, -1] : Fin 3 → ℤˣ) ∘ Equiv.swap 1 2 = ![1, -1, 1] := by
    ext i; fin_cases i <;> rfl
  rw [hω]

/-- Survival shuffle representation `Ĉ₁ = M(3, (1 / 3, 2 / 3), (2, 1, 3), (-1, 1, 1))`. -/
theorem survival_copulaBC1 : copulaBC1.survival =
    Copula.shuffleM (UnitPartition.three ⟨1 / 3, by norm_num, by norm_num⟩
      ⟨2 / 3, by norm_num, by norm_num⟩ (Subtype.coe_le_coe.mp (by norm_num)))
      (Equiv.swap 0 1) ![-1, 1, 1] := by
  rw [copulaBC1_def, Copula.survival_shuffleM, rev_three_thirds]
  have hperm : Fin.revPerm.trans ((Equiv.swap (1 : Fin 3) 2).trans Fin.revPerm) =
      Equiv.swap 0 1 := by ext i; fin_cases i <;> rfl
  have hω : (![1, 1, -1] : Fin 3 → ℤˣ) ∘ Fin.rev = ![-1, 1, 1] := by ext i; fin_cases i <;> rfl
  rw [hperm, hω]

private lemma copulaBC0_oneThird_sub_survival :
    copulaBC0 oneThirdUnit oneThirdUnit - copulaBC0.survival oneThirdUnit oneThirdUnit = 1 / 3 := by
  have h1 : copulaBC0 oneThirdUnit oneThirdUnit = 1 / 3 := by
    have hpts := Copula.shuffleM_pts_reindex_pts (UnitPartition.two oneThirdUnit) 1 ![1, -1] 1 1
    rw [UnitPartition.reindex_one, UnitPartition.pts_two_one, Finset.sum_filter,
      Fin.sum_univ_two] at hpts
    rw [copulaBC0_def, hpts]
    simp [UnitPartition.pieceLen_apply]
  have h2 : copulaBC0.survival oneThirdUnit oneThirdUnit = 0 := by
    have h2raw : copulaBC0.survival oneThirdUnit oneThirdUnit =
        max ((1 / 3 : ℝ) + 1 / 3 - 2 / 3) 0 := by
      rw [survival_copulaBC0]
      have hcell := Copula.shuffleM_of_mem_cell (UnitPartition.two twoThirdsUnit) 1 ![-1, 1]
        (p := 0) (q := 0) (u := oneThirdUnit) (v := oneThirdUnit)
        (by simp) (Subtype.coe_le_coe.mp (by simp; norm_num))
        (by simp) (Subtype.coe_le_coe.mp (by rw [UnitPartition.reindex_one]; simp; norm_num))
      rw [hcell, Finset.sum_filter, Fin.sum_univ_two, UnitPartition.reindex_one]
      simp
    rw [h2raw]; norm_num
  rw [h1, h2]; ring

private lemma copulaBC1_oneThird_sub_survival :
    copulaBC1 oneThirdUnit oneThirdUnit - copulaBC1.survival oneThirdUnit oneThirdUnit = 1 / 3 := by
  let P := UnitPartition.three oneThirdUnit twoThirdsUnit oneThirdUnit_le_twoThirdsUnit
  have h1 : copulaBC1 oneThirdUnit oneThirdUnit = 1 / 3 := by
    have hpts := Copula.shuffleM_pts_reindex_pts P (Equiv.swap 1 2) ![1, 1, -1] 1 1
    rw [reindex_three_thirds_swap, UnitPartition.pts_three_one, Finset.sum_filter,
      Fin.sum_univ_three] at hpts
    rw [copulaBC1_def, hpts]
    simp [P, UnitPartition.pieceLen_apply, Equiv.swap_apply_def]
  have h2 : copulaBC1.survival oneThirdUnit oneThirdUnit = 0 := by
    have hre : P.reindex (Equiv.swap 0 1) = P := by
      refine UnitPartition.ext (funext fun k ↦ Subtype.ext ?_)
      rw [UnitPartition.coe_pts_reindex, Finset.sum_filter, Fin.sum_univ_three]
      fin_cases k <;> simp [P, UnitPartition.pieceLen_apply, pts_three_last, Equiv.swap_apply_def]
      norm_num
    have hpts := Copula.shuffleM_pts_reindex_pts P (Equiv.swap 0 1) ![-1, 1, 1] 1 1
    rw [hre, UnitPartition.pts_three_one, Finset.sum_filter, Fin.sum_univ_three] at hpts
    rw [survival_copulaBC1, hpts]
    simp [Equiv.swap_apply_def]
  rw [h1, h2]; ring

/-- Point `(1 / 3, 1 / 3)` belongs to the lower-left attainment triangle `Δ_{1 / 3}¹`. -/
theorem one_third_mem_asymmetryTriangle1 :
    ((⟨1 / 3, by norm_num, by norm_num⟩ : unitInterval),
      (⟨1 / 3, by norm_num, by norm_num⟩ : unitInterval)) ∈ asymmetryTriangle1 (1 / 3) := by
  simp only [mem_asymmetryTriangle1_iff]
  exact ⟨le_rfl, le_rfl, by norm_num⟩

/-- `copulaBC1` attains radial difference `1 / 3` at `(1 / 3, 1 / 3)`. -/
theorem abs_sub_survival_copulaBC1_one_third :
    |copulaBC1 ⟨1 / 3, by norm_num, by norm_num⟩ ⟨1 / 3, by norm_num, by norm_num⟩ -
      copulaBC1.survival ⟨1 / 3, by norm_num, by norm_num⟩
        ⟨1 / 3, by norm_num, by norm_num⟩| = 1 / 3 := by
  rw [copulaBC1_oneThird_sub_survival]; norm_num

/-- Every copula `copulaBC t` in the `ℬ𝒞` family has maximal radial asymmetry `1 / 3`. -/
@[simp] theorem radialAsymmetry_copulaBC (t : unitInterval) :
    (copulaBC t).radialAsymmetry = 1 / 3 := by
  refine le_antisymm (copulaBC t).radialAsymmetry_le_one_third ?_
  have hval : (copulaBC t) oneThirdUnit oneThirdUnit -
      (copulaBC t).survival oneThirdUnit oneThirdUnit = 1 / 3 := by
    have hlin : (copulaBC t) oneThirdUnit oneThirdUnit -
        (copulaBC t).survival oneThirdUnit oneThirdUnit =
        (1 - (t : ℝ)) * (copulaBC0 oneThirdUnit oneThirdUnit -
          copulaBC0.survival oneThirdUnit oneThirdUnit) +
        (t : ℝ) * (copulaBC1 oneThirdUnit oneThirdUnit -
          copulaBC1.survival oneThirdUnit oneThirdUnit) := by
      rw [copulaBC_def, survival_mix, Copula.mix_apply, Copula.mix_apply]; ring
    rw [hlin, copulaBC0_oneThird_sub_survival, copulaBC1_oneThird_sub_survival]; ring
  exact hval ▸ (copulaBC t).sub_survival_le_radialAsymmetry oneThirdUnit oneThirdUnit

/-- `copulaBC1` has radial asymmetry `1 / 3`. -/
@[simp] theorem radialAsymmetry_copulaBC1 : copulaBC1.radialAsymmetry = 1 / 3 := by
  rw [show copulaBC1 = copulaBC 1 by ext u v; simp, radialAsymmetry_copulaBC]

/-- Because `copulaBC0` is exchangeable, the non-exchangeability of `copulaBC t` scales linearly
with `t`. -/
theorem nonExchangeability_copulaBC (t : unitInterval) :
    (copulaBC t).nonExchangeability = (t : ℝ) * copulaBC1.nonExchangeability :=
  nonExchangeability_mix_of_isExchangeable t (Copula.isExchangeable_iff.mpr swap_copulaBC0)
    copulaBC1

/-- Midpoint transpose evaluation `C₁(1 / 2, 5 / 6) - C₁(5 / 6, 1 / 2) = 1 / 6`. -/
theorem copulaBC1_sub_swap_half_five_sixths :
    copulaBC1 ⟨1 / 2, by norm_num, by norm_num⟩ ⟨5 / 6, by norm_num, by norm_num⟩ -
      copulaBC1 ⟨5 / 6, by norm_num, by norm_num⟩ ⟨1 / 2, by norm_num, by norm_num⟩ = 1 / 6 := by
  let P := UnitPartition.three oneThirdUnit twoThirdsUnit oneThirdUnit_le_twoThirdsUnit
  let u₀ : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
  let v₀ : unitInterval := ⟨5 / 6, by norm_num, by norm_num⟩
  have h1raw : copulaBC1 u₀ v₀ = 1 / 3 + min ((1 / 2 : ℝ) - 1 / 3) (5 / 6 - 2 / 3) := by
    rw [copulaBC1_def]
    have hcell := Copula.shuffleM_of_mem_cell P (Equiv.swap 1 2) ![1, 1, -1]
      (p := 1) (q := 2) (u := u₀) (v := v₀)
      (Subtype.coe_le_coe.mp (by simp [P, u₀]; norm_num))
      (Subtype.coe_le_coe.mp (by simp [P, u₀]; norm_num))
      (Subtype.coe_le_coe.mp (by rw [reindex_three_thirds_swap]; simp [v₀]; norm_num))
      (Subtype.coe_le_coe.mp (by
        rw [reindex_three_thirds_swap]; simp [pts_three_last, v₀]; norm_num))
    rw [hcell, reindex_three_thirds_swap, Finset.sum_filter, Fin.sum_univ_three]
    simp [P, u₀, v₀, UnitPartition.pieceLen_apply, Equiv.swap_apply_def]
  have h2raw : copulaBC1 v₀ u₀ =
      1 / 3 + max ((5 / 6 - 2 / 3) + ((1 / 2 : ℝ) - 1 / 3) - (1 - 2 / 3)) 0 := by
    rw [copulaBC1_def]
    have hcell := Copula.shuffleM_of_mem_cell P (Equiv.swap 1 2) ![1, 1, -1]
      (p := 2) (q := 1) (u := v₀) (v := u₀)
      (Subtype.coe_le_coe.mp (by simp [P, v₀]; norm_num))
      (Subtype.coe_le_coe.mp (by simp [P, pts_three_last, v₀]; norm_num))
      (Subtype.coe_le_coe.mp (by rw [reindex_three_thirds_swap]; simp [u₀]; norm_num))
      (Subtype.coe_le_coe.mp (by rw [reindex_three_thirds_swap]; simp [u₀]; norm_num))
    rw [hcell, reindex_three_thirds_swap, Finset.sum_filter, Fin.sum_univ_three]
    simp [P, pts_three_last, u₀, v₀, UnitPartition.pieceLen_apply, Equiv.swap_apply_def]
  change copulaBC1 u₀ v₀ - copulaBC1 v₀ u₀ = 1 / 6
  rw [h1raw, h2raw]; norm_num

/-- Lower bound `1 / 6 ≤ copulaBC1.nonExchangeability` witnessed at `(1 / 2, 5 / 6)`. -/
theorem one_sixth_le_nonExchangeability_copulaBC1 :
    (1 / 6 : ℝ) ≤ copulaBC1.nonExchangeability :=
  copulaBC1_sub_swap_half_five_sixths ▸ copulaBC1.sub_swap_le_nonExchangeability
    ⟨1 / 2, by norm_num, by norm_num⟩ ⟨5 / 6, by norm_num, by norm_num⟩

/-! ### 2. The `𝒞𝒟` Shuffle Family (`D_r`) -/

/-- The `3`-piece shuffle copula `D_r = M(3, (r, 1 - r), (1, 3, 2), (1, 1, -1))` for
`r ∈ [3 / 10, 1 / 3]` realizing the boundary segment `𝒞𝒟`. -/
def copulaCD (r : ℝ) (hr : r ∈ Set.Icc (3 / 10) (1 / 3)) : Copula :=
  Copula.shuffleM
    (UnitPartition.three ⟨r, by linarith [hr.1], by linarith [hr.2]⟩
      ⟨1 - r, by linarith [hr.2], by linarith [hr.1]⟩
      (Subtype.coe_le_coe.mp (by dsimp; linarith [hr.2])))
    (Equiv.swap 1 2) ![1, 1, -1]

/-- Definitional `3`-piece shuffle formula for `copulaCD r hr`. -/
theorem copulaCD_def (r : ℝ) (hr : r ∈ Set.Icc (3 / 10) (1 / 3)) : copulaCD r hr =
    Copula.shuffleM (UnitPartition.three ⟨r, by linarith [hr.1], by linarith [hr.2]⟩
      ⟨1 - r, by linarith [hr.2], by linarith [hr.1]⟩
      (Subtype.coe_le_coe.mp (by dsimp; linarith [hr.2]))) (Equiv.swap 1 2) ![1, 1, -1] := (rfl)

private def partCD (r : ℝ) (hr : r ∈ Set.Icc (3 / 10) (1 / 3)) : UnitPartition 3 :=
  UnitPartition.three ⟨r, by linarith [hr.1], by linarith [hr.2]⟩
    ⟨1 - r, by linarith [hr.2], by linarith [hr.1]⟩
    (Subtype.coe_le_coe.mp (by dsimp; linarith [hr.2]))

private def partCDSwap (r : ℝ) (hr : r ∈ Set.Icc (3 / 10) (1 / 3)) : UnitPartition 3 :=
  UnitPartition.three ⟨r, by linarith [hr.1], by linarith [hr.2]⟩
    ⟨2 * r, by linarith [hr.1], by linarith [hr.2]⟩
    (Subtype.coe_le_coe.mp (by dsimp; linarith [hr.1]))

private lemma copulaCD_eq_partCD {r : ℝ} (hr : r ∈ Set.Icc (3 / 10) (1 / 3)) :
    copulaCD r hr = Copula.shuffleM (partCD r hr) (Equiv.swap 1 2) ![1, 1, -1] := by
  rw [copulaCD_def]; rfl

private lemma reindex_partCD {r : ℝ} (hr : r ∈ Set.Icc (3 / 10) (1 / 3)) :
    (partCD r hr).reindex (Equiv.swap 1 2) = partCDSwap r hr := by
  refine UnitPartition.ext (funext fun k ↦ Subtype.ext ?_)
  rw [UnitPartition.coe_pts_reindex, Finset.sum_filter, Fin.sum_univ_three]
  fin_cases k <;>
    simp [partCD, partCDSwap, UnitPartition.pieceLen_apply, pts_three_last, Equiv.swap_apply_def]
  ring

private lemma rev_partCD {r : ℝ} (hr : r ∈ Set.Icc (3 / 10) (1 / 3)) :
    (partCD r hr).rev = partCD r hr := by
  refine UnitPartition.ext (funext fun k ↦ Subtype.ext ?_)
  fin_cases k <;> simp [partCD, pts_three_last, unitInterval.coe_symm_eq]

/-- Transpose shuffle representation `D_rᵀ = M(3, (r, 2 r), (1, 3, 2), (1, -1, 1))`. -/
theorem swap_copulaCD {r : ℝ} (hr : r ∈ Set.Icc (3 / 10) (1 / 3)) : (copulaCD r hr).swap =
    Copula.shuffleM (UnitPartition.three ⟨r, by linarith [hr.1], by linarith [hr.2]⟩
      ⟨2 * r, by linarith [hr.1], by linarith [hr.2]⟩
      (Subtype.coe_le_coe.mp (by dsimp; linarith [hr.1]))) (Equiv.swap 1 2) ![1, -1, 1] := by
  rw [copulaCD_eq_partCD hr, Copula.swap_shuffleM, reindex_partCD hr, Equiv.symm_swap]
  have hω : (![1, 1, -1] : Fin 3 → ℤˣ) ∘ Equiv.swap 1 2 = ![1, -1, 1] := by
    ext i; fin_cases i <;> rfl
  rw [hω]; rfl

/-- Survival shuffle representation `D̂_r = M(3, (r, 1 - r), (2, 1, 3), (-1, 1, 1))`. -/
theorem survival_copulaCD {r : ℝ} (hr : r ∈ Set.Icc (3 / 10) (1 / 3)) : (copulaCD r hr).survival =
    Copula.shuffleM (UnitPartition.three ⟨r, by linarith [hr.1], by linarith [hr.2]⟩
      ⟨1 - r, by linarith [hr.2], by linarith [hr.1]⟩
      (Subtype.coe_le_coe.mp (by dsimp; linarith [hr.2]))) (Equiv.swap 0 1) ![-1, 1, 1] := by
  rw [copulaCD_eq_partCD hr, Copula.survival_shuffleM, rev_partCD hr]
  have hperm : Fin.revPerm.trans ((Equiv.swap (1 : Fin 3) 2).trans Fin.revPerm) =
      Equiv.swap 0 1 := by ext i; fin_cases i <;> rfl
  have hω : (![1, 1, -1] : Fin 3 → ℤˣ) ∘ Fin.rev = ![-1, 1, 1] := by ext i; fin_cases i <;> rfl
  rw [hperm, hω]; rfl

private lemma copulaCD_apply_cell11 {r : ℝ} (hr : r ∈ Set.Icc (3 / 10) (1 / 3))
    {u v : unitInterval} (hu₁ : r ≤ u) (hu₂ : (u : ℝ) ≤ 1 - r)
    (hv₁ : r ≤ v) (hv₂ : (v : ℝ) ≤ 2 * r) :
    copulaCD r hr u v = r := by
  have hcell := Copula.shuffleM_of_mem_cell (partCD r hr) (Equiv.swap 1 2) ![1, 1, -1]
    (p := 1) (q := 1) (u := u) (v := v)
    (Subtype.coe_le_coe.mp (by simpa [partCD] using hu₁))
    (Subtype.coe_le_coe.mp (by simpa [partCD] using hu₂))
    (Subtype.coe_le_coe.mp (by rw [reindex_partCD hr]; simpa [partCDSwap] using hv₁))
    (Subtype.coe_le_coe.mp (by rw [reindex_partCD hr]; simpa [partCDSwap] using hv₂))
  rw [copulaCD_eq_partCD hr, hcell, reindex_partCD hr, Finset.sum_filter, Fin.sum_univ_three]
  simp [partCD, UnitPartition.pieceLen_apply, Equiv.swap_apply_def]

private lemma copulaCD_diag_sub_survival {r : ℝ} (hr : r ∈ Set.Icc (3 / 10) (1 / 3)) :
    let ur : unitInterval := ⟨r, by linarith [hr.1], by linarith [hr.2]⟩
    copulaCD r hr ur ur - (copulaCD r hr).survival ur ur = r ∧
      (copulaCD r hr).survival ur ur = 0 := by
  intro ur
  have h1 : copulaCD r hr ur ur = r :=
    copulaCD_apply_cell11 hr le_rfl (by change r ≤ 1 - r; linarith [hr.2])
      le_rfl (by change r ≤ 2 * r; linarith [hr.1])
  have hsymm : copulaCD r hr (unitInterval.symm ur) (unitInterval.symm ur) = 1 - 2 * r := by
    have hcell := Copula.shuffleM_of_mem_cell (partCD r hr) (Equiv.swap 1 2) ![1, 1, -1]
      (p := 2) (q := 2) (u := unitInterval.symm ur) (v := unitInterval.symm ur)
      (Subtype.coe_le_coe.mp (by simp [partCD, ur, unitInterval.coe_symm_eq]))
      (Subtype.coe_le_coe.mp (by
        simp [partCD, pts_three_last, ur, unitInterval.coe_symm_eq]; linarith [hr.1]))
      (Subtype.coe_le_coe.mp (by
        rw [reindex_partCD hr]; simp [partCDSwap, ur, unitInterval.coe_symm_eq]; linarith [hr.2]))
      (Subtype.coe_le_coe.mp (by
        rw [reindex_partCD hr]
        simp [partCDSwap, pts_three_last, ur, unitInterval.coe_symm_eq]; linarith [hr.1]))
    rw [copulaCD_eq_partCD hr, hcell, reindex_partCD hr, Finset.sum_filter, Fin.sum_univ_three]
    simp [partCD, partCDSwap, ur, unitInterval.coe_symm_eq, UnitPartition.pieceLen_apply,
      Equiv.swap_apply_def]
    ring
  have hsurv : (copulaCD r hr).survival ur ur = 0 := by
    rw [Copula.survival_apply, hsymm]; change r + r - 1 + (1 - 2 * r) = 0; ring
  exact ⟨by rw [h1, hsurv, sub_zero], hsurv⟩

/-- Diagonal point `(r, r)` belongs to the lower-left attainment triangle `Δ_r¹` for
`r ∈ [3 / 10, 1 / 3]`. -/
theorem diag_mem_asymmetryTriangle1_of_mem_Icc {r : ℝ} (hr : r ∈ Set.Icc (3 / 10) (1 / 3)) :
    ((⟨r, by linarith [hr.1], by linarith [hr.2]⟩ : unitInterval),
      (⟨r, by linarith [hr.1], by linarith [hr.2]⟩ : unitInterval)) ∈
      asymmetryTriangle1 r := by
  simp only [mem_asymmetryTriangle1_iff]; exact ⟨le_rfl, le_rfl, by linarith [hr.2]⟩

/-- `copulaCD r hr` attains radial difference `r` at `(r, r) ∈ Δ_r¹`. -/
theorem abs_sub_survival_copulaCD_diag {r : ℝ} (hr : r ∈ Set.Icc (3 / 10) (1 / 3)) :
    |(copulaCD r hr) ⟨r, by linarith [hr.1], by linarith [hr.2]⟩
        ⟨r, by linarith [hr.1], by linarith [hr.2]⟩ -
      (copulaCD r hr).survival ⟨r, by linarith [hr.1], by linarith [hr.2]⟩
        ⟨r, by linarith [hr.1], by linarith [hr.2]⟩| = r := by
  rw [(copulaCD_diag_sub_survival hr).1, abs_of_nonneg (by linarith [hr.1])]

private lemma abs_sub_survival_copulaCD_le_of_tri12 {r : ℝ} (hr : r ∈ Set.Icc (3 / 10) (1 / 3))
    {u v : unitInterval} (huv : (u, v) ∈ asymmetryTriangle1 r ∪ asymmetryTriangle2 r) :
    |(copulaCD r hr) u v - (copulaCD r hr).survival u v| ≤ r := by
  have hcell12 : ∀ {x y : unitInterval}, r ≤ x → (x : ℝ) ≤ 1 - r → 2 * r ≤ y → (y : ℝ) ≤ 1 →
      copulaCD r hr x y = r + min ((x : ℝ) - r) ((y : ℝ) - 2 * r) := by
    intro x y hx₁ hx₂ hy₁ hy₂
    have hcell := Copula.shuffleM_of_mem_cell (partCD r hr) (Equiv.swap 1 2) ![1, 1, -1]
      (p := 1) (q := 2) (u := x) (v := y)
      (Subtype.coe_le_coe.mp (by simpa [partCD] using hx₁))
      (Subtype.coe_le_coe.mp (by simpa [partCD] using hx₂))
      (Subtype.coe_le_coe.mp (by rw [reindex_partCD hr]; simpa [partCDSwap] using hy₁))
      (Subtype.coe_le_coe.mp (by
        rw [reindex_partCD hr]; simpa [partCDSwap, pts_three_last] using hy₂))
    rw [copulaCD_eq_partCD hr, hcell, reindex_partCD hr, Finset.sum_filter, Fin.sum_univ_three]
    simp [partCD, partCDSwap, UnitPartition.pieceLen_apply, Equiv.swap_apply_def]
  rcases huv with h1 | h2
  · rcases mem_asymmetryTriangle1_iff.mp h1 with ⟨hu, hv, hsum⟩
    dsimp only at hu hv hsum
    have hD : copulaCD r hr u v = r :=
      copulaCD_apply_cell11 hr hu (by linarith [hr.1]) hv (by linarith [hr.1])
    let ur : unitInterval := ⟨r, by linarith [hr.1], by linarith [hr.2]⟩
    have hsurv0 : (copulaCD r hr).survival ur ur = 0 := (copulaCD_diag_sub_survival hr).2
    have hlip := (copulaCD r hr).survival.abs_sub_le ur u ur v
    rw [hsurv0, sub_zero, abs_of_nonneg ((copulaCD r hr).survival.nonneg u v),
      abs_of_nonneg (by change 0 ≤ (u : ℝ) - r; linarith),
      abs_of_nonneg (by change 0 ≤ (v : ℝ) - r; linarith)] at hlip
    have hsurv_nn := (copulaCD r hr).survival.nonneg u v
    rw [hD, abs_le]
    exact ⟨by change -r ≤ r - (copulaCD r hr).survival u v; linarith [hr.1], by linarith⟩
  · rcases mem_asymmetryTriangle2_iff.mp h2 with ⟨hu, hv, hdiff⟩
    dsimp only at hu hv hdiff
    have hD : copulaCD r hr u v = u := by
      rw [hcell12 hu (by linarith [hr.1]) (by linarith) (unitInterval.le_one v),
        min_eq_left (by linarith)]; ring
    have hDsymm : copulaCD r hr (unitInterval.symm u) (unitInterval.symm v) = r :=
      copulaCD_apply_cell11 hr
        (by simp only [unitInterval.coe_symm_eq]; linarith [hr.1])
        (by simp only [unitInterval.coe_symm_eq]; linarith)
        (by simp only [unitInterval.coe_symm_eq]; linarith)
        (by simp only [unitInterval.coe_symm_eq]; linarith [hr.1])
    have hdiff_eq : copulaCD r hr u v - (copulaCD r hr).survival u v = 1 - (v : ℝ) - r := by
      rw [hD, Copula.survival_apply, hDsymm]; ring
    rw [hdiff_eq, abs_le]; exact ⟨by linarith [hr.1], by linarith [hr.1]⟩

/-- Every shuffle copula `copulaCD r hr` (`r ∈ [3 / 10, 1 / 3]`) has radial asymmetry `r`. -/
@[simp] theorem radialAsymmetry_copulaCD {r : ℝ} (hr : r ∈ Set.Icc (3 / 10) (1 / 3)) :
    (copulaCD r hr).radialAsymmetry = r := by
  have hge : r ≤ (copulaCD r hr).radialAsymmetry :=
    (abs_sub_survival_copulaCD_diag hr).symm.trans_le
      ((copulaCD r hr).abs_sub_survival_le_radialAsymmetry _ _)
  refine le_antisymm ?_ hge
  obtain ⟨u, v, huv⟩ := (copulaCD r hr).exists_abs_sub_survival_eq_radialAsymmetry
  have hmem := mem_asymmetryTriangle_of_le_abs_sub_survival (hge.trans_eq huv.symm)
  rw [← huv]
  rcases hmem with ((h1 | h2) | h3) | h4
  · exact abs_sub_survival_copulaCD_le_of_tri12 hr (Or.inl h1)
  · exact abs_sub_survival_copulaCD_le_of_tri12 hr (Or.inr h2)
  · rw [abs_sub_survival_symm]
    exact abs_sub_survival_copulaCD_le_of_tri12 hr (Or.inl (symm_mem_asymmetryTriangle1_iff.mpr h3))
  · rw [abs_sub_survival_symm]
    exact abs_sub_survival_copulaCD_le_of_tri12 hr (Or.inr (symm_mem_asymmetryTriangle2_iff.mpr h4))

/-- Midpoint transpose evaluation `D_r(1 / 2, 1 / 2 + r) - D_r(1 / 2 + r, 1 / 2) = 1 / 2 - r`. -/
theorem sub_swap_copulaCD_half {r : ℝ} (hr : r ∈ Set.Icc (3 / 10) (1 / 3)) :
    (copulaCD r hr) ⟨1 / 2, by norm_num, by norm_num⟩
        ⟨1 / 2 + r, by linarith [hr.1], by linarith [hr.2]⟩ -
      (copulaCD r hr) ⟨1 / 2 + r, by linarith [hr.1], by linarith [hr.2]⟩
        ⟨1 / 2, by norm_num, by norm_num⟩ = 1 / 2 - r := by
  let u₀ : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
  let v₀ : unitInterval := ⟨1 / 2 + r, by linarith [hr.1], by linarith [hr.2]⟩
  have h1raw : copulaCD r hr u₀ v₀ = r + min ((1 / 2 : ℝ) - r) ((1 / 2 + r) - 2 * r) := by
    have hcell := Copula.shuffleM_of_mem_cell (partCD r hr) (Equiv.swap 1 2) ![1, 1, -1]
      (p := 1) (q := 2) (u := u₀) (v := v₀)
      (Subtype.coe_le_coe.mp (by simp [partCD, u₀]; linarith [hr.2]))
      (Subtype.coe_le_coe.mp (by simp [partCD, u₀]; linarith [hr.2]))
      (Subtype.coe_le_coe.mp (by rw [reindex_partCD hr]; simp [partCDSwap, v₀]; linarith [hr.2]))
      (Subtype.coe_le_coe.mp (by
        rw [reindex_partCD hr]; simp [partCDSwap, pts_three_last, v₀]; linarith [hr.2]))
    rw [copulaCD_eq_partCD hr, hcell, reindex_partCD hr, Finset.sum_filter, Fin.sum_univ_three]
    simp [partCD, partCDSwap, u₀, v₀, UnitPartition.pieceLen_apply, Equiv.swap_apply_def]
  have h1 : copulaCD r hr u₀ v₀ = 1 / 2 := by rw [h1raw, min_eq_left (by linarith)]; ring
  have h2raw : copulaCD r hr v₀ u₀ =
      r + max (((1 / 2 + r) - (1 - r)) + ((1 / 2 : ℝ) - r) - (1 - (1 - r))) 0 := by
    have hcell := Copula.shuffleM_of_mem_cell (partCD r hr) (Equiv.swap 1 2) ![1, 1, -1]
      (p := 2) (q := 1) (u := v₀) (v := u₀)
      (Subtype.coe_le_coe.mp (by simp [partCD, v₀]; linarith [hr.1]))
      (Subtype.coe_le_coe.mp (by simp [partCD, pts_three_last, v₀]; linarith [hr.2]))
      (Subtype.coe_le_coe.mp (by rw [reindex_partCD hr]; simp [partCDSwap, u₀]; linarith [hr.2]))
      (Subtype.coe_le_coe.mp (by rw [reindex_partCD hr]; simp [partCDSwap, u₀]; linarith [hr.1]))
    rw [copulaCD_eq_partCD hr, hcell, reindex_partCD hr, Finset.sum_filter, Fin.sum_univ_three]
    simp [partCD, partCDSwap, pts_three_last, u₀, v₀, UnitPartition.pieceLen_apply,
      Equiv.swap_apply_def]
  have h2 : copulaCD r hr v₀ u₀ = r := by rw [h2raw, max_eq_right (by linarith), add_zero]
  change copulaCD r hr u₀ v₀ - copulaCD r hr v₀ u₀ = 1 / 2 - r
  rw [h1, h2]

/-- Lower bound `1 / 2 - r ≤ (copulaCD r hr).nonExchangeability` witnessed at
`(1 / 2, 1 / 2 + r)`. -/
theorem half_sub_le_nonExchangeability_copulaCD {r : ℝ} (hr : r ∈ Set.Icc (3 / 10) (1 / 3)) :
    1 / 2 - r ≤ (copulaCD r hr).nonExchangeability :=
  (sub_swap_copulaCD_half hr).symm.trans_le ((copulaCD r hr).sub_swap_le_nonExchangeability
    ⟨1 / 2, by norm_num, by norm_num⟩ ⟨1 / 2 + r, by linarith [hr.1], by linarith [hr.2]⟩)

/-! ### 3. The `𝒟ℰ` Shuffle Family (`E_r`) and Edge `𝒟ℰ` Realization -/

@[simp] private lemma pts_ofSplits4_one {s : Fin 4 → unitInterval} {hs : Monotone s} :
    (UnitPartition.ofSplits s hs).pts 1 = s 0 := UnitPartition.pts_ofSplits_succ_castSucc s hs 0
@[simp] private lemma pts_ofSplits4_two {s : Fin 4 → unitInterval} {hs : Monotone s} :
    (UnitPartition.ofSplits s hs).pts 2 = s 1 := UnitPartition.pts_ofSplits_succ_castSucc s hs 1
@[simp] private lemma pts_ofSplits4_three {s : Fin 4 → unitInterval} {hs : Monotone s} :
    (UnitPartition.ofSplits s hs).pts 3 = s 2 := UnitPartition.pts_ofSplits_succ_castSucc s hs 2
@[simp] private lemma pts_ofSplits4_four {s : Fin 4 → unitInterval} {hs : Monotone s} :
    (UnitPartition.ofSplits s hs).pts 4 = s 3 := UnitPartition.pts_ofSplits_succ_castSucc s hs 3
@[simp] private lemma pts_ofSplits4_five {s : Fin 4 → unitInterval} {hs : Monotone s} :
    (UnitPartition.ofSplits s hs).pts 5 = 1 := (UnitPartition.ofSplits s hs).pts_last_eq

/-- The `5`-piece shuffle copula
`E_r = M(5, (1 - 3 r, r, 2 r, 1 - r), (1, 3, 5, 4, 2), (1, 1, 1, 1, 1))` for
`r ∈ [3 / 10, 1 / 3]` realizing the boundary segment `𝒟ℰ`. -/
def copulaDE (r : ℝ) (hr : r ∈ Set.Icc (3 / 10) (1 / 3)) : Copula :=
  Copula.shuffleM
    (UnitPartition.ofSplits
      ![⟨1 - 3 * r, by linarith [hr.2], by linarith [hr.1]⟩,
        ⟨r, by linarith [hr.1], by linarith [hr.2]⟩,
        ⟨2 * r, by linarith [hr.1], by linarith [hr.2]⟩,
        ⟨1 - r, by linarith [hr.2], by linarith [hr.1]⟩]
      (Fin.monotone_iff_le_succ.mpr fun i ↦ by
        fin_cases i <;> exact Subtype.coe_le_coe.mp (by dsimp; linarith [hr.1, hr.2])))
    (Equiv.swap 1 2 * Equiv.swap 2 4) ![1, 1, 1, 1, 1]

/-- Definitional `5`-piece shuffle formula for `copulaDE r hr`. -/
theorem copulaDE_def (r : ℝ) (hr : r ∈ Set.Icc (3 / 10) (1 / 3)) : copulaDE r hr =
    Copula.shuffleM (UnitPartition.ofSplits
      ![⟨1 - 3 * r, by linarith [hr.2], by linarith [hr.1]⟩,
        ⟨r, by linarith [hr.1], by linarith [hr.2]⟩,
        ⟨2 * r, by linarith [hr.1], by linarith [hr.2]⟩,
        ⟨1 - r, by linarith [hr.2], by linarith [hr.1]⟩]
      (Fin.monotone_iff_le_succ.mpr fun i ↦ by
        fin_cases i <;> exact Subtype.coe_le_coe.mp (by dsimp; linarith [hr.1, hr.2])))
      (Equiv.swap 1 2 * Equiv.swap 2 4) ![1, 1, 1, 1, 1] := (rfl)

private def partDE (r : ℝ) (hr : r ∈ Set.Icc (3 / 10) (1 / 3)) : UnitPartition 5 :=
  UnitPartition.ofSplits
    ![⟨1 - 3 * r, by linarith [hr.2], by linarith [hr.1]⟩,
      ⟨r, by linarith [hr.1], by linarith [hr.2]⟩,
      ⟨2 * r, by linarith [hr.1], by linarith [hr.2]⟩,
      ⟨1 - r, by linarith [hr.2], by linarith [hr.1]⟩]
    (Fin.monotone_iff_le_succ.mpr fun i ↦ by
      fin_cases i <;> exact Subtype.coe_le_coe.mp (by dsimp; linarith [hr.1, hr.2]))

private def partDESwap (r : ℝ) (hr : r ∈ Set.Icc (3 / 10) (1 / 3)) : UnitPartition 5 :=
  UnitPartition.ofSplits
    ![⟨1 - 3 * r, by linarith [hr.2], by linarith [hr.1]⟩,
      ⟨1 - 2 * r, by linarith [hr.2], by linarith [hr.1]⟩,
      ⟨2 * r, by linarith [hr.1], by linarith [hr.2]⟩,
      ⟨1 - r, by linarith [hr.2], by linarith [hr.1]⟩]
    (Fin.monotone_iff_le_succ.mpr fun i ↦ by
      fin_cases i <;> exact Subtype.coe_le_coe.mp (by dsimp; linarith [hr.1, hr.2]))

private def permDE : Equiv.Perm (Fin 5) := Equiv.swap 1 2 * Equiv.swap 2 4

private lemma copulaDE_eq_partDE {r : ℝ} (hr : r ∈ Set.Icc (3 / 10) (1 / 3)) :
    copulaDE r hr = Copula.shuffleM (partDE r hr) permDE ![1, 1, 1, 1, 1] := by
  rw [copulaDE_def]; rfl

private lemma symm_permDE : permDE.symm = Equiv.swap 2 4 * Equiv.swap 1 2 := by
  ext i; fin_cases i <;> rfl

private lemma reindex_partDE {r : ℝ} (hr : r ∈ Set.Icc (3 / 10) (1 / 3)) :
    (partDE r hr).reindex permDE = partDESwap r hr := by
  refine UnitPartition.ext (funext fun k ↦ Subtype.ext ?_)
  rw [UnitPartition.coe_pts_reindex, Finset.sum_filter, Fin.sum_univ_five]
  fin_cases k <;>
    simp [partDE, partDESwap, permDE, UnitPartition.pieceLen_apply, Equiv.swap_apply_def] <;>
    ring

/-- Transpose shuffle representation
`E_rᵀ = M(5, (1 - 3 r, 1 - 2 r, 2 r, 1 - r), (1, 5, 2, 4, 3), (1, 1, 1, 1, 1))`. -/
theorem swap_copulaDE {r : ℝ} (hr : r ∈ Set.Icc (3 / 10) (1 / 3)) :
    (copulaDE r hr).swap =
      Copula.shuffleM
        (UnitPartition.ofSplits
          ![⟨1 - 3 * r, by linarith [hr.2], by linarith [hr.1]⟩,
            ⟨1 - 2 * r, by linarith [hr.2], by linarith [hr.1]⟩,
            ⟨2 * r, by linarith [hr.1], by linarith [hr.2]⟩,
            ⟨1 - r, by linarith [hr.2], by linarith [hr.1]⟩]
          (Fin.monotone_iff_le_succ.mpr fun i ↦ by
            fin_cases i <;> exact Subtype.coe_le_coe.mp (by dsimp; linarith [hr.1, hr.2])))
        (Equiv.swap 2 4 * Equiv.swap 1 2) ![1, 1, 1, 1, 1] := by
  rw [copulaDE_eq_partDE hr, Copula.swap_shuffleM, reindex_partDE hr, symm_permDE]
  have hω : (![1, 1, 1, 1, 1] : Fin 5 → ℤˣ) ∘
      ⇑(Equiv.swap 2 4 * Equiv.swap 1 2 : Equiv.Perm (Fin 5)) = ![1, 1, 1, 1, 1] := by
    ext i; fin_cases i <;> rfl
  rw [hω]; rfl

/-- Survival shuffle representation
`Ê_r = M(5, (r, 1 - 2 r, 1 - r, 3 r), (4, 2, 1, 3, 5), (1, 1, 1, 1, 1))`. -/
theorem survival_copulaDE {r : ℝ} (hr : r ∈ Set.Icc (3 / 10) (1 / 3)) :
    (copulaDE r hr).survival =
      Copula.shuffleM
        (UnitPartition.ofSplits
          ![⟨r, by linarith [hr.1], by linarith [hr.2]⟩,
            ⟨1 - 2 * r, by linarith [hr.2], by linarith [hr.1]⟩,
            ⟨1 - r, by linarith [hr.2], by linarith [hr.1]⟩,
            ⟨3 * r, by linarith [hr.1], by linarith [hr.2]⟩]
          (Fin.monotone_iff_le_succ.mpr fun i ↦ by
            fin_cases i <;> exact Subtype.coe_le_coe.mp (by dsimp; linarith [hr.1, hr.2])))
        (Equiv.swap 0 2 * Equiv.swap 0 3) ![1, 1, 1, 1, 1] := by
  rw [copulaDE_eq_partDE hr, Copula.survival_shuffleM]
  have hperm : Fin.revPerm.trans (permDE.trans Fin.revPerm) =
      Equiv.swap 0 2 * Equiv.swap 0 3 := by
    ext i; fin_cases i <;> rfl
  have hω : (![1, 1, 1, 1, 1] : Fin 5 → ℤˣ) ∘ Fin.rev = ![1, 1, 1, 1, 1] := by
    ext i; fin_cases i <;> rfl
  rw [hperm, hω]
  congr 1
  refine UnitPartition.ext (funext fun k ↦ Subtype.ext ?_)
  fin_cases k <;> simp [partDE, unitInterval.coe_symm_eq]

private lemma copulaDE_mem_cell {r : ℝ} (hr : r ∈ Set.Icc (3 / 10) (1 / 3))
    (p q : Fin 5) {u v : unitInterval}
    (hu₁ : ((partDE r hr).pts p.castSucc : ℝ) ≤ u)
    (hu₂ : (u : ℝ) ≤ (partDE r hr).pts p.succ)
    (hv₁ : ((partDESwap r hr).pts q.castSucc : ℝ) ≤ v)
    (hv₂ : (v : ℝ) ≤ (partDESwap r hr).pts q.succ) :
    copulaDE r hr u v =
      (∑ i : Fin 5 with i.1 < p.1 ∧ (permDE i).1 < q.1, (partDE r hr).pieceLen i) +
      (if (permDE p).1 < q.1 then (u : ℝ) - (partDE r hr).pts p.castSucc else 0) +
      (if (permDE.symm q).1 < p.1 then (v : ℝ) - (partDESwap r hr).pts q.castSucc else 0) +
      (if permDE p = q then
        min ((u : ℝ) - (partDE r hr).pts p.castSucc)
          ((v : ℝ) - (partDESwap r hr).pts q.castSucc)
      else 0) := by
  have hω : (![1, 1, 1, 1, 1] : Fin 5 → ℤˣ) p = 1 := by fin_cases p <;> rfl
  have hcell := Copula.shuffleM_of_mem_cell (partDE r hr) permDE ![1, 1, 1, 1, 1]
    (p := p) (q := q) (u := u) (v := v)
    (Subtype.coe_le_coe.mp hu₁) (Subtype.coe_le_coe.mp hu₂)
    (Subtype.coe_le_coe.mp (by rw [reindex_partDE hr]; exact hv₁))
    (Subtype.coe_le_coe.mp (by rw [reindex_partDE hr]; exact hv₂))
  rw [copulaDE_eq_partDE hr, hcell, reindex_partDE hr]
  simp only [hω, ↓reduceIte]

private lemma copulaDE_cell21 {r : ℝ} (hr : r ∈ Set.Icc (3 / 10) (1 / 3)) {u v : unitInterval}
    (hu₁ : r ≤ u) (hu₂ : (u : ℝ) ≤ 2 * r) (hv₁ : 1 - 3 * r ≤ v) (hv₂ : (v : ℝ) ≤ 1 - 2 * r) :
    copulaDE r hr u v = 1 - 3 * r := by
  rw [copulaDE_mem_cell hr 2 1 (by simpa [partDE] using hu₁) (by simpa [partDE] using hu₂)
      (by simpa [partDESwap] using hv₁) (by simpa [partDESwap] using hv₂),
    symm_permDE, Finset.sum_filter, Fin.sum_univ_five]
  simp [partDE, permDE, UnitPartition.pieceLen_apply, Equiv.swap_apply_def]

private lemma copulaDE_cell23 {r : ℝ} (hr : r ∈ Set.Icc (3 / 10) (1 / 3)) {u v : unitInterval}
    (hu₁ : r ≤ u) (hu₂ : (u : ℝ) ≤ 2 * r) (hv₁ : 2 * r ≤ v) (hv₂ : (v : ℝ) ≤ 1 - r) :
    copulaDE r hr u v = r := by
  have hraw : copulaDE r hr u v = 1 - 3 * r + (r - (1 - 3 * r)) := by
    rw [copulaDE_mem_cell hr 2 3 (by simpa [partDE] using hu₁) (by simpa [partDE] using hu₂)
        (by simpa [partDESwap] using hv₁) (by simpa [partDESwap] using hv₂),
      symm_permDE, Finset.sum_filter, Fin.sum_univ_five]
    simp [partDE, permDE, UnitPartition.pieceLen_apply, Equiv.swap_apply_def]
  rw [hraw]; ring

private lemma copulaDE_cell31 {r : ℝ} (hr : r ∈ Set.Icc (3 / 10) (1 / 3)) {u v : unitInterval}
    (hu₁ : 2 * r ≤ u) (hu₂ : (u : ℝ) ≤ 1 - r) (hv₁ : 1 - 3 * r ≤ v) (hv₂ : (v : ℝ) ≤ 1 - 2 * r) :
    copulaDE r hr u v = 1 - 3 * r := by
  rw [copulaDE_mem_cell hr 3 1 (by simpa [partDE] using hu₁) (by simpa [partDE] using hu₂)
      (by simpa [partDESwap] using hv₁) (by simpa [partDESwap] using hv₂),
    symm_permDE, Finset.sum_filter, Fin.sum_univ_five]
  simp [partDE, permDE, UnitPartition.pieceLen_apply, Equiv.swap_apply_def]

private lemma copulaDE_cell33 {r : ℝ} (hr : r ∈ Set.Icc (3 / 10) (1 / 3)) {u v : unitInterval}
    (hu₁ : 2 * r ≤ u) (hu₂ : (u : ℝ) ≤ 1 - r) (hv₁ : 2 * r ≤ v) (hv₂ : (v : ℝ) ≤ 1 - r) :
    copulaDE r hr u v = r + min ((u : ℝ) - 2 * r) ((v : ℝ) - 2 * r) := by
  have hraw : copulaDE r hr u v =
      1 - 3 * r + (r - (1 - 3 * r)) + min ((u : ℝ) - 2 * r) ((v : ℝ) - 2 * r) := by
    rw [copulaDE_mem_cell hr 3 3 (by simpa [partDE] using hu₁) (by simpa [partDE] using hu₂)
        (by simpa [partDESwap] using hv₁) (by simpa [partDESwap] using hv₂),
      symm_permDE, Finset.sum_filter, Fin.sum_univ_five]
    simp [partDE, partDESwap, permDE, UnitPartition.pieceLen_apply, Equiv.swap_apply_def]
  rw [hraw]; ring

/-- Point `(r, 2 r)` belongs to the upper-left attainment triangle `Δ_r²` for
`r ∈ [3 / 10, 1 / 3]`. -/
theorem r_two_mul_mem_asymmetryTriangle2 {r : ℝ} (hr : r ∈ Set.Icc (3 / 10) (1 / 3)) :
    ((⟨r, by linarith [hr.1], by linarith [hr.2]⟩ : unitInterval),
      (⟨2 * r, by linarith [hr.1], by linarith [hr.2]⟩ : unitInterval)) ∈ asymmetryTriangle2 r := by
  simp only [mem_asymmetryTriangle2_iff]; exact ⟨le_rfl, by linarith [hr.2], by linarith⟩

/-- `copulaDE r hr` attains radial difference `r` at `(r, 2 r) ∈ Δ_r²`. -/
theorem abs_sub_survival_copulaDE_r_two_mul {r : ℝ} (hr : r ∈ Set.Icc (3 / 10) (1 / 3)) :
    |(copulaDE r hr) ⟨r, by linarith [hr.1], by linarith [hr.2]⟩
        ⟨2 * r, by linarith [hr.1], by linarith [hr.2]⟩ -
      (copulaDE r hr).survival ⟨r, by linarith [hr.1], by linarith [hr.2]⟩
        ⟨2 * r, by linarith [hr.1], by linarith [hr.2]⟩| = r := by
  let ur : unitInterval := ⟨r, by linarith [hr.1], by linarith [hr.2]⟩
  let u2r : unitInterval := ⟨2 * r, by linarith [hr.1], by linarith [hr.2]⟩
  have h1 : copulaDE r hr ur u2r = r := copulaDE_cell23 hr le_rfl
    (by change r ≤ 2 * r; linarith [hr.1]) le_rfl (by change 2 * r ≤ 1 - r; linarith [hr.2])
  have hsymm : copulaDE r hr (unitInterval.symm ur) (unitInterval.symm u2r) = 1 - 3 * r :=
    copulaDE_cell31 hr
      (by simp only [unitInterval.coe_symm_eq]; change 2 * r ≤ 1 - r; linarith [hr.2])
      (by simp only [unitInterval.coe_symm_eq]; exact le_rfl)
      (by simp only [unitInterval.coe_symm_eq]; change 1 - 3 * r ≤ 1 - 2 * r; linarith [hr.1])
      (by simp only [unitInterval.coe_symm_eq]; exact le_rfl)
  have hdiff : copulaDE r hr ur u2r - (copulaDE r hr).survival ur u2r = r := by
    rw [h1, Copula.survival_apply, hsymm]; change r - (r + 2 * r - 1 + (1 - 3 * r)) = r; ring
  change |copulaDE r hr ur u2r - (copulaDE r hr).survival ur u2r| = r
  rw [hdiff, abs_of_nonneg (by linarith [hr.1])]

private lemma abs_sub_survival_copulaDE_le_of_tri12 {r : ℝ} (hr : r ∈ Set.Icc (3 / 10) (1 / 3))
    {u v : unitInterval} (huv : (u, v) ∈ asymmetryTriangle1 r ∪ asymmetryTriangle2 r) :
    |(copulaDE r hr) u v - (copulaDE r hr).survival u v| ≤ r := by
  rcases huv with h1 | h2
  · rcases mem_asymmetryTriangle1_iff.mp h1 with ⟨hu, hv, hsum⟩; dsimp only at hu hv hsum
    have hE : copulaDE r hr u v = 1 - 3 * r :=
      copulaDE_cell21 hr hu (by linarith [hr.1]) (by linarith [hr.1]) (by linarith)
    have hEsymm : copulaDE r hr (unitInterval.symm u) (unitInterval.symm v) ≤ 1 - 2 * r := by
      rw [copulaDE_cell33 hr (by simp only [unitInterval.coe_symm_eq]; linarith)
        (by simp only [unitInterval.coe_symm_eq]; linarith)
        (by simp only [unitInterval.coe_symm_eq]; linarith)
        (by simp only [unitInterval.coe_symm_eq]; linarith)]
      linarith [(min_le_left ((unitInterval.symm u : ℝ) - 2 * r)
        ((unitInterval.symm v : ℝ) - 2 * r)).trans
        (show (unitInterval.symm u : ℝ) - 2 * r ≤ 1 - 3 * r by
          simp only [unitInterval.coe_symm_eq]; linarith)]
    have hsurv_nn := (copulaDE r hr).survival.nonneg u v
    have hsurv_le : (copulaDE r hr).survival u v ≤ 1 - 3 * r := by
      rw [Copula.survival_apply]; linarith
    rw [hE, abs_le]; exact ⟨by linarith [hr.1], by linarith [hr.1]⟩
  · rcases mem_asymmetryTriangle2_iff.mp h2 with ⟨hu, hv, hdiff⟩; dsimp only at hu hv hdiff
    have hE : copulaDE r hr u v = r := copulaDE_cell23 hr hu (by linarith [hr.1]) (by linarith) hv
    have hEsymm : copulaDE r hr (unitInterval.symm u) (unitInterval.symm v) = 1 - 3 * r :=
      copulaDE_cell31 hr (by simp only [unitInterval.coe_symm_eq]; linarith)
        (by simp only [unitInterval.coe_symm_eq]; linarith)
        (by simp only [unitInterval.coe_symm_eq]; linarith [hr.1])
        (by simp only [unitInterval.coe_symm_eq]; linarith)
    have hdiff_eq : copulaDE r hr u v - (copulaDE r hr).survival u v = 4 * r - u - v := by
      rw [hE, Copula.survival_apply, hEsymm]; ring
    rw [hdiff_eq, abs_le]; exact ⟨by linarith [hr.1], by linarith⟩

/-- Every shuffle copula `copulaDE r hr` (`r ∈ [3 / 10, 1 / 3]`) has radial asymmetry `r`. -/
@[simp] theorem radialAsymmetry_copulaDE {r : ℝ} (hr : r ∈ Set.Icc (3 / 10) (1 / 3)) :
    (copulaDE r hr).radialAsymmetry = r := by
  have hge : r ≤ (copulaDE r hr).radialAsymmetry :=
    (abs_sub_survival_copulaDE_r_two_mul hr).symm.trans_le
      ((copulaDE r hr).abs_sub_survival_le_radialAsymmetry _ _)
  refine le_antisymm ?_ hge
  obtain ⟨u, v, huv⟩ := (copulaDE r hr).exists_abs_sub_survival_eq_radialAsymmetry
  have hmem := mem_asymmetryTriangle_of_le_abs_sub_survival (hge.trans_eq huv.symm)
  rw [← huv]
  rcases hmem with ((h1 | h2) | h3) | h4
  · exact abs_sub_survival_copulaDE_le_of_tri12 hr (Or.inl h1)
  · exact abs_sub_survival_copulaDE_le_of_tri12 hr (Or.inr h2)
  · rw [abs_sub_survival_symm]
    exact abs_sub_survival_copulaDE_le_of_tri12 hr (Or.inl (symm_mem_asymmetryTriangle1_iff.mpr h3))
  · rw [abs_sub_survival_symm]
    exact abs_sub_survival_copulaDE_le_of_tri12 hr (Or.inr (symm_mem_asymmetryTriangle2_iff.mpr h4))

private lemma copulaDE_cell12 {r : ℝ} (hr : r ∈ Set.Icc (3 / 10) (1 / 3)) {u v : unitInterval}
    (hu₁ : 1 - 3 * r ≤ u) (hu₂ : (u : ℝ) ≤ r) (hv₁ : 1 - 2 * r ≤ v) (hv₂ : (v : ℝ) ≤ 2 * r) :
    copulaDE r hr u v = 1 - 3 * r + min ((u : ℝ) - (1 - 3 * r)) ((v : ℝ) - (1 - 2 * r)) := by
  rw [copulaDE_mem_cell hr 1 2 (by simpa [partDE] using hu₁) (by simpa [partDE] using hu₂)
      (by simpa [partDESwap] using hv₁) (by simpa [partDESwap] using hv₂),
    symm_permDE, Finset.sum_filter, Fin.sum_univ_five]
  simp [partDE, partDESwap, permDE, UnitPartition.pieceLen_apply, Equiv.swap_apply_def]

private lemma copulaDE_cell1_ge2r {r : ℝ} (hr : r ∈ Set.Icc (3 / 10) (1 / 3))
    {u v : unitInterval} (hu₁ : 1 - 3 * r ≤ u) (hu₂ : (u : ℝ) ≤ r) (hv₁ : 2 * r ≤ v) :
    copulaDE r hr u v = u := by
  let u2r : unitInterval := ⟨2 * r, by linarith [hr.1], by linarith [hr.2]⟩
  have h2r : copulaDE r hr u u2r = u := by
    rw [copulaDE_cell12 hr hu₁ hu₂ (by simp [u2r]; linarith [hr.1]) (by simp [u2r]),
      min_eq_left (by simp [u2r]; linarith [hr.1])]; ring
  exact le_antisymm ((copulaDE r hr).le_left u v)
    (h2r ▸ (copulaDE r hr).mono_right u (Subtype.coe_le_coe.mp hv₁))

private lemma copulaDE_cell22 {r : ℝ} (hr : r ∈ Set.Icc (3 / 10) (1 / 3)) {u v : unitInterval}
    (hu₁ : r ≤ u) (hu₂ : (u : ℝ) ≤ 2 * r) (hv₁ : 1 - 2 * r ≤ v) (hv₂ : (v : ℝ) ≤ 2 * r) :
    copulaDE r hr u v = (v : ℝ) - r := by
  have hraw : copulaDE r hr u v = 1 - 3 * r + ((v : ℝ) - (1 - 2 * r)) := by
    rw [copulaDE_mem_cell hr 2 2 (by simpa [partDE] using hu₁) (by simpa [partDE] using hu₂)
        (by simpa [partDESwap] using hv₁) (by simpa [partDESwap] using hv₂),
      symm_permDE, Finset.sum_filter, Fin.sum_univ_five]
    simp [partDE, partDESwap, permDE, UnitPartition.pieceLen_apply, Equiv.swap_apply_def]
  rw [hraw]; ring

private lemma copulaDE_cell24 {r : ℝ} (hr : r ∈ Set.Icc (3 / 10) (1 / 3))
    {u v : unitInterval} (hu₁ : r ≤ u) (hu₂ : (u : ℝ) ≤ 2 * r) (hv₁ : 1 - r ≤ v) :
    copulaDE r hr u v = r + min ((u : ℝ) - r) ((v : ℝ) - (1 - r)) := by
  have hraw : copulaDE r hr u v =
      1 - 3 * r + (r - (1 - 3 * r)) + min ((u : ℝ) - r) ((v : ℝ) - (1 - r)) := by
    rw [copulaDE_mem_cell hr 2 4 (by simpa [partDE] using hu₁) (by simpa [partDE] using hu₂)
        (by simpa [partDESwap] using hv₁) (by simpa [partDESwap] using unitInterval.le_one v),
      symm_permDE, Finset.sum_filter, Fin.sum_univ_five]
    simp [partDE, partDESwap, permDE, UnitPartition.pieceLen_apply, Equiv.swap_apply_def]
  rw [hraw]; ring

private lemma copulaDE_cell32 {r : ℝ} (hr : r ∈ Set.Icc (3 / 10) (1 / 3)) {u v : unitInterval}
    (hu₁ : 2 * r ≤ u) (hu₂ : (u : ℝ) ≤ 1 - r) (hv₁ : 1 - 2 * r ≤ v) (hv₂ : (v : ℝ) ≤ 2 * r) :
    copulaDE r hr u v = (v : ℝ) - r := by
  have hraw : copulaDE r hr u v = 1 - 3 * r + ((v : ℝ) - (1 - 2 * r)) := by
    rw [copulaDE_mem_cell hr 3 2 (by simpa [partDE] using hu₁) (by simpa [partDE] using hu₂)
        (by simpa [partDESwap] using hv₁) (by simpa [partDESwap] using hv₂),
      symm_permDE, Finset.sum_filter, Fin.sum_univ_five]
    simp [partDE, partDESwap, permDE, UnitPartition.pieceLen_apply, Equiv.swap_apply_def]
  rw [hraw]; ring

private lemma copulaDE_cell41 {r : ℝ} (hr : r ∈ Set.Icc (3 / 10) (1 / 3)) {u v : unitInterval}
    (hu₁ : 1 - r ≤ u) (hv₁ : 1 - 3 * r ≤ v) (hv₂ : (v : ℝ) ≤ 1 - 2 * r) :
    copulaDE r hr u v = 1 - 3 * r + min ((u : ℝ) - (1 - r)) ((v : ℝ) - (1 - 3 * r)) := by
  rw [copulaDE_mem_cell hr 4 1 (by simpa [partDE] using hu₁)
        (by simpa [partDE] using unitInterval.le_one u)
        (by simpa [partDESwap] using hv₁) (by simpa [partDESwap] using hv₂),
    symm_permDE, Finset.sum_filter, Fin.sum_univ_five]
  simp [partDE, partDESwap, permDE, UnitPartition.pieceLen_apply, Equiv.swap_apply_def]

private lemma copulaDE_cell42 {r : ℝ} (hr : r ∈ Set.Icc (3 / 10) (1 / 3)) {u v : unitInterval}
    (hu₁ : 1 - r ≤ u) (hv₁ : 1 - 2 * r ≤ v) (hv₂ : (v : ℝ) ≤ 2 * r) :
    copulaDE r hr u v = (u : ℝ) + v - 1 := by
  have hraw : copulaDE r hr u v = 1 - 3 * r + ((u : ℝ) - (1 - r)) + ((v : ℝ) - (1 - 2 * r)) := by
    rw [copulaDE_mem_cell hr 4 2 (by simpa [partDE] using hu₁)
          (by simpa [partDE] using unitInterval.le_one u)
          (by simpa [partDESwap] using hv₁) (by simpa [partDESwap] using hv₂),
      symm_permDE, Finset.sum_filter, Fin.sum_univ_five]
    simp [partDE, partDESwap, permDE, UnitPartition.pieceLen_apply, Equiv.swap_apply_def]
  rw [hraw]; ring

private lemma abs_sub_swap_copulaDE_le_of_tri2 {r : ℝ} (hr : r ∈ Set.Icc (3 / 10) (1 / 3))
    {u v : unitInterval} (huv : (u, v) ∈ asymmetryTriangle2 (4 * r - 1)) :
    |(copulaDE r hr) u v - (copulaDE r hr) v u| ≤ 4 * r - 1 := by
  rcases mem_asymmetryTriangle2_iff.mp huv with ⟨hu, hv, hdiff⟩; dsimp only at hu hv hdiff
  have hu0 : 1 - 3 * r ≤ u := by linarith [hr.1]
  have hu2r : (u : ℝ) ≤ 2 * r := by linarith [hr.1]
  have hv0 : 1 - 2 * r ≤ v := by linarith [hr.1]
  rcases le_total (u : ℝ) r with hur | hru
  · have hu12r : (u : ℝ) ≤ 1 - 2 * r := by linarith [hr.2]
    rcases le_total (v : ℝ) (2 * r) with hv2r | h2rv
    · rw [copulaDE_cell12 hr hu0 hur hv0 hv2r,
        copulaDE_cell21 hr (by linarith [hr.2]) hv2r hu0 hu12r]
      have hm0 : 0 ≤ min ((u : ℝ) - (1 - 3 * r)) ((v : ℝ) - (1 - 2 * r)) :=
        le_min (by linarith) (by linarith)
      have hmt : min ((u : ℝ) - (1 - 3 * r)) ((v : ℝ) - (1 - 2 * r)) ≤ 4 * r - 1 :=
        (min_le_left _ _).trans (by linarith)
      rw [abs_le]; exact ⟨by linarith [hr.1], by linarith⟩
    · rcases le_total (v : ℝ) (1 - r) with hv1r | h1rv
      · rw [copulaDE_cell1_ge2r hr hu0 hur h2rv, copulaDE_cell31 hr h2rv hv1r hu0 hu12r, abs_le]
        exact ⟨by linarith [hr.1], by linarith⟩
      · rw [copulaDE_cell1_ge2r hr hu0 hur h2rv, copulaDE_cell41 hr h1rv hu0 hu12r]
        rcases le_total ((v : ℝ) - (1 - r)) ((u : ℝ) - (1 - 3 * r)) with hm | hm
        · rw [min_eq_left hm, abs_le]; exact ⟨by linarith [hr.1], by linarith⟩
        · rw [min_eq_right hm, abs_le]; exact ⟨by linarith [hr.1], by linarith [hr.1]⟩
  · rcases le_total (u : ℝ) (1 - 2 * r) with hu12r | h12ru
    · rcases le_total (v : ℝ) (2 * r) with hv2r | h2rv
      · rw [copulaDE_cell22 hr hru hu2r hv0 hv2r,
          copulaDE_cell21 hr (by linarith [hr.2]) hv2r hu0 hu12r, abs_le]
        exact ⟨by linarith [hr.1], by linarith⟩
      · rcases le_total (v : ℝ) (1 - r) with hv1r | h1rv
        · rw [copulaDE_cell23 hr hru hu2r h2rv hv1r, copulaDE_cell31 hr h2rv hv1r hu0 hu12r, abs_le]
          exact ⟨by linarith [hr.1], by linarith⟩
        · rw [copulaDE_cell24 hr hru hu2r h1rv, copulaDE_cell41 hr h1rv hu0 hu12r,
            min_eq_left (show (v : ℝ) - (1 - r) ≤ (u : ℝ) - (1 - 3 * r) by linarith [hr.1])]
          rcases le_total ((u : ℝ) - r) ((v : ℝ) - (1 - r)) with hm | hm
          · rw [min_eq_left hm, abs_le]; exact ⟨by linarith [hr.1], by linarith⟩
          · rw [min_eq_right hm, abs_le]; exact ⟨by linarith [hr.1], by linarith⟩
    · rcases le_total (v : ℝ) (2 * r) with hv2r | h2rv
      · have heq : (u : ℝ) = 1 - 2 * r := by linarith
        rw [copulaDE_cell22 hr hru hu2r hv0 hv2r,
          copulaDE_cell21 hr (by linarith [hr.2]) hv2r hu0 heq.le, abs_le]
        exact ⟨by linarith [hr.1], by linarith⟩
      · rcases le_total (v : ℝ) (1 - r) with hv1r | h1rv
        · rw [copulaDE_cell23 hr hru hu2r h2rv hv1r, copulaDE_cell32 hr h2rv hv1r h12ru hu2r,
            abs_le]; exact ⟨by linarith [hr.1], by linarith⟩
        · rw [copulaDE_cell24 hr hru hu2r h1rv, copulaDE_cell42 hr h1rv h12ru hu2r,
            min_eq_right (show (v : ℝ) - (1 - r) ≤ (u : ℝ) - r by linarith), abs_le]
          exact ⟨by linarith [hr.1], by linarith⟩

/-- Every shuffle copula `copulaDE r hr` (`r ∈ [3 / 10, 1 / 3]`) has non-exchangeability
`4 * r - 1`. -/
@[simp] theorem nonExchangeability_copulaDE {r : ℝ} (hr : r ∈ Set.Icc (3 / 10) (1 / 3)) :
    (copulaDE r hr).nonExchangeability = 4 * r - 1 := by
  let ur : unitInterval := ⟨r, by linarith [hr.1], by linarith [hr.2]⟩
  let u2r : unitInterval := ⟨2 * r, by linarith [hr.1], by linarith [hr.2]⟩
  have hge : 4 * r - 1 ≤ (copulaDE r hr).nonExchangeability := by
    have h1 : copulaDE r hr ur u2r = r := copulaDE_cell23 hr le_rfl
      (by change r ≤ 2 * r; linarith [hr.1]) le_rfl (by change 2 * r ≤ 1 - r; linarith [hr.2])
    have h2 : copulaDE r hr u2r ur = 1 - 3 * r := copulaDE_cell21 hr
      (by change r ≤ 2 * r; linarith [hr.1]) le_rfl
      (by change 1 - 3 * r ≤ r; linarith [hr.1]) (by change r ≤ 1 - 2 * r; linarith [hr.2])
    have hsub : copulaDE r hr ur u2r - copulaDE r hr u2r ur = 4 * r - 1 := by rw [h1, h2]; ring
    exact hsub.symm.trans_le ((copulaDE r hr).sub_swap_le_nonExchangeability ur u2r)
  refine le_antisymm ?_ hge
  obtain ⟨u, v, huv⟩ := (copulaDE r hr).exists_abs_sub_swap_eq_nonExchangeability
  have hswap_eq : |(copulaDE r hr) u v - (copulaDE r hr).swap u v| =
      (copulaDE r hr).nonExchangeability := by rwa [Copula.swap_apply]
  rw [← huv]
  rcases mem_asymmetryTriangle_of_le_abs_sub_swap (hge.trans_eq hswap_eq.symm) with h2 | h4
  · exact abs_sub_swap_copulaDE_le_of_tri2 hr h2
  · rw [abs_sub_comm]
    exact abs_sub_swap_copulaDE_le_of_tri2 hr (swap_mem_asymmetryTriangle2_iff.mpr h4)

/-- **Realization of boundary edge `𝒟ℰ`**: every point `P` on the line segment joining
`𝒟(3 / 10, 1 / 5)` and `ℰ(1 / 3, 1 / 3)` is attained as `(μ_R(C), μ_T(C))` for some bivariate
copula `C`. -/
theorem exists_copula_of_mem_segment_DE {P : ℝ × ℝ} (hP : P ∈ segment ℝ hexVertexD hexVertexE) :
    ∃ C : Copula, (C.radialAsymmetry, C.nonExchangeability) = P := by
  rcases hP with ⟨a, b, ha, hb, hab, rfl⟩
  have hr : a * (3 / 10) + b * (1 / 3) ∈ Set.Icc (3 / 10) (1 / 3) := ⟨by linarith, by linarith⟩
  refine ⟨copulaDE (a * (3 / 10) + b * (1 / 3)) hr, ?_⟩
  rw [radialAsymmetry_copulaDE, nonExchangeability_copulaDE]
  ext <;> simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
    hexVertexD_fst, hexVertexD_snd, hexVertexE_fst, hexVertexE_snd]
  linarith

/-! ### 4. The `ℰℱ` Shuffle Family (`F_r`, `F_r` 7-Piece Refinement) -/

@[simp] private lemma pts_ofSplits6_one {s : Fin 6 → unitInterval} {hs : Monotone s} :
    (UnitPartition.ofSplits s hs).pts 1 = s 0 := UnitPartition.pts_ofSplits_succ_castSucc s hs 0
@[simp] private lemma pts_ofSplits6_two {s : Fin 6 → unitInterval} {hs : Monotone s} :
    (UnitPartition.ofSplits s hs).pts 2 = s 1 := UnitPartition.pts_ofSplits_succ_castSucc s hs 1
@[simp] private lemma pts_ofSplits6_three {s : Fin 6 → unitInterval} {hs : Monotone s} :
    (UnitPartition.ofSplits s hs).pts 3 = s 2 := UnitPartition.pts_ofSplits_succ_castSucc s hs 2
@[simp] private lemma pts_ofSplits6_four {s : Fin 6 → unitInterval} {hs : Monotone s} :
    (UnitPartition.ofSplits s hs).pts 4 = s 3 := UnitPartition.pts_ofSplits_succ_castSucc s hs 3
@[simp] private lemma pts_ofSplits6_five {s : Fin 6 → unitInterval} {hs : Monotone s} :
    (UnitPartition.ofSplits s hs).pts 5 = s 4 := UnitPartition.pts_ofSplits_succ_castSucc s hs 4
@[simp] private lemma pts_ofSplits6_six {s : Fin 6 → unitInterval} {hs : Monotone s} :
    (UnitPartition.ofSplits s hs).pts 6 = s 5 := UnitPartition.pts_ofSplits_succ_castSucc s hs 5
@[simp] private lemma pts_ofSplits6_seven {s : Fin 6 → unitInterval} {hs : Monotone s} :
    (UnitPartition.ofSplits s hs).pts 7 = 1 := (UnitPartition.ofSplits s hs).pts_last_eq

/-- The `5`-piece shuffle copula
`F_r = M(5, ((1 + r) / 4, (1 + r) / 2, (3 - r) / 4, (3 + 3 r) / 4), (3, 5, 2, 1, 4), (1, …, 1))`
for `r ∈ [0, 1 / 3]` realizing the boundary segment `ℰℱ`. -/
def copulaEF (r : ℝ) (hr : r ∈ Set.Icc 0 (1 / 3)) : Copula :=
  Copula.shuffleM
    (UnitPartition.ofSplits
      ![⟨(1 + r) / 4, by linarith [hr.1], by linarith [hr.2]⟩,
        ⟨(1 + r) / 2, by linarith [hr.1], by linarith [hr.2]⟩,
        ⟨(3 - r) / 4, by linarith [hr.2], by linarith [hr.1]⟩,
        ⟨(3 + 3 * r) / 4, by linarith [hr.1], by linarith [hr.2]⟩]
      (Fin.monotone_iff_le_succ.mpr fun i ↦ by
        fin_cases i <;> exact Subtype.coe_le_coe.mp (by dsimp; linarith [hr.1, hr.2])))
    (Equiv.swap 0 3 * Equiv.swap 0 4 * Equiv.swap 0 1 * Equiv.swap 0 2) ![1, 1, 1, 1, 1]

/-- Definitional `5`-piece shuffle formula for `copulaEF r hr`. -/
theorem copulaEF_def (r : ℝ) (hr : r ∈ Set.Icc 0 (1 / 3)) : copulaEF r hr =
    Copula.shuffleM (UnitPartition.ofSplits
      ![⟨(1 + r) / 4, by linarith [hr.1], by linarith [hr.2]⟩,
        ⟨(1 + r) / 2, by linarith [hr.1], by linarith [hr.2]⟩,
        ⟨(3 - r) / 4, by linarith [hr.2], by linarith [hr.1]⟩,
        ⟨(3 + 3 * r) / 4, by linarith [hr.1], by linarith [hr.2]⟩]
      (Fin.monotone_iff_le_succ.mpr fun i ↦ by
        fin_cases i <;> exact Subtype.coe_le_coe.mp (by dsimp; linarith [hr.1, hr.2])))
      (Equiv.swap 0 3 * Equiv.swap 0 4 * Equiv.swap 0 1 * Equiv.swap 0 2)
      ![1, 1, 1, 1, 1] := (rfl)

/-- The `7`-piece refinement
`M(7, (a, a + r, 2 a + r, 2 a + 2 r, 3 a + 2 r, 3 a + 3 r), (3, 4, 6, 7, 2, 1, 5), (1, …, 1))`
of `copulaEF` with `a = (1 - 3 * r) / 4` for `r ∈ [0, 1 / 3]`. -/
def copulaEF7 (r : ℝ) (hr : r ∈ Set.Icc 0 (1 / 3)) : Copula :=
  let a := (1 - 3 * r) / 4
  Copula.shuffleM (UnitPartition.ofSplits
    ![⟨a, by dsimp [a]; linarith [hr.2], by dsimp [a]; linarith [hr.1]⟩,
      ⟨a + r, by dsimp [a]; linarith [hr.1, hr.2], by dsimp [a]; linarith [hr.2]⟩,
      ⟨2 * a + r, by dsimp [a]; linarith [hr.1, hr.2], by dsimp [a]; linarith [hr.1]⟩,
      ⟨2 * a + 2 * r, by dsimp [a]; linarith [hr.1, hr.2], by dsimp [a]; linarith [hr.2]⟩,
      ⟨3 * a + 2 * r, by dsimp [a]; linarith [hr.1, hr.2], by dsimp [a]; linarith [hr.1]⟩,
      ⟨3 * a + 3 * r, by dsimp [a]; linarith [hr.1, hr.2], by dsimp [a]; linarith [hr.2]⟩]
    (Fin.monotone_iff_le_succ.mpr fun i ↦ by
      fin_cases i <;> exact Subtype.coe_le_coe.mp (by dsimp [a]; linarith [hr.1, hr.2])))
    ((Equiv.swap 0 5 * Equiv.swap 0 2) * (Equiv.swap 1 4 * Equiv.swap 1 6 * Equiv.swap 1 3))
    ![1, 1, 1, 1, 1, 1, 1]

/-- Definitional `7`-piece shuffle formula for `copulaEF7 r hr`. -/
theorem copulaEF7_def (r : ℝ) (hr : r ∈ Set.Icc 0 (1 / 3)) : copulaEF7 r hr =
    let a := (1 - 3 * r) / 4
    Copula.shuffleM (UnitPartition.ofSplits
      ![⟨a, by dsimp [a]; linarith [hr.2], by dsimp [a]; linarith [hr.1]⟩,
        ⟨a + r, by dsimp [a]; linarith [hr.1, hr.2], by dsimp [a]; linarith [hr.2]⟩,
        ⟨2 * a + r, by dsimp [a]; linarith [hr.1, hr.2], by dsimp [a]; linarith [hr.1]⟩,
        ⟨2 * a + 2 * r, by dsimp [a]; linarith [hr.1, hr.2], by dsimp [a]; linarith [hr.2]⟩,
        ⟨3 * a + 2 * r, by dsimp [a]; linarith [hr.1, hr.2], by dsimp [a]; linarith [hr.1]⟩,
        ⟨3 * a + 3 * r, by dsimp [a]; linarith [hr.1, hr.2], by dsimp [a]; linarith [hr.2]⟩]
      (Fin.monotone_iff_le_succ.mpr fun i ↦ by
        fin_cases i <;> exact Subtype.coe_le_coe.mp (by dsimp [a]; linarith [hr.1, hr.2])))
      ((Equiv.swap 0 5 * Equiv.swap 0 2) * (Equiv.swap 1 4 * Equiv.swap 1 6 * Equiv.swap 1 3))
      ![1, 1, 1, 1, 1, 1, 1] := (rfl)

private def partEF5 (r : ℝ) (hr : r ∈ Set.Icc 0 (1 / 3)) : UnitPartition 5 :=
  UnitPartition.ofSplits
    ![⟨(1 + r) / 4, by linarith [hr.1], by linarith [hr.2]⟩,
      ⟨(1 + r) / 2, by linarith [hr.1], by linarith [hr.2]⟩,
      ⟨(3 - r) / 4, by linarith [hr.2], by linarith [hr.1]⟩,
      ⟨(3 + 3 * r) / 4, by linarith [hr.1], by linarith [hr.2]⟩]
    (Fin.monotone_iff_le_succ.mpr fun i ↦ by
      fin_cases i <;> exact Subtype.coe_le_coe.mp (by dsimp; linarith [hr.1, hr.2]))

private def partEF5Swap (r : ℝ) (hr : r ∈ Set.Icc 0 (1 / 3)) : UnitPartition 5 :=
  UnitPartition.ofSplits
    ![⟨r, by linarith [hr.1], by linarith [hr.2]⟩,
      ⟨(1 + r) / 4, by linarith [hr.1], by linarith [hr.2]⟩,
      ⟨(1 + r) / 2, by linarith [hr.1], by linarith [hr.2]⟩,
      ⟨(3 - r) / 4, by linarith [hr.2], by linarith [hr.1]⟩]
    (Fin.monotone_iff_le_succ.mpr fun i ↦ by
      fin_cases i <;> exact Subtype.coe_le_coe.mp (by dsimp; linarith [hr.1, hr.2]))

private def permEF5 : Equiv.Perm (Fin 5) :=
  Equiv.swap 0 3 * Equiv.swap 0 4 * Equiv.swap 0 1 * Equiv.swap 0 2

private lemma copulaEF_eq_partEF5 {r : ℝ} (hr : r ∈ Set.Icc 0 (1 / 3)) :
    copulaEF r hr = Copula.shuffleM (partEF5 r hr) permEF5 ![1, 1, 1, 1, 1] := by
  rw [copulaEF_def]; rfl

private lemma reindex_partEF5 {r : ℝ} (hr : r ∈ Set.Icc 0 (1 / 3)) :
    (partEF5 r hr).reindex permEF5 = partEF5Swap r hr := by
  refine UnitPartition.ext (funext fun k ↦ Subtype.ext ?_)
  rw [UnitPartition.coe_pts_reindex, Finset.sum_filter, Fin.sum_univ_five]
  fin_cases k <;>
    simp [partEF5, partEF5Swap, permEF5, UnitPartition.pieceLen_apply, Equiv.swap_apply_def] <;>
    ring

private def partEF7 (r : ℝ) (hr : r ∈ Set.Icc 0 (1 / 3)) : UnitPartition 7 :=
  let a := (1 - 3 * r) / 4
  UnitPartition.ofSplits
    ![⟨a, by dsimp [a]; linarith [hr.2], by dsimp [a]; linarith [hr.1]⟩,
      ⟨a + r, by dsimp [a]; linarith [hr.1, hr.2], by dsimp [a]; linarith [hr.2]⟩,
      ⟨2 * a + r, by dsimp [a]; linarith [hr.1, hr.2], by dsimp [a]; linarith [hr.1]⟩,
      ⟨2 * a + 2 * r, by dsimp [a]; linarith [hr.1, hr.2], by dsimp [a]; linarith [hr.2]⟩,
      ⟨3 * a + 2 * r, by dsimp [a]; linarith [hr.1, hr.2], by dsimp [a]; linarith [hr.1]⟩,
      ⟨3 * a + 3 * r, by dsimp [a]; linarith [hr.1, hr.2], by dsimp [a]; linarith [hr.2]⟩]
    (Fin.monotone_iff_le_succ.mpr fun i ↦ by
      fin_cases i <;> exact Subtype.coe_le_coe.mp (by dsimp [a]; linarith [hr.1, hr.2]))

private def partEF7Swap (r : ℝ) (hr : r ∈ Set.Icc 0 (1 / 3)) : UnitPartition 7 :=
  let a := (1 - 3 * r) / 4
  UnitPartition.ofSplits
    ![⟨r, by linarith [hr.1], by linarith [hr.2]⟩,
      ⟨a + r, by dsimp [a]; linarith [hr.1, hr.2], by dsimp [a]; linarith [hr.2]⟩,
      ⟨2 * a + r, by dsimp [a]; linarith [hr.1, hr.2], by dsimp [a]; linarith [hr.1]⟩,
      ⟨2 * a + 2 * r, by dsimp [a]; linarith [hr.1, hr.2], by dsimp [a]; linarith [hr.2]⟩,
      ⟨3 * a + 2 * r, by dsimp [a]; linarith [hr.1, hr.2], by dsimp [a]; linarith [hr.1]⟩,
      ⟨4 * a + 2 * r, by dsimp [a]; linarith [hr.1, hr.2], by dsimp [a]; linarith [hr.1]⟩]
    (Fin.monotone_iff_le_succ.mpr fun i ↦ by
      fin_cases i <;> exact Subtype.coe_le_coe.mp (by dsimp [a]; linarith [hr.1, hr.2]))

private def permEF7 : Equiv.Perm (Fin 7) :=
  (Equiv.swap 0 5 * Equiv.swap 0 2) * (Equiv.swap 1 4 * Equiv.swap 1 6 * Equiv.swap 1 3)

private def permEF7Surv : Equiv.Perm (Fin 7) :=
  (Equiv.swap 0 3 * Equiv.swap 0 5 * Equiv.swap 0 2) * (Equiv.swap 1 4 * Equiv.swap 1 6)

private lemma copulaEF7_eq_partEF7 {r : ℝ} (hr : r ∈ Set.Icc 0 (1 / 3)) :
    copulaEF7 r hr = Copula.shuffleM (partEF7 r hr) permEF7 ![1, 1, 1, 1, 1, 1, 1] := by
  rw [copulaEF7_def]; rfl

private lemma symm_permEF7 :
    permEF7.symm =
      (Equiv.swap 0 2 * Equiv.swap 0 5) *
        (Equiv.swap 1 3 * Equiv.swap 1 6 * Equiv.swap 1 4) := by
  ext i; fin_cases i <;> rfl

private lemma reindex_partEF7 {r : ℝ} (hr : r ∈ Set.Icc 0 (1 / 3)) :
    (partEF7 r hr).reindex permEF7 = partEF7Swap r hr := by
  refine UnitPartition.ext (funext fun k ↦ Subtype.ext ?_)
  rw [UnitPartition.coe_pts_reindex, Finset.sum_filter, Fin.sum_univ_seven]
  fin_cases k <;>
    simp [partEF7, partEF7Swap, permEF7, UnitPartition.pieceLen_apply, Equiv.swap_apply_def] <;>
    ring

private lemma reindex_partEF7_surv {r : ℝ} (hr : r ∈ Set.Icc 0 (1 / 3)) :
    (partEF7 r hr).reindex permEF7Surv = partEF7Swap r hr := by
  refine UnitPartition.ext (funext fun k ↦ Subtype.ext ?_)
  rw [UnitPartition.coe_pts_reindex, Finset.sum_filter, Fin.sum_univ_seven]
  fin_cases k <;>
    simp [partEF7, partEF7Swap, permEF7Surv, UnitPartition.pieceLen_apply,
      Equiv.swap_apply_def] <;>
    ring

/-- Transpose shuffle representation
`F_rᵀ = M(7, (r, a + r, 2 a + r, 2 a + 2 r, 3 a + 2 r, 4 a + 2 r), (6, 5, 1, 2, 7, 3, 4),
(1, …, 1))` with `a = (1 - 3 * r) / 4`. -/
theorem swap_copulaEF7 {r : ℝ} (hr : r ∈ Set.Icc 0 (1 / 3)) :
    (copulaEF7 r hr).swap =
      let a := (1 - 3 * r) / 4
      Copula.shuffleM
        (UnitPartition.ofSplits
          ![⟨r, by linarith [hr.1], by linarith [hr.2]⟩,
            ⟨a + r, by dsimp [a]; linarith [hr.1, hr.2], by dsimp [a]; linarith [hr.2]⟩,
            ⟨2 * a + r, by dsimp [a]; linarith [hr.1, hr.2], by dsimp [a]; linarith [hr.1]⟩,
            ⟨2 * a + 2 * r, by dsimp [a]; linarith [hr.1, hr.2], by dsimp [a]; linarith [hr.2]⟩,
            ⟨3 * a + 2 * r, by dsimp [a]; linarith [hr.1, hr.2], by dsimp [a]; linarith [hr.1]⟩,
            ⟨4 * a + 2 * r, by dsimp [a]; linarith [hr.1, hr.2], by dsimp [a]; linarith [hr.1]⟩]
          (Fin.monotone_iff_le_succ.mpr fun i ↦ by
            fin_cases i <;> exact Subtype.coe_le_coe.mp (by dsimp [a]; linarith [hr.1, hr.2])))
        ((Equiv.swap 0 2 * Equiv.swap 0 5) *
          (Equiv.swap 1 3 * Equiv.swap 1 6 * Equiv.swap 1 4))
        ![1, 1, 1, 1, 1, 1, 1] := by
  rw [copulaEF7_eq_partEF7 hr, Copula.swap_shuffleM, reindex_partEF7 hr, symm_permEF7]
  have hω : (![1, 1, 1, 1, 1, 1, 1] : Fin 7 → ℤˣ) ∘
      ⇑(((Equiv.swap 0 2 * Equiv.swap 0 5) *
        (Equiv.swap 1 3 * Equiv.swap 1 6 * Equiv.swap 1 4) : Equiv.Perm (Fin 7))) =
      ![1, 1, 1, 1, 1, 1, 1] := by ext i; fin_cases i <;> rfl
  rw [hω]; rfl

/-- Survival shuffle representation
`F̂_r = M(7, (a, a + r, 2 a + r, 2 a + 2 r, 3 a + 2 r, 3 a + 3 r), (3, 7, 6, 1, 2, 4, 5),
(1, …, 1))` with `a = (1 - 3 * r) / 4`. -/
theorem survival_copulaEF7 {r : ℝ} (hr : r ∈ Set.Icc 0 (1 / 3)) :
    (copulaEF7 r hr).survival =
      let a := (1 - 3 * r) / 4
      Copula.shuffleM
        (UnitPartition.ofSplits
          ![⟨a, by dsimp [a]; linarith [hr.2], by dsimp [a]; linarith [hr.1]⟩,
            ⟨a + r, by dsimp [a]; linarith [hr.1, hr.2], by dsimp [a]; linarith [hr.2]⟩,
            ⟨2 * a + r, by dsimp [a]; linarith [hr.1, hr.2], by dsimp [a]; linarith [hr.1]⟩,
            ⟨2 * a + 2 * r, by dsimp [a]; linarith [hr.1, hr.2], by dsimp [a]; linarith [hr.2]⟩,
            ⟨3 * a + 2 * r, by dsimp [a]; linarith [hr.1, hr.2], by dsimp [a]; linarith [hr.1]⟩,
            ⟨3 * a + 3 * r, by dsimp [a]; linarith [hr.1, hr.2], by dsimp [a]; linarith [hr.2]⟩]
          (Fin.monotone_iff_le_succ.mpr fun i ↦ by
            fin_cases i <;> exact Subtype.coe_le_coe.mp (by dsimp [a]; linarith [hr.1, hr.2])))
        ((Equiv.swap 0 3 * Equiv.swap 0 5 * Equiv.swap 0 2) *
          (Equiv.swap 1 4 * Equiv.swap 1 6))
        ![1, 1, 1, 1, 1, 1, 1] := by
  rw [copulaEF7_eq_partEF7 hr, Copula.survival_shuffleM]
  have hperm : Fin.revPerm.trans (permEF7.trans Fin.revPerm) = permEF7Surv := by
    ext i; fin_cases i <;> rfl
  have hω : (![1, 1, 1, 1, 1, 1, 1] : Fin 7 → ℤˣ) ∘ Fin.rev = ![1, 1, 1, 1, 1, 1, 1] := by
    ext i; fin_cases i <;> rfl
  rw [hperm, hω]; congr 1
  refine UnitPartition.ext (funext fun k ↦ Subtype.ext ?_)
  fin_cases k <;> simp [partEF7, unitInterval.coe_symm_eq] <;> ring

private lemma diag_block_split {x₀ y₀ L₁ L₂ u v : ℝ} (hL₁ : 0 ≤ L₁) (hL₂ : 0 ≤ L₂) :
    min (min (max (u - x₀) 0) L₁) (min (max (v - y₀) 0) L₁) +
      min (min (max (u - (x₀ + L₁)) 0) L₂) (min (max (v - (y₀ + L₁)) 0) L₂) =
      min (min (max (u - x₀) 0) (L₁ + L₂)) (min (max (v - y₀) 0) (L₁ + L₂)) := by
  have haux : ∀ {d e : ℝ}, d ≤ e →
      min (min (max d 0) L₁) (min (max e 0) L₁) +
        min (min (max (d - L₁) 0) L₂) (min (max (e - L₁) 0) L₂) =
      min (min (max d 0) (L₁ + L₂)) (min (max e 0) (L₁ + L₂)) := by
    intro d e hde
    rw [min_eq_left (min_le_min_right L₁ (max_le_max_right 0 hde)),
      min_eq_left (min_le_min_right L₂ (max_le_max_right 0 (by linarith))),
      min_eq_left (min_le_min_right (L₁ + L₂) (max_le_max_right 0 hde))]
    rcases le_total d 0 with hd0 | h0d
    · rw [max_eq_right hd0, max_eq_right (by linarith), min_eq_left hL₁, min_eq_left hL₂,
        min_eq_left (by linarith), add_zero]
    · rcases le_total d L₁ with hd1 | h1d
      · rw [max_eq_left h0d, min_eq_left hd1, max_eq_right (by linarith), min_eq_left hL₂,
          min_eq_left (by linarith), add_zero]
      · rcases le_total d (L₁ + L₂) with hd2 | h2d
        · rw [max_eq_left h0d, min_eq_right h1d, max_eq_left (by linarith),
            min_eq_left (by linarith), min_eq_left hd2]; ring
        · rw [max_eq_left h0d, min_eq_right h1d, max_eq_left (by linarith),
            min_eq_right (by linarith), min_eq_right h2d]
  rw [show u - (x₀ + L₁) = (u - x₀) - L₁ by ring, show v - (y₀ + L₁) = (v - y₀) - L₁ by ring]
  rcases le_total (u - x₀) (v - y₀) with huv | hvu
  · exact haux huv
  · rw [min_comm (min (max (u - x₀) 0) L₁), min_comm (min (max (u - x₀ - L₁) 0) L₂),
      min_comm (min (max (u - x₀) 0) (L₁ + L₂))]; exact haux hvu

private lemma shuffleBlock_one_pts {n : ℕ} (P Q : UnitPartition n) (π : Equiv.Perm (Fin n))
    {ω : Fin n → ℤˣ} {i : Fin n} (hQ : P.reindex π = Q) (hω : ω i = 1) (u v : unitInterval)
    (x₁ x₂ y : ℝ) (hx₁ : (P.pts i.castSucc : ℝ) = x₁) (hx₂ : (P.pts i.succ : ℝ) = x₂)
    (hy : (Q.pts (π i).castSucc : ℝ) = y) :
    shuffleBlock P π ω i u v =
      min (min (max ((u : ℝ) - x₁) 0) (x₂ - x₁)) (min (max ((v : ℝ) - y) 0) (x₂ - x₁)) := by
  rw [shuffleBlock_of_eq_one P π hω u v, hQ, UnitPartition.pieceLen_apply, hx₁, hx₂, hy]

private lemma block_congr {u v x₁ L₁ y₁ x₂ L₂ y₂ : ℝ}
    (hx : x₁ = x₂) (hL : L₁ = L₂) (hy : y₁ = y₂) :
    min (min (max (u - x₁) 0) L₁) (min (max (v - y₁) 0) L₁) =
      min (min (max (u - x₂) 0) L₂) (min (max (v - y₂) 0) L₂) := by
  rw [hx, hL, hy]

/-- The `5`-piece shuffle `copulaEF r hr` coincides with its `7`-piece refinement
`copulaEF7 r hr`. -/
theorem copulaEF_eq_copulaEF7 {r : ℝ} (hr : r ∈ Set.Icc 0 (1 / 3)) :
    copulaEF r hr = copulaEF7 r hr := by
  ext u v
  have h5 (i : Fin 5) : (![1, 1, 1, 1, 1] : Fin 5 → ℤˣ) i = 1 := by fin_cases i <;> rfl
  have h7 (j : Fin 7) : (![1, 1, 1, 1, 1, 1, 1] : Fin 7 → ℤˣ) j = 1 := by fin_cases j <;> rfl
  let a := (1 - 3 * r) / 4
  have ha : 0 ≤ a := by dsimp [a]; linarith [hr.2]
  have hb01 : shuffleBlock (partEF7 r hr) permEF7 ![1, 1, 1, 1, 1, 1, 1] 0 u v +
      shuffleBlock (partEF7 r hr) permEF7 ![1, 1, 1, 1, 1, 1, 1] 1 u v =
      shuffleBlock (partEF5 r hr) permEF5 ![1, 1, 1, 1, 1] 0 u v := by
    rw [shuffleBlock_one_pts _ _ _ (reindex_partEF7 hr) (h7 0) u v 0 a (a + r)
        (by simp [partEF7]) (by simp [partEF7, a])
        (show ((partEF7Swap r hr).pts 2 : ℝ) = a + r by simp [partEF7Swap, a]),
      shuffleBlock_one_pts _ _ _ (reindex_partEF7 hr) (h7 1) u v a (a + r) (2 * a + r)
        (by simp [partEF7, a]) (by simp [partEF7, a])
        (show ((partEF7Swap r hr).pts 3 : ℝ) = 2 * a + r by simp [partEF7Swap, a]),
      shuffleBlock_one_pts _ _ _ (reindex_partEF5 hr) (h5 0) u v 0 ((1 + r) / 4) ((1 + r) / 4)
        (by simp [partEF5]) (by simp [partEF5])
        (show ((partEF5Swap r hr).pts 2 : ℝ) = (1 + r) / 4 by simp [partEF5Swap])]
    refine (congrArg₂ (· + ·) (block_congr rfl (by ring) rfl)
      (block_congr (by ring) (by ring) (by ring))).trans
      ((diag_block_split (x₀ := 0) (y₀ := a + r) (L₁ := a) (L₂ := r) ha hr.1).trans
        (block_congr rfl (by dsimp [a]; ring) (by dsimp [a]; ring)))
  have hb23 : shuffleBlock (partEF7 r hr) permEF7 ![1, 1, 1, 1, 1, 1, 1] 2 u v +
      shuffleBlock (partEF7 r hr) permEF7 ![1, 1, 1, 1, 1, 1, 1] 3 u v =
      shuffleBlock (partEF5 r hr) permEF5 ![1, 1, 1, 1, 1] 1 u v := by
    rw [shuffleBlock_one_pts _ _ _ (reindex_partEF7 hr) (h7 2) u v
        (a + r) (2 * a + r) (3 * a + 2 * r) (by simp [partEF7, a]) (by simp [partEF7, a])
        (show ((partEF7Swap r hr).pts 5 : ℝ) = 3 * a + 2 * r by simp [partEF7Swap, a]),
      shuffleBlock_one_pts _ _ _ (reindex_partEF7 hr) (h7 3) u v
        (2 * a + r) (2 * a + 2 * r) (4 * a + 2 * r) (by simp [partEF7, a]) (by simp [partEF7, a])
        (show ((partEF7Swap r hr).pts 6 : ℝ) = 4 * a + 2 * r by simp [partEF7Swap, a]),
      shuffleBlock_one_pts _ _ _ (reindex_partEF5 hr) (h5 1) u v
        ((1 + r) / 4) ((1 + r) / 2) ((3 - r) / 4) (by simp [partEF5]) (by simp [partEF5])
        (show ((partEF5Swap r hr).pts 4 : ℝ) = (3 - r) / 4 by simp [partEF5Swap])]
    refine (congrArg₂ (· + ·) (block_congr rfl (by ring) rfl)
      (block_congr (by ring) (by ring) (by ring))).trans
      ((diag_block_split (x₀ := a + r) (y₀ := 3 * a + 2 * r) (L₁ := a) (L₂ := r) ha hr.1).trans
        (block_congr (by dsimp [a]; ring) (by dsimp [a]; ring) (by dsimp [a]; ring)))
  have hb4 : shuffleBlock (partEF7 r hr) permEF7 ![1, 1, 1, 1, 1, 1, 1] 4 u v =
      shuffleBlock (partEF5 r hr) permEF5 ![1, 1, 1, 1, 1] 2 u v := by
    rw [shuffleBlock_one_pts _ _ _ (reindex_partEF7 hr) (h7 4) u v
        (2 * a + 2 * r) (3 * a + 2 * r) r (by simp [partEF7, a]) (by simp [partEF7, a])
        (show ((partEF7Swap r hr).pts 1 : ℝ) = r by simp [partEF7Swap]),
      shuffleBlock_one_pts _ _ _ (reindex_partEF5 hr) (h5 2) u v
        ((1 + r) / 2) ((3 - r) / 4) r (by simp [partEF5]) (by simp [partEF5])
        (show ((partEF5Swap r hr).pts 1 : ℝ) = r by simp [partEF5Swap])]
    exact block_congr (by dsimp [a]; ring) (by dsimp [a]; ring) rfl
  have hb5 : shuffleBlock (partEF7 r hr) permEF7 ![1, 1, 1, 1, 1, 1, 1] 5 u v =
      shuffleBlock (partEF5 r hr) permEF5 ![1, 1, 1, 1, 1] 3 u v := by
    rw [shuffleBlock_one_pts _ _ _ (reindex_partEF7 hr) (h7 5) u v
        (3 * a + 2 * r) (3 * a + 3 * r) 0 (by simp [partEF7, a]) (by simp [partEF7, a])
        (show ((partEF7Swap r hr).pts 0 : ℝ) = 0 by simp [partEF7Swap]),
      shuffleBlock_one_pts _ _ _ (reindex_partEF5 hr) (h5 3) u v
        ((3 - r) / 4) ((3 + 3 * r) / 4) 0 (by simp [partEF5]) (by simp [partEF5])
        (show ((partEF5Swap r hr).pts 0 : ℝ) = 0 by simp [partEF5Swap])]
    exact block_congr (by dsimp [a]; ring) (by dsimp [a]; ring) rfl
  have hb6 : shuffleBlock (partEF7 r hr) permEF7 ![1, 1, 1, 1, 1, 1, 1] 6 u v =
      shuffleBlock (partEF5 r hr) permEF5 ![1, 1, 1, 1, 1] 4 u v := by
    rw [shuffleBlock_one_pts _ _ _ (reindex_partEF7 hr) (h7 6) u v
        (3 * a + 3 * r) 1 (2 * a + 2 * r) (by simp [partEF7, a]) (by simp [partEF7])
        (show ((partEF7Swap r hr).pts 4 : ℝ) = 2 * a + 2 * r by simp [partEF7Swap, a]),
      shuffleBlock_one_pts _ _ _ (reindex_partEF5 hr) (h5 4) u v
        ((3 + 3 * r) / 4) 1 ((1 + r) / 2) (by simp [partEF5]) (by simp [partEF5])
        (show ((partEF5Swap r hr).pts 3 : ℝ) = (1 + r) / 2 by simp [partEF5Swap])]
    exact block_congr (by dsimp [a]; ring) (by dsimp [a]; ring) (by dsimp [a]; ring)
  rw [copulaEF_eq_partEF5 hr, copulaEF7_eq_partEF7 hr, Copula.shuffleM_apply,
    Copula.shuffleM_apply, Fin.sum_univ_five, Fin.sum_univ_seven]; linarith

private def clampR (r x t : ℝ) : ℝ := min (max (t - x) 0) r
private lemma clampR_nonneg {r : ℝ} (hr : 0 ≤ r) (x t : ℝ) : 0 ≤ clampR r x t :=
  le_min (le_max_right _ _) hr
private lemma clampR_le (r x t : ℝ) : clampR r x t ≤ r := min_le_right _ _
private lemma clampR_anti {r x y : ℝ} (hxy : x ≤ y) (t : ℝ) : clampR r y t ≤ clampR r x t :=
  min_le_min_right r (max_le_max_right 0 (by linarith))
private lemma clampR_of_le {r x t : ℝ} (hr : 0 ≤ r) (ht : t ≤ x) : clampR r x t = 0 := by
  rw [clampR, max_eq_right (by linarith), min_eq_left hr]
private lemma clampR_of_ge {r x t : ℝ} (hr : 0 ≤ r) (ht : x + r ≤ t) : clampR r x t = r := by
  rw [clampR, max_eq_left (by linarith), min_eq_right (by linarith)]

private lemma copulaEF7_sub_survival_eq {r : ℝ} (hr : r ∈ Set.Icc 0 (1 / 3))
    (u v : unitInterval) :
    let a := (1 - 3 * r) / 4
    copulaEF7 r hr u v - (copulaEF7 r hr).survival u v =
      (min (clampR r a u) (clampR r (2 * a + r) v) -
        min (clampR r a u) (clampR r (4 * a + 2 * r) v)) +
      (min (clampR r (2 * a + r) u) (clampR r (4 * a + 2 * r) v) -
        min (clampR r (2 * a + r) u) (clampR r 0 v)) +
      (min (clampR r (3 * a + 2 * r) u) (clampR r 0 v) -
        min (clampR r (3 * a + 2 * r) u) (clampR r (2 * a + r) v)) := by
  intro a
  have hsurv : (copulaEF7 r hr).survival =
      Copula.shuffleM (partEF7 r hr) permEF7Surv ![1, 1, 1, 1, 1, 1, 1] := by
    rw [survival_copulaEF7 hr]; rfl
  rw [hsurv, copulaEF7_eq_partEF7 hr, Copula.shuffleM_apply, Copula.shuffleM_apply,
    Fin.sum_univ_seven, Fin.sum_univ_seven]
  have h7 (j : Fin 7) : (![1, 1, 1, 1, 1, 1, 1] : Fin 7 → ℤˣ) j = 1 := by fin_cases j <;> rfl
  simp only [shuffleBlock_of_eq_one _ _ (h7 _), reindex_partEF7 hr, reindex_partEF7_surv hr]
  have hp0 : permEF7 0 = permEF7Surv 0 := rfl; have hp2 : permEF7 2 = permEF7Surv 2 := rfl
  have hp4 : permEF7 4 = permEF7Surv 4 := rfl; have hp6 : permEF7 6 = permEF7Surv 6 := rfl
  have hlen1 : (partEF7 r hr).pieceLen 1 = r := by simp [partEF7, UnitPartition.pieceLen_apply]
  have hlen3 : (partEF7 r hr).pieceLen 3 = r := by
    simp [partEF7, UnitPartition.pieceLen_apply]; ring
  have hlen5 : (partEF7 r hr).pieceLen 5 = r := by
    simp [partEF7, UnitPartition.pieceLen_apply]; ring
  have hp1a : permEF7 1 = 3 := rfl; have hp1b : permEF7Surv 1 = 6 := rfl
  have hp3a : permEF7 3 = 6 := rfl; have hp3b : permEF7Surv 3 = 0 := rfl
  have hp5a : permEF7 5 = 0 := rfl; have hp5b : permEF7Surv 5 = 3 := rfl
  rw [hp0, hp2, hp4, hp6, hlen1, hlen3, hlen5, hp1a, hp1b, hp3a, hp3b, hp5a, hp5b,
    show ((partEF7 r hr).pts (1 : Fin 7).castSucc : ℝ) = a by simp [partEF7, a],
    show ((partEF7 r hr).pts (3 : Fin 7).castSucc : ℝ) = 2 * a + r by simp [partEF7, a],
    show ((partEF7 r hr).pts (5 : Fin 7).castSucc : ℝ) = 3 * a + 2 * r by simp [partEF7, a],
    show ((partEF7Swap r hr).pts (0 : Fin 7).castSucc : ℝ) = 0 by simp [partEF7Swap],
    show ((partEF7Swap r hr).pts (3 : Fin 7).castSucc : ℝ) = 2 * a + r by simp [partEF7Swap, a],
    show ((partEF7Swap r hr).pts (6 : Fin 7).castSucc : ℝ) = 4 * a + 2 * r by simp [partEF7Swap, a]]
  dsimp only [clampR]; ring

/-- Every shuffle copula `copulaEF r hr` (`r ∈ [0, 1 / 3]`) has radial asymmetry `r`. -/
@[simp] theorem radialAsymmetry_copulaEF {r : ℝ} (hr : r ∈ Set.Icc 0 (1 / 3)) :
    (copulaEF r hr).radialAsymmetry = r := by
  rw [copulaEF_eq_copulaEF7 hr]
  set a := (1 - 3 * r) / 4
  have ha : 0 ≤ a := by dsimp [a]; linarith [hr.2]
  refine le_antisymm (Copula.radialAsymmetry_le_iff.mpr fun u v ↦ ?_) ?_
  · rw [copulaEF7_sub_survival_eq hr u v]
    set ξ₁ := clampR r a u; set ξ₃ := clampR r (2 * a + r) u
    set ξ₅ := clampR r (3 * a + 2 * r) u; set η₀ := clampR r 0 v
    set η₃ := clampR r (2 * a + r) v; set η₆ := clampR r (4 * a + 2 * r) v
    have hη60 : 0 ≤ η₆ := clampR_nonneg hr.1 (4 * a + 2 * r) v
    have hη3r : η₃ ≤ r := clampR_le r (2 * a + r) v
    have hη0r : η₀ ≤ r := clampR_le r 0 v
    have hη63 : η₆ ≤ η₃ := clampR_anti (by linarith [hr.1]) v
    have hη30 : η₃ ≤ η₀ := clampR_anti (by linarith [hr.1]) v
    rcases le_total (u : ℝ) (2 * a + r) with hu1 | hu1
    · rw [show ξ₃ = 0 from clampR_of_le hr.1 hu1,
        show ξ₅ = 0 from clampR_of_le hr.1 (by linarith [hr.1]),
        min_eq_left hη60, min_eq_left (hη60.trans (hη63.trans hη30)),
        min_eq_left (hη60.trans hη63), abs_le]
      exact ⟨by linarith [min_le_min_left ξ₁ hη63, hr.1],
        by linarith [(min_le_right ξ₁ η₃).trans hη3r, le_min (clampR_nonneg hr.1 a u) hη60]⟩
    · have h1 : ξ₁ = r := clampR_of_ge hr.1 (by linarith)
      rcases le_total (u : ℝ) (3 * a + 2 * r) with hu2 | hu2
      · rw [h1, show ξ₅ = 0 from clampR_of_le hr.1 hu2, min_eq_right hη3r,
          min_eq_right (hη63.trans hη3r), min_eq_left (hη60.trans (hη63.trans hη30)),
          min_eq_left (hη60.trans hη63), abs_le]
        have hξ30 : 0 ≤ ξ₃ := clampR_nonneg hr.1 (2 * a + r) u
        have hξ3r : ξ₃ ≤ r := clampR_le r (2 * a + r) u
        exact ⟨by linarith [le_min hξ30 hη60, (min_le_left ξ₃ η₀).trans hξ3r],
          by linarith [min_le_right ξ₃ η₆, le_min hξ30 (hη60.trans (hη63.trans hη30))]⟩
      · rw [h1, show ξ₃ = r from clampR_of_ge hr.1 (by linarith), min_eq_right hη3r,
          min_eq_right (hη63.trans hη3r), min_eq_right hη0r]
        rcases le_total ξ₅ η₃ with hc1 | hc1 <;> rcases le_total ξ₅ η₀ with hc2 | hc2 <;>
          simp only [min_eq_left, min_eq_right, *] <;> rw [abs_le] <;>
          exact ⟨by linarith [hη60.trans hη63, hr.1], by linarith [hr.1]⟩
  · let u₀ : unitInterval := ⟨(1 + r) / 4, by linarith [hr.1], by linarith [hr.2]⟩
    let v₀ : unitInterval := ⟨(1 + r) / 2, by linarith [hr.1], by linarith [hr.2]⟩
    have hpt : copulaEF7 r hr u₀ v₀ - (copulaEF7 r hr).survival u₀ v₀ = r := by
      rw [copulaEF7_sub_survival_eq hr u₀ v₀,
        clampR_of_ge (x := (1 - 3 * r) / 4) (t := u₀) hr.1 (by dsimp [u₀]; linarith),
        clampR_of_le (x := 2 * ((1 - 3 * r) / 4) + r) (t := u₀) hr.1
          (by dsimp [u₀]; linarith [hr.2]),
        clampR_of_le (x := 3 * ((1 - 3 * r) / 4) + 2 * r) (t := u₀) hr.1
          (by dsimp [u₀]; linarith [hr.1, hr.2]),
        clampR_of_ge (x := 2 * ((1 - 3 * r) / 4) + r) (t := v₀) hr.1 (by dsimp [v₀]; linarith),
        clampR_of_le (x := 4 * ((1 - 3 * r) / 4) + 2 * r) (t := v₀) hr.1
          (by dsimp [v₀]; linarith [hr.2]),
        min_self, min_eq_right hr.1, min_self, min_eq_left (clampR_nonneg hr.1 0 v₀),
        min_eq_left hr.1]
      ring
    exact hpt.symm.trans_le ((copulaEF7 r hr).sub_survival_le_radialAsymmetry u₀ v₀)

/-- Quarter-point transpose evaluation
`F_r((1 + r) / 4, (1 + r) / 2) - F_r((1 + r) / 2, (1 + r) / 4) = (1 + r) / 4`. -/
theorem sub_swap_copulaEF_quarter {r : ℝ} (hr : r ∈ Set.Icc 0 (1 / 3)) :
    (copulaEF r hr) ⟨(1 + r) / 4, by linarith [hr.1], by linarith [hr.2]⟩
        ⟨(1 + r) / 2, by linarith [hr.1], by linarith [hr.2]⟩ -
      (copulaEF r hr) ⟨(1 + r) / 2, by linarith [hr.1], by linarith [hr.2]⟩
        ⟨(1 + r) / 4, by linarith [hr.1], by linarith [hr.2]⟩ = (1 + r) / 4 := by
  let u₀ : unitInterval := ⟨(1 + r) / 4, by linarith [hr.1], by linarith [hr.2]⟩
  let v₀ : unitInterval := ⟨(1 + r) / 2, by linarith [hr.1], by linarith [hr.2]⟩
  have hu1 : u₀ = (partEF5 r hr).pts 1 := Subtype.ext (by simp [u₀, partEF5])
  have hv3 : v₀ = (partEF5Swap r hr).pts 3 := Subtype.ext (by simp [v₀, partEF5Swap])
  have hv2 : v₀ = (partEF5 r hr).pts 2 := Subtype.ext (by simp [v₀, partEF5])
  have hu2 : u₀ = (partEF5Swap r hr).pts 2 := Subtype.ext (by simp [u₀, partEF5Swap])
  have h1 : copulaEF r hr u₀ v₀ = (1 + r) / 4 := by
    have hpts := Copula.shuffleM_pts_reindex_pts (partEF5 r hr) permEF5 ![1, 1, 1, 1, 1] 1 3
    rw [reindex_partEF5 hr, Finset.sum_filter, Fin.sum_univ_five] at hpts
    rw [copulaEF_eq_partEF5 hr, hu1, hv3, hpts]
    simp [partEF5, permEF5, UnitPartition.pieceLen_apply, Equiv.swap_apply_def]
  have h2 : copulaEF r hr v₀ u₀ = 0 := by
    have hpts := Copula.shuffleM_pts_reindex_pts (partEF5 r hr) permEF5 ![1, 1, 1, 1, 1] 2 2
    rw [reindex_partEF5 hr, Finset.sum_filter, Fin.sum_univ_five] at hpts
    rw [copulaEF_eq_partEF5 hr, hv2, hu2, hpts]
    simp [permEF5, Equiv.swap_apply_def]
  change copulaEF r hr u₀ v₀ - copulaEF r hr v₀ u₀ = (1 + r) / 4; rw [h1, h2, sub_zero]

/-- Lower bound `(1 + r) / 4 ≤ (copulaEF r hr).nonExchangeability` witnessed at
`((1 + r) / 4, (1 + r) / 2)`. -/
theorem one_add_div_four_le_nonExchangeability_copulaEF {r : ℝ} (hr : r ∈ Set.Icc 0 (1 / 3)) :
    (1 + r) / 4 ≤ (copulaEF r hr).nonExchangeability :=
  (sub_swap_copulaEF_quarter hr).symm.trans_le ((copulaEF r hr).sub_swap_le_nonExchangeability
    ⟨(1 + r) / 4, by linarith [hr.1], by linarith [hr.2]⟩
    ⟨(1 + r) / 2, by linarith [hr.1], by linarith [hr.2]⟩)

end Papers.arxiv_2610_16631
