module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Haojie Chen, Chuangqiang Hu, Guorui Ma,
   "Length Bounds for MDS Algebraic Geometry Codes of Arbitrary Positive Genus",
   arXiv:2610.39434 (v1), https://arxiv.org/abs/2610.39434v1. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2610_39434.CharacterSums
public import Papers.arxiv_2610_39434.GoppaDivisors
public import Papers.arxiv_2610_39434.SubsetSums

import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Necessary Length Inequalities for MDS Algebraic Geometry Codes (`arXiv:2610.39434v1`)

This module formalizes Subsection 2.3 (together with the `charSumMax` formulation of
Subsection 2.2) of Haojie Chen, Chuangqiang Hu, and Guorui Ma, *Length Bounds for MDS Algebraic
Geometry Codes of Arbitrary Positive Genus* (`arXiv:2610.39434v1`), establishing:

* The `charSumMax` subset-sum equidistribution and positivity bounds
  `abs_card_mul_subsetSumCount_div_choose_sub_one_le` and `subsetSumCount_pos_of_lt`.
* The dimension/codimension cutoff `codeCutoff` (`κ = min k (n - k)`) and logarithmic threshold
  `mdsLogBound` (`Λ_g(q)`).
* The intrinsic and uniform necessary length inequalities `intrinsic_mds_length_ineq` and
  `uniform_mds_length_ineq` for MDS functional Goppa codes.

## Main declarations

* `Papers.arxiv_2610_39434.abs_card_mul_subsetSumCount_div_choose_sub_one_le`,
  `Papers.arxiv_2610_39434.subsetSumCount_pos_of_lt`
* `Papers.arxiv_2610_39434.codeCutoff`, `Papers.arxiv_2610_39434.codeCutoff_def`
* `Papers.arxiv_2610_39434.mdsLogBound`, `Papers.arxiv_2610_39434.mdsLogBound_def`,
  `Papers.arxiv_2610_39434.mdsLogBound_pos`, `Papers.arxiv_2610_39434.mdsLogBound_between_log`
* `Papers.arxiv_2610_39434.intrinsic_mds_length_ineq`,
  `Papers.arxiv_2610_39434.uniform_mds_length_ineq`

## Source correspondence

* Subsection 2.2 (`\label{prop:subset-sums}`, `\eqref{eq:subset-bound}`,
  `\eqref{eq:subset-positivity}`): `abs_card_mul_subsetSumCount_div_choose_sub_one_le`,
  `subsetSumCount_pos_of_lt`.
* Section 1 & Subsection 2.3 (`\eqref{eq:kappa}`, `\eqref{eq:Lambda}`,
  `\eqref{eq:intrinsic-necessary}`, `\eqref{eq:uniform-necessary}`): `codeCutoff`, `mdsLogBound`,
  `intrinsic_mds_length_ineq`, `uniform_mds_length_ineq`.

## Formalization Notes

None.
-/

@[expose] public section

open TauCeti AlgebraicGeometry Divisor

namespace Papers.arxiv_2610_39434

/-! ### Subsection 2.2 (`charSumMax` Formulation) -/

/-- Quantitative subset-sum equidistribution bound expressed directly in terms of `charSumMax S`. -/
theorem abs_card_mul_subsetSumCount_div_choose_sub_one_le {A : Type*}
    [AddCommGroup A] [Fintype A] (hA : 2 ≤ Fintype.card A) {S : Finset A} {m : ℕ}
    (hm1 : 1 ≤ m) (hmn : m ≤ S.card - 1) (b : A) :
    |(Fintype.card A : ℝ) * (subsetSumCount m b S : ℝ) / (Nat.choose S.card m : ℝ) - 1| ≤
      ((Fintype.card A : ℝ) - 1) * ((S.card : ℝ) + 1) *
        Real.exp (-((m : ℝ) * ((S.card - m : ℕ) : ℝ) / (S.card : ℝ) ^ 2) *
          ((S.card : ℝ) - charSumMax S)) :=
  abs_card_mul_subsetSumCount_div_choose_sub_one_le_of_forall hA hm1 hmn b
    fun _ hχ ↦ norm_sum_char_le_charSumMax S hχ

/-- Positivity criterion for `m`-element subset sums expressed directly in terms of
`charSumMax S`. -/
theorem subsetSumCount_pos_of_lt {A : Type*} [AddCommGroup A] [Fintype A]
    (hA : 2 ≤ Fintype.card A) {S : Finset A} {m : ℕ} (hm1 : 1 ≤ m) (hmn : m ≤ S.card - 1)
    (b : A)
    (hlog : Real.log (((Fintype.card A : ℝ) - 1) * ((S.card : ℝ) + 1)) <
      ((m : ℝ) * ((S.card - m : ℕ) : ℝ) / (S.card : ℝ) ^ 2) *
        ((S.card : ℝ) - charSumMax S)) :
    0 < subsetSumCount m b S :=
  subsetSumCount_pos_of_forall_of_lt hA hm1 hmn b
    (fun _ hχ ↦ norm_sum_char_le_charSumMax S hχ) hlog

/-! ### Dimension Cutoffs and Logarithmic Threshold -/

/-- Minimum of dimension and codimension: `codeCutoff n k_c = min k_c (n - k_c)`. -/
def codeCutoff (n k_c : ℕ) : ℕ :=
  min k_c (n - k_c)

/-- Unfolding identity for `codeCutoff`. -/
theorem codeCutoff_def (n k_c : ℕ) :
    codeCutoff n k_c = min k_c (n - k_c) :=
  rfl

/-- Logarithmic genus-field threshold:
`mdsLogBound g q = 2 * g * log (√q + 1) + log (q + 2 + 2 * g * √q)`. -/
noncomputable def mdsLogBound (g q : ℕ) : ℝ :=
  2 * (g : ℝ) * Real.log (Real.sqrt q + 1) +
    Real.log ((q : ℝ) + 2 + 2 * (g : ℝ) * Real.sqrt q)

/-- Unfolding identity for `mdsLogBound`. -/
theorem mdsLogBound_def (g q : ℕ) :
    mdsLogBound g q =
      2 * (g : ℝ) * Real.log (Real.sqrt q + 1) +
        Real.log ((q : ℝ) + 2 + 2 * (g : ℝ) * Real.sqrt q) :=
  rfl

/-- Positivity of `mdsLogBound g q` for `1 ≤ g` and `2 ≤ q`. -/
theorem mdsLogBound_pos {g q : ℕ} (hg : 1 ≤ g) (hq : 2 ≤ q) :
    0 < mdsLogBound g q := by
  rw [mdsLogBound_def]
  have hq_sqrt_pos : 0 < Real.sqrt q := Real.sqrt_pos.mpr (by exact_mod_cast (by omega : 0 < q))
  have h1 : 0 < Real.log (Real.sqrt q + 1) := Real.log_pos (by linarith)
  have h2 : 0 < Real.log ((q : ℝ) + 2 + 2 * (g : ℝ) * Real.sqrt q) := by
    refine Real.log_pos ?_
    have hq2 : (2 : ℝ) ≤ q := by exact_mod_cast hq
    have hg0 : (0 : ℝ) ≤ 2 * (g : ℝ) * Real.sqrt q := by positivity
    linarith
  have hg_pos : (0 : ℝ) < g := Nat.cast_pos.mpr hg
  positivity

/-- Two-sided logarithmic comparison for `mdsLogBound g q`: for `1 ≤ q`,
`(g + 1) * log q ≤ mdsLogBound g q ≤ (g + 1) * log q + (2 * g * log 2 + log (3 + 2 * g))`. -/
theorem mdsLogBound_between_log {g q : ℕ} (hq : 1 ≤ q) :
    ((g : ℝ) + 1) * Real.log q ≤ mdsLogBound g q ∧
      mdsLogBound g q ≤
        ((g : ℝ) + 1) * Real.log q +
          (2 * (g : ℝ) * Real.log 2 + Real.log (3 + 2 * (g : ℝ))) := by
  have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr hq
  have hq_ge1 : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hsqrt_pos : 0 < Real.sqrt q := Real.sqrt_pos.mpr hq_pos
  have hsqrt_ge1 : 1 ≤ Real.sqrt q := Real.one_le_sqrt.mpr hq_ge1
  have hsqrt_le : Real.sqrt q ≤ q := by
    calc Real.sqrt q = Real.sqrt q * 1 := (mul_one _).symm
      _ ≤ Real.sqrt q * Real.sqrt q := mul_le_mul_of_nonneg_left hsqrt_ge1 hsqrt_pos.le
      _ = q := Real.mul_self_sqrt hq_pos.le
  have hlog_sqrt : Real.log (Real.sqrt q) = (1 / 2 : ℝ) * Real.log q := by
    rw [Real.sqrt_eq_rpow, Real.log_rpow hq_pos]
  have hlog1_lo : (1 / 2 : ℝ) * Real.log q ≤ Real.log (Real.sqrt q + 1) := by
    rw [← hlog_sqrt]
    exact Real.log_le_log hsqrt_pos (by linarith)
  have hlog1_hi : Real.log (Real.sqrt q + 1) ≤ Real.log 2 + (1 / 2 : ℝ) * Real.log q := by
    have hle : Real.sqrt q + 1 ≤ 2 * Real.sqrt q := by linarith
    have hlog := Real.log_le_log (by positivity) hle
    rwa [Real.log_mul (by norm_num) hsqrt_pos.ne', hlog_sqrt] at hlog
  have hlog2_lo : Real.log q ≤ Real.log ((q : ℝ) + 2 + 2 * (g : ℝ) * Real.sqrt q) := by
    refine Real.log_le_log hq_pos ?_
    have hmul : 0 ≤ 2 * (g : ℝ) * Real.sqrt q := by positivity
    linarith
  have hlog2_hi :
      Real.log ((q : ℝ) + 2 + 2 * (g : ℝ) * Real.sqrt q) ≤
        Real.log (3 + 2 * (g : ℝ)) + Real.log q := by
    have hmul : 2 * (g : ℝ) * Real.sqrt q ≤ 2 * (g : ℝ) * (q : ℝ) :=
      mul_le_mul_of_nonneg_left hsqrt_le (by positivity)
    have hle : (q : ℝ) + 2 + 2 * (g : ℝ) * Real.sqrt q ≤ (3 + 2 * (g : ℝ)) * (q : ℝ) := by
      nlinarith
    have hlog := Real.log_le_log (by positivity) hle
    rwa [Real.log_mul (by positivity) hq_pos.ne'] at hlog
  rw [mdsLogBound_def]
  have hg_nonneg : (0 : ℝ) ≤ g := Nat.cast_nonneg g
  have hmul_lo : 2 * (g : ℝ) * ((1 / 2 : ℝ) * Real.log q) ≤
      2 * (g : ℝ) * Real.log (Real.sqrt q + 1) :=
    mul_le_mul_of_nonneg_left hlog1_lo (by positivity)
  have hmul_hi : 2 * (g : ℝ) * Real.log (Real.sqrt q + 1) ≤
      2 * (g : ℝ) * (Real.log 2 + (1 / 2 : ℝ) * Real.log q) :=
    mul_le_mul_of_nonneg_left hlog1_hi (by positivity)
  constructor <;> linarith

/-! ### Subsection 2.3: Application to the MDS Condition -/

section NecessaryCondition

variable {k F : Type*} [Field k] [Fintype k] [Field F] [Algebra k F]

omit [Fintype k] in
private lemma subsetSumCount_target_eq_zero [DecidableEq k] (hF : IsFunctionField k F)
    [DecidableEq (PicZero hF)]
    (hex : IsIntegrallyClosedIn k F) (hg : 1 ≤ genus k F)
    {n k_c : ℕ} {P : Fin n → Place k F} (hPinj : Function.Injective P)
    (hPdeg : ∀ i, (P i).degree = 1) {G : Divisor k F} (hGdisj : ∀ i, G.coeff (P i) = 0)
    (hkdim : Module.finrank k (goppaEvalCode hPdeg hGdisj) = k_c)
    (hmds : TauCeti.IsMDS (goppaEvalCode hPdeg hGdisj))
    (hk_ge : genus k F + 1 ≤ k_c) (hnk_ge : genus k F + 1 ≤ n - k_c)
    (hdegG : Divisor.degree G = (k_c : ℤ) + (genus k F : ℤ) - 1)
    {P₀ : Place k F} (hP₀ : P₀.degree = 1) :
    let f : Fin n → PicZero hF := fun i ↦ abelJacobiMap hF hP₀ (P i)
    let S : Finset (PicZero hF) := Finset.univ.image f
    let bDiv : Divisor k F := G - ((k_c : ℤ) + (genus k F : ℤ) - 1) • WeilDivisor.ofPoint P₀
    let b : PicZero hF := ⟨(Place.orderSystem hF).divisorClass bDiv, by
      rw [AddMonoidHom.mem_ker, Divisor.degreeClass_divisorClass, map_sub, map_zsmul,
        Divisor.degree_ofPoint, hP₀, Nat.cast_one, smul_eq_mul, mul_one, hdegG, sub_self]⟩
    subsetSumCount k_c b S = 0 := by
  classical
  intro f S bDiv b
  have hf_inj : Function.Injective f := fun i j hij ↦
    hPinj (abelJacobiMap_injOn hF hg hP₀ (hPdeg i) (hPdeg j) hij)
  have hmds_finset := (isMDS_goppaEvalCode_iff_forall_finset hF hex hg hPinj hPdeg hGdisj
    hkdim hk_ge hnk_ge).mp hmds
  by_contra hne0
  have hpos : 0 < subsetSumCount k_c b S := Nat.pos_of_ne_zero hne0
  rw [subsetSumCount_def, Finset.card_pos] at hpos
  obtain ⟨U, hU⟩ := hpos
  rw [Finset.mem_filter, Finset.mem_powersetCard] at hU
  obtain ⟨⟨hUS, hUcard⟩, hUsum⟩ := hU
  obtain ⟨T, -, rfl⟩ := Finset.subset_image_iff.mp (show U ⊆ Finset.univ.image f from hUS)
  have hTcard : T.card = k_c := by
    rwa [Finset.card_image_of_injective T hf_inj] at hUcard
  have hTsum : ∑ i ∈ T, f i = b := by
    rwa [Finset.sum_image (fun i _ j _ hij ↦ hf_inj hij)] at hUsum
  have hcl_eq : (Place.orderSystem hF).divisorClass
      ((∑ i ∈ T, WeilDivisor.ofPoint (P i)) - (k_c : ℤ) • WeilDivisor.ofPoint P₀) =
      (Place.orderSystem hF).divisorClass bDiv := by
    have hcoe : (∑ i ∈ T, (f i : (Place.orderSystem hF).ClassGroup)) =
        (Place.orderSystem hF).divisorClass bDiv := by
      have h1 := congrArg (AddSubgroup.subtype _) hTsum
      simpa [map_sum] using h1
    have hsum_cl : (∑ i ∈ T, (f i : (Place.orderSystem hF).ClassGroup)) =
        (Place.orderSystem hF).divisorClass
          ((∑ i ∈ T, WeilDivisor.ofPoint (P i)) - (k_c : ℤ) • WeilDivisor.ofPoint P₀) := by
      have hterm : ∀ i ∈ T, (f i : (Place.orderSystem hF).ClassGroup) =
          (Place.orderSystem hF).divisorClass
            (WeilDivisor.ofPoint (P i) - WeilDivisor.ofPoint P₀) := fun i _ ↦
        coe_abelJacobiMap_of_degree_eq_one hF hP₀ (hPdeg i)
      rw [Finset.sum_congr rfl hterm, ← map_sum, Finset.sum_sub_distrib, Finset.sum_const,
        hTcard, ← natCast_zsmul]
    exact hsum_cl.symm.trans hcoe
  rw [← sub_eq_zero, ← map_sub, Divisor.divisorClass_eq_zero_iff hF] at hcl_eq
  obtain ⟨u, hu⟩ := hcl_eq
  have hprin : Divisor.principal hF u + (G - ∑ i ∈ T, WeilDivisor.ofPoint (P i)) =
      ((genus k F : ℤ) - 1) • WeilDivisor.ofPoint P₀ := by
    rw [hu]
    dsimp only [bDiv]
    have hsplit : ((k_c : ℤ) + (genus k F : ℤ) - 1) • WeilDivisor.ofPoint P₀ =
        (k_c : ℤ) • WeilDivisor.ofPoint P₀ + ((genus k F : ℤ) - 1) • WeilDivisor.ofPoint P₀ := by
      rw [← add_zsmul]
      congr 1
      ring
    rw [hsplit]
    abel
  have heff : (0 : Divisor k F) ≤
      Divisor.principal hF u + (G - ∑ i ∈ T, WeilDivisor.ofPoint (P i)) := by
    rw [hprin]
    exact zsmul_nonneg (WeilDivisor.ofPoint_nonneg P₀) (by omega)
  have humem : (u : F) ∈ riemannRochSpace (G - ∑ i ∈ T, WeilDivisor.ofPoint (P i)) :=
    (mem_riemannRochSpace_units_iff hF).mpr heff
  have hne_bot : riemannRochSpace (G - ∑ i ∈ T, WeilDivisor.ofPoint (P i)) ≠ ⊥ := by
    intro hbot
    rw [hbot, Submodule.mem_bot] at humem
    exact u.ne_zero humem
  have hdim_pos : 1 ≤ (G - ∑ i ∈ T, WeilDivisor.ofPoint (P i)).dim :=
    (Divisor.one_le_dim_iff_riemannRochSpace_ne_bot hF _).mpr hne_bot
  have hdim0 := hmds_finset T (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ T, hTcard⟩)
  omega

/-- Intrinsic necessary length inequality for MDS functional Goppa codes:
`(k_c (n - k_c) / n²) (2n - N - (2g - 2) √q) ≤ log ((h - 1)(n + 1))`. -/
theorem intrinsic_mds_length_ineq [DecidableEq k] (hF : IsFunctionField k F)
    (hex : IsIntegrallyClosedIn k F) (hg : 1 ≤ genus k F)
    {n k_c : ℕ} {P : Fin n → Place k F} (hPinj : Function.Injective P)
    (hPdeg : ∀ i, (P i).degree = 1) {G : Divisor k F} (hGdisj : ∀ i, G.coeff (P i) = 0)
    (hkdim : Module.finrank k (goppaEvalCode hPdeg hGdisj) = k_c)
    (hmds : TauCeti.IsMDS (goppaEvalCode hPdeg hGdisj))
    (hk_ge : genus k F + 1 ≤ k_c) (hnk_ge : genus k F + 1 ≤ n - k_c) :
    ((k_c : ℝ) * ((n - k_c : ℕ) : ℝ) / (n : ℝ) ^ 2) *
        (2 * (n : ℝ) - ((rationalPlaceFinset hF).card : ℝ) -
          (2 * (genus k F : ℝ) - 2) * Real.sqrt (Fintype.card k)) ≤
      Real.log (((Fintype.card (PicZero hF) : ℝ) - 1) * ((n : ℝ) + 1)) := by
  classical
  obtain ⟨_, hdegG, _, _⟩ := degree_and_dim_of_code_cutoffs hF hex hg hPinj hPdeg hGdisj
    hkdim hk_ge hnk_ge
  have hn_pos : 0 < n := by omega
  let i₀ : Fin n := ⟨0, hn_pos⟩
  let P₀ : Place k F := P i₀
  have hP₀ : P₀.degree = 1 := hPdeg i₀
  let f : Fin n → PicZero hF := fun i ↦ abelJacobiMap hF hP₀ (P i)
  have hf_inj : Function.Injective f := fun i j hij ↦
    hPinj (abelJacobiMap_injOn hF hg hP₀ (hPdeg i) (hPdeg j) hij)
  let S : Finset (PicZero hF) := Finset.univ.image f
  have hS_spec : ∀ x, x ∈ S ↔ ∃ i, abelJacobiMap hF hP₀ (P i) = x := fun x ↦ by
    simp [S, f]
  have hS_card : S.card = n := by
    rw [Finset.card_image_of_injective _ hf_inj, Finset.card_fin]
  have hn_le_h : n ≤ Fintype.card (PicZero hF) := by
    rw [← hS_card]
    exact Finset.card_le_univ S
  have hh2 : 2 ≤ Fintype.card (PicZero hF) := by omega
  let bDiv : Divisor k F :=
    G - ((k_c : ℤ) + (genus k F : ℤ) - 1) • WeilDivisor.ofPoint P₀
  let b : PicZero hF := ⟨(Place.orderSystem hF).divisorClass bDiv, by
    rw [AddMonoidHom.mem_ker, Divisor.degreeClass_divisorClass, map_sub, map_zsmul,
      Divisor.degree_ofPoint, hP₀, Nat.cast_one, smul_eq_mul, mul_one, hdegG, sub_self]⟩
  have hcount0 : subsetSumCount k_c b S = 0 :=
    subsetSumCount_target_eq_zero hF hex hg hPinj hPdeg hGdisj hkdim hmds hk_ge hnk_ge hdegG hP₀
  have hm1 : 1 ≤ k_c := by omega
  have hmn : k_c ≤ S.card - 1 := by omega
  have hsub_bound := abs_card_mul_subsetSumCount_div_choose_sub_one_le hh2 hm1 hmn b
  rw [hcount0, Nat.cast_zero, mul_zero, zero_div, zero_sub, abs_neg, abs_one, hS_card]
    at hsub_bound
  set h : ℕ := Fintype.card (PicZero hF)
  set C : ℝ := ((h : ℝ) - 1) * ((n : ℝ) + 1)
  set E : ℝ :=
    ((k_c : ℝ) * ((n - k_c : ℕ) : ℝ) / (n : ℝ) ^ 2) * ((n : ℝ) - charSumMax S)
  have hh4 : (4 : ℝ) ≤ h := by exact_mod_cast (by omega : 4 ≤ h)
  have hC_pos : 0 < C := by
    have hh_pos : (0 : ℝ) < (h : ℝ) - 1 := by linarith
    dsimp only [C]
    positivity
  have hexp_le : Real.exp E ≤ C := by
    have hE_eq :
        -((k_c : ℝ) * ((n - k_c : ℕ) : ℝ) / (n : ℝ) ^ 2) * ((n : ℝ) - charSumMax S) = -E := by
      dsimp only [E]
      ring
    rw [hE_eq] at hsub_bound
    calc Real.exp E = 1 * Real.exp E := (one_mul _).symm
      _ ≤ (C * Real.exp (-E)) * Real.exp E :=
          mul_le_mul_of_nonneg_right hsub_bound (Real.exp_pos E).le
      _ = C * (Real.exp (-E) * Real.exp E) := mul_assoc _ _ _
      _ = C := by rw [Real.exp_neg, inv_mul_cancel₀ (Real.exp_pos E).ne', mul_one]
  have hE_le : E ≤ Real.log C := by
    calc E = Real.log (Real.exp E) := (Real.log_exp E).symm
      _ ≤ Real.log C := Real.log_le_log (Real.exp_pos E) hexp_le
  have ⟨_, hPhi⟩ := charSumMax_abelJacobi_le hF hex hg hh2 hP₀ hPinj hPdeg hS_spec
  have hfac_nonneg : 0 ≤ (k_c : ℝ) * ((n - k_c : ℕ) : ℝ) / (n : ℝ) ^ 2 := by positivity
  have hdiff_le :
      2 * (n : ℝ) - ((rationalPlaceFinset hF).card : ℝ) -
          (2 * (genus k F : ℝ) - 2) * Real.sqrt (Fintype.card k) ≤
        (n : ℝ) - charSumMax S := by
    linarith
  have hmul_le :
      ((k_c : ℝ) * ((n - k_c : ℕ) : ℝ) / (n : ℝ) ^ 2) *
          (2 * (n : ℝ) - ((rationalPlaceFinset hF).card : ℝ) -
            (2 * (genus k F : ℝ) - 2) * Real.sqrt (Fintype.card k)) ≤
        E :=
    mul_le_mul_of_nonneg_left hdiff_le hfac_nonneg
  exact hmul_le.trans hE_le

/-- Uniform necessary length inequality for MDS functional Goppa codes:
`(k_c (n - k_c) / n²) (2n - q - 1 - (4g - 2) √q) ≤ mdsLogBound g q`. -/
theorem uniform_mds_length_ineq [DecidableEq k] (hF : IsFunctionField k F)
    (hex : IsIntegrallyClosedIn k F) (hg : 1 ≤ genus k F)
    {n k_c : ℕ} {P : Fin n → Place k F} (hPinj : Function.Injective P)
    (hPdeg : ∀ i, (P i).degree = 1) {G : Divisor k F} (hGdisj : ∀ i, G.coeff (P i) = 0)
    (hkdim : Module.finrank k (goppaEvalCode hPdeg hGdisj) = k_c)
    (hmds : TauCeti.IsMDS (goppaEvalCode hPdeg hGdisj))
    (hk_ge : genus k F + 1 ≤ k_c) (hnk_ge : genus k F + 1 ≤ n - k_c) :
    ((k_c : ℝ) * ((n - k_c : ℕ) : ℝ) / (n : ℝ) ^ 2) *
        (2 * (n : ℝ) - (Fintype.card k : ℝ) - 1 -
          (4 * (genus k F : ℝ) - 2) * Real.sqrt (Fintype.card k)) ≤
      mdsLogBound (genus k F) (Fintype.card k) := by
  classical
  have hint := intrinsic_mds_length_ineq hF hex hg hPinj hPdeg hGdisj hkdim hmds hk_ge hnk_ge
  have hweil_N := abs_card_rationalPlaceFinset_sub_le hF hex
  have hN_upper :
      ((rationalPlaceFinset hF).card : ℝ) ≤
        (Fintype.card k : ℝ) + 1 + 2 * (genus k F : ℝ) * Real.sqrt (Fintype.card k) := by
    have h := (abs_le.mp hweil_N).2
    linarith
  have hfac_nonneg : 0 ≤ (k_c : ℝ) * ((n - k_c : ℕ) : ℝ) / (n : ℝ) ^ 2 := by positivity
  have hlin_le :
      ((k_c : ℝ) * ((n - k_c : ℕ) : ℝ) / (n : ℝ) ^ 2) *
          (2 * (n : ℝ) - (Fintype.card k : ℝ) - 1 -
            (4 * (genus k F : ℝ) - 2) * Real.sqrt (Fintype.card k)) ≤
        ((k_c : ℝ) * ((n - k_c : ℕ) : ℝ) / (n : ℝ) ^ 2) *
          (2 * (n : ℝ) - ((rationalPlaceFinset hF).card : ℝ) -
            (2 * (genus k F : ℝ) - 2) * Real.sqrt (Fintype.card k)) := by
    refine mul_le_mul_of_nonneg_left ?_ hfac_nonneg
    linarith
  have hn_le_N : n ≤ (rationalPlaceFinset hF).card := by
    have hsub : Finset.univ.image P ⊆ rationalPlaceFinset hF := fun Q hQ ↦ by
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hQ
      exact (mem_rationalPlaceFinset_iff hF (P i)).mpr (hPdeg i)
    calc n = (Finset.univ.image P).card := by
            rw [Finset.card_image_of_injective _ hPinj, Finset.card_fin]
      _ ≤ (rationalPlaceFinset hF).card := Finset.card_le_card hsub
  have hn_le_h : n ≤ Fintype.card (PicZero hF) := by
    have hn_pos : 0 < n := by omega
    let P₀ : Place k F := P ⟨0, hn_pos⟩
    have hP₀ : P₀.degree = 1 := hPdeg ⟨0, hn_pos⟩
    have hinj' : Function.Injective (fun i ↦ abelJacobiMap hF hP₀ (P i)) := fun i j hij ↦
      hPinj (abelJacobiMap_injOn hF hg hP₀ (hPdeg i) (hPdeg j) hij)
    calc n = (Finset.univ.image (fun i ↦ abelJacobiMap hF hP₀ (P i))).card := by
            rw [Finset.card_image_of_injective _ hinj', Finset.card_fin]
      _ ≤ Fintype.card (PicZero hF) := Finset.card_le_univ _
  have hh_ge4 : (4 : ℝ) ≤ Fintype.card (PicZero hF) := by
    exact_mod_cast (by omega : 4 ≤ Fintype.card (PicZero hF))
  have hh_sub_pos : (0 : ℝ) < (Fintype.card (PicZero hF) : ℝ) - 1 := by linarith
  have hweil_h := card_picZero_le hF hex
  have h1 : (Fintype.card (PicZero hF) : ℝ) - 1 ≤
      (Real.sqrt (Fintype.card k) + 1) ^ (2 * genus k F) := by
    linarith
  have h2 : (n : ℝ) + 1 ≤
      (Fintype.card k : ℝ) + 2 + 2 * (genus k F : ℝ) * Real.sqrt (Fintype.card k) := by
    have hn_real : (n : ℝ) ≤ (rationalPlaceFinset hF).card := Nat.cast_le.mpr hn_le_N
    linarith
  have hprod_pos :
      0 < ((Fintype.card (PicZero hF) : ℝ) - 1) * ((n : ℝ) + 1) := by positivity
  have hprod_le :
      ((Fintype.card (PicZero hF) : ℝ) - 1) * ((n : ℝ) + 1) ≤
        (Real.sqrt (Fintype.card k) + 1) ^ (2 * genus k F) *
          ((Fintype.card k : ℝ) + 2 + 2 * (genus k F : ℝ) * Real.sqrt (Fintype.card k)) :=
    mul_le_mul h1 h2 (by positivity) (by positivity)
  have hlog_le :
      Real.log (((Fintype.card (PicZero hF) : ℝ) - 1) * ((n : ℝ) + 1)) ≤
        mdsLogBound (genus k F) (Fintype.card k) := by
    calc Real.log (((Fintype.card (PicZero hF) : ℝ) - 1) * ((n : ℝ) + 1))
        ≤ Real.log ((Real.sqrt (Fintype.card k) + 1) ^ (2 * genus k F) *
            ((Fintype.card k : ℝ) + 2 +
              2 * (genus k F : ℝ) * Real.sqrt (Fintype.card k))) :=
          Real.log_le_log hprod_pos hprod_le
      _ = Real.log ((Real.sqrt (Fintype.card k) + 1) ^ (2 * genus k F)) +
            Real.log ((Fintype.card k : ℝ) + 2 +
              2 * (genus k F : ℝ) * Real.sqrt (Fintype.card k)) :=
          Real.log_mul (by positivity) (by positivity)
      _ = ((2 * genus k F : ℕ) : ℝ) * Real.log (Real.sqrt (Fintype.card k) + 1) +
            Real.log ((Fintype.card k : ℝ) + 2 +
              2 * (genus k F : ℝ) * Real.sqrt (Fintype.card k)) := by
          rw [Real.log_pow]
      _ = mdsLogBound (genus k F) (Fintype.card k) := by
          rw [mdsLogBound_def, Nat.cast_mul, Nat.cast_ofNat]
  exact (hlin_le.trans hint).trans hlog_le

end NecessaryCondition

end Papers.arxiv_2610_39434
