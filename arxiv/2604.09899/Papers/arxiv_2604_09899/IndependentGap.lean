module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kathryn E. Hare, Franklin Mendivil, "The
   attainable almost sure large dimensions", arXiv:2604.09899, https://arxiv.org/abs/2604.09899.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_09899.GFunctions

import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Dimension Gaps for Independent Probabilities

This file formalizes Section 5.1 (and the Section 5 equicontractive preamble) of Hare and
Mendivil (`arXiv:2604.09899v1`), establishing the single-probability-vector envelope API on
`ValidProbVec F.K`, exact formulas and full range attainment in the equicontractive independent
case, and the uniform dimension gaps away from the Hausdorff dimension parameter `D` for general
independent probability weights.

## Main declarations

- `uniformValidProbVec`, `equiValidProbVec`,
  `convexValidProbVec`: canonical uniform, biased, and convex-combination constructors
  on `ValidProbVec`.
- `singleSupG`, `singleInfGprime`: envelope maps `M(p) = sup_θ G_p(θ)` and
  `M'(p) = inf_θ G'_p(θ)` on `ValidProbVec F.K`.
- `singleSupG_and_singleInfGprime_equicontractive`,
  `exists_equicontractive_singleSupG_eq`,
  `exists_equicontractive_singleInfGprime_eq`: closed-form formulas and `[D, ∞)` /
  `(0, D]` attainment for almost surely equicontractive families.
- `exists_gap_of_naturalWeight_sep`,
  `exists_gap_finite_of_naturalWeight_ne`,
  `exists_singleWeight_eq_hausdorffDimParam_of_naturalWeight_const`: uniform dimension
  gaps `G(D) - D > δ₁` and `D - G'(D) > δ₂` for independent probabilities under separation of
  natural Gibbs weights, and the discrete-alphabet dichotomy.

## Source correspondence

Formalizes Section 5 introduction and Section 5.1 (`\label{sec:independentrange}`,
`\label{thm:general_gap_condition}`, `\label{eq:gap_inequality2}`, `\label{eq:gap_inequality1}`,
`\label{cor:gap_finite}`) of `RangeLargeDimFunc_arxiv.tex`
(`arXiv:2604.09899v1`).
-/

@[expose] public section

open scoped BigOperators ENNReal NNReal Topology
open Filter MeasureTheory Metric Set

namespace Papers.arxiv_2604_09899

/-! ### Valid probability vector constructors and single-weight API -/

section ValidProbVecAPI

/-- Uniform strictly positive probability vector `(1 / K, ..., 1 / K)` on `Fin K` for `K > 0`. -/
noncomputable def uniformValidProbVec (K : ℕ) (hK : 0 < K) : ValidProbVec K :=
  ⟨fun _ ↦ 1 / (K : ℝ),
    ⟨fun _ ↦ div_pos zero_lt_one (Nat.cast_pos.mpr hK), by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        mul_one_div_cancel (Nat.cast_pos.mpr hK).ne']⟩⟩

@[simp]
lemma uniformValidProbVec_apply (K : ℕ) (hK : 0 < K) (i : Fin K) :
    (uniformValidProbVec K hK).1 i = 1 / (K : ℝ) := rfl

lemma equiValidProbVec_pos (K : ℕ) (hK : 2 ≤ K) {q : ℝ} (hq0 : 0 < q)
    (hqK : q ≤ 1 / (K : ℝ)) (i : Fin K) :
    0 < (if i = ⟨K - 1, Nat.sub_lt (lt_of_lt_of_le (by norm_num) hK) zero_lt_one⟩
      then 1 - ((K : ℝ) - 1) * q else q) := by
  split_ifs
  · have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le (by norm_num) hK)
    have hKq : q * (K : ℝ) ≤ 1 := by rwa [le_div_iff₀ hK_pos] at hqK
    linarith
  · exact hq0

lemma equiValidProbVec_sum (K : ℕ) (hK : 2 ≤ K) (q : ℝ) :
    ∑ i : Fin K,
      (if i = ⟨K - 1, Nat.sub_lt (lt_of_lt_of_le (by norm_num) hK) zero_lt_one⟩
        then 1 - ((K : ℝ) - 1) * q else q) = 1 := by
  classical
  let i_last : Fin K := ⟨K - 1, Nat.sub_lt (lt_of_lt_of_le (by norm_num) hK) zero_lt_one⟩
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i_last)]
  have h1 : (if i_last = i_last then 1 - ((K : ℝ) - 1) * q else q) = 1 - ((K : ℝ) - 1) * q := by
    simp
  have h2 : ∑ i ∈ Finset.univ.erase i_last,
      (if i = i_last then 1 - ((K : ℝ) - 1) * q else q) =
      ∑ _i ∈ Finset.univ.erase i_last, q :=
    Finset.sum_congr rfl fun i hi ↦ ite_eq_right (Finset.ne_of_mem_erase hi)
  rw [h1, h2, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _),
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    Nat.cast_sub (le_trans (by norm_num : 1 ≤ 2) hK), Nat.cast_one]
  ring

/-- Valid probability vector `{q, ..., q, 1 - (K - 1) q}` for `0 < q ≤ 1 / K` and `2 ≤ K`. -/
noncomputable def equiValidProbVec (K : ℕ) (hK : 2 ≤ K) {q : ℝ} (hq0 : 0 < q)
    (hqK : q ≤ 1 / (K : ℝ)) : ValidProbVec K :=
  ⟨fun i ↦ if i = ⟨K - 1, Nat.sub_lt (lt_of_lt_of_le (by norm_num) hK) zero_lt_one⟩
      then 1 - ((K : ℝ) - 1) * q else q,
    ⟨equiValidProbVec_pos K hK hq0 hqK, equiValidProbVec_sum K hK q⟩⟩

lemma convexValidProbVec_pos {K : ℕ} (p q : ValidProbVec K) {s : ℝ}
    (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (i : Fin K) :
    0 < (1 - s) * p.1 i + s * q.1 i := by
  rcases eq_or_lt_of_le hs1 with rfl | hlt
  · simp [q.2.1 i]
  · exact add_pos_of_pos_of_nonneg (mul_pos (sub_pos.mpr hlt) (p.2.1 i))
      (mul_nonneg hs0 (q.2.1 i).le)

lemma convexValidProbVec_sum {K : ℕ} (p q : ValidProbVec K) (s : ℝ) :
    ∑ i : Fin K, ((1 - s) * p.1 i + s * q.1 i) = 1 := by
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, p.2.2, q.2.2]
  ring

/-- Convex combination `(1 - s) p + s q` in `ValidProbVec K` for `s ∈ [0, 1]`. -/
def convexValidProbVec {K : ℕ} (p q : ValidProbVec K) {s : ℝ}
    (hs0 : 0 ≤ s) (hs1 : s ≤ 1) : ValidProbVec K :=
  ⟨fun i ↦ (1 - s) * p.1 i + s * q.1 i,
    ⟨convexValidProbVec_pos p q hs0 hs1, convexValidProbVec_sum p q s⟩⟩

lemma validProbVec_lt_one {K : ℕ} (hK : 2 ≤ K) (p : ValidProbVec K) (i : Fin K) :
    p.1 i < 1 := by
  have hK_pos : 0 < K := lt_of_lt_of_le (by norm_num) hK
  have hex : ∃ j : Fin K, j ≠ i := by
    by_cases h0 : i = ⟨0, hK_pos⟩
    · refine ⟨⟨1, lt_of_lt_of_le (by norm_num) hK⟩, ?_⟩
      rw [h0]; simp [Fin.ext_iff]
    · exact ⟨⟨0, hK_pos⟩, Ne.symm h0⟩
  rcases hex with ⟨j, hji⟩
  have hsum : p.1 i + p.1 j ≤ ∑ k : Fin K, p.1 k := by
    have hle := Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.subset_univ ({i, j} : Finset (Fin K))) (fun k _ _ ↦ (p.2.1 k).le)
    rwa [Finset.sum_pair (Ne.symm hji)] at hle
  linarith [p.2.1 j, p.2.2]

variable {𝒜 : Type*} [MeasurableSpace 𝒜] (F : MoranIFSFamily 𝒜)

/-- Envelope `M(p) = sup_{θ ≥ 0} G_p(θ)` on `ValidProbVec F.K`. -/
noncomputable def singleSupG (p : ValidProbVec F.K) : ℝ :=
  supG (F.singleWeightModel p)

/-- Envelope `M'(p) = inf_{θ ≥ 0} G'_p(θ)` on `ValidProbVec F.K`. -/
noncomputable def singleInfGprime (p : ValidProbVec F.K) : ℝ :=
  infGprime (F.singleWeightModel p)

lemma singleSupG_def (p : ValidProbVec F.K) :
    singleSupG F p = supG (F.singleWeightModel p) := rfl

lemma singleInfGprime_def (p : ValidProbVec F.K) :
    singleInfGprime F p = infGprime (F.singleWeightModel p) := rfl

lemma hausdorffDimParam_le_singleSupG (p : ValidProbVec F.K) :
    hausdorffDimParam F ≤ singleSupG F p :=
  hausdorffDimParam_le_supG (F.singleWeightModel p)

lemma singleInfGprime_le_hausdorffDimParam (p : ValidProbVec F.K) :
    singleInfGprime F p ≤ hausdorffDimParam F :=
  infGprime_le_hausdorffDimParam (F.singleWeightModel p)

lemma singleInfGprime_pos (p : ValidProbVec F.K) : 0 < singleInfGprime F p :=
  infGprime_pos (F.singleWeightModel p)

lemma bddBelow_range_singleSupG : BddBelow (Set.range (singleSupG F)) :=
  ⟨hausdorffDimParam F, by rintro _ ⟨p, rfl⟩; exact hausdorffDimParam_le_singleSupG F p⟩

lemma bddAbove_range_singleInfGprime : BddAbove (Set.range (singleInfGprime F)) :=
  ⟨hausdorffDimParam F, by rintro _ ⟨p, rfl⟩; exact singleInfGprime_le_hausdorffDimParam F p⟩

lemma prod_dirac_eq_map {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) [SigmaFinite μ] (y : β) :
    μ.prod (Measure.dirac y) = μ.map (fun x ↦ (x, y)) := by
  refine Measure.prod_eq fun s t hs ht ↦ ?_
  have hm : Measurable (fun x : α ↦ (x, y)) := measurable_id.prodMk measurable_const
  rw [Measure.map_apply hm (hs.prod ht)]
  by_cases hy : y ∈ t
  · have hpre : (fun x : α ↦ (x, y)) ⁻¹' (s ×ˢ t) = s := by ext x; simp [hy]
    rw [hpre, Measure.dirac_apply_of_mem hy, mul_one]
  · have hpre : (fun x : α ↦ (x, y)) ⁻¹' (s ×ˢ t) = ∅ := by ext x; simp [hy]
    rw [hpre, measure_empty, Measure.dirac_apply' y ht, Set.indicator_of_notMem hy, mul_zero]

lemma singleWeightModel_P_eq_map (p : ValidProbVec F.K) :
    (F.singleWeightModel p).P = F.Q.map (fun u ↦ (u, ())) := by
  have hind : (F.singleWeightModel p).P = F.Q.prod (Measure.dirac ()) :=
    (F.singleWeightModel p).isIndependent_def (Measure.dirac ()) |>.mp
      (F.singleWeightModel_isIndependent p)
  rw [hind]
  exact prod_dirac_eq_map F.Q ()

lemma integral_P_singleWeightModel (p : ValidProbVec F.K) {f : 𝒜 × Unit → ℝ}
    (hf : Measurable f) :
    ∫ r, f r ∂(F.singleWeightModel p).P = ∫ u, f (u, ()) ∂F.Q := by
  rw [singleWeightModel_P_eq_map F p]
  exact integral_map (measurable_id.prodMk measurable_const).aemeasurable hf.aestronglyMeasurable

lemma Hfunc_singleWeightModel_eq (p : ValidProbVec F.K)
    {χ : 𝒜 × Unit → Fin (F.singleWeightModel p).K} (hχ : Measurable χ) :
    Hfunc (F.singleWeightModel p) χ =
      (∫ u, Real.log (p.1 (χ (u, ()))) ∂F.Q) /
        (∫ u, Real.log (F.ratio u (χ (u, ()))) ∂F.Q) := by
  have hm_num : Measurable (fun r ↦ Real.log ((F.singleWeightModel p).weight r.2 (χ r))) :=
    Real.measurable_log.comp (measurable_weight_comp (F.singleWeightModel p) hχ)
  have hm_den : Measurable (fun r ↦
      Real.log ((F.singleWeightModel p).toMoranIFSFamily.ratio r.1 (χ r))) :=
    Real.measurable_log.comp (measurable_ratio_comp (F.singleWeightModel p) hχ)
  rw [Hfunc_def, integral_P_singleWeightModel F p hm_num,
    integral_P_singleWeightModel F p hm_den]
  rfl

end ValidProbVecAPI

/-! ### Equicontractive independent case (Section 5 intro) -/

section EquicontractiveIndependent

variable {𝒜 : Type*} [MeasurableSpace 𝒜] (F : MoranIFSFamily 𝒜)

/-- When `F` is `F.Q`-almost surely equicontractive, the single valid probability vector
`equiValidProbVec F.K F.two_le_K hq0 hqK` simultaneously achieves
`singleSupG = log q / ∫ log a₀` and `singleInfGprime = log (1 - (K - 1) q) / ∫ log a₀`. -/
theorem singleSupG_and_singleInfGprime_equicontractive
    (heq : ∀ᵐ u ∂F.Q, ∀ i j : Fin F.K, F.ratio u i = F.ratio u j)
    {q : ℝ} (hq0 : 0 < q) (hqK : q ≤ 1 / (F.K : ℝ)) :
    let p := equiValidProbVec F.K F.two_le_K hq0 hqK
    let L := ∫ u, Real.log (F.ratio u ⟨0, F.K_pos⟩) ∂F.Q
    singleSupG F p = Real.log q / L ∧
      singleInfGprime F p = Real.log (1 - ((F.K : ℝ) - 1) * q) / L := by
  intro p L
  let i₀ : Fin F.K := ⟨0, F.K_pos⟩
  let i_last : Fin F.K := ⟨F.K - 1, Nat.sub_lt F.K_pos zero_lt_one⟩
  have hi0_ne : i₀ ≠ i_last := by
    intro h
    have hv : (0 : ℕ) = F.K - 1 := congrArg Fin.val h
    have hK := F.two_le_K
    omega
  have hp_i0 : p.1 i₀ = q := by
    dsimp only [p, equiValidProbVec]
    exact ite_eq_right hi0_ne
  have hp_last : p.1 i_last = 1 - ((F.K : ℝ) - 1) * q := by
    dsimp only [p, equiValidProbVec]; simp [i_last]
  have hq_le_last : q ≤ 1 - ((F.K : ℝ) - 1) * q := by
    have hKq : q * (F.K : ℝ) ≤ 1 := by rwa [le_div_iff₀ (Nat.cast_pos.mpr F.K_pos)] at hqK
    linarith
  have hp_bounds : ∀ j : Fin F.K, q ≤ p.1 j ∧ p.1 j ≤ 1 - ((F.K : ℝ) - 1) * q := fun j ↦ by
    dsimp only [p, equiValidProbVec]
    split_ifs
    · exact ⟨hq_le_last, le_rfl⟩
    · exact ⟨le_rfl, hq_le_last⟩
  constructor
  · -- `singleSupG`
    have hG : ∀ θ : ℝ, Gfunc (F.singleWeightModel p) θ = Real.log q / L := fun θ ↦ by
      let m := maxIndex (F.singleWeightModel p) θ
      rw [← Hfunc_maxIndex, Hfunc_singleWeightModel_eq F p
        (measurable_maxIndex (F.singleWeightModel p) θ)]
      have hae_m : ∀ᵐ u ∂F.Q, m (u, ()) = i₀ := by
        filter_upwards [heq] with u hu
        have hspec := maxIndex_spec (F.singleWeightModel p) θ (fun j ↦ p.2.1 j) (p := (u, ()))
        have hmax_i0 : ∀ j : Fin (F.singleWeightModel p).K,
            F.ratio u j ^ θ / p.1 j ≤ F.ratio u i₀ ^ θ / p.1 i₀ := fun j ↦ by
          rw [hu j i₀, hp_i0]
          exact div_le_div_of_nonneg_left (Real.rpow_pos_of_pos (F.ratio_pos u i₀) θ).le
            hq0 (hp_bounds j).1
        exact Fin.ext (Nat.eq_zero_of_le_zero (hspec.2 i₀ hmax_i0))
      have hnum : (fun u ↦ Real.log (p.1 (m (u, ())))) =ᵐ[F.Q] fun _ ↦ Real.log q := by
        filter_upwards [hae_m] with u hu; rw [hu, hp_i0]
      have hden : (fun u ↦ Real.log (F.ratio u (m (u, ())))) =ᵐ[F.Q]
          fun u ↦ Real.log (F.ratio u i₀) := by
        filter_upwards [hae_m] with u hu; rw [hu]
      rw [integral_congr_ae hnum, integral_const, probReal_univ, one_smul, integral_congr_ae hden]
    rw [singleSupG_def, supG_def]
    have himg : Gfunc (F.singleWeightModel p) '' Ici 0 = {Real.log q / L} := by
      ext y; simp only [mem_image, mem_Ici, mem_singleton_iff]
      exact ⟨by rintro ⟨θ, _, rfl⟩; exact hG θ, fun hy ↦ ⟨0, le_rfl, hy ▸ hG 0⟩⟩
    rw [himg, csSup_singleton]
  · -- `singleInfGprime`
    have hGp : ∀ θ : ℝ,
        GprimeFunc (F.singleWeightModel p) θ =
          Real.log (1 - ((F.K : ℝ) - 1) * q) / L := fun θ ↦ by
      let m' := minIndex (F.singleWeightModel p) θ
      rw [← Hfunc_minIndex, Hfunc_singleWeightModel_eq F p
        (measurable_minIndex (F.singleWeightModel p) θ)]
      have hae_w : ∀ᵐ u ∂F.Q, p.1 (m' (u, ())) = 1 - ((F.K : ℝ) - 1) * q := by
        filter_upwards [heq] with u hu
        have hspec := minIndex_spec (F.singleWeightModel p) θ (fun j ↦ p.2.1 j) (p := (u, ()))
        have hle_last : F.ratio u (m' (u, ())) ^ θ / p.1 (m' (u, ())) ≤
            F.ratio u i_last ^ θ / p.1 i_last := hspec.1 i_last
        let j_m' : Fin F.K := m' (u, ())
        change F.ratio u j_m' ^ θ / p.1 j_m' ≤ F.ratio u i_last ^ θ / p.1 i_last at hle_last
        rw [hu j_m' i_last, hp_last] at hle_last
        have hr_pos := Real.rpow_pos_of_pos (F.ratio_pos u i_last) θ
        have hge : 1 - ((F.K : ℝ) - 1) * q ≤ p.1 j_m' := by
          rw [div_le_div_iff₀ (p.2.1 j_m') (lt_of_lt_of_le hq0 hq_le_last)] at hle_last
          exact le_of_mul_le_mul_left hle_last hr_pos
        exact le_antisymm (hp_bounds j_m').2 hge
      have hnum : (fun u ↦ Real.log (p.1 (m' (u, ())))) =ᵐ[F.Q]
          fun _ ↦ Real.log (1 - ((F.K : ℝ) - 1) * q) := by
        filter_upwards [hae_w] with u hu; rw [hu]
      have hden : (fun u ↦ Real.log (F.ratio u (m' (u, ())))) =ᵐ[F.Q]
          fun u ↦ Real.log (F.ratio u i₀) := by
        filter_upwards [heq] with u hu; rw [hu (m' (u, ())) i₀]
      rw [integral_congr_ae hnum, integral_const, probReal_univ, one_smul, integral_congr_ae hden]
    rw [singleInfGprime_def, infGprime_def]
    have himg : GprimeFunc (F.singleWeightModel p) '' Ici 0 =
        {Real.log (1 - ((F.K : ℝ) - 1) * q) / L} := by
      ext y; simp only [mem_image, mem_Ici, mem_singleton_iff]
      exact ⟨by rintro ⟨θ, _, rfl⟩; exact hGp θ, fun hy ↦ ⟨0, le_rfl, hy ▸ hGp 0⟩⟩
    rw [himg, csInf_singleton]

/-- In the `F.Q`-a.e. equicontractive case, every `d ≥ hausdorffDimParam F` is attained by a
single valid probability vector. -/
theorem exists_equicontractive_singleSupG_eq
    (heq : ∀ᵐ u ∂F.Q, ∀ i j : Fin F.K, F.ratio u i = F.ratio u j)
    {d : ℝ} (hd : hausdorffDimParam F ≤ d) :
    ∃ p : ValidProbVec F.K, singleSupG F p = d := by
  let i₀ : Fin F.K := ⟨0, F.K_pos⟩
  let L : ℝ := ∫ u, Real.log (F.ratio u i₀) ∂F.Q
  have hm : Measurable (fun u ↦ Real.log (F.ratio u i₀)) :=
    Real.measurable_log.comp (by simpa only [MoranIFSFamily.ratio_def] using F.measurable_ratio i₀)
  have hint : Integrable (fun u ↦ Real.log (F.ratio u i₀)) F.Q :=
    Integrable.of_bound hm.aestronglyMeasurable |Real.log F.A|
      (Eventually.of_forall fun u ↦ by rw [Real.norm_eq_abs]; exact (F.abs_log_ratio_bounds u i₀).2)
  have hL_neg : L < 0 := by
    calc L ≤ ∫ _u, Real.log F.B ∂F.Q :=
          integral_mono hint (integrable_const _) fun u ↦ F.log_ratio_le_log_B u i₀
      _ = Real.log F.B := by simp
      _ < 0 := F.log_B_neg
  have hD_eq := hausdorffDimParam_equicontractive F heq
  let q : ℝ := Real.exp (d * L)
  have hq0 : 0 < q := Real.exp_pos _
  have hqK : q ≤ 1 / (F.K : ℝ) := by
    have hK_pos : (0 : ℝ) < (F.K : ℝ) := Nat.cast_pos.mpr F.K_pos
    have hdL : d * L ≤ Real.log (1 / (F.K : ℝ)) := by
      rw [one_div, Real.log_inv]
      have hDL : hausdorffDimParam F * L = -Real.log (F.K : ℝ) := by
        rw [hD_eq]; exact div_mul_cancel₀ _ hL_neg.ne
      nlinarith
    calc q = Real.exp (d * L) := rfl
      _ ≤ Real.exp (Real.log (1 / (F.K : ℝ))) := Real.exp_le_exp.mpr hdL
      _ = 1 / (F.K : ℝ) := Real.exp_log (div_pos zero_lt_one hK_pos)
  refine ⟨equiValidProbVec F.K F.two_le_K hq0 hqK, ?_⟩
  rw [(singleSupG_and_singleInfGprime_equicontractive F heq hq0 hqK).1]
  dsimp only [q, L]
  rw [Real.log_exp, mul_div_cancel_right₀ d hL_neg.ne]

/-- In the `F.Q`-a.e. equicontractive case, every `d' ∈ (0, hausdorffDimParam F]` is attained as
`singleInfGprime F p` by a single valid probability vector. -/
theorem exists_equicontractive_singleInfGprime_eq
    (heq : ∀ᵐ u ∂F.Q, ∀ i j : Fin F.K, F.ratio u i = F.ratio u j)
    {d' : ℝ} (hd0 : 0 < d') (hdD : d' ≤ hausdorffDimParam F) :
    ∃ p : ValidProbVec F.K, singleInfGprime F p = d' := by
  let i₀ : Fin F.K := ⟨0, F.K_pos⟩
  let L : ℝ := ∫ u, Real.log (F.ratio u i₀) ∂F.Q
  have hm : Measurable (fun u ↦ Real.log (F.ratio u i₀)) :=
    Real.measurable_log.comp (by simpa only [MoranIFSFamily.ratio_def] using F.measurable_ratio i₀)
  have hint : Integrable (fun u ↦ Real.log (F.ratio u i₀)) F.Q :=
    Integrable.of_bound hm.aestronglyMeasurable |Real.log F.A|
      (Eventually.of_forall fun u ↦ by rw [Real.norm_eq_abs]; exact (F.abs_log_ratio_bounds u i₀).2)
  have hL_neg : L < 0 := by
    calc L ≤ ∫ _u, Real.log F.B ∂F.Q :=
          integral_mono hint (integrable_const _) fun u ↦ F.log_ratio_le_log_B u i₀
      _ = Real.log F.B := by simp
      _ < 0 := F.log_B_neg
  have hD_eq := hausdorffDimParam_equicontractive F heq
  have hK1 : (0 : ℝ) < (F.K : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (F.K : ℝ) := by exact_mod_cast F.two_le_K
    linarith
  let q : ℝ := (1 - Real.exp (d' * L)) / ((F.K : ℝ) - 1)
  have hexp_lt : Real.exp (d' * L) < 1 := Real.exp_lt_one_iff.mpr (mul_neg_of_pos_of_neg hd0 hL_neg)
  have hq0 : 0 < q := div_pos (sub_pos.mpr hexp_lt) hK1
  have hqK : q ≤ 1 / (F.K : ℝ) := by
    have hK_pos : (0 : ℝ) < (F.K : ℝ) := Nat.cast_pos.mpr F.K_pos
    have hdL : Real.log (1 / (F.K : ℝ)) ≤ d' * L := by
      rw [one_div, Real.log_inv]
      have hDL : hausdorffDimParam F * L = -Real.log (F.K : ℝ) := by
        rw [hD_eq]; exact div_mul_cancel₀ _ hL_neg.ne
      nlinarith
    have hexp_ge : 1 / (F.K : ℝ) ≤ Real.exp (d' * L) := by
      calc 1 / (F.K : ℝ) = Real.exp (Real.log (1 / (F.K : ℝ))) :=
            (Real.exp_log (div_pos zero_lt_one hK_pos)).symm
        _ ≤ Real.exp (d' * L) := Real.exp_le_exp.mpr hdL
    dsimp only [q]
    rw [div_le_div_iff₀ hK1 hK_pos]
    have h1 : 1 ≤ (F.K : ℝ) * Real.exp (d' * L) := by
      have := (div_le_iff₀ hK_pos).mp hexp_ge; linarith
    nlinarith
  refine ⟨equiValidProbVec F.K F.two_le_K hq0 hqK, ?_⟩
  rw [(singleSupG_and_singleInfGprime_equicontractive F heq hq0 hqK).2]
  have hcancel : 1 - ((F.K : ℝ) - 1) * q = Real.exp (d' * L) := by
    dsimp only [q]; rw [mul_div_cancel₀ _ hK1.ne']; ring
  rw [hcancel, Real.log_exp, mul_div_cancel_right₀ d' hL_neg.ne]

end EquicontractiveIndependent

/-! ### Dimension gap under independent probabilities -/

section GapCondition

/-- Any measure `R` witnessing `M.IsIndependent R` is automatically an `SFinite` probability
measure. -/
lemma RandomMoranModel.IsIndependent.sFinite {𝒜 𝒲 : Type*}
    [MeasurableSpace 𝒜] [MeasurableSpace 𝒲]
    {M : RandomMoranModel 𝒜 𝒲} {R : Measure 𝒲} (h : M.IsIndependent R) :
    SFinite R := by
  rw [M.isIndependent_def] at h
  by_contra hnot
  have hzero : M.Q.prod R = 0 := Measure.prod_eq_zero_of_not_sfinite hnot
  have h1 : M.P Set.univ = 1 := measure_univ
  rw [h, hzero, FunLike.coe_zero, Pi.zero_apply] at h1
  exact zero_ne_one h1

/-- Any measure `R` witnessing `M.IsIndependent R` is a probability measure. -/
lemma RandomMoranModel.IsIndependent.isProbabilityMeasure {𝒜 𝒲 : Type*}
    [MeasurableSpace 𝒜] [MeasurableSpace 𝒲]
    {M : RandomMoranModel 𝒜 𝒲} {R : Measure 𝒲} (h : M.IsIndependent R) :
    IsProbabilityMeasure R := by
  have : SFinite R := h.sFinite
  rw [M.isIndependent_def] at h
  constructor
  have h1 : M.P (Set.univ ×ˢ Set.univ) = 1 := by simp
  rw [h, Measure.prod_prod, measure_univ, one_mul] at h1
  exact h1

/-- Almost surely under `R`, all probability weights of an independent model are strictly
positive. -/
lemma RandomMoranModel.IsIndependent.ae_forall_weight_pos {𝒜 𝒲 : Type*}
    [MeasurableSpace 𝒜] [MeasurableSpace 𝒲]
    {M : RandomMoranModel 𝒜 𝒲} {R : Measure 𝒲} (h : M.IsIndependent R) :
    ∀ᵐ v ∂R, ∀ j : Fin M.K, 0 < M.weight v j := by
  have : SFinite R := h.sFinite
  let S : Set 𝒲 := { v | ∀ j : Fin M.K, 0 < M.weight v j }
  have hP_ae := M.ae_forall_weight_pos
  have hP0 : M.P (Set.univ ×ˢ Sᶜ) = 0 := by
    have hsub : Set.univ ×ˢ Sᶜ ⊆ { p : 𝒜 × 𝒲 | ∀ j : Fin M.K, 0 < M.weight p.2 j }ᶜ := by
      rintro ⟨u, v⟩ ⟨_, hv⟩; exact hv
    exact measure_mono_null hsub (ae_iff.mp hP_ae)
  rw [(M.isIndependent_def R).mp h, Measure.prod_prod, measure_univ, one_mul] at hP0
  exact ae_iff.mpr hP0

variable {𝒜 : Type*} [MeasurableSpace 𝒜] (F : MoranIFSFamily 𝒜)

lemma sum_naturalWeight (u : 𝒜) :
    ∑ j : Fin F.K, naturalWeight F u j = 1 := by
  simp only [naturalWeight_def, ← Finset.sum_div]
  exact div_self (sum_rpow_ratio_pos F u _).ne'

lemma naturalWeight_le_one (u : 𝒜) (i : Fin F.K) :
    naturalWeight F u i ≤ 1 := by
  calc naturalWeight F u i
      ≤ ∑ j : Fin F.K, naturalWeight F u j :=
        Finset.single_le_sum (fun j _ ↦ (naturalWeight_pos F u j).le) (Finset.mem_univ i)
    _ = 1 := sum_naturalWeight F u

private lemma maxIndex_log_gap_of_lt {𝒲 : Type*} [MeasurableSpace 𝒲]
    (M : RandomMoranModel 𝒜 𝒲) {u : 𝒜} {v : 𝒲}
    (hp : ∀ j : Fin M.K, 0 < M.weight v j) {j : Fin M.K} {η : ℝ} (hη : 0 < η)
    (hlt : M.weight v j + η < naturalWeight M.toMoranIFSFamily u j) :
    let D := hausdorffDimParam M.toMoranIFSFamily
    Real.log (1 + η) ≤
      Real.log (naturalWeight M.toMoranIFSFamily u (maxIndex M D (u, v))) -
        Yfunc M D (u, v) := by
  intro D
  let m := maxIndex M D (u, v)
  have hS_pos := sum_rpow_ratio_pos M.toMoranIFSFamily u D
  have hspec := (maxIndex_spec M D (p := (u, v)) hp).1 j
  have hw_le1 : M.weight v j ≤ 1 := M.weight_le_one v j
  have hprod_lt : M.weight v j * (1 + η) < naturalWeight M.toMoranIFSFamily u j := by
    nlinarith
  have h1η_pos : 0 < 1 + η := by linarith
  have hdiv1 : (1 + η) * (∑ l : Fin M.K, M.toMoranIFSFamily.ratio u l ^ D) <
      M.toMoranIFSFamily.ratio u j ^ D / M.weight v j := by
    rw [naturalWeight_def, lt_div_iff₀ hS_pos] at hprod_lt
    rw [lt_div_iff₀ (hp j)]
    linarith
  have hdiv2 : (1 + η) * (∑ l : Fin M.K, M.toMoranIFSFamily.ratio u l ^ D) <
      M.toMoranIFSFamily.ratio u m ^ D / M.weight v m := lt_of_lt_of_le hdiv1 hspec
  have hwm_le : M.weight v m * (1 + η) ≤ naturalWeight M.toMoranIFSFamily u m := by
    rw [naturalWeight_def, le_div_iff₀ hS_pos]
    have := (lt_div_iff₀ (hp m)).mp hdiv2
    linarith
  have hlog := Real.log_le_log (mul_pos (hp m) h1η_pos) hwm_le
  rw [Real.log_mul (hp m).ne' h1η_pos.ne'] at hlog
  change Real.log (1 + η) ≤
    Real.log (naturalWeight M.toMoranIFSFamily u m) - Real.log (M.weight v m)
  linarith

private lemma minIndex_log_gap_of_gt {𝒲 : Type*} [MeasurableSpace 𝒲]
    (M : RandomMoranModel 𝒜 𝒲) {u : 𝒜} {v : 𝒲}
    (hp : ∀ j : Fin M.K, 0 < M.weight v j) {j : Fin M.K} {η : ℝ} (hη : 0 < η)
    (hgt : naturalWeight M.toMoranIFSFamily u j + η < M.weight v j) :
    let D := hausdorffDimParam M.toMoranIFSFamily
    Real.log (1 + η) ≤
      YprimeFunc M D (u, v) -
        Real.log (naturalWeight M.toMoranIFSFamily u (minIndex M D (u, v))) := by
  intro D
  let m' := minIndex M D (u, v)
  have hS_pos := sum_rpow_ratio_pos M.toMoranIFSFamily u D
  have hspec := (minIndex_spec M D (p := (u, v)) hp).1 j
  have hwn_pos := naturalWeight_pos M.toMoranIFSFamily u j
  have hwn_le1 := naturalWeight_le_one M.toMoranIFSFamily u j
  have h1η_pos : 0 < 1 + η := by linarith
  have hprod_lt : naturalWeight M.toMoranIFSFamily u j * (1 + η) < M.weight v j := by
    nlinarith
  have hdiv1 : M.toMoranIFSFamily.ratio u j ^ D / M.weight v j <
      (∑ l : Fin M.K, M.toMoranIFSFamily.ratio u l ^ D) / (1 + η) := by
    rw [naturalWeight_def, div_mul_eq_mul_div, div_lt_iff₀ hS_pos] at hprod_lt
    rw [div_lt_div_iff₀ (hp j) h1η_pos]
    linarith
  have hdiv2 : M.toMoranIFSFamily.ratio u m' ^ D / M.weight v m' <
      (∑ l : Fin M.K, M.toMoranIFSFamily.ratio u l ^ D) / (1 + η) :=
    lt_of_le_of_lt hspec hdiv1
  have hwm_ge : naturalWeight M.toMoranIFSFamily u m' * (1 + η) ≤ M.weight v m' := by
    rw [naturalWeight_def, div_mul_eq_mul_div, div_le_iff₀ hS_pos]
    have := (div_lt_div_iff₀ (hp m') h1η_pos).mp hdiv2
    linarith
  have hlog := Real.log_le_log
    (mul_pos (naturalWeight_pos M.toMoranIFSFamily u m') h1η_pos) hwm_ge
  rw [Real.log_mul (naturalWeight_pos M.toMoranIFSFamily u m').ne' h1η_pos.ne'] at hlog
  change Real.log (1 + η) ≤
    Real.log (M.weight v m') - Real.log (naturalWeight M.toMoranIFSFamily u m')
  linarith

/-- General dimension gap theorem for independent probabilities
(`\label{thm:general_gap_condition}`):
if two measurable sets `Υ₁, Υ₂ ⊆ 𝒜` of positive `F.Q`-probability satisfy
`sSup (naturalWeight F · i '' Υ₁) < sInf (naturalWeight F · i '' Υ₂)` for some index `i`, then
there exist `δ₁, δ₂ > 0` depending only on `F, Υ₁, Υ₂, i` such that for every independent random
Moran model `M` extending `F`, `Gfunc M D - D > δ₁`, `D - GprimeFunc M D > δ₂`,
`supG M > D + δ₁`, and `infGprime M < D - δ₂`. -/
theorem exists_gap_of_naturalWeight_sep {Υ₁ Υ₂ : Set 𝒜}
    (hΥ₁_meas : MeasurableSet Υ₁) (hΥ₂_meas : MeasurableSet Υ₂)
    (hΥ₁_pos : 0 < F.Q Υ₁) (hΥ₂_pos : 0 < F.Q Υ₂) {i : Fin F.K}
    (hsep : sSup ((fun u ↦ naturalWeight F u i) '' Υ₁) <
      sInf ((fun u ↦ naturalWeight F u i) '' Υ₂)) :
    ∃ δ₁ > 0, ∃ δ₂ > 0,
      ∀ {𝒲 : Type*} [MeasurableSpace 𝒲] (R : Measure 𝒲) (M : RandomMoranModel 𝒜 𝒲),
        M.toMoranIFSFamily = F → M.IsIndependent R →
          δ₁ < Gfunc M (hausdorffDimParam F) - hausdorffDimParam F ∧
          δ₂ < hausdorffDimParam F - GprimeFunc M (hausdorffDimParam F) ∧
          hausdorffDimParam F + δ₁ < supG M ∧
          infGprime M < hausdorffDimParam F - δ₂ := by
  let w_i : 𝒜 → ℝ := fun u ↦ naturalWeight F u i
  have hΥ₁_ne : Υ₁.Nonempty := nonempty_iff_ne_empty.mpr fun h0 ↦ by simp [h0] at hΥ₁_pos
  have hΥ₂_ne : Υ₂.Nonempty := nonempty_iff_ne_empty.mpr fun h0 ↦ by simp [h0] at hΥ₂_pos
  have hbdd_up : BddAbove (w_i '' Υ₁) :=
    ⟨1, by rintro _ ⟨u, _, rfl⟩; exact naturalWeight_le_one F u i⟩
  have hbdd_low : BddBelow (w_i '' Υ₂) :=
    ⟨0, by rintro _ ⟨u, _, rfl⟩; exact (naturalWeight_pos F u i).le⟩
  let η₁ : ℝ := sSup (w_i '' Υ₁)
  let η₂ : ℝ := sInf (w_i '' Υ₂)
  let t : ℝ := (η₁ + η₂) / 2
  let ε : ℝ := (η₂ - η₁) / 4
  have hε_pos : 0 < ε := by dsimp only [ε]; linarith
  have hK1 : (0 : ℝ) < (F.K : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (F.K : ℝ) := by exact_mod_cast F.two_le_K
    linarith
  let ε' : ℝ := ε / ((F.K : ℝ) - 1)
  have hε'_pos : 0 < ε' := div_pos hε_pos hK1
  have hu₁_bound : ∀ u₁ ∈ Υ₁, w_i u₁ + ε < t := fun u₁ hu₁ ↦ by
    have hle : w_i u₁ ≤ η₁ := le_csSup hbdd_up ⟨u₁, hu₁, rfl⟩
    dsimp only [t, ε]; linarith
  have hu₂_bound : ∀ u₂ ∈ Υ₂, t < w_i u₂ - ε := fun u₂ hu₂ ↦ by
    have hge : η₂ ≤ w_i u₂ := csInf_le hbdd_low ⟨u₂, hu₂, rfl⟩
    dsimp only [t, ε]; linarith
  have hQ₁_pos : 0 < F.Q.real Υ₁ := ENNReal.toReal_pos hΥ₁_pos.ne' (measure_ne_top F.Q Υ₁)
  have hQ₂_pos : 0 < F.Q.real Υ₂ := ENNReal.toReal_pos hΥ₂_pos.ne' (measure_ne_top F.Q Υ₂)
  have hlogA_pos : 0 < -Real.log F.A := neg_pos.mpr F.log_A_neg
  let c₁ : ℝ := min (F.Q.real Υ₂ * Real.log (1 + ε)) (F.Q.real Υ₁ * Real.log (1 + ε'))
  let c₂ : ℝ := min (F.Q.real Υ₁ * Real.log (1 + ε)) (F.Q.real Υ₂ * Real.log (1 + ε'))
  have hc₁_pos : 0 < c₁ := lt_min (mul_pos hQ₂_pos (Real.log_pos (by linarith)))
    (mul_pos hQ₁_pos (Real.log_pos (by linarith)))
  have hc₂_pos : 0 < c₂ := lt_min (mul_pos hQ₁_pos (Real.log_pos (by linarith)))
    (mul_pos hQ₂_pos (Real.log_pos (by linarith)))
  let δ₁ : ℝ := c₁ / (2 * (-Real.log F.A))
  let δ₂ : ℝ := c₂ / (2 * (-Real.log F.A))
  refine ⟨δ₁, div_pos hc₁_pos (mul_pos zero_lt_two hlogA_pos),
    δ₂, div_pos hc₂_pos (mul_pos zero_lt_two hlogA_pos), ?_⟩
  intro 𝒲 _ R M hMF hInd
  -- Reduce to `M.toMoranIFSFamily = F` without dependent `rw` on `M`
  have hR_prob : IsProbabilityMeasure R := hInd.isProbabilityMeasure
  have hR_sfin : SFinite R := hInd.sFinite
  let iM : Fin M.K := Fin.cast (congrArg MoranIFSFamily.K hMF.symm) i
  have hiM_nat : ∀ u : 𝒜, naturalWeight M.toMoranIFSFamily u iM = w_i u := fun u ↦ by
    cases hMF; rfl
  have hDM : hausdorffDimParam M.toMoranIFSFamily = hausdorffDimParam F :=
    congrArg hausdorffDimParam hMF
  have hAM : M.A = F.A := congrArg MoranIFSFamily.A hMF
  have hKM : M.K = F.K := congrArg MoranIFSFamily.K hMF
  have hQM : M.Q = F.Q := congrArg MoranIFSFamily.Q hMF
  let D := hausdorffDimParam M.toMoranIFSFamily
  let W_le : Set 𝒲 := { v | M.weight v iM ≤ t }
  let W_gt : Set 𝒲 := W_leᶜ
  have hW_le_meas : MeasurableSet W_le :=
    measurableSet_le (M.measurable_weight iM) measurable_const
  have hW_gt_meas : MeasurableSet W_gt := hW_le_meas.compl
  have hR_sum : R.real W_le + R.real W_gt = 1 := by
    rw [← measureReal_union (disjoint_compl_right) hW_gt_meas, union_compl_self, probReal_univ]
  have hP_prod_le : ∀ (U : Set 𝒜), MeasurableSet U →
      M.P.real (U ×ˢ W_le) = F.Q.real U * R.real W_le := fun U _ ↦ by
    rw [measureReal_def, (M.isIndependent_def R).mp hInd, Measure.prod_prod, hQM,
      ENNReal.toReal_mul, ← measureReal_def, ← measureReal_def]
  have hP_prod_gt : ∀ (U : Set 𝒜), MeasurableSet U →
      M.P.real (U ×ˢ W_gt) = F.Q.real U * R.real W_gt := fun U _ ↦ by
    rw [measureReal_def, (M.isIndependent_def R).mp hInd, Measure.prod_prod, hQM,
      ENNReal.toReal_mul, ← measureReal_def, ← measureReal_def]
  have hdisj_rect : Disjoint (Υ₂ ×ˢ W_le) (Υ₁ ×ˢ W_gt) :=
    Set.disjoint_left.mpr fun ⟨_, _⟩ h1 h2 ↦ h2.2 h1.2
  have hdisj_rect' : Disjoint (Υ₁ ×ˢ W_gt) (Υ₂ ×ˢ W_le) := hdisj_rect.symm
  -- Upper gap `Gfunc M D - D > δ₁`
  have hupper_gap : δ₁ < Gfunc M D - D := by
    let f : 𝒜 × 𝒲 → ℝ := fun p ↦
      Real.log (naturalWeight M.toMoranIFSFamily p.1 (maxIndex M D p)) - Yfunc M D p
    have hf_int : Integrable f M.P :=
      (integrable_log_naturalWeight_comp M (measurable_maxIndex M D)).sub (integrable_Yfunc M D)
    have hf_nonneg : ∀ᵐ p ∂M.P, 0 ≤ f p := by
      filter_upwards [M.ae_forall_weight_pos] with p hp
      exact sub_nonneg.mpr (Real.log_le_log (hp _) (weight_maxIndex_le_naturalWeight M hp))
    have hf_ge_ind : (fun p ↦
        (Υ₂ ×ˢ W_le).indicator (fun _ ↦ Real.log (1 + ε)) p +
          (Υ₁ ×ˢ W_gt).indicator (fun _ ↦ Real.log (1 + ε')) p) ≤ᵐ[M.P] f := by
      filter_upwards [M.ae_forall_weight_pos, hf_nonneg] with ⟨u, v⟩ hp hnn
      by_cases h2 : (u, v) ∈ Υ₂ ×ˢ W_le
      · rw [Set.indicator_of_mem h2,
          Set.indicator_of_notMem (Set.disjoint_left.mp hdisj_rect h2), add_zero]
        have hlt : M.weight v iM + ε < naturalWeight M.toMoranIFSFamily u iM := by
          have hv_le : M.weight v iM ≤ t := h2.2
          rw [hiM_nat]; linarith [hu₂_bound u h2.1]
        exact maxIndex_log_gap_of_lt M hp hε_pos hlt
      · rw [Set.indicator_of_notMem h2, zero_add]
        by_cases h1 : (u, v) ∈ Υ₁ ×ˢ W_gt
        · rw [Set.indicator_of_mem h1]
          have hgt : naturalWeight M.toMoranIFSFamily u iM + ε < M.weight v iM := by
            have hv_gt : t < M.weight v iM := not_le.mp h1.2
            rw [hiM_nat]; linarith [hu₁_bound u h1.1]
          have hex_j : ∃ j : Fin M.K,
              M.weight v j + ε' < naturalWeight M.toMoranIFSFamily u j := by
            classical
            by_contra hall; push Not at hall
            have hsum_ge : ∑ j ∈ Finset.univ.erase iM,
                (naturalWeight M.toMoranIFSFamily u j - ε') ≤
                ∑ j ∈ Finset.univ.erase iM, M.weight v j :=
              Finset.sum_le_sum fun j _ ↦ by linarith [hall j]
            have hcard : ((Finset.univ.erase iM).card : ℝ) * ε' = ε := by
              rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
                Fintype.card_fin, hKM,
                Nat.cast_sub (le_trans (by norm_num : 1 ≤ 2) F.two_le_K), Nat.cast_one]
              exact mul_div_cancel₀ ε hK1.ne'
            rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, hcard] at hsum_ge
            have hs1 := M.sum_weight_eq_one v
            have hs2 := sum_naturalWeight M.toMoranIFSFamily u
            rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ iM)] at hs1 hs2
            linarith
          rcases hex_j with ⟨j, hj⟩
          exact maxIndex_log_gap_of_lt M hp hε'_pos hj
        · rw [Set.indicator_of_notMem h1]; exact hnn
    have hint_ind1 : Integrable
        ((Υ₂ ×ˢ W_le).indicator (fun _ ↦ Real.log (1 + ε))) M.P :=
      (integrable_const (Real.log (1 + ε))).indicator (hΥ₂_meas.prod hW_le_meas)
    have hint_ind2 : Integrable
        ((Υ₁ ×ˢ W_gt).indicator (fun _ ↦ Real.log (1 + ε'))) M.P :=
      (integrable_const (Real.log (1 + ε'))).indicator (hΥ₁_meas.prod hW_gt_meas)
    have hint_ge := integral_mono_ae (hint_ind1.add hint_ind2) hf_int hf_ge_ind
    change ∫ p, ((Υ₂ ×ˢ W_le).indicator (fun _ ↦ Real.log (1 + ε)) p +
        (Υ₁ ×ˢ W_gt).indicator (fun _ ↦ Real.log (1 + ε')) p) ∂M.P ≤ ∫ p, f p ∂M.P at hint_ge
    rw [integral_add hint_ind1 hint_ind2,
      integral_indicator_const _ (hΥ₂_meas.prod hW_le_meas),
      integral_indicator_const _ (hΥ₁_meas.prod hW_gt_meas),
      smul_eq_mul, smul_eq_mul, hP_prod_le Υ₂ hΥ₂_meas, hP_prod_gt Υ₁ hΥ₁_meas] at hint_ge
    have hc₁_le : c₁ ≤ ∫ p, f p ∂M.P := by
      have h1 : c₁ ≤ F.Q.real Υ₂ * Real.log (1 + ε) := min_le_left _ _
      have h2 : c₁ ≤ F.Q.real Υ₁ * Real.log (1 + ε') := min_le_right _ _
      have hw1 : 0 ≤ R.real W_le := measureReal_nonneg
      have hw2 : 0 ≤ R.real W_gt := measureReal_nonneg
      calc c₁ = c₁ * (R.real W_le + R.real W_gt) := by rw [hR_sum, mul_one]
        _ = c₁ * R.real W_le + c₁ * R.real W_gt := mul_add _ _ _
        _ ≤ (F.Q.real Υ₂ * Real.log (1 + ε)) * R.real W_le +
              (F.Q.real Υ₁ * Real.log (1 + ε')) * R.real W_gt :=
            add_le_add (mul_le_mul_of_nonneg_right h1 hw1) (mul_le_mul_of_nonneg_right h2 hw2)
        _ = (F.Q.real Υ₂ * R.real W_le) * Real.log (1 + ε) +
              (F.Q.real Υ₁ * R.real W_gt) * Real.log (1 + ε') := by ring
        _ ≤ ∫ p, f p ∂M.P := hint_ge
    have hZ_neg := integral_Zfunc_neg M D
    have hZ_lo := (integral_log_ratio_comp_bounds M (measurable_maxIndex M D)).1
    rw [hAM] at hZ_lo
    have hgap_eq : Gfunc M D - D = (∫ p, f p ∂M.P) / (-∫ p, Zfunc M D p ∂M.P) := by
      have h := Gfunc_sub_hausdorffDimParam_eq M
      dsimp only at h
      have hneg_num : (∫ p, (Yfunc M D p -
          Real.log (naturalWeight M.toMoranIFSFamily p.1 (maxIndex M D p))) ∂M.P) =
          -∫ p, f p ∂M.P := by
        rw [← integral_neg]; congr 1; ext p; simp [f]
      rw [h, hneg_num, neg_div, div_neg]
    have hge_2δ : c₁ / (-Real.log F.A) ≤ Gfunc M D - D := by
      rw [hgap_eq]
      exact div_le_div₀ (hc₁_pos.le.trans hc₁_le) hc₁_le
        (neg_pos.mpr hZ_neg) (neg_le_neg hZ_lo)
    have hlt_2 : δ₁ < c₁ / (-Real.log F.A) := by
      dsimp only [δ₁]
      exact div_lt_div_of_pos_left hc₁_pos hlogA_pos (by linarith)
    exact lt_of_lt_of_le hlt_2 hge_2δ
  -- Lower gap `D - GprimeFunc M D > δ₂`
  have hlower_gap : δ₂ < D - GprimeFunc M D := by
    let g : 𝒜 × 𝒲 → ℝ := fun p ↦
      YprimeFunc M D p - Real.log (naturalWeight M.toMoranIFSFamily p.1 (minIndex M D p))
    have hg_int : Integrable g M.P :=
      (integrable_YprimeFunc M D).sub
        (integrable_log_naturalWeight_comp M (measurable_minIndex M D))
    have hg_nonneg : ∀ᵐ p ∂M.P, 0 ≤ g p := by
      filter_upwards [M.ae_forall_weight_pos] with p hp
      exact sub_nonneg.mpr (Real.log_le_log (naturalWeight_pos M.toMoranIFSFamily p.1 _)
        (naturalWeight_le_weight_minIndex M hp))
    have hg_ge_ind : (fun p ↦
        (Υ₁ ×ˢ W_gt).indicator (fun _ ↦ Real.log (1 + ε)) p +
          (Υ₂ ×ˢ W_le).indicator (fun _ ↦ Real.log (1 + ε')) p) ≤ᵐ[M.P] g := by
      filter_upwards [M.ae_forall_weight_pos, hg_nonneg] with ⟨u, v⟩ hp hnn
      by_cases h1 : (u, v) ∈ Υ₁ ×ˢ W_gt
      · rw [Set.indicator_of_mem h1,
          Set.indicator_of_notMem (Set.disjoint_left.mp hdisj_rect' h1), add_zero]
        have hgt : naturalWeight M.toMoranIFSFamily u iM + ε < M.weight v iM := by
          have hv_gt : t < M.weight v iM := not_le.mp h1.2
          rw [hiM_nat]; linarith [hu₁_bound u h1.1]
        exact minIndex_log_gap_of_gt M hp hε_pos hgt
      · rw [Set.indicator_of_notMem h1, zero_add]
        by_cases h2 : (u, v) ∈ Υ₂ ×ˢ W_le
        · rw [Set.indicator_of_mem h2]
          have hlt : M.weight v iM + ε < naturalWeight M.toMoranIFSFamily u iM := by
            have hv_le : M.weight v iM ≤ t := h2.2
            rw [hiM_nat]; linarith [hu₂_bound u h2.1]
          have hex_j : ∃ j : Fin M.K,
              naturalWeight M.toMoranIFSFamily u j + ε' < M.weight v j := by
            classical
            by_contra hall; push Not at hall
            have hsum_le : ∑ j ∈ Finset.univ.erase iM, M.weight v j ≤
                ∑ j ∈ Finset.univ.erase iM, (naturalWeight M.toMoranIFSFamily u j + ε') :=
              Finset.sum_le_sum fun j _ ↦ hall j
            have hcard : ((Finset.univ.erase iM).card : ℝ) * ε' = ε := by
              rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
                Fintype.card_fin, hKM,
                Nat.cast_sub (le_trans (by norm_num : 1 ≤ 2) F.two_le_K), Nat.cast_one]
              exact mul_div_cancel₀ ε hK1.ne'
            rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, hcard] at hsum_le
            have hs1 := M.sum_weight_eq_one v
            have hs2 := sum_naturalWeight M.toMoranIFSFamily u
            rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ iM)] at hs1 hs2
            linarith
          rcases hex_j with ⟨j, hj⟩
          exact minIndex_log_gap_of_gt M hp hε'_pos hj
        · rw [Set.indicator_of_notMem h2]; exact hnn
    have hint_ind1 : Integrable
        ((Υ₁ ×ˢ W_gt).indicator (fun _ ↦ Real.log (1 + ε))) M.P :=
      (integrable_const (Real.log (1 + ε))).indicator (hΥ₁_meas.prod hW_gt_meas)
    have hint_ind2 : Integrable
        ((Υ₂ ×ˢ W_le).indicator (fun _ ↦ Real.log (1 + ε'))) M.P :=
      (integrable_const (Real.log (1 + ε'))).indicator (hΥ₂_meas.prod hW_le_meas)
    have hint_ge := integral_mono_ae (hint_ind1.add hint_ind2) hg_int hg_ge_ind
    change ∫ p, ((Υ₁ ×ˢ W_gt).indicator (fun _ ↦ Real.log (1 + ε)) p +
        (Υ₂ ×ˢ W_le).indicator (fun _ ↦ Real.log (1 + ε')) p) ∂M.P ≤ ∫ p, g p ∂M.P at hint_ge
    rw [integral_add hint_ind1 hint_ind2,
      integral_indicator_const _ (hΥ₁_meas.prod hW_gt_meas),
      integral_indicator_const _ (hΥ₂_meas.prod hW_le_meas),
      smul_eq_mul, smul_eq_mul, hP_prod_gt Υ₁ hΥ₁_meas, hP_prod_le Υ₂ hΥ₂_meas] at hint_ge
    have hc₂_le : c₂ ≤ ∫ p, g p ∂M.P := by
      have h1 : c₂ ≤ F.Q.real Υ₁ * Real.log (1 + ε) := min_le_left _ _
      have h2 : c₂ ≤ F.Q.real Υ₂ * Real.log (1 + ε') := min_le_right _ _
      have hw1 : 0 ≤ R.real W_gt := measureReal_nonneg
      have hw2 : 0 ≤ R.real W_le := measureReal_nonneg
      calc c₂ = c₂ * (R.real W_gt + R.real W_le) := by rw [add_comm, hR_sum, mul_one]
        _ = c₂ * R.real W_gt + c₂ * R.real W_le := mul_add _ _ _
        _ ≤ (F.Q.real Υ₁ * Real.log (1 + ε)) * R.real W_gt +
              (F.Q.real Υ₂ * Real.log (1 + ε')) * R.real W_le :=
            add_le_add (mul_le_mul_of_nonneg_right h1 hw1) (mul_le_mul_of_nonneg_right h2 hw2)
        _ = (F.Q.real Υ₁ * R.real W_gt) * Real.log (1 + ε) +
              (F.Q.real Υ₂ * R.real W_le) * Real.log (1 + ε') := by ring
        _ ≤ ∫ p, g p ∂M.P := hint_ge
    have hZ_neg := integral_ZprimeFunc_neg M D
    have hZ_lo := (integral_log_ratio_comp_bounds M (measurable_minIndex M D)).1
    rw [hAM] at hZ_lo
    have hgap_eq : D - GprimeFunc M D = (∫ p, g p ∂M.P) / (-∫ p, ZprimeFunc M D p ∂M.P) := by
      have h := GprimeFunc_sub_hausdorffDimParam_eq M
      change GprimeFunc M D - D = (∫ p, g p ∂M.P) / (∫ p, ZprimeFunc M D p ∂M.P) at h
      rw [show D - GprimeFunc M D = -(GprimeFunc M D - D) by ring, h, ← div_neg]
    have hge_2δ : c₂ / (-Real.log F.A) ≤ D - GprimeFunc M D := by
      rw [hgap_eq]
      exact div_le_div₀ (hc₂_pos.le.trans hc₂_le) hc₂_le
        (neg_pos.mpr hZ_neg) (neg_le_neg hZ_lo)
    have hlt_2 : δ₂ < c₂ / (-Real.log F.A) := by
      dsimp only [δ₂]
      exact div_lt_div_of_pos_left hc₂_pos hlogA_pos (by linarith)
    exact lt_of_lt_of_le hlt_2 hge_2δ
  -- Combine all four conclusions
  rw [← hDM]
  have hsup := Gfunc_le_supG M (hausdorffDimParam_nonneg M.toMoranIFSFamily)
  have hinf := infGprime_le_GprimeFunc M (hausdorffDimParam_nonneg M.toMoranIFSFamily)
  exact ⟨hupper_gap, hlower_gap, by linarith, by linarith⟩

/-- Finite-alphabet dimension gap (`\label{cor:gap_finite}`(1)): when `𝒜` is finite with positive
singleton probabilities `0 < F.Q {u}`, any pair `j, j' : 𝒜` and index `i` with
`naturalWeight F j i ≠ naturalWeight F j' i` forces a uniform positive gap away from `D` over all
independent probability models. -/
theorem exists_gap_finite_of_naturalWeight_ne [MeasurableSingletonClass 𝒜]
    (hQ : ∀ u : 𝒜, 0 < F.Q {u})
    (hne : ∃ (i : Fin F.K) (j j' : 𝒜), naturalWeight F j i ≠ naturalWeight F j' i) :
    ∃ δ₁ > 0, ∃ δ₂ > 0,
      ∀ {𝒲 : Type*} [MeasurableSpace 𝒲] (R : Measure 𝒲) (M : RandomMoranModel 𝒜 𝒲),
        M.toMoranIFSFamily = F → M.IsIndependent R →
          δ₁ < Gfunc M (hausdorffDimParam F) - hausdorffDimParam F ∧
          δ₂ < hausdorffDimParam F - GprimeFunc M (hausdorffDimParam F) ∧
          hausdorffDimParam F + δ₁ < supG M ∧
          infGprime M < hausdorffDimParam F - δ₂ := by
  rcases hne with ⟨i, j, j', hij⟩
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · refine exists_gap_of_naturalWeight_sep F (measurableSet_singleton j)
      (measurableSet_singleton j') (hQ j) (hQ j') (i := i) ?_
    simpa using hlt
  · refine exists_gap_of_naturalWeight_sep F (measurableSet_singleton j')
      (measurableSet_singleton j) (hQ j') (hQ j) (i := i) ?_
    simpa using hgt

/-- Attainment of `D` when `naturalWeight F u i` is independent of `u : 𝒜`
(`\label{cor:gap_finite}`(2) and subsequent remark): there exists a single valid probability vector
`p : ValidProbVec F.K` such that for `M = F.singleWeightModel p`, `supG M = D`, `infGprime M = D`,
and `Gfunc M θ = D ∧ GprimeFunc M θ = D` for all `θ : ℝ`. -/
theorem exists_singleWeight_eq_hausdorffDimParam_of_naturalWeight_const
    (hconst : ∀ (i : Fin F.K) (j j' : 𝒜), naturalWeight F j i = naturalWeight F j' i) :
    ∃ p : ValidProbVec F.K,
      let M := F.singleWeightModel p
      let D := hausdorffDimParam F
      Gfunc M D = D ∧ GprimeFunc M D = D ∧ supG M = D ∧ infGprime M = D ∧
        ∀ θ : ℝ, Gfunc M θ = D ∧ GprimeFunc M θ = D := by
  have hne_A : Nonempty 𝒜 := nonempty_of_isProbabilityMeasure F.Q
  let u₀ : 𝒜 := Classical.choice hne_A
  let p : ValidProbVec F.K :=
    ⟨fun i ↦ naturalWeight F u₀ i,
      ⟨fun i ↦ naturalWeight_pos F u₀ i, sum_naturalWeight F u₀⟩⟩
  refine ⟨p, ?_⟩
  let M := F.singleWeightModel p
  let D := hausdorffDimParam F
  have hGD : Gfunc M D = D := by
    have hiff := Gfunc_hausdorffDimParam_eq_iff M
    change Gfunc M D = D ↔ _ at hiff
    rw [hiff]
    refine Eventually.of_forall fun q ↦ ?_
    let j_max : Fin F.K := maxIndex M D q
    change naturalWeight F u₀ j_max = naturalWeight F q.1 j_max
    rw [hconst j_max u₀ q.1]
  have hGpD : GprimeFunc M D = D := by
    have hiff := GprimeFunc_hausdorffDimParam_eq_iff M
    change GprimeFunc M D = D ↔ _ at hiff
    rw [hiff]
    refine Eventually.of_forall fun q ↦ ?_
    let j_min : Fin F.K := minIndex M D q
    change naturalWeight F u₀ j_min = naturalWeight F q.1 j_min
    rw [hconst j_min u₀ q.1]
  have hsup : supG M = D := ((Gfunc_eq_self_iff M (hausdorffDimParam_nonneg F)).mp hGD).symm
  have hinf : infGprime M = D :=
    ((GprimeFunc_eq_self_iff M (hausdorffDimParam_nonneg F)).mp hGpD).symm
  refine ⟨hGD, hGpD, hsup, hinf, fun θ ↦ ?_⟩
  have hGθ_le : Gfunc M θ ≤ D := by
    rw [← Hfunc_maxIndex, ← hsup]
    exact Hfunc_le_supG M (measurable_maxIndex M θ)
  have hD_le_Gθ : D ≤ Gfunc M θ := by
    rw [← Hfunc_maxIndex, ← hinf]
    exact infGprime_le_Hfunc M (measurable_maxIndex M θ)
  have hGpθ_le : GprimeFunc M θ ≤ D := by
    rw [← Hfunc_minIndex, ← hsup]
    exact Hfunc_le_supG M (measurable_minIndex M θ)
  have hD_le_Gpθ : D ≤ GprimeFunc M θ := by
    rw [← Hfunc_minIndex, ← hinf]
    exact infGprime_le_Hfunc M (measurable_minIndex M θ)
  exact ⟨le_antisymm hGθ_le hD_le_Gθ, le_antisymm hGpθ_le hD_le_Gpθ⟩

end GapCondition

end Papers.arxiv_2604_09899
