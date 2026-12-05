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

public import Papers.arxiv_2604_09899.IndependentGap

import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Sequences

/-!
# Attaining the Full Interval of Independent Measure Dimensions

This file formalizes Section 5.2 of Hare and Mendivil (`arXiv:2604.09899v1`), proving continuity
of `singleSupG F` and `singleInfGprime F` on `ValidProbVec F.K`, reduction of arbitrary
independent probability weight distributions `R` to single valid probability vectors, divergence and
vanishing near the boundary of the simplex, attainment of the minimal upper dimension `d` and
maximal lower dimension `d'`, and full attainment of `[d, ∞)` and `(0, d']`.

## Main declarations

- `continuous_singleSupG`, `continuous_singleInfGprime`: continuity of
  `M(p)` and `M'(p)` on `ValidProbVec F.K`.
- `iInf_singleSupG_le_supG_of_isIndependent`,
  `infGprime_le_iSup_singleInfGprime_of_isIndependent`,
  `sInf_independent_supG_eq_iInf_singleSupG`,
  `sSup_independent_infGprime_eq_iSup_singleInfGprime`: reduction of independent random
  weight distributions to single valid probability vectors.
- `exists_eps_singleSupG_gt`, `exists_eps_singleInfGprime_lt`,
  `exists_eps_singleSupG_gt_and_singleInfGprime_lt`: divergence to `+∞` and `0` near
  the boundary of the probability simplex.
- `exists_singleSupG_eq_iInf`, `exists_singleInfGprime_eq_iSup`,
  `exists_singleSupG_eq_of_ge`, `exists_singleInfGprime_eq_of_mem_Ioc`:
  attainment of the minimal upper dimension `d`, maximal lower dimension `d'`, and the full
  intervals `[d, ∞)` and `(0, d']` by single valid probability vectors.

## Source correspondence

Formalizes Section 5.2 (`\label{prop:single_continuous}`, `\label{prop:approachzeroandinfinity}`,
`\label{prop:min_single}`, `\label{prop:max_single}`, `\label{thm:singlefull}`) of
`RangeLargeDimFunc_arxiv.tex` (`arXiv:2604.09899v1`).
-/

@[expose] public section

open scoped BigOperators ENNReal NNReal Topology
open Filter MeasureTheory Metric Set

namespace Papers.arxiv_2604_09899

/-! ### Continuity, variational reduction, boundary behavior, and full interval attainment -/

section SingleWeightRange

variable {𝒜 : Type*} [MeasurableSpace 𝒜] (F : MoranIFSFamily 𝒜)

private lemma abs_Hfunc_singleWeightModel_sub_le (p q : ValidProbVec F.K) {ε : ℝ}
    (hε : 0 ≤ ε) (hlog : ∀ j : Fin F.K, |Real.log (p.1 j) - Real.log (q.1 j)| ≤ ε)
    {χ₀ : 𝒜 → Fin F.K} (hχ₀ : Measurable χ₀) :
    |Hfunc (F.singleWeightModel p) (fun r ↦ χ₀ r.1) -
      Hfunc (F.singleWeightModel q) (fun r ↦ χ₀ r.1)| ≤ ε / (-Real.log F.B) := by
  have hm_r : Measurable (fun u ↦ F.ratio u (χ₀ u)) := by
    have heq : (fun u ↦ F.ratio u (χ₀ u)) =
        fun u ↦ ∑ i : Fin F.K, Set.indicator (χ₀ ⁻¹' {i}) (fun v ↦ F.ratio v i) u := by
      ext u
      have hcongr : ∑ i : Fin F.K, Set.indicator (χ₀ ⁻¹' {i}) (fun v ↦ F.ratio v i) u =
          ∑ i : Fin F.K, if χ₀ u = i then F.ratio u i else 0 := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        by_cases hx : χ₀ u = i
        · rw [ite_eq_left hx, Set.indicator_of_mem (by simpa using hx)]
        · rw [ite_eq_right hx, Set.indicator_of_notMem (by simpa using hx)]
      rw [hcongr, Finset.sum_ite_eq]; simp
    rw [heq]
    have hm_i : ∀ i : Fin F.K, Measurable (fun u ↦ F.ratio u i) := fun i ↦ by
      simpa only [MoranIFSFamily.ratio_def] using F.measurable_ratio i
    exact Finset.measurable_sum Finset.univ fun i _ ↦
      (hm_i i).indicator (hχ₀ (measurableSet_singleton i))
  have hint_r : Integrable (fun u ↦ Real.log (F.ratio u (χ₀ u))) F.Q :=
    Integrable.of_bound (Real.measurable_log.comp hm_r).aestronglyMeasurable |Real.log F.A|
      (Eventually.of_forall fun u ↦ by
        rw [Real.norm_eq_abs]; exact (F.abs_log_ratio_bounds u (χ₀ u)).2)
  have hden_le : ∫ u, Real.log (F.ratio u (χ₀ u)) ∂F.Q ≤ Real.log F.B := by
    calc ∫ u, Real.log (F.ratio u (χ₀ u)) ∂F.Q
        ≤ ∫ _u, Real.log F.B ∂F.Q :=
          integral_mono hint_r (integrable_const _) fun u ↦ F.log_ratio_le_log_B u (χ₀ u)
      _ = Real.log F.B := by simp
  have hden_neg : ∫ u, Real.log (F.ratio u (χ₀ u)) ∂F.Q < 0 :=
    lt_of_le_of_lt hden_le F.log_B_neg
  have hm_log : ∀ r : ValidProbVec F.K, Measurable (fun u ↦ Real.log (r.1 (χ₀ u))) := fun r ↦
    (measurable_of_countable (fun i : Fin F.K ↦ Real.log (r.1 i))).comp hχ₀
  have hint_p : Integrable (fun u ↦ Real.log (p.1 (χ₀ u))) F.Q :=
    Integrable.of_bound (hm_log p).aestronglyMeasurable
      (∑ i : Fin F.K, |Real.log (p.1 i)|)
      (Eventually.of_forall fun u ↦ by
        rw [Real.norm_eq_abs]
        exact Finset.single_le_sum (f := fun i : Fin F.K ↦ |Real.log (p.1 i)|)
          (fun i _ ↦ abs_nonneg _) (Finset.mem_univ (χ₀ u)))
  have hint_q : Integrable (fun u ↦ Real.log (q.1 (χ₀ u))) F.Q :=
    Integrable.of_bound (hm_log q).aestronglyMeasurable
      (∑ i : Fin F.K, |Real.log (q.1 i)|)
      (Eventually.of_forall fun u ↦ by
        rw [Real.norm_eq_abs]
        exact Finset.single_le_sum (f := fun i : Fin F.K ↦ |Real.log (q.1 i)|)
          (fun i _ ↦ abs_nonneg _) (Finset.mem_univ (χ₀ u)))
  let χ_p : 𝒜 × Unit → Fin (F.singleWeightModel p).K := fun r ↦ χ₀ r.1
  let χ_q : 𝒜 × Unit → Fin (F.singleWeightModel q).K := fun r ↦ χ₀ r.1
  have hHp := Hfunc_singleWeightModel_eq F p (χ := χ_p) (hχ₀.comp measurable_fst)
  have hHq := Hfunc_singleWeightModel_eq F q (χ := χ_q) (hχ₀.comp measurable_fst)
  change |Hfunc (F.singleWeightModel p) χ_p - Hfunc (F.singleWeightModel q) χ_q| ≤
    ε / (-Real.log F.B)
  rw [hHp, hHq, ← sub_div, ← integral_sub hint_p hint_q, abs_div, abs_of_neg hden_neg]
  have hnum_abs : |∫ u, (Real.log (p.1 (χ₀ u)) - Real.log (q.1 (χ₀ u))) ∂F.Q| ≤ ε := by
    calc |∫ u, (Real.log (p.1 (χ₀ u)) - Real.log (q.1 (χ₀ u))) ∂F.Q|
        ≤ ∫ u, |Real.log (p.1 (χ₀ u)) - Real.log (q.1 (χ₀ u))| ∂F.Q :=
          abs_integral_le_integral_abs
      _ ≤ ∫ _u, ε ∂F.Q :=
          integral_mono (hint_p.sub hint_q).abs (integrable_const _) fun u ↦ hlog (χ₀ u)
      _ = ε := by simp
  exact div_le_div₀ hε hnum_abs (neg_pos.mpr F.log_B_neg) (neg_le_neg hden_le)

private lemma exists_delta_log_close (q : ValidProbVec F.K) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ p : ValidProbVec F.K, dist p q < δ →
      ∀ j : Fin F.K, |Real.log (p.1 j) - Real.log (q.1 j)| ≤ ε := by
  have hcont : ∀ j : Fin F.K,
      ∃ δ > 0, ∀ x : ℝ, dist x (q.1 j) < δ → |Real.log x - Real.log (q.1 j)| < ε := fun j ↦ by
    have hc : ContinuousAt Real.log (q.1 j) := Real.continuousAt_log (q.2.1 j).ne'
    simpa [Real.dist_eq] using Metric.continuousAt_iff.mp hc ε hε
  choose δf hδf_pos hδf_lt using hcont
  have hne : (Finset.univ : Finset (Fin F.K)).Nonempty := ⟨⟨0, F.K_pos⟩, Finset.mem_univ _⟩
  let δ : ℝ := Finset.univ.inf' hne δf
  have hδ_pos : 0 < δ := (Finset.lt_inf'_iff hne).mpr fun j _ ↦ hδf_pos j
  refine ⟨δ, hδ_pos, fun p hp j ↦ ?_⟩
  have hp_pi : dist p.1 q.1 < δ := hp
  have hj_lt : dist (p.1 j) (q.1 j) < δf j :=
    lt_of_lt_of_le ((dist_pi_lt_iff hδ_pos).mp hp_pi j) (Finset.inf'_le δf (Finset.mem_univ j))
  exact (hδf_lt j (p.1 j) hj_lt).le

/-- Continuity of `p ↦ singleSupG F p` on `ValidProbVec F.K` (`\label{prop:single_continuous}`). -/
theorem continuous_singleSupG : Continuous (singleSupG F) := by
  rw [continuous_iff_continuousAt]; intro q
  rw [Metric.continuousAt_iff]; intro ε_tar hε_tar
  have hB_pos : 0 < -Real.log F.B := neg_pos.mpr F.log_B_neg
  let ε : ℝ := ε_tar * (-Real.log F.B) / 2
  have hε_pos : 0 < ε := div_pos (mul_pos hε_tar hB_pos) zero_lt_two
  rcases exists_delta_log_close F q hε_pos with ⟨δ, hδ_pos, hδ⟩
  refine ⟨δ, hδ_pos, fun p hp ↦ ?_⟩
  have hlog := hδ p hp
  have hbound : ∀ r₁ r₂ : ValidProbVec F.K,
      (∀ j, |Real.log (r₁.1 j) - Real.log (r₂.1 j)| ≤ ε) →
      singleSupG F r₁ ≤ singleSupG F r₂ + ε / (-Real.log F.B) := by
    intro r₁ r₂ hlr
    rw [singleSupG_def, ← supH_eq_supG (F.singleWeightModel r₁)]
    refine csSup_le ⟨Hfunc (F.singleWeightModel r₁) (maxIndex (F.singleWeightModel r₁) 0),
        maxIndex (F.singleWeightModel r₁) 0, measurable_maxIndex _ 0, rfl⟩ ?_
    rintro _ ⟨χ, hχ, rfl⟩
    let χ₀ : 𝒜 → Fin F.K := fun u ↦ χ (u, ())
    have hχ₀ : Measurable χ₀ := hχ.comp (measurable_id.prodMk measurable_const)
    have hχ_eq : χ = fun r : 𝒜 × Unit ↦ χ₀ r.1 := by ext ⟨u, ⟨⟩⟩; rfl
    rw [hχ_eq]
    have hdiff := abs_Hfunc_singleWeightModel_sub_le F r₁ r₂ hε_pos.le hlr hχ₀
    have hle_sup : Hfunc (F.singleWeightModel r₂) (fun r ↦ χ₀ r.1) ≤ singleSupG F r₂ :=
      Hfunc_le_supG (F.singleWeightModel r₂) (hχ₀.comp measurable_fst)
    linarith [(abs_le.mp hdiff).2]
  have h1 := hbound p q hlog
  have h2 := hbound q p (fun j ↦ by rw [abs_sub_comm]; exact hlog j)
  rw [Real.dist_eq, abs_lt]
  have heps_div : ε / (-Real.log F.B) = ε_tar / 2 := by
    dsimp only [ε]
    calc ε_tar * (-Real.log F.B) / 2 / (-Real.log F.B)
        = (ε_tar / 2) * ((-Real.log F.B) / (-Real.log F.B)) := by ring
      _ = ε_tar / 2 := by rw [div_self hB_pos.ne', mul_one]
  rw [heps_div] at h1 h2
  constructor <;> linarith

/-- Continuity of `p ↦ singleInfGprime F p` on `ValidProbVec F.K`
(`\label{prop:single_continuous}`). -/
theorem continuous_singleInfGprime : Continuous (singleInfGprime F) := by
  rw [continuous_iff_continuousAt]; intro q
  rw [Metric.continuousAt_iff]; intro ε_tar hε_tar
  have hB_pos : 0 < -Real.log F.B := neg_pos.mpr F.log_B_neg
  let ε : ℝ := ε_tar * (-Real.log F.B) / 2
  have hε_pos : 0 < ε := div_pos (mul_pos hε_tar hB_pos) zero_lt_two
  rcases exists_delta_log_close F q hε_pos with ⟨δ, hδ_pos, hδ⟩
  refine ⟨δ, hδ_pos, fun p hp ↦ ?_⟩
  have hlog := hδ p hp
  have hbound : ∀ r₁ r₂ : ValidProbVec F.K,
      (∀ j, |Real.log (r₁.1 j) - Real.log (r₂.1 j)| ≤ ε) →
      singleInfGprime F r₂ - ε / (-Real.log F.B) ≤ singleInfGprime F r₁ := by
    intro r₁ r₂ hlr
    change singleInfGprime F r₂ - ε / (-Real.log F.B) ≤ infGprime (F.singleWeightModel r₁)
    rw [← infH_eq_infGprime (F.singleWeightModel r₁)]
    refine le_csInf ⟨Hfunc (F.singleWeightModel r₁) (minIndex (F.singleWeightModel r₁) 0),
        minIndex (F.singleWeightModel r₁) 0, measurable_minIndex _ 0, rfl⟩ ?_
    rintro _ ⟨χ, hχ, rfl⟩
    let χ₀ : 𝒜 → Fin F.K := fun u ↦ χ (u, ())
    have hχ₀ : Measurable χ₀ := hχ.comp (measurable_id.prodMk measurable_const)
    have hχ_eq : χ = fun r : 𝒜 × Unit ↦ χ₀ r.1 := by ext ⟨u, ⟨⟩⟩; rfl
    rw [hχ_eq]
    have hdiff := abs_Hfunc_singleWeightModel_sub_le F r₁ r₂ hε_pos.le hlr hχ₀
    have hge_inf : singleInfGprime F r₂ ≤ Hfunc (F.singleWeightModel r₂) (fun r ↦ χ₀ r.1) := by
      change infGprime (F.singleWeightModel r₂) ≤ _
      exact infGprime_le_Hfunc (F.singleWeightModel r₂) (hχ₀.comp measurable_fst)
    linarith [(abs_le.mp hdiff).1]
  have h1 := hbound p q hlog
  have h2 := hbound q p (fun j ↦ by rw [abs_sub_comm]; exact hlog j)
  rw [Real.dist_eq, abs_lt]
  have heps_div : ε / (-Real.log F.B) = ε_tar / 2 := by
    dsimp only [ε]
    calc ε_tar * (-Real.log F.B) / 2 / (-Real.log F.B)
        = (ε_tar / 2) * ((-Real.log F.B) / (-Real.log F.B)) := by ring
      _ = ε_tar / 2 := by rw [div_self hB_pos.ne', mul_one]
  rw [heps_div] at h1 h2
  constructor <;> linarith

/-- Any independent random Moran model extending `F` has `supG M` bounded below by the infimum
over single valid probability vectors. -/
theorem iInf_singleSupG_le_supG_of_isIndependent {𝒲 : Type*} [MeasurableSpace 𝒲]
    {R : Measure 𝒲} {M : RandomMoranModel 𝒜 𝒲}
    (hMF : M.toMoranIFSFamily = F) (hInd : M.IsIndependent R) :
    (⨅ p : ValidProbVec F.K, singleSupG F p) ≤ supG M := by
  have : SFinite R := hInd.sFinite
  have : IsProbabilityMeasure R := hInd.isProbabilityMeasure
  let d : ℝ := ⨅ p : ValidProbVec F.K, singleSupG F p
  by_contra hlt; push Not at hlt
  rcases exists_between hlt with ⟨ψ, hψ_gt, hψ_lt⟩
  have hψ0 : 0 ≤ ψ := (supG_pos M).le.trans hψ_gt.le
  have hGM_lt : Gfunc M ψ < ψ := (Gfunc_lt_self_iff_supG_lt M hψ0).mpr hψ_gt
  have hZM_neg := integral_Zfunc_neg M ψ
  have hdiff_pos : 0 < ∫ q, (Yfunc M ψ q - ψ * Zfunc M ψ q) ∂M.P := by
    rw [integral_sub (integrable_Yfunc M ψ) ((integrable_Zfunc M ψ).const_mul ψ),
      integral_const_mul]
    rw [Gfunc_def] at hGM_lt
    have hpos : 0 < -∫ p, Zfunc M ψ p ∂M.P := neg_pos.mpr hZM_neg
    have h1 : (-∫ p, Yfunc M ψ p ∂M.P) / (-∫ p, Zfunc M ψ p ∂M.P) < ψ := by
      rwa [neg_div_neg_eq]
    have h2 := (div_lt_iff₀ hpos).mp h1
    linarith
  -- Pointwise slice bound for `R`-a.e. `v`
  have hae_slice : ∀ᵐ v ∂R,
      ∫ u, (Yfunc M ψ (u, v) - ψ * Zfunc M ψ (u, v)) ∂M.Q ≤ 0 := by
    filter_upwards [hInd.ae_forall_weight_pos] with v hv
    let pv : ValidProbVec F.K :=
      ⟨fun i ↦ M.weight v (Fin.cast (congrArg MoranIFSFamily.K hMF.symm) i),
        ⟨fun i ↦ hv _, by
          have hs := M.sum_weight_eq_one v
          have hbij : ∑ i : Fin F.K,
              M.weight v (Fin.cast (congrArg MoranIFSFamily.K hMF.symm) i) =
              ∑ j : Fin M.K, M.weight v j := by
            cases hMF; rfl
          rw [hbij, hs]⟩⟩
    have hψ_le_pv : ψ ≤ singleSupG F pv :=
      hψ_lt.le.trans (ciInf_le (bddBelow_range_singleSupG F) pv)
    have hG_pv : ψ ≤ Gfunc (F.singleWeightModel pv) ψ :=
      (self_le_Gfunc_iff_le_supG (F.singleWeightModel pv) hψ0).mpr hψ_le_pv
    have hZ_pv_neg := integral_Zfunc_neg (F.singleWeightModel pv) ψ
    have hslice_pv : ∫ q, (Yfunc (F.singleWeightModel pv) ψ q -
        ψ * Zfunc (F.singleWeightModel pv) ψ q) ∂(F.singleWeightModel pv).P ≤ 0 := by
      rw [integral_sub (integrable_Yfunc _ ψ) ((integrable_Zfunc _ ψ).const_mul ψ),
        integral_const_mul]
      have hmul : ∫ p, Yfunc (F.singleWeightModel pv) ψ p ∂(F.singleWeightModel pv).P ≤
          ψ * ∫ p, Zfunc (F.singleWeightModel pv) ψ p ∂(F.singleWeightModel pv).P := by
        rw [Gfunc_def] at hG_pv
        have hpos : 0 < -∫ p, Zfunc (F.singleWeightModel pv) ψ p ∂(F.singleWeightModel pv).P :=
          neg_pos.mpr hZ_pv_neg
        have h1 : ψ ≤ (-∫ p, Yfunc (F.singleWeightModel pv) ψ p ∂(F.singleWeightModel pv).P) /
            (-∫ p, Zfunc (F.singleWeightModel pv) ψ p ∂(F.singleWeightModel pv).P) := by
          rwa [neg_div_neg_eq]
        have h2 := (le_div_iff₀ hpos).mp h1
        linarith
      linarith
    have hm_integrand : Measurable (fun q ↦
        Yfunc (F.singleWeightModel pv) ψ q - ψ * Zfunc (F.singleWeightModel pv) ψ q) :=
      (Real.measurable_log.comp (measurable_weight_comp _ (measurable_maxIndex _ ψ))).sub
        (measurable_const.mul
          (Real.measurable_log.comp (measurable_ratio_comp _ (measurable_maxIndex _ ψ))))
    rw [integral_P_singleWeightModel F pv hm_integrand] at hslice_pv
    have hcongr : ∀ u : 𝒜,
        Yfunc M ψ (u, v) - ψ * Zfunc M ψ (u, v) =
          Yfunc (F.singleWeightModel pv) ψ (u, ()) -
            ψ * Zfunc (F.singleWeightModel pv) ψ (u, ()) := fun u ↦ by
      cases hMF
      have hscore : ∀ j : Fin M.K,
          ennrealScore M ψ (u, v) j = ennrealScore (M.toMoranIFSFamily.singleWeightModel pv) ψ
            (u, ()) j := fun _ ↦ rfl
      have hm_eq : maxIndex M ψ (u, v) =
          maxIndex (M.toMoranIFSFamily.singleWeightModel pv) ψ (u, ()) := by
        apply le_antisymm
        · refine maxIndex_le_of_ennrealScore_ge M ψ (u, v) fun j ↦ ?_
          rw [hscore j, hscore (maxIndex (M.toMoranIFSFamily.singleWeightModel pv) ψ (u, ()))]
          exact maxIndex_ennrealScore_ge (M.toMoranIFSFamily.singleWeightModel pv) ψ (u, ()) j
        · refine maxIndex_le_of_ennrealScore_ge (M.toMoranIFSFamily.singleWeightModel pv) ψ (u, ())
              fun j ↦ ?_
          rw [← hscore j, ← hscore (maxIndex M ψ (u, v))]
          exact maxIndex_ennrealScore_ge M ψ (u, v) j
      simp only [Yfunc_def, Zfunc_def, hm_eq]; rfl
    have hQM : M.Q = F.Q := congrArg MoranIFSFamily.Q hMF
    rw [hQM, show (fun u ↦ Yfunc M ψ (u, v) - ψ * Zfunc M ψ (u, v)) =
        fun u ↦ Yfunc (F.singleWeightModel pv) ψ (u, ()) -
          ψ * Zfunc (F.singleWeightModel pv) ψ (u, ()) from funext hcongr]
    exact hslice_pv
  have hint_prod : Integrable (fun q ↦ Yfunc M ψ q - ψ * Zfunc M ψ q) (M.Q.prod R) := by
    rw [← (M.isIndependent_def R).mp hInd]
    exact (integrable_Yfunc M ψ).sub ((integrable_Zfunc M ψ).const_mul ψ)
  have hfub : ∫ q, (Yfunc M ψ q - ψ * Zfunc M ψ q) ∂M.P =
      ∫ v, (∫ u, (Yfunc M ψ (u, v) - ψ * Zfunc M ψ (u, v)) ∂M.Q) ∂R := by
    rw [(M.isIndependent_def R).mp hInd, integral_prod_symm _ hint_prod]
  have hle_zero : ∫ q, (Yfunc M ψ q - ψ * Zfunc M ψ q) ∂M.P ≤ 0 := by
    rw [hfub]
    exact integral_nonpos_of_ae hae_slice
  linarith

/-- Symmetric bound for `infGprime`: any independent random Moran model extending `F` satisfies
`infGprime M ≤ ⨆ p : ValidProbVec F.K, singleInfGprime F p`. -/
theorem infGprime_le_iSup_singleInfGprime_of_isIndependent {𝒲 : Type*} [MeasurableSpace 𝒲]
    {R : Measure 𝒲} {M : RandomMoranModel 𝒜 𝒲}
    (hMF : M.toMoranIFSFamily = F) (hInd : M.IsIndependent R) :
    infGprime M ≤ ⨆ p : ValidProbVec F.K, singleInfGprime F p := by
  have : SFinite R := hInd.sFinite
  have : IsProbabilityMeasure R := hInd.isProbabilityMeasure
  let d' : ℝ := ⨆ p : ValidProbVec F.K, singleInfGprime F p
  have hd'_pos : 0 < d' :=
    lt_of_lt_of_le (singleInfGprime_pos F (uniformValidProbVec F.K F.K_pos))
      (le_ciSup (bddAbove_range_singleInfGprime F) (uniformValidProbVec F.K F.K_pos))
  by_contra hgt; push Not at hgt
  rcases exists_between hgt with ⟨ψ, hψ_gt, hψ_lt⟩
  have hψ0 : 0 ≤ ψ := hd'_pos.le.trans hψ_gt.le
  have hGpM_gt : ψ < GprimeFunc M ψ :=
    (self_lt_GprimeFunc_iff_lt_infGprime M hψ0).mpr hψ_lt
  have hZM_neg := integral_ZprimeFunc_neg M ψ
  have hdiff_neg : ∫ q, (YprimeFunc M ψ q - ψ * ZprimeFunc M ψ q) ∂M.P < 0 := by
    rw [integral_sub (integrable_YprimeFunc M ψ) ((integrable_ZprimeFunc M ψ).const_mul ψ),
      integral_const_mul]
    rw [GprimeFunc_def] at hGpM_gt
    have hpos : 0 < -∫ p, ZprimeFunc M ψ p ∂M.P := neg_pos.mpr hZM_neg
    have h1 : ψ < (-∫ p, YprimeFunc M ψ p ∂M.P) / (-∫ p, ZprimeFunc M ψ p ∂M.P) := by
      rwa [neg_div_neg_eq]
    have h2 := (lt_div_iff₀ hpos).mp h1
    linarith
  have hae_slice : ∀ᵐ v ∂R,
      0 ≤ ∫ u, (YprimeFunc M ψ (u, v) - ψ * ZprimeFunc M ψ (u, v)) ∂M.Q := by
    filter_upwards [hInd.ae_forall_weight_pos] with v hv
    let pv : ValidProbVec F.K :=
      ⟨fun i ↦ M.weight v (Fin.cast (congrArg MoranIFSFamily.K hMF.symm) i),
        ⟨fun i ↦ hv _, by
          have hs := M.sum_weight_eq_one v
          have hbij : ∑ i : Fin F.K,
              M.weight v (Fin.cast (congrArg MoranIFSFamily.K hMF.symm) i) =
              ∑ j : Fin M.K, M.weight v j := by
            cases hMF; rfl
          rw [hbij, hs]⟩⟩
    have hpv_le_ψ : singleInfGprime F pv ≤ ψ :=
      (le_ciSup (bddAbove_range_singleInfGprime F) pv).trans hψ_gt.le
    have hGp_pv : GprimeFunc (F.singleWeightModel pv) ψ ≤ ψ :=
      (GprimeFunc_le_self_iff_infGprime_le (F.singleWeightModel pv) hψ0).mpr hpv_le_ψ
    have hZ_pv_neg := integral_ZprimeFunc_neg (F.singleWeightModel pv) ψ
    have hslice_pv : 0 ≤ ∫ q, (YprimeFunc (F.singleWeightModel pv) ψ q -
        ψ * ZprimeFunc (F.singleWeightModel pv) ψ q) ∂(F.singleWeightModel pv).P := by
      rw [integral_sub (integrable_YprimeFunc _ ψ) ((integrable_ZprimeFunc _ ψ).const_mul ψ),
        integral_const_mul]
      rw [GprimeFunc_def] at hGp_pv
      have hpos : 0 < -∫ p, ZprimeFunc (F.singleWeightModel pv) ψ p ∂(F.singleWeightModel pv).P :=
        neg_pos.mpr hZ_pv_neg
      have h1 : (-∫ p, YprimeFunc (F.singleWeightModel pv) ψ p ∂(F.singleWeightModel pv).P) /
          (-∫ p, ZprimeFunc (F.singleWeightModel pv) ψ p ∂(F.singleWeightModel pv).P) ≤ ψ := by
        rwa [neg_div_neg_eq]
      have h2 := (div_le_iff₀ hpos).mp h1
      linarith
    have hm_integrand : Measurable (fun q ↦
        YprimeFunc (F.singleWeightModel pv) ψ q - ψ * ZprimeFunc (F.singleWeightModel pv) ψ q) :=
      (Real.measurable_log.comp (measurable_weight_comp _ (measurable_minIndex _ ψ))).sub
        (measurable_const.mul
          (Real.measurable_log.comp (measurable_ratio_comp _ (measurable_minIndex _ ψ))))
    rw [integral_P_singleWeightModel F pv hm_integrand] at hslice_pv
    have hcongr : ∀ u : 𝒜,
        YprimeFunc M ψ (u, v) - ψ * ZprimeFunc M ψ (u, v) =
          YprimeFunc (F.singleWeightModel pv) ψ (u, ()) -
            ψ * ZprimeFunc (F.singleWeightModel pv) ψ (u, ()) := fun u ↦ by
      cases hMF
      have hscore : ∀ j : Fin M.K,
          ennrealScore M ψ (u, v) j = ennrealScore (M.toMoranIFSFamily.singleWeightModel pv) ψ
            (u, ()) j := fun _ ↦ rfl
      have hm_eq : minIndex M ψ (u, v) =
          minIndex (M.toMoranIFSFamily.singleWeightModel pv) ψ (u, ()) := by
        apply le_antisymm
        · refine minIndex_le_of_ennrealScore_le M ψ (u, v) fun j ↦ ?_
          rw [hscore j, hscore (minIndex (M.toMoranIFSFamily.singleWeightModel pv) ψ (u, ()))]
          exact minIndex_ennrealScore_le (M.toMoranIFSFamily.singleWeightModel pv) ψ (u, ()) j
        · refine minIndex_le_of_ennrealScore_le (M.toMoranIFSFamily.singleWeightModel pv) ψ (u, ())
              fun j ↦ ?_
          rw [← hscore j, ← hscore (minIndex M ψ (u, v))]
          exact minIndex_ennrealScore_le M ψ (u, v) j
      simp only [YprimeFunc_def, ZprimeFunc_def, hm_eq]; rfl
    have hQM : M.Q = F.Q := congrArg MoranIFSFamily.Q hMF
    rw [hQM, show (fun u ↦ YprimeFunc M ψ (u, v) - ψ * ZprimeFunc M ψ (u, v)) =
        fun u ↦ YprimeFunc (F.singleWeightModel pv) ψ (u, ()) -
          ψ * ZprimeFunc (F.singleWeightModel pv) ψ (u, ()) from funext hcongr]
    exact hslice_pv
  have hint_prod : Integrable (fun q ↦ YprimeFunc M ψ q - ψ * ZprimeFunc M ψ q) (M.Q.prod R) := by
    rw [← (M.isIndependent_def R).mp hInd]
    exact (integrable_YprimeFunc M ψ).sub ((integrable_ZprimeFunc M ψ).const_mul ψ)
  have hfub : ∫ q, (YprimeFunc M ψ q - ψ * ZprimeFunc M ψ q) ∂M.P =
      ∫ v, (∫ u, (YprimeFunc M ψ (u, v) - ψ * ZprimeFunc M ψ (u, v)) ∂M.Q) ∂R := by
    rw [(M.isIndependent_def R).mp hInd, integral_prod_symm _ hint_prod]
  have hge_zero : 0 ≤ ∫ q, (YprimeFunc M ψ q - ψ * ZprimeFunc M ψ q) ∂M.P := by
    rw [hfub]
    exact integral_nonneg_of_ae hae_slice
  linarith

/-- Embedding a single valid probability vector `p : ValidProbVec F.K` as a Dirac-supported
independent model on `ProbSimplex F.K`. -/
noncomputable def simplexDiracModel (p : ValidProbVec F.K) :
    RandomMoranModel 𝒜 (ProbSimplex F.K) where
  toMoranIFSFamily := F
  weight := fun v i ↦ v.1 i
  measurable_weight := fun i ↦ (measurable_pi_apply i).comp measurable_subtype_coe
  weight_nonneg := fun v i ↦ v.2.1 i
  sum_weight_eq_one := fun v ↦ v.2.2
  P := F.Q.prod (Measure.dirac ⟨p.1, fun i ↦ (p.2.1 i).le, p.2.2⟩)
  isProb_P := inferInstance
  map_fst_P := by rw [Measure.map_fst_prod, measure_univ, one_smul]
  neg_moment := by
    let p_s : ProbSimplex F.K := ⟨p.1, fun i ↦ (p.2.1 i).le, p.2.2⟩
    refine ⟨1, zero_lt_one, fun i ↦ ?_⟩
    have hm : Measurable (fun q : 𝒜 × ProbSimplex F.K ↦ (ENNReal.ofReal (q.2.1 i)) ^ (-1 : ℝ)) :=
      (ENNReal.measurable_ofReal.comp
        (((measurable_pi_apply i).comp measurable_subtype_coe).comp measurable_snd)).pow_const (-1)
    have hmap : F.Q.prod (Measure.dirac p_s) = F.Q.map (fun u ↦ (u, p_s)) :=
      prod_dirac_eq_map F.Q p_s
    have hint : ∫⁻ q, (ENNReal.ofReal (q.2.1 i)) ^ (-1 : ℝ) ∂(F.Q.prod (Measure.dirac p_s)) =
        (ENNReal.ofReal (p.1 i)) ^ (-1 : ℝ) := by
      rw [hmap]
      exact (lintegral_map hm (measurable_id.prodMk measurable_const)).trans (by simp [p_s])
    change ∫⁻ q, (ENNReal.ofReal (q.2.1 i)) ^ (-1 : ℝ) ∂(F.Q.prod (Measure.dirac p_s)) < ⊤
    rw [hint, ENNReal.rpow_neg_one]
    exact ENNReal.inv_lt_top.mpr (ENNReal.ofReal_pos.mpr (p.2.1 i))

lemma simplexDiracModel_isIndependent (p : ValidProbVec F.K) :
    (simplexDiracModel F p).IsIndependent
      (Measure.dirac ⟨p.1, fun i ↦ (p.2.1 i).le, p.2.2⟩) := by
  rw [RandomMoranModel.isIndependent_def]; rfl

lemma simplexDiracModel_P_eq_map (p : ValidProbVec F.K) :
    let p_s : ProbSimplex F.K := ⟨p.1, fun i ↦ (p.2.1 i).le, p.2.2⟩
    (simplexDiracModel F p).P = F.Q.map (fun u ↦ (u, p_s)) :=
  prod_dirac_eq_map F.Q _

lemma Hfunc_simplexDiracModel_eq (p : ValidProbVec F.K)
    {χ : 𝒜 × ProbSimplex F.K → Fin (simplexDiracModel F p).K} (hχ : Measurable χ) :
    let p_s : ProbSimplex F.K := ⟨p.1, fun i ↦ (p.2.1 i).le, p.2.2⟩
    let χ' : 𝒜 × Unit → Fin (F.singleWeightModel p).K := fun r ↦ χ (r.1, p_s)
    Hfunc (simplexDiracModel F p) χ = Hfunc (F.singleWeightModel p) χ' := by
  intro p_s χ'
  have hχ' : Measurable χ' := hχ.comp (measurable_fst.prodMk measurable_const)
  have hm_num : Measurable (fun q ↦ Real.log ((simplexDiracModel F p).weight q.2 (χ q))) :=
    Real.measurable_log.comp (measurable_weight_comp (simplexDiracModel F p) hχ)
  have hm_den : Measurable (fun q ↦
      Real.log ((simplexDiracModel F p).toMoranIFSFamily.ratio q.1 (χ q))) :=
    Real.measurable_log.comp (measurable_ratio_comp (simplexDiracModel F p) hχ)
  have hnum_eq : ∫ q, Real.log ((simplexDiracModel F p).weight q.2 (χ q))
      ∂(simplexDiracModel F p).P = ∫ u, Real.log (p.1 (χ' (u, ()))) ∂F.Q := by
    rw [simplexDiracModel_P_eq_map F p]
    exact integral_map (measurable_id.prodMk measurable_const).aemeasurable
      hm_num.aestronglyMeasurable
  have hden_eq : ∫ q, Real.log ((simplexDiracModel F p).toMoranIFSFamily.ratio q.1 (χ q))
      ∂(simplexDiracModel F p).P = ∫ u, Real.log (F.ratio u (χ' (u, ()))) ∂F.Q := by
    rw [simplexDiracModel_P_eq_map F p]
    exact integral_map (measurable_id.prodMk measurable_const).aemeasurable
      hm_den.aestronglyMeasurable
  rw [Hfunc_def, Hfunc_singleWeightModel_eq F p hχ', hnum_eq, hden_eq]

lemma supG_simplexDiracModel (p : ValidProbVec F.K) :
    supG (simplexDiracModel F p) = singleSupG F p := by
  let p_s : ProbSimplex F.K := ⟨p.1, fun i ↦ (p.2.1 i).le, p.2.2⟩
  apply le_antisymm
  · rw [← supH_eq_supG (simplexDiracModel F p)]
    refine csSup_le ⟨Hfunc (simplexDiracModel F p) (maxIndex (simplexDiracModel F p) 0),
        maxIndex (simplexDiracModel F p) 0, measurable_maxIndex _ 0, rfl⟩ ?_
    rintro _ ⟨χ, hχ, rfl⟩
    rw [Hfunc_simplexDiracModel_eq F p hχ]
    exact Hfunc_le_supG (F.singleWeightModel p) (hχ.comp (measurable_fst.prodMk measurable_const))
  · rw [singleSupG_def, ← supH_eq_supG (F.singleWeightModel p)]
    refine csSup_le ⟨Hfunc (F.singleWeightModel p) (maxIndex (F.singleWeightModel p) 0),
        maxIndex (F.singleWeightModel p) 0, measurable_maxIndex _ 0, rfl⟩ ?_
    rintro _ ⟨χ, hχ, rfl⟩
    let χ' : 𝒜 × ProbSimplex F.K → Fin (simplexDiracModel F p).K := fun q ↦ χ (q.1, ())
    have hχ' : Measurable χ' := hχ.comp (measurable_fst.prodMk measurable_const)
    have hEq : Hfunc (F.singleWeightModel p) χ = Hfunc (simplexDiracModel F p) χ' :=
      (Hfunc_simplexDiracModel_eq F p hχ').symm
    rw [hEq]
    exact Hfunc_le_supG (simplexDiracModel F p) hχ'

lemma infGprime_simplexDiracModel (p : ValidProbVec F.K) :
    infGprime (simplexDiracModel F p) = singleInfGprime F p := by
  let p_s : ProbSimplex F.K := ⟨p.1, fun i ↦ (p.2.1 i).le, p.2.2⟩
  apply le_antisymm
  · rw [singleInfGprime_def, ← infH_eq_infGprime (F.singleWeightModel p)]
    refine le_csInf ⟨Hfunc (F.singleWeightModel p) (minIndex (F.singleWeightModel p) 0),
        minIndex (F.singleWeightModel p) 0, measurable_minIndex _ 0, rfl⟩ ?_
    rintro _ ⟨χ, hχ, rfl⟩
    let χ' : 𝒜 × ProbSimplex F.K → Fin (simplexDiracModel F p).K := fun q ↦ χ (q.1, ())
    have hχ' : Measurable χ' := hχ.comp (measurable_fst.prodMk measurable_const)
    have hEq : Hfunc (F.singleWeightModel p) χ = Hfunc (simplexDiracModel F p) χ' :=
      (Hfunc_simplexDiracModel_eq F p hχ').symm
    rw [hEq]
    exact infGprime_le_Hfunc (simplexDiracModel F p) hχ'
  · rw [← infH_eq_infGprime (simplexDiracModel F p)]
    refine le_csInf ⟨Hfunc (simplexDiracModel F p) (minIndex (simplexDiracModel F p) 0),
        minIndex (simplexDiracModel F p) 0, measurable_minIndex _ 0, rfl⟩ ?_
    rintro _ ⟨χ, hχ, rfl⟩
    rw [Hfunc_simplexDiracModel_eq F p hχ]
    exact infGprime_le_Hfunc (F.singleWeightModel p)
      (hχ.comp (measurable_fst.prodMk measurable_const))

/-- The infimum of `supG M` over all independent probability models on `ProbSimplex F.K` extending
`F` equals the infimum of `singleSupG F p` over single valid probability vectors `p`. -/
theorem sInf_independent_supG_eq_iInf_singleSupG :
    sInf { y : ℝ | ∃ (R : Measure (ProbSimplex F.K)) (M : RandomMoranModel 𝒜 (ProbSimplex F.K)),
      M.toMoranIFSFamily = F ∧ M.IsIndependent R ∧ supG M = y } =
      ⨅ p : ValidProbVec F.K, singleSupG F p := by
  let d : ℝ := ⨅ p : ValidProbVec F.K, singleSupG F p
  have hmem : ∀ p : ValidProbVec F.K,
      singleSupG F p ∈
        { y : ℝ | ∃ (R : Measure (ProbSimplex F.K)) (M : RandomMoranModel 𝒜 (ProbSimplex F.K)),
          M.toMoranIFSFamily = F ∧ M.IsIndependent R ∧ supG M = y } := fun p ↦
    ⟨Measure.dirac ⟨p.1, fun i ↦ (p.2.1 i).le, p.2.2⟩, simplexDiracModel F p, rfl,
      simplexDiracModel_isIndependent F p, supG_simplexDiracModel F p⟩
  have hlb : ∀ y ∈ { y : ℝ | ∃ (R : Measure (ProbSimplex F.K))
      (M : RandomMoranModel 𝒜 (ProbSimplex F.K)),
      M.toMoranIFSFamily = F ∧ M.IsIndependent R ∧ supG M = y }, d ≤ y := by
    rintro _ ⟨R, M, hMF, hInd, rfl⟩
    exact iInf_singleSupG_le_supG_of_isIndependent F hMF hInd
  have hne : Nonempty (ValidProbVec F.K) := ⟨uniformValidProbVec F.K F.K_pos⟩
  apply le_antisymm
  · refine le_ciInf fun p ↦ csInf_le ⟨d, hlb⟩ (hmem p)
  · refine le_csInf ⟨singleSupG F (uniformValidProbVec F.K F.K_pos),
      hmem (uniformValidProbVec F.K F.K_pos)⟩ hlb

/-- The supremum of `infGprime M` over all independent probability models on `ProbSimplex F.K`
extending `F` equals the supremum of `singleInfGprime F p` over single valid probability vectors. -/
theorem sSup_independent_infGprime_eq_iSup_singleInfGprime :
    sSup { y : ℝ | ∃ (R : Measure (ProbSimplex F.K)) (M : RandomMoranModel 𝒜 (ProbSimplex F.K)),
      M.toMoranIFSFamily = F ∧ M.IsIndependent R ∧ infGprime M = y } =
      ⨆ p : ValidProbVec F.K, singleInfGprime F p := by
  let d' : ℝ := ⨆ p : ValidProbVec F.K, singleInfGprime F p
  have hmem : ∀ p : ValidProbVec F.K,
      singleInfGprime F p ∈
        { y : ℝ | ∃ (R : Measure (ProbSimplex F.K)) (M : RandomMoranModel 𝒜 (ProbSimplex F.K)),
          M.toMoranIFSFamily = F ∧ M.IsIndependent R ∧ infGprime M = y } := fun p ↦
    ⟨Measure.dirac ⟨p.1, fun i ↦ (p.2.1 i).le, p.2.2⟩, simplexDiracModel F p, rfl,
      simplexDiracModel_isIndependent F p, infGprime_simplexDiracModel F p⟩
  have hub : ∀ y ∈ { y : ℝ | ∃ (R : Measure (ProbSimplex F.K))
      (M : RandomMoranModel 𝒜 (ProbSimplex F.K)),
      M.toMoranIFSFamily = F ∧ M.IsIndependent R ∧ infGprime M = y }, y ≤ d' := by
    rintro _ ⟨R, M, hMF, hInd, rfl⟩
    exact infGprime_le_iSup_singleInfGprime_of_isIndependent F hMF hInd
  have hne : Nonempty (ValidProbVec F.K) := ⟨uniformValidProbVec F.K F.K_pos⟩
  apply le_antisymm
  · refine csSup_le ⟨singleInfGprime F (uniformValidProbVec F.K F.K_pos),
      hmem (uniformValidProbVec F.K F.K_pos)⟩ hub
  · refine ciSup_le fun p ↦ le_csSup ⟨d', hub⟩ (hmem p)

/-- Boundary divergence of `singleSupG` (`\label{prop:approachzeroandinfinity}`, upper half):
for any `N : ℝ`, there exists `ε > 0` such that any `p : ValidProbVec F.K` with some coordinate
`p.1 j < ε` satisfies `N < singleSupG F p`. -/
theorem exists_eps_singleSupG_gt (N : ℝ) :
    ∃ ε > 0, ∀ p : ValidProbVec F.K, (∃ j : Fin F.K, p.1 j < ε) → N < singleSupG F p := by
  have hA_pos : 0 < -Real.log F.A := neg_pos.mpr F.log_A_neg
  let M_val : ℝ := max N 0 + 1
  let ε : ℝ := Real.exp (-M_val * (-Real.log F.A))
  refine ⟨ε, Real.exp_pos _, fun p ⟨j, hj⟩ ↦ ?_⟩
  let const_j : 𝒜 × Unit → Fin (F.singleWeightModel p).K := fun _ ↦ j
  have hH_le : Hfunc (F.singleWeightModel p) const_j ≤ singleSupG F p :=
    Hfunc_le_supG (F.singleWeightModel p) measurable_const
  rw [Hfunc_singleWeightModel_eq F p (χ := const_j) measurable_const] at hH_le
  have hconst_num : ∫ _u : 𝒜, Real.log (p.1 j) ∂F.Q = Real.log (p.1 j) := by
    simp
  change (∫ _u : 𝒜, Real.log (p.1 j) ∂F.Q) / ∫ u, Real.log (F.ratio u j) ∂F.Q ≤
    singleSupG F p at hH_le
  rw [hconst_num] at hH_le
  have hden_bounds := integral_log_ratio_comp_bounds (F.singleWeightModel p)
    (χ := fun _ ↦ j) measurable_const
  have hden_eq : ∫ r, Real.log ((F.singleWeightModel p).toMoranIFSFamily.ratio r.1 j)
      ∂(F.singleWeightModel p).P = ∫ u, Real.log (F.ratio u j) ∂F.Q :=
    integral_P_singleWeightModel F p
      (Real.measurable_log.comp (measurable_ratio_comp (F.singleWeightModel p) measurable_const))
  rw [hden_eq] at hden_bounds
  have hden_neg : ∫ u, Real.log (F.ratio u j) ∂F.Q < 0 :=
    lt_of_le_of_lt hden_bounds.2 F.log_B_neg
  have hlog_lt : Real.log (p.1 j) < -M_val * (-Real.log F.A) := by
    calc Real.log (p.1 j) < Real.log ε := Real.log_lt_log (p.2.1 j) hj
      _ = -M_val * (-Real.log F.A) := Real.log_exp _
  have hM_lt : M_val < Real.log (p.1 j) / ∫ u, Real.log (F.ratio u j) ∂F.Q := by
    rw [show Real.log (p.1 j) / ∫ u, Real.log (F.ratio u j) ∂F.Q =
      (-Real.log (p.1 j)) / (-∫ u, Real.log (F.ratio u j) ∂F.Q) by rw [neg_div_neg_eq],
      lt_div_iff₀ (neg_pos.mpr hden_neg)]
    have hM_pos : 0 < M_val := by dsimp only [M_val]; linarith [le_max_right N 0]
    have hA_eq : (F.singleWeightModel p).A = F.A := rfl
    rw [hA_eq] at hden_bounds
    nlinarith [neg_le_neg hden_bounds.1]
  have hN_lt_M : N < M_val := by dsimp only [M_val]; linarith [le_max_left N 0]
  linarith

/-- Boundary vanishing of `singleInfGprime` (`\label{prop:approachzeroandinfinity}`, lower half):
for any `N > 0`, there exists `ε > 0` such that any `p : ValidProbVec F.K` with some coordinate
`1 - ε < p.1 j` satisfies `singleInfGprime F p < 1 / N`. -/
theorem exists_eps_singleInfGprime_lt {N : ℝ} (hN : 0 < N) :
    ∃ ε > 0, ∀ p : ValidProbVec F.K, (∃ j : Fin F.K, 1 - ε < p.1 j) →
      singleInfGprime F p < 1 / N := by
  have hB_pos : 0 < -Real.log F.B := neg_pos.mpr F.log_B_neg
  let c : ℝ := (-Real.log F.B) / N
  have hc_pos : 0 < c := div_pos hB_pos hN
  let ε : ℝ := 1 - Real.exp (-c)
  have hε_pos : 0 < ε := sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hc_pos))
  refine ⟨ε, hε_pos, fun p ⟨j, hj⟩ ↦ ?_⟩
  let const_j : 𝒜 × Unit → Fin (F.singleWeightModel p).K := fun _ ↦ j
  have hH_ge : singleInfGprime F p ≤ Hfunc (F.singleWeightModel p) const_j :=
    infGprime_le_Hfunc (F.singleWeightModel p) measurable_const
  rw [Hfunc_singleWeightModel_eq F p (χ := const_j) measurable_const] at hH_ge
  have hconst_num : ∫ _u : 𝒜, Real.log (p.1 j) ∂F.Q = Real.log (p.1 j) := by
    simp
  change singleInfGprime F p ≤
    (∫ _u : 𝒜, Real.log (p.1 j) ∂F.Q) / ∫ u, Real.log (F.ratio u j) ∂F.Q at hH_ge
  rw [hconst_num] at hH_ge
  have hden_bounds := integral_log_ratio_comp_bounds (F.singleWeightModel p)
    (χ := fun _ ↦ j) measurable_const
  have hden_eq : ∫ r, Real.log ((F.singleWeightModel p).toMoranIFSFamily.ratio r.1 j)
      ∂(F.singleWeightModel p).P = ∫ u, Real.log (F.ratio u j) ∂F.Q :=
    integral_P_singleWeightModel F p
      (Real.measurable_log.comp (measurable_ratio_comp (F.singleWeightModel p) measurable_const))
  rw [hden_eq] at hden_bounds
  have hden_neg : ∫ u, Real.log (F.ratio u j) ∂F.Q < 0 :=
    lt_of_le_of_lt hden_bounds.2 F.log_B_neg
  have h1ε : 1 - ε = Real.exp (-c) := by dsimp only [ε]; ring
  rw [h1ε] at hj
  have hlog_gt : -c < Real.log (p.1 j) := by
    calc -c = Real.log (Real.exp (-c)) := (Real.log_exp _).symm
      _ < Real.log (p.1 j) := Real.log_lt_log (Real.exp_pos _) hj
  have hdiv_lt : Real.log (p.1 j) / ∫ u, Real.log (F.ratio u j) ∂F.Q < 1 / N := by
    rw [show Real.log (p.1 j) / ∫ u, Real.log (F.ratio u j) ∂F.Q =
      (-Real.log (p.1 j)) / (-∫ u, Real.log (F.ratio u j) ∂F.Q) by rw [neg_div_neg_eq],
      div_lt_iff₀ (neg_pos.mpr hden_neg)]
    have h1 : -Real.log (p.1 j) < (-Real.log F.B) / N := by dsimp only [c] at hlog_gt; linarith
    have h2 : (-Real.log F.B) / N ≤ 1 / N * (-∫ u, Real.log (F.ratio u j) ∂F.Q) := by
      rw [one_div_mul_eq_div]
      exact div_le_div_of_nonneg_right (neg_le_neg hden_bounds.2) hN.le
    linarith
  linarith

/-- Combined boundary statement (`\label{prop:approachzeroandinfinity}`): for any `N > 0`, there
exists `ε > 0` working simultaneously for both `singleSupG F p > N` when `∃ j, p.1 j < ε` and
`singleInfGprime F p < 1 / N` when `∃ j, 1 - ε < p.1 j`. -/
theorem exists_eps_singleSupG_gt_and_singleInfGprime_lt {N : ℝ} (hN : 0 < N) :
    ∃ ε > 0, ∀ p : ValidProbVec F.K,
      ((∃ j : Fin F.K, p.1 j < ε) → N < singleSupG F p) ∧
      ((∃ j : Fin F.K, 1 - ε < p.1 j) → singleInfGprime F p < 1 / N) := by
  rcases exists_eps_singleSupG_gt F N with ⟨ε₁, hε₁, h1⟩
  rcases exists_eps_singleInfGprime_lt F hN with ⟨ε₂, hε₂, h2⟩
  refine ⟨min ε₁ ε₂, lt_min hε₁ hε₂, fun p ↦ ⟨fun ⟨j, hj⟩ ↦ h1 p ⟨j, lt_of_lt_of_le hj
    (min_le_left _ _)⟩, fun ⟨j, hj⟩ ↦ h2 p ⟨j, by linarith [min_le_right ε₁ ε₂]⟩⟩⟩

/-- Attainment of the minimal upper dimension by a single valid probability vector
(`\label{prop:min_single}`). -/
theorem exists_singleSupG_eq_iInf :
    ∃ p₀ : ValidProbVec F.K, singleSupG F p₀ = ⨅ p : ValidProbVec F.K, singleSupG F p := by
  let p_u := uniformValidProbVec F.K F.K_pos
  let N : ℝ := singleSupG F p_u + 1
  rcases exists_eps_singleSupG_gt F N with ⟨ε, hε_pos, hε⟩
  let S : Set (Fin F.K → ℝ) :=
    { x | (∀ j : Fin F.K, ε ≤ x j ∧ x j ≤ 1) ∧ ∑ j : Fin F.K, x j = 1 }
  have hcont_sum : Continuous (fun x : Fin F.K → ℝ ↦ ∑ j : Fin F.K, x j) := by
    classical
    have hfin : ∀ t : Finset (Fin F.K), Continuous (fun x : Fin F.K → ℝ ↦ ∑ j ∈ t, x j) := by
      intro t; induction t using Finset.induction_on with
      | empty => simpa using continuous_const
      | insert a s ha ih =>
        have hEq : (fun x : Fin F.K → ℝ ↦ ∑ j ∈ insert a s, x j) =
            fun x ↦ x a + ∑ j ∈ s, x j := by
          ext x; exact Finset.sum_insert ha
        rw [hEq]; exact (continuous_apply a).add ih
    exact hfin Finset.univ
  have hS_closed : IsClosed S := by
    have hEq : S = (⋂ j : Fin F.K, { x : Fin F.K → ℝ | ε ≤ x j ∧ x j ≤ 1 }) ∩
        { x : Fin F.K → ℝ | ∑ j : Fin F.K, x j = 1 } := by
      ext x; simp [S]
    rw [hEq]
    refine (isClosed_iInter fun j ↦ ?_).inter (isClosed_eq hcont_sum continuous_const)
    exact (isClosed_le continuous_const (continuous_apply j)).inter
      (isClosed_le (continuous_apply j) continuous_const)
  have hS_sub_box : S ⊆ Set.pi Set.univ (fun _ : Fin F.K ↦ Icc ε 1) := by
    intro x hx j _; exact hx.1 j
  have hS_compact : IsCompact S :=
    (isCompact_univ_pi fun _ ↦ isCompact_Icc).of_isClosed_subset hS_closed hS_sub_box
  let Kset : Set (ValidProbVec F.K) := Subtype.val ⁻¹' S
  have hK_compact : IsCompact Kset := by
    have hval_img : Subtype.val '' Kset = S := by
      ext x; constructor
      · rintro ⟨p, hp, rfl⟩; exact hp
      · intro hx
        refine ⟨⟨x, fun j ↦ lt_of_lt_of_le hε_pos (hx.1 j).1, hx.2⟩, hx, rfl⟩
    have hcomp : IsCompact (Subtype.val '' Kset) := by rw [hval_img]; exact hS_compact
    exact (Topology.IsInducing.subtypeVal
      (t := { p : Fin F.K → ℝ | (∀ i : Fin F.K, 0 < p i) ∧ ∑ i, p i = 1 })).isCompact_iff.mpr
      hcomp
  have hp_u_mem : p_u ∈ Kset := by
    refine ⟨fun j ↦ ⟨?_, (validProbVec_lt_one F.two_le_K p_u j).le⟩, p_u.2.2⟩
    by_contra hlt; push Not at hlt
    have hgt := hε p_u ⟨j, hlt⟩
    dsimp only [N] at hgt; linarith
  rcases hK_compact.exists_isMinOn ⟨p_u, hp_u_mem⟩ (continuous_singleSupG F).continuousOn with
    ⟨p₀, hp₀_mem, hp₀_min⟩
  refine ⟨p₀, le_antisymm ?_ (ciInf_le (bddBelow_range_singleSupG F) p₀)⟩
  have hne : Nonempty (ValidProbVec F.K) := ⟨p_u⟩
  refine le_ciInf fun p ↦ ?_
  by_cases hpK : p ∈ Kset
  · exact hp₀_min hpK
  · have hex_lt : ∃ j : Fin F.K, p.1 j < ε := by
      by_contra hall; push Not at hall
      exact hpK ⟨fun j ↦ ⟨hall j, (validProbVec_lt_one F.two_le_K p j).le⟩, p.2.2⟩
    have hN_lt := hε p hex_lt
    have hp₀_le_u : singleSupG F p₀ ≤ singleSupG F p_u := hp₀_min hp_u_mem
    dsimp only [N] at hN_lt
    linarith

/-- Attainment of the maximal lower dimension by a single valid probability vector
(`\label{prop:max_single}`). -/
theorem exists_singleInfGprime_eq_iSup :
    ∃ q₀ : ValidProbVec F.K,
      singleInfGprime F q₀ = ⨆ p : ValidProbVec F.K, singleInfGprime F p := by
  let Δ : ℝ := ⨆ p : ValidProbVec F.K, singleInfGprime F p
  have hne : Nonempty (ValidProbVec F.K) := ⟨uniformValidProbVec F.K F.K_pos⟩
  have hΔ_pos : 0 < Δ :=
    lt_of_lt_of_le (singleInfGprime_pos F (uniformValidProbVec F.K F.K_pos))
      (le_ciSup (bddAbove_range_singleInfGprime F) (uniformValidProbVec F.K F.K_pos))
  -- Build a maximizing sequence `pseq : ℕ → ValidProbVec F.K` with `singleInfGprime F (pseq n) → Δ`
  have hex_seq : ∀ n : ℕ, ∃ p : ValidProbVec F.K, Δ - 1 / ((n : ℝ) + 1) < singleInfGprime F p := by
    intro n
    have hlt : Δ - 1 / ((n : ℝ) + 1) < ⨆ p : ValidProbVec F.K, singleInfGprime F p := by
      dsimp only [Δ]; linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity]
    rcases exists_lt_of_lt_ciSup hlt with ⟨p, hp⟩
    exact ⟨p, hp⟩
  choose pseq hpseq using hex_seq
  have hpseq_tendsto : Tendsto (fun n ↦ singleInfGprime F (pseq n)) atTop (𝓝 Δ) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le
      (g := fun n : ℕ ↦ Δ - 1 / ((n : ℝ) + 1)) (h := fun _ ↦ Δ) ?_ tendsto_const_nhds
      (fun n ↦ (hpseq n).le) (fun n ↦ le_ciSup (bddAbove_range_singleInfGprime F) (pseq n))
    simpa only [sub_zero] using
      (tendsto_const_nhds (x := Δ)).sub tendsto_one_div_add_atTop_nhds_zero_nat
  -- Extract a convergent subsequence in the compact box `[0, 1]^K`
  have hbox_compact : IsCompact (Set.pi Set.univ (fun _ : Fin F.K ↦ Icc (0 : ℝ) 1)) :=
    isCompact_univ_pi fun _ ↦ isCompact_Icc
  rcases hbox_compact.tendsto_subseq (x := fun n ↦ (pseq n).1) (fun n j _ ↦
      ⟨((pseq n).2.1 j).le, (validProbVec_lt_one F.two_le_K (pseq n) j).le⟩) with
    ⟨pbar, hpbar_box, φ, hφ_mono, hpbar_lim⟩
  let pn : ℕ → ValidProbVec F.K := fun n ↦ pseq (φ n)
  have hΔn_lim : Tendsto (fun n ↦ singleInfGprime F (pn n)) atTop (𝓝 Δ) :=
    hpseq_tendsto.comp hφ_mono.tendsto_atTop
  have hcont_sum : Continuous (fun x : Fin F.K → ℝ ↦ ∑ j : Fin F.K, x j) := by
    classical
    have hfin : ∀ t : Finset (Fin F.K), Continuous (fun x : Fin F.K → ℝ ↦ ∑ j ∈ t, x j) := by
      intro t; induction t using Finset.induction_on with
      | empty => simpa using continuous_const
      | insert a s ha ih =>
        have hEq : (fun x : Fin F.K → ℝ ↦ ∑ j ∈ insert a s, x j) =
            fun x ↦ x a + ∑ j ∈ s, x j := by
          ext x; exact Finset.sum_insert ha
        rw [hEq]; exact (continuous_apply a).add ih
    exact hfin Finset.univ
  have hpbar_sum : ∑ j : Fin F.K, pbar j = 1 := by
    have hsum_lim : Tendsto (fun n ↦ ∑ j : Fin F.K, (pn n).1 j) atTop
        (𝓝 (∑ j : Fin F.K, pbar j)) :=
      hcont_sum.continuousAt.tendsto.comp hpbar_lim
    have hsum_one : (fun n ↦ ∑ j : Fin F.K, (pn n).1 j) = fun _ ↦ 1 :=
      funext fun n ↦ (pn n).2.2
    rw [hsum_one] at hsum_lim
    exact tendsto_nhds_unique hsum_lim tendsto_const_nhds
  -- Case 1: `pbar` is already strictly positive
  by_cases hvalid : ∀ j : Fin F.K, 0 < pbar j
  · let q₀ : ValidProbVec F.K := ⟨pbar, ⟨hvalid, hpbar_sum⟩⟩
    have hq₀_lim : Tendsto pn atTop (𝓝 q₀) := tendsto_subtype_rng.mpr hpbar_lim
    have hM_lim : Tendsto (fun n ↦ singleInfGprime F (pn n)) atTop (𝓝 (singleInfGprime F q₀)) :=
      (continuous_singleInfGprime F).continuousAt.tendsto.comp hq₀_lim
    exact ⟨q₀, tendsto_nhds_unique hM_lim hΔn_lim⟩
  -- Case 2: `J = {i | pbar i = 0}` is nonempty; perturb into the interior
  · push Not at hvalid
    -- Show `pbar j ≤ 1 - δ` for all `j` via `exists_eps_singleInfGprime_lt`
    rcases exists_eps_singleInfGprime_lt F (N := 2 / Δ) (div_pos zero_lt_two hΔ_pos) with
      ⟨δ_raw, hδ_raw_pos, hδ_raw_bound⟩
    let δ : ℝ := min δ_raw (1 / 2)
    have hδ_pos : 0 < δ := lt_min hδ_raw_pos (by norm_num)
    have hδ_lt_one : δ < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
    have hδ_bound : ∀ p : ValidProbVec F.K, (∃ j : Fin F.K, 1 - δ < p.1 j) →
        singleInfGprime F p < 1 / (2 / Δ) := fun p ⟨j, hj⟩ ↦
      hδ_raw_bound p ⟨j, by linarith [min_le_left δ_raw (1 / 2)]⟩
    have h1_div : 1 / (2 / Δ) = Δ / 2 := by field_simp [hΔ_pos.ne']
    have hev_Δ : ∀ᶠ n in atTop, Δ / 2 < singleInfGprime F (pn n) :=
      hΔn_lim.eventually (Ioi_mem_nhds (by linarith))
    have hev_le : ∀ᶠ n in atTop, ∀ j : Fin F.K, (pn n).1 j ≤ 1 - δ := by
      filter_upwards [hev_Δ] with n hn j
      by_contra hgt; push Not at hgt
      have hlt := hδ_bound (pn n) ⟨j, hgt⟩
      rw [h1_div] at hlt; linarith
    have hpbar_le : ∀ j : Fin F.K, pbar j ≤ 1 - δ := fun j ↦
      le_of_tendsto ((continuous_apply j).continuousAt.tendsto.comp hpbar_lim)
        (hev_le.mono fun n hn ↦ hn j)
    classical
    let J : Finset (Fin F.K) := Finset.univ.filter fun j ↦ pbar j = 0
    have hJ_nonempty : J.Nonempty := by
      rcases hvalid with ⟨j₀, hj₀⟩
      exact ⟨j₀, Finset.mem_filter.mpr
        ⟨Finset.mem_univ j₀, le_antisymm hj₀ (hpbar_box j₀ (Set.mem_univ _)).1⟩⟩
    let Jc : Finset (Fin F.K) := Finset.univ.filter fun j ↦ pbar j ≠ 0
    have hJc_nonempty : Jc.Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty] at hempty
      have hall0 : ∀ j : Fin F.K, pbar j = 0 := fun j ↦ by
        by_contra hne
        have : j ∈ Jc := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hne⟩
        rw [hempty] at this; exact Finset.notMem_empty j this
      have hsum0 : ∑ j : Fin F.K, pbar j = 0 := Finset.sum_eq_zero fun j _ ↦ hall0 j
      linarith
    have hJc_pos : ∀ j ∈ Jc, 0 < pbar j := fun j hj ↦
      lt_of_le_of_ne (hpbar_box j (Set.mem_univ _)).1 (Ne.symm (Finset.mem_filter.mp hj).2)
    let η : ℝ := Jc.inf' hJc_nonempty pbar
    have hη_pos : 0 < η := (Finset.lt_inf'_iff hJc_nonempty).mpr hJc_pos
    have hη_le_1δ : η ≤ 1 - δ := by
      rcases hJc_nonempty with ⟨j₁, hj₁⟩
      exact le_trans (Finset.inf'_le pbar hj₁) (hpbar_le j₁)
    have hcard_sum : J.card + Jc.card = F.K := by
      have hdisj : Disjoint J Jc := Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ h2 h1
      have huniv : J ∪ Jc = Finset.univ := by
        ext j; simp only [J, Jc, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun _ ↦ trivial, fun _ ↦ em (pbar j = 0)⟩
      rw [← Finset.card_union_of_disjoint hdisj, huniv, Finset.card_univ, Fintype.card_fin]
    have hJc_card_pos : (0 : ℝ) < (Jc.card : ℝ) := Nat.cast_pos.mpr hJc_nonempty.card_pos
    have hJ_card_pos : (0 : ℝ) < (J.card : ℝ) := Nat.cast_pos.mpr hJ_nonempty.card_pos
    have hK_pos_r : (0 : ℝ) < (F.K : ℝ) := Nat.cast_pos.mpr F.K_pos
    have hAΔ_pos : 0 < F.A ^ Δ := Real.rpow_pos_of_pos F.A_pos Δ
    -- Choose `ε > 0` small enough for all perturbation inequalities
    let ε : ℝ := min (min (η / (4 * (F.K : ℝ))) (η * F.A ^ Δ / 16)) (min (1 / η) (δ / 2))
    have hε_pos : 0 < ε :=
      lt_min (lt_min (div_pos hη_pos (mul_pos (by norm_num) hK_pos_r))
        (div_pos (mul_pos hη_pos hAΔ_pos) (by norm_num)))
        (lt_min (div_pos zero_lt_one hη_pos) (half_pos hδ_pos))
    have hKε : (F.K : ℝ) * ε ≤ η / 4 := by
      have h1 : ε ≤ η / (4 * (F.K : ℝ)) := le_trans (min_le_left _ _) (min_le_left _ _)
      have := (le_div_iff₀ (mul_pos (by norm_num : (0 : ℝ) < 4) hK_pos_r)).mp h1
      linarith
    have hε_A : 4 / η < F.A ^ Δ / (2 * ε) := by
      have h1 : ε ≤ η * F.A ^ Δ / 16 := le_trans (min_le_left _ _) (min_le_right _ _)
      rw [div_lt_div_iff₀ hη_pos (mul_pos zero_lt_two hε_pos)]
      nlinarith [mul_pos hη_pos hAΔ_pos]
    have hε_η : ε / 2 < 2 / η := by
      have h1 : ε ≤ 1 / η := le_trans (min_le_right _ _) (min_le_left _ _)
      rw [div_lt_div_iff₀ zero_lt_two hη_pos]
      have hmul : ε * η ≤ 1 := (le_div_iff₀ hη_pos).mp h1
      linarith
    -- Pick `N₂` large enough for all `n ≥ N₂`
    have hev_p : ∀ᶠ n in atTop, ∀ j : Fin F.K, |(pn n).1 j - pbar j| < ε := by
      have hcoord : ∀ j : Fin F.K, ∀ᶠ n in atTop, |(pn n).1 j - pbar j| < ε := fun j ↦ by
        have ht := (continuous_apply j).continuousAt.tendsto.comp hpbar_lim
        simpa [Real.dist_eq] using Metric.tendsto_atTop.mp ht ε hε_pos
      exact eventually_all.mpr hcoord
    have hA_lim : Tendsto (fun n ↦ F.A ^ singleInfGprime F (pn n)) atTop (𝓝 (F.A ^ Δ)) :=
      (Real.continuous_const_rpow F.A_pos.ne').continuousAt.tendsto.comp hΔn_lim
    have hev_A : ∀ᶠ n in atTop, |F.A ^ singleInfGprime F (pn n) - F.A ^ Δ| < ε ^ 2 := by
      simpa [Real.dist_eq] using Metric.tendsto_atTop.mp hA_lim (ε ^ 2) (pow_pos hε_pos 2)
    rcases eventually_atTop.mp (hev_le.and (hev_p.and hev_A)) with ⟨N₂, hN₂⟩
    -- Define perturbed valid probability vectors `qn n` for `n ≥ N₂`
    let step : ℝ := ε * (J.card : ℝ) / (Jc.card : ℝ)
    have hstep_pos : 0 < step := div_pos (mul_pos hε_pos hJ_card_pos) hJc_card_pos
    have hstep_le : ε + step < η / 2 := by
      have h1 : (1 : ℝ) ≤ (Jc.card : ℝ) := by exact_mod_cast hJc_nonempty.card_pos
      have h2 : (J.card : ℝ) ≤ (F.K : ℝ) - 1 := by
        have hle : J.card + 1 ≤ F.K := by
          have := hJc_nonempty.card_pos; omega
        have hcast : (J.card : ℝ) + 1 ≤ (F.K : ℝ) := by exact_mod_cast hle
        linarith
      have hdiv_le : step ≤ ε * (J.card : ℝ) := by
        dsimp only [step]; exact div_le_self (mul_pos hε_pos hJ_card_pos).le h1
      have hsum_le : ε + step ≤ (F.K : ℝ) * ε := by nlinarith
      linarith
    have hqn_props : ∀ n : ℕ,
        let m := n + N₂
        let qf : Fin F.K → ℝ := fun j ↦ if j ∈ J then (pn m).1 j + ε else (pn m).1 j - step
        (∀ j : Fin F.K, ε ≤ qf j ∧ qf j ≤ 1 - δ) ∧
        (∀ j ∈ J, qf j ≤ 2 * ε) ∧
        (∀ j ∉ J, η / 2 < qf j) ∧
        ∑ j : Fin F.K, qf j = 1 := by
      intro n m qf
      rcases hN₂ m (Nat.le_add_left N₂ n) with ⟨hle_m, hp_m, _⟩
      have hsum_q : ∑ j : Fin F.K, qf j = 1 := by
        have hsplit := Finset.sum_filter_add_sum_filter_not (s := (Finset.univ : Finset (Fin F.K)))
          (p := fun j ↦ pbar j = 0) qf
        have h1 : ∑ j ∈ J, qf j = ∑ j ∈ J, (pn m).1 j + (J.card : ℝ) * ε := by
          have hcongr : ∑ j ∈ J, qf j = ∑ j ∈ J, ((pn m).1 j + ε) :=
            Finset.sum_congr rfl fun j hj ↦ by simp [qf, hj]
          rw [hcongr, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
        have h2 : ∑ j ∈ Jc, qf j = ∑ j ∈ Jc, (pn m).1 j - (Jc.card : ℝ) * step := by
          have hcongr : ∑ j ∈ Jc, qf j = ∑ j ∈ Jc, ((pn m).1 j - step) :=
            Finset.sum_congr rfl fun j hj ↦ by
              have hnotJ : j ∉ J := by
                simp only [J, Jc, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢; exact hj
              simp [qf, hnotJ]
          rw [hcongr, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
        have hJc_eq : Finset.univ.filter (fun j : Fin F.K ↦ ¬pbar j = 0) = Jc := rfl
        rw [hJc_eq] at hsplit
        have hsum_pn := Finset.sum_filter_add_sum_filter_not (s := (Finset.univ : Finset (Fin F.K)))
          (p := fun j ↦ pbar j = 0) (fun j ↦ (pn m).1 j)
        rw [hJc_eq, (pn m).2.2] at hsum_pn
        have hcancel : (Jc.card : ℝ) * step = (J.card : ℝ) * ε := by
          dsimp only [step]; rw [mul_div_cancel₀ _ hJc_card_pos.ne']; ring
        linarith
      refine ⟨fun j ↦ ?_, fun j hj ↦ ?_, fun j hj ↦ ?_, hsum_q⟩
      · by_cases hj : j ∈ J
        · simp only [qf, ite_eq_left hj]
          have hp0 : pbar j = 0 := (Finset.mem_filter.mp hj).2
          have hlt_ε : (pn m).1 j < ε := by
            have h := (abs_lt.mp (hp_m j)).2; linarith
          have h2ε_le : 2 * ε ≤ 1 - δ := by
            have h2K : (2 : ℝ) ≤ (F.K : ℝ) := by exact_mod_cast F.two_le_K
            nlinarith [hKε, hη_le_1δ]
          exact ⟨by linarith [(pn m).2.1 j], by linarith⟩
        · simp only [qf, ite_eq_right hj]
          have hjc : j ∈ Jc := by
            simp only [J, Jc, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢; exact hj
          have hge_η : η ≤ pbar j := Finset.inf'_le pbar hjc
          have hgt : pbar j - ε < (pn m).1 j := by
            have h := (abs_lt.mp (hp_m j)).1; linarith
          have hε_le_η2 : ε ≤ η / 2 := by
            have h2K : (2 : ℝ) ≤ (F.K : ℝ) := by exact_mod_cast F.two_le_K
            nlinarith [hKε]
          exact ⟨by linarith, by linarith [hle_m j]⟩
      · simp only [qf, ite_eq_left hj]
        have hp0 : pbar j = 0 := (Finset.mem_filter.mp hj).2
        have hlt_ε : (pn m).1 j < ε := by
          have h := (abs_lt.mp (hp_m j)).2; linarith
        linarith
      · simp only [qf, ite_eq_right hj]
        have hjc : j ∈ Jc := by
          simp only [J, Jc, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢; exact hj
        have hge_η : η ≤ pbar j := Finset.inf'_le pbar hjc
        have hgt : pbar j - ε < (pn m).1 j := by
          have h := (abs_lt.mp (hp_m j)).1; linarith
        linarith
    let qn : ℕ → ValidProbVec F.K := fun n ↦
      ⟨fun j ↦ if j ∈ J then (pn (n + N₂)).1 j + ε else (pn (n + N₂)).1 j - step,
        ⟨fun j ↦ lt_of_lt_of_le hε_pos ((hqn_props n).1 j).1, (hqn_props n).2.2.2⟩⟩
    -- Prove `singleInfGprime F (pn (n + N₂)) ≤ singleInfGprime F (qn n)`
    have hqn_ge : ∀ n : ℕ, singleInfGprime F (pn (n + N₂)) ≤ singleInfGprime F (qn n) := by
      intro n
      let m := n + N₂
      let Δn : ℝ := singleInfGprime F (pn m)
      have hΔn_pos : 0 < Δn := singleInfGprime_pos F (pn m)
      rcases hN₂ m (Nat.le_add_left N₂ n) with ⟨_, _, hA_m⟩
      have hA_ratio : 2 / η < F.A ^ Δn / (2 * ε) := by
        have h1 : F.A ^ Δ - ε ^ 2 < F.A ^ Δn := by
          have := (abs_lt.mp hA_m).1; linarith
        have h2 : (F.A ^ Δ - ε ^ 2) / (2 * ε) = F.A ^ Δ / (2 * ε) - ε / 2 := by
          calc (F.A ^ Δ - ε ^ 2) / (2 * ε)
              = F.A ^ Δ / (2 * ε) - (ε * ε) / (2 * ε) := by rw [sub_div, pow_two]
            _ = F.A ^ Δ / (2 * ε) - ε / 2 := by
                congr 1; rw [mul_div_mul_right _ _ hε_pos.ne']
        have h3 : (F.A ^ Δ - ε ^ 2) / (2 * ε) < F.A ^ Δn / (2 * ε) :=
          div_lt_div_of_pos_right h1 (mul_pos zero_lt_two hε_pos)
        calc 2 / η = 4 / η - 2 / η := by ring
          _ < F.A ^ Δ / (2 * ε) - ε / 2 := sub_lt_sub hε_A hε_η
          _ < F.A ^ Δn / (2 * ε) := h2 ▸ h3
      -- For every `u`, `minIndex (F.singleWeightModel (qn n)) Δn (u, ()) ∉ J`
      let sel : 𝒜 × Unit → Fin F.K := minIndex (F.singleWeightModel (qn n)) Δn
      have hsel_meas : Measurable sel := measurable_minIndex (F.singleWeightModel (qn n)) Δn
      have hsel_notJ : ∀ u : 𝒜, sel (u, ()) ∉ J := fun u ↦ by
        rcases hJc_nonempty with ⟨j₁, hj₁⟩
        have hj₁_notJ : j₁ ∉ J := by
          simp only [J, Jc, Finset.mem_filter, Finset.mem_univ, true_and] at hj₁ ⊢; exact hj₁
        have hspec := (minIndex_spec (F.singleWeightModel (qn n)) Δn (p := (u, ()))
          (fun j ↦ (qn n).2.1 j)).1 j₁
        have hscore_j1 : F.ratio u j₁ ^ Δn / (qn n).1 j₁ < 2 / η := by
          have hr_lt : F.ratio u j₁ ^ Δn < 1 :=
            Real.rpow_lt_one (F.ratio_pos u j₁).le (F.ratio_lt_one u j₁) hΔn_pos
          have hq_gt : η / 2 < (qn n).1 j₁ := (hqn_props n).2.2.1 j₁ hj₁_notJ
          calc F.ratio u j₁ ^ Δn / (qn n).1 j₁
              < 1 / (η / 2) :=
                div_lt_div₀ hr_lt hq_gt.le zero_le_one (half_pos hη_pos)
            _ = 2 / η := by rw [one_div_div]
        intro hmemJ
        have hq_le : (qn n).1 (sel (u, ())) ≤ 2 * ε := (hqn_props n).2.1 _ hmemJ
        have hscore_sel : 2 / η < F.ratio u (sel (u, ())) ^ Δn / (qn n).1 (sel (u, ())) := by
          have hr_ge : F.A ^ Δn ≤ F.ratio u (sel (u, ())) ^ Δn :=
            Real.rpow_le_rpow F.A_pos.le (F.A_le_ratio u _) hΔn_pos.le
          have h1 : F.A ^ Δn / (2 * ε) ≤
              F.ratio u (sel (u, ())) ^ Δn / (qn n).1 (sel (u, ())) :=
            div_le_div₀ (Real.rpow_pos_of_pos (F.ratio_pos u _) Δn).le hr_ge
              ((qn n).2.1 _) hq_le
          linarith
        change F.ratio u (sel (u, ())) ^ Δn / (qn n).1 (sel (u, ())) ≤
          F.ratio u j₁ ^ Δn / (qn n).1 j₁ at hspec
        linarith
      -- Compare `Hfunc` of `pn m` and `qn n` at `sel`
      have hH_le_G : Hfunc (F.singleWeightModel (pn m)) sel <
          GprimeFunc (F.singleWeightModel (qn n)) Δn := by
        rw [← Hfunc_minIndex, Hfunc_singleWeightModel_eq F (pn m) hsel_meas,
          Hfunc_singleWeightModel_eq F (qn n) hsel_meas]
        have hden_neg : ∫ u, Real.log (F.ratio u (sel (u, ()))) ∂F.Q < 0 := by
          have h := integral_log_ratio_comp_neg (F.singleWeightModel (qn n)) hsel_meas
          have heq := integral_P_singleWeightModel F (qn n)
            (Real.measurable_log.comp
              (measurable_ratio_comp (F.singleWeightModel (qn n)) hsel_meas))
          change ∫ r, Real.log ((F.singleWeightModel (qn n)).toMoranIFSFamily.ratio r.1 (sel r))
            ∂(F.singleWeightModel (qn n)).P = ∫ u, Real.log (F.ratio u (sel (u, ()))) ∂F.Q at heq
          rwa [heq] at h
        have hlog_int : ∀ r : ValidProbVec F.K,
            Integrable (fun u ↦ Real.log (r.1 (sel (u, ())))) F.Q := fun r ↦ by
          have hm_r : Measurable (fun u ↦ Real.log (r.1 (sel (u, ())))) :=
            (measurable_of_countable (fun i : Fin F.K ↦ Real.log (r.1 i))).comp
              (hsel_meas.comp (measurable_id.prodMk measurable_const))
          exact Integrable.of_bound hm_r.aestronglyMeasurable
            (∑ i : Fin F.K, |Real.log (r.1 i)|)
            (Eventually.of_forall fun u ↦ by
              rw [Real.norm_eq_abs]
              exact Finset.single_le_sum (f := fun i : Fin F.K ↦ |Real.log (r.1 i)|)
                (fun i _ ↦ abs_nonneg _) (Finset.mem_univ _))
        -- Use uniform positive gap `log((pn m) j) - log((qn n) j)` over finite `j ∉ J`
        have hgap_pos : ∃ c > 0, ∀ u : 𝒜,
            Real.log ((qn n).1 (sel (u, ()))) + c ≤ Real.log ((pn m).1 (sel (u, ()))) := by
          let f_gap : Fin F.K → ℝ := fun j ↦ Real.log ((pn m).1 j) - Real.log ((qn n).1 j)
          have hf_pos : ∀ j ∈ Jc, 0 < f_gap j := fun j hj ↦ by
            have hnotJ : j ∉ J := by
              simp only [J, Jc, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢; exact hj
            have hqn_eq : (qn n).1 j = (pn m).1 j - step := by
              dsimp only [qn]; exact ite_eq_right hnotJ
            exact sub_pos.mpr (Real.log_lt_log ((qn n).2.1 j) (by linarith))
          refine ⟨Jc.inf' hJc_nonempty f_gap, (Finset.lt_inf'_iff hJc_nonempty).mpr hf_pos,
            fun u ↦ ?_⟩
          have hjc : sel (u, ()) ∈ Jc := by
            have hnotJ := hsel_notJ u
            simp only [J, Jc, Finset.mem_filter, Finset.mem_univ, true_and] at hnotJ ⊢
            exact hnotJ
          have hle := Finset.inf'_le f_gap hjc
          dsimp only [f_gap] at hle; linarith
        rcases hgap_pos with ⟨c, hc_pos, hc_le⟩
        have hint_lt : ∫ u, Real.log ((qn n).1 (sel (u, ()))) ∂F.Q <
            ∫ u, Real.log ((pn m).1 (sel (u, ()))) ∂F.Q := by
          have hmono := integral_mono ((hlog_int (qn n)).add (integrable_const c))
            (hlog_int (pn m)) hc_le
          change ∫ u, (Real.log ((qn n).1 (sel (u, ()))) + c) ∂F.Q ≤
            ∫ u, Real.log ((pn m).1 (sel (u, ()))) ∂F.Q at hmono
          rw [integral_add (hlog_int (qn n)) (integrable_const c), integral_const,
            probReal_univ, one_smul] at hmono
          linarith
        rw [show (∫ u, Real.log ((pn m).1 (sel (u, ()))) ∂F.Q) /
              (∫ u, Real.log (F.ratio u (sel (u, ()))) ∂F.Q) =
            (-∫ u, Real.log ((pn m).1 (sel (u, ()))) ∂F.Q) /
              (-∫ u, Real.log (F.ratio u (sel (u, ()))) ∂F.Q) by rw [neg_div_neg_eq],
          show (∫ u, Real.log ((qn n).1 (sel (u, ()))) ∂F.Q) /
              (∫ u, Real.log (F.ratio u (sel (u, ()))) ∂F.Q) =
            (-∫ u, Real.log ((qn n).1 (sel (u, ()))) ∂F.Q) /
              (-∫ u, Real.log (F.ratio u (sel (u, ()))) ∂F.Q) by rw [neg_div_neg_eq]]
        exact div_lt_div_of_pos_right (neg_lt_neg hint_lt) (neg_pos.mpr hden_neg)
      have hΔn_le_H : Δn ≤ Hfunc (F.singleWeightModel (pn m)) sel :=
        infGprime_le_Hfunc (F.singleWeightModel (pn m)) hsel_meas
      have hΔn_lt_G : Δn < GprimeFunc (F.singleWeightModel (qn n)) Δn :=
        lt_of_le_of_lt hΔn_le_H hH_le_G
      exact ((self_lt_GprimeFunc_iff_lt_infGprime (F.singleWeightModel (qn n)) hΔn_pos.le).mp
        hΔn_lt_G).le
    -- Extract a convergent subsequence of `qn` in `[ε, 1 - δ]^K`
    have hbox_q : IsCompact (Set.pi Set.univ (fun _ : Fin F.K ↦ Icc ε (1 - δ))) :=
      isCompact_univ_pi fun _ ↦ isCompact_Icc
    rcases hbox_q.tendsto_subseq (x := fun n ↦ (qn n).1) (fun n j _ ↦ (hqn_props n).1 j) with
      ⟨qbar, hqbar_box, ψ, hψ_mono, hqbar_lim⟩
    have hqbar_sum : ∑ j : Fin F.K, qbar j = 1 := by
      have hsum_lim : Tendsto (fun n ↦ ∑ j : Fin F.K, (qn (ψ n)).1 j) atTop
          (𝓝 (∑ j : Fin F.K, qbar j)) :=
        hcont_sum.continuousAt.tendsto.comp hqbar_lim
      have hsum_one : (fun n ↦ ∑ j : Fin F.K, (qn (ψ n)).1 j) = fun _ ↦ 1 :=
        funext fun n ↦ (qn (ψ n)).2.2
      rw [hsum_one] at hsum_lim
      exact tendsto_nhds_unique hsum_lim tendsto_const_nhds
    let q₀ : ValidProbVec F.K :=
      ⟨qbar, ⟨fun j ↦ lt_of_lt_of_le hε_pos (hqbar_box j (Set.mem_univ _)).1, hqbar_sum⟩⟩
    have hq₀_lim : Tendsto (fun n ↦ qn (ψ n)) atTop (𝓝 q₀) := tendsto_subtype_rng.mpr hqbar_lim
    have hMq_lim : Tendsto (fun n ↦ singleInfGprime F (qn (ψ n))) atTop
        (𝓝 (singleInfGprime F q₀)) :=
      (continuous_singleInfGprime F).continuousAt.tendsto.comp hq₀_lim
    have hMp_lim : Tendsto (fun n ↦ singleInfGprime F (pn (ψ n + N₂))) atTop (𝓝 Δ) :=
      hΔn_lim.comp ((tendsto_add_atTop_nat N₂).comp hψ_mono.tendsto_atTop)
    have hΔ_le : Δ ≤ singleInfGprime F q₀ :=
      le_of_tendsto_of_tendsto hMp_lim hMq_lim (Eventually.of_forall fun n ↦ hqn_ge (ψ n))
    exact ⟨q₀, le_antisymm (le_ciSup (bddAbove_range_singleInfGprime F) q₀) hΔ_le⟩

/-- Full upper interval attainment (`\label{thm:singlefull}`, upper half): for every
`t ≥ ⨅ p, singleSupG F p`, there exists a single valid probability vector `p : ValidProbVec F.K`
with `singleSupG F p = t`. -/
theorem exists_singleSupG_eq_of_ge {t : ℝ}
    (ht : (⨅ p : ValidProbVec F.K, singleSupG F p) ≤ t) :
    ∃ p : ValidProbVec F.K, singleSupG F p = t := by
  rcases exists_singleSupG_eq_iInf F with ⟨p₀, hp₀⟩
  rcases exists_eps_singleSupG_gt F (t + 1) with ⟨ε, hε_pos, hε⟩
  let q_val : ℝ := min (ε / 2) (1 / (F.K : ℝ))
  have hq0 : 0 < q_val := lt_min (half_pos hε_pos) (div_pos zero_lt_one (Nat.cast_pos.mpr F.K_pos))
  have hqK : q_val ≤ 1 / (F.K : ℝ) := min_le_right _ _
  let p₁ : ValidProbVec F.K := equiValidProbVec F.K F.two_le_K hq0 hqK
  have hp₁_lt : p₁.1 ⟨0, F.K_pos⟩ < ε := by
    have h0_ne : (⟨0, F.K_pos⟩ : Fin F.K) ≠ ⟨F.K - 1, Nat.sub_lt F.K_pos zero_lt_one⟩ := by
      intro h
      have hv : (0 : ℕ) = F.K - 1 := congrArg Fin.val h
      have hK := F.two_le_K
      omega
    have hval : p₁.1 ⟨0, F.K_pos⟩ = q_val := ite_eq_right h0_ne
    rw [hval]
    exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self hε_pos)
  have ht_le_p₁ : t ≤ singleSupG F p₁ := by
    have hgt := hε p₁ ⟨⟨0, F.K_pos⟩, hp₁_lt⟩; linarith
  let γ : ℝ → ValidProbVec F.K := fun s ↦
    convexValidProbVec p₀ p₁ (Set.projIcc (0 : ℝ) 1 zero_le_one s).2.1
      (Set.projIcc (0 : ℝ) 1 zero_le_one s).2.2
  have hγ_cont : Continuous γ := by
    refine Continuous.subtype_mk (continuous_pi fun i ↦ ?_) _
    have hproj : Continuous (fun s : ℝ ↦ (Set.projIcc (0 : ℝ) 1 zero_le_one s : ℝ)) :=
      continuous_subtype_val.comp continuous_projIcc
    exact ((continuous_const.sub hproj).mul continuous_const).add (hproj.mul continuous_const)
  have hγ0 : γ 0 = p₀ := by
    ext i
    change (1 - (Set.projIcc (0 : ℝ) 1 zero_le_one 0 : ℝ)) * p₀.1 i +
      (Set.projIcc (0 : ℝ) 1 zero_le_one 0 : ℝ) * p₁.1 i = p₀.1 i
    simp
  have hγ1 : γ 1 = p₁ := by
    ext i
    change (1 - (Set.projIcc (0 : ℝ) 1 zero_le_one 1 : ℝ)) * p₀.1 i +
      (Set.projIcc (0 : ℝ) 1 zero_le_one 1 : ℝ) * p₁.1 i = p₁.1 i
    simp
  have hmem : t ∈ Icc (singleSupG F (γ 0)) (singleSupG F (γ 1)) := by
    rw [hγ0, hγ1, hp₀]; exact ⟨ht, ht_le_p₁⟩
  rcases intermediate_value_Icc zero_le_one
      ((continuous_singleSupG F).comp hγ_cont).continuousOn hmem with
    ⟨s, _, hs_eq⟩
  exact ⟨γ s, hs_eq⟩

/-- Full lower interval attainment (`\label{thm:singlefull}`, lower half): for every
`t' ∈ (0, ⨆ p, singleInfGprime F p]`, there exists a single valid probability vector
`p : ValidProbVec F.K` with `singleInfGprime F p = t'`. -/
theorem exists_singleInfGprime_eq_of_mem_Ioc {t' : ℝ} (ht'0 : 0 < t')
    (ht'_le : t' ≤ ⨆ p : ValidProbVec F.K, singleInfGprime F p) :
    ∃ p : ValidProbVec F.K, singleInfGprime F p = t' := by
  rcases exists_singleInfGprime_eq_iSup F with ⟨q₀, hq₀⟩
  rcases exists_eps_singleInfGprime_lt F (N := 2 / t') (div_pos zero_lt_two ht'0) with
    ⟨ε, hε_pos, hε⟩
  have hK1 : (0 : ℝ) < (F.K : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (F.K : ℝ) := by exact_mod_cast F.two_le_K
    linarith
  let q_val : ℝ := min (ε / (2 * ((F.K : ℝ) - 1))) (1 / (F.K : ℝ))
  have hq0 : 0 < q_val := lt_min (div_pos hε_pos (mul_pos zero_lt_two hK1))
    (div_pos zero_lt_one (Nat.cast_pos.mpr F.K_pos))
  have hqK : q_val ≤ 1 / (F.K : ℝ) := min_le_right _ _
  let q₁ : ValidProbVec F.K := equiValidProbVec F.K F.two_le_K hq0 hqK
  have hq₁_gt : 1 - ε < q₁.1 ⟨F.K - 1, Nat.sub_lt F.K_pos zero_lt_one⟩ := by
    have hval : q₁.1 ⟨F.K - 1, Nat.sub_lt F.K_pos zero_lt_one⟩ = 1 - ((F.K : ℝ) - 1) * q_val := by
      change (if (⟨F.K - 1, Nat.sub_lt F.K_pos zero_lt_one⟩ : Fin F.K) =
          ⟨F.K - 1, Nat.sub_lt F.K_pos zero_lt_one⟩
        then 1 - ((F.K : ℝ) - 1) * q_val else q_val) = _
      simp
    rw [hval]
    have h1 : q_val ≤ ε / (2 * ((F.K : ℝ) - 1)) := min_le_left _ _
    have h2 : ((F.K : ℝ) - 1) * q_val ≤ ε / 2 := by
      have := (le_div_iff₀ (mul_pos zero_lt_two hK1)).mp h1
      linarith
    linarith
  have hq₁_le : singleInfGprime F q₁ ≤ t' := by
    have hlt := hε q₁ ⟨⟨F.K - 1, Nat.sub_lt F.K_pos zero_lt_one⟩, hq₁_gt⟩
    have h1 : 1 / (2 / t') = t' / 2 := by field_simp [ht'0.ne']
    rw [h1] at hlt; linarith
  let γ : ℝ → ValidProbVec F.K := fun s ↦
    convexValidProbVec q₁ q₀ (Set.projIcc (0 : ℝ) 1 zero_le_one s).2.1
      (Set.projIcc (0 : ℝ) 1 zero_le_one s).2.2
  have hγ_cont : Continuous γ := by
    refine Continuous.subtype_mk (continuous_pi fun i ↦ ?_) _
    have hproj : Continuous (fun s : ℝ ↦ (Set.projIcc (0 : ℝ) 1 zero_le_one s : ℝ)) :=
      continuous_subtype_val.comp continuous_projIcc
    exact ((continuous_const.sub hproj).mul continuous_const).add (hproj.mul continuous_const)
  have hγ0 : γ 0 = q₁ := by
    ext i
    change (1 - (Set.projIcc (0 : ℝ) 1 zero_le_one 0 : ℝ)) * q₁.1 i +
      (Set.projIcc (0 : ℝ) 1 zero_le_one 0 : ℝ) * q₀.1 i = q₁.1 i
    simp
  have hγ1 : γ 1 = q₀ := by
    ext i
    change (1 - (Set.projIcc (0 : ℝ) 1 zero_le_one 1 : ℝ)) * q₁.1 i +
      (Set.projIcc (0 : ℝ) 1 zero_le_one 1 : ℝ) * q₀.1 i = q₀.1 i
    simp
  have hmem : t' ∈ Icc (singleInfGprime F (γ 0)) (singleInfGprime F (γ 1)) := by
    rw [hγ0, hγ1, hq₀]; exact ⟨hq₁_le, ht'_le⟩
  rcases intermediate_value_Icc zero_le_one
      ((continuous_singleInfGprime F).comp hγ_cont).continuousOn hmem with
    ⟨s, _, hs_eq⟩
  exact ⟨γ s, hs_eq⟩

end SingleWeightRange

end Papers.arxiv_2604_09899

