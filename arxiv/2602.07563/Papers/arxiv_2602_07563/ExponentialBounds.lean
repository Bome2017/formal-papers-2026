module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Johan Wästlund, "Moment generating
   functions in combinatorial optimization: Bipartite matching", arXiv:2602.07563 (v1),
   https://arxiv.org/abs/2602.07563. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_07563.ExponentialModel
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Independence.Basic
import Mathlib.Tactic
import TauCeti.Probability.Distributions.Exponential.Basic

/-!
# Exponential Limits, Minimum Competition, and Order-Statistic MGF Bounds

Small-$h$ limits for $d = 0$ ghost expectations, exponential minimum competition identities,
two-sided MGF bounds for $t \le 0$ via exponential order statistics, and blow-up at the main pole
$t = mn / k$ for `arXiv:2602.07563v1`.

## Main declarations

- `Papers.arxiv_2602_07563.tendsto_ghostExpectation_zero`,
  `Papers.arxiv_2602_07563.tendsto_mixedGhostExpectation_zero`: $h \to 0^+$ limits at $d = 0$.
- `Papers.arxiv_2602_07563.expMinCompetition_integral`,
  `Papers.arxiv_2602_07563.expMin_integral`,
  `Papers.arxiv_2602_07563.expMinCompetition_integral_eq_mul_integral`,
  `Papers.arxiv_2602_07563.expMinCompetition_measureReal`: winning-index probabilities and
  independence of the minimum value from the winning index for independent exponential variables.
- `Papers.arxiv_2602_07563.one_sub_inv_pow_le_mgf_matchingCostRV`,
  `Papers.arxiv_2602_07563.mgf_matchingCostRV_le_one_sub_div_inv_pow`,
  `Papers.arxiv_2602_07563.not_integrable_exp_main_pole`: two-sided bounds on $F_{k,m,n}(t)$ for
  $t \le 0$ via exponential order statistics and blow-up at $t = mn / k$.

## Source correspondence

- `\label{S:ghost}`, `\label{ghostGenerating}` (`Moments1.tex`, lines 5435–5451, 5773–5784):
  `tendsto_ghostExpectation_zero`, `tendsto_mixedGhostExpectation_zero`.
- `\label{L:forward}` (`Moments1.tex`, lines 5936–5960): `expMinCompetition_integral`,
  `expMin_integral`, `expMinCompetition_integral_eq_mul_integral`, `expMinCompetition_measureReal`.
- `\label{P:polynomialDegrees}`, `\label{C:zeroFree}` (`Moments1.tex`, lines 6059–6063, 6177):
  `one_sub_inv_pow_le_mgf_matchingCostRV`, `mgf_matchingCostRV_le_one_sub_div_inv_pow`,
  `not_integrable_exp_main_pole`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2602_07563

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology

/-! ### Section 1: Small-$h$ Limits for $d = 0$ Ghost Expectations -/

section GhostZeroLimits

private noncomputable def scaleGhost {m n : ℕ} (h : ℝ) (ω : Option (Fin m) × Fin n → ℝ) :
    Option (Fin m) × Fin n → ℝ :=
  fun e ↦ match e.1 with | some _ => ω e | none => h⁻¹ * ω e

private lemma measurable_scaleGhost {m n : ℕ} (h : ℝ) :
    Measurable (scaleGhost (m := m) (n := n) h) := by
  refine measurable_pi_iff.mpr fun ⟨o, _⟩ ↦ ?_
  rcases o with _ | _; · exact (measurable_const_mul h⁻¹).comp (measurable_pi_apply _)
  · exact measurable_pi_apply _

private lemma measurePreserving_scaleGhost {m n : ℕ} {h : ℝ} (hh : 0 < h) :
    MeasurePreserving (scaleGhost h) (ghostCostMeasure m n 1) (ghostCostMeasure m n h) := by
  have (e : Option (Fin m) × Fin n) := isProbabilityMeasure_expMeasure (ghostEdgeRate_pos hh e)
  let step : Option (Fin m) × Fin n → ℝ → ℝ := fun e ↦
    match e.1 with | some _ => id | none => (h⁻¹ * ·)
  have hfn : scaleGhost h = fun (ω : Option (Fin m) × Fin n → ℝ) e ↦ step e (ω e) := by
    ext ω ⟨_ | _, _⟩ <;> rfl
  rw [ghostCostMeasure_def, ghostCostMeasure_def, hfn]
  refine measurePreserving_pi (fun e ↦ expMeasure (ghostEdgeRate m n 1 e))
    (fun e ↦ expMeasure (ghostEdgeRate m n h e)) fun ⟨o, _⟩ ↦ ?_
  rcases o with _ | _
  · have h1 : MeasurePreserving (h⁻¹ * ·) (expMeasure 1) ((expMeasure 1).map (h⁻¹ * ·)) :=
      ⟨measurable_const_mul h⁻¹, rfl⟩
    have heq : (expMeasure 1).map (h⁻¹ * ·) = expMeasure h := by
      rw [TauCeti.Probability.expMeasure_map_const_mul (inv_pos.mpr hh), one_div, inv_inv]
    simpa [step, heq, ghostEdgeRate_def] using h1
  · simp only [step, ghostEdgeRate_def]; exact ⟨measurable_id, Measure.map_id⟩

private def projOrdinary {m n : ℕ} (ω : Option (Fin m) × Fin n → ℝ) : Fin m × Fin n → ℝ :=
  fun e ↦ ω (some e.1, e.2)

private lemma measurePreserving_projOrdinary {m n : ℕ} :
    MeasurePreserving (projOrdinary (m := m) (n := n))
      (ghostCostMeasure m n 1) (edgeCostMeasure m n) := by
  have (e : Option (Fin m) × Fin n) := isProbabilityMeasure_expMeasure (ghostEdgeRate_pos one_pos e)
  have := isProbabilityMeasure_expMeasure one_pos
  let p : Option (Fin m) × Fin n → Prop := fun e ↦ e.1.isSome
  let eOrd : (Fin m × Fin n) ≃ Subtype p :=
    { toFun := fun e ↦ ⟨(some e.1, e.2), rfl⟩
      invFun := fun ⟨⟨o, b⟩, ho⟩ ↦ (Option.get o ho, b)
      left_inv := fun ⟨_, _⟩ ↦ rfl
      right_inv := by rintro ⟨⟨_ | _, _⟩, ho⟩; · simp [p] at ho
                      · rfl }
  have hrate : (fun e : Fin m × Fin n ↦ expMeasure (ghostEdgeRate m n 1 (eOrd e))) =
      fun _ ↦ expMeasure 1 := by ext ⟨_, _⟩; simp [eOrd, ghostEdgeRate_def]
  rw [ghostCostMeasure_def, edgeCostMeasure_def, ← hrate]
  exact measurePreserving_pi_subtype _ p eOrd

private lemma exists_scaleGhost_threshold {m n : ℕ} (hn : 1 ≤ n)
    {ω : Option (Fin m) × Fin n → ℝ} (hω_pos : ∀ e, 0 < ω e) :
    ∃ h₀ : ℝ, 0 < h₀ ∧ ∀ {h : ℝ}, 0 < h → h < h₀ → (∀ e, 0 < scaleGhost h ω e) ∧ ∀ b : Fin n,
        (∑ e : Fin m × Fin n, scaleGhost h ω (some e.1, e.2)) < scaleGhost h ω (none, b) := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩; let S : ℝ := ∑ e : Fin m × Fin n, ω (some e.1, e.2)
  let y_min : ℝ := Finset.univ.inf' Finset.univ_nonempty (fun b : Fin n ↦ ω (none, b))
  have hy_pos : 0 < y_min := (Finset.lt_inf'_iff _).mpr fun b _ ↦ hω_pos (none, b)
  have hS_nn : 0 ≤ S := Finset.sum_nonneg fun _ _ ↦ (hω_pos _).le
  refine ⟨y_min / (S + 1), div_pos hy_pos (by linarith), fun {h} hh hh_lt ↦ ⟨?_, fun b ↦ ?_⟩⟩
  · rintro ⟨_ | _, _⟩; exacts [mul_pos (inv_pos.mpr hh) (hω_pos _), hω_pos _]
  · have hyb : y_min ≤ ω (none, b) := Finset.inf'_le _ (Finset.mem_univ b)
    have h1 : h * (S + 1) < y_min := by
      have := (lt_div_iff₀ (by linarith : (0 : ℝ) < S + 1)).mp hh_lt; linarith
    have h2 : S + 1 < h⁻¹ * y_min := by rw [inv_mul_eq_div, lt_div_iff₀ hh]; linarith
    have h3 : h⁻¹ * y_min ≤ h⁻¹ * ω (none, b) :=
      mul_le_mul_of_nonneg_left hyb (inv_nonneg.mpr hh.le)
    change S < h⁻¹ * ω (none, b); linarith

private lemma small_h_unique_ghost_zero {k m n : ℕ} (hkm : k ≤ m) (hkn : k ≤ n)
    {ω : Option (Fin m) × Fin n → ℝ} (hω_pos : ∀ e, 0 < ω e)
    (hω_uniq : ∀ M₁ ∈ bipartiteKMatchings (Fin m) (Fin n) k,
      ∀ M₂ ∈ bipartiteKMatchings (Fin m) (Fin n) k,
        M₁ ≠ M₂ → matchingCost (projOrdinary ω) M₁ ≠ matchingCost (projOrdinary ω) M₂)
    (hghost_gt : ∀ b : Fin n, (∑ e : Fin m × Fin n, ω (some e.1, e.2)) < ω (none, b)) :
    HasUniqueMinGhostWithCount k m n 0 ω ∧
      ghostCostRV k m n ω = matchingCostRV k m n (projOrdinary ω) := by
  let S : ℝ := ∑ e : Fin m × Fin n, ω (some e.1, e.2)
  have hpos_ω : ∀ e, 0 ≤ ω e := fun e ↦ (hω_pos e).le
  obtain ⟨M₀, hM₀, hmin₀⟩ :=
    exists_isBipartiteKMatching_matchingCost_eq (le_min hkm hkn) (projOrdinary ω)
  let emb : (Fin m × Fin n) ↪ (Option (Fin m) × Fin n) :=
    ⟨fun e ↦ (some e.1, e.2), by rintro ⟨_, _⟩ ⟨_, _⟩ h; simpa using h⟩
  have hemb_apply : ∀ e : Fin m × Fin n, emb e = (some e.1, e.2) := fun _ ↦ rfl
  let M₀_gh := M₀.map emb
  have hcost_M₀ : matchingCost ω M₀_gh = minBipartiteMatchingCost k m n (projOrdinary ω) := by
    rw [← hmin₀, matchingCost_def, matchingCost_def, Finset.sum_map]; rfl
  have hcost_M₀_le_S : matchingCost ω M₀_gh ≤ S := by
    rw [hcost_M₀, ← hmin₀, matchingCost_def]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ ↦ hpos_ω _
  have hstrict : ∀ M' : Finset (Option (Fin m) × Fin n),
      IsGhostKMatching k M' → M' ≠ M₀_gh → matchingCost ω M₀_gh < matchingCost ω M' := by
    intro M' hM' hne'; by_cases hhas_gh : ∃ b : Fin n, (none, b) ∈ M'
    · obtain ⟨b, hb⟩ := hhas_gh; have hge_b : ω (none, b) ≤ matchingCost ω M' := by
        rw [matchingCost_def]; exact Finset.single_le_sum (fun e _ ↦ hpos_ω e) hb
      linarith [hghost_gt b]
    · push Not at hhas_gh
      let M'_ord : Finset (Fin m × Fin n) := Finset.univ.filter fun e ↦ emb e ∈ M'
      have hmap' : M'_ord.map emb = M' := by
        ext ⟨o, b⟩
        simp only [M'_ord, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and, hemb_apply]
        rcases o with _ | a
        · exact ⟨(fun ⟨_, _, h⟩ ↦ nomatch congrArg Prod.fst h), fun h ↦ (hhas_gh b h).elim⟩
        · exact ⟨fun ⟨_, hmem, h⟩ ↦ h ▸ hmem, fun h ↦ ⟨(a, b), h, rfl⟩⟩
      have hM'_ord : IsBipartiteKMatching k M'_ord := by
        rcases (isGhostKMatching_def (A := Fin m) (B := Fin n) k M').mp hM' with ⟨hc', h2', ha'⟩
        refine (isBipartiteKMatching_def k M'_ord).mpr
          ⟨?_, fun e₁ he₁ e₂ he₂ hs1 ↦ ?_, fun e₁ he₁ e₂ he₂ hs2 ↦ ?_⟩
        · have : (M'_ord.map emb).card = k := hmap'.symm ▸ hc'; simpa using this
        · exact emb.injective (ha' _ (Finset.mem_filter.mp he₁).2 _
            (Finset.mem_filter.mp he₂).2 e₁.1 rfl (by rw [hemb_apply, hs1]))
        · exact emb.injective (h2' _ (Finset.mem_filter.mp he₁).2 _
            (Finset.mem_filter.mp he₂).2 hs2)
      have hne_ord : M'_ord ≠ M₀ := fun heq ↦ hne' (hmap'.symm.trans (congrArg _ heq))
      have hcost' : matchingCost ω M' = matchingCost (projOrdinary ω) M'_ord := by
        rw [← hmap', matchingCost_def, matchingCost_def, Finset.sum_map]; rfl
      rw [hcost_M₀, hcost', ← hmin₀]
      refine lt_of_le_of_ne ?_ (hω_uniq M₀ (mem_bipartiteKMatchings.mpr hM₀)
        M'_ord (mem_bipartiteKMatchings.mpr hM'_ord) (Ne.symm hne_ord))
      rw [hmin₀]; exact minBipartiteMatchingCost_le_of_isBipartiteKMatching hM'_ord
  have hgh0 : (ghostEdgeSet M₀_gh).card = 0 := by
    rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]; rintro ⟨_ | _, _⟩ he
    · rcases Finset.mem_map.mp (mem_ghostEdgeSet.mp he).1 with ⟨_, -, h_eq⟩
      exact nomatch congrArg Prod.fst h_eq
    · exact nomatch (mem_ghostEdgeSet.mp he).2
  have hu := hasUniqueMinGhostWithCount_iff_strict.mpr
    ⟨M₀_gh, hM₀.isGhostKMatching_map_some, hgh0, hstrict⟩
  have hmin_gh : matchingCost ω M₀_gh = minGhostMatchingCost k m n ω := by
    obtain ⟨M', hM', hmin'⟩ := exists_isGhostKMatching_matchingCost_eq (m := m) hkn ω
    by_cases h0 : M' = M₀_gh
    · exact h0 ▸ hmin'
    · have :=
        hmin'.trans_le (minGhostMatchingCost_le_of_isGhostKMatching hM₀.isGhostKMatching_map_some)
      linarith [hstrict M' hM' h0]
  exact ⟨hu, by rw [ghostCostRV_def, ← hmin_gh, hcost_M₀, matchingCostRV_def]⟩

private lemma tendsto_ghost_zero_of_indicator {k m n : ℕ} (hkm : k ≤ m) (hkn : k ≤ n) {z : ℂ}
    (hz : z.re ≤ 0) (ind : (Option (Fin m) × Fin n → ℝ) → ℝ)
    (hind_meas : Measurable ind) (hind_nn : ∀ ω, 0 ≤ ind ω) (hind_le : ∀ ω, ind ω ≤ 1)
    (hind_small : ∀ᵐ ω ∂ghostCostMeasure m n 1, (∀ e, 0 < ω e) →
      (∀ M₁ ∈ bipartiteKMatchings (Fin m) (Fin n) k, ∀ M₂ ∈ bipartiteKMatchings (Fin m) (Fin n) k,
          M₁ ≠ M₂ → matchingCost (projOrdinary ω) M₁ ≠ matchingCost (projOrdinary ω) M₂) →
      ∀ᶠ h in 𝓝[>] (0 : ℝ), ind (scaleGhost h ω) = 1) :
    Tendsto (fun h ↦ ∫ ω, Complex.exp (z * (ghostCostRV k m n ω : ℂ)) * (ind ω : ℂ)
      ∂(ghostCostMeasure m n h)) (𝓝[>] 0) (𝓝 (complexMGF k m n z)) := by
  have := isProbabilityMeasure_ghostCostMeasure (m := m) (n := n) one_pos
  have := isProbabilityMeasure_expMeasure one_pos; have hall_ord := ae_pairwise_matchingCost_ne
    (fun _ : Fin m × Fin n ↦ expMeasure 1) (bipartiteKMatchings (Fin m) (Fin n) k)
  rw [← edgeCostMeasure_def] at hall_ord; have hgood := (ae_pos_ghostCostMeasure one_pos).and
    ((measurePreserving_projOrdinary.quasiMeasurePreserving.ae hall_ord).and hind_small)
  have htarget : complexMGF k m n z =
      ∫ ω, Complex.exp (z * (matchingCostRV k m n (projOrdinary ω) : ℂ))
        ∂(ghostCostMeasure m n 1) := by
    have hmp := measurePreserving_projOrdinary (m := m) (n := n); have hae : AEStronglyMeasurable
        (fun c : Fin m × Fin n → ℝ ↦ Complex.exp (z * (matchingCostRV k m n c : ℂ)))
        (edgeCostMeasure m n) :=
      (Complex.continuous_exp.measurable.comp (measurable_const.mul
          (Complex.measurable_ofReal.comp (measurable_matchingCostRV k m n)))).aestronglyMeasurable
    calc complexMGF k m n z
        = ∫ c, Complex.exp (z * (matchingCostRV k m n c : ℂ))
            ∂Measure.map projOrdinary (ghostCostMeasure m n 1) := by rw [complexMGF_def, hmp.map_eq]
      _ = ∫ ω, Complex.exp (z * (matchingCostRV k m n (projOrdinary ω) : ℂ))
            ∂(ghostCostMeasure m n 1) :=
            integral_map hmp.measurable.aemeasurable (hmp.map_eq ▸ hae)
  rw [htarget]
  have hdom_tendsto : Tendsto (fun h : ℝ ↦
      ∫ ω, Complex.exp (z * (ghostCostRV k m n (scaleGhost h ω) : ℂ)) *
        (ind (scaleGhost h ω) : ℂ) ∂(ghostCostMeasure m n 1))
      (𝓝[>] 0)
      (𝓝 (∫ ω, Complex.exp (z * (matchingCostRV k m n (projOrdinary ω) : ℂ))
        ∂(ghostCostMeasure m n 1))) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun _ ↦ (1 : ℝ))
      (eventually_of_mem self_mem_nhdsWithin fun h _ ↦ ((Complex.continuous_exp.measurable.comp
            (measurable_const.mul (Complex.measurable_ofReal.comp
              ((measurable_ghostCostRV k m n).comp (measurable_scaleGhost h))))).mul
          (Complex.measurable_ofReal.comp
            (hind_meas.comp (measurable_scaleGhost h)))).aestronglyMeasurable)
      (eventually_of_mem self_mem_nhdsWithin fun h (hh : 0 < h) ↦ ?_)
      (integrable_const (1 : ℝ)) ?_
    · refine (ae_pos_ghostCostMeasure one_pos).mono fun ω hω ↦ ?_
      have hpos_sc : ∀ e, 0 ≤ scaleGhost h ω e := by
        rintro ⟨_ | _, _⟩; exacts [mul_nonneg (inv_nonneg.mpr hh.le) (hω _).le, (hω _).le]
      rw [ghostCostRV_def]
      exact norm_cexp_mul_indicator_le_one hz (minGhostMatchingCost_nonneg hpos_sc)
        (hind_nn _) (hind_le _)
    · refine hgood.mono fun ω ⟨hω_pos, hω_uniq, hω_ind⟩ ↦ ?_
      by_cases hn0 : n = 0
      · subst n; have hk0 : k = 0 := by omega
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [hω_ind hω_pos hω_uniq] with h hind1
        rw [hk0, matchingCostRV_zero, ghostCostRV_zero]; simp [hind1]
      · obtain ⟨h₀, hh₀, hthresh⟩ := exists_scaleGhost_threshold (by omega : 1 ≤ n) hω_pos
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [Ioo_mem_nhdsGT hh₀, hω_ind hω_pos hω_uniq] with h ⟨hh, hh_lt⟩ hind1
        obtain ⟨hpos_sc, hghost_gt⟩ := hthresh hh hh_lt
        obtain ⟨_, hmin_eq⟩ := small_h_unique_ghost_zero hkm hkn hpos_sc hω_uniq hghost_gt
        have hproj_eq : projOrdinary (scaleGhost h ω) = projOrdinary ω := rfl
        rw [hproj_eq] at hmin_eq; simp [hind1, hmin_eq]
  refine hdom_tendsto.congr' (eventually_of_mem self_mem_nhdsWithin fun h (hh : 0 < h) ↦ ?_)
  have := isProbabilityMeasure_ghostCostMeasure (m := m) (n := n) hh
  have hmp := measurePreserving_scaleGhost (m := m) (n := n) hh; have hae : AEStronglyMeasurable
      (fun ω ↦ Complex.exp (z * (ghostCostRV k m n ω : ℂ)) * (ind ω : ℂ))
      (ghostCostMeasure m n h) :=
    ((Complex.continuous_exp.measurable.comp
        (measurable_const.mul (Complex.measurable_ofReal.comp (measurable_ghostCostRV k m n)))).mul
      (Complex.measurable_ofReal.comp hind_meas)).aestronglyMeasurable
  calc (∫ ω, Complex.exp (z * (ghostCostRV k m n (scaleGhost h ω) : ℂ)) *
        (ind (scaleGhost h ω) : ℂ) ∂(ghostCostMeasure m n 1))
      = ∫ ω, Complex.exp (z * (ghostCostRV k m n ω : ℂ)) * (ind ω : ℂ)
          ∂Measure.map (scaleGhost h) (ghostCostMeasure m n 1) :=
          (integral_map hmp.measurable.aemeasurable (hmp.map_eq ▸ hae)).symm
    _ = ∫ ω, Complex.exp (z * (ghostCostRV k m n ω : ℂ)) * (ind ω : ℂ)
          ∂(ghostCostMeasure m n h) := by rw [hmp.map_eq]

/-- As `h → 0⁺`, `ghostExpectation k m n 0 h z` converges to `complexMGF k m n z` whenever
`k ≤ m`, `k ≤ n`, and `z.re ≤ 0`. -/
theorem tendsto_ghostExpectation_zero {k m n : ℕ} (hkm : k ≤ m) (hkn : k ≤ n) {z : ℂ}
    (hz : z.re ≤ 0) :
    Tendsto (fun h ↦ ghostExpectation k m n 0 h z) (𝓝[>] 0) (𝓝 (complexMGF k m n z)) := by
  simp_rw [ghostExpectation_def]
  refine tendsto_ghost_zero_of_indicator hkm hkn hz (ghostCountIndicator k m n 0)
    (measurable_ghostCountIndicator k m n 0) (ghostCountIndicator_nonneg k m n 0)
    (ghostCountIndicator_le_one k m n 0) (ae_of_all _ fun ω hω_pos hω_uniq ↦ ?_)
  by_cases hn0 : n = 0
  · subst n; have hk0 : k = 0 := by omega
    filter_upwards [self_mem_nhdsWithin] with h _
    have hgh_emp : (ghostEdgeSet (∅ : Finset (Option (Fin m) × Fin 0))).card = 0 :=
      Finset.card_eq_zero.mpr (Finset.eq_empty_of_forall_notMem fun _ he ↦
        Finset.notMem_empty _ (mem_ghostEdgeSet.mp he).1)
    have hu0 : HasUniqueMinGhostWithCount k m 0 0 (scaleGhost h ω) :=
      hasUniqueMinGhostWithCount_iff_strict.mpr ⟨∅, hk0 ▸ isGhostKMatching_empty, hgh_emp,
        fun M' hM' hne ↦ (hne (Finset.card_eq_zero.mp
          (hk0 ▸ ((isGhostKMatching_def k M').mp hM').1))).elim⟩
    rw [ghostCountIndicator_def, Set.indicator_of_mem (show scaleGhost h ω ∈ _ from hu0)]
  · obtain ⟨h₀, hh₀, hthresh⟩ := exists_scaleGhost_threshold (by omega : 1 ≤ n) hω_pos
    filter_upwards [Ioo_mem_nhdsGT hh₀] with h ⟨hh, hh_lt⟩
    obtain ⟨hpos_sc, hghost_gt⟩ := hthresh hh hh_lt
    obtain ⟨hu, _⟩ := small_h_unique_ghost_zero hkm hkn hpos_sc hω_uniq hghost_gt
    rw [ghostCountIndicator_def, Set.indicator_of_mem (show scaleGhost h ω ∈ _ from hu)]

/-- As `h → 0⁺`, `mixedGhostExpectation k m n 0 h z` converges to `complexMGF k m n z` whenever
`1 ≤ k`, `k ≤ m`, `k ≤ n`, and `z.re ≤ 0`. -/
theorem tendsto_mixedGhostExpectation_zero {k m n : ℕ} (hk1 : 1 ≤ k) (hkm : k ≤ m)
    (hkn : k ≤ n) {z : ℂ} (hz : z.re ≤ 0) :
    Tendsto (fun h ↦ mixedGhostExpectation k m n 0 h z) (𝓝[>] 0) (𝓝 (complexMGF k m n z)) := by
  have := isProbabilityMeasure_ghostCostMeasure (m := m) (n := n) one_pos
  have := isProbabilityMeasure_expMeasure one_pos; have hn1 : 1 ≤ n := le_trans hk1 hkn
  have hall_ord2 := ae_pairwise_matchingCost_ne
    (fun _ : Fin m × Fin (n - 1) ↦ expMeasure 1) (bipartiteKMatchings (Fin m) (Fin (n - 1)) (k - 1))
  rw [← edgeCostMeasure_def] at hall_ord2
  have hmp_sub_ord : MeasurePreserving (fun ω ↦ projOrdinary (projSubgraph m n ω))
      (ghostCostMeasure m n 1) (edgeCostMeasure m (n - 1)) :=
    measurePreserving_projOrdinary.comp (measurePreserving_projSubgraph hn1 one_pos)
  simp_rw [mixedGhostExpectation_def]
  refine tendsto_ghost_zero_of_indicator hkm hkn hz (subgraphGhostCountIndicator (k - 1) m n 0)
    (measurable_subgraphGhostCountIndicator (k - 1) m n 0)
    (subgraphGhostCountIndicator_nonneg (k - 1) m n 0)
    (subgraphGhostCountIndicator_le_one (k - 1) m n 0) ?_
  refine (hmp_sub_ord.quasiMeasurePreserving.ae hall_ord2).mono fun ω hω_sub_uniq hω_pos _ ↦ ?_
  obtain ⟨h₀, hh₀, hthresh⟩ := exists_scaleGhost_threshold hn1 hω_pos
  filter_upwards [Ioo_mem_nhdsGT hh₀] with h ⟨hh, hh_lt⟩
  obtain ⟨hpos_sc, hghost_gt⟩ := hthresh hh hh_lt; let sc_sub := projSubgraph m n (scaleGhost h ω)
  have hghost_sub_gt : ∀ b : Fin (n - 1),
      (∑ e : Fin m × Fin (n - 1), sc_sub (some e.1, e.2)) < sc_sub (none, b) := by
    intro b
    let f_inj : (Fin m × Fin (n - 1)) ↪ (Fin m × Fin n) :=
      ⟨fun e ↦ (e.1, ⟨e.2.1, by omega⟩), fun ⟨_, ⟨_, _⟩⟩ ⟨_, ⟨_, _⟩⟩ h ↦ by
        cases congrArg Prod.fst h
        have : _ = _ := congrArg (fun x : Fin m × Fin n ↦ x.2.1) h; subst this; rfl⟩
    have hsum_le : (∑ e : Fin m × Fin (n - 1), sc_sub (some e.1, e.2)) ≤
        ∑ e : Fin m × Fin n, scaleGhost h ω (some e.1, e.2) := by
      have heq_map : (∑ e : Fin m × Fin (n - 1), sc_sub (some e.1, e.2)) =
          ∑ x ∈ Finset.univ.map f_inj, scaleGhost h ω (some x.1, x.2) := by
        rw [Finset.sum_map]; simp only [sc_sub, projSubgraph_def, embedSubgraphGhostEdge_apply]; rfl
      rw [heq_map]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ ↦ (hpos_sc _).le
    have hsc_none : sc_sub (none, b) = scaleGhost h ω (none, ⟨b.1, by omega⟩) := by
      simp [sc_sub, projSubgraph_def, embedSubgraphGhostEdge_apply]
    rw [hsc_none]; exact lt_of_le_of_lt hsum_le (hghost_gt ⟨b.1, by omega⟩)
  have hsub_proj_eq : projOrdinary sc_sub = projOrdinary (projSubgraph m n ω) := by
    ext ⟨_, _⟩
    simp [projOrdinary, sc_sub, projSubgraph_def, embedSubgraphGhostEdge_apply, scaleGhost]
  have huniq_sub' : ∀ M₁ ∈ bipartiteKMatchings (Fin m) (Fin (n - 1)) (k - 1),
      ∀ M₂ ∈ bipartiteKMatchings (Fin m) (Fin (n - 1)) (k - 1),
        M₁ ≠ M₂ → matchingCost (projOrdinary sc_sub) M₁ ≠
          matchingCost (projOrdinary sc_sub) M₂ := by
    rw [hsub_proj_eq]; exact hω_sub_uniq
  obtain ⟨hu_sub, _⟩ := small_h_unique_ghost_zero (by omega) (by omega)
    (fun e ↦ by simp only [sc_sub, projSubgraph_def]; exact hpos_sc _) huniq_sub' hghost_sub_gt
  rw [subgraphGhostCountIndicator_eq_comp_projSubgraph hn1]
  change ghostCountIndicator (k - 1) m (n - 1) 0 sc_sub = 1
  rw [ghostCountIndicator_def, Set.indicator_of_mem (show sc_sub ∈ _ from hu_sub)]

end GhostZeroLimits

/-! ### Section 2: Exponential Minimum Competition -/

section ExponentialCompetition

private lemma exponentialPDFReal_eq_ite (r t : ℝ) :
    exponentialPDFReal r t = if 0 ≤ t then r * Real.exp (-(r * t)) else 0 := by
  rw [exponentialPDFReal, gammaPDFReal]
  simp only [Real.rpow_one, Real.Gamma_one, div_one, sub_self, Real.rpow_zero, mul_one]

private lemma measurableSet_minSector {ι : Type*} [Countable ι] (i₀ : ι) :
    MeasurableSet {x : ι → ℝ | ∀ j, j ≠ i₀ → x i₀ < x j} := by
  have heq : {x : ι → ℝ | ∀ j, j ≠ i₀ → x i₀ < x j} =
      ⋂ (j : ι) (_ : j ≠ i₀), {x : ι → ℝ | x i₀ < x j} := by ext x; simp
  rw [heq]; exact MeasurableSet.iInter fun j ↦ MeasurableSet.iInter fun _ ↦
    measurableSet_lt (measurable_pi_apply i₀) (measurable_pi_apply j)

private lemma ae_eq_sum_minSector {ι : Type*} [Fintype ι] [Nonempty ι] {E : Type*} [AddCommMonoid E]
    (μ : ι → Measure ℝ) [∀ i, IsProbabilityMeasure (μ i)] [∀ i, NullSingletonClass (μ i)]
    (g : (ι → ℝ) → E) :
    ∀ᵐ x ∂Measure.pi μ, g x =
      ∑ i₀ : ι, Set.indicator {x : ι → ℝ | ∀ j, j ≠ i₀ → x i₀ < x j} g x := by
  classical
  refine (ae_pi_pairwise_ne μ).mono fun x hx ↦ ?_
  obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty x
  have hxW : x ∈ {x : ι → ℝ | ∀ j, j ≠ i₀ → x i₀ < x j} := fun j hj ↦
    lt_of_le_of_ne (hi₀ ▸ Finset.inf'_le x (Finset.mem_univ j)) (hx i₀ j hj.symm)
  rw [Finset.sum_eq_single i₀]
  · simp [Set.indicator_of_mem hxW]
  · intro i _ hne; have hnotW : x ∉ {x : ι → ℝ | ∀ j, j ≠ i → x i < x j} := fun hWi ↦
      lt_asymm (hWi i₀ hne.symm) (hxW i hne)
    simp [Set.indicator_of_notMem hnotW]
  · intro hnot; exact (hnot (Finset.mem_univ i₀)).elim

private lemma expMinCompetition_integrable_and_integral {ι : Type*} [Fintype ι]
    {r : ι → ℝ} (hr : ∀ i, 0 < r i) (i₀ : ι) {f : ℝ → ℂ} (hf_meas : Measurable f)
    (hf_int : Integrable f (expMeasure (∑ i, r i))) :
    Integrable (Set.indicator {x : ι → ℝ | ∀ j, j ≠ i₀ → x i₀ < x j}
        (fun x ↦ f (Finset.univ.inf' ⟨i₀, Finset.mem_univ i₀⟩ x)))
      (Measure.pi fun i ↦ expMeasure (r i)) ∧
    (∫ x, Set.indicator {x : ι → ℝ | ∀ j, j ≠ i₀ → x i₀ < x j}
        (fun x ↦ f (Finset.univ.inf' ⟨i₀, Finset.mem_univ i₀⟩ x)) x
      ∂(Measure.pi fun i ↦ expMeasure (r i))) =
      ((r i₀ / ∑ i, r i : ℝ) : ℂ) * ∫ t, f t ∂(expMeasure (∑ i, r i)) := by
  classical
  have hprob : ∀ i, IsProbabilityMeasure (expMeasure (r i)) := fun i ↦
    isProbabilityMeasure_expMeasure (hr i)
  let R : ℝ := ∑ i, r i; have hR : 0 < R := Finset.sum_pos (fun i _ ↦ hr i) ⟨i₀, Finset.mem_univ i₀⟩
  obtain ⟨N, e, k₀, hek₀, hmp⟩ := measure_pi_split_coord (fun i ↦ expMeasure (r i)) i₀
  let Ψ := (MeasurableEquiv.piCongrLeft (fun _ : ι ↦ ℝ) e).symm.trans
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (N + 1) ↦ ℝ) k₀)
  change MeasurePreserving Ψ _ _ at hmp; let r' : Fin N → ℝ := fun j ↦ r (e (k₀.succAbove j))
  let R' : ℝ := ∑ j : Fin N, r' j
  have hR_eq : R = r i₀ + R' := by
    have hsum : R = ∑ k : Fin (N + 1), r (e k) := (Equiv.sum_comp e r).symm
    rw [hsum, Fin.sum_univ_succAbove _ k₀, hek₀]
  let S : Set (ℝ × (Fin N → ℝ)) := {q | ∀ j : Fin N, q.1 < q.2 j}
  have hSm : MeasurableSet S := by
    have : S = ⋂ j : Fin N, {q : ℝ × (Fin N → ℝ) | q.1 < q.2 j} := by ext q; simp [S]
    rw [this]; exact MeasurableSet.iInter fun j ↦
      measurableSet_lt measurable_fst ((measurable_pi_apply j).comp measurable_snd)
  let g : ℝ × (Fin N → ℝ) → ℂ := Set.indicator S (fun q ↦ f q.1)
  have hg_meas : Measurable g := (hf_meas.comp measurable_fst).indicator hSm
  have hΨ_fst : ∀ x : ι → ℝ, (Ψ x).1 = x i₀ := fun x ↦ by
    simp [Ψ, ← hek₀, MeasurableEquiv.piFinSuccAbove, MeasurableEquiv.piCongrLeft,
      Equiv.piCongrLeft, Fin.insertNthEquiv]
  have hΨ_snd : ∀ (x : ι → ℝ) (j : Fin N), (Ψ x).2 j = x (e (k₀.succAbove j)) := fun x j ↦ by
    simp [Ψ, MeasurableEquiv.piFinSuccAbove]; rfl
  have hcomp_g : (Set.indicator {x : ι → ℝ | ∀ j, j ≠ i₀ → x i₀ < x j}
      (fun x ↦ f (Finset.univ.inf' ⟨i₀, Finset.mem_univ i₀⟩ x))) = g ∘ Ψ := by
    ext x; dsimp only [Function.comp_apply]
    have hx_mem : x ∈ {x : ι → ℝ | ∀ j, j ≠ i₀ → x i₀ < x j} ↔ Ψ x ∈ S := by
      simp only [Set.mem_ofPred_eq, S, hΨ_fst, hΨ_snd]
      refine ⟨fun h j ↦ h _ (fun heq ↦ Fin.succAbove_ne k₀ j (e.injective (heq.trans hek₀.symm))),
        fun h i hi ↦ ?_⟩
      obtain ⟨j, hj⟩ := Fin.exists_succAbove_eq fun h0 : e.symm i = k₀ ↦
        hi (by rw [← hek₀, ← h0, e.apply_symm_apply])
      simpa [hj, e.apply_symm_apply] using h j
    by_cases hx : x ∈ {x : ι → ℝ | ∀ j, j ≠ i₀ → x i₀ < x j}
    · let hneU : (Finset.univ : Finset ι).Nonempty := ⟨i₀, Finset.mem_univ i₀⟩
      have hinf : Finset.univ.inf' hneU x = (Ψ x).1 := by
        rw [hΨ_fst]; refine le_antisymm (Finset.inf'_le x (Finset.mem_univ i₀)) ?_
        rw [Finset.le_inf'_iff]; intro j _; by_cases hj : j = i₀
        · subst hj; exact le_rfl
        · exact (hx j hj).le
      dsimp only [g]; rw [Set.indicator_of_mem hx, Set.indicator_of_mem (hx_mem.mp hx), hinf]
    · dsimp only [g]; rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem (mt hx_mem.mpr hx)]
  have hslice_meas : ∀ t : ℝ, (Measure.pi fun j : Fin N ↦ expMeasure (r' j)).real
      {y : Fin N → ℝ | ∀ j : Fin N, t < y j} = if 0 ≤ t then Real.exp (-(R' * t)) else 1 := by
    intro t
    have hpi_eq : {y : Fin N → ℝ | ∀ j : Fin N, t < y j} =
        Set.univ.pi (fun _ : Fin N ↦ Set.Ioi t) := by
      ext y; simp
    rw [hpi_eq, Measure.real, Measure.pi_pi]
    have hprod_fin : ∏ j : Fin N, (expMeasure (r' j)) (Set.Ioi t) =
        ENNReal.ofReal (∏ j : Fin N, (expMeasure (r' j)).real (Set.Ioi t)) := by
      rw [ENNReal.ofReal_prod_of_nonneg (fun _ _ ↦ measureReal_nonneg)]
      exact Finset.prod_congr rfl fun j _ ↦ (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm
    have hr' : ∀ j : Fin N, 0 < r' j := fun j ↦ hr _
    rw [hprod_fin, ENNReal.toReal_ofReal (Finset.prod_nonneg fun _ _ ↦ measureReal_nonneg)]
    simp_rw [TauCeti.Probability.measureReal_Ioi_expMeasure (hr' _)]; by_cases ht : 0 ≤ t
    · simp only [ht, ↓reduceIte, ← Real.exp_sum]; congr 1
      rw [Finset.sum_neg_distrib, ← Finset.sum_mul]
    · simp [ht]
  have hslice_set : ∀ t : ℝ, MeasurableSet {y : Fin N → ℝ | ∀ j : Fin N, t < y j} := fun t ↦ by
    have : {y : Fin N → ℝ | ∀ j : Fin N, t < y j} = ⋂ j : Fin N, {y : Fin N → ℝ | t < y j} := by
      ext y; simp
    rw [this]
    exact MeasurableSet.iInter fun j ↦ measurableSet_lt measurable_const (measurable_pi_apply j)
  have hinner_int : ∀ t : ℝ, ∫ y, g (t, y) ∂(Measure.pi fun j : Fin N ↦ expMeasure (r' j)) =
      (if 0 ≤ t then Real.exp (-(R' * t)) else 1) • f t := fun t ↦ by
    have hgt : (fun y ↦ g (t, y)) =
        Set.indicator {y : Fin N → ℝ | ∀ j : Fin N, t < y j} (fun _ ↦ f t) := by
      ext y; simp only [g, S, Set.indicator_apply, Set.mem_ofPred_eq]
    rw [hgt, integral_indicator_const (f t) (hslice_set t), hslice_meas t]
  have hinner_norm : ∀ t : ℝ, ∫ y, ‖g (t, y)‖ ∂(Measure.pi fun j : Fin N ↦ expMeasure (r' j)) =
      (if 0 ≤ t then Real.exp (-(R' * t)) else 1) * ‖f t‖ := fun t ↦ by
    have hgt : (fun y ↦ ‖g (t, y)‖) =
        Set.indicator {y : Fin N → ℝ | ∀ j : Fin N, t < y j} (fun _ ↦ ‖f t‖) := by
      ext y; simp only [g, S, Set.indicator_apply, Set.mem_ofPred_eq]; split_ifs <;> simp
    rw [hgt, integral_indicator_const ‖f t‖ (hslice_set t), hslice_meas t, smul_eq_mul]
  have hpdf_rel : ∀ t : ℝ,
      exponentialPDFReal (r i₀) t * (if 0 ≤ t then Real.exp (-(R' * t)) else 1) =
        (r i₀ / R) * exponentialPDFReal R t := by
    intro t; simp only [exponentialPDFReal_eq_ite]; by_cases ht : 0 ≤ t
    · simp only [ht, ↓reduceIte]
      have hexp : Real.exp (-(r i₀ * t)) * Real.exp (-(R' * t)) = Real.exp (-(R * t)) := by
        rw [← Real.exp_add, hR_eq]; congr 1; ring
      calc r i₀ * Real.exp (-(r i₀ * t)) * Real.exp (-(R' * t))
          = r i₀ * (Real.exp (-(r i₀ * t)) * Real.exp (-(R' * t))) := by ring
        _ = r i₀ * Real.exp (-(R * t)) := by rw [hexp]
        _ = (r i₀ / R) * (R * Real.exp (-(R * t))) := by field_simp [hR.ne']
    · simp [ht]
  have hg_int : Integrable g
      ((expMeasure (r i₀)).prod (Measure.pi fun j : Fin N ↦ expMeasure (r' j))) := by
    rw [integrable_prod_iff hg_meas.aestronglyMeasurable]; refine ⟨ae_of_all _ fun t ↦ ?_, ?_⟩
    · have : (fun y ↦ g (t, y)) =
          Set.indicator {y : Fin N → ℝ | ∀ j : Fin N, t < y j} (fun _ ↦ f t) := by
        ext y; simp [g, S, Set.indicator_apply]
      rw [this]; exact (integrable_const (f t)).indicator (hslice_set t)
    · rw [TauCeti.Probability.integrable_expMeasure_iff (hr i₀)]
      have hfR_norm : Integrable (fun t ↦ exponentialPDFReal R t * ‖f t‖) volume := by
        have h1 := (TauCeti.Probability.integrable_expMeasure_iff hR).mp hf_int
        simpa [norm_smul, Real.norm_eq_abs,
          abs_of_nonneg (exponentialPDFReal_nonneg hR _)] using h1.norm
      have heq_fn : (fun t ↦ exponentialPDFReal (r i₀) t •
          ∫ y, ‖g (t, y)‖ ∂(Measure.pi fun j : Fin N ↦ expMeasure (r' j))) =
          fun t ↦ (r i₀ / R) * (exponentialPDFReal R t * ‖f t‖) := by
        ext t; rw [hinner_norm t, smul_eq_mul, ← mul_assoc, hpdf_rel t, mul_assoc]
      rw [heq_fn]; exact hfR_norm.const_mul (r i₀ / R)
  have hg_int' : Integrable g
      ((expMeasure (r i₀)).prod (Measure.pi fun j ↦ expMeasure (r (e (k₀.succAbove j))))) := hg_int
  have hae_g : AEStronglyMeasurable g (Measure.map Ψ (Measure.pi fun i ↦ expMeasure (r i))) := by
    rw [hmp.map_eq]; exact hg_meas.aestronglyMeasurable
  have hcomp_int : Integrable (Set.indicator {x : ι → ℝ | ∀ j, j ≠ i₀ → x i₀ < x j}
      (fun x ↦ f (Finset.univ.inf' ⟨i₀, Finset.mem_univ i₀⟩ x)))
      (Measure.pi fun i ↦ expMeasure (r i)) := by
    rw [hcomp_g]; exact (integrable_map_measure hae_g hmp.measurable.aemeasurable).mp
      (by rw [hmp.map_eq]; exact hg_int')
  refine ⟨hcomp_int, ?_⟩; rw [hcomp_g]; dsimp only [Function.comp_apply]
  rw [← integral_map hmp.measurable.aemeasurable hae_g, hmp.map_eq, integral_prod g hg_int']
  change (∫ t, ∫ y, g (t, y) ∂(Measure.pi fun j : Fin N ↦ expMeasure (r' j))
    ∂(expMeasure (r i₀))) = _
  simp_rw [hinner_int]; rw [TauCeti.Probability.integral_expMeasure_eq (hr i₀),
    TauCeti.Probability.integral_expMeasure_eq hR, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun t ↦ ?_); dsimp only
  rw [Complex.real_smul, Complex.real_smul, Complex.real_smul, ← mul_assoc, ← Complex.ofReal_mul,
    hpdf_rel t, Complex.ofReal_mul]; ring

/-- **Exponential minimum competition identity**: for independent $X_i \sim \mathrm{Exp}(r_i)$
($r_i > 0$) indexed by a finite type $\iota$, $i_0 \in \iota$, and measurable
$f : \mathbb{R} \to \mathbb{C}$ integrable against $\mathrm{Exp}(\sum_i r_i)$,
$$\mathbb{E}\left[\mathbf{1}_{\{X_{i_0} < \min_{j \neq i_0} X_j\}} f\!\left(\min_i X_i\right)\right]
  = \frac{r_{i_0}}{\sum_i r_i} \int f(t)\,d\mathrm{Exp}\!\left(\sum_i r_i\right)(t).$$ -/
theorem expMinCompetition_integral {ι : Type*} [Fintype ι] {r : ι → ℝ} (hr : ∀ i, 0 < r i)
    (i₀ : ι) {f : ℝ → ℂ} (hf_meas : Measurable f)
    (hf_int : Integrable f (expMeasure (∑ i, r i))) :
    (∫ x, Set.indicator {x : ι → ℝ | ∀ j, j ≠ i₀ → x i₀ < x j}
        (fun x ↦ f (Finset.univ.inf' ⟨i₀, Finset.mem_univ i₀⟩ x)) x
      ∂(Measure.pi fun i ↦ expMeasure (r i))) =
      ((r i₀ / ∑ i, r i : ℝ) : ℂ) * ∫ t, f t ∂(expMeasure (∑ i, r i)) :=
  (expMinCompetition_integrable_and_integral hr i₀ hf_meas hf_int).2

/-- Total minimum law: $\mathbb{E}[f(\min_i X_i)] = \int f(t)\,d\mathrm{Exp}(\sum_i r_i)(t)$. -/
theorem expMin_integral {ι : Type*} [Fintype ι] [Nonempty ι] {r : ι → ℝ} (hr : ∀ i, 0 < r i)
    {f : ℝ → ℂ} (hf_meas : Measurable f) (hf_int : Integrable f (expMeasure (∑ i, r i))) :
    (∫ x, f (Finset.univ.inf' Finset.univ_nonempty x) ∂(Measure.pi fun i ↦ expMeasure (r i))) =
      ∫ t, f t ∂(expMeasure (∑ i, r i)) := by
  have hprob : ∀ i, IsProbabilityMeasure (expMeasure (r i)) := fun i ↦
    isProbabilityMeasure_expMeasure (hr i)
  let R : ℝ := ∑ i, r i; have hR : 0 < R := Finset.sum_pos (fun i _ ↦ hr i) Finset.univ_nonempty
  calc (∫ x, f (Finset.univ.inf' Finset.univ_nonempty x)
        ∂(Measure.pi fun i ↦ expMeasure (r i)))
      = ∫ x, ∑ i₀ : ι, Set.indicator {x : ι → ℝ | ∀ j, j ≠ i₀ → x i₀ < x j}
          (fun x ↦ f (Finset.univ.inf' Finset.univ_nonempty x)) x
          ∂(Measure.pi fun i ↦ expMeasure (r i)) :=
          integral_congr_ae (ae_eq_sum_minSector (fun i ↦ expMeasure (r i)) _)
    _ = ∑ i₀ : ι, ∫ x, Set.indicator {x : ι → ℝ | ∀ j, j ≠ i₀ → x i₀ < x j}
          (fun x ↦ f (Finset.univ.inf' Finset.univ_nonempty x)) x
          ∂(Measure.pi fun i ↦ expMeasure (r i)) :=
          integral_finsetSum Finset.univ fun i₀ _ ↦
            (expMinCompetition_integrable_and_integral hr i₀ hf_meas hf_int).1
    _ = ∑ i₀ : ι, ((r i₀ / R : ℝ) : ℂ) * ∫ t, f t ∂(expMeasure R) :=
          Finset.sum_congr rfl fun i₀ _ ↦ expMinCompetition_integral hr i₀ hf_meas hf_int
    _ = ((∑ i₀ : ι, r i₀) / R : ℝ) * ∫ t, f t ∂(expMeasure R) := by
          rw [← Finset.sum_mul, ← Complex.ofReal_sum]; congr 2; rw [Finset.sum_div]
    _ = ∫ t, f t ∂(expMeasure R) := by rw [div_self hR.ne', Complex.ofReal_one, one_mul]

/-- Independence of the minimum value from the winning index in exponential competition. -/
theorem expMinCompetition_integral_eq_mul_integral {ι : Type*} [Fintype ι] [Nonempty ι]
    {r : ι → ℝ} (hr : ∀ i, 0 < r i) (i₀ : ι) {f : ℝ → ℂ} (hf_meas : Measurable f)
    (hf_int : Integrable f (expMeasure (∑ i, r i))) :
    (∫ x, Set.indicator {x : ι → ℝ | ∀ j, j ≠ i₀ → x i₀ < x j}
        (fun x ↦ f (Finset.univ.inf' Finset.univ_nonempty x)) x
      ∂(Measure.pi fun i ↦ expMeasure (r i))) =
      ((r i₀ / ∑ i, r i : ℝ) : ℂ) * ∫ x, f (Finset.univ.inf' Finset.univ_nonempty x)
          ∂(Measure.pi fun i ↦ expMeasure (r i)) := by
  rw [expMinCompetition_integral hr i₀ hf_meas hf_int, expMin_integral hr hf_meas hf_int]

/-- Winning probability formula: for independent $X_i \sim \mathrm{Exp}(r_i)$ ($r_i > 0$),
$\mathbb{P}(X_{i_0} < \min_{j \neq i_0} X_j) = r_{i_0} / \sum_i r_i$. -/
theorem expMinCompetition_measureReal {ι : Type*} [Fintype ι] {r : ι → ℝ} (hr : ∀ i, 0 < r i)
    (i₀ : ι) :
    (Measure.pi fun i ↦ expMeasure (r i)).real {x : ι → ℝ | ∀ j, j ≠ i₀ → x i₀ < x j} =
      r i₀ / ∑ i, r i := by
  have hprob : ∀ i, IsProbabilityMeasure (expMeasure (r i)) := fun i ↦
    isProbabilityMeasure_expMeasure (hr i)
  let R : ℝ := ∑ i, r i; have hR : 0 < R := Finset.sum_pos (fun i _ ↦ hr i) ⟨i₀, Finset.mem_univ i₀⟩
  have := isProbabilityMeasure_expMeasure hR
  have h := expMinCompetition_integral hr i₀ (f := fun _ ↦ (1 : ℂ)) measurable_const
    (integrable_const (1 : ℂ))
  rw [integral_indicator_const (1 : ℂ) (measurableSet_minSector i₀), integral_const, probReal_univ,
    one_smul, mul_one, Complex.real_smul, mul_one] at h
  exact Complex.ofReal_injective h

end ExponentialCompetition

/-! ### Section 3: Order-Statistic MGF Bounds and Main-Pole Blow-Up (`t = mn / k`) -/

section MGFBoundsAndPole

/-- **Lower bound on $F_{k,m,n}(t)$ for $t \le 0$**: comparing $C_{k,m,n}$ with a fixed diagonal
$k$-matching of $k$ independent $\mathrm{Exp}(1)$ edges yields $(1 - t)^{-k} \le F_{k,m,n}(t)$. -/
theorem one_sub_inv_pow_le_mgf_matchingCostRV {k m n : ℕ} (hkm : k ≤ m) (hkn : k ≤ n)
    {t : ℝ} (ht : t ≤ 0) :
    (1 - t)⁻¹ ^ k ≤ mgf (matchingCostRV k m n) (edgeCostMeasure m n) t := by
  have := isProbabilityMeasure_expMeasure one_pos
  let emb : Fin k ↪ Fin m × Fin n := ⟨fun i ↦ (Fin.castLE hkm i, Fin.castLE hkn i),
      fun _ _ h ↦ Fin.castLE_injective hkm (congrArg Prod.fst h)⟩
  let s : Finset (Fin m × Fin n) := Finset.univ.map emb
  let D : (Fin m × Fin n → ℝ) → ℝ := ∑ e ∈ s, fun ω ↦ ω e
  have hle_ae : ∀ᵐ ω ∂edgeCostMeasure m n, matchingCostRV k m n ω ≤ D ω := by
    refine ae_of_all _ fun ω ↦ ?_
    have hdiag := minBipartiteMatchingCost_le_diag_sum hkm hkn ω
    rw [matchingCostRV_def]; refine hdiag.trans_eq ?_
    rw [show D ω = ∑ e ∈ s, ω e by simp [D, Finset.sum_apply], Finset.sum_map]; rfl
  have hindep : iIndepFun (fun (e : Fin m × Fin n) (ω : Fin m × Fin n → ℝ) ↦ ω e)
      (edgeCostMeasure m n) := by
    rw [edgeCostMeasure_def]; exact iIndepFun_pi fun _ ↦ aemeasurable_id
  have hmgf_e : ∀ e : Fin m × Fin n,
      mgf (fun ω : Fin m × Fin n → ℝ ↦ ω e) (edgeCostMeasure m n) t = (1 - t)⁻¹ := by
    intro e; have hmp := measurePreserving_eval (fun _ : Fin m × Fin n ↦ expMeasure 1) e
    have hae : AEStronglyMeasurable (fun x : ℝ ↦ Real.exp (t * x)) (expMeasure 1) :=
      (Real.continuous_exp.measurable.comp
        (measurable_const.mul measurable_id)).aestronglyMeasurable
    calc mgf (fun ω : Fin m × Fin n → ℝ ↦ ω e) (edgeCostMeasure m n) t
        = ∫ x, Real.exp (t * x) ∂Measure.map (Function.eval e) (edgeCostMeasure m n) := by
            rw [mgf, edgeCostMeasure_def]
            exact (integral_map hmp.measurable.aemeasurable (hmp.map_eq ▸ hae)).symm
      _ = ∫ x, Real.exp (t * x) ∂expMeasure 1 := by rw [edgeCostMeasure_def, hmp.map_eq]
      _ = (1 - t)⁻¹ := by
            have h := TauCeti.Probability.mgf_id_expMeasure one_pos (by linarith : t < 1)
            rw [mgf, one_div] at h; simpa using h
  have hmgf_D : mgf D (edgeCostMeasure m n) t = (1 - t)⁻¹ ^ k := by
    rw [hindep.mgf_sum (fun e ↦ measurable_pi_apply e) s]; simp_rw [hmgf_e]; simp [s]
  rw [← hmgf_D]; exact mgf_anti_of_nonpos hle_ae ht (integrable_exp_matchingCostRV_of_nonpos ht)

private noncomputable def kthOrderStat {N : ℕ} (k : ℕ) (x : Fin N → ℝ) : ℝ :=
  if hk : 1 ≤ k ∧ k ≤ N then (Finset.univ.powersetCard k).inf'
      (Finset.powersetCard_nonempty.mpr (by rw [Finset.card_univ, Fintype.card_fin]; exact hk.2))
      (fun S ↦ if hS : S.Nonempty then S.sup' hS x else 0)
  else 0

private lemma kthOrderStat_zero {N : ℕ} (x : Fin N → ℝ) : kthOrderStat 0 x = 0 := by
  simp [kthOrderStat]

private lemma kthOrderStat_nonneg {N : ℕ} (k : ℕ) {x : Fin N → ℝ} (hx : ∀ i, 0 ≤ x i) :
    0 ≤ kthOrderStat k x := by
  rw [kthOrderStat]; split_ifs with hk
  · rw [Finset.le_inf'_iff]; intro S _; split_ifs with hS
    · obtain ⟨i, hi⟩ := hS; exact (hx i).trans (Finset.le_sup' x hi)
    · exact le_rfl
  · exact le_rfl

private lemma measurable_kthOrderStat {N : ℕ} (k : ℕ) : Measurable (kthOrderStat (N := N) k) := by
  have hcont : Continuous (kthOrderStat (N := N) k) := by
    rw [show kthOrderStat (N := N) k = fun x ↦ kthOrderStat k x from rfl]; simp_rw [kthOrderStat]
    by_cases hk : 1 ≤ k ∧ k ≤ N
    · simp only [hk]
      refine Continuous.finset_inf'_apply
        (Finset.powersetCard_nonempty.mpr (by rw [Finset.card_univ, Fintype.card_fin]; exact hk.2))
        fun S _ ↦ ?_
      by_cases hS : S.Nonempty
      · simp only [hS, ↓reduceDIte]
        exact Continuous.finset_sup'_apply _ fun i _ ↦ continuous_apply i
      · simp only [hS, ↓reduceDIte]; exact continuous_const
    · simp only [hk]; exact continuous_const
  exact hcont.measurable

private lemma kthOrderStat_succ_sector {N k : ℕ} (hk : k + 1 ≤ N + 1) (i₀ : Fin (N + 1))
    {x : Fin (N + 1) → ℝ} (hmin : ∀ j : Fin (N + 1), j ≠ i₀ → x i₀ < x j) :
    kthOrderStat (k + 1) x = x i₀ + kthOrderStat k (fun j : Fin N ↦ x (i₀.succAbove j) - x i₀) := by
  by_cases hk0 : k = 0
  · subst hk0; rw [kthOrderStat_zero, add_zero, kthOrderStat]; split_ifs with h1
    · apply le_antisymm
      · refine (Finset.inf'_le (fun S : Finset (Fin (N + 1)) ↦
          if hS : S.Nonempty then S.sup' hS x else 0) (Finset.mem_powersetCard.mpr
          ⟨Finset.subset_univ {i₀}, Finset.card_singleton i₀⟩)).trans_eq ?_; simp
      · rw [Finset.le_inf'_iff]; intro S hS
        obtain ⟨j, rfl⟩ := Finset.card_eq_one.mp (Finset.mem_powersetCard.mp hS).2
        simp only [Finset.singleton_nonempty, ↓reduceDIte, Finset.sup'_singleton]
        by_cases hji : j = i₀
        · subst hji; exact le_rfl
        · exact (hmin j hji).le
    · exact (h1 ⟨le_rfl, hk⟩).elim
  · have hk1 : 1 ≤ k := by omega
    let y : Fin N → ℝ := fun j ↦ x (i₀.succAbove j) - x i₀
    let emb : Fin N ↪ Fin (N + 1) := ⟨i₀.succAbove, Fin.succAbove_right_injective⟩
    let liftS : Finset (Fin N) → Finset (Fin (N + 1)) := fun T ↦ insert i₀ (T.map emb)
    have hlift_card : ∀ T : Finset (Fin N), T.card = k → (liftS T).card = k + 1 := fun T hT ↦ by
      have hnot : i₀ ∉ T.map emb := by
        simp only [Finset.mem_map]; rintro ⟨j, -, hj⟩; exact Fin.succAbove_ne i₀ j hj
      rw [Finset.card_insert_of_notMem hnot, Finset.card_map, hT]
    have hlift_sup : ∀ T : Finset (Fin N), ∀ (hL : (liftS T).Nonempty) (hT : T.Nonempty),
          (liftS T).sup' hL x = x i₀ + T.sup' hT y := by
      intro T hL hT; obtain ⟨j₀, hj₀⟩ := hT; let hT' : T.Nonempty := ⟨j₀, hj₀⟩; apply le_antisymm
      · rw [Finset.sup'_le_iff]; intro j hj; rcases Finset.mem_insert.mp hj with hji | hjT
        · rw [hji]; have hy0 : 0 ≤ y j₀ := sub_nonneg.mpr (hmin _ (Fin.succAbove_ne i₀ j₀)).le
          linarith [Finset.le_sup' y hj₀]
        · rcases Finset.mem_map.mp hjT with ⟨j', hj'T, rfl⟩; have hle := Finset.le_sup' y hj'T
          change x (i₀.succAbove j') ≤ x i₀ + T.sup' hT' y; dsimp only [y] at hle; linarith
      · have hsup_y : T.sup' hT' y ≤ (liftS T).sup' hL x - x i₀ := by
          rw [Finset.sup'_le_iff]; intro j hj; have := Finset.le_sup' x
            (Finset.mem_insert_of_mem (Finset.mem_map.mpr ⟨j, hj, rfl⟩) : i₀.succAbove j ∈ liftS T)
          dsimp only [y]; linarith
        linarith
    rw [kthOrderStat, kthOrderStat]; split_ifs with h1 h2
    · apply le_antisymm
      · rw [← sub_le_iff_le_add', Finset.le_inf'_iff]; intro T hT
        have hTc : T.card = k := (Finset.mem_powersetCard.mp hT).2
        have hTne : T.Nonempty := Finset.card_pos.mp (by omega)
        have hLne : (liftS T).Nonempty := Finset.insert_nonempty _ _
        have hmemL : liftS T ∈ Finset.univ.powersetCard (k + 1) :=
          Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hlift_card T hTc⟩
        rw [sub_le_iff_le_add']
        refine (Finset.inf'_le (fun S : Finset (Fin (N + 1)) ↦
          if hS : S.Nonempty then S.sup' hS x else 0) hmemL).trans_eq ?_
        simp only [hLne, hTne, ↓reduceDIte]; exact hlift_sup T hLne hTne
      · rw [Finset.le_inf'_iff]; intro S hS
        have hSc : S.card = k + 1 := (Finset.mem_powersetCard.mp hS).2
        have hSne : S.Nonempty := Finset.card_pos.mp (by omega)
        let T : Finset (Fin N) := Finset.univ.filter fun j : Fin N ↦ i₀.succAbove j ∈ S
        have hT_card_ge : k ≤ T.card := by
          have hmap_eq : T.map emb = S.erase i₀ := by
            ext z; simp only [T, emb, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
              Function.Embedding.coeFn_mk, Finset.mem_erase]
            refine ⟨fun ⟨j, hjS, hj⟩ ↦ hj ▸ ⟨Fin.succAbove_ne i₀ j, hjS⟩, fun ⟨hjne, hjS⟩ ↦ ?_⟩
            obtain ⟨j, hj⟩ := Fin.exists_succAbove_eq hjne; exact ⟨j, hj ▸ hjS, hj⟩
          have h1 : (S.erase i₀).card = T.card := by rw [← hmap_eq, Finset.card_map]
          have h2 : S.card - 1 ≤ (S.erase i₀).card := Finset.pred_card_le_card_erase; omega
        obtain ⟨T₀, hT₀T, hT₀c⟩ := Finset.exists_subset_card_eq hT_card_ge
        have hT₀ne : T₀.Nonempty := Finset.card_pos.mp (by omega)
        have hT₀_mem : T₀ ∈ Finset.univ.powersetCard k :=
          Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hT₀c⟩
        have hk_step : x i₀ + T₀.sup' hT₀ne y ≤ S.sup' hSne x := by
          have h2 : T₀.sup' hT₀ne y ≤ S.sup' hSne x - x i₀ := by
            rw [Finset.sup'_le_iff]; intro w hw
            have := Finset.le_sup' x (Finset.mem_filter.mp (hT₀T hw)).2; dsimp only [y]; linarith
          linarith
        have hinf_le := Finset.inf'_le (fun U ↦ if hU : U.Nonempty then U.sup' hU y else 0) hT₀_mem
        simp only [hT₀ne, hSne, ↓reduceDIte] at hinf_le ⊢; linarith
    · exact (h2 ⟨hk1, by omega⟩).elim
    · exact (h1 ⟨by omega, hk⟩).elim
    · exact (h1 ⟨by omega, hk⟩).elim

private lemma integrable_exp_kthOrderStat {N : ℕ} (k : ℕ) {t : ℝ} (ht : t ≤ 0) :
    Integrable (fun x : Fin N → ℝ ↦ Real.exp (t * kthOrderStat k x))
      (Measure.pi fun _ : Fin N ↦ expMeasure 1) := by
  have := isProbabilityMeasure_expMeasure one_pos
  have hmeas : AEStronglyMeasurable (fun x : Fin N → ℝ ↦ Real.exp (t * kthOrderStat k x))
      (Measure.pi fun _ : Fin N ↦ expMeasure 1) :=
    (Real.continuous_exp.measurable.comp
      (measurable_const.mul (measurable_kthOrderStat k))).aestronglyMeasurable
  refine Integrable.of_bound hmeas 1 ((ae_pos_pi_exp fun _ : Fin N ↦ one_pos).mono fun x hx ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]; exact Real.exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg ht (kthOrderStat_nonneg k fun i ↦ (hx i).le))

private lemma integral_exp_kthOrderStat_succ {N k : ℕ} (hk : k + 1 ≤ N + 1) {t : ℝ} (ht : t ≤ 0) :
    (∫ x : Fin (N + 1) → ℝ, Real.exp (t * kthOrderStat (k + 1) x)
      ∂(Measure.pi fun _ : Fin (N + 1) ↦ expMeasure 1)) =
      (((N + 1 : ℕ) : ℝ) / (((N + 1 : ℕ) : ℝ) - t)) *
        ∫ y : Fin N → ℝ, Real.exp (t * kthOrderStat k y)
          ∂(Measure.pi fun _ : Fin N ↦ expMeasure 1) := by
  have := isProbabilityMeasure_expMeasure one_pos
  have hN1_pos : (0 : ℝ) < ((N + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos N)
  have hNt_pos : (0 : ℝ) < ((N + 1 : ℕ) : ℝ) - t := by linarith
  let W : Fin (N + 1) → Set (Fin (N + 1) → ℝ) := fun i₀ ↦ {x | ∀ j, j ≠ i₀ → x i₀ < x j}
  let I_k : ℝ := ∫ y : Fin N → ℝ, Real.exp (t * kthOrderStat k y)
    ∂(Measure.pi fun _ : Fin N ↦ expMeasure 1)
  have hsector : ∀ i₀ : Fin (N + 1), (∫ x : Fin (N + 1) → ℝ,
        Set.indicator (W i₀) (fun x ↦ Real.exp (t * kthOrderStat (k + 1) x)) x
        ∂(Measure.pi fun _ : Fin (N + 1) ↦ expMeasure 1)) =
        (1 / (((N + 1 : ℕ) : ℝ) - t)) * I_k := by
    intro i₀; let Ψ := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (N + 1) ↦ ℝ) i₀
    have hmp : MeasurePreserving Ψ (Measure.pi fun _ : Fin (N + 1) ↦ expMeasure 1)
        ((expMeasure 1).prod (Measure.pi fun _ : Fin N ↦ expMeasure 1)) :=
      measurePreserving_piFinSuccAbove (fun _ : Fin (N + 1) ↦ expMeasure 1) i₀
    let S : Set (ℝ × (Fin N → ℝ)) := {q | ∀ j : Fin N, q.1 < q.2 j}
    let g : ℝ × (Fin N → ℝ) → ℝ := Set.indicator S
      (fun q ↦ Real.exp (t * q.1) * Real.exp (t * kthOrderStat k (fun j : Fin N ↦ q.2 j - q.1)))
    have hSm : MeasurableSet S := by
      have : S = ⋂ j : Fin N, {q : ℝ × (Fin N → ℝ) | q.1 < q.2 j} := by ext q; simp [S]
      rw [this]; exact MeasurableSet.iInter fun j ↦
        measurableSet_lt measurable_fst ((measurable_pi_apply j).comp measurable_snd)
    have hg_meas : Measurable g :=
      ((Real.continuous_exp.measurable.comp (measurable_const.mul measurable_fst)).mul
        (Real.continuous_exp.measurable.comp (measurable_const.mul
          ((measurable_kthOrderStat k).comp (measurable_pi_iff.mpr fun j ↦
            ((measurable_pi_apply j).comp measurable_snd).sub measurable_fst))))).indicator hSm
    have hpull : (∫ x : Fin (N + 1) → ℝ,
        Set.indicator (W i₀) (fun x ↦ Real.exp (t * kthOrderStat (k + 1) x)) x
        ∂(Measure.pi fun _ : Fin (N + 1) ↦ expMeasure 1)) =
        ∫ q, g q ∂((expMeasure 1).prod (Measure.pi fun _ : Fin N ↦ expMeasure 1)) := by
      rw [← hmp.integral_comp']; refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
      have hx_mem : x ∈ W i₀ ↔ Ψ x ∈ S := by
        simp only [W, S, Set.mem_ofPred_eq, Ψ, MeasurableEquiv.piFinSuccAbove]
        refine ⟨fun h j ↦ h _ (Fin.succAbove_ne i₀ j), fun h j hj ↦ ?_⟩
        obtain ⟨j', rfl⟩ := Fin.exists_succAbove_eq hj; exact h j'
      by_cases hx : x ∈ W i₀
      · have hord := kthOrderStat_succ_sector hk i₀ hx; dsimp only [g]
        rw [Set.indicator_of_mem hx, Set.indicator_of_mem (hx_mem.mp hx), hord, mul_add,
          Real.exp_add]; rfl
      · dsimp only [g]; rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem (mt hx_mem.mpr hx)]
    have hinner : ∀ u : ℝ, 0 ≤ u →
        (∫ z : Fin N → ℝ, g (u, z) ∂(Measure.pi fun _ : Fin N ↦ expMeasure 1)) =
          Real.exp (-((N : ℝ) * u)) * Real.exp (t * u) * I_k := by
      intro u hu
      have hgt : (fun z : Fin N → ℝ ↦ g (u, z)) =
          Set.indicator (Set.univ.pi fun _ : Fin N ↦ Set.Ioi u)
            (fun z ↦ Real.exp (t * u) * Real.exp (t * kthOrderStat k (fun j ↦ z j - u))) := by
        ext z; dsimp only [g]; by_cases hz : ∀ j : Fin N, u < z j
        · rw [Set.indicator_of_mem (show (u, z) ∈ S from hz),
            Set.indicator_of_mem (show z ∈ Set.univ.pi _ from fun j _ ↦ hz j)]
        · rw [Set.indicator_of_notMem (show (u, z) ∉ S from hz),
            Set.indicator_of_notMem (show z ∉ Set.univ.pi _ from fun h ↦ hz fun j ↦ h j trivial)]
      rw [hgt, integral_indicator (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioi),
        Measure.restrict_pi_pi]
      have hmeas_u : (expMeasure 1) (Set.Ioi u) = ENNReal.ofReal (Real.exp (-u)) := by
        rw [TauCeti.Probability.measure_Ioi_expMeasure one_pos u]; simp [hu]
      have hcond_eq : (expMeasure 1).restrict (Set.Ioi u) =
          ENNReal.ofReal (Real.exp (-u)) • ProbabilityTheory.cond (expMeasure 1) (Set.Ioi u) := by
        rw [ProbabilityTheory.cond, smul_smul, ← hmeas_u,
          ENNReal.mul_inv_cancel (hmeas_u ▸ (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne')
            (measure_ne_top _ _), one_smul]
      have htail : expMeasure 1 (Set.Ioi u) ≠ 0 :=
        hmeas_u ▸ (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne'
      have := cond_isProbabilityMeasure (μ := expMeasure 1) htail
      have hpi_scale : (Measure.pi fun _ : Fin N ↦ (expMeasure 1).restrict (Set.Ioi u)) =
          ENNReal.ofReal (Real.exp (-((N : ℝ) * u))) •
            (Measure.pi fun _ : Fin N ↦ ProbabilityTheory.cond (expMeasure 1) (Set.Ioi u)) := by
        refine Measure.pi_eq fun s _ ↦ ?_
        rw [smul_apply, smul_eq_mul, Measure.pi_pi]; simp_rw [hcond_eq, smul_apply, smul_eq_mul]
        rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
          ← ENNReal.ofReal_pow (Real.exp_pos _).le, ← Real.exp_nat_mul]
        congr 2; ring_nf
      rw [hpi_scale, integral_smul_measure, ENNReal.toReal_ofReal (Real.exp_pos _).le,
        integral_const_mul]
      have hmp_shift : MeasurePreserving (fun (z : Fin N → ℝ) (j : Fin N) ↦ z j - u)
          (Measure.pi fun _ : Fin N ↦ ProbabilityTheory.cond (expMeasure 1) (Set.Ioi u))
          (Measure.pi fun _ : Fin N ↦ expMeasure 1) :=
        measurePreserving_pi _ _ fun _ ↦
          ⟨measurable_id.sub_const u, TauCeti.Probability.map_sub_cond_expMeasure one_pos hu⟩
      have hint_shift : (∫ z : Fin N → ℝ, Real.exp (t * kthOrderStat k (fun j ↦ z j - u))
            ∂(Measure.pi fun _ : Fin N ↦ ProbabilityTheory.cond (expMeasure 1) (Set.Ioi u))) =
            I_k := by
        calc (∫ z : Fin N → ℝ, Real.exp (t * kthOrderStat k (fun j ↦ z j - u))
              ∂(Measure.pi fun _ : Fin N ↦ ProbabilityTheory.cond (expMeasure 1) (Set.Ioi u)))
            = ∫ y : Fin N → ℝ, Real.exp (t * kthOrderStat k y)
                ∂Measure.map (fun (z : Fin N → ℝ) (j : Fin N) ↦ z j - u)
                  (Measure.pi fun _ : Fin N ↦ ProbabilityTheory.cond (expMeasure 1) (Set.Ioi u)) :=
                (integral_map hmp_shift.measurable.aemeasurable
                  (hmp_shift.map_eq ▸ (integrable_exp_kthOrderStat k ht).aestronglyMeasurable)).symm
          _ = I_k := by rw [hmp_shift.map_eq]
      rw [hint_shift]; ring
    have hg_int : Integrable g ((expMeasure 1).prod (Measure.pi fun _ : Fin N ↦ expMeasure 1)) := by
      have hae_pos : ∀ᵐ q ∂((expMeasure 1).prod (Measure.pi fun _ : Fin N ↦ expMeasure 1)),
          0 < q.1 :=
        measurePreserving_fst.quasiMeasurePreserving.ae
          (TauCeti.Probability.ae_pos_of_hasLaw_expMeasure ⟨aemeasurable_id, Measure.map_id⟩)
      refine Integrable.of_bound hg_meas.aestronglyMeasurable 1 (hae_pos.mono fun q hq ↦ ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (Set.indicator_nonneg (fun _ _ ↦
        mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le) _)]
      by_cases hmem : q ∈ S
      · rw [Set.indicator_of_mem hmem]
        have hsub_nn : ∀ j : Fin N, 0 ≤ q.2 j - q.1 := fun j ↦ sub_nonneg.mpr (hmem j).le
        have h1 : Real.exp (t * q.1) ≤ 1 :=
          Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg ht hq.le)
        have h2 : Real.exp (t * kthOrderStat k (fun j ↦ q.2 j - q.1)) ≤ 1 := Real.exp_le_one_iff.mpr
            (mul_nonpos_of_nonpos_of_nonneg ht (kthOrderStat_nonneg k hsub_nn))
        exact (mul_le_of_le_one_right (Real.exp_pos _).le h2).trans h1
      · rw [Set.indicator_of_notMem hmem]; exact zero_le_one
    rw [hpull, integral_prod g hg_int, TauCeti.Probability.integral_expMeasure_eq one_pos]
    have h_ae_u : (fun u ↦ exponentialPDFReal 1 u •
        ∫ z, g (u, z) ∂(Measure.pi fun _ : Fin N ↦ expMeasure 1)) =ᵐ[volume]
        fun u ↦ (1 / ((N + 1 : ℕ) : ℝ)) * I_k *
          (exponentialPDFReal ((N + 1 : ℕ) : ℝ) u * Real.exp (t * u)) := by
      refine ae_of_all _ fun u ↦ ?_
      simp only [exponentialPDFReal_eq_ite]; by_cases hu : 0 ≤ u
      · rw [hinner u hu, smul_eq_mul]; simp only [hu, ↓reduceIte, one_mul]
        have hexp : Real.exp (-u) * (Real.exp (-((N : ℝ) * u)) * Real.exp (t * u)) =
            Real.exp (-(((N + 1 : ℕ) : ℝ) * u)) * Real.exp (t * u) := by
          rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]; push_cast; congr 1; ring
        calc Real.exp (-u) * (Real.exp (-((N : ℝ) * u)) * Real.exp (t * u) * I_k)
            = (Real.exp (-u) * (Real.exp (-((N : ℝ) * u)) * Real.exp (t * u))) * I_k := by ring
          _ = Real.exp (-(((N + 1 : ℕ) : ℝ) * u)) * Real.exp (t * u) * I_k := by rw [hexp]
          _ = 1 / ((N + 1 : ℕ) : ℝ) * I_k *
                (((N + 1 : ℕ) : ℝ) * Real.exp (-(((N + 1 : ℕ) : ℝ) * u)) * Real.exp (t * u)) := by
                field_simp [hN1_pos.ne']
      · simp [hu]
    rw [integral_congr_ae h_ae_u, integral_const_mul]
    have hmgfN : ∫ u, exponentialPDFReal ((N + 1 : ℕ) : ℝ) u * Real.exp (t * u) =
        ((N + 1 : ℕ) : ℝ) / (((N + 1 : ℕ) : ℝ) - t) := by
      have h1 := TauCeti.Probability.integral_expMeasure_eq hN1_pos (g := fun u ↦ Real.exp (t * u))
      have h2 := TauCeti.Probability.mgf_id_expMeasure hN1_pos (by linarith : t < ((N + 1 : ℕ) : ℝ))
      rw [mgf] at h2; simpa [smul_eq_mul] using h1.symm.trans h2
    rw [hmgfN]; field_simp [hN1_pos.ne', hNt_pos.ne']
  calc (∫ x : Fin (N + 1) → ℝ, Real.exp (t * kthOrderStat (k + 1) x)
        ∂(Measure.pi fun _ : Fin (N + 1) ↦ expMeasure 1))
      = ∫ x : Fin (N + 1) → ℝ, ∑ i₀ : Fin (N + 1),
          Set.indicator (W i₀) (fun x ↦ Real.exp (t * kthOrderStat (k + 1) x)) x
          ∂(Measure.pi fun _ : Fin (N + 1) ↦ expMeasure 1) :=
          integral_congr_ae (ae_eq_sum_minSector (fun _ : Fin (N + 1) ↦ expMeasure 1) _)
    _ = ∑ i₀ : Fin (N + 1), ∫ x : Fin (N + 1) → ℝ,
          Set.indicator (W i₀) (fun x ↦ Real.exp (t * kthOrderStat (k + 1) x)) x
          ∂(Measure.pi fun _ : Fin (N + 1) ↦ expMeasure 1) :=
          integral_finsetSum Finset.univ fun i₀ _ ↦
            (integrable_exp_kthOrderStat (k + 1) ht).indicator (measurableSet_minSector i₀)
    _ = ∑ _i₀ : Fin (N + 1), (1 / (((N + 1 : ℕ) : ℝ) - t)) * I_k :=
          Finset.sum_congr rfl fun i₀ _ ↦ hsector i₀
    _ = (((N + 1 : ℕ) : ℝ) / (((N + 1 : ℕ) : ℝ) - t)) * I_k := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

private lemma integral_exp_kthOrderStat_le (k : ℕ) : ∀ {N : ℕ}, k ≤ N → ∀ {t : ℝ}, t ≤ 0 →
      (∫ x : Fin N → ℝ, Real.exp (t * kthOrderStat k x)
        ∂(Measure.pi fun _ : Fin N ↦ expMeasure 1)) ≤
        (1 - t / (N : ℝ))⁻¹ ^ k := by
  induction k with
  | zero => intro N _ t _; have := isProbabilityMeasure_expMeasure one_pos; simp [kthOrderStat_zero]
  | succ k ih =>
    intro N hk t ht; obtain ⟨M, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : N ≠ 0)
    have hM1_pos : (0 : ℝ) < ((M + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos M)
    have hMt_pos : (0 : ℝ) < ((M + 1 : ℕ) : ℝ) - t := by linarith
    have hden_pos : 0 < 1 - t / ((M + 1 : ℕ) : ℝ) := by
      have : t / ((M + 1 : ℕ) : ℝ) ≤ 0 := div_nonpos_of_nonpos_of_nonneg ht hM1_pos.le; linarith
    rw [integral_exp_kthOrderStat_succ hk ht]; have hstep1 := ih (by omega : k ≤ M) ht
    have hfactor : ((M + 1 : ℕ) : ℝ) / (((M + 1 : ℕ) : ℝ) - t) = (1 - t / ((M + 1 : ℕ) : ℝ))⁻¹ := by
      field_simp [hM1_pos.ne', hMt_pos.ne']
    rw [hfactor, pow_succ']; refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hden_pos.le)
    by_cases hk0 : k = 0
    · subst hk0; simpa using hstep1
    · have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (by omega)
      have hM_le : (M : ℝ) ≤ ((M + 1 : ℕ) : ℝ) := Nat.cast_le.mpr (Nat.le_succ M)
      have hstep2 : (1 - t / (M : ℝ))⁻¹ ≤ (1 - t / ((M + 1 : ℕ) : ℝ))⁻¹ := by
        refine inv_anti₀ hden_pos ?_
        have hdiv : t / (M : ℝ) ≤ t / ((M + 1 : ℕ) : ℝ) := by
          rw [div_le_div_iff₀ hM_pos hM1_pos]; nlinarith
        linarith
      exact hstep1.trans (pow_le_pow_left₀ (inv_nonneg.mpr (by
        have : t / (M : ℝ) ≤ 0 := div_nonpos_of_nonpos_of_nonneg ht hM_pos.le; linarith)) hstep2 k)

/-- **Upper bound on $F_{k,m,n}(t)$ for $t \le 0$ (`\eqref{6061}`)**: since $C_{k,m,n}$ is at
least the $k$-th smallest of the $mn$ independent $\mathrm{Exp}(1)$ edge costs,
$F_{k,m,n}(t) \le (1 - t / (mn))^{-k}$ for all $1 \le k \le \min(m, n)$ and $t \le 0$. -/
theorem mgf_matchingCostRV_le_one_sub_div_inv_pow {k m n : ℕ} (hk1 : 1 ≤ k) (hkm : k ≤ m)
    (hkn : k ≤ n) {t : ℝ} (ht : t ≤ 0) :
    mgf (matchingCostRV k m n) (edgeCostMeasure m n) t ≤ (1 - t / ((m : ℝ) * n))⁻¹ ^ k := by
  have := isProbabilityMeasure_expMeasure one_pos
  have hk_mn : k ≤ m * n := le_trans hkm (Nat.le_mul_of_pos_right m (by omega))
  let e : Fin (m * n) ≃ Fin m × Fin n := finProdFinEquiv.symm
  let Φ : (Fin m × Fin n → ℝ) ≃ᵐ (Fin (m * n) → ℝ) :=
    (MeasurableEquiv.piCongrLeft (fun _ : Fin m × Fin n ↦ ℝ) e).symm
  have hmp : MeasurePreserving Φ (edgeCostMeasure m n)
      (Measure.pi fun _ : Fin (m * n) ↦ expMeasure 1) := by
    rw [edgeCostMeasure_def]
    exact (measurePreserving_piCongrLeft (fun _ : Fin m × Fin n ↦ expMeasure 1) e).symm
  have hle_ae : ∀ᵐ ω ∂edgeCostMeasure m n, kthOrderStat k (Φ ω) ≤ matchingCostRV k m n ω := by
    refine ae_pos_edgeCostMeasure.mono fun ω hω ↦ ?_
    obtain ⟨M, hM, hmin⟩ := exists_isBipartiteKMatching_matchingCost_eq (le_min hkm hkn) ω
    have hcM : M.card = k := ((isBipartiteKMatching_def k M).mp hM).1
    let S : Finset (Fin (m * n)) := M.map e.symm.toEmbedding
    have hSc : S.card = k := by simp [S, hcM]
    have hSne : S.Nonempty := Finset.card_pos.mp (by omega)
    have hSmem : S ∈ Finset.univ.powersetCard k :=
      Finset.mem_powersetCard.mpr ⟨Finset.subset_univ S, hSc⟩
    rw [kthOrderStat]; split_ifs with hmn_cond
    · refine (Finset.inf'_le (fun U : Finset (Fin (m * n)) ↦
        if hU : U.Nonempty then U.sup' hU (Φ ω) else 0) hSmem).trans ?_
      simp only [hSne, ↓reduceDIte]; rw [Finset.sup'_le_iff]
      intro i hi; rcases Finset.mem_map.mp hi with ⟨x, hxM, rfl⟩
      have hval : Φ ω (e.symm.toEmbedding x) = ω x := by
        simp [Φ, MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft]
      rw [hval, matchingCostRV_def, ← hmin, matchingCost_def]
      exact Finset.single_le_sum (fun x' _ ↦ (hω x').le) hxM
    · exact (hmn_cond ⟨hk1, hk_mn⟩).elim
  have hint_ord : Integrable (fun ω ↦ Real.exp (t * kthOrderStat k (Φ ω))) (edgeCostMeasure m n) :=
    (hmp.integrable_comp_emb Φ.measurableEmbedding).mpr (integrable_exp_kthOrderStat k ht)
  have hanti := mgf_anti_of_nonpos hle_ae ht hint_ord
  have hpull : mgf (fun ω ↦ kthOrderStat k (Φ ω)) (edgeCostMeasure m n) t =
      ∫ x : Fin (m * n) → ℝ, Real.exp (t * kthOrderStat k x)
        ∂(Measure.pi fun _ : Fin (m * n) ↦ expMeasure 1) := by rw [mgf, ← hmp.integral_comp']
  rw [hpull] at hanti
  exact hanti.trans ((integral_exp_kthOrderStat_le k hk_mn ht).trans_eq (by push_cast; rfl))

/-- **Blow-up at the main pole $t = mn / k$**: for $1 \le k \le \min(m, n)$,
$\exp((mn / k) \cdot C_{k,m,n})$ is not integrable under `edgeCostMeasure m n`. -/
theorem not_integrable_exp_main_pole {k m n : ℕ} (hk1 : 1 ≤ k) (hkm : k ≤ m) (hkn : k ≤ n) :
    ¬ Integrable (fun ω ↦ Real.exp (((m : ℝ) * n / k) * matchingCostRV k m n ω))
      (edgeCostMeasure m n) := by
  intro hint; have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
  have hmn_pos : (0 : ℝ) < (m : ℝ) * n := mul_pos hm_pos hn_pos
  have : Nonempty (Fin m × Fin n) := ⟨(⟨0, by omega⟩, ⟨0, by omega⟩)⟩
  have := isProbabilityMeasure_expMeasure one_pos
  let minEdge : (Fin m × Fin n → ℝ) → ℝ := fun ω ↦ Finset.univ.inf' Finset.univ_nonempty ω
  have hmeas_minEdge : Measurable minEdge :=
    (Continuous.finset_inf'_apply _ fun e _ ↦ continuous_apply e).measurable
  have hlaw_min : HasLaw minEdge (expMeasure ((m : ℝ) * n)) (edgeCostMeasure m n) := by
    rw [edgeCostMeasure_def]; have h := TauCeti.Probability.hasLaw_min_iid_expMeasure one_pos
      (iIndepFun_pi (μ := fun _ : Fin m × Fin n ↦ expMeasure 1)
        (X := fun _ (x : ℝ) ↦ x) (fun _ ↦ aemeasurable_id))
      (fun e ↦ (measurePreserving_eval (fun _ : Fin m × Fin n ↦ expMeasure 1) e).hasLaw)
    have hcard : (Fintype.card (Fin m × Fin n) : ℝ) * 1 = (m : ℝ) * n := by simp [Nat.cast_mul]
    rwa [hcard] at h
  have hmeas_min : AEStronglyMeasurable
      (fun ω ↦ Real.exp (((m : ℝ) * n) * minEdge ω)) (edgeCostMeasure m n) :=
    (Real.continuous_exp.measurable.comp (measurable_const.mul hmeas_minEdge)).aestronglyMeasurable
  have hbound : ∀ᵐ ω ∂edgeCostMeasure m n, ‖Real.exp (((m : ℝ) * n) * minEdge ω)‖ ≤
        Real.exp (((m : ℝ) * n / k) * matchingCostRV k m n ω) := by
    refine ae_pos_edgeCostMeasure.mono fun ω hω ↦ ?_
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_exp]
    obtain ⟨M, hM, hmin⟩ := exists_isBipartiteKMatching_matchingCost_eq (le_min hkm hkn) ω
    have hcM : M.card = k := ((isBipartiteKMatching_def k M).mp hM).1
    have hsum_ge : (k : ℝ) * minEdge ω ≤ matchingCostRV k m n ω := by
      rw [matchingCostRV_def, ← hmin, matchingCost_def]
      calc (k : ℝ) * minEdge ω = ∑ _e ∈ M, minEdge ω := by simp [hcM]
        _ ≤ ∑ e ∈ M, ω e := Finset.sum_le_sum fun e _ ↦ Finset.inf'_le ω (Finset.mem_univ e)
    have hmul : ((m : ℝ) * n / k) * ((k : ℝ) * minEdge ω) = ((m : ℝ) * n) * minEdge ω := by
      field_simp [hk_pos.ne']
    rw [← hmul]; exact mul_le_mul_of_nonneg_left hsum_ge (div_nonneg hmn_pos.le hk_pos.le)
  have hint_min : Integrable (fun ω ↦ Real.exp (((m : ℝ) * n) * minEdge ω))
      (edgeCostMeasure m n) := hint.mono' hmeas_min hbound
  have hint_exp : Integrable (fun t : ℝ ↦ Real.exp (((m : ℝ) * n) * t))
      (expMeasure ((m : ℝ) * n)) := by
    rw [← hlaw_min.map_eq]
    have hmeas_t : AEStronglyMeasurable (fun t : ℝ ↦ Real.exp (((m : ℝ) * n) * t))
        (Measure.map minEdge (edgeCostMeasure m n)) :=
      (Real.continuous_exp.measurable.comp
        (measurable_const.mul measurable_id)).aestronglyMeasurable
    exact (integrable_map_measure hmeas_t hlaw_min.aemeasurable).mpr hint_min
  exact lt_irrefl ((m : ℝ) * n)
    ((TauCeti.Probability.integrable_exp_mul_expMeasure_iff hmn_pos).mp hint_exp)

end MGFBoundsAndPole

end Papers.arxiv_2602_07563
