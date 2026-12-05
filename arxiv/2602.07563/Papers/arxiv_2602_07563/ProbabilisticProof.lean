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

public import Papers.arxiv_2602_07563.ExponentialBounds
public import Papers.arxiv_2602_07563.RationalRecursion
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic
import TauCeti.Probability.Distributions.Exponential.Basic

/-!
# Probabilistic Integration Lemma (`L:integration`) and the $d = 0$ Recursion

Formalization of Section 3.1 of `arXiv:2602.07563v1` under standard Lean
axioms, establishing the exact finite-$h$ integration-by-parts identity over the cost of the last
ghost edge, Lemma 1, and the $d = 0$ case (`\eqref{d=0}`) of the ghost
generating function recursion.

## Main declarations

- `Papers.arxiv_2602_07563.mixedGhostExpectation_eq_finite_h`,
  `Papers.arxiv_2602_07563.tendsto_mixedGhostExpectation_div_pow`: exact finite-$h$ integration
  identity and $h \to 0^+$ limit form (Lemma 1).
- `Papers.arxiv_2602_07563.complexMGF_eq_recursion_zero`: the $d = 0$ recursion identity
  `\eqref{d=0}`.

## Source correspondence

- `\label{L:integration}` (`Moments1.tex`, lines 5789–5873): `mixedGhostExpectation_eq_finite_h`,
  `tendsto_mixedGhostExpectation_div_pow`, `complexMGF_eq_recursion_zero`.
-/

open scoped BigOperators Topology MeasureTheory Polynomial
open MeasureTheory ProbabilityTheory Filter

namespace Papers.arxiv_2602_07563

public section

/-! ### Section 1: Exact 1D Exponential Integration by Parts and Lemma 1 (`L:integration`) -/

section IntegrationLemma

private lemma exponentialPDFReal_eq_ite_local (r t : ℝ) :
    exponentialPDFReal r t = if 0 ≤ t then r * Real.exp (-(r * t)) else 0 := by
  rw [exponentialPDFReal, gammaPDFReal]
  simp only [Real.rpow_one, Real.Gamma_one, div_one, sub_self, Real.rpow_zero, mul_one]

private lemma integral_Ico_cexp_expMeasure {h : ℝ} (hh : 0 < h) {z : ℂ} (hz : z.re ≤ 0)
    (c₀ : ℝ) {xstar : ℝ} (hxstar : 0 ≤ xstar) :
    (∫ x in Set.Ico 0 xstar, Complex.exp (z * ((c₀ + x : ℝ) : ℂ)) ∂(expMeasure h)) =
      (h : ℂ) * Complex.exp (z * (c₀ : ℂ)) *
        ((Complex.exp ((z - (h : ℂ)) * (xstar : ℂ)) - 1) / (z - (h : ℂ))) := by
  have hsub_ne : z - (h : ℂ) ≠ 0 := by
    intro heq
    have hre := congrArg Complex.re heq
    simp only [Complex.sub_re, Complex.ofReal_re, Complex.zero_re] at hre
    linarith
  rw [← integral_indicator measurableSet_Ico, TauCeti.Probability.integral_expMeasure_eq hh]
  have hfn : (fun x : ℝ ↦ exponentialPDFReal h x •
        Set.indicator (Set.Ico 0 xstar) (fun t ↦ Complex.exp (z * ((c₀ + t : ℝ) : ℂ))) x) =
      Set.indicator (Set.Ico 0 xstar) (fun x : ℝ ↦
        ((h : ℂ) * Complex.exp (z * (c₀ : ℂ))) * Complex.exp ((z - (h : ℂ)) * (x : ℂ))) := by
    ext x
    by_cases hx : x ∈ Set.Ico 0 xstar
    · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx, exponentialPDFReal_eq_ite_local,
        ite_eq_left_iff.mpr (fun hnot ↦ (hnot hx.1).elim), Complex.real_smul]
      push_cast
      rw [mul_assoc, mul_assoc, ← Complex.exp_add, ← Complex.exp_add]
      congr 1; ring
    · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx, smul_zero]
  rw [hfn, integral_indicator measurableSet_Ico, integral_const_mul,
    MeasureTheory.integral_Ico_eq_integral_Ioc, ← intervalIntegral.integral_of_le hxstar]
  have hderiv : ∀ x ∈ Set.uIcc 0 xstar,
      HasDerivAt (fun t : ℝ ↦ Complex.exp ((z - (h : ℂ)) * (t : ℂ)) / (z - (h : ℂ)))
        (Complex.exp ((z - (h : ℂ)) * (x : ℂ))) x := by
    intro x _
    have h1 : HasDerivAt (fun t : ℝ ↦ (z - (h : ℂ)) * (t : ℂ)) (z - (h : ℂ)) x := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := x)).const_mul (z - (h : ℂ))
    have h2 := h1.cexp.div_const (z - (h : ℂ))
    simpa [mul_div_cancel_right₀ _ hsub_ne] using h2
  have hint : IntervalIntegrable (fun x : ℝ ↦ Complex.exp ((z - (h : ℂ)) * (x : ℂ))) volume 0
      xstar :=
    (Complex.continuous_exp.comp
      (continuous_const.mul Complex.continuous_ofReal)).intervalIntegrable 0 xstar
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, sub_div]

private lemma integral_Ioi_cexp_const_expMeasure {h : ℝ} (hh : 0 < h) (z : ℂ) (c₀ : ℝ)
    {xstar : ℝ} (hxstar : 0 ≤ xstar) :
    (∫ _ in Set.Ioi xstar, Complex.exp (z * ((c₀ + xstar : ℝ) : ℂ)) ∂(expMeasure h)) =
      Complex.exp (z * (c₀ : ℂ)) * Complex.exp ((z - (h : ℂ)) * (xstar : ℂ)) := by
  have htail : (expMeasure h).real (Set.Ioi xstar) = Real.exp (-(h * xstar)) := by
    rw [TauCeti.Probability.measureReal_Ioi_expMeasure hh xstar,
      ite_eq_left_iff.mpr (fun hnot ↦ (hnot hxstar).elim)]
  rw [setIntegral_const, htail, Complex.real_smul, Complex.ofReal_exp, mul_comm]
  push_cast
  rw [← Complex.exp_add, ← Complex.exp_add]
  congr 1; ring

/-- Exact finite-$h$ 1D integration-by-parts identity for the truncated linear cost
`min (c₀ + x) (c₀ + x*)` under `expMeasure h`. -/
theorem integral_cexp_min_expMeasure {h : ℝ} (hh : 0 < h) {z : ℂ} (hz : z.re ≤ 0)
    (c₀ : ℝ) {xstar : ℝ} (hxstar : 0 ≤ xstar) :
    (∫ x, Complex.exp (z * ((min (c₀ + x) (c₀ + xstar) : ℝ) : ℂ)) ∂(expMeasure h)) =
      Complex.exp (z * (c₀ : ℂ)) +
        (z / (h : ℂ)) *
          ∫ x in Set.Ico 0 xstar, Complex.exp (z * ((c₀ + x : ℝ) : ℂ)) ∂(expMeasure h) := by
  have := isProbabilityMeasure_expMeasure hh
  have hsub_ne : z - (h : ℂ) ≠ 0 := by
    intro heq
    have hre := congrArg Complex.re heq
    simp only [Complex.sub_re, Complex.ofReal_re, Complex.zero_re] at hre
    linarith
  have hh_ne : (h : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hh.ne'
  have hae_pos : ∀ᵐ x ∂(expMeasure h), 0 < x := by
    have h1 := ae_pos_pi_exp (ι := Unit) (r := fun _ ↦ h) (fun _ ↦ hh)
    have hmp : MeasurePreserving (fun f : Unit → ℝ ↦ f ()) (Measure.pi fun _ : Unit ↦ expMeasure h)
        (expMeasure h) := measurePreserving_eval (fun _ : Unit ↦ expMeasure h) ()
    have h2 : ∀ᵐ f ∂(Measure.pi fun _ : Unit ↦ expMeasure h), f () ∈ Set.Ioi (0 : ℝ) :=
      h1.mono fun f hf ↦ hf ()
    exact hmp.map_eq ▸ (ae_map_iff hmp.measurable.aemeasurable measurableSet_Ioi).mpr h2
  have hae_nonneg : ∀ᵐ x ∂(expMeasure h), x ∈ Set.Ici (0 : ℝ) := hae_pos.mono fun _ hx ↦ hx.le
  have hint_full : Integrable
      (fun x ↦ Complex.exp (z * ((min (c₀ + x) (c₀ + xstar) : ℝ) : ℂ))) (expMeasure h) := by
    have hmeas : Measurable (fun x : ℝ ↦
        Complex.exp (z * ((min (c₀ + x) (c₀ + xstar) : ℝ) : ℂ))) :=
      Complex.continuous_exp.measurable.comp (measurable_const.mul
        (Complex.measurable_ofReal.comp
          ((measurable_const.add measurable_id).min measurable_const)))
    refine Integrable.of_bound hmeas.aestronglyMeasurable (Real.exp (z.re * c₀)) ?_
    filter_upwards [hae_nonneg] with x hx
    rw [Complex.norm_exp]
    have hre : (z * ((min (c₀ + x) (c₀ + xstar) : ℝ) : ℂ)).re =
        z.re * min (c₀ + x) (c₀ + xstar) := by
      simp [Complex.mul_re]
    rw [hre]
    exact Real.exp_le_exp.mpr
      (mul_le_mul_of_nonpos_left (le_min (by linarith [hx.out]) (by linarith)) hz)
  have hsplit_set : Set.Ici (0 : ℝ) = Set.Ico 0 xstar ∪ Set.Ici xstar :=
    (Set.Ico_union_Ici_eq_Ici hxstar).symm
  have hdisj : Disjoint (Set.Ico (0 : ℝ) xstar) (Set.Ici xstar) :=
    Set.disjoint_left.mpr fun _ hx₁ hx₂ ↦ not_lt_of_ge hx₂ hx₁.2
  have hIci_eq_Ioi : (∫ x in Set.Ici xstar,
        Complex.exp (z * ((c₀ + xstar : ℝ) : ℂ)) ∂(expMeasure h)) =
      (∫ x in Set.Ioi xstar, Complex.exp (z * ((c₀ + xstar : ℝ) : ℂ)) ∂(expMeasure h)) := by
    have hun : Set.Ici xstar = {xstar} ∪ Set.Ioi xstar := by
      ext x; simp [le_iff_eq_or_lt]
    rw [hun, setIntegral_union (Set.disjoint_singleton_left.mpr (by simp)) measurableSet_Ioi
      integrableOn_const integrableOn_const]
    simp
  calc (∫ x, Complex.exp (z * ((min (c₀ + x) (c₀ + xstar) : ℝ) : ℂ)) ∂(expMeasure h))
      = ∫ x in Set.Ici (0 : ℝ),
          Complex.exp (z * ((min (c₀ + x) (c₀ + xstar) : ℝ) : ℂ)) ∂(expMeasure h) := by
        rw [← integral_indicator measurableSet_Ici]
        refine integral_congr_ae ?_
        filter_upwards [hae_nonneg] with x hx
        rw [Set.indicator_of_mem hx]
    _ = (∫ x in Set.Ico 0 xstar,
          Complex.exp (z * ((min (c₀ + x) (c₀ + xstar) : ℝ) : ℂ)) ∂(expMeasure h)) +
        (∫ x in Set.Ici xstar,
          Complex.exp (z * ((min (c₀ + x) (c₀ + xstar) : ℝ) : ℂ)) ∂(expMeasure h)) := by
        rw [hsplit_set, setIntegral_union hdisj measurableSet_Ici hint_full.integrableOn
          hint_full.integrableOn]
    _ = (∫ x in Set.Ico 0 xstar,
          Complex.exp (z * ((c₀ + x : ℝ) : ℂ)) ∂(expMeasure h)) +
        (∫ x in Set.Ioi xstar,
          Complex.exp (z * ((c₀ + xstar : ℝ) : ℂ)) ∂(expMeasure h)) := by
        congr 1
        · refine setIntegral_congr_fun measurableSet_Ico fun x hx ↦ ?_
          rw [min_eq_left (by linarith [hx.2])]
        · rw [← hIci_eq_Ioi]
          refine setIntegral_congr_fun measurableSet_Ici fun x hx ↦ ?_
          rw [min_eq_right (by linarith [hx.out])]
    _ = Complex.exp (z * (c₀ : ℂ)) +
          (z / (h : ℂ)) *
            ∫ x in Set.Ico 0 xstar, Complex.exp (z * ((c₀ + x : ℝ) : ℂ)) ∂(expMeasure h) := by
        rw [integral_Ico_cexp_expMeasure hh hz c₀ hxstar,
          integral_Ioi_cexp_const_expMeasure hh z c₀ hxstar]
        field_simp [hsub_ne, hh_ne]; ring

private lemma isGhostKMatching_with_lastGhost_iff {k m n : ℕ} (hn : 1 ≤ n) (hk1 : 1 ≤ k)
    {M : Finset (Option (Fin m) × Fin n)} :
    (IsGhostKMatching k M ∧ lastGhostEdge m n hn ∈ M) ↔
      (IsSubgraphGhostKMatching (k - 1) m n (M.erase (lastGhostEdge m n hn)) ∧
        lastGhostEdge m n hn ∈ M) := by
  constructor
  · rintro ⟨hM, hmem⟩
    rcases (isGhostKMatching_def k M).mp hM with ⟨hcM, h2M, haM⟩
    refine ⟨isSubgraphGhostKMatching_iff.mpr ⟨(isGhostKMatching_def (k - 1) _).mpr
      ⟨by rw [Finset.card_erase_of_mem hmem, hcM],
       fun e₁ h₁ e₂ h₂ h2 ↦ h2M _ (Finset.mem_erase.mp h₁).2 _ (Finset.mem_erase.mp h₂).2 h2,
       fun e₁ h₁ e₂ h₂ a ha₁ ha₂ ↦ haM _ (Finset.mem_erase.mp h₁).2 _
         (Finset.mem_erase.mp h₂).2 a ha₁ ha₂⟩, fun e he _ hlast ↦ ?_⟩, hmem⟩
    exact (Finset.mem_erase.mp he).1
      (h2M e (Finset.mem_erase.mp he).2 (lastGhostEdge m n hn) hmem
        (hlast.trans (lastGhostEdge_snd m n hn).symm))
  · rintro ⟨hsub, hmem⟩
    rcases isSubgraphGhostKMatching_iff.mp hsub with ⟨hsub1, hsub2⟩
    rcases (isGhostKMatching_def (k - 1) _).mp hsub1 with ⟨hc, h2, ha⟩
    refine ⟨(isGhostKMatching_def k M).mpr
      ⟨?_, fun e₁ h₁ e₂ h₂ hsnd ↦ ?_, fun e₁ h₁ e₂ h₂ a ha₁ ha₂ ↦ ?_⟩, hmem⟩
    · have := Finset.card_erase_add_one hmem
      rw [hc] at this; omega
    · by_cases he₁ : e₁ = lastGhostEdge m n hn <;> by_cases he₂ : e₂ = lastGhostEdge m n hn
      · rw [he₁, he₂]
      · exfalso
        exact hsub2 e₂ (Finset.mem_erase.mpr ⟨he₂, h₂⟩) hn
          (hsnd.symm.trans (he₁ ▸ lastGhostEdge_snd m n hn))
      · exfalso
        exact hsub2 e₁ (Finset.mem_erase.mpr ⟨he₁, h₁⟩) hn
          (hsnd.trans (he₂ ▸ lastGhostEdge_snd m n hn))
      · exact h2 _ (Finset.mem_erase.mpr ⟨he₁, h₁⟩) _ (Finset.mem_erase.mpr ⟨he₂, h₂⟩) hsnd
    · by_cases he₁ : e₁ = lastGhostEdge m n hn
      · rw [he₁, lastGhostEdge_fst] at ha₁; exact nomatch ha₁
      · by_cases he₂ : e₂ = lastGhostEdge m n hn
        · rw [he₂, lastGhostEdge_fst] at ha₂; exact nomatch ha₂
        · exact ha _ (Finset.mem_erase.mpr ⟨he₁, h₁⟩) _ (Finset.mem_erase.mpr ⟨he₂, h₂⟩)
            a ha₁ ha₂

private lemma minSubgraphGhostCost_le_minCostWithoutLastGhost {k m n : ℕ} (hn : 1 ≤ n)
    (hk1 : 1 ≤ k) (hk : k ≤ n) (hfeas : k ≤ n - 1 ∨ 1 ≤ m)
    {ω : Option (Fin m) × Fin n → ℝ} (hω : ∀ e, e ≠ lastGhostEdge m n hn → 0 ≤ ω e) :
    minSubgraphGhostCost (k - 1) m n ω ≤ minCostWithoutLastGhost k m n ω := by
  let ω₀ := Function.update ω (lastGhostEdge m n hn) 0
  have hω₀_nn : ∀ e, 0 ≤ ω₀ e := by
    intro e
    by_cases he : e = lastGhostEdge m n hn
    · subst he; simp [ω₀]
    · simp [ω₀, Function.update_of_ne he, hω e he]
  have h1 := minGhostMatchingCost_update_lastGhost_zero hn hk1 hk ω₀ hω₀_nn
  have h2 := minGhostMatchingCost_update_lastGhost_eq hn hk1 hk hfeas ω 0
  have hupd : Function.update ω₀ (lastGhostEdge m n hn) 0 = ω₀ := by
    ext e; by_cases he : e = lastGhostEdge m n hn <;> simp [ω₀, he]
  rw [hupd] at h1
  have hsub : minSubgraphGhostCost (k - 1) m n ω₀ = minSubgraphGhostCost (k - 1) m n ω :=
    minSubgraphGhostCost_update_lastGhost hn (k := k - 1) (m := m) (n := n) ω 0
  rw [hsub] at h1
  change minGhostMatchingCost k m n ω₀ = _ at h2
  rw [h1, add_zero] at h2
  exact le_of_eq_of_le h2 (min_le_right _ _)

private lemma lastGhost_event_iff {k m n d : ℕ} (hn : 1 ≤ n) (hk1 : 1 ≤ k) (hkm : k ≤ m)
    (hkn : k ≤ n) {ω : Option (Fin m) × Fin n → ℝ}
    (huniqN : ∃! N : Finset (Option (Fin m) × Fin n),
      IsGhostKMatching k N ∧ matchingCost ω N = minGhostMatchingCost k m n ω) :
    (ω (lastGhostEdge m n hn) <
        minCostWithoutLastGhost k m n ω - minSubgraphGhostCost (k - 1) m n ω ∧
      HasUniqueMinSubgraphGhostWithCount (k - 1) m n d ω) ↔
    (∃ N : Finset (Option (Fin m) × Fin n),
      IsGhostKMatching k N ∧ (ghostEdgeSet N).card = d + 1 ∧
        lastGhostEdge m n hn ∈ N ∧
        ∀ N', IsGhostKMatching k N' → N' ≠ N → matchingCost ω N < matchingCost ω N') := by
  have hfeas : k ≤ n - 1 ∨ 1 ≤ m := Or.inr (by omega)
  have hupd_self : Function.update ω (lastGhostEdge m n hn) (ω (lastGhostEdge m n hn)) = ω :=
    Function.update_eq_self _ _
  obtain ⟨N, ⟨hN, hN_min⟩, hN_uniq⟩ := huniqN
  have hN_strict : ∀ N', IsGhostKMatching k N' → N' ≠ N → matchingCost ω N < matchingCost ω N' := by
    intro N' hN' hne
    have hle := minGhostMatchingCost_le_of_isGhostKMatching (cost := ω) hN'
    exact lt_of_le_of_ne (hN_min.trans_le hle) fun heq ↦
      hne (hN_uniq N' ⟨hN', heq.symm.trans hN_min⟩)
  have hN_mem_iff : lastGhostEdge m n hn ∈ N ↔
      ω (lastGhostEdge m n hn) <
        minCostWithoutLastGhost k m n ω - minSubgraphGhostCost (k - 1) m n ω := by
    have hN_strict' : ∀ Y, IsGhostKMatching k Y → Y ≠ N →
        matchingCost (Function.update ω (lastGhostEdge m n hn) (ω (lastGhostEdge m n hn))) N <
          matchingCost (Function.update ω (lastGhostEdge m n hn) (ω (lastGhostEdge m n hn))) Y := by
      simpa [hupd_self] using hN_strict
    exact lastGhost_mem_unique_min_iff hn hk1 hkn hfeas ω hN hN_strict'
  constructor
  · rintro ⟨hlt, hsub_d⟩
    have hmem : lastGhostEdge m n hn ∈ N := hN_mem_iff.mpr hlt
    obtain ⟨M, hM, hM_card, hM_strict⟩ :=
      hasUniqueMinSubgraphGhostWithCount_iff_strict.mp hsub_d
    have hM_notmem : lastGhostEdge m n hn ∉ M := fun h ↦
      (isSubgraphGhostKMatching_iff.mp hM).2 _ h hn (lastGhostEdge_snd m n hn)
    have hNer : IsSubgraphGhostKMatching (k - 1) m n (N.erase (lastGhostEdge m n hn)) :=
      ((isGhostKMatching_with_lastGhost_iff hn hk1).mp ⟨hN, hmem⟩).1
    have hM_eq : N.erase (lastGhostEdge m n hn) = M := by
      by_contra hne
      have hM_ins : IsGhostKMatching k (insert (lastGhostEdge m n hn) M) :=
        ((isGhostKMatching_with_lastGhost_iff hn hk1).mpr
          ⟨(Finset.erase_insert hM_notmem).symm ▸ hM, Finset.mem_insert_self _ _⟩).1
      have hlt_M := hM_strict (N.erase (lastGhostEdge m n hn)) hNer hne
      have hcost_N : matchingCost ω N =
          matchingCost ω (N.erase (lastGhostEdge m n hn)) + ω (lastGhostEdge m n hn) := by
        rw [matchingCost_def, matchingCost_def, ← Finset.add_sum_erase _ _ hmem]; ring
      have hcost_ins : matchingCost ω (insert (lastGhostEdge m n hn) M) =
          matchingCost ω M + ω (lastGhostEdge m n hn) := by
        rw [matchingCost_def, matchingCost_def, Finset.sum_insert hM_notmem]; ring
      have hle_N := hN_min.trans_le (minGhostMatchingCost_le_of_isGhostKMatching (cost := ω) hM_ins)
      linarith
    have hN_eq : N = insert (lastGhostEdge m n hn) M := by
      rw [← hM_eq, Finset.insert_erase hmem]
    have hgh_eq : ghostEdgeSet N = insert (lastGhostEdge m n hn) (ghostEdgeSet M) := by
      ext e
      simp only [hN_eq, mem_ghostEdgeSet, Finset.mem_insert]
      constructor
      · rintro ⟨rfl | heM, h1⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨heM, h1⟩
      · rintro (rfl | ⟨heM, h1⟩)
        · exact ⟨Or.inl rfl, lastGhostEdge_fst m n hn⟩
        · exact ⟨Or.inr heM, h1⟩
    have hgh_notmem : lastGhostEdge m n hn ∉ ghostEdgeSet M := fun h ↦
      hM_notmem (mem_ghostEdgeSet.mp h).1
    refine ⟨N, hN, ?_, hmem, hN_strict⟩
    rw [hgh_eq, Finset.card_insert_of_notMem hgh_notmem, hM_card]
  · rintro ⟨N₀, hN₀, hN₀_card, hN₀_mem, hN₀_strict⟩
    have hN₀_eq : N₀ = N := by
      by_contra hne
      linarith [hN_strict N₀ hN₀ hne, hN₀_strict N hN (Ne.symm hne)]
    rw [hN₀_eq] at hN₀_card hN₀_mem hN₀_strict
    refine ⟨hN_mem_iff.mp hN₀_mem, hasUniqueMinSubgraphGhostWithCount_iff_strict.mpr ?_⟩
    have hNer : IsSubgraphGhostKMatching (k - 1) m n (N.erase (lastGhostEdge m n hn)) :=
      ((isGhostKMatching_with_lastGhost_iff hn hk1).mp ⟨hN, hN₀_mem⟩).1
    have hgh_er : ghostEdgeSet (N.erase (lastGhostEdge m n hn)) =
        (ghostEdgeSet N).erase (lastGhostEdge m n hn) := by
      ext e; simp [mem_ghostEdgeSet, and_assoc]
    have hgh_mem : lastGhostEdge m n hn ∈ ghostEdgeSet N :=
      mem_ghostEdgeSet.mpr ⟨hN₀_mem, lastGhostEdge_fst m n hn⟩
    refine ⟨N.erase (lastGhostEdge m n hn), hNer, ?_, fun M' hM' hne ↦ ?_⟩
    · rw [hgh_er, Finset.card_erase_of_mem hgh_mem, hN₀_card]; omega
    · have hM'_notmem : lastGhostEdge m n hn ∉ M' := fun h ↦
        (isSubgraphGhostKMatching_iff.mp hM').2 _ h hn (lastGhostEdge_snd m n hn)
      have hM'_ins : IsGhostKMatching k (insert (lastGhostEdge m n hn) M') :=
        ((isGhostKMatching_with_lastGhost_iff hn hk1).mpr
          ⟨(Finset.erase_insert hM'_notmem).symm ▸ hM', Finset.mem_insert_self _ _⟩).1
      have hne_ins : insert (lastGhostEdge m n hn) M' ≠ N := by
        intro heq
        apply hne
        have := congrArg (fun S ↦ S.erase (lastGhostEdge m n hn)) heq
        rwa [Finset.erase_insert hM'_notmem] at this
      have hlt := hN₀_strict _ hM'_ins hne_ins
      have hcost_N : matchingCost ω N =
          matchingCost ω (N.erase (lastGhostEdge m n hn)) + ω (lastGhostEdge m n hn) := by
        rw [matchingCost_def, matchingCost_def, ← Finset.add_sum_erase _ _ hN₀_mem]; ring
      have hcost_ins : matchingCost ω (insert (lastGhostEdge m n hn) M') =
          matchingCost ω M' + ω (lastGhostEdge m n hn) := by
        rw [matchingCost_def, matchingCost_def, Finset.sum_insert hM'_notmem]; ring
      linarith

private noncomputable def ghostEdgeMemInd (k m n d : ℕ) (b₀ : Fin n)
    (ω : Option (Fin m) × Fin n → ℝ) : ℝ :=
  Set.indicator {ω | ∃ N : Finset (Option (Fin m) × Fin n),
      IsGhostKMatching k N ∧ (ghostEdgeSet N).card = d ∧ (none, b₀) ∈ N ∧
        ∀ N' : Finset (Option (Fin m) × Fin n),
          IsGhostKMatching k N' → N' ≠ N → matchingCost ω N < matchingCost ω N'}
    (fun _ ↦ (1 : ℝ)) ω

private lemma measurableSet_strictMin_local {E : Type} (ℱ₀ ℱ : Finset (Finset E)) :
    MeasurableSet {ω : E → ℝ | ∃ M ∈ ℱ₀, ∀ M' ∈ ℱ, M' ≠ M →
      matchingCost ω M < matchingCost ω M'} := by
  classical
  have heq : {ω : E → ℝ | ∃ M ∈ ℱ₀, ∀ M' ∈ ℱ, M' ≠ M → matchingCost ω M < matchingCost ω M'} =
      ⋃ M ∈ ℱ₀, ⋂ M' ∈ ℱ.erase M, {ω : E → ℝ | matchingCost ω M < matchingCost ω M'} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_iInter, Finset.mem_erase, exists_prop]
    exact ⟨fun ⟨M, hM, hs⟩ ↦ ⟨M, hM, fun M' ⟨hne, hM'⟩ ↦ hs M' hM' hne⟩,
      fun ⟨M, hM, hs⟩ ↦ ⟨M, hM, fun M' hM' hne ↦ hs M' ⟨hne, hM'⟩⟩⟩
  rw [heq]
  refine Finset.measurableSet_biUnion _ fun M _ ↦ Finset.measurableSet_biInter _ fun M' _ ↦ ?_
  simp_rw [matchingCost_def]
  exact measurableSet_lt (Finset.measurable_sum M fun e _ ↦ measurable_pi_apply e)
    (Finset.measurable_sum M' fun e _ ↦ measurable_pi_apply e)

private lemma mapCols_isGhostKMatching {k m n : ℕ} (σ : Equiv.Perm (Fin n))
    {M : Finset (Option (Fin m) × Fin n)} (hM : IsGhostKMatching k M) :
    IsGhostKMatching k (M.map ⟨fun e ↦ (e.1, σ e.2), fun ⟨r₁, b₁⟩ ⟨r₂, b₂⟩ h ↦ by
      rcases Prod.mk.inj h with ⟨h1, h2⟩; exact Prod.ext h1 (σ.injective h2)⟩) := by
  rcases (isGhostKMatching_def k M).mp hM with ⟨hc, h2, ha⟩
  refine (isGhostKMatching_def k _).mpr ⟨by simp [hc], fun e₁ h₁ e₂ h₂ hsnd ↦ ?_,
    fun e₁ h₁ e₂ h₂ a ha₁ ha₂ ↦ ?_⟩
  · rcases Finset.mem_map.mp h₁ with ⟨x₁, hx₁, rfl⟩
    rcases Finset.mem_map.mp h₂ with ⟨x₂, hx₂, rfl⟩
    have := h2 x₁ hx₁ x₂ hx₂ (σ.injective hsnd); subst this; rfl
  · rcases Finset.mem_map.mp h₁ with ⟨x₁, hx₁, rfl⟩
    rcases Finset.mem_map.mp h₂ with ⟨x₂, hx₂, rfl⟩
    have := ha x₁ hx₁ x₂ hx₂ a ha₁ ha₂; subst this; rfl

private lemma nsmul_integral_cexp_mul_ghostEdgeMemInd_eq {k m n d : ℕ} (b₀ : Fin n)
    {h : ℝ} (hh : 0 < h) {z : ℂ} (hz : z.re ≤ 0) :
    (n : ℂ) * (∫ ω, Complex.exp (z * (ghostCostRV k m n ω : ℂ)) *
        (ghostEdgeMemInd k m n d b₀ ω : ℂ) ∂(ghostCostMeasure m n h)) =
      (d : ℂ) * ghostExpectation k m n d h z := by
  have := isProbabilityMeasure_ghostCostMeasure (m := m) (n := n) hh
  have hint_b : ∀ b : Fin n, Integrable (fun ω ↦ Complex.exp (z * (ghostCostRV k m n ω : ℂ)) *
        (ghostEdgeMemInd k m n d b ω : ℂ)) (ghostCostMeasure m n h) := by
    intro b
    let S := (ghostKMatchings m n k).filter fun N ↦ (ghostEdgeSet N).card = d ∧ (none, b) ∈ N
    have hmeas_ind : Measurable (ghostEdgeMemInd k m n d b) := by
      have hset : {ω | ∃ N : Finset (Option (Fin m) × Fin n),
          IsGhostKMatching k N ∧ (ghostEdgeSet N).card = d ∧ (none, b) ∈ N ∧
            ∀ N', IsGhostKMatching k N' → N' ≠ N → matchingCost ω N < matchingCost ω N'} =
          {ω | ∃ N ∈ S, ∀ N' ∈ ghostKMatchings m n k,
            N' ≠ N → matchingCost ω N < matchingCost ω N'} := by
        ext ω; simp only [Set.mem_ofPred_eq, S, Finset.mem_filter, mem_ghostKMatchings, and_assoc]
      exact measurable_const.indicator (hset ▸ measurableSet_strictMin_local S _)
    refine Integrable.of_bound
      ((Complex.continuous_exp.measurable.comp (measurable_const.mul
        (Complex.measurable_ofReal.comp (measurable_ghostCostRV k m n)))).mul
        (Complex.measurable_ofReal.comp hmeas_ind)).aestronglyMeasurable 1 ?_
    filter_upwards [ae_nonneg_ghostCostRV k m n hh] with ω hω
    exact norm_cexp_mul_indicator_le_one hz hω
      (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) ω)
      (Set.indicator_le_self' (fun _ _ ↦ zero_le_one) ω)
  have hcol : ∀ b : Fin n, (∫ ω, Complex.exp (z * (ghostCostRV k m n ω : ℂ)) *
        (ghostEdgeMemInd k m n d b ω : ℂ) ∂(ghostCostMeasure m n h)) =
      (∫ ω, Complex.exp (z * (ghostCostRV k m n ω : ℂ)) *
        (ghostEdgeMemInd k m n d b₀ ω : ℂ) ∂(ghostCostMeasure m n h)) := by
    intro b; let σ := Equiv.swap b₀ b; have hmp := measurePreserving_permGhostCols (m := m) σ hh
    let φ : (Option (Fin m) × Fin n) ↪ (Option (Fin m) × Fin n) :=
      ⟨fun e ↦ (e.1, σ e.2), fun ⟨r₁, c₁⟩ ⟨r₂, c₂⟩ heq ↦ by
        rcases Prod.mk.inj heq with ⟨h1, h2⟩; exact Prod.ext h1 (σ.injective h2)⟩
    have hφ_apply : ∀ (r : Option (Fin m)) (c : Fin n), φ (r, c) = (r, σ c) := fun _ _ ↦ rfl
    have hφ_inv : ∀ M : Finset (Option (Fin m) × Fin n), (M.map φ).map φ = M := fun M ↦ by
      ext ⟨r, c⟩; simp only [Finset.mem_map]
      constructor
      · rintro ⟨⟨r₁, c₁⟩, ⟨⟨r₂, c₂⟩, hmem, h1⟩, h2⟩
        rw [hφ_apply, Prod.mk.injEq] at h1 h2
        rcases h1 with ⟨rfl, rfl⟩; rcases h2 with ⟨rfl, hc⟩
        have hcc : c₂ = c := by simpa [σ] using hc
        exact hcc ▸ hmem
      · intro hmem
        exact ⟨(r, σ c), ⟨(r, c), hmem, rfl⟩, by rw [hφ_apply]; simp [σ]⟩
    have hφ_cost : ∀ (ω : Option (Fin m) × Fin n → ℝ) (M : Finset (Option (Fin m) × Fin n)),
        matchingCost (permGhostCols σ ω) M = matchingCost ω (M.map φ) := fun ω M ↦ by
      rw [matchingCost_def, matchingCost_def, Finset.sum_map]
      refine Finset.sum_congr rfl fun ⟨r, c⟩ _ ↦ ?_
      rw [permGhostCols_def]; rfl
    have hφ_gh : ∀ M : Finset (Option (Fin m) × Fin n),
        (ghostEdgeSet (M.map φ)).card = (ghostEdgeSet M).card := fun M ↦ by
      have : ghostEdgeSet (M.map φ) = (ghostEdgeSet M).map φ := by
        ext ⟨r, c⟩; simp only [mem_ghostEdgeSet, Finset.mem_map]
        constructor
        · rintro ⟨⟨⟨r', c'⟩, hmem, heq⟩, hr⟩
          have hr' : r' = none := (congrArg Prod.fst heq).trans hr
          exact ⟨(r', c'), ⟨hmem, hr'⟩, heq⟩
        · rintro ⟨⟨r', c'⟩, ⟨hmem, hr'⟩, heq⟩
          exact ⟨⟨(r', c'), hmem, heq⟩, (congrArg Prod.fst heq).symm.trans hr'⟩
      rw [this, Finset.card_map]
    have hmap_int : (∫ ω, Complex.exp (z * (ghostCostRV k m n ω : ℂ)) *
          (ghostEdgeMemInd k m n d b ω : ℂ) ∂(ghostCostMeasure m n h)) =
        ∫ ω, Complex.exp (z * (ghostCostRV k m n (permGhostCols σ ω) : ℂ)) *
          (ghostEdgeMemInd k m n d b (permGhostCols σ ω) : ℂ) ∂(ghostCostMeasure m n h) := by
      conv_lhs => rw [← hmp.map_eq]
      exact integral_map hmp.measurable.aemeasurable
        (hmp.map_eq.symm ▸ (hint_b b).aestronglyMeasurable)
    rw [hmap_int]
    refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
    dsimp only; rw [ghostCostRV_permGhostCols σ ω]; congr 2
    have hiff : (∃ N, IsGhostKMatching k N ∧ (ghostEdgeSet N).card = d ∧ (none, b) ∈ N ∧
          ∀ N', IsGhostKMatching k N' → N' ≠ N →
            matchingCost (permGhostCols σ ω) N < matchingCost (permGhostCols σ ω) N') ↔
        (∃ N, IsGhostKMatching k N ∧ (ghostEdgeSet N).card = d ∧ (none, b₀) ∈ N ∧
          ∀ N', IsGhostKMatching k N' → N' ≠ N → matchingCost ω N < matchingCost ω N') := by
      constructor <;> rintro ⟨N, hN, hd, hb, hst⟩
      · refine ⟨N.map φ, mapCols_isGhostKMatching σ hN, (hφ_gh N).trans hd,
          Finset.mem_map.mpr ⟨(none, b), hb, by rw [hφ_apply]; simp [σ]⟩, fun N' hN' hne ↦ ?_⟩
        rw [← hφ_cost ω N, ← hφ_inv N', ← hφ_cost ω (N'.map φ)]
        exact hst (N'.map φ) (mapCols_isGhostKMatching σ hN') fun h ↦
          hne (by rw [← hφ_inv N', h])
      · refine ⟨N.map φ, mapCols_isGhostKMatching σ hN, (hφ_gh N).trans hd,
          Finset.mem_map.mpr ⟨(none, b₀), hb, by rw [hφ_apply]; simp [σ]⟩, fun N' hN' hne ↦ ?_⟩
        rw [hφ_cost ω (N.map φ), hφ_inv N, hφ_cost ω N']
        exact hst (N'.map φ) (mapCols_isGhostKMatching σ hN') fun h ↦
          hne (by rw [← hφ_inv N', h])
    simp only [ghostEdgeMemInd, Set.indicator_apply, Set.mem_ofPred_eq, hiff]
  have hsum_pt : ∀ ω, ∑ b : Fin n, ghostEdgeMemInd k m n d b ω =
      (d : ℝ) * ghostCountIndicator k m n d ω := by
    intro ω
    by_cases hu : HasUniqueMinGhostWithCount k m n d ω
    · obtain ⟨N, hN, hd, hst⟩ := hasUniqueMinGhostWithCount_iff_strict.mp hu
      have huniq : ∀ N₀, IsGhostKMatching k N₀ →
          (∀ N', IsGhostKMatching k N' → N' ≠ N₀ → matchingCost ω N₀ < matchingCost ω N') →
          N₀ = N := fun N₀ hN₀ hs₀ ↦ by
        by_contra hne; linarith [hst N₀ hN₀ hne, hs₀ N hN (Ne.symm hne)]
      have hterm : ∀ b : Fin n,
          ghostEdgeMemInd k m n d b ω = if b ∈ ghostMatchedB N then (1 : ℝ) else 0 := by
        intro b
        simp only [ghostEdgeMemInd, Set.indicator_apply, Set.mem_ofPred_eq, mem_ghostMatchedB]
        split_ifs with h1 h2 h2
        · rfl
        · rcases h1 with ⟨N₀, hN₀, _, hb, hs₀⟩; exact (h2 ((huniq N₀ hN₀ hs₀) ▸ hb)).elim
        · exact (h1 ⟨N, hN, hd, h2, hst⟩).elim
        · rfl
      simp_rw [hterm]
      rw [Finset.sum_boole, ghostCountIndicator_def, Set.indicator_of_mem (show ω ∈ _ from hu),
        mul_one, Nat.cast_inj, Finset.filter_mem_eq_inter, Finset.univ_inter, card_ghostMatchedB,
        hd]
    · have hterm : ∀ b : Fin n, ghostEdgeMemInd k m n d b ω = 0 := fun b ↦ by
        dsimp only [ghostEdgeMemInd]
        refine Set.indicator_of_notMem ?_ _
        rintro ⟨N, hN, hd, _, hst⟩
        exact hu (hasUniqueMinGhostWithCount_iff_strict.mpr ⟨N, hN, hd, hst⟩)
      rw [ghostCountIndicator_def, Set.indicator_of_notMem (show ω ∉ _ from hu), mul_zero]
      simp [hterm]
  calc (n : ℂ) * (∫ ω, Complex.exp (z * (ghostCostRV k m n ω : ℂ)) *
        (ghostEdgeMemInd k m n d b₀ ω : ℂ) ∂(ghostCostMeasure m n h))
      = ∑ _b : Fin n, ∫ ω, Complex.exp (z * (ghostCostRV k m n ω : ℂ)) *
          (ghostEdgeMemInd k m n d b₀ ω : ℂ) ∂(ghostCostMeasure m n h) := by simp
    _ = ∑ b : Fin n, ∫ ω, Complex.exp (z * (ghostCostRV k m n ω : ℂ)) *
          (ghostEdgeMemInd k m n d b ω : ℂ) ∂(ghostCostMeasure m n h) :=
          Finset.sum_congr rfl fun b _ ↦ (hcol b).symm
    _ = ∫ ω, ∑ b : Fin n, Complex.exp (z * (ghostCostRV k m n ω : ℂ)) *
          (ghostEdgeMemInd k m n d b ω : ℂ) ∂(ghostCostMeasure m n h) :=
          (integral_finsetSum Finset.univ fun b _ ↦ hint_b b).symm
    _ = (d : ℂ) * ghostExpectation k m n d h z := by
          rw [ghostExpectation_def, ← integral_const_mul]
          refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
          dsimp only; rw [← Finset.mul_sum, ← Complex.ofReal_sum, hsum_pt ω,
            Complex.ofReal_mul, Complex.ofReal_natCast]; ring

/-- Exact finite-$h$ integration identity (pre-limit form of Lemma 1):
for `1 ≤ k`, `k ≤ m`, `k ≤ n`, `0 < h`, and `z.re ≤ 0`,
$$\mathbb{E}_h[e^{z C_{k,m,n}} I_{k-1,m,n-1}(d)]
  = \mathbb{E}_h[e^{z C_{k-1,m,n-1}} I_{k-1,m,n-1}(d)]
    + \frac{d+1}{n} \frac{z}{h} \mathbb{E}_h[e^{z C_{k,m,n}} I_{k,m,n}(d+1)].$$ -/
theorem mixedGhostExpectation_eq_finite_h {k m n d : ℕ} (hk1 : 1 ≤ k) (hkm : k ≤ m)
    (hkn : k ≤ n) {h : ℝ} (hh : 0 < h) {z : ℂ} (hz : z.re ≤ 0) :
    mixedGhostExpectation k m n d h z =
      ghostExpectation (k - 1) m (n - 1) d h z +
        (((d + 1 : ℕ) : ℂ) / (n : ℂ)) * (z / (h : ℂ)) *
          ghostExpectation k m n (d + 1) h z := by
  have hn : 1 ≤ n := le_trans hk1 hkn
  have hfeas : k ≤ n - 1 ∨ 1 ≤ m := Or.inr (by omega)
  have hprob : ∀ e : Option (Fin m) × Fin n,
      IsProbabilityMeasure (expMeasure (ghostEdgeRate m n h e)) := fun e ↦
    isProbabilityMeasure_expMeasure (ghostEdgeRate_pos hh e)
  have := isProbabilityMeasure_ghostCostMeasure (m := m) (n := n) hh
  have := isProbabilityMeasure_expMeasure hh
  let e₀ : Option (Fin m) × Fin n := lastGhostEdge m n hn
  obtain ⟨N, e, k₀, hek₀, hmp⟩ :=
    measure_pi_split_coord (fun a : Option (Fin m) × Fin n ↦ expMeasure (ghostEdgeRate m n h a)) e₀
  let Ψ := (MeasurableEquiv.piCongrLeft (fun _ : Option (Fin m) × Fin n ↦ ℝ) e).symm.trans
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (N + 1) ↦ ℝ) k₀)
  let μ_rest : Measure (Fin N → ℝ) :=
    Measure.pi fun j : Fin N ↦ expMeasure (ghostEdgeRate m n h (e (k₀.succAbove j)))
  have hrate_e₀ : ghostEdgeRate m n h e₀ = h := by
    rw [ghostEdgeRate_def, lastGhostEdge_fst]
  have hmp' : MeasurePreserving Ψ (ghostCostMeasure m n h) ((expMeasure h).prod μ_rest) := by
    have hprod : (expMeasure h).prod μ_rest =
        (expMeasure (ghostEdgeRate m n h e₀)).prod μ_rest := by rw [hrate_e₀]
    rw [ghostCostMeasure_def, hprod]; exact hmp
  have hmp_symm : MeasurePreserving Ψ.symm ((expMeasure h).prod μ_rest) (ghostCostMeasure m n h) :=
    hmp'.symm
  have hΨ_update : ∀ (x : ℝ) (y : Fin N → ℝ),
      Ψ.symm (x, y) = Function.update (Ψ.symm (0, y)) e₀ x := by
    intro x y; ext a
    have hval : ∀ (t : ℝ) (z' : Option (Fin m) × Fin n), Ψ.symm (t, y) z' =
        Fin.insertNth (α := fun _ : Fin (N + 1) ↦ ℝ) k₀ t y (e.symm z') := fun t z' ↦ by
      simp [Ψ, MeasurableEquiv.piFinSuccAbove, MeasurableEquiv.piCongrLeft,
        Equiv.piCongrLeft, Fin.insertNthEquiv]
    by_cases ha : a = e₀
    · subst ha
      rw [Function.update_self, hval, show e.symm e₀ = k₀ by rw [← hek₀, Equiv.symm_apply_apply],
        Fin.insertNth_apply_same]
    · rw [Function.update_of_ne ha, hval, hval]
      obtain ⟨j, hj⟩ := Fin.exists_succAbove_eq fun h' : e.symm a = k₀ ↦
        ha (by rw [← hek₀, ← h', e.apply_symm_apply])
      rw [← hj, Fin.insertNth_apply_succAbove, Fin.insertNth_apply_succAbove]
  have hsub_ind_indep : ∀ (x : ℝ) (y : Fin N → ℝ),
      subgraphGhostCountIndicator (k - 1) m n d (Ψ.symm (x, y)) =
        subgraphGhostCountIndicator (k - 1) m n d (Ψ.symm (0, y)) := by
    intro x y
    rw [subgraphGhostCountIndicator_eq_comp_projSubgraph hn,
      subgraphGhostCountIndicator_eq_comp_projSubgraph hn]
    congr 1; ext ⟨r, b⟩
    have hne : (r, (⟨b.1, by omega⟩ : Fin n)) ≠ e₀ := by
      intro heq
      have h2 := congrArg (fun p : Option (Fin m) × Fin n ↦ p.2.1) heq
      have hsnd : e₀.2.1 = n - 1 := congrArg Fin.val (lastGhostEdge_snd m n hn)
      change b.1 = e₀.2.1 at h2; omega
    simp only [projSubgraph_def, embedSubgraphGhostEdge_apply, hΨ_update x y,
      Function.update_of_ne hne]
  have hae_pos_rest : ∀ᵐ y ∂μ_rest, ∀ a, a ≠ e₀ → 0 < Ψ.symm (0, y) a := by
    have hpos_all : ∀ᵐ p ∂((expMeasure h).prod μ_rest), ∀ a, 0 < Ψ.symm p a :=
      hmp_symm.quasiMeasurePreserving.ae (ae_pos_ghostCostMeasure hh)
    have hswap : ∀ᵐ y ∂μ_rest, ∀ᵐ x ∂(expMeasure h), ∀ a, 0 < Ψ.symm (x, y) a :=
      Measure.ae_ae_of_ae_prod (Measure.measurePreserving_swap.quasiMeasurePreserving.ae hpos_all)
    filter_upwards [hswap] with y hy
    obtain ⟨x, hx⟩ := hy.exists
    intro a ha
    have heq := congrFun (hΨ_update x y) a
    rw [Function.update_of_ne ha] at heq
    rw [← heq]; exact hx a
  have hint_lhs : Integrable (fun p : ℝ × (Fin N → ℝ) ↦
      Complex.exp (z * (ghostCostRV k m n (Ψ.symm p) : ℂ)) *
        (subgraphGhostCountIndicator (k - 1) m n d (Ψ.symm p) : ℂ))
      ((expMeasure h).prod μ_rest) :=
    (hmp_symm.integrable_comp_emb Ψ.symm.measurableEmbedding).mpr
      (integrable_mixedGhostExpectation_integrand hh hz)
  have hLHS : mixedGhostExpectation k m n d h z =
      ∫ y, (∫ x, Complex.exp (z * (ghostCostRV k m n (Ψ.symm (x, y)) : ℂ)) *
          (subgraphGhostCountIndicator (k - 1) m n d (Ψ.symm (x, y)) : ℂ) ∂(expMeasure h))
        ∂μ_rest := by
    rw [mixedGhostExpectation_def, ← hmp_symm.integral_comp' (f := Ψ.symm)
      (g := fun ω ↦ Complex.exp (z * (ghostCostRV k m n ω : ℂ)) *
        (subgraphGhostCountIndicator (k - 1) m n d ω : ℂ))]
    exact integral_prod_symm _ hint_lhs
  let F_break : (Option (Fin m) × Fin n → ℝ) → ℂ := fun ω ↦
    Set.indicator {ω | ω e₀ ∈ Set.Ico 0
        (minCostWithoutLastGhost k m n ω - minSubgraphGhostCost (k - 1) m n ω)}
      (fun ω ↦ Complex.exp (z * (ghostCostRV k m n ω : ℂ)) *
        (subgraphGhostCountIndicator (k - 1) m n d ω : ℂ)) ω
  have hmeas_minWithout : Measurable (minCostWithoutLastGhost k m n) := by
    have hcond : 1 ≤ n ∧ k ≤ n ∧ (k ≤ n - 1 ∨ 1 ≤ m) := ⟨hn, hkn, hfeas⟩
    have heq : minCostWithoutLastGhost k m n = fun ω ↦
        (ghostKMatchingsWithoutLastGhost m n k hn).inf'
          (ghostKMatchingsWithoutLastGhost_nonempty hn hkn hfeas) (matchingCost ω) := by
      ext ω; rw [minCostWithoutLastGhost_def, dite_eq_left_of_eq_true (eq_true hcond)]
    rw [heq]
    refine (Continuous.finset_inf'_apply _ fun M _ ↦ ?_).measurable
    simp_rw [matchingCost_def]
    exact continuous_finsetSum M fun a _ ↦ continuous_apply a
  have hmeas_Fbreak : Measurable F_break := by
    have hmeas_minSub : Measurable (minSubgraphGhostCost (k - 1) m n) := by
      have heq : minSubgraphGhostCost (k - 1) m n = subgraphGhostCostRV (k - 1) m n := by
        ext ω; rw [subgraphGhostCostRV_def]
      rw [heq]; exact measurable_subgraphGhostCostRV (k - 1) m n
    have hmeas_set : MeasurableSet {ω : Option (Fin m) × Fin n → ℝ |
        ω e₀ ∈ Set.Ico 0
          (minCostWithoutLastGhost k m n ω - minSubgraphGhostCost (k - 1) m n ω)} := by
      have h1 : MeasurableSet {ω : Option (Fin m) × Fin n → ℝ | 0 ≤ ω e₀} :=
        measurableSet_le measurable_const (measurable_pi_apply e₀)
      have h2 : MeasurableSet {ω : Option (Fin m) × Fin n → ℝ |
          ω e₀ < minCostWithoutLastGhost k m n ω - minSubgraphGhostCost (k - 1) m n ω} :=
        measurableSet_lt (measurable_pi_apply e₀) (hmeas_minWithout.sub hmeas_minSub)
      have hset_eq : {ω : Option (Fin m) × Fin n → ℝ |
          ω e₀ ∈ Set.Ico 0
            (minCostWithoutLastGhost k m n ω - minSubgraphGhostCost (k - 1) m n ω)} =
          {ω : Option (Fin m) × Fin n → ℝ | 0 ≤ ω e₀} ∩
          {ω : Option (Fin m) × Fin n → ℝ |
            ω e₀ < minCostWithoutLastGhost k m n ω - minSubgraphGhostCost (k - 1) m n ω} := by
        ext ω; simp [Set.mem_Ico]
      rw [hset_eq]; exact h1.inter h2
    exact ((Complex.continuous_exp.measurable.comp
        (measurable_const.mul (Complex.measurable_ofReal.comp (measurable_ghostCostRV k m n)))).mul
      (Complex.measurable_ofReal.comp
        (measurable_subgraphGhostCountIndicator (k - 1) m n d))).indicator hmeas_set
  have hint_Fbreak : Integrable F_break (ghostCostMeasure m n h) := by
    refine Integrable.of_bound hmeas_Fbreak.aestronglyMeasurable 1 ?_
    filter_upwards [ae_nonneg_ghostCostRV k m n hh] with ω hω
    by_cases hmem : ω e₀ ∈ Set.Ico 0
        (minCostWithoutLastGhost k m n ω - minSubgraphGhostCost (k - 1) m n ω)
    · dsimp only [F_break]
      rw [Set.indicator_of_mem (show ω ∈ {ω | ω e₀ ∈ Set.Ico 0
        (minCostWithoutLastGhost k m n ω - minSubgraphGhostCost (k - 1) m n ω)} from hmem)]
      exact norm_cexp_mul_indicator_le_one hz hω
        (subgraphGhostCountIndicator_nonneg (k - 1) m n d ω)
        (subgraphGhostCountIndicator_le_one (k - 1) m n d ω)
    · dsimp only [F_break]
      rw [Set.indicator_of_notMem (show ω ∉ {ω | ω e₀ ∈ Set.Ico 0
        (minCostWithoutLastGhost k m n ω - minSubgraphGhostCost (k - 1) m n ω)} from hmem),
        norm_zero]
      exact zero_le_one
  have hint_Fbreak_prod : Integrable (fun p : ℝ × (Fin N → ℝ) ↦ F_break (Ψ.symm p))
      ((expMeasure h).prod μ_rest) :=
    (hmp_symm.integrable_comp_emb Ψ.symm.measurableEmbedding).mpr hint_Fbreak
  have hint_sub : Integrable (fun ω ↦
      Complex.exp (z * (subgraphGhostCostRV (k - 1) m n ω : ℂ)) *
        (subgraphGhostCountIndicator (k - 1) m n d ω : ℂ)) (ghostCostMeasure m n h) := by
    have hmeas : Measurable (fun ω ↦
        Complex.exp (z * (subgraphGhostCostRV (k - 1) m n ω : ℂ)) *
          (subgraphGhostCountIndicator (k - 1) m n d ω : ℂ)) :=
      (Complex.continuous_exp.measurable.comp (measurable_const.mul
        (Complex.measurable_ofReal.comp (measurable_subgraphGhostCostRV (k - 1) m n)))).mul
        (Complex.measurable_ofReal.comp (measurable_subgraphGhostCountIndicator (k - 1) m n d))
    refine Integrable.of_bound hmeas.aestronglyMeasurable 1 ?_
    filter_upwards [ae_nonneg_subgraphGhostCostRV (k - 1) m n hh] with ω hω
    exact norm_cexp_mul_indicator_le_one hz hω
      (subgraphGhostCountIndicator_nonneg (k - 1) m n d ω)
      (subgraphGhostCountIndicator_le_one (k - 1) m n d ω)
  have hint_sub_prod : Integrable (fun p : ℝ × (Fin N → ℝ) ↦
      Complex.exp (z * (subgraphGhostCostRV (k - 1) m n (Ψ.symm p) : ℂ)) *
        (subgraphGhostCountIndicator (k - 1) m n d (Ψ.symm p) : ℂ))
      ((expMeasure h).prod μ_rest) :=
    (hmp_symm.integrable_comp_emb Ψ.symm.measurableEmbedding).mpr hint_sub
  have hinner : ∀ᵐ y ∂μ_rest,
      (∫ x, Complex.exp (z * (ghostCostRV k m n (Ψ.symm (x, y)) : ℂ)) *
          (subgraphGhostCountIndicator (k - 1) m n d (Ψ.symm (x, y)) : ℂ) ∂(expMeasure h)) =
      (∫ x, Complex.exp (z * (subgraphGhostCostRV (k - 1) m n (Ψ.symm (x, y)) : ℂ)) *
          (subgraphGhostCountIndicator (k - 1) m n d (Ψ.symm (x, y)) : ℂ) ∂(expMeasure h)) +
      (z / (h : ℂ)) * (∫ x, F_break (Ψ.symm (x, y)) ∂(expMeasure h)) := by
    filter_upwards [hae_pos_rest] with y hy
    let ω₀ := Ψ.symm (0, y)
    let c₀ := minSubgraphGhostCost (k - 1) m n ω₀
    let c_inf := minCostWithoutLastGhost k m n ω₀
    have hc_le : c₀ ≤ c_inf :=
      minSubgraphGhostCost_le_minCostWithoutLastGhost hn hk1 hkn hfeas
        (fun a ha ↦ (hy a ha).le)
    have hxstar_nn : 0 ≤ c_inf - c₀ := sub_nonneg.mpr hc_le
    let ind : ℂ := (subgraphGhostCountIndicator (k - 1) m n d ω₀ : ℂ)
    have hleft : (∫ x, Complex.exp (z * (ghostCostRV k m n (Ψ.symm (x, y)) : ℂ)) *
          (subgraphGhostCountIndicator (k - 1) m n d (Ψ.symm (x, y)) : ℂ) ∂(expMeasure h)) =
        (∫ x, Complex.exp (z * ((min (c₀ + x) (c₀ + (c_inf - c₀)) : ℝ) : ℂ))
          ∂(expMeasure h)) * ind := by
      rw [← integral_mul_const]
      refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
      dsimp only
      rw [hsub_ind_indep x y, ghostCostRV_def, hΨ_update x y,
        minGhostMatchingCost_update_lastGhost_eq hn hk1 hkn hfeas ω₀ x]
      simp [c₀, c_inf, ind, ω₀]
    have hfirst : (∫ x, Complex.exp (z * (subgraphGhostCostRV (k - 1) m n (Ψ.symm (x, y)) : ℂ)) *
          (subgraphGhostCountIndicator (k - 1) m n d (Ψ.symm (x, y)) : ℂ) ∂(expMeasure h)) =
        Complex.exp (z * (c₀ : ℂ)) * ind := by
      have hconst : (fun x : ℝ ↦
          Complex.exp (z * (subgraphGhostCostRV (k - 1) m n (Ψ.symm (x, y)) : ℂ)) *
            (subgraphGhostCountIndicator (k - 1) m n d (Ψ.symm (x, y)) : ℂ)) =
          fun _ ↦ Complex.exp (z * (c₀ : ℂ)) * ind := by
        ext x
        rw [hsub_ind_indep x y, subgraphGhostCostRV_def, hΨ_update x y,
          minSubgraphGhostCost_update_lastGhost (k := k - 1) hn ω₀ x]
      rw [hconst, integral_const, probReal_univ, one_smul]
    have hsecond : (∫ x, F_break (Ψ.symm (x, y)) ∂(expMeasure h)) =
        (∫ x in Set.Ico 0 (c_inf - c₀),
          Complex.exp (z * ((c₀ + x : ℝ) : ℂ)) ∂(expMeasure h)) * ind := by
      rw [← integral_mul_const, ← integral_indicator measurableSet_Ico]
      refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
      have he₀x : Ψ.symm (x, y) e₀ = x := by rw [hΨ_update x y, Function.update_self]
      have hmin_w : minCostWithoutLastGhost k m n (Ψ.symm (x, y)) = c_inf := by
        rw [hΨ_update x y, minCostWithoutLastGhost_update_lastGhost (k := k) hn ω₀ x]
      have hmin_s : minSubgraphGhostCost (k - 1) m n (Ψ.symm (x, y)) = c₀ := by
        rw [hΨ_update x y, minSubgraphGhostCost_update_lastGhost (k := k - 1) hn ω₀ x]
      simp only [F_break, Set.indicator_apply, Set.mem_ofPred_eq, he₀x, hmin_w, hmin_s]
      split_ifs with hx
      · rw [hsub_ind_indep x y, ghostCostRV_def, hΨ_update x y,
          minGhostMatchingCost_update_lastGhost_eq hn hk1 hkn hfeas ω₀ x,
          min_eq_left (by linarith [hx.2])]
      · rfl
    rw [hleft, hfirst, hsecond, integral_cexp_min_expMeasure hh hz c₀ hxstar_nn]
    ring
  have hbreak_int_eq : mixedGhostExpectation k m n d h z =
      ghostExpectation (k - 1) m (n - 1) d h z +
        (z / (h : ℂ)) * (∫ ω, F_break ω ∂(ghostCostMeasure m n h)) := by
    rw [hLHS, integral_congr_ae hinner,
      integral_add (hint_sub_prod.integral_prod_right)
        ((hint_Fbreak_prod.integral_prod_right).const_mul (z / (h : ℂ))),
      integral_const_mul, ← integral_prod_symm _ hint_sub_prod,
      ← integral_prod_symm _ hint_Fbreak_prod,
      hmp_symm.integral_comp' (f := Ψ.symm)
        (g := fun ω ↦ Complex.exp (z * (subgraphGhostCostRV (k - 1) m n ω : ℂ)) *
          (subgraphGhostCountIndicator (k - 1) m n d ω : ℂ)),
      hmp_symm.integral_comp' (f := Ψ.symm) (g := F_break),
      integral_cexp_subgraphGhostCostRV_mul_indicator_eq hn hh z]
  have hFbreak_ae : ∀ᵐ ω ∂(ghostCostMeasure m n h),
      F_break ω = Complex.exp (z * (ghostCostRV k m n ω : ℂ)) *
        (ghostEdgeMemInd k m n (d + 1) ⟨n - 1, by omega⟩ ω : ℂ) := by
    filter_upwards [ae_pos_ghostCostMeasure hh, ae_unique_minGhostKMatching (m := m) hkn hh]
      with ω hω_pos huniqN
    have hiff := lastGhost_event_iff (d := d) hn hk1 hkm hkn huniqN
    have h0le : 0 ≤ ω e₀ := (hω_pos e₀).le
    have he₀_eq : lastGhostEdge m n hn = (none, ⟨n - 1, by omega⟩) :=
      Prod.ext (lastGhostEdge_fst m n hn) (lastGhostEdge_snd m n hn)
    rw [he₀_eq] at hiff
    by_cases hmem : ω e₀ < minCostWithoutLastGhost k m n ω - minSubgraphGhostCost (k - 1) m n ω ∧
        HasUniqueMinSubgraphGhostWithCount (k - 1) m n d ω
    · have hIco : ω e₀ ∈ Set.Ico 0
          (minCostWithoutLastGhost k m n ω - minSubgraphGhostCost (k - 1) m n ω) := ⟨h0le, hmem.1⟩
      have hind1 : subgraphGhostCountIndicator (k - 1) m n d ω = 1 := by
        rw [subgraphGhostCountIndicator_def, Set.indicator_of_mem (show ω ∈ _ from hmem.2)]
      have hmem2 : ∃ N, IsGhostKMatching k N ∧ (ghostEdgeSet N).card = d + 1 ∧
          (none, (⟨n - 1, by omega⟩ : Fin n)) ∈ N ∧
          ∀ N', IsGhostKMatching k N' → N' ≠ N → matchingCost ω N < matchingCost ω N' :=
        hiff.mp (by rwa [← he₀_eq])
      have hind2 : ghostEdgeMemInd k m n (d + 1) ⟨n - 1, by omega⟩ ω = 1 :=
        Set.indicator_of_mem (show ω ∈ _ from hmem2) _
      dsimp only [F_break]
      rw [Set.indicator_of_mem (show ω ∈ {ω | ω e₀ ∈ Set.Ico 0
        (minCostWithoutLastGhost k m n ω - minSubgraphGhostCost (k - 1) m n ω)} from hIco),
        hind1, hind2]
    · have hnot2 : ¬ (∃ N, IsGhostKMatching k N ∧ (ghostEdgeSet N).card = d + 1 ∧
          (none, (⟨n - 1, by omega⟩ : Fin n)) ∈ N ∧
          ∀ N', IsGhostKMatching k N' → N' ≠ N → matchingCost ω N < matchingCost ω N') := by
        intro h2
        have h1 := hiff.mpr h2
        exact hmem (by rwa [← he₀_eq] at h1)
      have hind2 : ghostEdgeMemInd k m n (d + 1) ⟨n - 1, by omega⟩ ω = 0 :=
        Set.indicator_of_notMem (show ω ∉ _ from hnot2) _
      by_cases hIco : ω e₀ ∈ Set.Ico 0
          (minCostWithoutLastGhost k m n ω - minSubgraphGhostCost (k - 1) m n ω)
      · have hnot_sub : ¬ HasUniqueMinSubgraphGhostWithCount (k - 1) m n d ω := fun hs ↦
          hmem ⟨hIco.2, hs⟩
        have hind1 : subgraphGhostCountIndicator (k - 1) m n d ω = 0 := by
          rw [subgraphGhostCountIndicator_def, Set.indicator_of_notMem (show ω ∉ _ from hnot_sub)]
        dsimp only [F_break]
        rw [Set.indicator_of_mem (show ω ∈ {ω | ω e₀ ∈ Set.Ico 0
          (minCostWithoutLastGhost k m n ω - minSubgraphGhostCost (k - 1) m n ω)} from hIco),
          hind1, hind2]
      · dsimp only [F_break]
        rw [Set.indicator_of_notMem (show ω ∉ {ω | ω e₀ ∈ Set.Ico 0
          (minCostWithoutLastGhost k m n ω - minSubgraphGhostCost (k - 1) m n ω)} from hIco),
          hind2, Complex.ofReal_zero, mul_zero]
  rw [hbreak_int_eq, integral_congr_ae hFbreak_ae]
  have hsym := nsmul_integral_cexp_mul_ghostEdgeMemInd_eq (k := k) (m := m) (n := n)
    (d := d + 1) ⟨n - 1, by omega⟩ hh hz
  have hn_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hval : (∫ ω, Complex.exp (z * (ghostCostRV k m n ω : ℂ)) *
        (ghostEdgeMemInd k m n (d + 1) ⟨n - 1, by omega⟩ ω : ℂ)
        ∂(ghostCostMeasure m n h)) =
      (((d + 1 : ℕ) : ℂ) / (n : ℂ)) * ghostExpectation k m n (d + 1) h z := by
    apply mul_left_cancel₀ hn_ne
    rw [hsym]; field_simp [hn_ne]
  rw [hval]; ring

/-- Lemma 1: if `ghostExpectation (k - 1) m (n - 1) d h z / h ^ d` and
`ghostExpectation k m n (d + 1) h z / h ^ (d + 1)` converge as `h → 0⁺` to `L₁` and `L₂`, then
`mixedGhostExpectation k m n d h z / h ^ d` converges to `L₁ + ((d + 1) / n) * z * L₂`. -/
theorem tendsto_mixedGhostExpectation_div_pow {k m n d : ℕ} (hk1 : 1 ≤ k) (hkm : k ≤ m)
    (hkn : k ≤ n) {z : ℂ} (hz : z.re ≤ 0) {L₁ L₂ : ℂ}
    (hL₁ : Tendsto (fun h ↦ ghostExpectation (k - 1) m (n - 1) d h z / (h : ℂ) ^ d)
      (𝓝[>] 0) (𝓝 L₁))
    (hL₂ : Tendsto (fun h ↦ ghostExpectation k m n (d + 1) h z / (h : ℂ) ^ (d + 1))
      (𝓝[>] 0) (𝓝 L₂)) :
    Tendsto (fun h ↦ mixedGhostExpectation k m n d h z / (h : ℂ) ^ d)
      (𝓝[>] 0) (𝓝 (L₁ + (((d + 1 : ℕ) : ℂ) / (n : ℂ)) * z * L₂)) := by
  have hlim := hL₁.add (hL₂.const_mul ((((d + 1 : ℕ) : ℂ) / (n : ℂ)) * z))
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with h (hh : 0 < h)
  have hh_ne : (h : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hh.ne'
  rw [mixedGhostExpectation_eq_finite_h hk1 hkm hkn hh hz]
  rw [add_div, pow_succ]
  congr 1
  field_simp [hh_ne]

/-- The $d = 0$ recursion (`\eqref{d=0}`): if `ghostExpectation k m n 1 h z / h → L₁` as `h → 0⁺`,
then `complexMGF k m n z = (z / n) * L₁ + complexMGF (k - 1) m (n - 1) z`. -/
theorem complexMGF_eq_recursion_zero {k m n : ℕ} (hk1 : 1 ≤ k) (hkm : k ≤ m) (hkn : k ≤ n)
    {z : ℂ} (hz : z.re ≤ 0) {L₁ : ℂ}
    (hL₁ : Tendsto (fun h ↦ ghostExpectation k m n 1 h z / (h : ℂ)) (𝓝[>] 0) (𝓝 L₁)) :
    complexMGF k m n z = (z / (n : ℂ)) * L₁ + complexMGF (k - 1) m (n - 1) z := by
  have h0_sub : Tendsto (fun h ↦ ghostExpectation (k - 1) m (n - 1) 0 h z / (h : ℂ) ^ 0)
      (𝓝[>] 0) (𝓝 (complexMGF (k - 1) m (n - 1) z)) := by
    simpa using tendsto_ghostExpectation_zero (by omega : k - 1 ≤ m) (by omega : k - 1 ≤ n - 1) hz
  have h1 : Tendsto (fun h ↦ ghostExpectation k m n (0 + 1) h z / (h : ℂ) ^ (0 + 1))
      (𝓝[>] 0) (𝓝 L₁) := by
    simpa using hL₁
  have hmix1 := tendsto_mixedGhostExpectation_div_pow (d := 0) hk1 hkm hkn hz h0_sub h1
  have hmix2 : Tendsto (fun h ↦ mixedGhostExpectation k m n 0 h z / (h : ℂ) ^ 0)
      (𝓝[>] 0) (𝓝 (complexMGF k m n z)) := by
    simpa using tendsto_mixedGhostExpectation_zero hk1 hkm hkn hz
  have heq := tendsto_nhds_unique hmix2 hmix1
  rw [heq]; push_cast; ring

end IntegrationLemma

end

end Papers.arxiv_2602_07563
