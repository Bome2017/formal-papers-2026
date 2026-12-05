module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicolas Fraiman, Michael Nisenzon, "Exact
   recovery for seeded graph matching", arXiv:2602.06832, https://arxiv.org/abs/2602.06832.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_06832.AlgorithmsRelaxed
public import Papers.arxiv_2602_06832.Model

import PaperLib.Probability.Concentration.Bennett
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Papers.arxiv_2602_06832.ScoreConcentration

/-!
# Unrevealed-Degree Concentration for Seeded Correlated SBMs

Finite-sample and asymptotic upper-tail concentration bounds for vertex degrees in the unrevealed
induced subgraphs of `A` and `B` under the Seeded Correlated Stochastic Block Model (`SCSBM`)
from Nicolas Fraiman and Michael Nisenzon, *Exact recovery for seeded graph matching*
(`arXiv:2602.06832`).

## Main declarations

- `unrevealedDegrees_bounded_whp`: uniform constant-degree upper bound on the unrevealed induced
  subgraphs of `A` and `B` with high probability.
-/

@[expose] public section

namespace Papers.arxiv_2602_06832

open MeasureTheory ProbabilityTheory unitInterval Filter
open scoped ENNReal NNReal

section DegreeConcentration

private lemma degree_upper_tail_finite {V : Type*} [Fintype V] [DecidableEq V]
    (isB : Bool) (T : Finset V) (π : Equiv.Perm V) (v : V) (lab : V → Bool)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (s : unitInterval) {t M : ℝ} (ht : 0 < t)
    (hM_bound : (T.card : ℝ) * (max a b * Real.log (Fintype.card V) / Fintype.card V) ≤ M)
    (hMt : M ≤ t) :
    (scbmModelMeasure a b s lab).real
      {ω | by
        classical
        exact t ≤ ((T.filter fun u ↦
          if isB then (graphB π ω).Adj v u else (graphA ω).Adj v u).card : ℝ)} ≤
      if M = 0 then 0 else Real.exp (-M * bennettRate (t / M - 1)) := by
  classical
  let adj : SCBMOmega V → V → Prop := fun ω u ↦
    if isB then (graphB π ω).Adj v u else (graphA ω).Adj v u
  let S := T.erase v; let X : S → SCBMOmega V → ℝ := fun u ω ↦ if adj ω u.1 then 1 else 0
  let p : Equiv.Perm V := if isB then π else 1
  have hne_p : ∀ u : S, p.symm v ≠ p.symm u.1 := fun u ↦
    p.symm.injective.ne (ne_comm.mp (Finset.ne_of_mem_erase u.2))
  let B : S → Finset (EdgeIndex V) := fun u ↦ {mkEdgeIndex (hne_p u)}
  have hB : Pairwise fun u₁ u₂ : S ↦ Disjoint (B u₁) (B u₂) := fun u₁ u₂ hne ↦ by
    refine Finset.disjoint_singleton.mpr fun heq ↦ ?_
    rw [mkEdgeIndex_eq_iff] at heq; rcases heq with ⟨_, hu⟩ | ⟨h1, _⟩
    · exact hne (Subtype.ext (p.symm.injective hu))
    · exact (Finset.ne_of_mem_erase u₂.2) (p.symm.injective h1.symm)
  let g : ∀ u : S, (B u → Bool × Bool × Bool) → ℝ := fun u f ↦
    let e : B u := ⟨mkEdgeIndex (hne_p u), Finset.mem_singleton_self _⟩
    if (f e).1 = true ∧ (if isB then (f e).2.2 else (f e).2.1) = true then 1 else 0
  have hind : iIndepFun X (scbmModelMeasure a b s lab) := by
    have heq_fn : (fun u : S ↦ fun ω : SCBMOmega V ↦ g u (fun e : B u ↦ ω e.1)) = X := by
      ext u ω; cases isB
      · have hvu : v ≠ u.1 := ne_comm.mp (Finset.ne_of_mem_erase u.2)
        have hmk : mkEdgeIndex (hne_p u) = mkEdgeIndex hvu := by
          rw [mkEdgeIndex_eq_iff]; left
          simp only [p, Bool.false_eq_true, ↓reduceIte]; exact ⟨rfl, rfl⟩
        simp [g, X, adj, hmk, graphA_adj_of_ne ω hvu]
      · have hvu : π.symm v ≠ π.symm u.1 :=
          π.symm.injective.ne (ne_comm.mp (Finset.ne_of_mem_erase u.2))
        have hmk : mkEdgeIndex (hne_p u) = mkEdgeIndex hvu := by
          rw [mkEdgeIndex_eq_iff]; left; simp [p]
        simp [g, X, adj, hmk, graphB_adj_apply, graphBPrime_adj_of_ne ω hvu]
    rw [scbmModelMeasure_def, ← heq_fn]
    exact iIndepFun_disjointBlocks_scbmBaseMeasure (edgeProb (Fintype.card V) a b lab) s hB g
      fun _ ↦ Measurable.of_discrete
  have hadj_meas : ∀ u : V, MeasurableSet {ω : SCBMOmega V | adj ω u} := fun u ↦ by
    cases isB
    · simpa [adj] using measurableSet_adj_graphA v u
    · simpa [adj] using measurableSet_adj_graphB π v u
  have hmeas : ∀ u ∈ (Finset.univ : Finset S), AEMeasurable (X u) (scbmModelMeasure a b s lab) :=
    fun u _ ↦ (Measurable.ite (hadj_meas u.1) measurable_const measurable_const).aemeasurable
  have h01 : ∀ u ∈ (Finset.univ : Finset S), ∀ᵐ ω ∂(scbmModelMeasure a b s lab),
      X u ω ∈ Set.Icc (0 : ℝ) 1 :=
    fun _ _ ↦ Filter.Eventually.of_forall fun ω ↦ by dsimp [X]; split_ifs <;> norm_num
  have hsum_eq : {ω : SCBMOmega V | t ≤ ((T.filter fun u ↦ adj ω u).card : ℝ)} =
      {ω : SCBMOmega V | t ≤ ∑ u ∈ (Finset.univ : Finset S), X u ω} := by
    ext ω
    have hfilt : T.filter (fun u ↦ adj ω u) = S.filter (fun u ↦ adj ω u) := by
      ext u; simp only [Finset.mem_filter, S, Finset.mem_erase]
      refine ⟨fun ⟨hu, hadj⟩ ↦ ⟨⟨fun h ↦ ?_, hu⟩, hadj⟩, fun ⟨⟨_, hu⟩, hadj⟩ ↦ ⟨hu, hadj⟩⟩
      cases isB
      · simp only [adj, Bool.false_eq_true, ↓reduceIte] at hadj
        exact (graphA ω).loopless.irrefl v (h ▸ hadj)
      · simp only [adj, ↓reduceIte] at hadj
        exact (graphB π ω).loopless.irrefl v (h ▸ hadj)
    have hcard_eq : ((T.filter fun u ↦ adj ω u).card : ℝ) =
        ∑ u ∈ (Finset.univ : Finset S), X u ω := by
      rw [hfilt, Finset.card_filter, Nat.cast_sum, ← Finset.sum_attach S]
      exact Finset.sum_congr rfl fun u _ ↦ by dsimp [X]; split_ifs <;> simp
    simp only [Set.mem_ofPred_eq, hcard_eq]
  have hlog : 0 ≤ Real.log (Fintype.card V : ℝ) := by
    rcases Nat.eq_zero_or_pos (Fintype.card V) with h0 | hn
    · simp only [h0, Nat.cast_zero, Real.log_zero, le_refl]
    · exact Real.log_nonneg (by exact_mod_cast hn)
  have hcoeff_nn : 0 ≤ max a b * Real.log (Fintype.card V) / Fintype.card V :=
    div_nonneg (mul_nonneg (le_max_of_le_left ha) hlog) (Nat.cast_nonneg _)
  have hle_sum : ∑ u ∈ (Finset.univ : Finset S), (scbmModelMeasure a b s lab)[X u] ≤ M := by
    refine le_trans ?_ hM_bound
    have heach : ∀ u : S, (scbmModelMeasure a b s lab)[X u] ≤
        max a b * Real.log (Fintype.card V) / Fintype.card V := fun u ↦ by
      dsimp [X]; rw [integral_ite_one_zero (scbmModelMeasure a b s lab) (hadj_meas u.1)]
      have hprob_eq : (scbmModelMeasure a b s lab).real {ω | adj ω u.1} =
          (edgeProb (Fintype.card V) a b lab (mkEdgeIndex (hne_p u)) : ℝ) * (s : ℝ) := by
        cases isB
        · have hvu : v ≠ u.1 := ne_comm.mp (Finset.ne_of_mem_erase u.2)
          have hmk : mkEdgeIndex (hne_p u) = mkEdgeIndex hvu := by
            rw [mkEdgeIndex_eq_iff]; left
            simp only [p, Bool.false_eq_true, ↓reduceIte]; exact ⟨rfl, rfl⟩
          rw [show {ω : SCBMOmega V | adj ω u.1} = {ω : SCBMOmega V | (graphA ω).Adj v u.1} by
              ext ω; simp [adj], hmk, scbmModelMeasure_def, scbmBaseMeasure_real_adj_graphA _ s hvu]
        · have hvu : π.symm v ≠ π.symm u.1 :=
            π.symm.injective.ne (ne_comm.mp (Finset.ne_of_mem_erase u.2))
          have hmk : mkEdgeIndex (hne_p u) = mkEdgeIndex hvu := by
            rw [mkEdgeIndex_eq_iff]; left; simp [p]
          rw [show {ω : SCBMOmega V | adj ω u.1} =
              {ω : SCBMOmega V | (graphBPrime ω).Adj (π.symm v) (π.symm u.1)} by
              ext ω; simp [adj, graphB_adj_apply],
            hmk, scbmModelMeasure_def, scbmBaseMeasure_real_adj_graphBPrime _ s hvu]
      rw [hprob_eq]
      exact (mul_le_mul_of_nonneg_left (unitInterval.le_one s) (unitInterval.nonneg _)).trans
        (by rw [mul_one]; exact edgeProb_coe_le_max (Fintype.card V) ha hb lab _)
    calc ∑ u ∈ (Finset.univ : Finset S), (scbmModelMeasure a b s lab)[X u]
        ≤ ∑ _u ∈ (Finset.univ : Finset S), max a b * Real.log (Fintype.card V) / Fintype.card V :=
          Finset.sum_le_sum fun u _ ↦ heach u
      _ = (S.card : ℝ) * (max a b * Real.log (Fintype.card V) / Fintype.card V) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]
      _ ≤ (T.card : ℝ) * (max a b * Real.log (Fintype.card V) / Fintype.card V) :=
          mul_le_mul_of_nonneg_right (Nat.cast_le.mpr Finset.card_erase_le) hcoeff_nn
  change (scbmModelMeasure a b s lab).real {ω | t ≤ ((T.filter fun u ↦ adj ω u).card : ℝ)} ≤ _
  rw [hsum_eq]
  rcases (le_trans (mul_nonneg (Nat.cast_nonneg _) hcoeff_nn) hM_bound : 0 ≤ M).eq_or_lt with
    hM0 | hM_pos
  · rw [ite_eq_left_iff.mpr (fun hne ↦ absurd hM0.symm hne)]
    have hsum0 : ∑ u ∈ (Finset.univ : Finset S), (scbmModelMeasure a b s lab)[X u] = 0 :=
      le_antisymm (hle_sum.trans hM0.symm.le) (Finset.sum_nonneg fun u _ ↦
        integral_nonneg_of_ae ((h01 u (Finset.mem_univ u)).mono fun _ hω ↦ hω.1))
    exact (measureReal_sum_ge_eq_zero_of_sum_integral_eq_zero hmeas h01 hsum0 ht).le
  · rw [ite_eq_right_iff.mpr (fun heq ↦ absurd heq hM_pos.ne')]
    exact measureReal_sum_ge_le_exp_bennettRate_of_sum_integral_le hind hmeas h01 ht hMt hle_sum

private lemma degree_even_tail_bound {α : ℝ}
    {Rseq : (n : ℕ) → Finset (Fin n)} {labSeq : (n : ℕ) → Fin n → Bool}
    (hadm : IsAdmissibleSCBMSeq α Rseq labSeq) {a : ℝ} (ha : 0 < a) (b : ℝ) :
    ∃ K : ℕ, 0 < K ∧ ∃ M₁ : ℕ, ∀ m ≥ M₁,
      let nr : ℝ := ((2 * m + 2 : ℕ) : ℝ)
      let M : ℝ := (2 * max a b) * (Real.log nr / nr ^ α)
      0 < M ∧ M ≤ (K : ℝ) + 1 ∧
        Real.exp (-M * bennettRate (((K : ℝ) + 1) / M - 1)) ≤ nr ^ (-2 : ℝ) ∧
        ((unrevealedSet (Rseq (2 * m + 2))).card : ℝ) *
          (max a b * Real.log (Fintype.card (Fin (2 * m + 2))) /
            Fintype.card (Fin (2 * m + 2))) ≤ M := by
  set K : ℕ := Nat.ceil (2 / α) + 3
  have hK_alpha : 2 < (K : ℝ) * α := by
    have h1 : 2 ≤ (Nat.ceil (2 / α) : ℝ) * α := (div_le_iff₀ hadm.alpha_mem.1).mp (Nat.le_ceil _)
    rw [show (K : ℝ) = (Nat.ceil (2 / α) : ℝ) + 3 by dsimp [K]; push_cast; ring]
    nlinarith [hadm.alpha_mem.1]
  have hM_le_K : ∀ᶠ m : ℕ in atTop,
      (2 * max a b) * (Real.log (2 * m + 2 : ℝ) / (2 * m + 2 : ℝ) ^ α) ≤ (K : ℝ) + 1 :=
    ((by simpa using ((isLittleO_log_rpow_atTop hadm.alpha_mem.1).tendsto_div_nhds_zero.comp
      tendsto_atTop_two_mul_add_two).const_mul (2 * max a b) : Tendsto (fun m : ℕ ↦
      (2 * max a b) * (Real.log (2 * m + 2 : ℝ) / (2 * m + 2 : ℝ) ^ α)) atTop (nhds 0)).eventually
      (gt_mem_nhds (by positivity : (0 : ℝ) < (K : ℝ) + 1))).mono fun _ h ↦ h.le
  set η : ℝ := ((K + 1 : ℝ) * α - 2) / 2
  have hη_pos : 0 < η := by dsimp [η]; linarith [hadm.alpha_mem.1, hK_alpha]
  have hrate_ev : ∀ᶠ m : ℕ in atTop,
      ((K : ℝ) + 1) * (1 - Real.log ((K + 1 : ℝ) / (2 * max a b)) +
          Real.log (Real.log (2 * m + 2 : ℝ))) ≤ η * Real.log (2 * m + 2 : ℝ) := by
    have hdiv_tend : Tendsto (fun m : ℕ ↦ (((K : ℝ) + 1) * (1 - Real.log ((K + 1 : ℝ) /
        (2 * max a b)) + Real.log (Real.log (2 * m + 2 : ℝ)))) /
        Real.log (2 * m + 2 : ℝ)) atTop (nhds 0) := by
      rw [show (fun m : ℕ ↦ (((K : ℝ) + 1) * (1 - Real.log ((K + 1 : ℝ) / (2 * max a b)) +
          Real.log (Real.log (2 * m + 2 : ℝ)))) / Real.log (2 * m + 2 : ℝ)) =
          fun m : ℕ ↦ ((K : ℝ) + 1) * (Real.log (Real.log (2 * m + 2 : ℝ)) /
            Real.log (2 * m + 2 : ℝ)) + (((K : ℝ) + 1) *
            (1 - Real.log ((K + 1 : ℝ) / (2 * max a b)))) / Real.log (2 * m + 2 : ℝ) by ext m; ring]
      have hloglog : Tendsto (fun m : ℕ ↦
          Real.log (Real.log (2 * m + 2 : ℝ)) / Real.log (2 * m + 2 : ℝ)) atTop (nhds 0) :=
        Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp
          (Real.tendsto_log_atTop.comp tendsto_atTop_two_mul_add_two)
      simpa using (hloglog.const_mul ((K : ℝ) + 1)).add
        ((tendsto_const_nhds (x := ((K : ℝ) + 1) *
          (1 - Real.log ((K + 1 : ℝ) / (2 * max a b))))).div_atTop
          (Real.tendsto_log_atTop.comp tendsto_atTop_two_mul_add_two))
    filter_upwards [hdiv_tend.eventually (gt_mem_nhds hη_pos),
      (Real.tendsto_log_atTop.comp tendsto_atTop_two_mul_add_two).eventually_gt_atTop 0]
      with m hm hln
    exact (div_lt_iff₀ hln).mp hm |>.le
  obtain ⟨M₁, hM₁⟩ := eventually_atTop.mp ((admissible_card_unrevealedSet_eventually_le hadm).and
    (hM_le_K.and (hrate_ev.and
      ((Real.tendsto_log_atTop.comp tendsto_atTop_two_mul_add_two).eventually_gt_atTop 0))))
  refine ⟨K, by dsimp [K]; omega, M₁, fun m hm ↦ ?_⟩
  rcases hM₁ m hm with ⟨hU_le, hMK, hrate, hln_pos⟩
  set nr : ℝ := ((2 * m + 2 : ℕ) : ℝ); have hn_pos : 0 < nr := by dsimp [nr]; positivity
  have hln' : 0 < Real.log nr := by
    simpa [nr, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] using hln_pos
  set M : ℝ := (2 * max a b) * (Real.log nr / nr ^ α)
  have hM_pos : 0 < M := by
    have : 0 < max a b := lt_max_of_lt_left ha
    have : 0 < nr ^ α := Real.rpow_pos_of_pos hn_pos α; positivity
  refine ⟨hM_pos, by simpa [M, nr, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] using hMK, ?_, ?_⟩
  · have hben : -M * bennettRate (((K : ℝ) + 1) / M - 1) ≤
        ((K : ℝ) + 1) - ((K : ℝ) + 1) * Real.log (((K : ℝ) + 1) / M) := by
      rw [bennettRate_def, show 1 + (((K : ℝ) + 1) / M - 1) = ((K : ℝ) + 1) / M by ring,
        show -M * ((((K : ℝ) + 1) / M) * Real.log (((K : ℝ) + 1) / M) -
          (((K : ℝ) + 1) / M - 1)) =
          ((K : ℝ) + 1) - ((K : ℝ) + 1) * Real.log (((K : ℝ) + 1) / M) - M by
          field_simp [hM_pos.ne']; ring]; linarith
    have hm_pos : 0 < max a b := lt_max_of_lt_left ha
    have hpow_pos : 0 < nr ^ α := Real.rpow_pos_of_pos hn_pos α
    have hlog_eq : Real.log (((K : ℝ) + 1) / M) = Real.log ((K + 1 : ℝ) / (2 * max a b)) +
        (α * Real.log nr - Real.log (Real.log nr)) := by
      rw [show ((K : ℝ) + 1) / M = ((K + 1 : ℝ) / (2 * max a b)) * (nr ^ α / Real.log nr) by
          dsimp [M]; field_simp [hm_pos.ne', hpow_pos.ne', hln'.ne'],
        Real.log_mul (by positivity) (div_pos hpow_pos hln').ne',
        Real.log_div hpow_pos.ne' hln'.ne', Real.log_rpow hn_pos]
    rw [show nr ^ (-2 : ℝ) = Real.exp (-2 * Real.log nr) by
      rw [Real.rpow_def_of_pos hn_pos, mul_comm]]
    refine Real.exp_le_exp.mpr (hben.trans ?_); rw [hlog_eq]
    have hrate' : ((K : ℝ) + 1) * (1 - Real.log ((K + 1 : ℝ) / (2 * max a b)) +
        Real.log (Real.log nr)) ≤ η * Real.log nr := by
      simpa [nr, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] using hrate
    have hcoef : -(((K : ℝ) + 1) * α) + η ≤ -2 := by
      dsimp [η]; have : 2 < ((K : ℝ) + 1) * α := by nlinarith [hadm.alpha_mem.1, hK_alpha]
      linarith
    linarith [mul_le_mul_of_nonneg_right hcoef hln'.le]
  · rw [Fintype.card_fin]
    have hU_le' : ((unrevealedSet (Rseq (2 * m + 2))).card : ℝ) ≤ 2 * nr ^ (1 - α) := by
      simpa [nr, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] using hU_le
    have hpow_eq : nr ^ (1 - α) / nr = (1 : ℝ) / nr ^ α := by
      rw [Real.rpow_sub hn_pos, Real.rpow_one, div_div, mul_comm (nr ^ α),
        ← div_div, div_self hn_pos.ne']
    have ha' : 0 ≤ max a b := le_max_of_le_left ha.le
    calc ((unrevealedSet (Rseq (2 * m + 2))).card : ℝ) * (max a b * Real.log nr / nr)
        ≤ (2 * nr ^ (1 - α)) * (max a b * Real.log nr / nr) := by gcongr
      _ = (2 * max a b) * (Real.log nr * (nr ^ (1 - α) / nr)) := by ring
      _ = M := by rw [hpow_eq, mul_one_div]

/-- **Constant-degree bound on unrevealed subgraphs**: for an admissible SCSBM sequence, `a, b > 0`,
and `s ∈ [0, 1]`, there exists a constant `K > 0` such that with probability `1 - o(1)` (uniformly
over all `π`), every vertex in `U_n` has at most `K` `U_n`-neighbors in `A` and every vertex in
`V \ π(R_n)` has at most `K` `(V \ π(R_n))`-neighbors in `B`. -/
theorem unrevealedDegrees_bounded_whp {α : ℝ}
    {Rseq : (n : ℕ) → Finset (Fin n)} {labSeq : (n : ℕ) → Fin n → Bool}
    (hadm : IsAdmissibleSCBMSeq α Rseq labSeq)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (s : unitInterval) :
    ∃ K : ℕ, 0 < K ∧ ∃ err : ℕ → ℝ, Tendsto err atTop (nhds 0) ∧
      ∀ m : ℕ, ∀ (π : Equiv.Perm (Fin (2 * m + 2))),
        let n := 2 * m + 2
        1 - err m ≤
          (scbmModelMeasure a b s (labSeq n)).real
            {ω | by
              classical
              exact (∀ w ∈ unrevealedSet (Rseq n),
                  ((unrevealedSet (Rseq n)).filter fun u ↦ (graphA ω).Adj w u).card ≤ K) ∧
                (∀ v ∈ unrevealedTarget (Rseq n) π,
                  ((unrevealedTarget (Rseq n) π).filter fun u ↦ (graphB π ω).Adj v u).card ≤
                    K)} := by
  classical
  obtain ⟨K, hK, M₁, hM₁⟩ := degree_even_tail_bound hadm ha b
  let err : ℕ → ℝ := fun m ↦ if m < M₁ then 1 else 2 * (2 * m + 2 : ℝ) ^ (-1 : ℝ)
  refine ⟨K, hK, err, (by simpa using ((tendsto_rpow_neg_atTop zero_lt_one).comp
      tendsto_atTop_two_mul_add_two).const_mul 2 :
      Tendsto (fun m : ℕ ↦ 2 * (2 * m + 2 : ℝ) ^ (-1 : ℝ)) atTop (nhds 0)).congr'
      (eventually_atTop.mpr ⟨M₁, fun m hm ↦ by simp [err, Nat.not_lt.mpr hm]⟩),
    fun m π ↦ ?_⟩; dsimp only
  by_cases hm : m < M₁
  · dsimp [err]; rw [ite_eq_left hm, sub_self]; exact measureReal_nonneg
  · rcases hM₁ m (Nat.not_lt.mp hm) with ⟨hM_pos, hMK', hexp_bound, hM_bound_U⟩
    dsimp [err]; rw [ite_eq_right hm]
    set nr : ℝ := ((2 * m + 2 : ℕ) : ℝ); have hn_pos : 0 < nr := by dsimp [nr]; positivity
    set M : ℝ := (2 * max a b) * (Real.log nr / nr ^ α)
    have hM_bound_T : ((unrevealedTarget (Rseq (2 * m + 2)) π).card : ℝ) *
        (max a b * Real.log (Fintype.card (Fin (2 * m + 2))) /
          Fintype.card (Fin (2 * m + 2))) ≤ M := by
      rwa [card_unrevealedTarget_eq_card_unrevealedSet π.injective.injOn]
    let EA : Fin (2 * m + 2) → Set (SCBMOmega (Fin (2 * m + 2))) := fun w ↦
      {ω | (K : ℝ) + 1 ≤
        ((unrevealedSet (Rseq (2 * m + 2))).filter fun u ↦ (graphA ω).Adj w u).card}
    let EB : Fin (2 * m + 2) → Set (SCBMOmega (Fin (2 * m + 2))) := fun v ↦
      {ω | (K : ℝ) + 1 ≤
        ((unrevealedTarget (Rseq (2 * m + 2)) π).filter fun u ↦ (graphB π ω).Adj v u).card}
    let E : Set (SCBMOmega (Fin (2 * m + 2))) :=
      (⋃ w ∈ unrevealedSet (Rseq (2 * m + 2)), EA w) ∪
        (⋃ v ∈ unrevealedTarget (Rseq (2 * m + 2)) π, EB v)
    have hdeg_meas : ∀ (T : Finset (Fin (2 * m + 2))) (isB : Bool) (v : Fin (2 * m + 2)),
        MeasurableSet {ω : SCBMOmega (Fin (2 * m + 2)) | (K : ℝ) + 1 ≤
          ((T.filter fun u ↦ if isB then (graphB π ω).Adj v u else (graphA ω).Adj v u).card :
            ℝ)} := fun T isB v ↦ by
      refine measurableSet_le measurable_const ?_
      rw [show (fun ω : SCBMOmega (Fin (2 * m + 2)) ↦
          ((T.filter fun u ↦
            if isB then (graphB π ω).Adj v u else (graphA ω).Adj v u).card : ℝ)) =
          fun ω ↦ ∑ u ∈ T,
            if (if isB then (graphB π ω).Adj v u else (graphA ω).Adj v u) then (1 : ℝ) else 0 by
        ext ω; rw [Finset.card_filter, Nat.cast_sum]
        exact Finset.sum_congr rfl fun u _ ↦ by split_ifs <;> simp]
      refine Finset.measurable_sum T fun u _ ↦
        Measurable.ite ?_ measurable_const measurable_const
      cases isB
      · simpa using measurableSet_adj_graphA v u
      · simpa using measurableSet_adj_graphB π v u
    have hE_meas : MeasurableSet E :=
      (Finset.measurableSet_biUnion (unrevealedSet (Rseq (2 * m + 2))) fun w _ ↦ by
        simpa [EA] using hdeg_meas _ false w).union
        (Finset.measurableSet_biUnion (unrevealedTarget (Rseq (2 * m + 2)) π) fun v _ ↦ by
          simpa [EB] using hdeg_meas _ true v)
    have hsum_union : ∀ (T : Finset (Fin (2 * m + 2)))
        (F : Fin (2 * m + 2) → Set (SCBMOmega (Fin (2 * m + 2)))),
        (∀ x ∈ T, (scbmModelMeasure a b s (labSeq (2 * m + 2))).real (F x) ≤ nr ^ (-2 : ℝ)) →
        (scbmModelMeasure a b s (labSeq (2 * m + 2))).real (⋃ x ∈ T, F x) ≤ nr ^ (-1 : ℝ) :=
      fun T F hterm ↦ calc (scbmModelMeasure a b s (labSeq (2 * m + 2))).real (⋃ x ∈ T, F x)
          ≤ ∑ x ∈ T, (scbmModelMeasure a b s (labSeq (2 * m + 2))).real (F x) :=
            measureReal_biUnion_finset_le _ _
        _ ≤ ∑ _x ∈ T, nr ^ (-2 : ℝ) := Finset.sum_le_sum hterm
        _ = (T.card : ℝ) * nr ^ (-2 : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ nr * nr ^ (-2 : ℝ) := by
            gcongr; dsimp [nr]; exact_mod_cast (by
              have h := Finset.card_le_univ T; rwa [Fintype.card_fin] at h)
        _ = nr ^ (-1 : ℝ) := by
            nth_rw 1 [← Real.rpow_one nr]; rw [← Real.rpow_add hn_pos]; congr 1; ring
    have hE_prob : (scbmModelMeasure a b s (labSeq (2 * m + 2))).real E ≤ 2 * nr ^ (-1 : ℝ) :=
      (measureReal_union_le _ _).trans (by
        rw [show 2 * nr ^ (-1 : ℝ) = nr ^ (-1 : ℝ) + nr ^ (-1 : ℝ) by ring]
        refine add_le_add (hsum_union _ EA fun w _ ↦ ?_) (hsum_union _ EB fun v _ ↦ ?_)
        · have h := degree_upper_tail_finite false (unrevealedSet (Rseq (2 * m + 2))) π w
            (labSeq (2 * m + 2)) ha.le hb.le s (by positivity : (0 : ℝ) < (K : ℝ) + 1)
            hM_bound_U hMK'
          rw [ite_eq_right hM_pos.ne'] at h
          exact (by simpa [EA] using h :
            (scbmModelMeasure a b s (labSeq (2 * m + 2))).real (EA w) ≤
              Real.exp (-M * bennettRate (((K : ℝ) + 1) / M - 1))).trans hexp_bound
        · have h := degree_upper_tail_finite true (unrevealedTarget (Rseq (2 * m + 2)) π) π v
            (labSeq (2 * m + 2)) ha.le hb.le s (by positivity : (0 : ℝ) < (K : ℝ) + 1)
            hM_bound_T hMK'
          rw [ite_eq_right hM_pos.ne'] at h
          exact (by simpa [EB] using h :
            (scbmModelMeasure a b s (labSeq (2 * m + 2))).real (EB v) ≤
              Real.exp (-M * bennettRate (((K : ℝ) + 1) / M - 1))).trans hexp_bound)
    have hsub : Eᶜ ⊆ {ω | (∀ w ∈ unrevealedSet (Rseq (2 * m + 2)),
        ((unrevealedSet (Rseq (2 * m + 2))).filter fun u ↦ (graphA ω).Adj w u).card ≤ K) ∧
        (∀ v ∈ unrevealedTarget (Rseq (2 * m + 2)) π,
          ((unrevealedTarget (Rseq (2 * m + 2)) π).filter fun u ↦ (graphB π ω).Adj v u).card ≤
            K)} := fun ω hω ↦ ⟨fun w hw ↦ by
        by_contra hgt; refine hω (Or.inl (Set.mem_iUnion₂.mpr ⟨w, hw, ?_⟩))
        change (K : ℝ) + 1 ≤ _
        exact_mod_cast (by omega : K + 1 ≤
          ((unrevealedSet (Rseq (2 * m + 2))).filter fun u ↦ (graphA ω).Adj w u).card),
      fun v hv ↦ by
        by_contra hgt; refine hω (Or.inr (Set.mem_iUnion₂.mpr ⟨v, hv, ?_⟩))
        change (K : ℝ) + 1 ≤ _
        exact_mod_cast (by omega : K + 1 ≤
          ((unrevealedTarget (Rseq (2 * m + 2)) π).filter fun u ↦ (graphB π ω).Adj v u).card)⟩
    calc 1 - 2 * (2 * (m : ℝ) + 2) ^ (-1 : ℝ) = 1 - 2 * nr ^ (-1 : ℝ) := by
          dsimp [nr]; push_cast; rfl
      _ ≤ 1 - (scbmModelMeasure a b s (labSeq (2 * m + 2))).real E := by linarith
      _ = (scbmModelMeasure a b s (labSeq (2 * m + 2))).real Eᶜ :=
          (probReal_compl_eq_one_sub hE_meas).symm
      _ ≤ (scbmModelMeasure a b s (labSeq (2 * m + 2))).real _ := measureReal_mono hsub

end DegreeConcentration

end Papers.arxiv_2602_06832
