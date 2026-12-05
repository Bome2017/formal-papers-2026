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
public import Papers.arxiv_2602_06832.ErrataEquivariance
public import Papers.arxiv_2602_06832.Model

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Source Counterexamples: Threshold Endpoints and Omitted Condition

Compiling counterexamples on genuine Seeded Correlated Stochastic Block Model (`SCSBM`) carriers
for the fourth compiled source discrepancy in `graph_matching.tex` (`arXiv:2602.06832`):

4. **Threshold endpoints and omitted threshold condition (`lem:bad`, `lem:i_size`, `lem:j_size`)**:
   at `α = 0` (`R = ∅`), `overlapScore` is identically zero; at `α = 1`, `|U|` is even and cannot
   satisfy `|U| / n^0 → 1`; and when `λ s^2 > 1 - α`, `|I|` vanishes with high probability.

## Main declarations

- `erratum4_alpha_zero_empty_seeds`, `erratum4_alpha_zero_no_decay`,
  `erratum4_alpha_one_even_unrevealed`, `erratum4_alpha_one_no_limit_one`,
  `erratum4_isolated_vanishes_above_threshold`, `erratum4_concrete_isolated_vanishes`.

## Source correspondence

- `graph_matching.tex`, Section 4.1 (`lem:bad`, `lem:i_size`, `lem:j_size`).
-/

@[expose] public section

namespace Papers.arxiv_2602_06832

open MeasureTheory ProbabilityTheory unitInterval Filter
open scoped ENNReal NNReal

section Erratum4ThresholdAndEndpoints

/-- With an empty seed set `R = ∅` (corresponding to `α = 0` and `|U| = n`), every vertex pair
has zero overlap score. -/
lemma erratum4_alpha_zero_empty_seeds {V : Type*} (A B : SimpleGraph V) (πR : V → V) (u v : V) :
    overlapScore A B ∅ πR u v = 0 := by
  classical
  rw [overlapScore_eq_card_filter]
  simp

/-- At `α = 0` (`R = ∅`), the lower-tail probability `(overlapScore ≤ ε log n)` equals `1` for
every `ε > 0` and `n > 1`, falsifying any nontrivial exponential upper bound `n^{-λ s^2 + C ε}`
for sufficiently small `ε > 0` whenever `λ s^2 > 0`. -/
theorem erratum4_alpha_zero_no_decay {V : Type*} [Fintype V] [DecidableEq V]
    (hn : 1 < Fintype.card V) {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    {s : unitInterval} (hs : 0 < (s : ℝ)) (lab : V → Bool) (π : Equiv.Perm V) (u v : V) :
    (∀ ε : ℝ, 0 < ε →
      (scbmModelMeasure a b s lab).real
        {ω | (overlapScore (graphA ω) (graphB π ω) ∅ π u v : ℝ) ≤
          ε * Real.log (Fintype.card V)} = 1) ∧
    (∀ C : ℝ, ∃ ε : ℝ, 0 < ε ∧
      (Fintype.card V : ℝ) ^ (-(((a + b) / 2) * (s : ℝ) ^ 2) + C * ε) < 1) := by
  have hn_gt_one : (1 : ℝ) < (Fintype.card V : ℝ) := by exact_mod_cast hn
  have hlog_pos : 0 < Real.log (Fintype.card V : ℝ) := Real.log_pos hn_gt_one
  refine ⟨fun ε hε ↦ ?_, fun C ↦ ?_⟩
  · have huniv : {ω : SCBMOmega V |
        (overlapScore (graphA ω) (graphB π ω) ∅ π u v : ℝ) ≤
          ε * Real.log (Fintype.card V)} = Set.univ := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true, erratum4_alpha_zero_empty_seeds,
        Nat.cast_zero]
      exact mul_nonneg hε.le hlog_pos.le
    rw [huniv, probReal_univ]
  · let lam : ℝ := (a + b) / 2
    have hlam_pos : 0 < lam * (s : ℝ) ^ 2 := by
      dsimp [lam]
      exact mul_pos (by linarith) (sq_pos_of_pos hs)
    let ε : ℝ := (lam * (s : ℝ) ^ 2) / (2 * (|C| + 1))
    have hε_pos : 0 < ε := by positivity
    have hCε_lt : C * ε < lam * (s : ℝ) ^ 2 := by
      have h1 : C * ε ≤ |C| * ε := mul_le_mul_of_nonneg_right (le_abs_self C) hε_pos.le
      have h2 : |C| * ε = (lam * (s : ℝ) ^ 2) * (|C| / (2 * (|C| + 1))) := by
        dsimp [ε]; ring
      have h3 : |C| / (2 * (|C| + 1)) < 1 := by
        rw [div_lt_one (by positivity)]
        linarith [abs_nonneg C]
      have h4 : (lam * (s : ℝ) ^ 2) * (|C| / (2 * (|C| + 1))) < lam * (s : ℝ) ^ 2 * 1 :=
        mul_lt_mul_of_pos_left h3 hlam_pos
      linarith
    refine ⟨ε, hε_pos, Real.rpow_lt_one_of_one_lt_of_neg hn_gt_one ?_⟩
    dsimp [lam] at hCε_lt
    linarith

/-- Under balanced communities and balanced seeds, `|U|` is always even and hence cannot equal
`1 = n^{1 - 1}`. -/
theorem erratum4_alpha_one_even_unrevealed {V : Type*} [Fintype V] [DecidableEq V]
    {lab : V → Bool} {R : Finset V}
    (hlab : IsBalancedCommunities V lab) (hR : IsBalancedSeeds V lab R) :
    Even (unrevealedSet R).card ∧ (unrevealedSet R).card ≠ 1 := by
  rcases even_card_of_isBalancedCommunities hlab with ⟨k, hk⟩
  rcases even_card_of_isBalancedSeeds hR with ⟨m, hm⟩
  have hle : R.card ≤ Fintype.card V := Finset.card_le_univ R
  rw [card_unrevealedSet]
  refine ⟨⟨k - m, by omega⟩, by omega⟩

/-- At `α = 1`, for any sequence with balanced communities and balanced seeds on even sizes,
`|U_{2k+2}| / (2k+2)^{1 - 1}` is always an even natural number at distance at least `1` from `1`
and never converges to `1`. -/
theorem erratum4_alpha_one_no_limit_one (Rseq : (n : ℕ) → Finset (Fin n))
    (labSeq : (n : ℕ) → Fin n → Bool)
    (hbal : ∀ n, Even n → IsBalancedCommunities (Fin n) (labSeq n))
    (hseeds : ∀ n, Even n → IsBalancedSeeds (Fin n) (labSeq n) (Rseq n)) :
    (∀ k : ℕ, ∃ m : ℕ,
      ((unrevealedSet (Rseq (2 * k + 2))).card : ℝ) / ((2 * k + 2 : ℝ) ^ (1 - 1 : ℝ)) =
        2 * (m : ℝ) ∧
      1 ≤ |((unrevealedSet (Rseq (2 * k + 2))).card : ℝ) /
        ((2 * k + 2 : ℝ) ^ (1 - 1 : ℝ)) - 1|) ∧
      ¬ Tendsto (fun k : ℕ ↦
        ((unrevealedSet (Rseq (2 * k + 2))).card : ℝ) / ((2 * k + 2 : ℝ) ^ (1 - 1 : ℝ)))
        atTop (nhds 1) := by
  have hterm : ∀ k : ℕ, ∃ m : ℕ,
      ((unrevealedSet (Rseq (2 * k + 2))).card : ℝ) / ((2 * k + 2 : ℝ) ^ (1 - 1 : ℝ)) =
        2 * (m : ℝ) ∧
      1 ≤ |((unrevealedSet (Rseq (2 * k + 2))).card : ℝ) /
        ((2 * k + 2 : ℝ) ^ (1 - 1 : ℝ)) - 1| := by
    intro k
    have hev : Even (2 * k + 2) := ⟨k + 1, by omega⟩
    obtain ⟨m, hm⟩ := (erratum4_alpha_one_even_unrevealed
      (hbal _ hev) (hseeds _ hev)).1
    refine ⟨m, ?_, ?_⟩
    · have hpow : (2 * k + 2 : ℝ) ^ (1 - 1 : ℝ) = 1 := by simp
      rw [hpow, div_one, hm]
      push_cast
      ring
    · have hpow : (2 * k + 2 : ℝ) ^ (1 - 1 : ℝ) = 1 := by simp
      rw [hpow, div_one, hm]
      have hcast : ((m + m : ℕ) : ℝ) = 2 * (m : ℝ) := by push_cast; ring
      rw [hcast]
      cases m with
      | zero => norm_num
      | succ m' =>
        have hge : (1 : ℝ) ≤ 2 * ((m' + 1 : ℕ) : ℝ) - 1 := by
          have : (1 : ℝ) ≤ ((m' + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos m'
          linarith
        exact hge.trans (le_abs_self _)
  refine ⟨hterm, fun hlim ↦ ?_⟩
  rw [Metric.tendsto_atTop] at hlim
  obtain ⟨N, hN⟩ := hlim 1 zero_lt_one
  obtain ⟨m, _, hge⟩ := hterm N
  have hlt := hN N (le_refl N)
  rw [Real.dist_eq] at hlt
  linarith

private lemma prob_mem_errataIsolatedSet_le {V : Type*} [Fintype V] [DecidableEq V]
    (R : Finset V) (π : Equiv.Perm V) (a b : ℝ) (s : unitInterval) (lab : V → Bool) (u : V) :
    (scbmModelMeasure a b s lab).real
        {ω | u ∈ errataIsolatedSet R π (graphA ω) (graphB π ω)} ≤
      Real.exp (- ∑ v : {v : V // v ≠ u},
        (edgeProb (Fintype.card V) a b lab (mkEdgeIndex v.2.symm) : ℝ) * (s : ℝ) ^ 2) := by
  classical
  let μ := scbmModelMeasure a b s lab
  let q := edgeProb (Fintype.card V) a b lab
  let f : {v : V // v ≠ u} → EdgeIndex V := fun v ↦ mkEdgeIndex v.2.symm
  have hf_inj : Function.Injective f := by
    intro v₁ v₂ h
    rw [mkEdgeIndex_eq_iff] at h
    rcases h with ⟨_, h12⟩ | ⟨h1, _⟩
    · exact Subtype.ext h12
    · exact absurd h1.symm v₂.2
  let S : Finset (EdgeIndex V) := Finset.univ.image f
  let bad : Set (Bool × Bool × Bool) := {t | ¬ (t.1 = true ∧ t.2.1 = true ∧ t.2.2 = true)}
  have hsub : {ω : SCBMOmega V | u ∈ errataIsolatedSet R π (graphA ω) (graphB π ω)} ⊆
      ⋂ e ∈ S, (fun ω ↦ ω e) ⁻¹' bad := by
    intro ω hω
    have hω' : u ∈ errataIsolatedSet R π (graphA ω) (graphB π ω) := hω
    rw [mem_errataIsolatedSet] at hω'
    simp only [Set.mem_iInter, Set.mem_preimage, bad, Set.mem_ofPred_eq, S, Finset.mem_image,
      Finset.mem_univ, true_and]
    rintro e ⟨v, rfl⟩ ⟨h1, h21, h22⟩
    have hA : (graphA ω).Adj u v.1 := (graphA_adj_of_ne ω v.2.symm).mpr ⟨h1, h21⟩
    have hBp : (graphBPrime ω).Adj u v.1 := (graphBPrime_adj_of_ne ω v.2.symm).mpr ⟨h1, h22⟩
    have hB : (graphB π ω).Adj (π u) (π v.1) := (graphB_adj_perm π ω u v.1).mpr hBp
    exact hω'.2 v.1 ⟨hA, hB⟩
  have hind : μ (⋂ e ∈ S, (fun ω ↦ ω e) ⁻¹' bad) =
      ∏ e ∈ S, μ ((fun ω ↦ ω e) ⁻¹' bad) :=
    (iIndepFun_iff_measure_inter_preimage_eq_mul.mp
      (iIndepFun_eval_scbmBaseMeasure q s)) S (fun _ _ ↦ .of_discrete)
  have hreal_eq : μ.real (⋂ e ∈ S, (fun ω ↦ ω e) ⁻¹' bad) =
      ∏ v : {v : V // v ≠ u}, (1 - (q (f v) : ℝ) * (s : ℝ) ^ 2) := by
    rw [measureReal_def, hind, ENNReal.toReal_prod]
    rw [Finset.prod_image (fun v₁ _ v₂ _ h ↦ hf_inj h)]
    refine Finset.prod_congr rfl fun v _ ↦ ?_
    rw [← measureReal_def]
    have hcompl : (fun ω : SCBMOmega V ↦ ω (f v)) ⁻¹' bad =
        {ω : SCBMOmega V | (graphA ω).Adj u v.1 ∧ (graphBPrime ω).Adj u v.1}ᶜ := by
      ext ω
      simp only [Set.mem_preimage, bad, Set.mem_ofPred_eq, Set.mem_compl_iff, f,
        graphA_adj_of_ne _ v.2.symm, graphBPrime_adj_of_ne _ v.2.symm]
      tauto
    rw [hcompl, probReal_compl_eq_one_sub .of_discrete]
    have hAB := scbmBaseMeasure_real_adj_graphA_and_graphBPrime q s v.2.symm
    have hμ_eq : μ.real {ω | (graphA ω).Adj u v.1 ∧ (graphBPrime ω).Adj u v.1} =
        (q (f v) : ℝ) * (s : ℝ) ^ 2 := by
      simpa [μ, scbmModelMeasure_def, f] using hAB
    rw [hμ_eq]
  have hle_prod : μ.real {ω | u ∈ errataIsolatedSet R π (graphA ω) (graphB π ω)} ≤
      ∏ v : {v : V // v ≠ u}, (1 - (q (f v) : ℝ) * (s : ℝ) ^ 2) := by
    rw [← hreal_eq]
    exact measureReal_mono hsub
  have hprod_le_exp :
      ∏ v : {v : V // v ≠ u}, (1 - (q (f v) : ℝ) * (s : ℝ) ^ 2) ≤
        ∏ v : {v : V // v ≠ u}, Real.exp (- ((q (f v) : ℝ) * (s : ℝ) ^ 2)) := by
    refine Finset.prod_le_prod₀ (fun v _ ↦ ?_) (fun v _ ↦ ?_)
    · have hq1 : (q (f v) : ℝ) ≤ 1 := (q (f v)).2.2
      have hq0 : 0 ≤ (q (f v) : ℝ) := (q (f v)).2.1
      have hs1 : (s : ℝ) ^ 2 ≤ 1 := by nlinarith [s.2.1, s.2.2]
      nlinarith
    · rw [sub_eq_add_neg, add_comm]
      exact Real.add_one_le_exp (- ((q (f v) : ℝ) * (s : ℝ) ^ 2))
  refine hle_prod.trans (hprod_le_exp.trans_eq ?_)
  rw [← Real.exp_sum, Finset.sum_neg_distrib]

private lemma tendsto_log_div_self_even :
    Tendsto (fun k : ℕ ↦ Real.log (2 * k + 2 : ℝ) / (2 * k + 2 : ℝ)) atTop (nhds 0) := by
  have hsqrt_atTop : Tendsto (fun k : ℕ ↦ Real.sqrt (2 * k + 2 : ℝ)) atTop atTop := by
    refine Real.tendsto_sqrt_atTop.comp ?_
    refine tendsto_atTop_atTop.mpr fun B ↦ ⟨Nat.ceil (max B 0), fun n hn ↦ ?_⟩
    have h1 : B ≤ (Nat.ceil (max B 0) : ℝ) := le_trans (le_max_left _ _) (Nat.le_ceil _)
    have h2 : (Nat.ceil (max B 0) : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
    linarith
  have hzero : Tendsto (fun k : ℕ ↦ 2 / Real.sqrt (2 * k + 2 : ℝ)) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop hsqrt_atTop
  have hlow : ∀ k : ℕ, 0 ≤ Real.log (2 * k + 2 : ℝ) / (2 * k + 2 : ℝ) := fun k ↦ by
    have h1 : (1 : ℝ) ≤ (2 * k + 2 : ℝ) := by norm_cast; omega
    exact div_nonneg (Real.log_nonneg h1) (by positivity)
  have hupp : ∀ k : ℕ,
      Real.log (2 * k + 2 : ℝ) / (2 * k + 2 : ℝ) ≤ 2 / Real.sqrt (2 * k + 2 : ℝ) := fun k ↦ by
    let x : ℝ := (2 * k + 2 : ℝ)
    have hx_pos : 0 < x := by dsimp [x]; positivity
    have hsq : x = Real.sqrt x ^ 2 := (Real.sq_sqrt hx_pos.le).symm
    have hlog_eq : Real.log x = 2 * Real.log (Real.sqrt x) := by
      conv_lhs => rw [hsq]
      rw [Real.log_pow]
      ring
    have hlog_le : Real.log (Real.sqrt x) ≤ Real.sqrt x := by
      have h := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hx_pos)
      linarith
    have hnum : Real.log x ≤ 2 * Real.sqrt x := by linarith
    calc Real.log x / x ≤ (2 * Real.sqrt x) / x := div_le_div_of_nonneg_right hnum hx_pos.le
      _ = 2 / Real.sqrt x := by
        have hx_rw : x = Real.sqrt x * Real.sqrt x := by rw [← sq]; exact hsq
        conv_lhs => rhs; rw [hx_rw]
        field_simp [(Real.sqrt_pos.mpr hx_pos).ne']
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hzero hlow hupp

/-- If `λ s^2 > 1 - α`, then for any `IsAdmissibleSCBMSeq α Rseq labSeq` and any sequence of
permutations `πSeq`, the isolated intersection set `I_n` (and hence `J_n ⊆ I_n`) is nonempty
with probability tending to `0`, so `|I_n| = 0` with probability tending to `1` and
`P(|I_n| ≥ n^{1 - α - λ s^2 - ε}) → 0`. -/
theorem erratum4_isolated_vanishes_above_threshold {α : ℝ}
    {Rseq : (n : ℕ) → Finset (Fin n)} {labSeq : (n : ℕ) → Fin n → Bool}
    (hseq : IsAdmissibleSCBMSeq α Rseq labSeq)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) {s : unitInterval}
    (hgt : 1 - α < ((a + b) / 2) * (s : ℝ) ^ 2)
    (πSeq : (n : ℕ) → Equiv.Perm (Fin n)) :
    let Iset := fun n (ω : SCBMOmega (Fin n)) ↦
      errataIsolatedSet (Rseq n) (πSeq n) (graphA ω) (graphB (πSeq n) ω)
    let Jset := fun n (ω : SCBMOmega (Fin n)) ↦
      errataHardIsolatedSet (Rseq n) (πSeq n) (graphA ω) (graphB (πSeq n) ω)
    Tendsto (fun k : ℕ ↦ (scbmModelMeasure a b s (labSeq (2 * k + 2))).real
      {ω | (Iset (2 * k + 2) ω).Nonempty}) atTop (nhds 0) ∧
    Tendsto (fun k : ℕ ↦ (scbmModelMeasure a b s (labSeq (2 * k + 2))).real
      {ω | (Jset (2 * k + 2) ω).Nonempty}) atTop (nhds 0) ∧
    Tendsto (fun k : ℕ ↦ (scbmModelMeasure a b s (labSeq (2 * k + 2))).real
      {ω | Iset (2 * k + 2) ω = ∅}) atTop (nhds 1) ∧
    ∀ ε : ℝ, Tendsto (fun k : ℕ ↦ (scbmModelMeasure a b s (labSeq (2 * k + 2))).real
      {ω | (2 * k + 2 : ℝ) ^ (1 - α - ((a + b) / 2) * (s : ℝ) ^ 2 - ε) ≤
        ((Iset (2 * k + 2) ω).card : ℝ)}) atTop (nhds 0) := by
  intro Iset Jset
  let p : ℝ := ((a + b) / 2) * (s : ℝ) ^ 2 - (1 - α)
  have hp_pos : 0 < p := sub_pos.mpr hgt
  have hev_edge : ∀ᶠ k : ℕ in atTop,
      max a b * Real.log (2 * k + 2 : ℝ) / (2 * k + 2 : ℝ) ≤ 1 := by
    have hlim : Tendsto (fun k : ℕ ↦
        max a b * (Real.log (2 * k + 2 : ℝ) / (2 * k + 2 : ℝ))) atTop (nhds 0) := by
      simpa using tendsto_const_nhds.mul tendsto_log_div_self_even
    filter_upwards [hlim.eventually (Iio_mem_nhds zero_lt_one)] with k hk
    have hmul : max a b * Real.log (2 * k + 2 : ℝ) / (2 * k + 2 : ℝ) =
        max a b * (Real.log (2 * k + 2 : ℝ) / (2 * k + 2 : ℝ)) := by ring
    exact hmul ▸ hk.le
  have hev_exp : ∀ᶠ k : ℕ in atTop,
      Real.exp (a * (s : ℝ) ^ 2 * Real.log (2 * k + 2 : ℝ) / (2 * k + 2 : ℝ)) ≤ 2 := by
    have h0 : Tendsto (fun k : ℕ ↦
        a * (s : ℝ) ^ 2 * (Real.log (2 * k + 2 : ℝ) / (2 * k + 2 : ℝ))) atTop (nhds 0) := by
      simpa using tendsto_const_nhds.mul tendsto_log_div_self_even
    have hlim : Tendsto (fun k : ℕ ↦
        Real.exp (a * (s : ℝ) ^ 2 * (Real.log (2 * k + 2 : ℝ) / (2 * k + 2 : ℝ))))
        atTop (nhds 1) := by
      rw [← Real.exp_zero]
      exact (Real.continuous_exp.tendsto 0).comp h0
    filter_upwards [hlim.eventually (Iio_mem_nhds (by norm_num : (1 : ℝ) < 2))] with k hk
    have hmul : a * (s : ℝ) ^ 2 * Real.log (2 * k + 2 : ℝ) / (2 * k + 2 : ℝ) =
        a * (s : ℝ) ^ 2 * (Real.log (2 * k + 2 : ℝ) / (2 * k + 2 : ℝ)) := by ring
    exact hmul ▸ hk.le
  have hev_U : ∀ᶠ k : ℕ in atTop,
      ((unrevealedSet (Rseq (2 * k + 2))).card : ℝ) ≤ 2 * (2 * k + 2 : ℝ) ^ (1 - α) := by
    filter_upwards [hseq.unrevealed_asymp.eventually (Iio_mem_nhds (by norm_num : (1 : ℝ) < 2))]
      with k hk
    exact (div_le_iff₀ (Real.rpow_pos_of_pos (by positivity) _)).mp hk.le
  have hbound : ∀ᶠ k : ℕ in atTop,
      (scbmModelMeasure a b s (labSeq (2 * k + 2))).real
          {ω | (Iset (2 * k + 2) ω).Nonempty} ≤ 4 * (2 * k + 2 : ℝ) ^ (-p) := by
    filter_upwards [hev_edge, hev_exp, hev_U] with k h_edge h_exp h_U
    let N := 2 * k + 2
    let lab := labSeq N
    let R := Rseq N
    let π := πSeq N
    let μ := scbmModelMeasure a b s lab
    have hbal : IsBalancedCommunities (Fin N) lab := hseq.balanced_comm N ⟨k + 1, by omega⟩
    have hN_pos : (0 : ℝ) < (N : ℝ) := by dsimp [N]; positivity
    have hN_gt1 : (1 : ℝ) < (N : ℝ) := by exact_mod_cast (by dsimp [N]; omega : 1 < N)
    have hlog_pos : 0 < Real.log (N : ℝ) := Real.log_pos hN_gt1
    have hcastN : (N : ℝ) = (2 * k + 2 : ℝ) := by dsimp [N]; push_cast; ring
    have hcast_edge : max a b * Real.log (N : ℝ) / (N : ℝ) ≤ 1 := by rwa [hcastN]
    have hcast_exp : Real.exp (a * (s : ℝ) ^ 2 * Real.log (N : ℝ) / (N : ℝ)) ≤ 2 := by
      rwa [hcastN]
    have hu_bound : ∀ u : Fin N,
        μ.real {ω | u ∈ Iset N ω} ≤ 2 * (N : ℝ) ^ (-(((a + b) / 2) * (s : ℝ) ^ 2)) := by
      intro u
      have hprob := prob_mem_errataIsolatedSet_le R π a b s lab u
      have hq_val : ∀ v : {v : Fin N // v ≠ u},
          (edgeProb (Fintype.card (Fin N)) a b lab (mkEdgeIndex v.2.symm) : ℝ) =
            (if lab u = lab v.1 then a else b) * Real.log (N : ℝ) / (N : ℝ) := by
        intro v
        rw [Fintype.card_fin]
        refine coe_edgeProb_mkEdgeIndex_of_mem v.2.symm ?_ ?_
        · refine div_nonneg (mul_nonneg (by split_ifs <;> linarith) hlog_pos.le) hN_pos.le
        · have hle_max : (if lab u = lab v.1 then a else b) ≤ max a b := by
            split_ifs <;> [exact le_max_left a b; exact le_max_right a b]
          exact (div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_right hle_max hlog_pos.le) hN_pos.le).trans hcast_edge
      have hsum_coeff : ∑ v : {v : Fin N // v ≠ u}, (if lab u = lab v.1 then a else b) =
          (N : ℝ) * ((a + b) / 2) - a := by
        have hsub : (∑ v : {v : Fin N // v ≠ u}, (if lab u = lab v.1 then a else b)) =
            ∑ v ∈ Finset.univ.erase u, (if lab u = lab v then a else b) :=
          Finset.sum_bij (fun v _ ↦ v.1)
            (fun v _ ↦ Finset.mem_erase.mpr ⟨v.2, Finset.mem_univ _⟩)
            (fun _ _ _ _ h ↦ Subtype.ext h)
            (fun v hv ↦ ⟨⟨v, (Finset.mem_erase.mp hv).1⟩, Finset.mem_univ _, rfl⟩)
            (fun _ _ ↦ rfl)
        have htot : (∑ v : Fin N, (if lab u = lab v then a else b)) =
            a + ∑ v ∈ Finset.univ.erase u, (if lab u = lab v then a else b) := by
          have h := (Finset.add_sum_erase Finset.univ
            (fun v ↦ if lab u = lab v then a else b) (Finset.mem_univ u)).symm
          simpa only [↓reduceIte] using h
        have htrue := card_filter_eq_half_of_isBalancedCommunities hbal (lab u)
        have hfalse := card_filter_eq_half_of_isBalancedCommunities hbal (!lab u)
        rw [Fintype.card_fin] at htrue hfalse
        have hsplit : (∑ v : Fin N, (if lab u = lab v then a else b)) =
            (N : ℝ) * ((a + b) / 2) := by
          have hdisj : Disjoint (Finset.univ.filter (fun v ↦ lab v = lab u))
              (Finset.univ.filter (fun v ↦ lab v = !lab u)) := by
            rw [Finset.disjoint_left]; intro v hv1 hv2
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv1 hv2
            cases h1 : lab u <;> simp_all
          have huniv : Finset.univ.filter (fun v ↦ lab v = lab u) ∪
              Finset.univ.filter (fun v ↦ lab v = !lab u) = Finset.univ := by
            ext v; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
              iff_true]; cases h1 : lab v <;> cases h2 : lab u <;> simp_all
          rw [← huniv, Finset.sum_union hdisj]
          have hs1 : (∑ v ∈ Finset.univ.filter (fun v ↦ lab v = lab u),
              (if lab u = lab v then a else b)) =
              ((Finset.univ.filter (fun v ↦ lab v = lab u)).card : ℝ) * a := by
            have heq : (∑ v ∈ Finset.univ.filter (fun v ↦ lab v = lab u),
                (if lab u = lab v then a else b)) =
                ∑ _ ∈ Finset.univ.filter (fun v ↦ lab v = lab u), a :=
              Finset.sum_congr rfl fun v hv ↦ ite_eq_left (Finset.mem_filter.mp hv).2.symm
            rw [heq, Finset.sum_const, nsmul_eq_mul]
          have hs2 : (∑ v ∈ Finset.univ.filter (fun v ↦ lab v = !lab u),
              (if lab u = lab v then a else b)) =
              ((Finset.univ.filter (fun v ↦ lab v = !lab u)).card : ℝ) * b := by
            have heq : (∑ v ∈ Finset.univ.filter (fun v ↦ lab v = !lab u),
                (if lab u = lab v then a else b)) =
                ∑ _ ∈ Finset.univ.filter (fun v ↦ lab v = !lab u), b :=
              Finset.sum_congr rfl fun v hv ↦ ite_eq_right (by
                rw [(Finset.mem_filter.mp hv).2]; cases lab u <;> decide)
            rw [heq, Finset.sum_const, nsmul_eq_mul]
          have hc1 : ((Finset.univ.filter (fun v ↦ lab v = lab u)).card : ℝ) = (N : ℝ) / 2 := by
            have h2 : (2 : ℝ) * ((Finset.univ.filter (fun v ↦ lab v = lab u)).card : ℝ) =
                (N : ℝ) := by exact_mod_cast htrue
            linarith
          have hc2 : ((Finset.univ.filter (fun v ↦ lab v = !lab u)).card : ℝ) = (N : ℝ) / 2 := by
            have h2 : (2 : ℝ) * ((Finset.univ.filter (fun v ↦ lab v = !lab u)).card : ℝ) =
                (N : ℝ) := by exact_mod_cast hfalse
            linarith
          rw [hs1, hs2, hc1, hc2]; ring
        rw [hsub]; linarith
      have hsum_full : ∑ v : {v : Fin N // v ≠ u},
          (edgeProb (Fintype.card (Fin N)) a b lab (mkEdgeIndex v.2.symm) : ℝ) * (s : ℝ) ^ 2 =
          ((a + b) / 2 * (s : ℝ) ^ 2) * Real.log (N : ℝ) -
            a * (s : ℝ) ^ 2 * Real.log (N : ℝ) / (N : ℝ) := by
        simp_rw [hq_val]
        have hfac : ∀ v : {v : Fin N // v ≠ u},
            ((if lab u = lab v.1 then a else b) * Real.log (N : ℝ) / (N : ℝ)) * (s : ℝ) ^ 2 =
              (if lab u = lab v.1 then a else b) * (Real.log (N : ℝ) / (N : ℝ) * (s : ℝ) ^ 2) :=
          fun _ ↦ by ring
        simp_rw [hfac, ← Finset.sum_mul, hsum_coeff]
        field_simp [hN_pos.ne']
      rw [hsum_full] at hprob
      have hexp_split : Real.exp (-(((a + b) / 2 * (s : ℝ) ^ 2) * Real.log (N : ℝ) -
            a * (s : ℝ) ^ 2 * Real.log (N : ℝ) / (N : ℝ))) =
          (N : ℝ) ^ (-(((a + b) / 2) * (s : ℝ) ^ 2)) *
            Real.exp (a * (s : ℝ) ^ 2 * Real.log (N : ℝ) / (N : ℝ)) := by
        rw [Real.rpow_def_of_pos hN_pos, ← Real.exp_add]; congr 1; ring
      rw [hexp_split] at hprob
      calc μ.real {ω | u ∈ Iset N ω}
          ≤ (N : ℝ) ^ (-(((a + b) / 2) * (s : ℝ) ^ 2)) *
              Real.exp (a * (s : ℝ) ^ 2 * Real.log (N : ℝ) / (N : ℝ)) := hprob
        _ ≤ (N : ℝ) ^ (-(((a + b) / 2) * (s : ℝ) ^ 2)) * 2 :=
            mul_le_mul_of_nonneg_left hcast_exp (Real.rpow_pos_of_pos hN_pos _).le
        _ = 2 * (N : ℝ) ^ (-(((a + b) / 2) * (s : ℝ) ^ 2)) := by ring
    have hunion_eq : {ω : SCBMOmega (Fin N) | (Iset N ω).Nonempty} =
        ⋃ u ∈ unrevealedSet R, {ω : SCBMOmega (Fin N) | u ∈ Iset N ω} := by
      ext ω; simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Finset.Nonempty]
      exact ⟨fun ⟨u, hu⟩ ↦ ⟨u, errataIsolatedSet_subset R π _ _ hu, hu⟩,
        fun ⟨u, _, hu⟩ ↦ ⟨u, hu⟩⟩
    have hunion_le : μ.real (⋃ u ∈ unrevealedSet R, {ω : SCBMOmega (Fin N) | u ∈ Iset N ω}) ≤
        ∑ u ∈ unrevealedSet R, μ.real {ω | u ∈ Iset N ω} := by
      have htoReal := ENNReal.toReal_mono
        (ENNReal.sum_ne_top.mpr fun _ _ ↦ measure_ne_top μ _)
        (measure_biUnion_finset_le (μ := μ) (unrevealedSet R)
          (fun u ↦ {ω : SCBMOmega (Fin N) | u ∈ Iset N ω}))
      rwa [ENNReal.toReal_sum (fun _ _ ↦ measure_ne_top μ _)] at htoReal
    have hsum_le : ∑ u ∈ unrevealedSet R, μ.real {ω | u ∈ Iset N ω} ≤
        ((unrevealedSet R).card : ℝ) * (2 * (N : ℝ) ^ (-(((a + b) / 2) * (s : ℝ) ^ 2))) := by
      calc ∑ u ∈ unrevealedSet R, μ.real {ω | u ∈ Iset N ω}
          ≤ ∑ _ ∈ unrevealedSet R, (2 * (N : ℝ) ^ (-(((a + b) / 2) * (s : ℝ) ^ 2))) :=
            Finset.sum_le_sum fun u _ ↦ hu_bound u
        _ = ((unrevealedSet R).card : ℝ) * (2 * (N : ℝ) ^ (-(((a + b) / 2) * (s : ℝ) ^ 2))) := by
            rw [Finset.sum_const, nsmul_eq_mul]
    have hcard_le : ((unrevealedSet R).card : ℝ) ≤ 2 * (N : ℝ) ^ (1 - α) := by rwa [hcastN]
    have hprod_le : ((unrevealedSet R).card : ℝ) *
          (2 * (N : ℝ) ^ (-(((a + b) / 2) * (s : ℝ) ^ 2))) ≤ 4 * (N : ℝ) ^ (-p) := by
      calc ((unrevealedSet R).card : ℝ) * (2 * (N : ℝ) ^ (-(((a + b) / 2) * (s : ℝ) ^ 2)))
          ≤ (2 * (N : ℝ) ^ (1 - α)) * (2 * (N : ℝ) ^ (-(((a + b) / 2) * (s : ℝ) ^ 2))) :=
            mul_le_mul_of_nonneg_right hcard_le (by positivity)
        _ = 4 * ((N : ℝ) ^ (1 - α) * (N : ℝ) ^ (-(((a + b) / 2) * (s : ℝ) ^ 2))) := by ring
        _ = 4 * (N : ℝ) ^ ((1 - α) + (-(((a + b) / 2) * (s : ℝ) ^ 2))) := by
            rw [← Real.rpow_add hN_pos]
        _ = 4 * (N : ℝ) ^ (-p) := by congr 2; dsimp [p]; ring
    calc μ.real {ω | (Iset N ω).Nonempty}
        = μ.real (⋃ u ∈ unrevealedSet R, {ω : SCBMOmega (Fin N) | u ∈ Iset N ω}) := by
            rw [hunion_eq]
      _ ≤ ∑ u ∈ unrevealedSet R, μ.real {ω | u ∈ Iset N ω} := hunion_le
      _ ≤ ((unrevealedSet R).card : ℝ) *
            (2 * (N : ℝ) ^ (-(((a + b) / 2) * (s : ℝ) ^ 2))) := hsum_le
      _ ≤ 4 * (N : ℝ) ^ (-p) := hprod_le
      _ = 4 * (2 * k + 2 : ℝ) ^ (-p) := by rw [hcastN]
  have hrpow_zero : Tendsto (fun k : ℕ ↦ 4 * (2 * k + 2 : ℝ) ^ (-p)) atTop (nhds 0) := by
    have hbase : Tendsto (fun k : ℕ ↦ (2 * k + 2 : ℝ)) atTop atTop :=
      tendsto_atTop_atTop.mpr fun B ↦ ⟨Nat.ceil (max B 0), fun n hn ↦ by
        have h1 : B ≤ (Nat.ceil (max B 0) : ℝ) := le_trans (le_max_left _ _) (Nat.le_ceil _)
        have h2 : (Nat.ceil (max B 0) : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
        linarith⟩
    simpa using tendsto_const_nhds.mul ((tendsto_rpow_neg_atTop hp_pos).comp hbase)
  have hI_zero : Tendsto (fun k : ℕ ↦ (scbmModelMeasure a b s (labSeq (2 * k + 2))).real
      {ω | (Iset (2 * k + 2) ω).Nonempty}) atTop (nhds 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hrpow_zero
      (Eventually.of_forall fun _ ↦ measureReal_nonneg) hbound
  have hJ_zero : Tendsto (fun k : ℕ ↦ (scbmModelMeasure a b s (labSeq (2 * k + 2))).real
      {ω | (Jset (2 * k + 2) ω).Nonempty}) atTop (nhds 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hI_zero
      (Eventually.of_forall fun _ ↦ measureReal_nonneg) (Eventually.of_forall fun k ↦
        measureReal_mono fun ω hω ↦ hω.mono (errataHardIsolatedSet_subset _ _ _ _))
  have hI_empty : Tendsto (fun k : ℕ ↦ (scbmModelMeasure a b s (labSeq (2 * k + 2))).real
      {ω | Iset (2 * k + 2) ω = ∅}) atTop (nhds 1) := by
    have heq : (fun k : ℕ ↦ (scbmModelMeasure a b s (labSeq (2 * k + 2))).real
        {ω | Iset (2 * k + 2) ω = ∅}) =
        fun k : ℕ ↦ 1 - (scbmModelMeasure a b s (labSeq (2 * k + 2))).real
          {ω | (Iset (2 * k + 2) ω).Nonempty} := by
      ext k
      rw [show {ω : SCBMOmega (Fin (2 * k + 2)) | Iset (2 * k + 2) ω = ∅} =
          {ω : SCBMOmega (Fin (2 * k + 2)) | (Iset (2 * k + 2) ω).Nonempty}ᶜ by
        ext ω; simp [Finset.nonempty_iff_ne_empty], probReal_compl_eq_one_sub .of_discrete]
    rw [heq]; simpa using tendsto_const_nhds.sub hI_zero
  refine ⟨hI_zero, hJ_zero, hI_empty, fun ε ↦
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hI_zero
      (Eventually.of_forall fun _ ↦ measureReal_nonneg) (Eventually.of_forall fun k ↦
        measureReal_mono fun ω hω ↦ Finset.card_pos.mp (by
          exact_mod_cast lt_of_lt_of_le
            (Real.rpow_pos_of_pos (by positivity : (0 : ℝ) < 2 * k + 2) _) hω))⟩

/-- Concrete witness above threshold at `α = 1/2`, `a = b = 4`, `s = 1` (`λ s^2 = 4 > 1/2`): an
admissible sequence exists and `I_n = ∅` with probability tending to `1`. -/
theorem erratum4_concrete_isolated_vanishes :
    ∃ (Rseq : (n : ℕ) → Finset (Fin n)) (labSeq : (n : ℕ) → Fin n → Bool),
      IsAdmissibleSCBMSeq (1 / 2 : ℝ) Rseq labSeq ∧
        let a : ℝ := 4
        let b : ℝ := 4
        let s : unitInterval := 1
        (1 - (1 / 2 : ℝ) < ((a + b) / 2) * (s : ℝ) ^ 2) ∧
        ∀ πSeq : (n : ℕ) → Equiv.Perm (Fin n),
          Tendsto (fun k : ℕ ↦ (scbmModelMeasure a b s (labSeq (2 * k + 2))).real
            {ω | (errataIsolatedSet (Rseq (2 * k + 2)) (πSeq (2 * k + 2))
              (graphA ω) (graphB (πSeq (2 * k + 2)) ω)).Nonempty}) atTop (nhds 0) := by
  obtain ⟨Rseq, labSeq, hseq⟩ := exists_admissibleSCBMSeq (α := (1 / 2 : ℝ)) (by norm_num)
  refine ⟨Rseq, labSeq, hseq, ?_, fun πSeq ↦ ?_⟩
  · norm_num
  · exact (erratum4_isolated_vanishes_above_threshold hseq (by norm_num) (by norm_num)
      (by norm_num) πSeq).1

end Erratum4ThresholdAndEndpoints

end Papers.arxiv_2602_06832
