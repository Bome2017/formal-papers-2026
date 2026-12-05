module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sanne van Kempen, Jaron Sanders, Fiona
   Sloothaak, Maarten G. Wolf, "Learning Adaptive SED for heterogeneous load balancing",
   arXiv:2609.06881 (v1), https://arxiv.org/abs/2609.06881v1. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2609_06881.LASEDRegretSplit
public import Papers.arxiv_2609_06881.SEDBusyReturnMoments

import Mathlib.Probability.Independence.Integration
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# M/M/1 Harmonic-Scale Excursion Lower Bound for SED Busy Periods

Establishes the one-dimensional $M/M/1$ harmonic-scale hitting probability lower bound
`probReal_sed_excursion_ge` for `sedEpochChain` to reach both servers being simultaneously occupied
before returning to $(0, 0)$, supporting the conditional departure bound
`\label{lem:at_least_one_departure}` for `arXiv:2609.06881v1` under standard Lean axioms.

## Main declarations

`probReal_sed_excursion_ge`.

## Source correspondence

* `\label{app:proof_lem_at_least_one_departure}` (`ProofOutline.tex`, `Appendix.tex`):
  `probReal_sed_excursion_ge`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_06881

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

private lemma probReal_first_nonIdle_eq_div {lam μ₁ μ₂ : ℝ} (hlam : 0 < lam) (hμ₁ : 0 < μ₁)
    (hμ₂ : 0 < μ₂) (idleMark : EventMark) (hidle : idleMark ≠ .arrival)
    {μActive μIdle : ℝ} (hsum : lam + μActive + μIdle = totalRate lam μ₁ μ₂)
    (hweight : eventMarkWeight lam μ₁ μ₂ idleMark = μIdle / totalRate lam μ₁ μ₂)
    (hμIdle : 0 ≤ μIdle) (hμActive : 0 < μActive) :
    (systemMeasure lam μ₁ μ₂).real
      {ω | ∃ j : ℕ, (∀ i < j, epochMark i ω = idleMark) ∧ epochMark j ω = .arrival} =
      lam / (lam + μActive) := by
  let P := systemMeasure lam μ₁ μ₂
  let E : ℕ → Set SystemSample :=
    fun j ↦ {ω | (∀ i < j, epochMark i ω = idleMark) ∧ epochMark j ω = .arrival}
  have hE_m : ∀ j, MeasurableSet (E j) := fun j ↦
    (Finset.measurableSet_biInter (Finset.range j) fun i _ ↦
      measurable_epochMark i (measurableSet_singleton idleMark)).inter
        (measurable_epochMark j (measurableSet_singleton .arrival)) |>.congr (by
      ext ω; simp [E, Finset.mem_range])
  have hE_disj : Pairwise fun j₁ j₂ ↦ Disjoint (E j₁) (E j₂) := fun j₁ j₂ hne ↦
    Set.disjoint_left.mpr fun ω ⟨h1a, h1b⟩ ⟨h2a, h2b⟩ ↦ by
      rcases lt_or_gt_of_ne hne with hlt | hlt
      · exact hidle ((h2a j₁ hlt).symm.trans h1b)
      · exact hidle ((h1a j₂ hlt).symm.trans h2b)
  have hE_prob : ∀ j : ℕ,
      P (E j) = ENNReal.ofReal ((μIdle / totalRate lam μ₁ μ₂) ^ j * (lam / totalRate lam μ₁ μ₂)) :=
    fun j ↦ by
      have hind := (iIndepFun_epochMark hlam hμ₁ hμ₂).precomp (Fin.val_injective (n := j + 1))
      let S : Fin (j + 1) → Set EventMark :=
        fun i ↦ if i.1 < j then {idleMark} else {.arrival}
      have hEj : E j = ⋂ i : Fin (j + 1), epochMark i.1 ⁻¹' S i := by
        ext ω
        simp only [E, mem_ofPred_eq, mem_iInter, mem_preimage]
        constructor
        · intro ⟨hi, hj⟩ i
          dsimp only [S]
          split_ifs with hlt
          · exact Set.mem_singleton_iff.mpr (hi i.1 hlt)
          · have heq : i.1 = j := by omega
            simpa [heq] using hj
        · intro h
          refine ⟨fun i hi ↦ ?_, ?_⟩
          · have h' := h ⟨i, by omega⟩
            simpa [S, hi] using h'
          · have h' := h ⟨j, Nat.lt_succ_self j⟩
            simpa [S] using h'
      rw [hEj, hind.meas_iInter fun i ↦ ⟨S i, .of_discrete, rfl⟩]
      have hfac : ∀ i : Fin (j + 1),
          P (epochMark i.1 ⁻¹' S i) =
            ENNReal.ofReal (if i.1 < j then μIdle / totalRate lam μ₁ μ₂
              else lam / totalRate lam μ₁ μ₂) := fun i ↦ by
        have hlaw := hasLaw_epochMark hlam hμ₁ hμ₂ i.1
        rw [← Measure.map_apply (measurable_epochMark i.1) .of_discrete, hlaw.map_eq]
        dsimp only [S]
        split_ifs
        · rw [eventMarkMeasure_singleton hlam hμ₁ hμ₂, hweight]
        · rw [eventMarkMeasure_singleton hlam hμ₁ hμ₂, eventMarkWeight_arrival, totalRate_apply]
      rw [Finset.prod_congr rfl fun i _ ↦ hfac i]
      have hnn : ∀ i : Fin (j + 1), 0 ≤
          if i.1 < j then μIdle / totalRate lam μ₁ μ₂ else lam / totalRate lam μ₁ μ₂ := fun i ↦ by
        have hΛ := totalRate_pos hlam hμ₁ hμ₂
        split_ifs <;> positivity
      rw [← ENNReal.ofReal_prod_of_nonneg fun i _ ↦ hnn i]
      congr 1
      rw [Fin.prod_univ_castSucc]
      have hpre : ∀ i : Fin j,
          (if (i.castSucc : Fin (j + 1)).1 < j then μIdle / totalRate lam μ₁ μ₂
           else lam / totalRate lam μ₁ μ₂) = μIdle / totalRate lam μ₁ μ₂ := fun i ↦ by
        simp [Fin.val_castSucc, i.2]
      have hlast :
          (if (Fin.last j : Fin (j + 1)).1 < j then μIdle / totalRate lam μ₁ μ₂
           else lam / totalRate lam μ₁ μ₂) = lam / totalRate lam μ₁ μ₂ := by
        simp
      simp_rw [hpre, hlast, Finset.prod_const, Finset.card_fin]
  have hΛ : 0 < totalRate lam μ₁ μ₂ := totalRate_pos hlam hμ₁ hμ₂
  set q : ℝ := μIdle / totalRate lam μ₁ μ₂
  have hq0 : 0 ≤ q := div_nonneg hμIdle hΛ.le
  have hq1 : q < 1 := by
    rw [div_lt_one hΛ, ← hsum]
    linarith
  have hsumm : Summable fun j : ℕ ↦ q ^ j * (lam / totalRate lam μ₁ μ₂) :=
    (summable_geometric_of_lt_one hq0 hq1).mul_right _
  have hmeas : P {ω | ∃ j : ℕ, (∀ i < j, epochMark i ω = idleMark) ∧ epochMark j ω = .arrival} =
      ENNReal.ofReal (∑' j : ℕ, q ^ j * (lam / totalRate lam μ₁ μ₂)) := by
    rw [show {ω | ∃ j : ℕ, (∀ i < j, epochMark i ω = idleMark) ∧ epochMark j ω = .arrival} =
      ⋃ j : ℕ, E j by ext ω; simp [E],
      measure_iUnion hE_disj hE_m]
    simp_rw [hE_prob]
    exact (ENNReal.ofReal_tsum_of_nonneg (fun j ↦ by positivity) hsumm).symm
  rw [measureReal_def, hmeas, ENNReal.toReal_ofReal (tsum_nonneg fun _ ↦ by positivity),
    tsum_mul_right, tsum_geometric_of_lt_one hq0 hq1]
  have h1mq : 1 - q = (lam + μActive) / totalRate lam μ₁ μ₂ := by
    dsimp [q]
    field_simp [hΛ.ne']
    linarith [hsum]
  rw [h1mq]
  field_simp [hΛ.ne', (by linarith : lam + μActive ≠ 0)]

/-- One-dimensional $M/M/1$ harmonic-scale excursion lower bound for `sedEpochChain`: along a
single-server busy-period boundary ray $f : \mathbb{N} \to \mathbb{N}^2$ hitting both servers
occupied on the arrival out of $f(K)$, the probability of visiting $\{(q_1, q_2) : q_1, q_2 \ge 1\}$
before returning to $(0, 0)$ is at least
`mm1ReachProb (lam / μActive) K * (lam / (lam + μActive))`. -/
lemma probReal_sed_excursion_ge {lam μ₁ μ₂ r : ℝ} (hlam : 0 < lam) (hμ₁ : 0 < μ₁)
    (hμ₂ : 0 < μ₂) (hstab : lam < μ₁ + μ₂) (hr : 0 < r)
    (f : ℕ → ℕ × ℕ) (coord : ℕ × ℕ → ℕ)
    (idleMark : EventMark) (hidle : idleMark ≠ .arrival)
    {μActive μIdle : ℝ} (hsum : lam + μActive + μIdle = totalRate lam μ₁ μ₂)
    (hweight : eventMarkWeight lam μ₁ μ₂ idleMark = μIdle / totalRate lam μ₁ μ₂)
    (hμIdle : 0 < μIdle) (hμActive : 0 < μActive)
    (K : ℕ) (hK : 1 ≤ K)
    (hf0 : f 0 = (0, 0)) (hf_coord : ∀ j, coord (f j) = j)
    (hf_inj : Function.Injective f)
    (hstep_arr : ∀ j, 1 ≤ j → j < K → sedMarkStep r (f j) .arrival = f (j + 1))
    (hstep_srv_active : ∀ j, 1 ≤ j → j < K →
      (idleMark = .serviceOne → sedMarkStep r (f j) .serviceTwo = f (j - 1)) ∧
      (idleMark = .serviceTwo → sedMarkStep r (f j) .serviceOne = f (j - 1)))
    (hstep_idle : ∀ j, 1 ≤ j → j ≤ K → sedMarkStep r (f j) idleMark = f j)
    (hgoal_K : ∀ q : ℕ × ℕ, q = sedMarkStep r (f K) .arrival → 1 ≤ q.1 ∧ 1 ≤ q.2) :
    mm1ReachProb (lam / μActive) K * (lam / (lam + μActive)) ≤
      (systemMeasure lam μ₁ μ₂).real
        {ω | hittingAfter (sedEpochChain r (f 1)) {(0, 0)} 0 ω ≠ ⊤ ∧
          ∃ u : ℕ, (u : WithTop ℕ) ≤ hittingAfter (sedEpochChain r (f 1)) {(0, 0)} 0 ω ∧
            1 ≤ (sedEpochChain r (f 1) u ω).1 ∧ 1 ≤ (sedEpochChain r (f 1) u ω).2} := by
  let P := systemMeasure lam μ₁ μ₂
  let X := sedEpochChain r (f 1)
  let τ : SystemSample → WithTop ℕ := sedEpochEntrance r (f 1) {(0, 0), f K}
  have hτ : IsStoppingTime epochFiltration τ :=
    isStoppingTime_sedEpochEntrance r (f 1) {(0, 0), f K}
  have hτ_fin : ∀ᵐ ω ∂P, τ ω ≠ ⊤ := by
    filter_upwards [ae_sedEpochEntrance_zero_ne_top hlam hμ₁ hμ₂ hstab hr (f 1)] with ω h0
    obtain ⟨u, hu⟩ := WithTop.ne_top_iff_exists.mp h0
    have hmem : X u ω = (0, 0) := by
      have hm := hittingAfter_mem_set_of_ne_top (u := X) (s := {(0, 0)}) (n := 0)
        (by rw [← sedEpochEntrance_apply, ← hu]; exact WithTop.coe_ne_top)
      change X ((hittingAfter X {(0, 0)} 0 ω).untopA) ω ∈ ({(0, 0)} : Set (ℕ × ℕ)) at hm
      rw [show (hittingAfter X {(0, 0)} 0 ω).untopA = u by
        rw [← sedEpochEntrance_apply, ← hu]; rfl] at hm
      exact hm
    have hle : τ ω ≤ (u : WithTop ℕ) := by
      rw [show τ ω = hittingAfter X {(0, 0), f K} 0 ω from sedEpochEntrance_apply r _ _ ω]
      exact hittingAfter_le_of_mem (Nat.zero_le u) (Or.inl hmem)
    exact ne_top_of_le_ne_top WithTop.coe_ne_top hle
  have hinv_lt : ∀ (n : ℕ) (ω : SystemSample), (n : WithTop ℕ) < τ ω →
      ∃ j : ℕ, 1 ≤ j ∧ j < K ∧ X n ω = f j := by
    intro n ω
    induction n with
    | zero =>
      intro h0
      have h0' : (0 : WithTop ℕ) < hittingAfter X {(0, 0), f K} 0 ω := by
        dsimp only [τ, X] at h0 ⊢
        rwa [← sedEpochEntrance_apply]
      have hne0 : X 0 ω ≠ (0, 0) := by
        dsimp only [X]
        rw [sedEpochChain_zero, ← hf0]
        exact fun h ↦ one_ne_zero (hf_inj h)
      have hneK : X 0 ω ≠ f K := fun h ↦
        notMem_of_lt_hittingAfter h0' (Nat.zero_le 0) (Or.inr (by simpa [X] using h))
      refine ⟨1, le_rfl, ?_, by simp [X]⟩
      have h1ne : 1 ≠ K := fun heq ↦ hneK (by simp [X, heq])
      omega
    | succ n ih =>
      intro hsucc
      have hsucc' : ((n + 1 : ℕ) : WithTop ℕ) < hittingAfter X {(0, 0), f K} 0 ω := by
        dsimp only [τ, X] at hsucc ⊢
        rwa [← sedEpochEntrance_apply]
      have hn : (n : WithTop ℕ) < τ ω :=
        (WithTop.coe_lt_coe.mpr (Nat.lt_succ_self n)).trans hsucc
      rcases ih hn with ⟨j, hj1, hjK, hXn⟩
      have hnot0 : X (n + 1) ω ≠ (0, 0) := fun h ↦
        notMem_of_lt_hittingAfter hsucc' (Nat.zero_le (n + 1)) (Or.inl h)
      have hnotK : X (n + 1) ω ≠ f K := fun h ↦
        notMem_of_lt_hittingAfter hsucc' (Nat.zero_le (n + 1)) (Or.inr h)
      rw [show X (n + 1) ω = sedMarkStep r (f j) (epochMark n ω) by
        rw [← hXn]; exact sedEpochChain_succ r (f 1) n ω] at hnot0 hnotK ⊢
      cases hm : epochMark n ω with
      | arrival =>
        rw [hm] at hnot0 hnotK
        rw [hstep_arr j hj1 hjK] at hnot0 hnotK ⊢
        refine ⟨j + 1, by omega, ?_, rfl⟩
        have : j + 1 ≠ K := fun heq ↦ hnotK (by rw [heq])
        omega
      | serviceOne =>
        rw [hm] at hnot0 hnotK
        by_cases hi : idleMark = .serviceOne
        · rw [hi] at hstep_idle
          rw [hstep_idle j hj1 hjK.le]
          exact ⟨j, hj1, hjK, rfl⟩
        · have hi2 : idleMark = .serviceTwo := by cases idleMark <;> tauto
          rw [(hstep_srv_active j hj1 hjK).2 hi2] at hnot0 hnotK ⊢
          refine ⟨j - 1, ?_, by omega, rfl⟩
          have : j - 1 ≠ 0 := fun heq ↦ hnot0 (by rw [heq, hf0])
          omega
      | serviceTwo =>
        rw [hm] at hnot0 hnotK
        by_cases hi : idleMark = .serviceTwo
        · rw [hi] at hstep_idle
          rw [hstep_idle j hj1 hjK.le]
          exact ⟨j, hj1, hjK, rfl⟩
        · have hi1 : idleMark = .serviceOne := by cases idleMark <;> tauto
          rw [(hstep_srv_active j hj1 hjK).1 hi1] at hnot0 hnotK ⊢
          refine ⟨j - 1, ?_, by omega, rfl⟩
          have : j - 1 ≠ 0 := fun heq ↦ hnot0 (by rw [heq, hf0])
          omega
  let g : ℕ → ℝ := mm1Scale lam μActive K
  let G : ℕ → SystemSample → ℝ := fun N ω ↦
    if (N : WithTop ℕ) ≤ τ ω then g (coord (X N ω))
    else g (coord (X ((τ ω).untopD 0) ω))
  have hG_m : ∀ N, Measurable (G N) := fun N ↦ by
    have hm1 : MeasurableSet {ω | (N : WithTop ℕ) ≤ τ ω} := by
      rcases Nat.eq_zero_or_pos N with rfl | hN
      · convert MeasurableSet.univ using 1; ext ω; cases τ ω <;> simp
      · let v : ℕ := N - 1
        convert (epochFiltration.le v _ (hτ.measurableSet_le v)).compl using 1
        ext ω
        simp only [mem_ofPred_eq, mem_compl_iff, not_le]
        cases τ ω with
        | top => simp
        | coe u => simp only [Nat.cast_withTop, WithTop.coe_le_coe, WithTop.coe_lt_coe]; omega
    have hX_tau : Measurable fun ω ↦ X ((τ ω).untopD 0) ω := by
      intro S _
      have hU : (fun ω ↦ X ((τ ω).untopD 0) ω) ⁻¹' S =
          (⋃ k : ℕ, {ω | τ ω = WithTop.some k} ∩ X k ⁻¹' S) ∪
            ({ω | τ ω = ⊤} ∩ X 0 ⁻¹' S) := by
        ext ω
        simp only [mem_preimage, mem_union, mem_iUnion, mem_inter_iff, mem_ofPred_eq]
        cases h : τ ω with
        | top => simp
        | coe k =>
          simp only [WithTop.untopD_coe, WithTop.coe_inj, WithTop.coe_ne_top, false_and, or_false]
          exact ⟨fun hs ↦ ⟨k, rfl, hs⟩, fun ⟨_, heq, hs⟩ ↦ heq ▸ hs⟩
      rw [hU]
      exact (MeasurableSet.iUnion fun k ↦
        (epochFiltration.le k _ (hτ.measurableSet_eq_of_countable k)).inter
          ((measurable_sedEpochChain r (f 1) k) .of_discrete)).union
        (hτ.measurableSet_eq_top.inter ((measurable_sedEpochChain r (f 1) 0) .of_discrete))
    exact Measurable.ite hm1
      ((measurable_of_countable fun q ↦ g (coord q)).comp (measurable_sedEpochChain r (f 1) N))
      ((measurable_of_countable fun q ↦ g (coord q)).comp hX_tau)
  have hG_bdd : ∀ N ω, 0 ≤ G N ω ∧ G N ω ≤ 1 := fun N ω ↦ by
    dsimp only [G, g]
    split_ifs <;> exact mm1Scale_bounds hlam hμActive K _
  have hG_int : ∀ N, Integrable (G N) P := fun N ↦
    Integrable.of_bound (hG_m N).aestronglyMeasurable 1 (Eventually.of_forall fun ω ↦ by
      rw [Real.norm_of_nonneg (hG_bdd N ω).1]; exact (hG_bdd N ω).2)
  have hG_step_int : ∀ N, ∫ ω, G (N + 1) ω ∂P = ∫ ω, G N ω ∂P := fun N ↦ by
    have hdiff_eq : (fun ω ↦ G (N + 1) ω - G N ω) = fun ω ↦
        if (N : WithTop ℕ) < τ ω then g (coord (X (N + 1) ω)) - g (coord (X N ω)) else 0 := by
      ext ω
      dsimp only [G]
      by_cases hlt : (N : WithTop ℕ) < τ ω
      · have h1 : ((N + 1 : ℕ) : WithTop ℕ) ≤ τ ω := by
          cases h : τ ω with
          | top => exact le_top
          | coe u =>
            rw [h] at hlt
            exact WithTop.coe_le_coe.mpr (WithTop.coe_lt_coe.mp hlt)
        have h0 : (N : WithTop ℕ) ≤ τ ω := hlt.le
        simp only [hlt, h1, h0, ↓reduceIte]
      · have hle : τ ω ≤ (N : WithTop ℕ) := not_lt.mp hlt
        have hn1 : ¬ ((N + 1 : ℕ) : WithTop ℕ) ≤ τ ω :=
          not_le.mpr (hle.trans_lt (WithTop.coe_lt_coe.mpr (Nat.lt_succ_self N)))
        by_cases heq : τ ω = (N : WithTop ℕ)
        · have hN_le : (N : WithTop ℕ) ≤ τ ω := by rw [heq]
          have hNu : (τ ω).untopD 0 = N := by rw [heq]; rfl
          simp only [hlt, hn1, hN_le, hNu, ↓reduceIte, sub_self]
        · have hlt' : τ ω < (N : WithTop ℕ) := lt_of_le_of_ne hle heq
          have hn0 : ¬ (N : WithTop ℕ) ≤ τ ω := not_le.mpr hlt'
          simp only [hlt, hn1, hn0, ↓reduceIte, sub_self]
    have hsub_int : Integrable (fun ω ↦ G (N + 1) ω - G N ω) P :=
      (hG_int (N + 1)).sub (hG_int N)
    rw [← sub_eq_zero, ← integral_sub (hG_int (N + 1)) (hG_int N)]
    have hsplit_sum : (fun ω ↦ G (N + 1) ω - G N ω) = fun ω ↦
        ∑ j ∈ Finset.Ico 1 K,
          ({ω' | (N : WithTop ℕ) < τ ω' ∧ X N ω' = f j}).indicator
            (fun ω' ↦ g (coord (sedMarkStep r (f j) (epochMark N ω'))) - g j) ω := by
      ext ω
      rw [congrFun hdiff_eq ω]
      by_cases hlt : (N : WithTop ℕ) < τ ω
      · rcases hinv_lt N ω hlt with ⟨j, hj1, hjK, hXn⟩
        have hmem_j : j ∈ Finset.Ico 1 K := Finset.mem_Ico.mpr ⟨hj1, hjK⟩
        have hω_in : ω ∈ {ω' | (N : WithTop ℕ) < τ ω' ∧ X N ω' = f j} := ⟨hlt, hXn⟩
        have hother : ∀ j' ∈ Finset.Ico 1 K, j' ≠ j →
            ({ω' | (N : WithTop ℕ) < τ ω' ∧ X N ω' = f j'}).indicator
              (fun ω' ↦ g (coord (sedMarkStep r (f j') (epochMark N ω'))) - g j') ω = 0 :=
          fun j' _ hne ↦ Set.indicator_of_notMem
            (fun (h : (N : WithTop ℕ) < τ ω ∧ X N ω = f j') ↦ hne (hf_inj (h.2.symm.trans hXn))) _
        rw [Finset.sum_eq_single j hother (fun h ↦ absurd hmem_j h), Set.indicator_of_mem hω_in,
          ite_eq_left_iff.mpr fun h ↦ absurd hlt h,
          show X (N + 1) ω = sedMarkStep r (f j) (epochMark N ω) by
            rw [← hXn]; exact sedEpochChain_succ r (f 1) N ω, hXn, hf_coord]
      · simp [hlt]
    have hE_j_m : ∀ j, MeasurableSet[epochFiltration N]
        {ω' | (N : WithTop ℕ) < τ ω' ∧ X N ω' = f j} := fun j ↦ by
      have hm_lt : MeasurableSet[epochFiltration N] {ω' | (N : WithTop ℕ) < τ ω'} := by
        convert (hτ.measurableSet_le N).compl using 1
        ext ω'
        simp [not_le]
      exact hm_lt.inter
        (measurable_sedEpochChain_epochFiltration r (f 1) N (measurableSet_singleton (f j)))
    have hterm_zero : ∀ j ∈ Finset.Ico 1 K,
        ∫ ω, ({ω' | (N : WithTop ℕ) < τ ω' ∧ X N ω' = f j}).indicator
          (fun ω' ↦ g (coord (sedMarkStep r (f j) (epochMark N ω'))) - g j) ω ∂P = 0 := by
      intro j hj
      have hj1 : 1 ≤ j := (Finset.mem_Ico.mp hj).1
      have hjK : j < K := (Finset.mem_Ico.mp hj).2
      let E_j : Set SystemSample := {ω' | (N : WithTop ℕ) < τ ω' ∧ X N ω' = f j}
      have hE_j : MeasurableSet[epochFiltration N] E_j := hE_j_m j
      let ψ : SystemSample → ℝ :=
        fun ω' ↦ g (coord (sedMarkStep r (f j) (epochMark 0 ω'))) - g j
      have hψ_m : Measurable ψ :=
        (measurable_of_countable fun mk ↦ g (coord (sedMarkStep r (f j) mk)) - g j).comp
          (measurable_epochMark 0)
      have hind : IndepFun (E_j.indicator (fun _ ↦ (1 : ℝ)))
          (fun ω ↦ ψ (shiftSample N ω)) P := by
        have h1 : Measurable[epochFiltration N] (E_j.indicator (fun _ ↦ (1 : ℝ))) :=
          measurable_const.indicator hE_j
        rw [indepFun_iff_measure_inter_preimage_eq_mul]
        intro A B hA hB
        exact (Indep_iff _ _ P).mp (indep_epochFiltration_shiftSample hlam hμ₁ hμ₂ N)
          _ _ (h1 hA) ⟨ψ ⁻¹' B, hψ_m hB, rfl⟩
      have hmul_eq : E_j.indicator
          (fun ω' ↦ g (coord (sedMarkStep r (f j) (epochMark N ω'))) - g j) =
          fun ω ↦ E_j.indicator (fun _ ↦ (1 : ℝ)) ω * ψ (shiftSample N ω) := by
        ext ω
        simp only [ψ, epochMark_shiftSample, add_zero]
        by_cases hω : ω ∈ E_j <;> simp [hω]
      have h1_int : Integrable (E_j.indicator (fun _ ↦ (1 : ℝ))) P :=
        (integrable_const 1).indicator (epochFiltration.le N _ hE_j)
      have hψ_bdd : ∀ ω', |ψ ω'| ≤ 2 := fun ω' ↦ by
        have hb1 := mm1Scale_bounds hlam hμActive K (coord (sedMarkStep r (f j) (epochMark 0 ω')))
        have hb2 := mm1Scale_bounds hlam hμActive K j
        dsimp only [ψ]
        rw [abs_le]
        exact ⟨by linarith [hb1.1, hb2.2], by linarith [hb1.2, hb2.1]⟩
      have hψ_int : Integrable ψ P :=
        Integrable.of_bound hψ_m.aestronglyMeasurable 2
          (Eventually.of_forall fun ω' ↦ by rw [Real.norm_eq_abs]; exact hψ_bdd ω')
      have hψ_sh_int : Integrable (fun ω ↦ ψ (shiftSample N ω)) P :=
        (measurePreserving_shiftSample hlam hμ₁ hμ₂ N).integrable_comp_of_integrable hψ_int
      rw [hmul_eq, hind.integral_fun_mul_eq_mul_integral
        h1_int.aestronglyMeasurable hψ_sh_int.aestronglyMeasurable,
        ← integral_map (measurable_shiftSample N).aemeasurable hψ_m.aestronglyMeasurable,
        (measurePreserving_shiftSample hlam hμ₁ hμ₂ N).map_eq]
      have hψ_zero : ∫ ω', ψ ω' ∂P = 0 := by
        let φ : EventMark → ℝ := fun mk ↦ g (coord (sedMarkStep r (f j) mk)) - g j
        have hlaw := hasLaw_epochMark hlam hμ₁ hμ₂ 0
        have heq_ψ : ψ = fun ω' ↦ φ (epochMark 0 ω') := rfl
        dsimp only [P]
        rw [heq_ψ,
          ← integral_map hlaw.aemeasurable (measurable_of_countable φ).aestronglyMeasurable,
          hlaw.map_eq, integral_fintype Integrable.of_finite]
        rw [show (Finset.univ : Finset EventMark) = {.arrival, .serviceOne, .serviceTwo} from rfl,
          Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_singleton]
        have hmeas_w : ∀ mk : EventMark,
            (eventMarkMeasure lam μ₁ μ₂).real {mk} = eventMarkWeight lam μ₁ μ₂ mk :=
          fun mk ↦ eventMarkMeasure_real_singleton hlam hμ₁ hμ₂ mk
        simp only [smul_eq_mul, hmeas_w]
        have hΛ : totalRate lam μ₁ μ₂ ≠ 0 := (totalRate_pos hlam hμ₁ hμ₂).ne'
        have harm := mm1Scale_harmonic hlam hμActive hj1 hjK
        have hlam_s : lam + μActive ≠ 0 := by linarith
        have hharm' : lam * g (j + 1) + μActive * g (j - 1) = (lam + μActive) * g j := by
          dsimp only [g] at harm ⊢
          field_simp [hlam_s] at harm
          linarith
        have harr_v : φ .arrival = g (j + 1) - g j := by
          simp [φ, hstep_arr j hj1 hjK, hf_coord]
        have hsrv_v :
            (idleMark = .serviceOne → φ .serviceTwo = g (j - 1) - g j ∧ φ .serviceOne = 0) ∧
            (idleMark = .serviceTwo → φ .serviceOne = g (j - 1) - g j ∧ φ .serviceTwo = 0) := by
          refine ⟨fun h1 ↦ ⟨?_, ?_⟩, fun h2 ↦ ⟨?_, ?_⟩⟩
          · simp [φ, (hstep_srv_active j hj1 hjK).1 h1, hf_coord]
          · simp [φ, h1 ▸ hstep_idle j hj1 hjK.le, hf_coord]
          · simp [φ, (hstep_srv_active j hj1 hjK).2 h2, hf_coord]
          · simp [φ, h2 ▸ hstep_idle j hj1 hjK.le, hf_coord]
        have hsum_w : eventMarkWeight lam μ₁ μ₂ .arrival +
            eventMarkWeight lam μ₁ μ₂ .serviceOne +
            eventMarkWeight lam μ₁ μ₂ .serviceTwo = 1 := by
          have hs := sum_eventMarkWeight hlam hμ₁ hμ₂
          rw [show (Finset.univ : Finset EventMark) =
            {.arrival, .serviceOne, .serviceTwo} from rfl,
            Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_singleton] at hs
          linarith
        cases hi : idleMark
        · exact absurd hi hidle
        · have h1 := hsrv_v.1 hi
          have hwa : eventMarkWeight lam μ₁ μ₂ .arrival = lam / totalRate lam μ₁ μ₂ := by
            rw [eventMarkWeight_arrival, totalRate_apply]
          have hw1 : eventMarkWeight lam μ₁ μ₂ .serviceOne = μIdle / totalRate lam μ₁ μ₂ := by
            simpa [hi] using hweight
          have hw2 : eventMarkWeight lam μ₁ μ₂ .serviceTwo = μActive / totalRate lam μ₁ μ₂ := by
            rw [hwa, hw1] at hsum_w
            field_simp [hΛ] at hsum_w ⊢
            linarith [hsum]
          rw [harr_v, h1.1, h1.2, hwa, hw1, hw2]
          field_simp [hΛ]
          linarith
        · have h2 := hsrv_v.2 hi
          have hwa : eventMarkWeight lam μ₁ μ₂ .arrival = lam / totalRate lam μ₁ μ₂ := by
            rw [eventMarkWeight_arrival, totalRate_apply]
          have hw2 : eventMarkWeight lam μ₁ μ₂ .serviceTwo = μIdle / totalRate lam μ₁ μ₂ := by
            simpa [hi] using hweight
          have hw1 : eventMarkWeight lam μ₁ μ₂ .serviceOne = μActive / totalRate lam μ₁ μ₂ := by
            rw [hwa, hw2] at hsum_w
            field_simp [hΛ] at hsum_w ⊢
            linarith [hsum]
          rw [harr_v, h2.1, h2.2, hwa, hw1, hw2]
          field_simp [hΛ]
          linarith
      rw [hψ_zero, mul_zero]
    rw [show (fun ω ↦ G (N + 1) ω - G N ω) = _ from hsplit_sum, integral_finsetSum _ fun j _ ↦ ?_]
    · exact Finset.sum_eq_zero hterm_zero
    · exact Integrable.of_bound (((measurable_of_countable fun mk ↦
        g (coord (sedMarkStep r (f j) mk)) - g j).comp
        (measurable_epochMark N)).indicator
          (epochFiltration.le N _ (hE_j_m j))).aestronglyMeasurable 2
        (Eventually.of_forall fun ω ↦ by
          dsimp only [Set.indicator]
          split_ifs
          · rw [Real.norm_eq_abs, abs_le]
            have hb1 := mm1Scale_bounds hlam hμActive K
              (coord (sedMarkStep r (f j) (epochMark N ω)))
            have hb2 := mm1Scale_bounds hlam hμActive K j
            exact ⟨by linarith [hb1.1, hb2.2], by linarith [hb1.2, hb2.1]⟩
          · norm_num)
  have hG_const : ∀ N, ∫ ω, G N ω ∂P = g 1 := fun N ↦ by
    induction N with
    | zero =>
      have h0 : G 0 = fun _ ↦ g 1 := by
        ext ω
        dsimp only [G]
        have hle0 : (0 : WithTop ℕ) ≤ τ ω := by cases τ ω <;> simp
        simp [hle0, X, hf_coord]
      rw [h0, integral_const, smul_eq_mul, measureReal_def, measure_univ, ENNReal.toReal_one,
        one_mul]
    | succ N ih => exact (hG_step_int N).trans ih
  let E_hit : Set SystemSample := {ω | τ ω ≠ ⊤ ∧ X ((τ ω).untopD 0) ω = f K}
  have hE_hit_m : MeasurableSet E_hit :=
    hτ.measurableSet_eq_top.compl.inter
      (hτ.measurableSpace_le _
        (measurableSet_stoppedShiftSample_event (r := r) (x := f 1) (A := {(0, 0), f K})
          (S := {f K})))
  have hG_tend : Tendsto (fun N ↦ ∫ ω, G N ω ∂P) atTop
      (𝓝 (∫ ω, E_hit.indicator (fun _ ↦ (1 : ℝ)) ω ∂P)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ))
      (fun N ↦ (hG_m N).aestronglyMeasurable) (integrable_const 1)
      (fun N ↦ Eventually.of_forall fun ω ↦ by
        rw [Real.norm_of_nonneg (hG_bdd N ω).1]; exact (hG_bdd N ω).2) ?_
    filter_upwards [hτ_fin] with ω hfin
    obtain ⟨M, hM⟩ := WithTop.ne_top_iff_exists.mp hfin
    have hmem : X M ω = (0, 0) ∨ X M ω = f K := by
      have hm := hittingAfter_mem_set_of_ne_top (u := X) (s := {(0, 0), f K}) (n := 0) (ω := ω)
        (by dsimp only [X]; rw [← sedEpochEntrance_apply]; exact hfin)
      change X ((hittingAfter X {(0, 0), f K} 0 ω).untopA) ω ∈ ({(0, 0), f K} : Set (ℕ × ℕ)) at hm
      have hu : (hittingAfter X {(0, 0), f K} 0 ω).untopA = M := by
        dsimp only [τ, X] at hM ⊢
        rw [← sedEpochEntrance_apply, ← hM]
        rfl
      rw [hu] at hm
      exact hm
    have hlim : E_hit.indicator (fun _ ↦ (1 : ℝ)) ω = g (coord (X M ω)) := by
      have hu : (τ ω).untopD 0 = M := by rw [← hM, WithTop.untopD_coe]
      rcases hmem with h0 | hK_eq
      · have hnot : ω ∉ E_hit := fun h ↦ by
          have h2 := h.2
          rw [hu] at h2
          have : (0, 0) = f K := h0.symm.trans h2
          rw [← hf0] at this
          exact (by omega : 0 ≠ K) (hf_inj this)
        rw [Set.indicator_of_notMem hnot, h0, ← hf0, hf_coord]
        exact (mm1Scale_zero lam μActive K).symm
      · have hin : ω ∈ E_hit := ⟨hfin, by rwa [hu]⟩
        rw [Set.indicator_of_mem hin, hK_eq, hf_coord]
        exact (mm1Scale_self hlam hμActive hK).symm
    rw [hlim]
    refine tendsto_atTop_of_eventually_const (i₀ := M + 1) fun N hN ↦ ?_
    have hnot_le' : ¬ (N : WithTop ℕ) ≤ (M : WithTop ℕ) := by
      simp only [Nat.cast_withTop, WithTop.coe_le_coe]
      omega
    dsimp only [G]
    rw [← hM, WithTop.untopD_coe, ite_eq_right_iff]
    intro hNM
    exact absurd hNM hnot_le'
  have hP_hit : P.real E_hit = mm1ReachProb (lam / μActive) K := by
    have heq_lim := tendsto_nhds_unique (tendsto_const_nhds.congr fun N ↦ (hG_const N).symm)
      hG_tend
    rw [integral_indicator_const 1 hE_hit_m, smul_eq_mul, mul_one] at heq_lim
    rw [← heq_lim]
    exact mm1Scale_one_eq_mm1ReachProb hlam hμActive hK
  let E_next : Set SystemSample :=
    {ω' | ∃ j : ℕ, (∀ i < j, epochMark i ω' = idleMark) ∧ epochMark j ω' = .arrival}
  have hE_next_m : MeasurableSet E_next := by
    rw [show E_next = ⋃ j : ℕ,
      (⋂ i ∈ Finset.range j, epochMark i ⁻¹' {idleMark}) ∩ epochMark j ⁻¹' {.arrival} by
      ext ω; simp [E_next, Finset.mem_range]]
    exact MeasurableSet.iUnion fun j ↦
      (Finset.measurableSet_biInter (Finset.range j) fun i _ ↦
        measurable_epochMark i (measurableSet_singleton idleMark)).inter
        (measurable_epochMark j (measurableSet_singleton EventMark.arrival))
  have hP_next : P.real E_next = lam / (lam + μActive) :=
    probReal_first_nonIdle_eq_div hlam hμ₁ hμ₂ idleMark hidle hsum hweight hμIdle.le hμActive
  have hE_hit_τ : MeasurableSet[hτ.measurableSpace] E_hit := by
    have h1 : MeasurableSet[hτ.measurableSpace] {ω | τ ω ≠ ⊤} := by
      rw [show {ω | τ ω ≠ ⊤} = ⋃ n : ℕ, {ω | τ ω = WithTop.some n} by
        ext ω
        simp only [mem_ofPred_eq, ne_eq, mem_iUnion]
        exact ⟨fun h ↦ let ⟨n, hn⟩ := WithTop.ne_top_iff_exists.mp h; ⟨n, hn.symm⟩,
          fun ⟨n, hn⟩ ↦ hn ▸ WithTop.coe_ne_top⟩]
      exact MeasurableSet.iUnion fun n ↦ hτ.measurableSet_eq_of_countable' n
    have h2 : MeasurableSet[hτ.measurableSpace] {ω | X ((τ ω).untopD 0) ω = f K} :=
      measurableSet_stoppedShiftSample_event (r := r) (x := f 1) (A := {(0, 0), f K}) (S := {f K})
    exact h1.inter h2
  have hE_hit_inter : E_hit ∩ {ω | τ ω ≠ ⊤} = E_hit := Set.inter_eq_left.mpr fun _ h ↦ h.1
  have hmeas_prod :
      P.real (E_hit ∩ (fun ω ↦ shiftSample ((τ ω).untopD 0) ω) ⁻¹' E_next) =
        mm1ReachProb (lam / μActive) K * (lam / (lam + μActive)) := by
    have hm := measure_inter_preimage_stoppedShiftSample hlam hμ₁ hμ₂ hτ hE_hit_τ hE_next_m
    rw [hE_hit_inter] at hm
    rw [measureReal_def, hm, ENNReal.toReal_mul, ← measureReal_def, ← measureReal_def,
      hP_hit, hP_next]
  have hae_sub : E_hit ∩ (fun ω ↦ shiftSample ((τ ω).untopD 0) ω) ⁻¹' E_next ≤ᵐ[P]
      {ω | hittingAfter X {(0, 0)} 0 ω ≠ ⊤ ∧
        ∃ u : ℕ, (u : WithTop ℕ) ≤ hittingAfter X {(0, 0)} 0 ω ∧
          1 ≤ (X u ω).1 ∧ 1 ≤ (X u ω).2} := by
    filter_upwards [ae_sedEpochEntrance_zero_ne_top hlam hμ₁ hμ₂ hstab hr (f 1)] with
      ω h0 ⟨⟨htop, hXK⟩, j, hj_idle, hj_arr⟩
    obtain ⟨m, hm⟩ := WithTop.ne_top_iff_exists.mp htop
    have hm_u : (τ ω).untopD 0 = m := by rw [← hm, WithTop.untopD_coe]
    dsimp only at hj_idle hj_arr
    rw [hm_u] at hXK hj_idle hj_arr
    have hm_lt_zero : (m : WithTop ℕ) < hittingAfter X {(0, 0)} 0 ω := by
      have hne0 : X m ω ≠ (0, 0) := by
        rw [hXK, ← hf0]; intro h; exact (by omega : K ≠ 0) (hf_inj h)
      have hle0 : (m : WithTop ℕ) ≤ hittingAfter X {(0, 0)} 0 ω :=
        calc (m : WithTop ℕ) = τ ω := hm
          _ = hittingAfter X {(0, 0), f K} 0 ω := sedEpochEntrance_apply r _ _ ω
          _ ≤ hittingAfter X {(0, 0)} 0 ω := hittingAfter_anti X 0
            (Set.subset_union_left : ({(0, 0)} : Set _) ⊆ {(0, 0), f K}) ω
      by_contra hnot
      have heq0 : hittingAfter X {(0, 0)} 0 ω = (m : WithTop ℕ) :=
        le_antisymm (not_lt.mp hnot) hle0
      have hmem := hittingAfter_mem_set_of_ne_top (u := X) (s := {(0, 0)}) (n := 0)
        (by rw [heq0]; exact WithTop.coe_ne_top)
      have hu0 : (hittingAfter X {(0, 0)} 0 ω).untopA = m := by rw [heq0]; rfl
      rw [hu0] at hmem
      exact hne0 hmem
    have hstay : ∀ i ≤ j, X (m + i) ω = f K := fun i hi ↦ by
      induction i with
      | zero => simpa using hXK
      | succ i ih =>
        rw [← add_assoc,
          show X (m + i + 1) ω = sedMarkStep r (X (m + i) ω) (epochMark (m + i) ω) from
            sedEpochChain_succ r (f 1) (m + i) ω,
          ih (Nat.le_of_succ_le hi),
          show epochMark (m + i) ω = idleMark by
            simpa [epochMark_shiftSample] using hj_idle i (by omega),
          hstep_idle K hK le_rfl]
    have hmj_lt : ((m + j : ℕ) : WithTop ℕ) < hittingAfter X {(0, 0)} 0 ω := by
      have hle_j : ∀ i ≤ j, ((m + i : ℕ) : WithTop ℕ) < hittingAfter X {(0, 0)} 0 ω := by
        intro i hi
        induction i with
        | zero => simpa using hm_lt_zero
        | succ i ih =>
          have h1 : ((m + i : ℕ) : WithTop ℕ) < hittingAfter X {(0, 0)} 0 ω :=
            ih (Nat.le_of_succ_le hi)
          have h2 : ((m + (i + 1) : ℕ) : WithTop ℕ) ≤ hittingAfter X {(0, 0)} 0 ω := by
            cases hz : hittingAfter X {(0, 0)} 0 ω with
            | top => exact le_top
            | coe U =>
              rw [hz] at h1
              exact WithTop.coe_le_coe.mpr (WithTop.coe_lt_coe.mp h1)
          rcases eq_or_lt_of_le h2 with heq | hlt
          · exfalso
            have hmem := hittingAfter_mem_set_of_ne_top (u := X) (s := {(0, 0)}) (n := 0)
              (by rw [← heq]; exact WithTop.coe_ne_top)
            have hu' : (hittingAfter X {(0, 0)} 0 ω).untopA = m + (i + 1) := by
              rw [← heq]; rfl
            rw [hu', hstay (i + 1) hi, ← hf0] at hmem
            exact (by omega : K ≠ 0) (hf_inj hmem)
          · exact hlt
      exact hle_j j le_rfl
    have hm_j1_le : ((m + j + 1 : ℕ) : WithTop ℕ) ≤ hittingAfter X {(0, 0)} 0 ω := by
      cases hz : hittingAfter X {(0, 0)} 0 ω with
      | top => exact le_top
      | coe U =>
        rw [hz] at hmj_lt
        exact WithTop.coe_le_coe.mpr (WithTop.coe_lt_coe.mp hmj_lt)
    have hX_succ : X (m + j + 1) ω = sedMarkStep r (f K) .arrival := by
      rw [show X (m + j + 1) ω = sedMarkStep r (X (m + j) ω) (epochMark (m + j) ω) from
        sedEpochChain_succ r (f 1) (m + j) ω, hstay j le_rfl,
        show epochMark (m + j) ω = .arrival by simpa [epochMark_shiftSample] using hj_arr]
    exact ⟨by simpa [X] using h0, m + j + 1, hm_j1_le, hgoal_K _ hX_succ⟩
  rw [← hmeas_prod, measureReal_def, measureReal_def]
  exact ENNReal.toReal_mono (measure_ne_top P _) (measure_mono_ae hae_sub)

end Papers.arxiv_2609_06881

end
