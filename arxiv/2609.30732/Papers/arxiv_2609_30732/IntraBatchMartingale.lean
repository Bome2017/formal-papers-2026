module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Haoxuan Wang, Yuchen Fang, Sen Na,
   "TR-SSQP: A Trust-Region Method for Constrained Stochastic Optimization under Heavy-Tailed
   Noise", arXiv:2609.30732, https://arxiv.org/abs/2609.30732. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2609_30732.ConditionalDropInfo

import PaperLib.Probability.Martingale.VectorMoment
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.SpecificFunctions.Pow

/-!
# Vector Martingale Inequality and Lexicographic Intra-Batch Martingale Bound

Formalization of Lemma `lem:vector_mds_inequality` and the lexicographic intra-batch
martingale-difference inequality (`eq:martingale_array_bound_proof`–
`eq:martingale_array_final_bound_proof`) in Appendix C.3 of `arXiv:2609.30732`.

## Main declarations

* `Papers.arxiv_2609_30732.vector_mds_inequality`: Euclidean `1`-indexed vector-valued
  martingale-difference `L¹`–`L^p` inequality (`p ∈ [1, 2]`, constant `2 * √2`,
  `lem:vector_mds_inequality`).
* `Papers.arxiv_2609_30732.intraBatch_martingale_bound`: lexicographic intra-batch `L¹`–`L^p`
  martingale-difference bound for weighted sums of mini-batch gradient noise.

## Source correspondence

* Appendix C.3:
  `Papers.arxiv_2609_30732.vector_mds_inequality`.
* Appendix C.3 (`\label{eq:martingale_array_bound_proof}`–
  `\label{eq:martingale_array_final_bound_proof}`):
  `Papers.arxiv_2609_30732.intraBatch_martingale_bound`.

## Formalization Notes

None.
-/

public section

open Filter Finset MeasureTheory Optimization ProbabilityTheory Set
open scoped BigOperators Gradient NNReal Topology

namespace Papers.arxiv_2609_30732

/-! ### 1. Euclidean Vector Martingale-Difference Inequality (`lem:vector_mds_inequality`) -/

section VectorMdsInequality

/-- **Vector-valued martingale-difference moment inequality**:
for integrable random vectors `{Y_s}_{s=1}^k` in `ℝ^d` adapted to `{ℱ_s}_{s=0}^k` with
`E[Y_s | ℱ_{s-1}] = 0` for `1 ≤ s ≤ k` and any `p ∈ [1, 2]`,
`E[‖∑_{s=1}^k Y_s‖] ≤ 2 * √2 * E[(∑_{s=1}^k ‖Y_s‖ ^ p) ^ (1 / p)]`. -/
theorem vector_mds_inequality {d : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsFiniteMeasure μ] {ℱ : Filtration ℕ mΩ}
    {Y : ℕ → Ω → EuclideanSpace ℝ (Fin d)} {k : ℕ} {p : ℝ}
    (hadapt : ∀ s ∈ Finset.Icc 1 k, StronglyMeasurable[ℱ s] (Y s))
    (hint : ∀ s ∈ Finset.Icc 1 k, Integrable (Y s) μ)
    (hcond : ∀ s ∈ Finset.Icc 1 k, μ[Y s | ℱ (s - 1)] =ᵐ[μ] 0)
    (hp1 : 1 ≤ p) (hp2 : p ≤ 2) :
    ∫ ω, ‖∑ s ∈ Finset.Icc 1 k, Y s ω‖ ∂μ ≤
      2 * Real.sqrt 2 * ∫ ω, (∑ s ∈ Finset.Icc 1 k, ‖Y s ω‖ ^ p) ^ (1 / p) ∂μ :=
  MeasureTheory.integral_norm_sum_Icc_rpow_le_of_condExp_eq_zero hadapt hint hcond hp1 hp2

end VectorMdsInequality

/-! ### 2. Lexicographic Intra-Batch Martingale Difference Inequality -/

section IntraBatchMartingaleBound

private noncomputable def batchPrefixEnd (sched : TrSsqpSchedule) (s₀ : ℕ) : ℕ → ℕ
  | 0 => 0
  | r + 1 => batchPrefixEnd sched s₀ r + scheduleBatch sched.N₀ sched.a₃ (s₀ + r)

private lemma batchPrefixEnd_zero (sched : TrSsqpSchedule) (s₀ : ℕ) :
    batchPrefixEnd sched s₀ 0 = 0 := rfl

private lemma batchPrefixEnd_succ (sched : TrSsqpSchedule) (s₀ r : ℕ) :
    batchPrefixEnd sched s₀ (r + 1) =
      batchPrefixEnd sched s₀ r + scheduleBatch sched.N₀ sched.a₃ (s₀ + r) := rfl

private lemma batchPrefixEnd_mono (sched : TrSsqpSchedule) (s₀ : ℕ) :
    Monotone (batchPrefixEnd sched s₀) := by
  refine monotone_nat_of_le_succ fun r ↦ ?_
  rw [batchPrefixEnd_succ]
  exact Nat.le_add_right _ _

private lemma exists_lex_interval (sched : TrSsqpSchedule) (s₀ K t : ℕ)
    (ht : t < batchPrefixEnd sched s₀ K) :
    ∃ r : Fin K,
      batchPrefixEnd sched s₀ r.1 ≤ t ∧
        t < batchPrefixEnd sched s₀ (r.1 + 1) := by
  induction K with
  | zero => simp [batchPrefixEnd_zero] at ht
  | succ K ih =>
    by_cases hlt : t < batchPrefixEnd sched s₀ K
    · obtain ⟨r, hr1, hr2⟩ := ih hlt
      exact ⟨r.castSucc, hr1, hr2⟩
    · exact ⟨Fin.last K, le_of_not_gt hlt, ht⟩

private noncomputable def lexIndexEquiv (sched : TrSsqpSchedule) (s₀ K : ℕ) :
    (Σ r : Fin K, Fin (scheduleBatch sched.N₀ sched.a₃ (s₀ + r.1))) ≃
      Fin (batchPrefixEnd sched s₀ K) where
  toFun p := ⟨batchPrefixEnd sched s₀ p.1.1 + p.2.1, by
    have h1 : batchPrefixEnd sched s₀ (p.1.1 + 1) ≤ batchPrefixEnd sched s₀ K :=
      batchPrefixEnd_mono sched s₀ p.1.2
    have h2 : batchPrefixEnd sched s₀ p.1.1 + p.2.1 <
        batchPrefixEnd sched s₀ (p.1.1 + 1) := by
      rw [batchPrefixEnd_succ]
      exact Nat.add_lt_add_left p.2.2 _
    exact lt_of_lt_of_le h2 h1⟩
  invFun t :=
    let h := exists_lex_interval sched s₀ K t.1 t.2
    ⟨h.choose, ⟨t.1 - batchPrefixEnd sched s₀ h.choose.1, by
      have h1 := h.choose_spec.1
      have h2 := h.choose_spec.2
      rw [batchPrefixEnd_succ] at h2
      omega⟩⟩
  left_inv p := by
    have hp2 : batchPrefixEnd sched s₀ p.1.1 + p.2.1 <
        batchPrefixEnd sched s₀ (p.1.1 + 1) := by
      rw [batchPrefixEnd_succ]
      exact Nat.add_lt_add_left p.2.2 _
    have hltK : batchPrefixEnd sched s₀ p.1.1 + p.2.1 < batchPrefixEnd sched s₀ K :=
      lt_of_lt_of_le hp2 (batchPrefixEnd_mono sched s₀ p.1.2)
    let h := exists_lex_interval sched s₀ K (batchPrefixEnd sched s₀ p.1.1 + p.2.1) hltK
    dsimp only
    have hr_eq : h.choose = p.1 := by
      rcases h.choose_spec with ⟨ha, hb⟩
      by_contra hne
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
      · have hle : batchPrefixEnd sched s₀ (h.choose.1 + 1) ≤
            batchPrefixEnd sched s₀ p.1.1 := batchPrefixEnd_mono sched s₀ hlt
        omega
      · have hle : batchPrefixEnd sched s₀ (p.1.1 + 1) ≤
            batchPrefixEnd sched s₀ h.choose.1 := batchPrefixEnd_mono sched s₀ hgt
        omega
    apply Sigma.ext hr_eq
    refine (Fin.heq_ext_iff
      (congrArg (fun r : Fin K ↦ scheduleBatch sched.N₀ sched.a₃ (s₀ + r.1)) hr_eq)).mpr ?_
    have hbe : batchPrefixEnd sched s₀ h.choose.1 = batchPrefixEnd sched s₀ p.1.1 :=
      congrArg (batchPrefixEnd sched s₀ ∘ Fin.val) hr_eq
    dsimp only
    omega
  right_inv t := by
    dsimp only
    ext
    dsimp only
    exact Nat.add_sub_cancel' (exists_lex_interval sched s₀ K t.1 t.2).choose_spec.1

private lemma lex_step_cases (sched : TrSsqpSchedule) (s₀ K t : ℕ)
    (ht0 : t < batchPrefixEnd sched s₀ K) (ht1 : t + 1 < batchPrefixEnd sched s₀ K) :
    let q0 := (lexIndexEquiv sched s₀ K).symm ⟨t, ht0⟩
    let q1 := (lexIndexEquiv sched s₀ K).symm ⟨t + 1, ht1⟩
    (q0.2.1 + 1 < scheduleBatch sched.N₀ sched.a₃ (s₀ + q0.1.1) →
      q1.1 = q0.1 ∧ q1.2.1 = q0.2.1 + 1) ∧
    (¬ q0.2.1 + 1 < scheduleBatch sched.N₀ sched.a₃ (s₀ + q0.1.1) →
      q0.1.1 + 1 ≤ q1.1.1) := by
  intro q0 q1
  have hlex_val (p) : ((lexIndexEquiv sched s₀ K) p).1 =
      batchPrefixEnd sched s₀ p.1.1 + p.2.1 := rfl
  have hval0 : batchPrefixEnd sched s₀ q0.1.1 + q0.2.1 = t := by
    rw [← hlex_val q0]
    exact congrArg Fin.val ((lexIndexEquiv sched s₀ K).apply_symm_apply ⟨t, ht0⟩)
  have hval1 : batchPrefixEnd sched s₀ q1.1.1 + q1.2.1 = t + 1 := by
    rw [← hlex_val q1]
    exact congrArg Fin.val ((lexIndexEquiv sched s₀ K).apply_symm_apply ⟨t + 1, ht1⟩)
  have hq0_bnd : q0.2.1 < scheduleBatch sched.N₀ sched.a₃ (s₀ + q0.1.1) := q0.2.2
  have hq1_bnd : q1.2.1 < scheduleBatch sched.N₀ sched.a₃ (s₀ + q1.1.1) := q1.2.2
  constructor
  · intro hlast
    have hr_lt : q1.1.1 ≤ q0.1.1 := by
      by_contra hgt
      have hge : batchPrefixEnd sched s₀ (q0.1.1 + 1) ≤ batchPrefixEnd sched s₀ q1.1.1 :=
        batchPrefixEnd_mono sched s₀ (not_le.mp hgt)
      rw [batchPrefixEnd_succ] at hge
      omega
    have hr_ge : q0.1.1 ≤ q1.1.1 := by
      by_contra hlt
      have hle : batchPrefixEnd sched s₀ (q1.1.1 + 1) ≤ batchPrefixEnd sched s₀ q0.1.1 :=
        batchPrefixEnd_mono sched s₀ (not_le.mp hlt)
      rw [batchPrefixEnd_succ] at hle
      omega
    have hr_eq : q1.1 = q0.1 := Fin.ext (le_antisymm hr_lt hr_ge)
    have hbe : batchPrefixEnd sched s₀ q1.1.1 = batchPrefixEnd sched s₀ q0.1.1 :=
      congrArg (batchPrefixEnd sched s₀ ∘ Fin.val) hr_eq
    exact ⟨hr_eq, by omega⟩
  · intro hnot
    by_contra hle
    have hlt : q1.1.1 ≤ q0.1.1 := Nat.lt_succ_iff.mp (not_le.mp hle)
    rcases eq_or_lt_of_le hlt with heq | hstrict
    · have hbe : batchPrefixEnd sched s₀ q1.1.1 = batchPrefixEnd sched s₀ q0.1.1 :=
        congrArg (batchPrefixEnd sched s₀) heq
      have hb1 : scheduleBatch sched.N₀ sched.a₃ (s₀ + q1.1.1) =
          scheduleBatch sched.N₀ sched.a₃ (s₀ + q0.1.1) :=
        congrArg (fun x ↦ scheduleBatch sched.N₀ sched.a₃ (s₀ + x)) heq
      omega
    · have hbe : batchPrefixEnd sched s₀ (q1.1.1 + 1) ≤ batchPrefixEnd sched s₀ q0.1.1 :=
        batchPrefixEnd_mono sched s₀ hstrict
      rw [batchPrefixEnd_succ] at hbe
      omega

private lemma comap_ξ_congr {Ξ : Type*} [MeasurableSpace Ξ] {sched : TrSsqpSchedule}
    {Ω : Type*}
    {ξ : (k : ℕ) → Fin (scheduleBatch sched.N₀ sched.a₃ k) → Ω → Ξ}
    {s₀ r₁ r₂ : ℕ} (hr : r₁ = r₂)
    (j₁ : Fin (scheduleBatch sched.N₀ sched.a₃ (s₀ + r₁)))
    (j₂ : Fin (scheduleBatch sched.N₀ sched.a₃ (s₀ + r₂))) (hj : j₁.1 = j₂.1) :
    MeasurableSpace.comap (ξ (s₀ + r₁) j₁) inferInstance =
      MeasurableSpace.comap (ξ (s₀ + r₂) j₂) inferInstance := by
  subst hr
  have hj' : j₁ = j₂ := Fin.ext hj
  subst hj'
  rfl

@[irreducible]
private noncomputable def lexSeq {d m : ℕ} {Ξ : Type*} [MeasurableSpace Ξ]
    {prob : EqualityConstrainedStochOpt d m Ξ} {sched : TrSsqpSchedule}
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} {ℱ : Filtration ℕ mΩ}
    (traj : TrSsqpTrajectory prob sched Ω μ ℱ) (s₀ K t : ℕ) : MeasurableSpace Ω :=
  if ht : t < batchPrefixEnd sched s₀ K then
    let q := (lexIndexEquiv sched s₀ K).symm ⟨t, ht⟩
    ℱ (s₀ + q.1.1) ⊔
      ⨆ (j : Fin (scheduleBatch sched.N₀ sched.a₃ (s₀ + q.1.1))) (_ : j.1 < q.2.1),
        MeasurableSpace.comap (traj.ξ (s₀ + q.1.1) j) inferInstance
  else
    ℱ (s₀ + K)

private lemma lexSeq_of_lt {d m : ℕ} {Ξ : Type*} [MeasurableSpace Ξ]
    {prob : EqualityConstrainedStochOpt d m Ξ} {sched : TrSsqpSchedule}
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} {ℱ : Filtration ℕ mΩ}
    (traj : TrSsqpTrajectory prob sched Ω μ ℱ) {s₀ K t : ℕ}
    (ht : t < batchPrefixEnd sched s₀ K) :
    lexSeq traj s₀ K t =
      let q := (lexIndexEquiv sched s₀ K).symm ⟨t, ht⟩
      ℱ (s₀ + q.1.1) ⊔
        ⨆ (j : Fin (scheduleBatch sched.N₀ sched.a₃ (s₀ + q.1.1))) (_ : j.1 < q.2.1),
          MeasurableSpace.comap (traj.ξ (s₀ + q.1.1) j) inferInstance := by
  unfold lexSeq
  simp only [ht, ↓reduceDIte]

private lemma lexSeq_of_not_lt {d m : ℕ} {Ξ : Type*} [MeasurableSpace Ξ]
    {prob : EqualityConstrainedStochOpt d m Ξ} {sched : TrSsqpSchedule}
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} {ℱ : Filtration ℕ mΩ}
    (traj : TrSsqpTrajectory prob sched Ω μ ℱ) {s₀ K t : ℕ}
    (ht : ¬ t < batchPrefixEnd sched s₀ K) :
    lexSeq traj s₀ K t = ℱ (s₀ + K) := by
  unfold lexSeq
  simp only [ht, ↓reduceDIte]

private lemma lexSeq_mono {d m : ℕ} {Ξ : Type*} [MeasurableSpace Ξ]
    {prob : EqualityConstrainedStochOpt d m Ξ} {sched : TrSsqpSchedule}
    {Ω : Type*} {mΩ : MeasurableSpace Ω} [StandardBorelSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℕ mΩ}
    (traj : TrSsqpTrajectory prob sched Ω μ ℱ)
    {probLaw : Measure Ξ} {p σ₀ : ℝ}
    (hora : IsHeavyTailedOracle traj probLaw p σ₀)
    (s₀ K : ℕ) : Monotone (lexSeq traj s₀ K) := by
  refine monotone_nat_of_le_succ fun t ↦ ?_
  by_cases ht1 : t + 1 < batchPrefixEnd sched s₀ K
  · have ht0 : t < batchPrefixEnd sched s₀ K := Nat.lt_of_succ_lt ht1
    rw [lexSeq_of_lt traj ht0, lexSeq_of_lt traj ht1]
    have hcases := lex_step_cases sched s₀ K t ht0 ht1
    generalize hq0_eq : (lexIndexEquiv sched s₀ K).symm ⟨t, ht0⟩ = q0 at hcases ⊢
    generalize hq1_eq : (lexIndexEquiv sched s₀ K).symm ⟨t + 1, ht1⟩ = q1 at hcases ⊢
    dsimp only at hcases ⊢
    by_cases hlast : q0.2.1 + 1 < scheduleBatch sched.N₀ sched.a₃ (s₀ + q0.1.1)
    · obtain ⟨hr_eq, hq1_val⟩ := hcases.1 hlast
      have hF : ℱ (s₀ + q0.1.1) ≤ ℱ (s₀ + q1.1.1) := by
        rw [congrArg Fin.val hr_eq]
      refine sup_le (hF.trans le_sup_left) ?_
      refine iSup_le fun j ↦ iSup_le fun hj ↦ ?_
      let j' : Fin (scheduleBatch sched.N₀ sched.a₃ (s₀ + q1.1.1)) :=
        ⟨j.1, (congrArg Fin.val hr_eq).symm ▸ j.2⟩
      have hj' : j'.1 < q1.2.1 := hq1_val ▸ Nat.lt_succ_of_lt hj
      have hcongr := comap_ξ_congr (sched := sched) (ξ := traj.ξ)
        (congrArg Fin.val hr_eq.symm) j j' rfl
      rw [hcongr]
      refine le_trans ?_ le_sup_right
      exact le_iSup₂_of_le j' hj' le_rfl
    · have hq1_r := hcases.2 hlast
      have hF0 : ℱ (s₀ + q0.1.1) ≤ ℱ (s₀ + q1.1.1) := ℱ.mono (by omega)
      have hξ0 : ∀ j : Fin (scheduleBatch sched.N₀ sched.a₃ (s₀ + q0.1.1)),
          MeasurableSpace.comap (traj.ξ (s₀ + q0.1.1) j) inferInstance ≤ ℱ (s₀ + q1.1.1) := by
        intro j
        have hm1 : Measurable[ℱ (s₀ + q0.1.1 + 1)] (traj.ξ (s₀ + q0.1.1) j) :=
          hora.measurable_xi (s₀ + q0.1.1) j
        exact (measurable_iff_comap_le.mp hm1).trans (ℱ.mono (by omega))
      exact sup_le (hF0.trans le_sup_left) (iSup_le fun j ↦ iSup_le fun _ ↦
        (hξ0 j).trans le_sup_left)
  · by_cases ht0 : t < batchPrefixEnd sched s₀ K
    · rw [lexSeq_of_lt traj ht0, lexSeq_of_not_lt traj ht1]
      generalize hq0_eq : (lexIndexEquiv sched s₀ K).symm ⟨t, ht0⟩ = q0
      dsimp only
      have hF0 : ℱ (s₀ + q0.1.1) ≤ ℱ (s₀ + K) := ℱ.mono (by omega)
      have hξ0 : ∀ j : Fin (scheduleBatch sched.N₀ sched.a₃ (s₀ + q0.1.1)),
          MeasurableSpace.comap (traj.ξ (s₀ + q0.1.1) j) inferInstance ≤ ℱ (s₀ + K) := by
        intro j
        have hm1 : Measurable[ℱ (s₀ + q0.1.1 + 1)] (traj.ξ (s₀ + q0.1.1) j) :=
          hora.measurable_xi (s₀ + q0.1.1) j
        exact (measurable_iff_comap_le.mp hm1).trans (ℱ.mono (by omega))
      exact sup_le hF0 (iSup_le fun j ↦ iSup_le fun _ ↦ hξ0 j)
    · rw [lexSeq_of_not_lt traj ht0, lexSeq_of_not_lt traj ht1]

private noncomputable def lexFiltration {d m : ℕ} {Ξ : Type*} [MeasurableSpace Ξ]
    {prob : EqualityConstrainedStochOpt d m Ξ} {sched : TrSsqpSchedule}
    {Ω : Type*} {mΩ : MeasurableSpace Ω} [StandardBorelSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℕ mΩ}
    (traj : TrSsqpTrajectory prob sched Ω μ ℱ)
    {probLaw : Measure Ξ} {p σ₀ : ℝ}
    (hora : IsHeavyTailedOracle traj probLaw p σ₀)
    (s₀ K : ℕ) : Filtration ℕ mΩ where
  seq := lexSeq traj s₀ K
  mono' := lexSeq_mono traj hora s₀ K
  le' t := by
    by_cases ht : t < batchPrefixEnd sched s₀ K
    · rw [lexSeq_of_lt traj ht]
      set q := (lexIndexEquiv sched s₀ K).symm ⟨t, ht⟩
      refine sup_le (ℱ.le _) ?_
      refine iSup_le fun j ↦ iSup_le fun _ ↦ ?_
      exact (measurable_iff_comap_le.mp (hora.measurable_xi _ j)).trans (ℱ.le _)
    · rw [lexSeq_of_not_lt traj ht]
      exact ℱ.le _

private lemma lexFiltration_succ_ge_comap {d m : ℕ} {Ξ : Type*} [MeasurableSpace Ξ]
    {prob : EqualityConstrainedStochOpt d m Ξ} {sched : TrSsqpSchedule}
    {Ω : Type*} {mΩ : MeasurableSpace Ω} [StandardBorelSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℕ mΩ}
    (traj : TrSsqpTrajectory prob sched Ω μ ℱ)
    {probLaw : Measure Ξ} {p σ₀ : ℝ}
    (hora : IsHeavyTailedOracle traj probLaw p σ₀)
    {s₀ K t : ℕ} (ht : t < batchPrefixEnd sched s₀ K) :
    let q := (lexIndexEquiv sched s₀ K).symm ⟨t, ht⟩
    ℱ (s₀ + q.1.1) ⊔ MeasurableSpace.comap (traj.ξ (s₀ + q.1.1) q.2) inferInstance ≤
      lexFiltration traj hora s₀ K (t + 1) := by
  intro q
  change ℱ (s₀ + q.1.1) ⊔ MeasurableSpace.comap (traj.ξ (s₀ + q.1.1) q.2) inferInstance ≤
    lexSeq traj s₀ K (t + 1)
  by_cases ht1 : t + 1 < batchPrefixEnd sched s₀ K
  · rw [lexSeq_of_lt traj ht1]
    have hcases := lex_step_cases sched s₀ K t ht ht1
    change (q.2.1 + 1 < scheduleBatch sched.N₀ sched.a₃ (s₀ + q.1.1) →
        ((lexIndexEquiv sched s₀ K).symm ⟨t + 1, ht1⟩).1 = q.1 ∧
          ((lexIndexEquiv sched s₀ K).symm ⟨t + 1, ht1⟩).2.1 = q.2.1 + 1) ∧
      (¬ q.2.1 + 1 < scheduleBatch sched.N₀ sched.a₃ (s₀ + q.1.1) →
        q.1.1 + 1 ≤ ((lexIndexEquiv sched s₀ K).symm ⟨t + 1, ht1⟩).1.1) at hcases
    generalize hq1_eq : (lexIndexEquiv sched s₀ K).symm ⟨t + 1, ht1⟩ = q1 at hcases ⊢
    dsimp only
    by_cases hlast : q.2.1 + 1 < scheduleBatch sched.N₀ sched.a₃ (s₀ + q.1.1)
    · obtain ⟨hq1_eq', hq1_val⟩ := hcases.1 hlast
      have hF : ℱ (s₀ + q.1.1) ≤ ℱ (s₀ + q1.1.1) := by
        rw [congrArg Fin.val hq1_eq']
      have hξ : MeasurableSpace.comap (traj.ξ (s₀ + q.1.1) q.2) inferInstance ≤
          ⨆ (j : Fin (scheduleBatch sched.N₀ sched.a₃ (s₀ + q1.1.1))) (_ : j.1 < q1.2.1),
            MeasurableSpace.comap (traj.ξ (s₀ + q1.1.1) j) inferInstance := by
        let q2' : Fin (scheduleBatch sched.N₀ sched.a₃ (s₀ + q1.1.1)) :=
          ⟨q.2.1, (congrArg Fin.val hq1_eq').symm ▸ q.2.2⟩
        have hlt2 : q2'.1 < q1.2.1 := hq1_val ▸ Nat.lt_succ_self _
        have hcongr := comap_ξ_congr (sched := sched) (ξ := traj.ξ)
          (congrArg Fin.val hq1_eq'.symm) q.2 q2' rfl
        rw [hcongr]
        exact le_iSup₂_of_le q2' hlt2 le_rfl
      exact sup_le (hF.trans le_sup_left) (hξ.trans le_sup_right)
    · have hq1_r := hcases.2 hlast
      have hF : ℱ (s₀ + q.1.1) ≤ ℱ (s₀ + q1.1.1) := ℱ.mono (by omega)
      have hξ : MeasurableSpace.comap (traj.ξ (s₀ + q.1.1) q.2) inferInstance ≤
          ℱ (s₀ + q1.1.1) :=
        (measurable_iff_comap_le.mp (hora.measurable_xi (s₀ + q.1.1) q.2)).trans
          (ℱ.mono (by omega))
      exact sup_le (hF.trans le_sup_left) (hξ.trans le_sup_left)
  · rw [lexSeq_of_not_lt traj ht1]
    have hF : ℱ (s₀ + q.1.1) ≤ ℱ (s₀ + K) := ℱ.mono (by omega)
    have hξ : MeasurableSpace.comap (traj.ξ (s₀ + q.1.1) q.2) inferInstance ≤ ℱ (s₀ + K) :=
      (measurable_iff_comap_le.mp (hora.measurable_xi (s₀ + q.1.1) q.2)).trans
        (ℱ.mono (by omega))
    exact sup_le hF hξ

private lemma condExp_drop_batch_prefix {d m : ℕ} {Ξ : Type*} [MeasurableSpace Ξ]
    {prob : EqualityConstrainedStochOpt d m Ξ} {sched : TrSsqpSchedule}
    {Ω : Type*} {mΩ : MeasurableSpace Ω} [StandardBorelSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℕ mΩ}
    (traj : TrSsqpTrajectory prob sched Ω μ ℱ)
    {S : Set (EuclideanSpace ℝ (Fin d))} {fInf : ℝ} {L_grad_f L_G : ℝ≥0}
    {κ_B κ_c κ_grad_f κ₁_G κ₂_G : ℝ}
    (hreg : IsRegularity traj S fInf L_grad_f L_G κ_B κ_c κ_grad_f κ₁_G κ₂_G)
    {probLaw : Measure Ξ} {p σ₀ : ℝ}
    (hora : IsHeavyTailedOracle traj probLaw p σ₀)
    (s : ℕ) (i : Fin (scheduleBatch sched.N₀ sched.a₃ s)) :
    μ[fun ω ↦ prob.gradF (traj.x s ω) (traj.ξ s i ω) - gradient prob.f (traj.x s ω) |
        (⨆ (j : Fin (scheduleBatch sched.N₀ sched.a₃ s)) (_ : j.1 < i.1),
          MeasurableSpace.comap (traj.ξ s j) inferInstance) ⊔ ℱ s] =ᵐ[μ] 0 := by
  have hmF :
      (⨆ j ∈ {j : Fin (scheduleBatch sched.N₀ sched.a₃ s) | j.1 < i.1},
        MeasurableSpace.comap (traj.ξ s j) inferInstance) ≤ mΩ :=
    iSup_le fun j ↦ iSup_le fun _ ↦
      (measurable_iff_comap_le.mp (hora.measurable_xi s j)).trans (ℱ.le _)
  have hmH_eq :
      (⨆ j ∈ ({i} : Set (Fin (scheduleBatch sched.N₀ sched.a₃ s))),
        MeasurableSpace.comap (traj.ξ s j) inferInstance) =
      MeasurableSpace.comap (traj.ξ s i) inferInstance := by
    simp
  have hmH : MeasurableSpace.comap (traj.ξ s i) inferInstance ≤ mΩ :=
    (measurable_iff_comap_le.mp (hora.measurable_xi s i)).trans (ℱ.le _)
  have hdisj : Disjoint {j : Fin (scheduleBatch sched.N₀ sched.a₃ s) | j.1 < i.1} {i} := by
    rw [Set.disjoint_singleton_right]
    simp
  have hCI_set :
      CondIndep (ℱ s)
        (⨆ j ∈ {j : Fin (scheduleBatch sched.N₀ sched.a₃ s) | j.1 < i.1},
          MeasurableSpace.comap (traj.ξ s j) inferInstance)
        (MeasurableSpace.comap (traj.ξ s i) inferInstance) (ℱ.le s) μ := by
    rw [← hmH_eq]
    exact condIndep_iSup_of_disjoint
      (fun j ↦ (measurable_iff_comap_le.mp (hora.measurable_xi s j)).trans (ℱ.le _))
      (hora.condIndep_xi s) hdisj
  have hY_sm := stronglyMeasurable_stochGrad_diff traj hreg hora s i
  have hY_int := integrable_stochGrad_diff traj hreg hora s i
  have hdrop := condExp_eq_of_condIndep_of_stronglyMeasurable_sup
    (⨆ j ∈ {j : Fin (scheduleBatch sched.N₀ sched.a₃ s) | j.1 < i.1},
      MeasurableSpace.comap (traj.ξ s j) inferInstance)
    (ℱ s) (MeasurableSpace.comap (traj.ξ s i) inferInstance)
    hmF (ℱ.le s) hmH hCI_set hY_sm hY_int
  have hFs_zero :
      μ[fun ω ↦ prob.gradF (traj.x s ω) (traj.ξ s i ω) - gradient prob.f (traj.x s ω) | ℱ s]
        =ᵐ[μ] 0 := by
    have h1 := hora.condExp_gradF s i
    have h2 : μ[fun ω ↦ gradient prob.f (traj.x s ω) | ℱ s] =
        fun ω ↦ gradient prob.f (traj.x s ω) :=
      condExp_of_stronglyMeasurable (ℱ.le s)
        (stronglyMeasurable_gradient_comp_x traj hreg s)
        (integrable_gradient_comp_x traj hreg s)
    have hsub := condExp_sub (hora.integrable_gradF s i)
      (integrable_gradient_comp_x traj hreg s) (ℱ s)
    filter_upwards [hsub, h1] with ω hsubω h1ω
    have hsubω' :
        μ[fun ω' ↦ prob.gradF (traj.x s ω') (traj.ξ s i ω') -
            gradient prob.f (traj.x s ω') | ℱ s] ω =
          μ[fun ω' ↦ prob.gradF (traj.x s ω') (traj.ξ s i ω') | ℱ s] ω -
            μ[fun ω' ↦ gradient prob.f (traj.x s ω') | ℱ s] ω := hsubω
    rw [hsubω', h1ω, h2, sub_self, Pi.zero_apply]
  exact hdrop.trans hFs_zero

/-- Lexicographic intra-batch martingale-difference `L¹`–`L^p` bound (`p ∈ (1, 2]`):
for any nonnegative weights `w : ℕ → ℝ`,
`E[‖∑_{r < K} w r • (g_{s₀ + r} - ∇f(x_{s₀ + r}))‖] ≤`
`2 * √2 * σ₀ * (∑_{r < K} w r ^ p / N_{s₀ + r} ^ (p - 1)) ^ (1 / p)`. -/
theorem intraBatch_martingale_bound {d m : ℕ} {Ξ : Type*} [MeasurableSpace Ξ]
    {prob : EqualityConstrainedStochOpt d m Ξ} {sched : TrSsqpSchedule}
    {Ω : Type*} {mΩ : MeasurableSpace Ω} [StandardBorelSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℕ mΩ}
    (traj : TrSsqpTrajectory prob sched Ω μ ℱ)
    {S : Set (EuclideanSpace ℝ (Fin d))} {fInf : ℝ} {L_grad_f L_G : ℝ≥0}
    {κ_B κ_c κ_grad_f κ₁_G κ₂_G : ℝ}
    (hreg : IsRegularity traj S fInf L_grad_f L_G κ_B κ_c κ_grad_f κ₁_G κ₂_G)
    {probLaw : Measure Ξ} {p σ₀ : ℝ}
    (hora : IsHeavyTailedOracle traj probLaw p σ₀)
    (s₀ K : ℕ) (w : ℕ → ℝ) (hw : ∀ r < K, 0 ≤ w r) :
    ∫ ω, ‖∑ r ∈ Finset.range K,
        w r • (traj.miniBatchGrad (s₀ + r) ω - gradient prob.f (traj.x (s₀ + r) ω))‖ ∂μ ≤
      2 * Real.sqrt 2 * σ₀ *
        (∑ r ∈ Finset.range K,
          w r ^ p / (scheduleBatch sched.N₀ sched.a₃ (s₀ + r) : ℝ) ^ (p - 1)) ^ (1 / p) := by
  have hp1 : 1 < p := hora.one_lt_p
  have hp2 : p ≤ 2 := hora.p_le_two
  have hσ0 : 0 ≤ σ₀ := hora.sigma_nonneg
  have hp0 : 0 < p := zero_lt_one.trans hp1
  let e : ℕ → Ω → EuclideanSpace ℝ (Fin d) := fun t ω ↦
    if ht : t < batchPrefixEnd sched s₀ K then
      let q := (lexIndexEquiv sched s₀ K).symm ⟨t, ht⟩
      (w q.1.1 / (scheduleBatch sched.N₀ sched.a₃ (s₀ + q.1.1) : ℝ)) •
        (prob.gradF (traj.x (s₀ + q.1.1) ω) (traj.ξ (s₀ + q.1.1) q.2 ω) -
          gradient prob.f (traj.x (s₀ + q.1.1) ω))
    else 0
  let 𝒢 := lexFiltration traj hora s₀ K
  let M : ℕ := batchPrefixEnd sched s₀ K
  have he_eq : ∀ {t : ℕ} (ht : t < M), e t = fun ω ↦
      let q := (lexIndexEquiv sched s₀ K).symm ⟨t, ht⟩
      (w q.1.1 / (scheduleBatch sched.N₀ sched.a₃ (s₀ + q.1.1) : ℝ)) •
        (prob.gradF (traj.x (s₀ + q.1.1) ω) (traj.ξ (s₀ + q.1.1) q.2 ω) -
          gradient prob.f (traj.x (s₀ + q.1.1) ω)) := fun {t} ht ↦
    funext fun ω ↦ by
      have ht' : t < batchPrefixEnd sched s₀ K := ht
      simp only [e, ht', ↓reduceDIte]
  have he_meas : ∀ t < M, StronglyMeasurable[𝒢 (t + 1)] (e t) := fun t ht ↦ by
    rw [he_eq ht]
    set q := (lexIndexEquiv sched s₀ K).symm ⟨t, ht⟩
    let c : ℝ := w q.1.1 / (scheduleBatch sched.N₀ sched.a₃ (s₀ + q.1.1) : ℝ)
    have hsm0 := stronglyMeasurable_stochGrad_diff traj hreg hora (s₀ + q.1.1) q.2
    have hsm1 : StronglyMeasurable[𝒢 (t + 1)]
        (fun ω ↦ prob.gradF (traj.x (s₀ + q.1.1) ω) (traj.ξ (s₀ + q.1.1) q.2 ω) -
          gradient prob.f (traj.x (s₀ + q.1.1) ω)) :=
      hsm0.mono (lexFiltration_succ_ge_comap traj hora ht)
    exact hsm1.const_smul c
  have he_int : ∀ t < M, Integrable (e t) μ := fun t ht ↦ by
    rw [he_eq ht]
    set q := (lexIndexEquiv sched s₀ K).symm ⟨t, ht⟩
    exact ((w q.1.1 / (scheduleBatch sched.N₀ sched.a₃ (s₀ + q.1.1) : ℝ)) •
      ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d))).integrable_comp
        (integrable_stochGrad_diff traj hreg hora (s₀ + q.1.1) q.2)
  have he_cond : ∀ t < M, μ[e t | 𝒢 t] =ᵐ[μ] 0 := fun t ht ↦ by
    rw [he_eq ht]
    set q := (lexIndexEquiv sched s₀ K).symm ⟨t, ht⟩
    let s := s₀ + q.1.1
    let i := q.2
    let c : ℝ := w q.1.1 / (scheduleBatch sched.N₀ sched.a₃ s : ℝ)
    have h𝒢_eq : 𝒢 t =
        (⨆ (j : Fin (scheduleBatch sched.N₀ sched.a₃ s)) (_ : j.1 < i.1),
          MeasurableSpace.comap (traj.ξ s j) inferInstance) ⊔ ℱ s := by
      change lexSeq traj s₀ K t = _
      rw [lexSeq_of_lt traj ht]
      exact sup_comm _ _
    let Y : Ω → EuclideanSpace ℝ (Fin d) := fun ω ↦
      prob.gradF (traj.x s ω) (traj.ξ s i ω) - gradient prob.f (traj.x s ω)
    have hdrop := condExp_drop_batch_prefix traj hreg hora s i
    rw [← h𝒢_eq] at hdrop
    have he_fun : (fun ω ↦
        (w q.1.1 / (scheduleBatch sched.N₀ sched.a₃ (s₀ + q.1.1) : ℝ)) •
          (prob.gradF (traj.x (s₀ + q.1.1) ω) (traj.ξ (s₀ + q.1.1) q.2 ω) -
            gradient prob.f (traj.x (s₀ + q.1.1) ω))) = c • Y := rfl
    rw [he_fun]
    have hsmul := condExp_smul c Y (𝒢 t) (μ := μ)
    filter_upwards [hsmul, hdrop] with ω hsω hdω
    rw [hsω, Pi.smul_apply, hdω, Pi.zero_apply, smul_zero]
  have hmds := integral_norm_sum_range_rpow_le_of_condExp_eq_zero he_meas he_int he_cond
    hp1.le hp2
  have hsum_eq : ∀ ω,
      ∑ t ∈ Finset.range M, e t ω =
        ∑ r ∈ Finset.range K,
          w r • (traj.miniBatchGrad (s₀ + r) ω - gradient prob.f (traj.x (s₀ + r) ω)) := by
    intro ω
    calc ∑ t ∈ Finset.range M, e t ω
        = ∑ t : Fin M, e t.1 ω := (Fin.sum_univ_eq_sum_range _ M).symm
      _ = ∑ q : (Σ r : Fin K, Fin (scheduleBatch sched.N₀ sched.a₃ (s₀ + r.1))),
            (w q.1.1 / (scheduleBatch sched.N₀ sched.a₃ (s₀ + q.1.1) : ℝ)) •
              (prob.gradF (traj.x (s₀ + q.1.1) ω) (traj.ξ (s₀ + q.1.1) q.2 ω) -
                gradient prob.f (traj.x (s₀ + q.1.1) ω)) := by
          refine Fintype.sum_equiv (lexIndexEquiv sched s₀ K).symm _ _ fun t ↦ ?_
          exact congrFun (he_eq t.2) ω
      _ = ∑ r : Fin K, ∑ i : Fin (scheduleBatch sched.N₀ sched.a₃ (s₀ + r.1)),
            (w r.1 / (scheduleBatch sched.N₀ sched.a₃ (s₀ + r.1) : ℝ)) •
              (prob.gradF (traj.x (s₀ + r.1) ω) (traj.ξ (s₀ + r.1) i ω) -
                gradient prob.f (traj.x (s₀ + r.1) ω)) := by
          rw [Fintype.sum_sigma]
      _ = ∑ r : Fin K,
            w r.1 • (traj.miniBatchGrad (s₀ + r.1) ω - gradient prob.f (traj.x (s₀ + r.1) ω)) := by
          refine Finset.sum_congr rfl fun r _ ↦ ?_
          have hN_pos : (0 : ℝ) < (scheduleBatch sched.N₀ sched.a₃ (s₀ + r.1) : ℝ) :=
            Nat.cast_pos.mpr (scheduleBatch_pos sched.hN₀_ge sched.ha₃_nonneg (s₀ + r.1))
          have hcard :
              ∑ _i : Fin (scheduleBatch sched.N₀ sched.a₃ (s₀ + r.1)),
                  gradient prob.f (traj.x (s₀ + r.1) ω) =
                (scheduleBatch sched.N₀ sched.a₃ (s₀ + r.1) : ℝ) •
                  gradient prob.f (traj.x (s₀ + r.1) ω) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, Nat.cast_smul_eq_nsmul]
          have hcancel :
              w r.1 • (traj.miniBatchGrad (s₀ + r.1) ω -
                  gradient prob.f (traj.x (s₀ + r.1) ω)) =
                (w r.1 / (scheduleBatch sched.N₀ sched.a₃ (s₀ + r.1) : ℝ)) •
                  ∑ i : Fin (scheduleBatch sched.N₀ sched.a₃ (s₀ + r.1)),
                    (prob.gradF (traj.x (s₀ + r.1) ω) (traj.ξ (s₀ + r.1) i ω) -
                      gradient prob.f (traj.x (s₀ + r.1) ω)) := by
            rw [traj.miniBatchGrad_def, Finset.sum_sub_distrib, hcard, smul_sub, smul_smul,
              smul_sub, smul_smul, div_mul_cancel₀ _ hN_pos.ne', div_eq_mul_inv]
          rw [hcancel, Finset.smul_sum]
      _ = ∑ r ∈ Finset.range K,
            w r • (traj.miniBatchGrad (s₀ + r) ω - gradient prob.f (traj.x (s₀ + r) ω)) :=
          Fin.sum_univ_eq_sum_range
            (fun r ↦ w r • (traj.miniBatchGrad (s₀ + r) ω - gradient prob.f (traj.x (s₀ + r) ω))) K
  let Z : Ω → ℝ := fun ω ↦ ∑ t ∈ Finset.range M, ‖e t ω‖ ^ p
  have hZ_eq : ∀ ω, Z ω = ∑ q : (Σ r : Fin K, Fin (scheduleBatch sched.N₀ sched.a₃ (s₀ + r.1))),
      (w q.1.1 / (scheduleBatch sched.N₀ sched.a₃ (s₀ + q.1.1) : ℝ)) ^ p *
        ‖prob.gradF (traj.x (s₀ + q.1.1) ω) (traj.ξ (s₀ + q.1.1) q.2 ω) -
          gradient prob.f (traj.x (s₀ + q.1.1) ω)‖ ^ p := fun ω ↦ by
    dsimp only [Z]
    rw [← Fin.sum_univ_eq_sum_range]
    refine Fintype.sum_equiv (lexIndexEquiv sched s₀ K).symm _ _ fun t ↦ ?_
    rw [congrFun (he_eq t.2) ω, norm_smul]
    set q := (lexIndexEquiv sched s₀ K).symm t
    have hcoeff_nn : 0 ≤ w q.1.1 / (scheduleBatch sched.N₀ sched.a₃ (s₀ + q.1.1) : ℝ) :=
      div_nonneg (hw q.1.1 q.1.2) (Nat.cast_nonneg _)
    rw [Real.norm_of_nonneg hcoeff_nn, Real.mul_rpow hcoeff_nn (norm_nonneg _)]
  have hZ_nn : ∀ ω, 0 ≤ Z ω := fun ω ↦
    Finset.sum_nonneg fun t _ ↦ Real.rpow_nonneg (norm_nonneg _) p
  have hZ_int : Integrable Z μ := by
    have hsum_int : Integrable (fun ω ↦
        ∑ q : (Σ r : Fin K, Fin (scheduleBatch sched.N₀ sched.a₃ (s₀ + r.1))),
          (w q.1.1 / (scheduleBatch sched.N₀ sched.a₃ (s₀ + q.1.1) : ℝ)) ^ p *
            ‖prob.gradF (traj.x (s₀ + q.1.1) ω) (traj.ξ (s₀ + q.1.1) q.2 ω) -
              gradient prob.f (traj.x (s₀ + q.1.1) ω)‖ ^ p) μ := by
      refine integrable_finsetSum Finset.univ fun q _ ↦ ?_
      exact (hora.integrable_gradF_sub_rpow (s₀ + q.1.1) q.2).const_mul _
    exact hsum_int.congr (ae_of_all μ fun ω ↦ (hZ_eq ω).symm)
  have hZp_int : Integrable (fun ω ↦ Z ω ^ (1 / p)) μ := by
    have hmeas : AEStronglyMeasurable (fun ω ↦ Z ω ^ (1 / p)) μ :=
      (Continuous.rpow_const continuous_id
        (fun _ ↦ Or.inr (by positivity))).comp_aestronglyMeasurable
        hZ_int.aestronglyMeasurable
    refine (integrable_const (1 : ℝ) |>.add hZ_int).mono' hmeas (ae_of_all μ fun ω ↦ ?_)
    have h1p0 : 0 ≤ 1 / p := by positivity
    have h1p1 : 1 / p ≤ 1 := div_le_one_of_le₀ hp1.le hp0.le
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (hZ_nn ω) _)]
    change Z ω ^ (1 / p) ≤ 1 + Z ω
    by_cases hle : Z ω ≤ 1
    · exact (Real.rpow_le_one (hZ_nn ω) hle h1p0).trans (by linarith [hZ_nn ω])
    · have hgt : 1 ≤ Z ω := (not_le.mp hle).le
      exact (Real.rpow_le_rpow_of_exponent_le hgt h1p1).trans (by rw [Real.rpow_one]; linarith)
  have hjensen : ∫ ω, Z ω ^ (1 / p) ∂μ ≤ (∫ ω, Z ω ∂μ) ^ (1 / p) := by
    have hconc : ConcaveOn ℝ (Set.Ici 0) (fun t : ℝ ↦ t ^ (1 / p)) :=
      Real.concaveOn_rpow (by positivity) (div_le_one_of_le₀ hp1.le hp0.le)
    have hcont : ContinuousOn (fun t : ℝ ↦ t ^ (1 / p)) (Set.Ici 0) :=
      (Continuous.rpow_const continuous_id (fun _ ↦ Or.inr (by positivity))).continuousOn
    exact hconc.le_map_integral hcont isClosed_Ici (ae_of_all μ hZ_nn) hZ_int hZp_int
  have hZ_exp : ∫ ω, Z ω ∂μ ≤
      σ₀ ^ p * ∑ r ∈ Finset.range K,
        w r ^ p / (scheduleBatch sched.N₀ sched.a₃ (s₀ + r) : ℝ) ^ (p - 1) := by
    have hterm_exp : ∀ (r : Fin K) (i : Fin (scheduleBatch sched.N₀ sched.a₃ (s₀ + r.1))),
        ∫ ω, ‖prob.gradF (traj.x (s₀ + r.1) ω) (traj.ξ (s₀ + r.1) i ω) -
            gradient prob.f (traj.x (s₀ + r.1) ω)‖ ^ p ∂μ ≤ σ₀ ^ p := fun r i ↦ by
      let s := s₀ + r.1
      have hae := hora.condExp_rpow_le s i
      calc ∫ ω, ‖prob.gradF (traj.x s ω) (traj.ξ s i ω) -
              gradient prob.f (traj.x s ω)‖ ^ p ∂μ
          = ∫ ω, μ[fun ω' ↦ ‖prob.gradF (traj.x s ω') (traj.ξ s i ω') -
              gradient prob.f (traj.x s ω')‖ ^ p | ℱ s] ω ∂μ :=
            (integral_condExp (ℱ.le s)).symm
        _ ≤ ∫ _ω : Ω, σ₀ ^ p ∂μ := integral_mono_ae integrable_condExp (integrable_const _) hae
        _ = σ₀ ^ p := by simp
    have heq_int :
        ∫ ω, Z ω ∂μ =
          ∑ q : (Σ r : Fin K, Fin (scheduleBatch sched.N₀ sched.a₃ (s₀ + r.1))),
            (w q.1.1 / (scheduleBatch sched.N₀ sched.a₃ (s₀ + q.1.1) : ℝ)) ^ p *
              ∫ ω, ‖prob.gradF (traj.x (s₀ + q.1.1) ω) (traj.ξ (s₀ + q.1.1) q.2 ω) -
                gradient prob.f (traj.x (s₀ + q.1.1) ω)‖ ^ p ∂μ := by
      have hcongr := integral_congr_ae (ae_of_all μ hZ_eq)
      rw [hcongr, integral_finsetSum]
      · refine Finset.sum_congr rfl fun q _ ↦ integral_const_mul _ _
      · intro q _
        exact (hora.integrable_gradF_sub_rpow (s₀ + q.1.1) q.2).const_mul _
    rw [heq_int]
    calc ∑ q : (Σ r : Fin K, Fin (scheduleBatch sched.N₀ sched.a₃ (s₀ + r.1))),
          (w q.1.1 / (scheduleBatch sched.N₀ sched.a₃ (s₀ + q.1.1) : ℝ)) ^ p *
            ∫ ω, ‖prob.gradF (traj.x (s₀ + q.1.1) ω) (traj.ξ (s₀ + q.1.1) q.2 ω) -
              gradient prob.f (traj.x (s₀ + q.1.1) ω)‖ ^ p ∂μ
        ≤ ∑ q : (Σ r : Fin K, Fin (scheduleBatch sched.N₀ sched.a₃ (s₀ + r.1))),
            (w q.1.1 / (scheduleBatch sched.N₀ sched.a₃ (s₀ + q.1.1) : ℝ)) ^ p * σ₀ ^ p := by
          refine Finset.sum_le_sum fun q _ ↦ mul_le_mul_of_nonneg_left (hterm_exp q.1 q.2) ?_
          exact Real.rpow_nonneg (div_nonneg (hw q.1.1 q.1.2) (Nat.cast_nonneg _)) p
      _ = σ₀ ^ p * ∑ r : Fin K, ∑ _i : Fin (scheduleBatch sched.N₀ sched.a₃ (s₀ + r.1)),
            (w r.1 / (scheduleBatch sched.N₀ sched.a₃ (s₀ + r.1) : ℝ)) ^ p := by
          rw [Fintype.sum_sigma, Finset.mul_sum]
          refine Finset.sum_congr rfl fun r _ ↦ ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
      _ = σ₀ ^ p * ∑ r ∈ Finset.range K,
            w r ^ p / (scheduleBatch sched.N₀ sched.a₃ (s₀ + r) : ℝ) ^ (p - 1) := by
          congr 1
          rw [← Fin.sum_univ_eq_sum_range]
          refine Finset.sum_congr rfl fun r _ ↦ ?_
          have hN_pos : (0 : ℝ) < (scheduleBatch sched.N₀ sched.a₃ (s₀ + r.1) : ℝ) :=
            Nat.cast_pos.mpr (scheduleBatch_pos sched.hN₀_ge sched.ha₃_nonneg (s₀ + r.1))
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
            Real.div_rpow (hw r.1 r.2) hN_pos.le, Real.rpow_sub hN_pos, Real.rpow_one]
          field_simp [hN_pos.ne', (Real.rpow_pos_of_pos hN_pos p).ne']
  have hrhs_pow :
      (∫ ω, Z ω ∂μ) ^ (1 / p) ≤
        σ₀ * (∑ r ∈ Finset.range K,
          w r ^ p / (scheduleBatch sched.N₀ sched.a₃ (s₀ + r) : ℝ) ^ (p - 1)) ^ (1 / p) := by
    have hsum_nn : 0 ≤ ∑ r ∈ Finset.range K,
        w r ^ p / (scheduleBatch sched.N₀ sched.a₃ (s₀ + r) : ℝ) ^ (p - 1) :=
      Finset.sum_nonneg fun r hr ↦ div_nonneg (Real.rpow_nonneg (hw r (Finset.mem_range.mp hr)) p)
        (Real.rpow_nonneg (Nat.cast_nonneg _) _)
    have h1 := Real.rpow_le_rpow (integral_nonneg hZ_nn) hZ_exp (one_div_nonneg.mpr hp0.le)
    rw [Real.mul_rpow (Real.rpow_nonneg hσ0 p) hsum_nn, ← Real.rpow_mul hσ0,
      mul_one_div_cancel hp0.ne', Real.rpow_one] at h1
    exact h1
  calc ∫ ω, ‖∑ r ∈ Finset.range K,
          w r • (traj.miniBatchGrad (s₀ + r) ω - gradient prob.f (traj.x (s₀ + r) ω))‖ ∂μ
      = ∫ ω, ‖∑ t ∈ Finset.range M, e t ω‖ ∂μ := by
        simp_rw [← hsum_eq]
    _ ≤ 2 * Real.sqrt 2 * ∫ ω, Z ω ^ (1 / p) ∂μ := hmds
    _ ≤ 2 * Real.sqrt 2 * (∫ ω, Z ω ∂μ) ^ (1 / p) :=
        mul_le_mul_of_nonneg_left hjensen (by positivity)
    _ ≤ 2 * Real.sqrt 2 * (σ₀ * (∑ r ∈ Finset.range K,
          w r ^ p / (scheduleBatch sched.N₀ sched.a₃ (s₀ + r) : ℝ) ^ (p - 1)) ^ (1 / p)) :=
        mul_le_mul_of_nonneg_left hrhs_pow (by positivity)
    _ = 2 * Real.sqrt 2 * σ₀ * (∑ r ∈ Finset.range K,
          w r ^ p / (scheduleBatch sched.N₀ sched.a₃ (s₀ + r) : ℝ) ^ (p - 1)) ^ (1 / p) := by
        ring

end IntraBatchMartingaleBound

end Papers.arxiv_2609_30732
