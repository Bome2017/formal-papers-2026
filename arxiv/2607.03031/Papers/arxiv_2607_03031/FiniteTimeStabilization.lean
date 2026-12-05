module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shengquan Xiang, Yu Xiao, Can Zhang,
   "Quantitative rapid boundary stabilization via modal decomposition and its application to the
   Allen-Cahn equation", arXiv:2607.03031, https://arxiv.org/abs/2607.03031. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_03031.Defs
public import Papers.arxiv_2607_03031.PeriodicCutoffFlow

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Papers.arxiv_2607_03031.CutoffStabilization
import Papers.arxiv_2607_03031.WellPosednessL2
import Papers.arxiv_2607_03031.WellPosednessL2Existence

/-!
# Finite-Time Stabilization via Periodic Cut-Off Feedback (Corollary 1.4)

This module completes Appendix C (Step 3 Substeps 2 and 3) and proves Corollary 1.4
(`\label{f-t-s}`, finite-time stabilization of the 1D boundary-controlled Allen–Cahn equation)
under standard Lean axioms:

1. **Period-shift invariance (`periodicClosedLoopFlow_add_nat_mul`)**: for any `n : ℕ`,
   `Υ(t + n T, s + n T; ya₀) = Υ(t, s; ya₀)` for the `T`-periodic closed-loop flow `Υ`.
2. **Tail and prefix uniform smallness (`\eqref{1to269}`, `\eqref{1to2610}`,
   `\eqref{uniform-small-on-one-period}`)**: Lemma A.4
   (`norm_le_eight_mul_of_allenCahnMildSol_boundedControl`) controls `[T_hat, T]`, while finite
   induction over `[T_n, T_{n+1}] ∩ [0, T_hat]` via Proposition C.1 controls `[0, T_hat]`,
   yielding uniform smallness on one period `[0, T]`.
3. **Corollary 1.4 (`exists_finite_time_stabilization`,
   `periodicClosedLoopFlow_finite_time_stabilization`)**: global well-posedness of
   `U := periodicCutoffFeedback D' T` and `Υ := periodicClosedLoopFlow D' T`, finite-time null
   controllability `Υ(s + 2 T, s; ya₀) = 0` for `‖ya₀‖ ≤ ϱ` and all `s ≥ 0`, and uniform
   Lyapunov stability for all `t ≥ t' ≥ 0`.

## Source correspondence

Corresponds to `quantitative-rapid-stabilization-s.tex`:
- Section 1.2: `periodicClosedLoopFlow_finite_time_stabilization`,
  `exists_finite_time_stabilization`.
- Appendix C (Step 3 Substeps 2 & 3, `\eqref{1to269}`, `\eqref{1to2610}`,
  `\eqref{uniform-small-on-one-period}`): `exists_tail_small_of_periodicCutoff`,
  `exists_prefix_small_of_periodicCutoff`, `exists_uniform_small_on_one_period`.

## Formalization Notes

None.
-/

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal NNReal InnerProductSpace Topology

public section

noncomputable section

namespace Papers.arxiv_2607_03031

/-! ### Section 1: Period-Shift Invariance and Substep 2 (`\eqref{1to269}`, `\eqref{1to2610}`) -/

/-- `ℕ`-period invariance `Υ(t + n T, s + n T; ya₀) = Υ(t, s; ya₀)` of `periodicClosedLoopFlow`. -/
theorem periodicClosedLoopFlow_add_nat_mul {D' T : ℝ} (hD' : 1 ≤ D') (hT₀ : 0 < T)
    (hT₁ : T < 1) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (n : ℕ) (ya₀ : StateSpaceH) :
    periodicClosedLoopFlow D' T (s + (n : ℝ) * T) ya₀ (t + (n : ℝ) * T) =
      periodicClosedLoopFlow D' T s ya₀ t := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ, add_mul, one_mul, ← add_assoc, ← add_assoc]
    rw [periodicClosedLoopFlow_periodic_shift hD' hT₀ hT₁ (by positivity) (by linarith) ya₀, ih]

private lemma exists_dyadicTimeNode_ge_finite {T τ : ℝ} (hT : 0 < T) (hτ : τ < T) :
    ∃ n : ℕ, τ ≤ dyadicTimeNode T (n + 1) := by
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt (show 0 < (T - τ) / T by positivity)
  have hpow (m : ℕ) : (m : ℝ) + 1 ≤ (2 : ℝ) ^ (m + 1) := Nat.rec (by norm_num)
    (fun k ih ↦ by rw [Nat.cast_succ, pow_succ]; nlinarith [Nat.cast_nonneg (α := ℝ) k]) m
  have hhalf : (1 / 2 : ℝ) ^ (n + 1) ≤ 1 / ((n : ℝ) + 1) := by
    rw [one_div, inv_pow, one_div]; exact inv_anti₀ (by positivity) (hpow n)
  exact ⟨n, by rw [dyadicTimeNode_def]; linarith [(lt_div_iff₀ hT).mp (hhalf.trans_lt hn)]⟩

private lemma cutoffModalFeedback_lipschitz_finite {L_chi ρ : ℝ} (hLchi_nn : 0 ≤ L_chi)
    (hρ : 0 < ρ)
    (hLchi : ∀ {r : ℝ}, 0 < r → ∀ u₁ u₂ : ℝ, |cutoffOp r u₁ - cutoffOp r u₂| ≤ L_chi * |u₁ - u₂|)
    (lam : ℝ) (z₁ z₂ : StateSpaceH) :
    |cutoffOp ρ (modalFeedbackLaw lam z₁) - cutoffOp ρ (modalFeedbackLaw lam z₂)| ≤
      (L_chi * ‖modalFeedbackLaw lam‖) * ‖z₁ - z₂‖ :=
  (hLchi hρ _ _).trans <| by
    rw [← Real.norm_eq_abs, ← map_sub, mul_assoc]
    exact mul_le_mul_of_nonneg_left ((modalFeedbackLaw lam).le_opNorm _) hLchi_nn

/-- Tail uniform smallness `\eqref{1to269}` on `[T_hat, T]`: for any `ε > 0`, there exists
`T_hat ∈ (0, T)` such that starting from any `t' ∈ [T_hat, T]` with `‖ya₀‖ ≤ ε / 8`, the
closed-loop flow satisfies `‖Υ(t, t'; ya₀)‖ ≤ ε` for all `t ∈ [t', T]`. -/
theorem exists_tail_small_of_periodicCutoff {D' T : ℝ} (hD' : 1 ≤ D') (hT₀ : 0 < T) (hT₁ : T < 1)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ T_hat ∈ Ioo 0 T, ∀ {t' : ℝ}, t' ∈ Icc T_hat T → ∀ {ya₀ : StateSpaceH},
      ‖ya₀‖ ≤ ε / 8 → ∀ {t : ℝ}, t ∈ Icc t' T →
        ‖periodicClosedLoopFlow D' T t' ya₀ t‖ ≤ ε := by
  obtain ⟨T₂, hT₂, hbd⟩ :=
    norm_le_eight_mul_of_allenCahnMildSol_boundedControl (L := 1) zero_le_one (by positivity :
      0 < ε / 8)
  let T_hat : ℝ := max (T / 2) (T - T₂)
  have hThat_pos : 0 < T_hat := (half_pos hT₀).trans_le (le_max_left _ _)
  have hThat_lt : T_hat < T := max_lt (half_lt_self hT₀) (by linarith)
  refine ⟨T_hat, ⟨hThat_pos, hThat_lt⟩, fun {t'} ht' {ya₀} hya₀ {t} ht ↦ ?_⟩
  have ht'_nn : 0 ≤ t' := hThat_pos.le.trans ht'.1
  have hT_le : T ≤ t' + T₂ := by linarith [ht'.1, le_max_right (T / 2) (T - T₂)]
  have hsol := (isAllenCahnMildSolFrom_def _ _ _ _).mp
    (periodicClosedLoopFlow_isSol hD' hT₀ hT₁ ht'_nn ya₀) T ht'.2
  have hu_bdd : ∀ᵐ τ ∂volume.restrict (Ioo t' T),
      |periodicCutoffFeedback D' T τ (periodicClosedLoopFlow D' T t' ya₀ τ)| ≤ 1 :=
    Eventually.of_forall fun τ ↦ abs_periodicCutoffFeedback_le_one hD' hT₀ hT₁ τ _
  simpa only [show 8 * (ε / 8) = ε by ring] using
    hbd ht'.2 hT_le hya₀ hu_bdd hsol t ht

private lemma exists_prefix_small_of_periodicCutoff {D' T : ℝ} (hD' : 1 ≤ D')
    (hpropC1 : ∀ {lam : ℝ}, 2 * Real.pi ^ 2 < lam →
      let ρ := Real.exp (-D' * lam ^ (2 / 3 : ℝ))
      ρ ≤ 1 / 2 ∧ ‖modalFeedbackLaw lam‖ ≤ ρ⁻¹ ∧
      (∀ ya : StateSpaceH,
        |cutoffOp ρ (modalFeedbackLaw lam ya)| ≤ min 1 (Real.sqrt (2 * ‖ya‖))) ∧
      ∀ (s : ℝ) (ya₀ : StateSpaceH), ‖ya₀‖ < ρ ^ 3 →
        let F := fun ya : StateSpaceH ↦ cutoffOp ρ (modalFeedbackLaw lam ya)
        ∃ ya : ℝ → StateSpaceH,
          IsAllenCahnMildSolFrom s ya₀ (fun t ↦ F (ya t)) ya ∧
          (∀ ya' : ℝ → StateSpaceH,
            IsAllenCahnMildSolFrom s ya₀ (fun t ↦ F (ya' t)) ya' → Set.EqOn ya' ya (Ici s)) ∧
          ∀ t ≥ s, |F (ya t)| + ‖ya t‖ ≤
            Real.exp (D' * lam ^ (2 / 3 : ℝ)) * Real.exp (-lam * (t - s)) * ‖ya₀‖)
    (hT₀ : 0 < T) (hT₁ : T < 1) {T_hat ε : ℝ} (hThat : T_hat ∈ Ioo 0 T) (hε : 0 < ε) :
    ∃ ς : ℝ, 0 < ς ∧ ς < ε / 8 ∧
      ∀ {t' : ℝ}, t' ∈ Icc 0 T_hat → ∀ {ya₀ : StateSpaceH}, ‖ya₀‖ ≤ ς →
        ∀ {t : ℝ}, t ∈ Icc t' T_hat →
          ‖periodicClosedLoopFlow D' T t' ya₀ t‖ ≤ ε / 8 := by
  have hD_pos : 0 < D' := zero_lt_one.trans_le hD'
  obtain ⟨N, hN_ge⟩ := exists_dyadicTimeNode_ge_finite hT₀ hThat.2
  obtain ⟨L_chi, hLchi_nn, hLchi⟩ := exists_cutoffOp_lipschitz
  let lam : ℕ → ℝ := fun k ↦ periodicFeedbackRate D' T k
  let M : ℕ → ℝ := fun k ↦ Real.exp (D' * lam k ^ (2 / 3 : ℝ))
  let ρ : ℕ → ℝ := fun k ↦ Real.exp (-D' * lam k ^ (2 / 3 : ℝ))
  have hM_ge_one (k : ℕ) : 1 ≤ M k := by
    have hlam_pos : 0 < lam k :=
      (by positivity : (0 : ℝ) < 2 * Real.pi ^ 2).trans
        (two_pi_sq_lt_periodicFeedbackRate hD' hT₀ hT₁ k)
    exact Real.one_le_exp (by positivity)
  have hρ_pos (k : ℕ) : 0 < ρ k := Real.exp_pos _
  have hρ_le_one (k : ℕ) : ρ k ≤ 1 := by
    exact (hpropC1 (two_pi_sq_lt_periodicFeedbackRate hD' hT₀ hT₁ k)).1.trans (by norm_num)
  let P_prod : ℝ := ∏ n ∈ Finset.range (N + 1), M n
  let rho_prod : ℝ := ∏ n ∈ Finset.range (N + 1), ρ n ^ 3
  have hprod_ge_one (m : ℕ) : 1 ≤ ∏ n ∈ Finset.range m, M n := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.prod_range_succ]
      exact one_le_mul_of_one_le_of_one_le ih (hM_ge_one m)
  have hP_ge_one : 1 ≤ P_prod := hprod_ge_one (N + 1)
  have hP_pos : 0 < P_prod := zero_lt_one.trans_le hP_ge_one
  have hrho_pos : 0 < rho_prod := Finset.prod_pos fun n _ ↦ pow_pos (hρ_pos n) 3
  have hprod_rho_le_one (s : Finset ℕ) : ∏ n ∈ s, ρ n ^ 3 ≤ 1 := by
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.prod_insert ha]
      exact (mul_le_of_le_one_right (pow_nonneg (hρ_pos a).le 3) ih).trans
        (pow_le_one₀ (hρ_pos a).le (hρ_le_one a))
  have hrho_le (k : ℕ) (hk : k < N + 1) : rho_prod ≤ ρ k ^ 3 := by
    have hk_mem : k ∈ Finset.range (N + 1) := Finset.mem_range.mpr hk
    calc rho_prod = ρ k ^ 3 * ∏ n ∈ (Finset.range (N + 1)).erase k, ρ n ^ 3 :=
          (Finset.mul_prod_erase (Finset.range (N + 1)) (fun n ↦ ρ n ^ 3) hk_mem).symm
      _ ≤ ρ k ^ 3 * 1 := mul_le_mul_of_nonneg_left
          (hprod_rho_le_one _) (pow_nonneg (hρ_pos k).le 3)
      _ = ρ k ^ 3 := mul_one _
  let ς : ℝ := min (ε / 16) (min (ε / (16 * P_prod)) (rho_prod / (2 * P_prod)))
  have hς_pos : 0 < ς := lt_min (by positivity) (lt_min (by positivity) (by positivity))
  have hς_lt_eps : ς < ε / 8 := (min_le_left _ _).trans_lt (by linarith)
  have hP_mul_ς_eps : P_prod * ς ≤ ε / 16 :=
    (mul_le_mul_of_nonneg_left ((min_le_right _ _).trans (min_le_left _ _)) hP_pos.le).trans_eq
      (by field_simp [hP_pos.ne'])
  have hP_mul_ς_ρ (k : ℕ) (hk : k ≤ N) : P_prod * ς < ρ k ^ 3 := by
    have h1 : P_prod * ς ≤ rho_prod / 2 :=
      (mul_le_mul_of_nonneg_left ((min_le_right _ _).trans (min_le_right _ _)) hP_pos.le).trans_eq
        (by field_simp [hP_pos.ne'])
    exact h1.trans_lt ((half_lt_self hrho_pos).trans_le (hrho_le k (Nat.lt_succ_of_le hk)))
  let node : ℕ → ℝ := fun k ↦ min (dyadicTimeNode T k) T_hat
  have hnode_zero : node 0 = 0 := by
    dsimp only [node]; rw [dyadicTimeNode_zero]; exact min_eq_left hThat.1.le
  have hnode_top : node (N + 1) = T_hat := min_eq_right hN_ge
  have hnode_mono : Monotone node :=
    fun _ _ hmn ↦ min_le_min (dyadicTimeNode_mono hT₀.le hmn) le_rfl
  have hnode_le_That (k : ℕ) : node k ≤ T_hat := min_le_right _ _
  have hprod_mono : Monotone (fun m ↦ ∏ i ∈ Finset.range m, M i) :=
    monotone_nat_of_le_succ fun k ↦ by
      rw [Finset.prod_range_succ]
      exact le_mul_of_one_le_right
        (Finset.prod_nonneg fun _ _ ↦ (Real.exp_pos _).le) (hM_ge_one k)
  have hprod_le (m : ℕ) (hm : m ≤ N + 1) : ∏ i ∈ Finset.range m, M i ≤ P_prod := hprod_mono hm
  have hind : ∀ m : ℕ, m ≤ N + 1 →
      ∀ {t' : ℝ}, t' ∈ Icc 0 T_hat → ∀ {ya₀ : StateSpaceH}, ‖ya₀‖ ≤ ς →
        ∀ {t : ℝ}, t ∈ Icc t' (max t' (node m)) →
          ‖periodicClosedLoopFlow D' T t' ya₀ t‖ ≤ (∏ i ∈ Finset.range m, M i) * ‖ya₀‖ := by
    intro m hm
    induction m with
    | zero =>
      intro t' ht' ya₀ _ t ht
      have hmax0 : max t' (node 0) = t' := by rw [hnode_zero, max_eq_left ht'.1]
      rw [hmax0] at ht
      obtain rfl := le_antisymm ht.2 ht.1
      rw [periodicClosedLoopFlow_init hD' hT₀ hT₁ ht'.1 ya₀, Finset.prod_range_zero, one_mul]
    | succ m ih =>
      have hm_le_N : m ≤ N := Nat.le_of_lt_succ hm
      intro t' ht' ya₀ hya₀ t ht
      rcases le_or_gt t (max t' (node m)) with hle | hgt
      · have hih := ih (Nat.le_succ_of_le hm_le_N) ht' hya₀ ⟨ht.1, hle⟩
        have hmul_le : (∏ i ∈ Finset.range m, M i) * ‖ya₀‖ ≤
            (∏ i ∈ Finset.range (m + 1), M i) * ‖ya₀‖ := by
          rw [Finset.prod_range_succ, mul_assoc, mul_comm (M m) ‖ya₀‖, ← mul_assoc]
          exact le_mul_of_one_le_right (mul_nonneg
            (Finset.prod_nonneg fun i _ ↦ (zero_lt_one.trans_le (hM_ge_one i)).le)
            (norm_nonneg _)) (hM_ge_one m)
        exact hih.trans hmul_le
      · let r : ℝ := max t' (node m)
        have ht'_lt_next : t' < node (m + 1) := by
          by_contra hnot
          have h1 : node m ≤ t' := (hnode_mono (Nat.le_succ m)).trans (not_lt.mp hnot)
          have hmax1 : max t' (node m) = t' := max_eq_left h1
          have hmax2 : max t' (node (m + 1)) = t' := max_eq_left (not_lt.mp hnot)
          linarith [hgt, ht.2]
        have hmax_next : max t' (node (m + 1)) = node (m + 1) := max_eq_right ht'_lt_next.le
        rw [hmax_next] at ht
        have hr_ge_t' : t' ≤ r := le_max_left _ _
        have hr_nn : 0 ≤ r := ht'.1.trans hr_ge_t'
        have hr_lt_t : r < t := hgt
        have ht_le_next : t ≤ node (m + 1) := ht.2
        have hnext_lt_T : node (m + 1) < T := (hnode_le_That (m + 1)).trans_lt hThat.2
        have hr_lt_next : r < node (m + 1) := hr_lt_t.trans_le ht_le_next
        have hnode_m_eq : node m = dyadicTimeNode T m := by
          have hlt_That : node m < T_hat :=
            (le_max_right t' (node m)).trans_lt (hr_lt_next.trans_le (hnode_le_That (m + 1)))
          exact min_eq_left (lt_of_not_ge fun hge ↦ by
            simp only [node, min_eq_right hge, lt_self_iff_false] at hlt_That).le
        have hya_r_bd : ‖periodicClosedLoopFlow D' T t' ya₀ r‖ ≤
            (∏ i ∈ Finset.range m, M i) * ‖ya₀‖ :=
          ih (Nat.le_succ_of_le hm_le_N) ht' hya₀ ⟨hr_ge_t', le_rfl⟩
        have hya_r_ρ : ‖periodicClosedLoopFlow D' T t' ya₀ r‖ < ρ m ^ 3 := by
          have h1 : (∏ i ∈ Finset.range m, M i) * ‖ya₀‖ ≤ P_prod * ς :=
            mul_le_mul (hprod_le m (Nat.le_succ_of_le hm_le_N)) hya₀ (norm_nonneg _) hP_pos.le
          exact (hya_r_bd.trans h1).trans_lt (hP_mul_ς_ρ m hm_le_N)
        let ya_r := periodicClosedLoopFlow D' T t' ya₀ r
        obtain ⟨_, _, _, hstep_ex⟩ := hpropC1 (two_pi_sq_lt_periodicFeedbackRate hD' hT₀ hT₁ m)
        obtain ⟨ya_step, hstep_sol, _, hstep_decay⟩ := hstep_ex r ya_r hya_r_ρ
        let F : StateSpaceH → ℝ := fun z ↦ cutoffOp (ρ m) (modalFeedbackLaw (lam m) z)
        let ya_flow := periodicClosedLoopFlow D' T r ya_r
        have hflow_on : IsAllenCahnMildSolOn r (node (m + 1)) ya_r (fun τ ↦ F (ya_flow τ))
            ya_flow := by
          refine (isAllenCahnMildSolOn_congr_control hr_lt_next.le
            ((ae_restrict_mem measurableSet_Ioo).mono fun τ hτ ↦ ?_)).mp
            ((isAllenCahnMildSolFrom_def _ _ _ _).mp
              (periodicClosedLoopFlow_isSol hD' hT₀ hT₁ hr_nn ya_r) (node (m + 1))
              hr_lt_next.le)
          have hτ_ioc : τ ∈ Ioc (dyadicTimeNode T m) (dyadicTimeNode T (m + 1)) :=
            ⟨(hnode_m_eq.symm.trans_le (le_max_right t' (node m))).trans_lt hτ.1,
              hτ.2.le.trans (min_le_left _ _)⟩
          exact periodicCutoffFeedback_eq_of_Ioc hD_pos hT₀ m hτ_ioc (ya_flow τ)
        have heq_t : ya_flow t = ya_step t :=
          eqOn_allenCahnMildSolOn_lipschitzFeedback hr_lt_next.le (by positivity) F
            (cutoffModalFeedback_lipschitz_finite hLchi_nn (hρ_pos m) hLchi (lam m)) hflow_on
            ((isAllenCahnMildSolFrom_def _ _ _ _).mp hstep_sol (node (m + 1)) hr_lt_next.le)
            ⟨hr_lt_t.le, ht_le_next⟩
        have hcocycle : periodicClosedLoopFlow D' T t' ya₀ t = ya_flow t :=
          (periodicClosedLoopFlow_cocycle hD' hT₀ hT₁ ht'.1 hr_ge_t' hr_lt_t.le ya₀).symm
        have hexp_le : Real.exp (-lam m * (t - r)) ≤ 1 := by
          have hlam_pos : 0 < lam m :=
            (by positivity : (0 : ℝ) < 2 * Real.pi ^ 2).trans
              (two_pi_sq_lt_periodicFeedbackRate hD' hT₀ hT₁ m)
          exact Real.exp_le_one_iff.mpr (by nlinarith [hr_lt_t.le])
        have hstep_t : ‖ya_step t‖ ≤ M m * ‖ya_r‖ := by
          have hd := (le_add_of_nonneg_left (abs_nonneg _)).trans (hstep_decay t hr_lt_t.le)
          exact hd.trans (mul_le_mul_of_nonneg_right
            (mul_le_of_le_one_right (Real.exp_pos _).le hexp_le) (norm_nonneg _))
        rw [hcocycle, heq_t]
        refine hstep_t.trans ?_
        rw [Finset.prod_range_succ, mul_comm (∏ i ∈ Finset.range m, M i) (M m), mul_assoc]
        exact mul_le_mul_of_nonneg_left hya_r_bd (Real.exp_pos _).le
  refine ⟨ς, hς_pos, hς_lt_eps, fun {t'} ht' {ya₀} hya₀ {t} ht ↦ ?_⟩
  have ht_max : t ∈ Icc t' (max t' (node (N + 1))) := by
    rw [hnode_top, max_eq_right ht'.2]; exact ht
  have h1 := hind (N + 1) le_rfl ht' hya₀ ht_max
  have h2 : (∏ i ∈ Finset.range (N + 1), M i) * ‖ya₀‖ ≤ P_prod * ς :=
    mul_le_mul_of_nonneg_left hya₀ hP_pos.le
  exact (h1.trans h2).trans (hP_mul_ς_eps.trans (by linarith))

/-! ### Section 2: Uniform One-Period Bound (`\eqref{uniform-small-on-one-period}`) -/

private lemma exists_uniform_small_on_one_period {D' T : ℝ} (hD' : 1 ≤ D')
    (hpropC1 : ∀ {lam : ℝ}, 2 * Real.pi ^ 2 < lam →
      let ρ := Real.exp (-D' * lam ^ (2 / 3 : ℝ))
      ρ ≤ 1 / 2 ∧ ‖modalFeedbackLaw lam‖ ≤ ρ⁻¹ ∧
      (∀ ya : StateSpaceH,
        |cutoffOp ρ (modalFeedbackLaw lam ya)| ≤ min 1 (Real.sqrt (2 * ‖ya‖))) ∧
      ∀ (s : ℝ) (ya₀ : StateSpaceH), ‖ya₀‖ < ρ ^ 3 →
        let F := fun ya : StateSpaceH ↦ cutoffOp ρ (modalFeedbackLaw lam ya)
        ∃ ya : ℝ → StateSpaceH,
          IsAllenCahnMildSolFrom s ya₀ (fun t ↦ F (ya t)) ya ∧
          (∀ ya' : ℝ → StateSpaceH,
            IsAllenCahnMildSolFrom s ya₀ (fun t ↦ F (ya' t)) ya' → Set.EqOn ya' ya (Ici s)) ∧
          ∀ t ≥ s, |F (ya t)| + ‖ya t‖ ≤
            Real.exp (D' * lam ^ (2 / 3 : ℝ)) * Real.exp (-lam * (t - s)) * ‖ya₀‖)
    (hT₀ : 0 < T) (hT₁ : T < 1) {r : ℝ} (hr : 0 < r) :
    ∃ ς : ℝ, 0 < ς ∧ ς < r / 8 ∧
      ∀ {t' : ℝ}, t' ∈ Icc 0 T → ∀ {ya₀ : StateSpaceH}, ‖ya₀‖ ≤ ς →
        ∀ {t : ℝ}, t ∈ Icc t' T → ‖periodicClosedLoopFlow D' T t' ya₀ t‖ ≤ r := by
  obtain ⟨T_hat, hThat, htail⟩ := exists_tail_small_of_periodicCutoff hD' hT₀ hT₁ (ε := r) hr
  obtain ⟨ς, hς_pos, hς_lt, hpref⟩ :=
    exists_prefix_small_of_periodicCutoff hD' hpropC1 hT₀ hT₁ hThat hr
  refine ⟨ς, hς_pos, hς_lt, fun {t'} ht' {ya₀} hya₀ {t} ht ↦ ?_⟩
  rcases le_or_gt T_hat t' with hge | hlt
  · exact htail ⟨hge, ht'.2⟩ (hya₀.trans hς_lt.le) ht
  · rcases le_or_gt t T_hat with ht_le | ht_gt
    · exact (hpref ⟨ht'.1, hlt.le⟩ hya₀ ⟨ht.1, ht_le⟩).trans (by linarith)
    · have hcoc := periodicClosedLoopFlow_cocycle hD' hT₀ hT₁ ht'.1 hlt.le ht_gt.le ya₀
      have hmid := hpref ⟨ht'.1, hlt.le⟩ hya₀ ⟨hlt.le, le_rfl⟩
      rw [← hcoc]
      exact htail ⟨le_rfl, hThat.2.le⟩ hmid ⟨ht_gt.le, ht.2⟩

/-- **Corollary 1.4 (`\label{f-t-s}`, explicit periodic cut-off realization)**: there exists a
universal constant `D' ≥ 1` such that for every `T ∈ (0, 1)`, the `T`-periodic piecewise cut-off
feedback `U := periodicCutoffFeedback D' T` and closed-loop flow `Υ := periodicClosedLoopFlow D' T`
satisfy global well-posedness on `[s, +∞)`, finite-time null controllability `Υ(s + 2T, s; ya₀) = 0`
for `‖ya₀‖ ≤ ϱ`, and uniform Lyapunov stability on `[t', +∞)` for all `t' ≥ 0`. -/
theorem periodicClosedLoopFlow_finite_time_stabilization :
    ∃ D' : ℝ, 1 ≤ D' ∧ ∀ {T : ℝ}, 0 < T → T < 1 →
      let U := periodicCutoffFeedback D' T
      let Υ := periodicClosedLoopFlow D' T
      IsTPeriodicFeedback T U ∧
      (∀ s ≥ 0, ∀ (ya₀ : StateSpaceH),
        IsAllenCahnMildSolFrom s ya₀ (fun t ↦ U t (Υ s ya₀ t)) (Υ s ya₀) ∧
        ContinuousOn (Υ s ya₀) (Ici s) ∧
        (∀ ya' : ℝ → StateSpaceH,
          IsAllenCahnMildSolFrom s ya₀ (fun t ↦ U t (ya' t)) ya' →
          Set.EqOn ya' (Υ s ya₀) (Ici s))) ∧
      ∃ ϱ : ℝ, 0 < ϱ ∧
        (∀ {ya₀ : StateSpaceH}, ‖ya₀‖ ≤ ϱ → ∀ s ≥ 0,
          Υ s ya₀ (s + 2 * T) = 0 ∧ ∀ t ≥ s + 2 * T, Υ s ya₀ t = 0) ∧
        (∀ ε > 0, ∃ δ > 0, ∀ t' ≥ 0, ∀ {ya₀ : StateSpaceH},
          ‖ya₀‖ ≤ δ → ∀ t ≥ t', ‖Υ t' ya₀ t‖ ≤ ε) := by
  obtain ⟨D', hD', _, hpropC1, hpropC2⟩ := periodicClosedLoopFlow_propC1_and_propC2
  refine ⟨D', hD', fun {T} hT₀ hT₁ ↦ ?_⟩
  let U := periodicCutoffFeedback D' T
  let Υ := periodicClosedLoopFlow D' T
  let R : ℝ := Real.exp (-periodicControlRadiusConst D' / T ^ 2)
  have hR_pos : 0 < R := Real.exp_pos _
  obtain ⟨ϱ, hϱ_pos, _, hϱ_one⟩ :=
    exists_uniform_small_on_one_period hD' hpropC1 hT₀ hT₁ hR_pos
  have hfloor_mem (s : ℝ) (hs : 0 ≤ s) :
      let k : ℕ := Nat.floor (s / T)
      s - (k : ℝ) * T ∈ Icc 0 T := by
    intro k
    have hk_le : (k : ℝ) ≤ s / T := Nat.floor_le (div_nonneg hs hT₀.le)
    have hlt_k : s / T < (k : ℝ) + 1 := Nat.lt_floor_add_one (s / T)
    exact ⟨sub_nonneg.mpr ((le_div_iff₀ hT₀).mp hk_le), by
      linarith [(div_lt_iff₀ hT₀).mp hlt_k]⟩
  have hnull_one {t' : ℝ} (ht' : t' ∈ Icc 0 T) {ya₀ : StateSpaceH} (hya₀ : ‖ya₀‖ ≤ ϱ)
      {t : ℝ} (ht : 2 * T ≤ t) : Υ t' ya₀ t = 0 := by
    have h1 : ‖Υ t' ya₀ T‖ ≤ R := hϱ_one ht' hya₀ ⟨ht'.2, le_rfl⟩
    have hcoc := periodicClosedLoopFlow_cocycle (r := T) (t := t) hD' hT₀ hT₁ ht'.1 ht'.2
      (by linarith) ya₀
    have hshift := periodicClosedLoopFlow_periodic_shift hD' hT₀ hT₁ le_rfl
      (by linarith : 0 ≤ t - T) (Υ t' ya₀ T)
    rw [zero_add, sub_add_cancel] at hshift
    dsimp only [Υ]
    rw [← hcoc, hshift]
    exact (hpropC2 hT₀ hT₁ h1).2 (t - T) (by linarith)
  refine ⟨isTPeriodicFeedback_periodicCutoffFeedback D' T,
    fun s hs ya₀ ↦ ⟨periodicClosedLoopFlow_isSol hD' hT₀ hT₁ hs ya₀,
      periodicClosedLoopFlow_continuousOn hD' hT₀ hT₁ hs ya₀,
      fun ya' hya' ↦ periodicClosedLoopFlow_unique hD' hT₀ hT₁ hs hya'⟩,
    ϱ, hϱ_pos, fun {ya₀} hya₀ s hs ↦ ?_, fun ε hε ↦ ?_⟩
  · have hnull_tail (t : ℝ) (ht : s + 2 * T ≤ t) : Υ s ya₀ t = 0 := by
      let k : ℕ := Nat.floor (s / T); let s₀ : ℝ := s - (k : ℝ) * T
      let t₀ : ℝ := t - (k : ℝ) * T
      have hs₀ := hfloor_mem s hs
      have hst₀ : s₀ ≤ t₀ := by dsimp only [s₀, t₀]; linarith
      have ht₀_2T : 2 * T ≤ t₀ := by dsimp only [t₀]; linarith [hs₀.1]
      dsimp only [Υ]
      rw [show s = s₀ + (k : ℝ) * T by dsimp only [s₀]; ring,
        show t = t₀ + (k : ℝ) * T by dsimp only [t₀]; ring,
        periodicClosedLoopFlow_add_nat_mul hD' hT₀ hT₁ hs₀.1 hst₀ k ya₀]
      exact hnull_one hs₀ hya₀ ht₀_2T
    exact ⟨hnull_tail (s + 2 * T) le_rfl, hnull_tail⟩
  · obtain ⟨η, hη_pos, hη_lt, hη_one⟩ :=
      exists_uniform_small_on_one_period hD' hpropC1 hT₀ hT₁ hε
    obtain ⟨δ₀, hδ₀_pos, _, hδ₀_one⟩ :=
      exists_uniform_small_on_one_period hD' hpropC1 hT₀ hT₁ hη_pos
    let δ : ℝ := min ϱ δ₀
    have hstab_one {t' : ℝ} (ht' : t' ∈ Icc 0 T) {ya₀ : StateSpaceH} (hya₀ : ‖ya₀‖ ≤ δ)
        {t : ℝ} (ht : t' ≤ t) : ‖Υ t' ya₀ t‖ ≤ ε := by
      rcases le_or_gt t T with htT | hTt
      · exact (hδ₀_one ht' (hya₀.trans (min_le_right _ _)) ⟨ht, htT⟩).trans (by linarith)
      · rcases le_or_gt t (2 * T) with ht2T | h2Tt
        · have hcoc := periodicClosedLoopFlow_cocycle (r := T) (t := t) hD' hT₀ hT₁ ht'.1 ht'.2
            hTt.le ya₀
          have hshift := periodicClosedLoopFlow_periodic_shift hD' hT₀ hT₁ le_rfl
            (by linarith : 0 ≤ t - T) (Υ t' ya₀ T)
          rw [zero_add, sub_add_cancel] at hshift
          have hTbd : ‖Υ t' ya₀ T‖ ≤ η :=
            hδ₀_one ht' (hya₀.trans (min_le_right _ _)) ⟨ht'.2, le_rfl⟩
          dsimp only [Υ]
          rw [← hcoc, hshift]
          exact hη_one ⟨le_rfl, hT₀.le⟩ hTbd ⟨by linarith, by linarith⟩
        · rw [hnull_one ht' (hya₀.trans (min_le_left _ _)) h2Tt.le, norm_zero]
          exact hε.le
    refine ⟨δ, lt_min hϱ_pos hδ₀_pos, fun t' ht' {ya₀} hya₀ t ht ↦ ?_⟩
    let k : ℕ := Nat.floor (t' / T); let s₀ : ℝ := t' - (k : ℝ) * T
    let t₀ : ℝ := t - (k : ℝ) * T
    have hs₀ := hfloor_mem t' ht'
    have hst₀ : s₀ ≤ t₀ := by dsimp only [s₀, t₀]; linarith
    change ‖Υ t' ya₀ t‖ ≤ ε
    rw [show t' = s₀ + (k : ℝ) * T by dsimp only [s₀]; ring,
      show t = t₀ + (k : ℝ) * T by dsimp only [t₀]; ring]
    dsimp only [Υ]
    rw [periodicClosedLoopFlow_add_nat_mul hD' hT₀ hT₁ hs₀.1 hst₀ k ya₀]
    exact hstab_one hs₀ hya₀ hst₀

/-- **Corollary 1.4 (`\label{f-t-s}`, Finite-time stabilization)**:
for every `T ∈ (0, 1)`, there exist `ϱ > 0`, an explicit `T`-periodic feedback law
`U : ℝ → \mathcal{H} → ℝ`, and a closed-loop solution map `Υ : ℝ → \mathcal{H} → ℝ → \mathcal{H}`
satisfying (i) global well-posedness and uniqueness on `[s, +∞)` for every `s ≥ 0` and
`(y₀, a₀) ∈ \mathcal{H}`, (ii) finite-time null controllability `Υ(s + 2T, s; (y₀, a₀)) = 0` for
`‖(y₀, a₀)‖_{\mathcal{H}} ≤ ϱ` and all `s ≥ 0`, and (iii) uniform Lyapunov stability on
`[t', +∞)` uniformly in `t' ≥ 0`. -/
theorem exists_finite_time_stabilization {T : ℝ} (hT₀ : 0 < T) (hT₁ : T < 1) :
    ∃ (ϱ : ℝ) (U : ℝ → StateSpaceH → ℝ) (Υ : ℝ → StateSpaceH → ℝ → StateSpaceH),
      0 < ϱ ∧
      IsTPeriodicFeedback T U ∧
      (∀ s ≥ 0, ∀ (ya₀ : StateSpaceH),
        IsAllenCahnMildSolFrom s ya₀ (fun t ↦ U t (Υ s ya₀ t)) (Υ s ya₀) ∧
        ContinuousOn (Υ s ya₀) (Ici s) ∧
        (∀ ya' : ℝ → StateSpaceH,
          IsAllenCahnMildSolFrom s ya₀ (fun t ↦ U t (ya' t)) ya' →
          Set.EqOn ya' (Υ s ya₀) (Ici s))) ∧
      (∀ {ya₀ : StateSpaceH}, ‖ya₀‖ ≤ ϱ → ∀ s ≥ 0,
        Υ s ya₀ (s + 2 * T) = 0 ∧ ∀ t ≥ s + 2 * T, Υ s ya₀ t = 0) ∧
      (∀ ε > 0, ∃ δ > 0, ∀ t' ≥ 0, ∀ {ya₀ : StateSpaceH},
        ‖ya₀‖ ≤ δ → ∀ t ≥ t', ‖Υ t' ya₀ t‖ ≤ ε) := by
  obtain ⟨D', _, hmain⟩ := periodicClosedLoopFlow_finite_time_stabilization
  obtain ⟨hper, hwp, ϱ, hϱ, hnull, hstab⟩ := hmain hT₀ hT₁
  exact ⟨ϱ, periodicCutoffFeedback D' T, periodicClosedLoopFlow D' T, hϱ, hper, hwp, hnull, hstab⟩

end Papers.arxiv_2607_03031

end

end
