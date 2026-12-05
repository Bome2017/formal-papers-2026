module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Susanna F. de Rezende, David Engström,
   Yassine Ghannane, Duri Andrea Janett, Artur Riazanov, "Average-Case Hardness of
   Binary-Encoded Clique in Proof and Communication Complexity", arXiv:2605.10941,
   https://arxiv.org/abs/2605.10941. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_10941.RandComm
public import Papers.arxiv_2605_10941.ResLinBound
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Map
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Joint Non-Vacuity Witnesses for Headline Deterministic Lower Bounds

This module proves unconditional, non-degenerate joint-hypothesis satisfiability witnesses for the
main deterministic lower bounds of `Papers.arxiv_2605_10941` (Theorem 4.2, Theorem 5.2, and
Theorem 6.2), verifying that every hypothesis bundle is simultaneously inhabited on large
unsatisfiable block graphs where the resulting lower bounds are strictly nontrivial (`> 10`).

## Main results

* `Papers.arxiv_2605_10941.nonvacuity_cutting_planes_and_rand_comm`: joint witness for
  `theorem_dense_dag_bound` (Section 4) and `thm_CC_lowerbound` (Section 6).
* `Papers.arxiv_2605_10941.nonvacuity_reslin_bcn`: joint witness for
  `thm_reslin_bound_bcn_block` (Section 5).
-/

public section

noncomputable section

namespace Papers.arxiv_2605_10941

open scoped BigOperators
open Finset Filter Topology Cslib.Probability

/-! ### Unconditional Non-Degenerate Joint-Hypothesis Non-Vacuity Witnesses -/

section NonVacuityWitnesses

/-- Helper: if two events each have probability tending to `1` under a family of PMFs `μ n`, then
eventually their intersection is nonempty. -/
private theorem eventually_exists_mem_inter_of_tendsto_one {α : ℕ → Type*}
    (μ : ∀ n, PMF (α n)) (A B : ∀ n, Set (α n))
    (hA : Tendsto (fun n ↦ ((μ n).toOuterMeasure (A n)).toReal) atTop (nhds 1))
    (hB : Tendsto (fun n ↦ ((μ n).toOuterMeasure (B n)).toReal) atTop (nhds 1)) :
    ∀ᶠ n in atTop, ∃ x : α n, x ∈ A n ∧ x ∈ B n := by
  have hevA := hA.eventually (Ioi_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))
  have hevB := hB.eventually (Ioi_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))
  filter_upwards [hevA, hevB] with n hAn hBn
  by_contra hno
  push Not at hno
  have hdisj : Disjoint (A n) (B n) := Set.disjoint_left.2 hno
  have hsub : B n ⊆ (A n)ᶜ := hdisj.subset_compl_left
  have hle : ((μ n).toOuterMeasure (B n)).toReal ≤ ((μ n).toOuterMeasure (A n)ᶜ).toReal :=
    ENNReal.toReal_mono (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _)
      ((μ n).toOuterMeasure.mono hsub)
  have hadd := Cslib.Probability.PMF.toOuterMeasure_toReal_add_compl (μ n) (A n)
  linarith

/-- **Non-vacuity witness for Section 4 (`theorem_dense_dag_bound`) and Section 6
(`thm_CC_lowerbound`)**: there exist `h ≥ 2`, `k ≥ 2`, `s > 0`, and a graph `G` on `k` blocks of
size `2^(2h)` simultaneously satisfying `IsSymAlmostComplete G s`,
`¬ (bCliqueBlockCNF G).Satisfiable`, and non-trivial lower bounds (`10 < √(n^0.45 / s)` and
`10 < √(2^h / s)`). -/
theorem nonvacuity_cutting_planes_and_rand_comm :
    ∃ (k h : ℕ) (G : SimpleGraph (Fin k × (Fin (2 * h) → Bool))) (s : ℝ),
      2 ≤ k ∧ 2 ≤ h ∧ 0 < s ∧
      IsSymAlmostComplete G s ∧
      ¬ (bCliqueBlockCNF G).Satisfiable ∧
      10 < Real.sqrt ((2 ^ (2 * h) : ℝ) ^ (9 / 20 : ℝ) / s) ∧
      10 < Real.sqrt ((2 ^ h : ℝ) / s) := by
  let k : ℕ → ℕ := fun h ↦ 2 ^ (2 * h)
  let p : ℕ → unitInterval := fun h ↦
    ⟨1 - (2 ^ (2 * h) : ℝ) ^ (-(1 / 3 : ℝ)), by
      have hn1 : (1 : ℝ) ≤ (2 ^ (2 * h) : ℝ) := by exact_mod_cast Nat.one_le_two_pow
      have hle1 : (2 ^ (2 * h) : ℝ) ^ (-(1 / 3 : ℝ)) ≤ 1 := by
        rw [Real.rpow_neg (by positivity), inv_le_one₀ (Real.rpow_pos_of_pos (by positivity) _)]
        exact Real.one_le_rpow hn1 (by norm_num)
      have hpos : (0 : ℝ) < (2 ^ (2 * h) : ℝ) ^ (-(1 / 3 : ℝ)) :=
        Real.rpow_pos_of_pos (by positivity) _
      exact ⟨by linarith, by linarith⟩⟩
  let s : ℕ → ℝ := fun h ↦
    let n : ℝ := (2 ^ (2 * h) : ℝ)
    max (2 * (2 ^ h : ℝ) * (1 - (p h : ℝ))) (9 * Real.exp 2 * Real.log ((k h : ℝ) * n))
  have hA : Tendsto (fun h ↦
      ((erdosRenyiPMF (Fin (k h) × (Fin (2 * h) → Bool)) (p h)).toOuterMeasure
        {G | IsSymAlmostComplete (G ⊓ completeKPartite (k h) (2 * h)) (s h)}).toReal)
      atTop (nhds 1) := by
    have h1 := lemma_probability_concentrates k p
    refine h1.congr fun h ↦ ?_
    have hmap : kPartiteErdosRenyiPMF (k h) (2 * h) (p h) =
        (erdosRenyiPMF (Fin (k h) × (Fin (2 * h) → Bool)) (p h)).map
          (fun G ↦ G ⊓ completeKPartite (k h) (2 * h)) := by
      rw [kPartiteErdosRenyiPMF_eq_map, erdosRenyiPMF_eq_map, PMF.map_comp]; rfl
    dsimp only
    rw [hmap, PMF.toOuterMeasure_map_apply]; rfl
  have hB : Tendsto (fun h ↦
      ((erdosRenyiPMF (Fin (k h) × (Fin (2 * h) → Bool)) (p h)).toOuterMeasure
        {G | ¬ (bCliqueCNF G).Satisfiable}).toReal) atTop (nhds 1) := thm_CP_informal.1
  have hev_ex := eventually_exists_mem_inter_of_tendsto_one
    (fun h ↦ erdosRenyiPMF (Fin (k h) × (Fin (2 * h) → Bool)) (p h)) _ _ hA hB
  have ht_n : Tendsto (fun h : ℕ ↦ (2 ^ (2 * h) : ℝ)) atTop atTop := by
    have : (fun h : ℕ ↦ (2 ^ (2 * h) : ℝ)) = fun h ↦ (4 : ℝ) ^ h := by
      funext h; rw [pow_mul]; norm_num
    rw [this]; exact tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  have hlog_o :=
    (isLittleO_log_rpow_atTop (show (0 : ℝ) < 1 / 4 by norm_num)).tendsto_div_nhds_zero.comp ht_n
  have hev_log : ∀ᶠ h : ℕ in atTop,
      Real.log (2 ^ (2 * h) : ℝ) / (2 ^ (2 * h) : ℝ) ^ (1 / 4 : ℝ) ≤ 1 / (18 * Real.exp 2 * 200) :=
    hlog_o.eventually (Iic_mem_nhds (by positivity))
  have hev_pow : ∀ᶠ h : ℕ in atTop, (400 : ℝ) ≤ (2 ^ (2 * h) : ℝ) ^ (1 / 5 : ℝ) :=
    ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 5)).comp ht_n).eventually_ge_atTop 400
  have hev_pow2 : ∀ᶠ h : ℕ in atTop, (400 : ℝ) ≤ (2 ^ (2 * h) : ℝ) ^ (17 / 60 : ℝ) :=
    ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 17 / 60)).comp ht_n).eventually_ge_atTop 400
  obtain ⟨h, ⟨⟨⟨⟨G, hGsym, hGunsat⟩, hlog⟩, hpow⟩, hpow2⟩, hh2⟩ :=
    ((((hev_ex.and hev_log).and hev_pow).and hev_pow2).and (Filter.eventually_ge_atTop 2)).exists
  refine ⟨k h, h, G ⊓ completeKPartite (k h) (2 * h), s h, ?_, hh2, ?_, hGsym, ?_, ?_, ?_⟩
  · dsimp only [k]; calc 2 ≤ 2 ^ 4 := by norm_num
      _ ≤ 2 ^ (2 * h) := Nat.pow_le_pow_right (by norm_num) (by omega)
  · dsimp only [s]
    have hlog_pos : 0 < Real.log ((k h : ℝ) * (2 ^ (2 * h) : ℝ)) := by
      apply Real.log_pos
      have : (4 : ℝ) ≤ (2 ^ (2 * h) : ℝ) := by
        have h4 : 4 ≤ 2 ^ (2 * h) := by
          calc 4 = 2 ^ 2 := by norm_num
            _ ≤ 2 ^ (2 * h) := Nat.pow_le_pow_right (by norm_num) (by omega)
        exact_mod_cast h4
      dsimp only [k]; push_cast; nlinarith
    exact lt_of_lt_of_le (by positivity) (le_max_right _ _)
  · intro ⟨σ, hσ⟩
    apply hGunsat
    refine ⟨liftBlockAssign σ, (Cslib.Logic.PL.CNF.eval_eq_true_iff _ _).2 fun c hc ↦ ?_⟩
    rcases eval_bCliqueCNF_liftBlockAssign G c hc with ht | ⟨c', hc', heq⟩
    · exact ht σ
    · rw [heq]; exact (Cslib.Logic.PL.CNF.eval_eq_true_iff σ _).1 hσ c' hc'
  · set n : ℝ := (2 ^ (2 * h) : ℝ)
    have hn_pos : 0 < n := by positivity
    have hs_pos : 0 < s h := by
      dsimp only [s]
      have hlog_pos : 0 < Real.log ((k h : ℝ) * n) := by
        apply Real.log_pos
        have : (4 : ℝ) ≤ n := by
          have h4 : 4 ≤ 2 ^ (2 * h) := by
            calc 4 = 2 ^ 2 := by norm_num
              _ ≤ 2 ^ (2 * h) := Nat.pow_le_pow_right (by norm_num) (by omega)
          change (4 : ℝ) ≤ (2 ^ (2 * h) : ℝ)
          exact_mod_cast h4
        dsimp only [k, n]; push_cast; nlinarith
      exact lt_of_lt_of_le (by positivity) (le_max_right _ _)
    have h100 : (100 : ℝ) < n ^ (9 / 20 : ℝ) / s h := by
      rw [lt_div_iff₀ hs_pos]
      have h1 : 100 * (2 * (2 ^ h : ℝ) * (1 - (p h : ℝ))) < n ^ (9 / 20 : ℝ) := by
        have h1mp : 1 - (p h : ℝ) = n ^ (-(1 / 3 : ℝ)) := by dsimp only [p, n]; ring
        have hm : (2 ^ h : ℝ) = n ^ (1 / 2 : ℝ) := by
          dsimp only [n]
          rw [show (2 ^ (2 * h) : ℝ) = (2 : ℝ) ^ ((2 * h : ℕ) : ℝ) from
              (Real.rpow_natCast 2 _).symm,
            ← Real.rpow_mul (by norm_num),
            show (2 ^ h : ℝ) = (2 : ℝ) ^ (h : ℝ) from (Real.rpow_natCast 2 _).symm]
          congr 1; push_cast; ring
        rw [h1mp, hm]
        have hprod : n ^ (1 / 2 : ℝ) * n ^ (-(1 / 3 : ℝ)) = n ^ (1 / 6 : ℝ) := by
          rw [← Real.rpow_add hn_pos]; norm_num
        have hsplit : n ^ (9 / 20 : ℝ) = n ^ (1 / 6 : ℝ) * n ^ (17 / 60 : ℝ) := by
          rw [← Real.rpow_add hn_pos]; norm_num
        rw [mul_assoc, hprod, hsplit]
        have : 0 < n ^ (1 / 6 : ℝ) := by positivity
        nlinarith
      have h2 : 100 * (9 * Real.exp 2 * Real.log ((k h : ℝ) * n)) < n ^ (9 / 20 : ℝ) := by
        have hkn : (k h : ℝ) * n = n ^ (2 : ℕ) := by dsimp only [k, n]; push_cast; ring
        rw [hkn, Real.log_pow]
        have h1' := (div_le_iff₀ (Real.rpow_pos_of_pos hn_pos (1 / 4 : ℝ))).1 hlog
        have h2' : Real.log n ≤ (1 / (18 * Real.exp 2 * 200)) * n ^ (1 / 4 : ℝ) := h1'
        have h3' : 100 * (9 * Real.exp 2 * ((2 : ℕ) * Real.log n)) ≤ n ^ (1 / 4 : ℝ) := by
          have hmul := mul_le_mul_of_nonneg_left h2'
            (show (0 : ℝ) ≤ 100 * (9 * Real.exp 2 * 2) by positivity)
          have hcan : 100 * (9 * Real.exp 2 * 2) * (1 / (18 * Real.exp 2 * 200)) = 1 / 2 := by
            field_simp [ne_of_gt (Real.exp_pos 2)]; ring
          have hnn : 0 ≤ n ^ (1 / 4 : ℝ) := by positivity
          calc 100 * (9 * Real.exp 2 * ((2 : ℕ) * Real.log n))
              = (100 * (9 * Real.exp 2 * 2)) * Real.log n := by push_cast; ring
            _ ≤ (100 * (9 * Real.exp 2 * 2)) * ((1 / (18 * Real.exp 2 * 200)) * n ^ (1 / 4 : ℝ)) :=
                hmul
            _ = (100 * (9 * Real.exp 2 * 2) * (1 / (18 * Real.exp 2 * 200))) * n ^ (1 / 4 : ℝ) := by
                ring
            _ = (1 / 2 : ℝ) * n ^ (1 / 4 : ℝ) := by rw [hcan]
            _ ≤ n ^ (1 / 4 : ℝ) := by linarith
        have hsplit : n ^ (9 / 20 : ℝ) = n ^ (1 / 4 : ℝ) * n ^ (1 / 5 : ℝ) := by
          rw [← Real.rpow_add hn_pos]; norm_num
        rw [hsplit]
        have : 0 < n ^ (1 / 4 : ℝ) := by positivity
        nlinarith
      dsimp only [s]
      rcases max_cases (2 * (2 ^ h : ℝ) * (1 - (p h : ℝ)))
        (9 * Real.exp 2 * Real.log ((k h : ℝ) * n)) with ⟨heq, _⟩ | ⟨heq, _⟩
      · rwa [heq]
      · rwa [heq]
    calc (10 : ℝ) = Real.sqrt (10 ^ 2) := (Real.sqrt_sq (by norm_num)).symm
      _ < Real.sqrt (n ^ (9 / 20 : ℝ) / s h) := Real.sqrt_lt_sqrt (by norm_num) (by linarith)
  · set n : ℝ := (2 ^ (2 * h) : ℝ)
    have hn_pos : 0 < n := by positivity
    have hpow_le : n ^ (9 / 20 : ℝ) ≤ (2 ^ h : ℝ) := by
      have hm : (2 ^ h : ℝ) = n ^ (1 / 2 : ℝ) := by
        dsimp only [n]
        rw [show (2 ^ (2 * h) : ℝ) = (2 : ℝ) ^ ((2 * h : ℕ) : ℝ) from
            (Real.rpow_natCast 2 _).symm,
          ← Real.rpow_mul (by norm_num),
          show (2 ^ h : ℝ) = (2 : ℝ) ^ (h : ℝ) from (Real.rpow_natCast 2 _).symm]
        congr 1; push_cast; ring
      rw [hm]
      have hn1 : (1 : ℝ) ≤ n := by
        change (1 : ℝ) ≤ (2 ^ (2 * h) : ℝ)
        exact_mod_cast Nat.one_le_two_pow
      exact Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num)
    have hs_pos : 0 < s h := by
      dsimp only [s]
      have hlog_pos : 0 < Real.log ((k h : ℝ) * n) := by
        apply Real.log_pos
        have : (4 : ℝ) ≤ n := by
          have h4 : 4 ≤ 2 ^ (2 * h) := by
            calc 4 = 2 ^ 2 := by norm_num
              _ ≤ 2 ^ (2 * h) := Nat.pow_le_pow_right (by norm_num) (by omega)
          change (4 : ℝ) ≤ (2 ^ (2 * h) : ℝ)
          exact_mod_cast h4
        dsimp only [k, n]; push_cast; nlinarith
      exact lt_of_lt_of_le (by positivity) (le_max_right _ _)
    have hdiv : n ^ (9 / 20 : ℝ) / s h ≤ (2 ^ h : ℝ) / s h :=
      div_le_div_of_nonneg_right hpow_le hs_pos.le
    -- Reuse the strict inequality `10 < √(n^(9/20) / s h)` via `sqrt_le_sqrt`.
    have h100 : (100 : ℝ) < (2 ^ h : ℝ) / s h := by
      have h100' : (100 : ℝ) < n ^ (9 / 20 : ℝ) / s h := by
        rw [lt_div_iff₀ hs_pos]
        have h1 : 100 * (2 * (2 ^ h : ℝ) * (1 - (p h : ℝ))) < n ^ (9 / 20 : ℝ) := by
          have h1mp : 1 - (p h : ℝ) = n ^ (-(1 / 3 : ℝ)) := by dsimp only [p, n]; ring
          have hm : (2 ^ h : ℝ) = n ^ (1 / 2 : ℝ) := by
            dsimp only [n]
            rw [show (2 ^ (2 * h) : ℝ) = (2 : ℝ) ^ ((2 * h : ℕ) : ℝ) from
                (Real.rpow_natCast 2 _).symm,
              ← Real.rpow_mul (by norm_num),
              show (2 ^ h : ℝ) = (2 : ℝ) ^ (h : ℝ) from (Real.rpow_natCast 2 _).symm]
            congr 1; push_cast; ring
          rw [h1mp, hm]
          have hprod : n ^ (1 / 2 : ℝ) * n ^ (-(1 / 3 : ℝ)) = n ^ (1 / 6 : ℝ) := by
            rw [← Real.rpow_add hn_pos]; norm_num
          have hsplit : n ^ (9 / 20 : ℝ) = n ^ (1 / 6 : ℝ) * n ^ (17 / 60 : ℝ) := by
            rw [← Real.rpow_add hn_pos]; norm_num
          rw [mul_assoc, hprod, hsplit]
          have : 0 < n ^ (1 / 6 : ℝ) := by positivity
          nlinarith
        have h2 : 100 * (9 * Real.exp 2 * Real.log ((k h : ℝ) * n)) < n ^ (9 / 20 : ℝ) := by
          have hkn : (k h : ℝ) * n = n ^ (2 : ℕ) := by dsimp only [k, n]; push_cast; ring
          rw [hkn, Real.log_pow]
          have h1' := (div_le_iff₀ (Real.rpow_pos_of_pos hn_pos (1 / 4 : ℝ))).1 hlog
          have h3' : 100 * (9 * Real.exp 2 * ((2 : ℕ) * Real.log n)) ≤ n ^ (1 / 4 : ℝ) := by
            have hmul := mul_le_mul_of_nonneg_left h1'
              (show (0 : ℝ) ≤ 100 * (9 * Real.exp 2 * 2) by positivity)
            have hcan : 100 * (9 * Real.exp 2 * 2) * (1 / (18 * Real.exp 2 * 200)) = 1 / 2 := by
              field_simp [ne_of_gt (Real.exp_pos 2)]; ring
            have hnn : 0 ≤ n ^ (1 / 4 : ℝ) := by positivity
            calc 100 * (9 * Real.exp 2 * ((2 : ℕ) * Real.log n))
                = (100 * (9 * Real.exp 2 * 2)) * Real.log n := by push_cast; ring
              _ ≤ (100 * (9 * Real.exp 2 * 2)) *
                    ((1 / (18 * Real.exp 2 * 200)) * n ^ (1 / 4 : ℝ)) := hmul
              _ = (100 * (9 * Real.exp 2 * 2) *
                    (1 / (18 * Real.exp 2 * 200))) * n ^ (1 / 4 : ℝ) := by ring
              _ = (1 / 2 : ℝ) * n ^ (1 / 4 : ℝ) := by rw [hcan]
              _ ≤ n ^ (1 / 4 : ℝ) := by linarith
          have hsplit : n ^ (9 / 20 : ℝ) = n ^ (1 / 4 : ℝ) * n ^ (1 / 5 : ℝ) := by
            rw [← Real.rpow_add hn_pos]; norm_num
          rw [hsplit]
          have : 0 < n ^ (1 / 4 : ℝ) := by positivity
          nlinarith
        dsimp only [s]
        rcases max_cases (2 * (2 ^ h : ℝ) * (1 - (p h : ℝ)))
          (9 * Real.exp 2 * Real.log ((k h : ℝ) * n)) with ⟨heq, _⟩ | ⟨heq, _⟩
        · rwa [heq]
        · rwa [heq]
      linarith
    calc (10 : ℝ) = Real.sqrt (10 ^ 2) := (Real.sqrt_sq (by norm_num)).symm
      _ < Real.sqrt ((2 ^ h : ℝ) / s h) := Real.sqrt_lt_sqrt (by norm_num) (by linarith)

/-- **Non-vacuity witness for Section 5 (`thm_reslin_bound_bcn_block`)**:
there exist `k ≥ 2`, `b ≥ 2`, `G`, `α, β, R` satisfying every hypothesis of Theorem 5.2
(`HasBoundedCommonNeighbors G α β R`, `0 < α ≤ 1`, `0 < β < 1/300`, `1 ≤ R`,
`R * (100 * (1 - α)) ≤ 1`, and `¬ (bCliqueBlockCNF G).Satisfiable`) with a non-trivial lower bound
`10 < (1 / 5000) * R * min (√R) (1 / β)`. -/
theorem nonvacuity_reslin_bcn :
    ∃ (k b R : ℕ) (G : SimpleGraph (Fin k × (Fin b → Bool))) (α β : ℝ),
      2 ≤ k ∧ 2 ≤ b ∧ 1 ≤ R ∧
      0 < α ∧ α ≤ 1 ∧ 0 < β ∧ β < 1 / 300 ∧ (R : ℝ) * (100 * (1 - α)) ≤ 1 ∧
      HasBoundedCommonNeighbors G α β (R : ℝ) ∧
      ¬ (bCliqueBlockCNF G).Satisfiable ∧
      10 < (1 / 5000 : ℝ) * (R : ℝ) * min (Real.sqrt (R : ℝ)) (1 / β) := by
  let k : ℕ → ℕ := fun b ↦ 2 ^ b
  let p : ℕ → unitInterval := fun b ↦
    ⟨1 - (2 ^ b : ℝ) ^ (-(1 / 3 : ℝ)), by
      have hn1 : (1 : ℝ) ≤ (2 ^ b : ℝ) := by exact_mod_cast Nat.one_le_two_pow
      have hle1 : (2 ^ b : ℝ) ^ (-(1 / 3 : ℝ)) ≤ 1 := by
        rw [Real.rpow_neg (by positivity), inv_le_one₀ (Real.rpow_pos_of_pos (by positivity) _)]
        exact Real.one_le_rpow hn1 (by norm_num)
      have hpos : (0 : ℝ) < (2 ^ b : ℝ) ^ (-(1 / 3 : ℝ)) :=
        Real.rpow_pos_of_pos (by positivity) _
      exact ⟨by linarith, by linarith⟩⟩
  let β : ℕ → ℝ := fun b ↦
    Real.sqrt (18 * Real.log ((k b : ℝ) * (2 ^ b : ℝ)) / (2 ^ b : ℝ) ^ (2 / 3 : ℝ))
  have hk1 : ∀ b, 1 ≤ k b := fun _ ↦ Nat.one_le_two_pow
  have hconc := lemma_neighbor_concentrates (δ := 1 / 3) (by norm_num) (by norm_num) k hk1 p
    (fun _ ↦ le_rfl) β (fun _ ↦ by dsimp only [β]; rw [show (1 - 1 / 3 : ℝ) = 2 / 3 by norm_num])
  have hA : Tendsto (fun b ↦
      ((erdosRenyiPMF (Fin (k b) × (Fin b → Bool)) (p b)).toOuterMeasure
        {G | HasBoundedCommonNeighbors (G ⊓ completeKPartite (k b) b) (p b : ℝ) (β b)
          ((2 ^ b : ℝ) ^ (1 / 3 : ℝ))}).toReal) atTop (nhds 1) := by
    refine hconc.congr fun b ↦ ?_
    have hmap : kPartiteErdosRenyiPMF (k b) b (p b) =
        (erdosRenyiPMF (Fin (k b) × (Fin b → Bool)) (p b)).map
          (fun G ↦ G ⊓ completeKPartite (k b) b) := by
      rw [kPartiteErdosRenyiPMF_eq_map, erdosRenyiPMF_eq_map, PMF.map_comp]; rfl
    rw [hmap, PMF.toOuterMeasure_map_apply]; rfl
  -- Also a.a.s. unsatisfiable along even `b = 2 * h` (directly reusing `thm_CP_informal.1`!).
  have hB : Tendsto (fun h ↦
      ((erdosRenyiPMF (Fin (k (2 * h)) × (Fin (2 * h) → Bool)) (p (2 * h))).toOuterMeasure
        {G | ¬ (bCliqueCNF G).Satisfiable}).toReal) atTop (nhds 1) := thm_CP_informal.1
  have hA2 : Tendsto (fun h ↦
      ((erdosRenyiPMF (Fin (k (2 * h)) × (Fin (2 * h) → Bool)) (p (2 * h))).toOuterMeasure
        {G | HasBoundedCommonNeighbors (G ⊓ completeKPartite (k (2 * h)) (2 * h))
          (p (2 * h) : ℝ) (β (2 * h)) ((2 ^ (2 * h) : ℝ) ^ (1 / 3 : ℝ))}).toReal)
      atTop (nhds 1) :=
    hA.comp (tendsto_atTop_atTop_of_monotone (fun _ _ h ↦ by omega) fun n ↦ ⟨n, by omega⟩)
  have hev_ex := eventually_exists_mem_inter_of_tendsto_one
    (fun h ↦ erdosRenyiPMF (Fin (k (2 * h)) × (Fin (2 * h) → Bool)) (p (2 * h))) _ _ hA2 hB
  have ht_n : Tendsto (fun h : ℕ ↦ (2 ^ (2 * h) : ℝ)) atTop atTop := by
    have : (fun h : ℕ ↦ (2 ^ (2 * h) : ℝ)) = fun h ↦ (4 : ℝ) ^ h := by
      funext h; rw [pow_mul]; norm_num
    rw [this]; exact tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  have hlog_o :=
    (isLittleO_log_rpow_atTop (show (0 : ℝ) < 1 / 3 by norm_num)).tendsto_div_nhds_zero.comp ht_n
  have hev_log : ∀ᶠ h : ℕ in atTop,
      Real.log (2 ^ (2 * h) : ℝ) / (2 ^ (2 * h) : ℝ) ^ (1 / 3 : ℝ) ≤ 1 / 10000000 :=
    hlog_o.eventually (Iic_mem_nhds (by norm_num))
  have hev_pow : ∀ᶠ h : ℕ in atTop, (10000000 : ℝ) ≤ (2 ^ (2 * h) : ℝ) ^ (1 / 3 : ℝ) :=
    ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 3)).comp ht_n).eventually_ge_atTop 10000000
  obtain ⟨h, ⟨⟨⟨G, hGbcn, hGunsat⟩, hlog⟩, hpow⟩, hh2⟩ :=
    (((hev_ex.and hev_log).and hev_pow).and (Filter.eventually_ge_atTop 2)).exists
  let b : ℕ := 2 * h
  set n : ℝ := (2 ^ b : ℝ)
  have hn_pos : 0 < n := by positivity
  set R : ℕ := Nat.floor (n ^ (1 / 3 : ℝ) / 100)
  have hR1 : 1 ≤ R := by rw [Nat.one_le_floor_iff]; linarith
  have hR_le : (R : ℝ) ≤ n ^ (1 / 3 : ℝ) / 100 := Nat.floor_le (by positivity)
  have hR_ge : (50000 : ℝ) ≤ (R : ℝ) := by
    have hlt := Nat.lt_floor_add_one (n ^ (1 / 3 : ℝ) / 100)
    change n ^ (1 / 3 : ℝ) / 100 < (R : ℝ) + 1 at hlt
    linarith
  have hlog_pos : 0 < Real.log ((k b : ℝ) * n) := by
    apply Real.log_pos
    have : (4 : ℝ) ≤ n := by
      have h4 : 4 ≤ 2 ^ b := by
        calc 4 = 2 ^ 2 := by norm_num
          _ ≤ 2 ^ b := Nat.pow_le_pow_right (by norm_num) (by omega)
      change (4 : ℝ) ≤ (2 ^ b : ℝ)
      exact_mod_cast h4
    dsimp only [k, n]; push_cast; nlinarith
  have hβ0 : 0 < β b := Real.sqrt_pos.2 (div_pos (by linarith) (by positivity))
  have hkn : (k b : ℝ) * n = n ^ (2 : ℕ) := by dsimp only [k, n]; push_cast; ring
  have hβ_sq : (β b) ^ 2 ≤ (36 / 10000000 : ℝ) * n ^ (-(1 / 3 : ℝ)) := by
    dsimp only [β]
    rw [Real.sq_sqrt (by positivity), hkn, Real.log_pow, div_le_iff₀ (by positivity)]
    have h1 := (div_le_iff₀ (Real.rpow_pos_of_pos hn_pos (1 / 3 : ℝ))).1 hlog
    have hmul : n ^ (-(1 / 3 : ℝ)) * n ^ (2 / 3 : ℝ) = n ^ (1 / 3 : ℝ) := by
      rw [← Real.rpow_add hn_pos]; norm_num
    push_cast; nlinarith
  have hβ_lt : β b < 1 / 300 := by
    have hng_le : n ^ (-(1 / 3 : ℝ)) ≤ 1 := by
      rw [Real.rpow_neg hn_pos.le, inv_le_one₀ (Real.rpow_pos_of_pos hn_pos _)]
      linarith
    have hsq : (β b) ^ 2 < (1 / 300 : ℝ) ^ 2 := by nlinarith
    nlinarith
  have hα0 : 0 < (p b : ℝ) := by
    have h1 : n ^ (-(1 / 3 : ℝ)) ≤ 1 / 2 := by
      rw [Real.rpow_neg hn_pos.le, ← one_div, div_le_iff₀ (Real.rpow_pos_of_pos hn_pos _)]
      linarith
    dsimp only [p, n]; linarith
  have hRα : (R : ℝ) * (100 * (1 - (p b : ℝ))) ≤ 1 := by
    have h1mp : 1 - (p b : ℝ) = n ^ (-(1 / 3 : ℝ)) := by dsimp only [p, n]; ring
    rw [h1mp]
    have hcan : (n ^ (1 / 3 : ℝ) / 100) * (100 * n ^ (-(1 / 3 : ℝ))) = 1 := by
      rw [show (n ^ (1 / 3 : ℝ) / 100) * (100 * n ^ (-(1 / 3 : ℝ))) =
          n ^ (1 / 3 : ℝ) * n ^ (-(1 / 3 : ℝ)) by ring,
        ← Real.rpow_add hn_pos, add_neg_cancel, Real.rpow_zero]
    have := mul_le_mul_of_nonneg_right hR_le (show (0 : ℝ) ≤ 100 * n ^ (-(1 / 3 : ℝ)) by positivity)
    linarith
  refine ⟨k b, b, R, G ⊓ completeKPartite (k b) b, (p b : ℝ), β b, ?_, by omega, hR1, hα0,
    (p b).2.2, hβ0, hβ_lt, hRα, ?_, ?_, ?_⟩
  · dsimp only [k]
    calc 2 ≤ 2 ^ 4 := by norm_num
      _ ≤ 2 ^ b := Nat.pow_le_pow_right (by norm_num) (by omega)
  · exact hGbcn.mono_R (R' := (R : ℝ)) (by linarith)
  · intro ⟨σ, hσ⟩
    apply hGunsat
    refine ⟨liftBlockAssign σ, (Cslib.Logic.PL.CNF.eval_eq_true_iff _ _).2 fun c hc ↦ ?_⟩
    rcases eval_bCliqueCNF_liftBlockAssign G c hc with ht | ⟨c', hc', heq⟩
    · exact ht σ
    · rw [heq]; exact (Cslib.Logic.PL.CNF.eval_eq_true_iff σ _).1 hσ c' hc'
  · have hmin : (10 : ℝ) ≤ min (Real.sqrt (R : ℝ)) (1 / β b) := by
      rw [le_min_iff]
      refine ⟨?_, ?_⟩
      · calc (10 : ℝ) = Real.sqrt (10 ^ 2) := (Real.sqrt_sq (by norm_num)).symm
          _ ≤ Real.sqrt (R : ℝ) := Real.sqrt_le_sqrt (by linarith)
      · rw [le_div_iff₀ hβ0]; linarith
    have hR5 : (10 : ℝ) ≤ (1 / 5000 : ℝ) * (R : ℝ) := by linarith
    nlinarith

end NonVacuityWitnesses

end Papers.arxiv_2605_10941
