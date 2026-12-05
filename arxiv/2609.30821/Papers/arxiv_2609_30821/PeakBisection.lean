module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Karolína Sehnalová, Milan Korda,
   "Bounding extreme events in dynamical systems over an infinite time horizon",
   arXiv:2609.30821 (v1), https://arxiv.org/abs/2609.30821v1. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2609_30821.DiscountedSuperposition
public import Papers.arxiv_2609_30821.MomentHierarchy

import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Converse Reachability, Exact Bisection Convergence, and Certified Moment–SOS Bisection

This module formalizes converse reachability from discounted clock occupation measures, exact
bisection convergence to the infinite-horizon extreme value, and the Moment–SOS reachability
bisection algorithm from Section 5.1 and Section 5.2 of Sehnalová and Korda, *Bounding extreme
events in dynamical systems over an infinite time horizon* (`arXiv:2609.30821v1`), under standard
Lean axioms.

## Main declarations

- `Papers.arxiv_2609_30821.exists_admissible_hit_of_reachabilityLP_pos`,
  `Papers.arxiv_2609_30821.reachabilityLP_pos_iff_exists_hit`,
  `Papers.arxiv_2609_30821.reachabilityLP_pos_of_le`,
  `Papers.arxiv_2609_30821.reachabilityLP_pos_of_mem_init`
- `Papers.arxiv_2609_30821.compactExtremeValue`,
  `Papers.arxiv_2609_30821.compactExtremeValue_eq_sSup_isFiniteTrajectory`,
  `Papers.arxiv_2609_30821.compactExtremeValue_homogenizedInitialSet_eq_boundedCostExtremeValue`,
  `Papers.arxiv_2609_30821.compactExtremeValue_le_of_reachabilityLP_eq_zero`
- `Papers.arxiv_2609_30821.exactBisectionStep`, `Papers.arxiv_2609_30821.exactBisectionIter`,
  `Papers.arxiv_2609_30821.bisectionSupremum`,
  `Papers.arxiv_2609_30821.bisectionSupremum_eq_compactExtremeValue`,
  `Papers.arxiv_2609_30821.bisection_convergence`
- `Papers.arxiv_2609_30821.momentSOSBisectionStep`,
  `Papers.arxiv_2609_30821.momentSOSBisectionIter`,
  `Papers.arxiv_2609_30821.bisectionStopSteps`,
  `Papers.arxiv_2609_30821.momentSOSOuterUpperBound`,
  `Papers.arxiv_2609_30821.reachabilityLP_snd_momentSOSBisectionIter_eq_zero`,
  `Papers.arxiv_2609_30821.momentSOSOuterUpperBound_zero_soundness`,
  `Papers.arxiv_2609_30821.origExtremeValue_le_of_momentSOSOuterUpperBound_zero`

## Source correspondence

- `main_submitted.tex`, Section 5.1 (`\label{sec:bisection}`,
  lines 1321–1422): upper-bound soundness when `β(r) = 0` (lines 1321–1330, 1387–1392), initial
  interval `[‖z₀‖², 1]` and exact bisection update (line 1335), Proposition 6
  (`\label{prop:bisection_convergence}`, lines 1338–1418), converse hitting-trajectory extraction
  via Corollary 2 (`\label{cor:superposition_discounted_clock}`, lines 1373–1380), and asymptotic
  supremum recovery (lines 1393–1403, 1419–1422).
- `main_submitted.tex`, Section 5.2 (`\label{sec:numerics}`,
  lines 1483–1538): exact zero-certificate implication `β_k(r) = 0 → β(r) = 0` and warm-starting
  (lines 1483–1493), Algorithm 1 (`\label{alg:peak_bisection_short}`, lines 1495–1519), and
  Remark 4 numerical vs. certified zero-threshold detection (lines 1521–1538).

## Formalization Notes

None.
-/

public section

open Filter Function MeasureTheory MvPolynomial Set Topology
open scoped ContDiff ENNReal NNReal

namespace Papers.arxiv_2609_30821

/-! ### Part 1: Converse Reachability and Exact Reachability Characterization -/

section ConverseReachability
variable {n : ℕ} {f : Fin n → MvPolynomial (Fin n) ℝ} {Y₀ : Set (EuclideanSpace ℝ (Fin (n + 1)))}

/-- If `0 < reachabilityLP f Y₀ α r`, there exists a feasible discounted clock measure triple
`(μ₀, ν, νT)` with `0 < νT.real Set.univ`. -/
theorem exists_feasible_pos_of_reachabilityLP_pos {α r : ℝ} (hβ : 0 < reachabilityLP f Y₀ α r) :
    ∃ μ₀ ν νT, IsReachabilityLPFeasible f Y₀ α r μ₀ ν νT ∧ 0 < νT.real Set.univ := by
  rw [reachabilityLP_def] at hβ
  have hne : {m : ℝ | ∃ μ₀ ν νT,
      IsReachabilityLPFeasible f Y₀ α r μ₀ ν νT ∧ m = νT.real Set.univ}.Nonempty := by
    by_contra h; rw [Set.not_nonempty_iff_eq_empty.mp h, Real.sSup_empty] at hβ; linarith
  obtain ⟨_, ⟨μ₀, ν, νT, hfeas, rfl⟩, hm⟩ := exists_lt_of_lt_csSup hne hβ
  exact ⟨μ₀, ν, νT, hfeas, hm⟩

private theorem nonempty_and_lt_one_of_reachabilityLP_pos {α r : ℝ}
    (hβ : 0 < reachabilityLP f Y₀ α r) : Y₀.Nonempty ∧ r < 1 ∧ (0 ≤ r → 1 ≤ n) := by
  obtain ⟨μ₀, ν, νT, hfeas, hpos⟩ := exists_feasible_pos_of_reachabilityLP_pos hβ
  obtain ⟨⟨_, y₀⟩, hy₀⟩ := hfeas.isProbSupported_init.nonempty
  have hsupp := (isReachabilityLPFeasible_iff.mp hfeas).2.2.1.compl_eq_zero
  refine ⟨⟨y₀, hy₀.2⟩, ?_, fun hr ↦ ?_⟩
  · by_contra hge
    rw [poincareSuperlevel_of_one_le n (not_lt.mp hge), Set.prod_empty, Set.compl_empty] at hsupp
    simp [measureReal_def, hsupp] at hpos
  · rcases Nat.eq_zero_or_pos n with rfl | hn
    · rw [poincareSuperlevel_zero_dim hr, Set.prod_empty, Set.compl_empty] at hsupp
      simp [measureReal_def, hsupp] at hpos
    · exact hn

/-- **Converse Reachability**: if `0 < α` and `0 < reachabilityLP f Y₀ α r`, there exist `t ≥ 0`
and an admissible trajectory `y` on `poincareHemisphere n` starting in `Y₀` stopped at
`ENNReal.ofReal t` with `y t ∈ poincareSuperlevel n r` and `r ≤ ‖poincareZ (y t)‖ ^ 2`. -/
theorem exists_admissible_hit_of_reachabilityLP_pos {α r : ℝ} (hα : 0 < α)
    (hβ : 0 < reachabilityLP f Y₀ α r) :
    ∃ t : ℝ, 0 ≤ t ∧ ∃ y : ℝ → EuclideanSpace ℝ (Fin (n + 1)),
      IsAdmissibleTrajectory (poincareHemisphere n) Y₀ (evalPoincarePolyField f)
        (ENNReal.ofReal t) y ∧ y t ∈ poincareSuperlevel n r ∧ r ≤ ‖poincareZ (y t)‖ ^ 2 := by
  obtain ⟨μ₀, ν, νT, hfeas, hpos⟩ := exists_feasible_pos_of_reachabilityLP_pos hβ
  obtain ⟨L, hf⟩ := exists_lipschitzOnWith_poincarePolyField f
  obtain ⟨hsol, -, hνT_supp, -⟩ := isReachabilityLPFeasible_iff.mp hfeas
  obtain ⟨t, ht, y, hy, hmem⟩ := exists_admissible_hit_of_clockLiouvilleSolution_pos
    (isClosed_poincareHemisphere n) hf hα hfeas.isProbSupported_init hsol
    (isClosed_poincareSuperlevel n r).measurableSet hνT_supp.compl_eq_zero hpos
  exact ⟨t, ht, y, hy, hmem, (poincareSuperlevel_subset_ge n r hmem).2⟩

/-- **Exact Reachability Equivalence**: for `0 < α`, `r < 1`, and `0 < r ∨ 1 ≤ n`,
`0 < reachabilityLP f Y₀ α r` holds iff some admissible trajectory on `poincareHemisphere n`
starting in `Y₀` attains `r ≤ ‖poincareZ (y t)‖ ^ 2` at some `t ∈ timeInterval τ`. -/
theorem reachabilityLP_pos_iff_exists_hit {α r : ℝ} (hα : 0 < α) (hr1 : r < 1)
    (hrn : 0 < r ∨ 1 ≤ n) :
    0 < reachabilityLP f Y₀ α r ↔
      ∃ τ : ℝ≥0∞, ∃ y : ℝ → EuclideanSpace ℝ (Fin (n + 1)),
        IsAdmissibleTrajectory (poincareHemisphere n) Y₀ (evalPoincarePolyField f) τ y ∧
          ∃ t ∈ timeInterval τ, r ≤ ‖poincareZ (y t)‖ ^ 2 := by
  refine ⟨fun hpos ↦ ?_,
    fun ⟨_, _, hy, _, ht, hge⟩ ↦ reachabilityLP_pos_of_hit hα hr1 hrn hy ht hge⟩
  obtain ⟨t, ht, y, hy, -, hge⟩ := exists_admissible_hit_of_reachabilityLP_pos hα hpos
  exact ⟨ENNReal.ofReal t, y, hy, t, by rw [timeInterval_ofReal ht]; exact ⟨ht, le_rfl⟩, hge⟩

/-- Finite-stopping-time form of `reachabilityLP_pos_iff_exists_hit`. -/
theorem reachabilityLP_pos_iff_exists_finite_hit {α r : ℝ} (hα : 0 < α) (hr1 : r < 1)
    (hrn : 0 < r ∨ 1 ≤ n) :
    0 < reachabilityLP f Y₀ α r ↔
      ∃ t : ℝ, 0 ≤ t ∧ ∃ y : ℝ → EuclideanSpace ℝ (Fin (n + 1)),
        IsAdmissibleTrajectory (poincareHemisphere n) Y₀ (evalPoincarePolyField f)
          (ENNReal.ofReal t) y ∧ r ≤ ‖poincareZ (y t)‖ ^ 2 := by
  refine ⟨fun hpos ↦ ?_, fun ⟨t, ht, _, hy, hge⟩ ↦ reachabilityLP_pos_of_hit hα hr1 hrn hy
    (by rw [timeInterval_ofReal ht]; exact ⟨ht, le_rfl⟩) hge⟩
  obtain ⟨t, ht, y, hy, -, hge⟩ := exists_admissible_hit_of_reachabilityLP_pos hα hpos
  exact ⟨t, ht, y, hy, hge⟩

/-- Downward closedness of reachable candidate levels: if `0 < α`, `0 ≤ r₁ ≤ r₂`, and
`0 < reachabilityLP f Y₀ α r₂`, then `0 < reachabilityLP f Y₀ α r₁`. -/
theorem reachabilityLP_pos_of_le {α r₁ r₂ : ℝ} (hα : 0 < α) (hr₁ : 0 ≤ r₁) (hr : r₁ ≤ r₂)
    (hpos : 0 < reachabilityLP f Y₀ α r₂) : 0 < reachabilityLP f Y₀ α r₁ := by
  obtain ⟨-, hr₂_lt, hdim⟩ := nonempty_and_lt_one_of_reachabilityLP_pos hpos
  obtain ⟨t, ht, y, hy, -, hge⟩ := exists_admissible_hit_of_reachabilityLP_pos hα hpos
  exact reachabilityLP_pos_of_hit hα (hr.trans_lt hr₂_lt) (Or.inr (hdim (hr₁.trans hr))) hy
    (by rw [timeInterval_ofReal ht]; exact ⟨ht, le_rfl⟩) (hr.trans hge)

/-- Validity of initial candidate lower bounds: for `y₀ ∈ Y₀` with `Y₀ ⊆ poincareHemisphere n`,
`0 < α`, `‖poincareZ y₀‖ ^ 2 < 1`, and `0 < ‖poincareZ y₀‖ ^ 2 ∨ 1 ≤ n`,
`0 < reachabilityLP f Y₀ α (‖poincareZ y₀‖ ^ 2)`. -/
theorem reachabilityLP_pos_of_mem_init (hY₀_sub : Y₀ ⊆ poincareHemisphere n)
    {y₀ : EuclideanSpace ℝ (Fin (n + 1))} (hy₀ : y₀ ∈ Y₀) {α : ℝ} (hα : 0 < α)
    (hz₀ : ‖poincareZ y₀‖ ^ 2 < 1) (hn : 0 < ‖poincareZ y₀‖ ^ 2 ∨ 1 ≤ n) :
    0 < reachabilityLP f Y₀ α (‖poincareZ y₀‖ ^ 2) := by
  obtain ⟨y, hy_c1, hy0, hy_sol, -⟩ :=
    existsUnique_globalTrajectory_poincarePolyField f (hY₀_sub hy₀)
  have hy_adm : IsAdmissibleTrajectory (poincareHemisphere n) Y₀ (evalPoincarePolyField f) ⊤ y := by
    rw [isAdmissibleTrajectory_iff, timeInterval_top]
    exact ⟨hy_c1, hy0 ▸ hy₀, fun t ht ↦ (hy_sol t ht).1, fun t ht ↦ (hy_sol t ht).2⟩
  exact reachabilityLP_pos_of_hit hα hz₀ hn hy_adm (zero_mem_timeInterval ⊤) (by rw [hy0])

end ConverseReachability

/-! ### Part 2: Compactified True Extreme Value and Equivalence with Original Problem -/

section CompactExtremeValue
variable {n : ℕ} (f : Fin n → MvPolynomial (Fin n) ℝ) (Y₀ : Set (EuclideanSpace ℝ (Fin (n + 1))))

/-- True infinite-horizon extreme value `sup {‖poincareZ (y t)‖²}` over all admissible trajectories
`y` of `evalPoincarePolyField f` on `poincareHemisphere n` starting in `Y₀`. -/
noncomputable def compactExtremeValue : ℝ :=
  sSup {v : ℝ | ∃ τ : ℝ≥0∞, ∃ y : ℝ → EuclideanSpace ℝ (Fin (n + 1)),
    IsAdmissibleTrajectory (poincareHemisphere n) Y₀ (evalPoincarePolyField f) τ y ∧
      ∃ t ∈ timeInterval τ, v = ‖poincareZ (y t)‖ ^ 2}
theorem compactExtremeValue_def :
    compactExtremeValue f Y₀ = sSup {v : ℝ | ∃ τ : ℝ≥0∞, ∃ y,
      IsAdmissibleTrajectory (poincareHemisphere n) Y₀ (evalPoincarePolyField f) τ y ∧
        ∃ t ∈ timeInterval τ, v = ‖poincareZ (y t)‖ ^ 2} := by rfl
private theorem bddAbove_compactExtremeValue_set :
    BddAbove {v : ℝ | ∃ τ : ℝ≥0∞, ∃ y,
      IsAdmissibleTrajectory (poincareHemisphere n) Y₀ (evalPoincarePolyField f) τ y ∧
        ∃ t ∈ timeInterval τ, v = ‖poincareZ (y t)‖ ^ 2} :=
  ⟨1, fun _ ⟨_, _, hy, _, ht, h⟩ ↦
    h ▸ norm_sq_poincareZ_le_one_of_mem_poincareHemisphere (hy.mem_state ht)⟩
end CompactExtremeValue

section CompactExtremeValueAPI
variable {n : ℕ} {f : Fin n → MvPolynomial (Fin n) ℝ} {Y₀ : Set (EuclideanSpace ℝ (Fin (n + 1)))}

private theorem nonempty_compactExtremeValue_set (hY₀_sub : Y₀ ⊆ poincareHemisphere n)
    (hY₀ : Y₀.Nonempty) :
    {v : ℝ | ∃ τ : ℝ≥0∞, ∃ y,
      IsAdmissibleTrajectory (poincareHemisphere n) Y₀ (evalPoincarePolyField f) τ y ∧
        ∃ t ∈ timeInterval τ, v = ‖poincareZ (y t)‖ ^ 2}.Nonempty := by
  obtain ⟨y₀, hy₀⟩ := hY₀
  exact ⟨‖poincareZ y₀‖ ^ 2, 0, fun _ ↦ y₀,
    isAdmissibleTrajectory_zero (evalPoincarePolyField f) hY₀_sub hy₀,
    0, zero_mem_timeInterval 0, rfl⟩

/-- Pointwise bound `‖poincareZ (y t)‖ ^ 2 ≤ compactExtremeValue f Y₀` along every admissible
trajectory `(τ, y)` and `t ∈ timeInterval τ`. -/
theorem le_compactExtremeValue_of_admissible {τ : ℝ≥0∞} {y : ℝ → EuclideanSpace ℝ (Fin (n + 1))}
    (hy : IsAdmissibleTrajectory (poincareHemisphere n) Y₀ (evalPoincarePolyField f) τ y)
    {t : ℝ} (ht : t ∈ timeInterval τ) : ‖poincareZ (y t)‖ ^ 2 ≤ compactExtremeValue f Y₀ := by
  rw [compactExtremeValue_def]
  exact le_csSup (bddAbove_compactExtremeValue_set f Y₀) ⟨τ, y, hy, t, ht, rfl⟩

/-- For nonempty `Y₀ ⊆ poincareHemisphere n`, `compactExtremeValue f Y₀ ∈ [0, 1]`. -/
theorem compactExtremeValue_mem_Icc (f : Fin n → MvPolynomial (Fin n) ℝ)
    (hY₀_sub : Y₀ ⊆ poincareHemisphere n) (hY₀ : Y₀.Nonempty) :
    compactExtremeValue f Y₀ ∈ Set.Icc (0 : ℝ) 1 := by
  obtain ⟨y₀, hy₀⟩ := hY₀
  have hadm := isAdmissibleTrajectory_zero (evalPoincarePolyField f) hY₀_sub hy₀
  refine ⟨(sq_nonneg ‖poincareZ y₀‖).trans
    (le_compactExtremeValue_of_admissible hadm (zero_mem_timeInterval 0)), ?_⟩
  rw [compactExtremeValue_def]
  exact csSup_le (nonempty_compactExtremeValue_set hY₀_sub ⟨y₀, hy₀⟩)
    fun _ ⟨_, _, hy, _, ht, h⟩ ↦
      h ▸ norm_sq_poincareZ_le_one_of_mem_poincareHemisphere (hy.mem_state ht)

/-- When `Y₀ ⊆ poincareHemisphere n`, `compactExtremeValue f Y₀` equals the supremum of
`‖poincareZ (y τ)‖ ^ 2` over all finite-horizon trajectories `IsFiniteTrajectory` from `Y₀`. -/
theorem compactExtremeValue_eq_sSup_isFiniteTrajectory (f : Fin n → MvPolynomial (Fin n) ℝ)
    (hY₀_sub : Y₀ ⊆ poincareHemisphere n) :
    compactExtremeValue f Y₀ = sSup {v : ℝ | ∃ τ y,
      IsFiniteTrajectory (poincarePolyField f) Y₀ τ y ∧ v = ‖poincareZ (y τ)‖ ^ 2} := by
  rw [compactExtremeValue_def]; congr 1; ext v; simp only [Set.mem_ofPred_eq]
  constructor
  · rintro ⟨τ, y, hy, t, ht, rfl⟩
    have ht_nn : 0 ≤ t := nonneg_of_mem_timeInterval ht
    have hofReal_le : ENNReal.ofReal t ≤ τ := by
      by_cases htop : τ = ⊤
      · simp [htop]
      · rw [timeInterval_of_ne_top htop] at ht; exact ENNReal.ofReal_le_of_le_toReal ht.2
    have hy_stop := hy.stopAt hofReal_le
    rw [isAdmissibleTrajectory_iff, timeInterval_ofReal ht_nn] at hy_stop
    refine ⟨t, y, isFiniteTrajectory_iff.mpr ⟨ht_nn, hy_stop.1, hy_stop.2.1, fun u hu ↦ ?_⟩, rfl⟩
    rw [← evalPoincarePolyField_def]; exact hy_stop.2.2.2 u hu
  · rintro ⟨τ, y, hy, rfl⟩
    obtain ⟨hτ, hy_c1, hy0, hy_deriv⟩ := isFiniteTrajectory_iff.mp hy
    have hy_d : ∀ u ∈ Set.Icc 0 τ,
        HasDerivWithinAt y (evalPoincarePolyField f (y u)) (Set.Icc 0 τ) u := fun u hu ↦ by
      rw [evalPoincarePolyField_def]; exact hy_deriv u hu
    have hy_adm : IsAdmissibleTrajectory (poincareHemisphere n) Y₀
        (evalPoincarePolyField f) (ENNReal.ofReal τ) y := by
      rw [isAdmissibleTrajectory_iff, timeInterval_ofReal hτ]
      exact ⟨hy_c1, hy0, fun u hu ↦ mem_poincareHemisphere_of_poincarePolyField f hτ
        (hY₀_sub hy0) hy_c1.continuousOn hy_d hu, hy_d⟩
    exact ⟨ENNReal.ofReal τ, y, hy_adm, τ, by rw [timeInterval_ofReal hτ]; exact ⟨hτ, le_rfl⟩, rfl⟩

/-- Upper-bound soundness on `compactExtremeValue` when `reachabilityLP f Y₀ α r = 0`. -/
theorem compactExtremeValue_le_of_reachabilityLP_eq_zero (hY₀_sub : Y₀ ⊆ poincareHemisphere n)
    (hY₀ : Y₀.Nonempty) {α r : ℝ} (hα : 0 < α) (hr : 0 ≤ r) (hβ : reachabilityLP f Y₀ α r = 0) :
    compactExtremeValue f Y₀ ≤ r := by
  rw [compactExtremeValue_def]
  exact csSup_le (nonempty_compactExtremeValue_set hY₀_sub hY₀) fun _ ⟨_, _, hy, _, ht, h⟩ ↦
    h ▸ norm_sq_poincareZ_le_of_reachabilityLP_eq_zero hα hr hβ hy ht

private theorem reachabilityLP_pos_of_lt_compactExtremeValue (hY₀_sub : Y₀ ⊆ poincareHemisphere n)
    (hY₀ : Y₀.Nonempty) {α r : ℝ} (hα : 0 < α) (hrn : 0 < r ∨ 1 ≤ n)
    (hlt : r < compactExtremeValue f Y₀) : 0 < reachabilityLP f Y₀ α r := by
  rw [compactExtremeValue_def] at hlt
  obtain ⟨_, ⟨τ, y, hy, t, ht, rfl⟩, hgt⟩ := (lt_csSup_iff (bddAbove_compactExtremeValue_set f Y₀)
    (nonempty_compactExtremeValue_set hY₀_sub hY₀)).mp hlt
  exact reachabilityLP_pos_of_hit hα
    (hgt.trans_le (norm_sq_poincareZ_le_one_of_mem_poincareHemisphere (hy.mem_state ht)))
    hrn hy ht hgt.le

end CompactExtremeValueAPI

/-- Exact equivalence between `compactExtremeValue` on `poincareInitialLift X₀` and
`boundedCostExtremeValue f X₀`. -/
theorem compactExtremeValue_poincareInitialLift_eq_boundedCostExtremeValue {n : ℕ}
    (f : Fin n → MvPolynomial (Fin n) ℝ) (X₀ : Set (EuclideanSpace ℝ (Fin n))) :
    compactExtremeValue f (poincareInitialLift X₀) = boundedCostExtremeValue f X₀ := by
  rw [compactExtremeValue_eq_sSup_isFiniteTrajectory f
    (poincareInitialLift_subset_poincareHemisphere X₀)]
  exact sSup_poincarePolyField_poincareInitialLift_eq_boundedCostExtremeValue f X₀

/-- Under `HasBallConstraint g K`, `compactExtremeValue` on `homogenizedInitialSet g` equals
`boundedCostExtremeValue f (semialgebraicSet g)`. -/
theorem compactExtremeValue_homogenizedInitialSet_eq_boundedCostExtremeValue {n N : ℕ}
    (f : Fin n → MvPolynomial (Fin n) ℝ) {g : Fin N → MvPolynomial (Fin n) ℝ} {K : ℝ}
    (hball : HasBallConstraint g K) :
    compactExtremeValue f (homogenizedInitialSet g) =
      boundedCostExtremeValue f (semialgebraicSet g) := by
  rw [compactExtremeValue_eq_sSup_isFiniteTrajectory f
    (homogenizedInitialSet_subset_poincareHemisphere g)]
  exact sSup_poincarePolyField_homogenizedInitialSet_eq_boundedCostExtremeValue f hball

/-! ### Part 3: Exact Bisection Procedure and Convergence to the Extreme Value -/

private def IsBisectChoice (ab ab' : ℝ × ℝ) : Prop :=
  ab' = ((ab.1 + ab.2) / 2, ab.2) ∨ ab' = (ab.1, (ab.1 + ab.2) / 2)

private lemma bisect_width_of_isBisectChoice {u : ℕ → ℝ × ℝ} {rLow rHigh : ℝ}
    (hu0 : u 0 = (rLow, rHigh)) (hstep : ∀ j, IsBisectChoice (u j) (u (j + 1))) (j : ℕ) :
    (u j).2 - (u j).1 = (rHigh - rLow) / (2 : ℝ) ^ j := by
  induction j with
  | zero => simp [hu0]
  | succ j ih =>
    rcases hstep j with h | h <;>
      (rw [h]; calc _ = ((u j).2 - (u j).1) / 2 := by ring
        _ = (rHigh - rLow) / (2 : ℝ) ^ (j + 1) := by rw [ih, div_div, pow_succ])

private lemma bisect_props_of_isBisectChoice {u : ℕ → ℝ × ℝ} {rLow rHigh : ℝ} (hr : rLow ≤ rHigh)
    (hu0 : u 0 = (rLow, rHigh)) (hstep : ∀ j, IsBisectChoice (u j) (u (j + 1))) :
    Monotone (fun j ↦ (u j).1) ∧ Antitone (fun j ↦ (u j).2) ∧
      ∀ j, rLow ≤ (u j).1 ∧ (u j).1 ≤ (u j).2 ∧ (u j).2 ≤ rHigh := by
  have hle : ∀ j, (u j).1 ≤ (u j).2 := fun j ↦ by
    have hw := bisect_width_of_isBisectChoice hu0 hstep j
    have hnn : 0 ≤ (rHigh - rLow) / (2 : ℝ) ^ j := div_nonneg (sub_nonneg.mpr hr) (by positivity)
    linarith
  have hmono : Monotone (fun j ↦ (u j).1) := monotone_nat_of_le_succ fun j ↦ by
    rcases hstep j with h | h
    · rw [h]; linarith [hle j]
    · rw [h]
  have hanti : Antitone (fun j ↦ (u j).2) := antitone_nat_of_succ_le fun j ↦ by
    rcases hstep j with h | h
    · rw [h]
    · rw [h]; linarith [hle j]
  refine ⟨hmono, hanti, fun j ↦ ?_⟩
  have hm0 : (u 0).1 ≤ (u j).1 := hmono j.zero_le
  have ha0 : (u j).2 ≤ (u 0).2 := hanti j.zero_le
  rw [hu0] at hm0 ha0; exact ⟨hm0, hle j, ha0⟩
private lemma tendsto_div_two_pow_atTop (c : ℝ) :
    Tendsto (fun j : ℕ ↦ c / (2 : ℝ) ^ j) atTop (𝓝 0) := by
  simpa [div_eq_mul_inv, inv_pow] using tendsto_const_nhds.mul
    (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by positivity) (by norm_num))
private lemma tendsto_of_abs_sub_le_div_two_pow {a : ℕ → ℝ} {L c : ℝ}
    (h : ∀ j, |a j - L| ≤ c / (2 : ℝ) ^ j) : Tendsto a atTop (𝓝 L) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (tendsto_div_two_pow_atTop c) (fun _ ↦ norm_nonneg _)
    (fun j ↦ by simpa [Real.norm_eq_abs] using h j)

section ExactBisectionDefs
variable {n : ℕ} (f : Fin n → MvPolynomial (Fin n) ℝ) (Y₀ : Set (EuclideanSpace ℝ (Fin (n + 1))))

/-- Single exact bisection update on `(rMin, rMax)` testing `0 < reachabilityLP f Y₀ α mid`. -/
noncomputable def exactBisectionStep (α : ℝ) (ab : ℝ × ℝ) : ℝ × ℝ :=
  let mid := (ab.1 + ab.2) / 2
  if 0 < reachabilityLP f Y₀ α mid then (mid, ab.2) else (ab.1, mid)
theorem exactBisectionStep_def (α : ℝ) (ab : ℝ × ℝ) :
    exactBisectionStep f Y₀ α ab = (let mid := (ab.1 + ab.2) / 2
      if 0 < reachabilityLP f Y₀ α mid then (mid, ab.2) else (ab.1, mid)) := by rfl
/-- Sequence of intervals `(r_min^j, r_max^j)` generated by iterating `exactBisectionStep`. -/
noncomputable def exactBisectionIter (α rLow rHigh : ℝ) : ℕ → ℝ × ℝ
  | 0 => (rLow, rHigh)
  | j + 1 => exactBisectionStep f Y₀ α (exactBisectionIter α rLow rHigh j)
@[simp] theorem exactBisectionIter_zero (α rLow rHigh : ℝ) :
    exactBisectionIter f Y₀ α rLow rHigh 0 = (rLow, rHigh) := by rfl
@[simp] theorem exactBisectionIter_succ (α rLow rHigh : ℝ) (j : ℕ) :
    exactBisectionIter f Y₀ α rLow rHigh (j + 1) =
      exactBisectionStep f Y₀ α (exactBisectionIter f Y₀ α rLow rHigh j) := by rfl
theorem exactBisectionIter_eq_iterate (α rLow rHigh : ℝ) (j : ℕ) :
    exactBisectionIter f Y₀ α rLow rHigh j = (exactBisectionStep f Y₀ α)^[j] (rLow, rHigh) := by
  induction j with | zero => rfl | succ j ih =>
    rw [exactBisectionIter_succ, Function.iterate_succ_apply', ih]
private lemma isBisectChoice_exactBisectionIter (α rLow rHigh : ℝ) (j : ℕ) :
    IsBisectChoice (exactBisectionIter f Y₀ α rLow rHigh j)
      (exactBisectionIter f Y₀ α rLow rHigh (j + 1)) := by
  rw [exactBisectionIter_succ, exactBisectionStep_def]; dsimp only
  split_ifs <;> [exact Or.inl rfl; exact Or.inr rfl]
/-- Exact geometric bracket width `(r_max^j - r_min^j) = (rHigh - rLow) / 2^j`. -/
theorem exactBisectionIter_width (α rLow rHigh : ℝ) (j : ℕ) :
    (exactBisectionIter f Y₀ α rLow rHigh j).2 - (exactBisectionIter f Y₀ α rLow rHigh j).1 =
      (rHigh - rLow) / (2 : ℝ) ^ j :=
  bisect_width_of_isBisectChoice rfl (isBisectChoice_exactBisectionIter f Y₀ α rLow rHigh) j
/-- Monotonicity, antitonicity, and nested bracket bounds for `exactBisectionIter`. -/
theorem exactBisectionIter_bounds (α : ℝ) {rLow rHigh : ℝ} (hr : rLow ≤ rHigh) :
    Monotone (fun j ↦ (exactBisectionIter f Y₀ α rLow rHigh j).1) ∧
      Antitone (fun j ↦ (exactBisectionIter f Y₀ α rLow rHigh j).2) ∧
      ∀ j, rLow ≤ (exactBisectionIter f Y₀ α rLow rHigh j).1 ∧
        (exactBisectionIter f Y₀ α rLow rHigh j).1 ≤ (exactBisectionIter f Y₀ α rLow rHigh j).2 ∧
        (exactBisectionIter f Y₀ α rLow rHigh j).2 ≤ rHigh :=
  bisect_props_of_isBisectChoice hr rfl (isBisectChoice_exactBisectionIter f Y₀ α rLow rHigh)
/-- Supremum `r⋆ = sup {r ∈ [rLow, rHigh) | 0 < reachabilityLP f Y₀ α r}` of reachable levels. -/
noncomputable def bisectionSupremum (α rLow rHigh : ℝ) : ℝ :=
  sSup {r ∈ Set.Ico rLow rHigh | 0 < reachabilityLP f Y₀ α r}
theorem bisectionSupremum_def (α rLow rHigh : ℝ) :
    bisectionSupremum f Y₀ α rLow rHigh =
      sSup {r ∈ Set.Ico rLow rHigh | 0 < reachabilityLP f Y₀ α r} := by rfl
private lemma bddAbove_bisectionSupremum_set (α rLow rHigh : ℝ) :
    BddAbove {r ∈ Set.Ico rLow rHigh | 0 < reachabilityLP f Y₀ α r} :=
  ⟨rHigh, fun _ hr ↦ hr.1.2.le⟩
end ExactBisectionDefs

section ExactBisectionConvergence
variable {n : ℕ} {f : Fin n → MvPolynomial (Fin n) ℝ} {Y₀ : Set (EuclideanSpace ℝ (Fin (n + 1)))}

@[simp] theorem exactBisectionStep_of_pos {α : ℝ} {ab : ℝ × ℝ}
    (h : 0 < reachabilityLP f Y₀ α ((ab.1 + ab.2) / 2)) :
    exactBisectionStep f Y₀ α ab = ((ab.1 + ab.2) / 2, ab.2) := by
  rw [exactBisectionStep_def]; simp [h]
@[simp] theorem exactBisectionStep_of_not_pos {α : ℝ} {ab : ℝ × ℝ}
    (h : ¬ 0 < reachabilityLP f Y₀ α ((ab.1 + ab.2) / 2)) :
    exactBisectionStep f Y₀ α ab = (ab.1, (ab.1 + ab.2) / 2) := by
  rw [exactBisectionStep_def]; simp [h]

/-- Invariants of `exactBisectionIter` at every iteration `j`: `0 < reachabilityLP f Y₀ α r_min^j`,
`reachabilityLP f Y₀ α r_max^j = 0`, and `r_min^j ≤ bisectionSupremum ≤ r_max^j`. -/
theorem exactBisectionIter_invariants (hY₀_sub : Y₀ ⊆ poincareHemisphere n) {α : ℝ} (hα : 0 < α)
    {rLow rHigh : ℝ} (hrLow : 0 ≤ rLow) (hrlt : rLow < rHigh)
    (hβLow : 0 < reachabilityLP f Y₀ α rLow) (hβHigh : reachabilityLP f Y₀ α rHigh = 0) (j : ℕ) :
    0 < reachabilityLP f Y₀ α (exactBisectionIter f Y₀ α rLow rHigh j).1 ∧
      reachabilityLP f Y₀ α (exactBisectionIter f Y₀ α rLow rHigh j).2 = 0 ∧
      (exactBisectionIter f Y₀ α rLow rHigh j).1 ≤ bisectionSupremum f Y₀ α rLow rHigh ∧
      bisectionSupremum f Y₀ α rLow rHigh ≤ (exactBisectionIter f Y₀ α rLow rHigh j).2 := by
  have hY₀ : Y₀.Nonempty := (nonempty_and_lt_one_of_reachabilityLP_pos hβLow).1
  have hall := exactBisectionIter_bounds f Y₀ α hrlt.le
  have hreach : ∀ k : ℕ, 0 < reachabilityLP f Y₀ α (exactBisectionIter f Y₀ α rLow rHigh k).1 ∧
      reachabilityLP f Y₀ α (exactBisectionIter f Y₀ α rLow rHigh k).2 = 0 := fun k ↦ by
    induction k with
    | zero => exact ⟨hβLow, hβHigh⟩
    | succ k ih =>
      rw [exactBisectionIter_succ]
      set mid := ((exactBisectionIter f Y₀ α rLow rHigh k).1 +
        (exactBisectionIter f Y₀ α rLow rHigh k).2) / 2
      by_cases hpos : 0 < reachabilityLP f Y₀ α mid
      · rw [exactBisectionStep_of_pos hpos]; exact ⟨hpos, ih.2⟩
      · rw [exactBisectionStep_of_not_pos hpos]; have hbds := hall.2.2 k
        exact ⟨ih.1, le_antisymm (not_lt.mp hpos)
          (reachabilityLP_nonneg f hY₀_sub hY₀ hα (by dsimp [mid]; linarith [hbds.1, hbds.2.1]))⟩
  obtain ⟨hpos_j, hzero_j⟩ := hreach j
  have hbds := hall.2.2 j
  have hw := exactBisectionIter_width f Y₀ α rLow rHigh j
  have hw_pos : 0 < (rHigh - rLow) / (2 : ℝ) ^ j := div_pos (sub_pos.mpr hrlt) (by positivity)
  refine ⟨hpos_j, hzero_j, ?_, ?_⟩
  · rw [bisectionSupremum_def]
    exact le_csSup (bddAbove_bisectionSupremum_set f Y₀ α rLow rHigh)
      ⟨⟨hbds.1, by linarith [hbds.2.2]⟩, hpos_j⟩
  · rw [bisectionSupremum_def]
    refine csSup_le ⟨rLow, ⟨le_rfl, hrlt⟩, hβLow⟩ fun r ⟨_, hr_pos⟩ ↦ ?_
    by_contra hlt; push Not at hlt
    linarith [reachabilityLP_pos_of_le hα (by linarith [hbds.1, hbds.2.1]) hlt.le hr_pos]

/-- Under `0 ≤ rLow < rHigh`, `0 < β(rLow)`, and `β(rHigh) = 0`, `bisectionSupremum` equals the
true compactified extreme value `compactExtremeValue f Y₀`. -/
theorem bisectionSupremum_eq_compactExtremeValue (hY₀_sub : Y₀ ⊆ poincareHemisphere n)
    {α : ℝ} (hα : 0 < α) {rLow rHigh : ℝ} (hrLow : 0 ≤ rLow) (hrlt : rLow < rHigh)
    (hβLow : 0 < reachabilityLP f Y₀ α rLow) (hβHigh : reachabilityLP f Y₀ α rHigh = 0) :
    bisectionSupremum f Y₀ α rLow rHigh = compactExtremeValue f Y₀ := by
  obtain ⟨hY₀, -, hdim⟩ := nonempty_and_lt_one_of_reachabilityLP_pos hβLow
  apply le_antisymm
  · rw [bisectionSupremum_def]
    refine csSup_le ⟨rLow, ⟨le_rfl, hrlt⟩, hβLow⟩ fun r ⟨_, hr_pos⟩ ↦ ?_
    obtain ⟨t, ht, y, hy, -, hge⟩ := exists_admissible_hit_of_reachabilityLP_pos hα hr_pos
    exact hge.trans (le_compactExtremeValue_of_admissible hy
      (by rw [timeInterval_ofReal ht]; exact ⟨ht, le_rfl⟩))
  · have hrLow_le_sup : rLow ≤ bisectionSupremum f Y₀ α rLow rHigh := by
      rw [bisectionSupremum_def]
      exact le_csSup (bddAbove_bisectionSupremum_set f Y₀ α rLow rHigh) ⟨⟨le_rfl, hrlt⟩, hβLow⟩
    have hv_le_rHigh :=
      compactExtremeValue_le_of_reachabilityLP_eq_zero hY₀_sub hY₀ hα (hrLow.trans hrlt.le) hβHigh
    by_contra hnot; push Not at hnot
    let mid := (bisectionSupremum f Y₀ α rLow rHigh + compactExtremeValue f Y₀) / 2
    have hmid_pos : 0 < reachabilityLP f Y₀ α mid :=
      reachabilityLP_pos_of_lt_compactExtremeValue hY₀_sub hY₀ hα (Or.inr (hdim hrLow))
        (by dsimp [mid]; linarith)
    have hmid_le : mid ≤ bisectionSupremum f Y₀ α rLow rHigh := by
      rw [bisectionSupremum_def]
      exact le_csSup (bddAbove_bisectionSupremum_set f Y₀ α rLow rHigh)
        ⟨⟨by dsimp [mid]; linarith, by dsimp [mid]; linarith⟩, hmid_pos⟩
    dsimp [mid] at hmid_le; linarith

/-- Convergence `r_min^j → bisectionSupremum` and `r_max^j → bisectionSupremum` of endpoints. -/
theorem tendsto_exactBisectionIter (hY₀_sub : Y₀ ⊆ poincareHemisphere n) {α : ℝ} (hα : 0 < α)
    {rLow rHigh : ℝ} (hrLow : 0 ≤ rLow) (hrlt : rLow < rHigh)
    (hβLow : 0 < reachabilityLP f Y₀ α rLow) (hβHigh : reachabilityLP f Y₀ α rHigh = 0) :
    Tendsto (fun j ↦ (exactBisectionIter f Y₀ α rLow rHigh j).1) atTop
        (𝓝 (bisectionSupremum f Y₀ α rLow rHigh)) ∧
      Tendsto (fun j ↦ (exactBisectionIter f Y₀ α rLow rHigh j).2) atTop
        (𝓝 (bisectionSupremum f Y₀ α rLow rHigh)) := by
  refine ⟨tendsto_of_abs_sub_le_div_two_pow (c := rHigh - rLow) fun j ↦ ?_,
    tendsto_of_abs_sub_le_div_two_pow (c := rHigh - rLow) fun j ↦ ?_⟩ <;>
  · have hinv := exactBisectionIter_invariants hY₀_sub hα hrLow hrlt hβLow hβHigh j
    rw [← exactBisectionIter_width f Y₀ α rLow rHigh j, abs_sub_le_iff]
    exact ⟨by linarith [hinv.2.2.1, hinv.2.2.2], by linarith [hinv.2.2.1, hinv.2.2.2]⟩

/-- **Convergence of Exact Reachability Bisection to the Extreme Value**: for `Y₀ ⊆ ℬ`, `0 < α`,
`0 ≤ rLow < rHigh ≤ 1`, `0 < reachabilityLP f Y₀ α rLow`, and `reachabilityLP f Y₀ α rHigh = 0`,
`r_min^j ↑ r⋆` and `r_max^j ↓ r⋆` with `r⋆ = compactExtremeValue f Y₀`, and every
`r_max^j ∈ [compactExtremeValue f Y₀, 1]` bounds `‖poincareZ (y t)‖ ^ 2` along all admissible
trajectories. -/
theorem bisection_convergence (hY₀_sub : Y₀ ⊆ poincareHemisphere n) {α : ℝ} (hα : 0 < α)
    {rLow rHigh : ℝ} (hrLow : 0 ≤ rLow) (hrlt : rLow < rHigh) (hrHigh : rHigh ≤ 1)
    (hβLow : 0 < reachabilityLP f Y₀ α rLow) (hβHigh : reachabilityLP f Y₀ α rHigh = 0) :
    Monotone (fun j ↦ (exactBisectionIter f Y₀ α rLow rHigh j).1) ∧
      Tendsto (fun j ↦ (exactBisectionIter f Y₀ α rLow rHigh j).1) atTop
        (𝓝 (bisectionSupremum f Y₀ α rLow rHigh)) ∧
      Antitone (fun j ↦ (exactBisectionIter f Y₀ α rLow rHigh j).2) ∧
      Tendsto (fun j ↦ (exactBisectionIter f Y₀ α rLow rHigh j).2) atTop
        (𝓝 (bisectionSupremum f Y₀ α rLow rHigh)) ∧
      bisectionSupremum f Y₀ α rLow rHigh = compactExtremeValue f Y₀ ∧
      ∀ j : ℕ, (exactBisectionIter f Y₀ α rLow rHigh j).2 ∈ Set.Icc (compactExtremeValue f Y₀) 1 ∧
        ∀ (τ : ℝ≥0∞) (y : ℝ → EuclideanSpace ℝ (Fin (n + 1))),
          IsAdmissibleTrajectory (poincareHemisphere n) Y₀ (evalPoincarePolyField f) τ y →
          ∀ t ∈ timeInterval τ,
            ‖poincareZ (y t)‖ ^ 2 ≤ (exactBisectionIter f Y₀ α rLow rHigh j).2 := by
  have heq := bisectionSupremum_eq_compactExtremeValue hY₀_sub hα hrLow hrlt hβLow hβHigh
  have hlim := tendsto_exactBisectionIter hY₀_sub hα hrLow hrlt hβLow hβHigh
  have hall := exactBisectionIter_bounds f Y₀ α hrlt.le
  refine ⟨hall.1, hlim.1, hall.2.1, hlim.2, heq, fun j ↦ ?_⟩
  have hbds := hall.2.2 j
  have hinv := exactBisectionIter_invariants hY₀_sub hα hrLow hrlt hβLow hβHigh j
  exact ⟨⟨heq ▸ hinv.2.2.2, hbds.2.2.trans hrHigh⟩, fun _ _ hy _ ht ↦
    norm_sq_poincareZ_le_of_reachabilityLP_eq_zero hα (by linarith [hbds.1, hbds.2.1])
      hinv.2.1 hy ht⟩
end ExactBisectionConvergence

/-- Identification of `bisectionSupremum` on `homogenizedInitialSet g` with
`boundedCostExtremeValue f (semialgebraicSet g)` under `HasBallConstraint g K`. -/
theorem bisectionSupremum_homogenizedInitialSet_eq_boundedCostExtremeValue {n N : ℕ}
    {f : Fin n → MvPolynomial (Fin n) ℝ} {g : Fin N → MvPolynomial (Fin n) ℝ}
    {K : ℝ} (hball : HasBallConstraint g K) {α : ℝ} (hα : 0 < α)
    {rLow rHigh : ℝ} (hrLow : 0 ≤ rLow) (hrlt : rLow < rHigh)
    (hβLow : 0 < reachabilityLP f (homogenizedInitialSet g) α rLow)
    (hβHigh : reachabilityLP f (homogenizedInitialSet g) α rHigh = 0) :
    bisectionSupremum f (homogenizedInitialSet g) α rLow rHigh =
      boundedCostExtremeValue f (semialgebraicSet g) := by
  rw [bisectionSupremum_eq_compactExtremeValue
      (homogenizedInitialSet_subset_poincareHemisphere g) hα hrLow hrlt hβLow hβHigh,
    compactExtremeValue_homogenizedInitialSet_eq_boundedCostExtremeValue f hball]

/-! ### Part 4: Moment–SOS Reachability Bisection Algorithm and Certified Zero Soundness -/

/-- For every `ε > 0`, `(rMax - rLow) / 2^j ≤ ε` holds for sufficiently large `j : ℕ`. -/
theorem exists_div_two_pow_le (rLow rMax : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ j : ℕ, (rMax - rLow) / (2 : ℝ) ^ j ≤ ε := by
  obtain ⟨j, hj⟩ := ((tendsto_div_two_pow_atTop (rMax - rLow)).eventually (gt_mem_nhds hε)).exists
  exact ⟨j, hj.le⟩

/-- Minimal stopping step count `J` of the inner `while r_max - r_min > ε` loop for `ε > 0`
(returning `0` when `ε ≤ 0`). -/
noncomputable def bisectionStopSteps (rLow rMax ε : ℝ) : ℕ :=
  if hε : 0 < ε then @Nat.find _ (Classical.decPred _) (exists_div_two_pow_le rLow rMax hε) else 0
theorem bisectionStopSteps_def (rLow rMax ε : ℝ) :
    bisectionStopSteps rLow rMax ε = if hε : 0 < ε then
      @Nat.find _ (Classical.decPred _) (exists_div_two_pow_le rLow rMax hε) else 0 := by rfl

section MomentSOSDefs
variable {n N : ℕ} (f : Fin n → MvPolynomial (Fin n) ℝ) (g : Fin N → MvPolynomial (Fin n) ℝ)

/-- Single Moment–SOS bisection update at relaxation order `k` and threshold `δ`. -/
noncomputable def momentSOSBisectionStep (α : ℝ) (k : ℕ) (δ : ℝ) (ab : ℝ × ℝ) : ℝ × ℝ :=
  let mid := (ab.1 + ab.2) / 2
  if δ < momentSOSBound f g α k mid then (mid, ab.2) else (ab.1, mid)
theorem momentSOSBisectionStep_def (α : ℝ) (k : ℕ) (δ : ℝ) (ab : ℝ × ℝ) :
    momentSOSBisectionStep f g α k δ ab = (let mid := (ab.1 + ab.2) / 2
      if δ < momentSOSBound f g α k mid then (mid, ab.2) else (ab.1, mid)) := by rfl

/-- Inner-loop sequence `(r_min^j, r_max^j)` of Moment–SOS bisection intervals at order `k`. -/
noncomputable def momentSOSBisectionIter (α : ℝ) (k : ℕ) (δ rLow rHigh : ℝ) : ℕ → ℝ × ℝ
  | 0 => (rLow, rHigh)
  | j + 1 => momentSOSBisectionStep f g α k δ (momentSOSBisectionIter α k δ rLow rHigh j)
@[simp] theorem momentSOSBisectionIter_zero (α : ℝ) (k : ℕ) (δ rLow rHigh : ℝ) :
    momentSOSBisectionIter f g α k δ rLow rHigh 0 = (rLow, rHigh) := by rfl
@[simp] theorem momentSOSBisectionIter_succ (α : ℝ) (k : ℕ) (δ rLow rHigh : ℝ) (j : ℕ) :
    momentSOSBisectionIter f g α k δ rLow rHigh (j + 1) =
      momentSOSBisectionStep f g α k δ (momentSOSBisectionIter f g α k δ rLow rHigh j) := by rfl
private lemma isBisectChoice_momentSOSBisectionIter (α : ℝ) (k : ℕ) (δ rLow rHigh : ℝ) (j : ℕ) :
    IsBisectChoice (momentSOSBisectionIter f g α k δ rLow rHigh j)
      (momentSOSBisectionIter f g α k δ rLow rHigh (j + 1)) := by
  rw [momentSOSBisectionIter_succ, momentSOSBisectionStep_def]; dsimp only
  split_ifs <;> [exact Or.inl rfl; exact Or.inr rfl]
/-- Exact geometric bracket width `(r_max^j - r_min^j) = (rHigh - rLow) / 2^j`. -/
theorem momentSOSBisectionIter_width (α : ℝ) (k : ℕ) (δ rLow rHigh : ℝ) (j : ℕ) :
    (momentSOSBisectionIter f g α k δ rLow rHigh j).2 -
        (momentSOSBisectionIter f g α k δ rLow rHigh j).1 = (rHigh - rLow) / (2 : ℝ) ^ j :=
  bisect_width_of_isBisectChoice rfl (isBisectChoice_momentSOSBisectionIter f g α k δ rLow rHigh) j
/-- Monotonicity, antitonicity, and nested bracket bounds for `momentSOSBisectionIter`. -/
theorem momentSOSBisectionIter_bounds (α : ℝ) (k : ℕ) (δ : ℝ) {rLow rHigh : ℝ} (hr : rLow ≤ rHigh) :
    Monotone (fun j ↦ (momentSOSBisectionIter f g α k δ rLow rHigh j).1) ∧
      Antitone (fun j ↦ (momentSOSBisectionIter f g α k δ rLow rHigh j).2) ∧
      ∀ j, rLow ≤ (momentSOSBisectionIter f g α k δ rLow rHigh j).1 ∧
        (momentSOSBisectionIter f g α k δ rLow rHigh j).1 ≤
          (momentSOSBisectionIter f g α k δ rLow rHigh j).2 ∧
        (momentSOSBisectionIter f g α k δ rLow rHigh j).2 ≤ rHigh :=
  bisect_props_of_isBisectChoice hr rfl
    (isBisectChoice_momentSOSBisectionIter f g α k δ rLow rHigh)
/-- Finite-step termination of the inner Moment–SOS bisection loop for `ε > 0`. -/
theorem exists_momentSOSBisectionIter_width_le (α : ℝ) (k : ℕ) (δ rLow rHigh : ℝ)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ J : ℕ, (momentSOSBisectionIter f g α k δ rLow rHigh J).2 -
      (momentSOSBisectionIter f g α k δ rLow rHigh J).1 ≤ ε := by
  obtain ⟨J, hJ⟩ := exists_div_two_pow_le rLow rHigh hε
  exact ⟨J, (momentSOSBisectionIter_width f g α k δ rLow rHigh J).trans_le hJ⟩
/-- Exact inner-loop exit and guard characterization at `bisectionStopSteps rLow rHigh ε`
when `0 < ε`. -/
theorem momentSOSBisectionIter_width_bisectionStopSteps (α : ℝ) (k : ℕ) (δ rLow rHigh : ℝ)
    {ε : ℝ} (hε : 0 < ε) :
    (momentSOSBisectionIter f g α k δ rLow rHigh (bisectionStopSteps rLow rHigh ε)).2 -
        (momentSOSBisectionIter f g α k δ rLow rHigh (bisectionStopSteps rLow rHigh ε)).1 ≤ ε ∧
      ∀ i < bisectionStopSteps rLow rHigh ε,
        ε < (momentSOSBisectionIter f g α k δ rLow rHigh i).2 -
          (momentSOSBisectionIter f g α k δ rLow rHigh i).1 := by
  refine ⟨?_, fun i hi ↦ ?_⟩
  · rw [momentSOSBisectionIter_width]; simp only [bisectionStopSteps_def, hε, ↓reduceDIte]
    exact @Nat.find_spec _ (Classical.decPred _) (exists_div_two_pow_le rLow rHigh hε)
  · rw [momentSOSBisectionIter_width]; simp only [bisectionStopSteps_def, hε, ↓reduceDIte] at hi
    exact not_le.mp
      (@Nat.find_min _ (Classical.decPred _) (exists_div_two_pow_le rLow rHigh hε) i hi)
/-- Warm-started outer-loop upper-bound sequence across relaxation orders `k₀, k₀ + 1, …`. -/
noncomputable def momentSOSOuterUpperBound (α : ℝ) (k₀ : ℕ) (δ ε rLow rHigh : ℝ) : ℕ → ℝ
  | 0 => rHigh
  | m + 1 =>
    let rMax := momentSOSOuterUpperBound α k₀ δ ε rLow rHigh m
    (momentSOSBisectionIter f g α (k₀ + m) δ rLow rMax (bisectionStopSteps rLow rMax ε)).2
@[simp] theorem momentSOSOuterUpperBound_zero (α : ℝ) (k₀ : ℕ) (δ ε rLow rHigh : ℝ) :
    momentSOSOuterUpperBound f g α k₀ δ ε rLow rHigh 0 = rHigh := by rfl
@[simp] theorem momentSOSOuterUpperBound_succ (α : ℝ) (k₀ : ℕ) (δ ε rLow rHigh : ℝ) (m : ℕ) :
    momentSOSOuterUpperBound f g α k₀ δ ε rLow rHigh (m + 1) =
      (momentSOSBisectionIter f g α (k₀ + m) δ rLow
        (momentSOSOuterUpperBound f g α k₀ δ ε rLow rHigh m)
        (bisectionStopSteps rLow (momentSOSOuterUpperBound f g α k₀ δ ε rLow rHigh m) ε)).2 := by
  rfl
end MomentSOSDefs

section CertifiedMomentSOS
variable {n N : ℕ} {f : Fin n → MvPolynomial (Fin n) ℝ} {g : Fin N → MvPolynomial (Fin n) ℝ}

@[simp] theorem momentSOSBisectionStep_of_gt {α : ℝ} {k : ℕ} {δ : ℝ} {ab : ℝ × ℝ}
    (h : δ < momentSOSBound f g α k ((ab.1 + ab.2) / 2)) :
    momentSOSBisectionStep f g α k δ ab = ((ab.1 + ab.2) / 2, ab.2) := by
  rw [momentSOSBisectionStep_def]; simp [h]
@[simp] theorem momentSOSBisectionStep_of_not_gt {α : ℝ} {k : ℕ} {δ : ℝ} {ab : ℝ × ℝ}
    (h : ¬ δ < momentSOSBound f g α k ((ab.1 + ab.2) / 2)) :
    momentSOSBisectionStep f g α k δ ab = (ab.1, (ab.1 + ab.2) / 2) := by
  rw [momentSOSBisectionStep_def]; simp [h]
private theorem nonempty_homogenizedInitialSet_of_ball {K : ℝ} (hball : HasBallConstraint g K)
    (hX₀ : (semialgebraicSet g).Nonempty) : (homogenizedInitialSet g).Nonempty := by
  obtain ⟨x₀, hx₀⟩ := hX₀; refine ⟨poincareLift x₀, ?_⟩
  rw [← poincareInitialLift_eq_homogenizedInitialSet hball, mem_poincareInitialLift_iff]
  exact ⟨x₀, hx₀, rfl⟩
private theorem momentSOSOuterUpperBound_mem_Icc_and_antitone
    (α : ℝ) (k₀ : ℕ) (δ ε : ℝ) {rLow rHigh : ℝ} (hr : rLow ≤ rHigh) :
    (∀ m : ℕ, momentSOSOuterUpperBound f g α k₀ δ ε rLow rHigh m ∈ Set.Icc rLow rHigh) ∧
      Antitone (momentSOSOuterUpperBound f g α k₀ δ ε rLow rHigh) := by
  have hstep : ∀ m : ℕ, rLow ≤ momentSOSOuterUpperBound f g α k₀ δ ε rLow rHigh m ∧
      momentSOSOuterUpperBound f g α k₀ δ ε rLow rHigh (m + 1) ≤
        momentSOSOuterUpperBound f g α k₀ δ ε rLow rHigh m := fun m ↦ by
    induction m with
    | zero =>
      rw [momentSOSOuterUpperBound_zero, momentSOSOuterUpperBound_succ,
        momentSOSOuterUpperBound_zero]
      exact ⟨hr, (momentSOSBisectionIter_bounds f g α k₀ δ hr).2.2 _ |>.2.2⟩
    | succ m ih =>
      have hr_m1 : rLow ≤ momentSOSOuterUpperBound f g α k₀ δ ε rLow rHigh (m + 1) := by
        rw [momentSOSOuterUpperBound_succ]
        have hb := (momentSOSBisectionIter_bounds f g α (k₀ + m) δ ih.1).2.2
          (bisectionStopSteps rLow (momentSOSOuterUpperBound f g α k₀ δ ε rLow rHigh m) ε)
        exact hb.1.trans hb.2.1
      rw [momentSOSOuterUpperBound_succ _ _ _ _ _ _ _ _ (m + 1)]
      exact ⟨hr_m1, (momentSOSBisectionIter_bounds f g α (k₀ + (m + 1)) δ hr_m1).2.2 _ |>.2.2⟩
  have hanti : Antitone (momentSOSOuterUpperBound f g α k₀ δ ε rLow rHigh) :=
    antitone_nat_of_succ_le fun m ↦ (hstep m).2
  exact ⟨fun m ↦ ⟨(hstep m).1, (hanti m.zero_le).trans_eq
    (momentSOSOuterUpperBound_zero f g α k₀ δ ε rLow rHigh)⟩, hanti⟩

/-- Primal nonnegativity equivalence: for `0 < α`, `1 ≤ k`, `0 ≤ r`, and nonempty
`homogenizedInitialSet g`, `¬ (0 < momentSOSBound f g α k r) ↔ momentSOSBound f g α k r = 0`. -/
theorem not_pos_momentSOSBound_iff_eq_zero (hY₀ : (homogenizedInitialSet g).Nonempty)
    {α : ℝ} (hα : 0 < α) {k : ℕ} (hk : 1 ≤ k) {r : ℝ} (hr : 0 ≤ r) :
    ¬ 0 < momentSOSBound f g α k r ↔ momentSOSBound f g α k r = 0 :=
  ⟨fun h ↦ le_antisymm (not_lt.mp h) (momentSOSBound_nonneg f hY₀ hα hk hr), fun h ↦ by simp [h]⟩

/-- **Zero-Threshold (`δ = 0`) Inner-Loop Soundness**: when `homogenizedInitialSet g` is nonempty,
`0 < α`, `1 ≤ k`, `0 ≤ rLow ≤ rHigh`, and `reachabilityLP f (homogenizedInitialSet g) α rHigh = 0`,
every inner-loop step `j` satisfies `reachabilityLP = 0` at `r_max^j` and bounds
`compactExtremeValue` and every admissible trajectory. -/
theorem reachabilityLP_snd_momentSOSBisectionIter_eq_zero
    (hY₀ : (homogenizedInitialSet g).Nonempty) {α : ℝ} (hα : 0 < α) {k : ℕ} (hk : 1 ≤ k)
    {rLow rHigh : ℝ} (hrLow : 0 ≤ rLow) (hr : rLow ≤ rHigh)
    (hβHigh : reachabilityLP f (homogenizedInitialSet g) α rHigh = 0) (j : ℕ) :
    reachabilityLP f (homogenizedInitialSet g) α
        (momentSOSBisectionIter f g α k 0 rLow rHigh j).2 = 0 ∧
      compactExtremeValue f (homogenizedInitialSet g) ≤
        (momentSOSBisectionIter f g α k 0 rLow rHigh j).2 ∧
      ∀ (τ : ℝ≥0∞) (y : ℝ → EuclideanSpace ℝ (Fin (n + 1))),
        IsAdmissibleTrajectory (poincareHemisphere n) (homogenizedInitialSet g)
          (evalPoincarePolyField f) τ y →
        ∀ t ∈ timeInterval τ,
          ‖poincareZ (y t)‖ ^ 2 ≤ (momentSOSBisectionIter f g α k 0 rLow rHigh j).2 := by
  have hzero : reachabilityLP f (homogenizedInitialSet g) α
      (momentSOSBisectionIter f g α k 0 rLow rHigh j).2 = 0 := by
    induction j with
    | zero => exact hβHigh
    | succ j ih =>
      rw [momentSOSBisectionIter_succ]
      set mid := ((momentSOSBisectionIter f g α k 0 rLow rHigh j).1 +
        (momentSOSBisectionIter f g α k 0 rLow rHigh j).2) / 2
      by_cases hpos : 0 < momentSOSBound f g α k mid
      · rwa [momentSOSBisectionStep_of_gt hpos]
      · rw [momentSOSBisectionStep_of_not_gt hpos]
        have hb := (momentSOSBisectionIter_bounds f g α k 0 hr).2.2 j
        have hmid_nn : 0 ≤ mid := by dsimp [mid]; linarith [hb.1, hb.2.1]
        exact reachabilityLP_eq_zero_of_momentSOSBound_eq_zero hY₀ hα hk hmid_nn
          ((not_pos_momentSOSBound_iff_eq_zero hY₀ hα hk hmid_nn).mp hpos)
  have hb := (momentSOSBisectionIter_bounds f g α k 0 hr).2.2 j
  have hnn : 0 ≤ (momentSOSBisectionIter f g α k 0 rLow rHigh j).2 := by linarith [hb.1, hb.2.1]
  exact ⟨hzero, compactExtremeValue_le_of_reachabilityLP_eq_zero
      (homogenizedInitialSet_subset_poincareHemisphere g) hY₀ hα hnn hzero,
    fun _ _ hy _ ht ↦ norm_sq_poincareZ_le_of_reachabilityLP_eq_zero hα hnn hzero hy ht⟩
private theorem origExtremeValue_le_of_reachabilityLP_homogenized_eq_zero
    {K : ℝ} (hball : HasBallConstraint g K) (hX₀ : (semialgebraicSet g).Nonempty)
    {α rMax : ℝ} (hα : 0 < α) (hrMax : 0 ≤ rMax)
    (hβ : reachabilityLP f (homogenizedInitialSet g) α rMax = 0) :
    boundedCostExtremeValue f (semialgebraicSet g) ≤ rMax ∧
      (rMax < 1 → origExtremeValue f (semialgebraicSet g) ≤
        ENNReal.ofReal (Real.sqrt (rMax / (1 - rMax)))) := by
  have hY₀ := nonempty_homogenizedInitialSet_of_ball hball hX₀
  have hbc : boundedCostExtremeValue f (semialgebraicSet g) ≤ rMax := by
    rw [← compactExtremeValue_homogenizedInitialSet_eq_boundedCostExtremeValue f hball]
    exact compactExtremeValue_le_of_reachabilityLP_eq_zero
      (homogenizedInitialSet_subset_poincareHemisphere g) hY₀ hα hrMax hβ
  refine ⟨hbc, fun hlt ↦ ?_⟩
  have hm_lt : boundedCostExtremeValue f (semialgebraicSet g) < 1 := hbc.trans_lt hlt
  rw [origExtremeValue_eq_ofReal_sqrt hX₀ hm_lt]
  refine ENNReal.ofReal_le_ofReal (Real.sqrt_le_sqrt ?_)
  rw [div_le_div_iff₀ (sub_pos.mpr hm_lt) (sub_pos.mpr hlt)]; nlinarith
/-- Certified original-coordinate bounds at every zero-threshold (`δ = 0`) inner-loop iterate `j`
under `HasBallConstraint g K`. -/
theorem origExtremeValue_le_of_snd_momentSOSBisectionIter_zero
    {K : ℝ} (hball : HasBallConstraint g K) (hX₀ : (semialgebraicSet g).Nonempty)
    {α : ℝ} (hα : 0 < α) {k : ℕ} (hk : 1 ≤ k) {rLow rHigh : ℝ} (hrLow : 0 ≤ rLow)
    (hr : rLow ≤ rHigh) (hβHigh : reachabilityLP f (homogenizedInitialSet g) α rHigh = 0)
    (j : ℕ) :
    let rMax := (momentSOSBisectionIter f g α k 0 rLow rHigh j).2
    boundedCostExtremeValue f (semialgebraicSet g) ≤ rMax ∧
      (rMax < 1 → origExtremeValue f (semialgebraicSet g) ≤
        ENNReal.ofReal (Real.sqrt (rMax / (1 - rMax)))) := by
  have hY₀ := nonempty_homogenizedInitialSet_of_ball hball hX₀
  have hb := (momentSOSBisectionIter_bounds f g α k 0 hr).2.2 j
  exact origExtremeValue_le_of_reachabilityLP_homogenized_eq_zero hball hX₀ hα
    (by linarith [hb.1, hb.2.1])
    (reachabilityLP_snd_momentSOSBisectionIter_eq_zero hY₀ hα hk hrLow hr hβHigh j).1
/-- **Zero-Threshold (`δ = 0`) Warm-Started Outer-Loop Soundness**: across all outer relaxation
stages `m : ℕ` (`k = k₀ + m` with `1 ≤ k₀`), `momentSOSOuterUpperBound f g α k₀ 0 ε rLow rHigh` is
antitone, preserves `reachabilityLP = 0`, and certifies upper bounds on `compactExtremeValue` and
every admissible trajectory. -/
theorem momentSOSOuterUpperBound_zero_soundness (hY₀ : (homogenizedInitialSet g).Nonempty)
    {α : ℝ} (hα : 0 < α) {k₀ : ℕ} (hk₀ : 1 ≤ k₀) (ε : ℝ) {rLow rHigh : ℝ} (hrLow : 0 ≤ rLow)
    (hr : rLow ≤ rHigh) (hβHigh : reachabilityLP f (homogenizedInitialSet g) α rHigh = 0) :
    Antitone (momentSOSOuterUpperBound f g α k₀ 0 ε rLow rHigh) ∧
      ∀ m : ℕ,
        reachabilityLP f (homogenizedInitialSet g) α
          (momentSOSOuterUpperBound f g α k₀ 0 ε rLow rHigh m) = 0 ∧
        compactExtremeValue f (homogenizedInitialSet g) ≤
          momentSOSOuterUpperBound f g α k₀ 0 ε rLow rHigh m ∧
        ∀ (τ : ℝ≥0∞) (y : ℝ → EuclideanSpace ℝ (Fin (n + 1))),
          IsAdmissibleTrajectory (poincareHemisphere n) (homogenizedInitialSet g)
            (evalPoincarePolyField f) τ y →
          ∀ t ∈ timeInterval τ,
            ‖poincareZ (y t)‖ ^ 2 ≤ momentSOSOuterUpperBound f g α k₀ 0 ε rLow rHigh m := by
  obtain ⟨hmem, hanti⟩ :=
    momentSOSOuterUpperBound_mem_Icc_and_antitone (f := f) (g := g) α k₀ 0 ε hr
  have hzero : ∀ m : ℕ, reachabilityLP f (homogenizedInitialSet g) α
      (momentSOSOuterUpperBound f g α k₀ 0 ε rLow rHigh m) = 0 := fun m ↦ by
    induction m with
    | zero => exact hβHigh
    | succ m ih =>
      rw [momentSOSOuterUpperBound_succ]
      exact (reachabilityLP_snd_momentSOSBisectionIter_eq_zero hY₀ hα (by omega) hrLow
        (hmem m).1 ih _).1
  exact ⟨hanti, fun m ↦ ⟨hzero m,
    compactExtremeValue_le_of_reachabilityLP_eq_zero
      (homogenizedInitialSet_subset_poincareHemisphere g) hY₀ hα
      (hrLow.trans (hmem m).1) (hzero m),
    fun _ _ hy _ ht ↦ norm_sq_poincareZ_le_of_reachabilityLP_eq_zero hα
      (hrLow.trans (hmem m).1) (hzero m) hy ht⟩⟩
/-- Certified original-coordinate bounds from zero-threshold (`δ = 0`) warm-started Moment–SOS
bisection starting from `rHigh = 1` under `HasBallConstraint g K`. -/
theorem origExtremeValue_le_of_momentSOSOuterUpperBound_zero
    {K : ℝ} (hball : HasBallConstraint g K) (hX₀ : (semialgebraicSet g).Nonempty)
    {α : ℝ} (hα : 0 < α) {k₀ : ℕ} (hk₀ : 1 ≤ k₀) (ε : ℝ)
    {rLow : ℝ} (hrLow : 0 ≤ rLow) (hr1 : rLow ≤ 1) (m : ℕ) :
    let rMax := momentSOSOuterUpperBound f g α k₀ 0 ε rLow 1 m
    boundedCostExtremeValue f (semialgebraicSet g) ≤ rMax ∧
      (rMax < 1 → origExtremeValue f (semialgebraicSet g) ≤
        ENNReal.ofReal (Real.sqrt (rMax / (1 - rMax)))) := by
  have hY₀ := nonempty_homogenizedInitialSet_of_ball hball hX₀
  have hβ1 : reachabilityLP f (homogenizedInitialSet g) α 1 = 0 :=
    reachabilityLP_eq_zero_of_one_le f (homogenizedInitialSet_subset_poincareHemisphere g)
      hY₀ hα le_rfl
  obtain ⟨hmem, -⟩ := momentSOSOuterUpperBound_mem_Icc_and_antitone (f := f) (g := g) α k₀ 0 ε hr1
  obtain ⟨-, hstage⟩ := momentSOSOuterUpperBound_zero_soundness hY₀ hα hk₀ ε hrLow hr1 hβ1
  exact origExtremeValue_le_of_reachabilityLP_homogenized_eq_zero hball hX₀ hα
    (hrLow.trans (hmem m).1) (hstage m).1
end CertifiedMomentSOS

end Papers.arxiv_2609_30821
