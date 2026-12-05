module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cornel Pintea, "Convex and quasiconvex
   truncations of nonconvex functions", arXiv:2603.03516 (v1), https://arxiv.org/abs/2603.03516v1.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_03516.CassiniOval
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.FinCases

/-!
# Cassini--Bernoulli Valence Bounds, Lemniscate Lobes, and Quasiconvexity

This module formalizes the Cassini--Bernoulli results of Section 5 of Cornel Pintea,
"Convex and quasiconvex truncations of nonconvex functions" (`arXiv:2603.03516v1`),
under standard Lean axioms.

For `a ≠ 0`, we determine the critical set and cardinality inside `hessPosSet (cassiniFun a)`,
prove that `hessRemainder (cassiniFun a)` splits into two connected components separated by the
vertical axis, deduce the unconditional valence lower bounds
`2 ≤ valence (hessPosSet (cassiniFun a)) (∇ (cassiniFun a))` and
`3 ≤ valence Set.univ (∇ (cassiniFun a))` together with the conditional upper bounds `≤ 3` and
`≤ 4`, and clarify the Hessian determinant sign on `Set.univ \ hessPosSet (cassiniFun a)` (strictly
negative on its interior, zero along `frontier (hessPosSet (cassiniFun a))`, with failure of local
gradient injectivity at `(0, a)`).

We then formalize the open Bernoulli lemniscate lobes `cassiniLobeNeg a` (`C^-`) and
`cassiniLobePos a` (`C^+`), prove that both meet `hessPosSet (cassiniFun a)` and its complement,
derive the exact level-curve formula `‖∇ (cassiniFun a) p‖ ^ 2 = 16 * ‖p‖ ^ 2 * (a ^ 4 + k)` and
its sharp extrema and `k → 0` limits, exhibit explicit rational gradient-collision pairs proving
`2 ≤ valence (cassiniLobePos a) (∇ (cassiniFun a))` and
`2 ≤ valence (cassiniLobeNeg a) (∇ (cassiniFun a))`, establish openness and convexity of `C^±` and
quasiconvexity of `cassiniFun a` on `C^±` via explicit boundary-profile concavity and countable
sublevel exhaustions, and prove nonconvexity of `cassiniFun a` on both lobes.

## Main declarations

* `Papers.arxiv_2603_03516.hessPosSet_inter_criticalSet_cassiniFun`,
  `Papers.arxiv_2603_03516.card_connectedComponents_hessRemainder_cassiniFun`,
  `Papers.arxiv_2603_03516.two_le_valence_gradient_hessPosSet_cassiniFun`,
  `Papers.arxiv_2603_03516.three_le_valence_gradient_cassiniFun`,
  `Papers.arxiv_2603_03516.valence_gradient_hessPosSet_cassiniFun_le_three`,
  `Papers.arxiv_2603_03516.valence_gradient_cassiniFun_le_four`,
  `Papers.arxiv_2603_03516.det_hessianMatrix_cassiniFun_neg_on_interior_compl`,
  `Papers.arxiv_2603_03516.det_hessianMatrix_cassiniFun_eq_zero_on_frontier`,
  `Papers.arxiv_2603_03516.not_injOn_gradient_cassiniFun_ball_zero_param`.
* `Papers.arxiv_2603_03516.cassiniLobeNeg`, `Papers.arxiv_2603_03516.cassiniLobePos`,
  `Papers.arxiv_2603_03516.neg_mem_cassiniLobeNeg_iff`,
  `Papers.arxiv_2603_03516.cassiniLobe_inter_hessPosSet_and_compl_nonempty`.
* `Papers.arxiv_2603_03516.norm_sq_gradient_cassiniFun_axis`,
  `Papers.arxiv_2603_03516.hasDerivAt_norm_sq_gradient_cassiniFun_axis`,
  `Papers.arxiv_2603_03516.norm_sq_gradient_cassiniFun_eq`,
  `Papers.arxiv_2603_03516.norm_sq_gradient_cassiniFun_level_discrepancy`,
  `Papers.arxiv_2603_03516.isMaxOn_and_isMinOn_norm_sq_gradient_cassiniLobeNeg_level`,
  `Papers.arxiv_2603_03516.tendsto_norm_sq_gradient_cassiniLobeNeg_level_zero`,
  `Papers.arxiv_2603_03516.exists_norm_sq_gradient_level_separation`,
  `Papers.arxiv_2603_03516.not_injOn_gradient_cassiniLobePos`,
  `Papers.arxiv_2603_03516.not_injOn_gradient_cassiniLobeNeg`,
  `Papers.arxiv_2603_03516.two_le_valence_gradient_cassiniLobePos`,
  `Papers.arxiv_2603_03516.two_le_valence_gradient_cassiniLobeNeg`.
* `Papers.arxiv_2603_03516.isOpen_cassiniLobeNeg`,
  `Papers.arxiv_2603_03516.isOpen_cassiniLobePos`,
  `Papers.arxiv_2603_03516.cassiniLobeNegStrictSublevel`,
  `Papers.arxiv_2603_03516.cassiniLobePosStrictSublevel`,
  `Papers.arxiv_2603_03516.cassiniLobeNegSublevel`,
  `Papers.arxiv_2603_03516.cassiniLobePosSublevel`,
  `Papers.arxiv_2603_03516.convex_cassiniLobePosSublevel`,
  `Papers.arxiv_2603_03516.convex_cassiniLobeNegSublevel`,
  `Papers.arxiv_2603_03516.convex_cassiniLobePos`,
  `Papers.arxiv_2603_03516.convex_cassiniLobeNeg`,
  `Papers.arxiv_2603_03516.quasiconvexOn_cassiniLobePos`,
  `Papers.arxiv_2603_03516.quasiconvexOn_cassiniLobeNeg`.
* `Papers.arxiv_2603_03516.cassiniFun_axis`,
  `Papers.arxiv_2603_03516.not_convexOn_cassiniLobePos`,
  `Papers.arxiv_2603_03516.not_convexOn_cassiniLobeNeg`.

## Source correspondence

* Section 5, Cassini specialization of equation `eq15.01.2026.2` and complement discussion:
  `hessPosSet_inter_criticalSet_cassiniFun`, `card_connectedComponents_hessRemainder_cassiniFun`,
  `two_le_valence_gradient_hessPosSet_cassiniFun`, `three_le_valence_gradient_cassiniFun`,
  `valence_gradient_hessPosSet_cassiniFun_le_three`, `valence_gradient_cassiniFun_le_four`,
  `interior_compl_hessPosSet_cassiniFun`, `det_hessianMatrix_cassiniFun_neg_on_interior_compl`,
  `det_hessianMatrix_cassiniFun_eq_zero_on_frontier`,
  `not_injOn_gradient_cassiniFun_ball_zero_param`.
* Section 5, Bernoulli lemniscate lobes `C^-` and `C^+`: `cassiniLobeNeg`, `cassiniLobePos`,
  `cassiniLobe_inter_hessPosSet_and_compl_nonempty`.
* Section 5, Remark 5.2: `norm_sq_gradient_cassiniFun_axis`,
  `hasDerivAt_norm_sq_gradient_cassiniFun_axis`, `norm_sq_gradient_cassiniFun_eq`,
  `norm_sq_gradient_cassiniFun_level_discrepancy`,
  `isMaxOn_and_isMinOn_norm_sq_gradient_cassiniLobeNeg_level`,
  `tendsto_norm_sq_gradient_cassiniLobeNeg_level_zero`,
  `nhdsWithin_Ioo_neg_pow_four_zero_neBot`, `exists_norm_sq_gradient_level_separation`,
  `not_injOn_cassiniFun_cassiniLobePos`, `not_injOn_cassiniFun_cassiniLobeNeg`,
  `not_injOn_gradient_cassiniLobePos`, `not_injOn_gradient_cassiniLobeNeg`,
  `two_le_valence_gradient_cassiniLobePos`, `two_le_valence_gradient_cassiniLobeNeg`.
* Section 5, Proposition 5.1 (including equation `eq26.12.2025.1`): `isOpen_cassiniLobeNeg`,
  `isOpen_cassiniLobePos`, `cassiniLobeNegStrictSublevel`, `cassiniLobePosStrictSublevel`,
  `cassiniLobeNegSublevel`, `cassiniLobePosSublevel`, `cassiniLobeNeg_eq_iUnion_strictSublevel`,
  `cassiniLobePos_eq_iUnion_strictSublevel`, `convex_cassiniLobePosSublevel`,
  `convex_cassiniLobeNegSublevel`, `convex_cassiniLobePos`, `convex_cassiniLobeNeg`,
  `quasiconvexOn_cassiniLobePos`, `quasiconvexOn_cassiniLobeNeg`.
* Section 5, Remark 5.3: `cassiniFun_axis`, `hasDerivAt_cassiniFun_axis_second`,
  `not_convexOn_cassiniLobePos`, `not_convexOn_cassiniLobeNeg`.

## Formalization Notes

* Section 5 (`arXiv:2603.03516v1`, lines 667--668): the remark states that the Jacobian (Hessian)
  matrix of `∇ f_a` restricted to `ℝ² \ Hess⁺(f_a)` is everywhere nonsingular, making the
  restriction a local diffeomorphism. Because `Hess⁺(f_a)` is open, its complement
  `ℝ² \ Hess⁺(f_a)` contains `frontier (hessPosSet (cassiniFun a))`, where
  `det (hessianMatrix (cassiniFun a) p) = 0` (`det_hessianMatrix_cassiniFun_eq_zero_on_frontier`);
  moreover, for `0 < a`, `∇ (cassiniFun a)` is not injective on any open ball around
  `(0, a) ∈ ℝ² \ Hess⁺(f_a)` (`not_injOn_gradient_cassiniFun_ball_zero_param`). Strict negativity
  and nonsingularity hold on `interior (Set.univ \ hessPosSet (cassiniFun a))`
  (`det_hessianMatrix_cassiniFun_neg_on_interior_compl`).
* Section 5, Remark 5.2 (`arXiv:2603.03516v1`, lines 695 and 703--704): on a level curve
  `Γ_k = {p ∈ C^- | f_a(p) = k}` with `k ∈ (-a^4, 0)`, the paper writes the limiting factor `a^4`
  in place of `a^4 + k` (resp. `a^4 + c`), giving `16 * a^4 * (a^2 ± √(a^4 + k))` instead of the
  exact values `16 * (a^4 + k) * (a^2 ± √(a^4 + k))` (`norm_sq_gradient_cassiniFun_eq` and
  `norm_sq_gradient_cassiniFun_level_discrepancy` at `a = 1, c = -3/4`, where `6 ≠ 24`). Because
  `a^4 + c → a^4` as `c → 0`, the stated limits `32 * a^6` and `0` as `c → 0⁻` remain unchanged
  (`tendsto_norm_sq_gradient_cassiniLobeNeg_level_zero`).
-/

public section

namespace Papers.arxiv_2603_03516

open Filter InnerProductSpace Set Topology
open scoped Gradient Matrix

/-! ### Cassini valence bounds, remainder components, and Hessian complement boundary -/

section CassiniValenceAndComplement

private lemma continuous_planePoint {α : Type*} [TopologicalSpace α] {f g : α → ℝ}
    (hf : Continuous f) (hg : Continuous g) : Continuous fun x ↦ planePoint (f x) (g x) := by
  simp_rw [planePoint_def]
  exact (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ by fin_cases i <;> assumption)

private lemma cassiniFocus_neg_ne_self {a : ℝ} (ha : a ≠ 0) :
    cassiniFocus (-a) ≠ cassiniFocus a := fun h ↦
  ha (by linarith [show -a = a by simpa using congrArg (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 0) h])

private lemma cassiniFocus_ne_zero {a : ℝ} (ha : a ≠ 0) :
    cassiniFocus a ≠ 0 := fun h ↦
  ha (by simpa using congrArg (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 0) h)

/-- For `a ≠ 0`, `hessPosSet (cassiniFun a) ∩ criticalSet (cassiniFun a)` equals
`{cassiniFocus (-a), cassiniFocus a}` of cardinality `2`, while `criticalSet (cassiniFun a)` has
cardinality `3`. -/
theorem hessPosSet_inter_criticalSet_cassiniFun {a : ℝ} (ha : a ≠ 0) :
    hessPosSet (cassiniFun a) ∩ criticalSet (cassiniFun a) =
      {cassiniFocus (-a), cassiniFocus a} ∧
      (hessPosSet (cassiniFun a) ∩ criticalSet (cassiniFun a)).encard = 2 ∧
      (criticalSet (cassiniFun a)).encard = 3 := by
  obtain ⟨hL, hR⟩ := cassiniFocus_mem_hessPosSet_inter_criticalSet ha
  have h0_not : (0 : EuclideanSpace ℝ (Fin 2)) ∉ hessPosSet (cassiniFun a) :=
    (zero_notMem_hessNonnegSet_cassiniFun ha).2.2
  have hinter : hessPosSet (cassiniFun a) ∩ criticalSet (cassiniFun a) =
      {cassiniFocus (-a), cassiniFocus a} := by
    ext p; rw [Set.mem_inter_iff, criticalSet_cassiniFun ha]
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    refine ⟨?_, ?_⟩
    · rintro ⟨hpH, rfl | rfl | rfl⟩
      · exact Or.inl rfl
      · exact False.elim (h0_not hpH)
      · exact Or.inr rfl
    · rintro (rfl | rfl)
      · exact ⟨hL.1, Or.inl rfl⟩
      · exact ⟨hR.1, Or.inr (Or.inr rfl)⟩
  have hcard2 : ({cassiniFocus (-a), cassiniFocus a} :
      Set (EuclideanSpace ℝ (Fin 2))).encard = 2 :=
    Set.encard_pair (cassiniFocus_neg_ne_self ha)
  have hcard3 : (criticalSet (cassiniFun a)).encard = 3 := by
    rw [criticalSet_cassiniFun ha, Set.encard_insert_of_notMem, Set.encard_pair]
    · norm_num
    · exact (cassiniFocus_ne_zero ha).symm
    · simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
      exact ⟨cassiniFocus_ne_zero (neg_ne_zero.2 ha), cassiniFocus_neg_ne_self ha⟩
  exact ⟨hinter, hinter ▸ hcard2, hcard3⟩

/-- For `a ≠ 0`, `2 ≤ valence (hessPosSet (cassiniFun a)) (∇ (cassiniFun a))`. -/
theorem two_le_valence_gradient_hessPosSet_cassiniFun {a : ℝ} (ha : a ≠ 0) :
    2 ≤ valence (hessPosSet (cassiniFun a)) (∇ (cassiniFun a)) := by
  rw [← (hessPosSet_inter_criticalSet_cassiniFun ha).2.1]
  exact encard_inter_criticalSet_le_valence_gradient (hessPosSet (cassiniFun a)) (cassiniFun a)

/-- For `a ≠ 0`, `3 ≤ valence Set.univ (∇ (cassiniFun a))`. -/
theorem three_le_valence_gradient_cassiniFun {a : ℝ} (ha : a ≠ 0) :
    3 ≤ valence Set.univ (∇ (cassiniFun a)) := by
  rw [← (hessPosSet_inter_criticalSet_cassiniFun ha).2.2]
  exact encard_criticalSet_le_valence_gradient (cassiniFun a)

private lemma mem_hessRemainder_cassiniFun_iff {a : ℝ} {p : EuclideanSpace ℝ (Fin 2)} :
    p ∈ hessRemainder (cassiniFun a) ↔
      p ∈ hessPosSet (cassiniFun a) ∧ cassiniFun a p ≤ 3 * a ^ 4 := by
  rw [mem_hessRemainder_iff, scl_cassiniFun, EReal.coe_lt_coe_iff, not_lt]

private lemma first_coord_ne_zero_of_mem_hessRemainder_cassiniFun {a : ℝ} (ha : a ≠ 0)
    {p : EuclideanSpace ℝ (Fin 2)} (hp : p ∈ hessRemainder (cassiniFun a)) : p 0 ≠ 0 := by
  intro hp0
  obtain ⟨hpH, hple⟩ := mem_hessRemainder_cassiniFun_iff.1 hp
  rw [hessPosSet_cassiniFun ha, Set.mem_ofPred_eq, hp0] at hpH
  rw [cassiniFun_apply, hp0] at hple
  have ha2 : 0 < a ^ 2 := sq_pos_of_ne_zero ha
  have hy_gt : a ^ 2 < (p 1) ^ 2 := by
    have : 0 < (3 * (p 1) ^ 2 + a ^ 2) * ((p 1) ^ 2 - a ^ 2) := by linarith
    nlinarith [sq_nonneg (p 1)]
  have hy_le : (p 1) ^ 2 ≤ a ^ 2 := by
    have : ((p 1) ^ 2 + 3 * a ^ 2) * ((p 1) ^ 2 - a ^ 2) ≤ 0 := by linarith
    nlinarith [sq_nonneg (p 1)]
  linarith

private lemma isPreconnected_pos_hessRemainder_cassiniFun {a : ℝ} (ha : a ≠ 0) :
    IsPreconnected {p ∈ hessRemainder (cassiniFun a) | 0 < p 0} := by
  let S : Set (EuclideanSpace ℝ (Fin 2)) := {p ∈ hessRemainder (cassiniFun a) | 0 < p 0}
  have ha_pos : 0 < |a| := abs_pos.2 ha
  have ha2 : 0 < a ^ 2 := sq_pos_of_ne_zero ha
  let Iaxis : Set ℝ := Set.Ioc (|a| / √3) (√3 * |a|)
  let axisMap : ℝ → EuclideanSpace ℝ (Fin 2) := fun s ↦ planePoint s 0
  have haxis_cont : Continuous axisMap := continuous_planePoint continuous_id continuous_const
  have haxis_sub : axisMap '' Iaxis ⊆ S := by
    rintro _ ⟨s, ⟨hs_gt, hs_le⟩, rfl⟩
    have hs_pos : 0 < s := (div_pos ha_pos (Real.sqrt_pos.2 (by norm_num))).trans hs_gt
    have hs2_gt : a ^ 2 / 3 < s ^ 2 := by
      have h1 : (|a| / √3) ^ 2 < s ^ 2 := pow_lt_pow_left₀ hs_gt (by positivity) two_ne_zero
      rwa [div_pow, sq_abs, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)] at h1
    have hs2_le : s ^ 2 ≤ 3 * a ^ 2 := by
      have h1 : s ^ 2 ≤ (√3 * |a|) ^ 2 := pow_le_pow_left₀ hs_pos.le hs_le 2
      rwa [mul_pow, sq_abs, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)] at h1
    refine ⟨mem_hessRemainder_cassiniFun_iff.2 ⟨?_, ?_⟩, by simpa [axisMap] using hs_pos⟩
    · rw [hessPosSet_cassiniFun ha, Set.mem_ofPred_eq]
      simp only [axisMap, planePoint_apply_zero, planePoint_apply_one]
      nlinarith [mul_pos (show 0 < 3 * s ^ 2 - a ^ 2 by linarith)
        (show 0 < s ^ 2 + a ^ 2 by positivity)]
    · rw [cassiniFun_apply]
      simp only [axisMap, planePoint_apply_zero, planePoint_apply_one]
      nlinarith [mul_nonpos_of_nonpos_of_nonneg (show s ^ 2 - 3 * a ^ 2 ≤ 0 by linarith)
        (show 0 ≤ s ^ 2 + a ^ 2 by positivity)]
  have hp₀_axis : cassiniFocus |a| ∈ axisMap '' Iaxis := by
    refine ⟨|a|, ⟨?_, ?_⟩, (cassiniFocus_def |a|).symm⟩
    · exact div_lt_self ha_pos
        (by rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num))
    · have : 1 ≤ √3 := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by norm_num)
      nlinarith
  have haxis_pre : IsPreconnected (axisMap '' Iaxis) :=
    isPreconnected_Ioc.image axisMap haxis_cont.continuousOn
  have hex : ∀ q ∈ S, ∃ T ⊆ S, cassiniFocus |a| ∈ T ∧ q ∈ T ∧ IsPreconnected T := fun q hq ↦ by
    obtain ⟨hqR, hq0⟩ := hq
    obtain ⟨hqH, hqle⟩ := mem_hessRemainder_cassiniFun_iff.1 hqR
    let r2 : ℝ := (q 0) ^ 2 + (q 1) ^ 2
    have hr2_pos : 0 < r2 := by dsimp [r2]; positivity
    let r : ℝ := √r2
    let arc : ℝ → EuclideanSpace ℝ (Fin 2) :=
      fun t ↦ planePoint (√(r2 - (1 - t) ^ 2 * (q 1) ^ 2)) ((1 - t) * q 1)
    have harc_cont : Continuous arc := continuous_planePoint
      (Real.continuous_sqrt.comp
        (continuous_const.sub (((continuous_const.sub continuous_id).pow 2).mul continuous_const)))
      ((continuous_const.sub continuous_id).mul continuous_const)
    have harc_sub : arc '' Set.Icc 0 1 ⊆ S := by
      rintro _ ⟨t, ⟨ht0, ht1⟩, rfl⟩
      have h1t_le : (1 - t) ^ 2 ≤ 1 := by nlinarith
      have hrad_gt : 0 < r2 - (1 - t) ^ 2 * (q 1) ^ 2 := by
        dsimp [r2]; nlinarith [sq_pos_of_pos hq0, sq_nonneg (q 1)]
      have hx_sq : (arc t 0) ^ 2 = r2 - (1 - t) ^ 2 * (q 1) ^ 2 := by
        dsimp [arc]; rw [planePoint_apply_zero, Real.sq_sqrt hrad_gt.le]
      have hy_sq : (arc t 1) ^ 2 = (1 - t) ^ 2 * (q 1) ^ 2 := by
        dsimp [arc]; rw [planePoint_apply_one]; ring
      have hsum_eq : (arc t 0) ^ 2 + (arc t 1) ^ 2 = r2 := by linarith
      have hdiff_ge : (q 0) ^ 2 - (q 1) ^ 2 ≤ (arc t 0) ^ 2 - (arc t 1) ^ 2 := by
        rw [hx_sq, hy_sq]; dsimp [r2]; nlinarith [sq_nonneg (q 1)]
      refine ⟨mem_hessRemainder_cassiniFun_iff.2 ⟨?_, ?_⟩,
        by simpa [arc] using Real.sqrt_pos.2 hrad_gt⟩
      · rw [hessPosSet_cassiniFun ha, Set.mem_ofPred_eq] at hqH ⊢
        rw [hsum_eq]; change a ^ 4 < 3 * r2 ^ 2 + 2 * a ^ 2 * ((q 0) ^ 2 - (q 1) ^ 2) at hqH
        nlinarith
      · rw [cassiniFun_apply] at hqle ⊢
        rw [hsum_eq]; change r2 ^ 2 - 2 * a ^ 2 * ((q 0) ^ 2 - (q 1) ^ 2) ≤ 3 * a ^ 4 at hqle
        nlinarith
    have harc0 : arc 0 = q := by
      dsimp [arc, r2]
      rw [show (q 0) ^ 2 + (q 1) ^ 2 - (1 - 0) ^ 2 * (q 1) ^ 2 = (q 0) ^ 2 by ring,
        Real.sqrt_sq hq0.le, show (1 - (0 : ℝ)) * q 1 = q 1 by ring, planePoint_eta]
    have harc1 : arc 1 = axisMap r := by dsimp [arc, axisMap, r]; simp
    have hr_Iaxis : r ∈ Iaxis := by
      obtain ⟨hrH, hrle⟩ :=
        mem_hessRemainder_cassiniFun_iff.1 (harc_sub ⟨1, ⟨zero_le_one, le_rfl⟩, harc1⟩).1
      rw [hessPosSet_cassiniFun ha, Set.mem_ofPred_eq] at hrH
      rw [cassiniFun_apply] at hrle
      simp only [axisMap, planePoint_apply_zero, planePoint_apply_one] at hrH hrle
      have hr2_gt : a ^ 2 / 3 < r ^ 2 := by by_contra! hle; nlinarith [sq_nonneg r]
      have hr2_le : r ^ 2 ≤ 3 * a ^ 2 := by by_contra! hgt; nlinarith [sq_nonneg r]
      refine ⟨?_, ?_⟩
      · have hsq_lt : (|a| / √3) ^ 2 < r ^ 2 := by
          rwa [div_pow, sq_abs, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
        exact lt_of_pow_lt_pow_left₀ 2 (Real.sqrt_nonneg r2) hsq_lt
      · have hsq_le : r ^ 2 ≤ (√3 * |a|) ^ 2 := by
          rwa [mul_pow, sq_abs, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
        exact le_of_pow_le_pow_left₀ two_ne_zero (by positivity) hsq_le
    refine ⟨axisMap '' Iaxis ∪ arc '' Set.Icc 0 1, Set.union_subset haxis_sub harc_sub,
      Or.inl hp₀_axis, Or.inr ⟨0, ⟨le_rfl, zero_le_one⟩, harc0⟩, ?_⟩
    exact haxis_pre.union' ⟨axisMap r, ⟨r, hr_Iaxis, rfl⟩, ⟨1, ⟨zero_le_one, le_rfl⟩, harc1⟩⟩
      (isPreconnected_Icc.image arc harc_cont.continuousOn)
  refine isPreconnected_of_forall_pair fun x hx y hy ↦ ?_
  obtain ⟨T₁, hT₁, hp₁, hx₁, hpre₁⟩ := hex x hx
  obtain ⟨T₂, hT₂, hp₂, hy₂, hpre₂⟩ := hex y hy
  exact ⟨T₁ ∪ T₂, Set.union_subset hT₁ hT₂, Or.inl hx₁, Or.inr hy₂,
    hpre₁.union' ⟨cassiniFocus |a|, hp₁, hp₂⟩ hpre₂⟩

/-- For `a ≠ 0`, `hessRemainder (cassiniFun a)` has `2` connected components, separated by the
vertical axis `{p | p 0 = 0}`. -/
theorem card_connectedComponents_hessRemainder_cassiniFun {a : ℝ} (ha : a ≠ 0) :
    ENat.card (ConnectedComponents ↥(hessRemainder (cassiniFun a))) = 2 := by
  let R : Set (EuclideanSpace ℝ (Fin 2)) := hessRemainder (cassiniFun a)
  let Uneg : Set ↥R := {z : ↥R | z.1 0 < 0}
  let Upos : Set ↥R := {z : ↥R | 0 < z.1 0}
  have hproj : Continuous fun z : ↥R ↦ z.1 0 :=
    (EuclideanSpace.proj 0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).continuous.comp
      continuous_subtype_val
  have hUneg_open : IsOpen Uneg := isOpen_lt hproj continuous_const
  have hUpos_open : IsOpen Upos := isOpen_lt continuous_const hproj
  have hpart : ∀ z : ↥R, z ∈ Uneg ∨ z ∈ Upos := fun z ↦ by
    rcases lt_trichotomy (z.1 0) 0 with hlt | heq | hgt
    · exact Or.inl hlt
    · exact False.elim (first_coord_ne_zero_of_mem_hessRemainder_cassiniFun ha z.2 heq)
    · exact Or.inr hgt
  have hUpos_compl : Uposᶜ = Uneg := by
    ext z; simp only [Set.mem_compl_iff, Upos, Uneg, Set.mem_ofPred_eq]
    exact ⟨fun h ↦ (hpart z).resolve_right h, fun h h' ↦ by linarith⟩
  have hUpos_clopen : IsClopen Upos :=
    ⟨isOpen_compl_iff.1 (by rwa [hUpos_compl]), hUpos_open⟩
  have hUneg_clopen : IsClopen Uneg := by rw [← hUpos_compl]; exact hUpos_clopen.compl
  have hneg_R : ∀ {p : EuclideanSpace ℝ (Fin 2)}, p ∈ R → -p ∈ R := fun {p} hpR ↦ by
    obtain ⟨hpH, hple⟩ := mem_hessRemainder_cassiniFun_iff.1 hpR
    refine mem_hessRemainder_cassiniFun_iff.2 ⟨?_, by rwa [cassiniFun_neg]⟩
    rw [hessPosSet_cassiniFun ha, Set.mem_ofPred_eq] at hpH ⊢; simpa using hpH
  have himg_pos : Subtype.val '' Upos = {p ∈ R | 0 < p 0} := by
    ext p; refine ⟨?_, ?_⟩
    · rintro ⟨⟨q, hqR⟩, hq0, rfl⟩; exact ⟨hqR, hq0⟩
    · rintro ⟨hpR, hp0⟩; exact ⟨⟨p, hpR⟩, hp0, rfl⟩
  have himg_neg : Subtype.val '' Uneg = Neg.neg '' {p ∈ R | 0 < p 0} := by
    ext p; refine ⟨?_, ?_⟩
    · rintro ⟨⟨q, hqR⟩, hq0, rfl⟩
      exact ⟨-q, ⟨hneg_R hqR, neg_pos.2 hq0⟩, neg_neg q⟩
    · rintro ⟨q, ⟨hqR, hq0⟩, rfl⟩
      exact ⟨⟨-q, hneg_R hqR⟩, neg_lt_zero.2 hq0, rfl⟩
  have hUpos_pre : IsPreconnected Upos := by
    rw [← Topology.IsInducing.subtypeVal.isPreconnected_image, himg_pos]
    exact isPreconnected_pos_hessRemainder_cassiniFun ha
  have hUneg_pre : IsPreconnected Uneg := by
    rw [← Topology.IsInducing.subtypeVal.isPreconnected_image, himg_neg]
    exact (isPreconnected_pos_hessRemainder_cassiniFun ha).image _ continuous_neg.continuousOn
  have ha_pos : 0 < |a| := abs_pos.2 ha
  have ha2 : 0 < a ^ 2 := sq_pos_of_ne_zero ha
  have hz_pos_R : cassiniFocus |a| ∈ R := by
    have hsq : |a| ^ 2 = a ^ 2 := sq_abs a
    refine mem_hessRemainder_cassiniFun_iff.2 ⟨?_, ?_⟩
    · rw [hessPosSet_cassiniFun ha, Set.mem_ofPred_eq]
      simp only [cassiniFocus_apply_zero, cassiniFocus_apply_one, hsq]; nlinarith
    · rw [cassiniFun_apply]
      simp only [cassiniFocus_apply_zero, cassiniFocus_apply_one, hsq]; nlinarith
  have hz_neg_R : cassiniFocus (-|a|) ∈ R := by
    rw [← neg_cassiniFocus]; exact hneg_R hz_pos_R
  let zNeg : ↥R := ⟨cassiniFocus (-|a|), hz_neg_R⟩
  let zPos : ↥R := ⟨cassiniFocus |a|, hz_pos_R⟩
  have hzNeg_mem : zNeg ∈ Uneg := by simp [Uneg, zNeg, ha_pos]
  have hzPos_mem : zPos ∈ Upos := by simp [Upos, zPos, ha_pos]
  have hcc_neg : connectedComponent zNeg = Uneg :=
    Set.Subset.antisymm (hUneg_clopen.connectedComponent_subset hzNeg_mem)
      (hUneg_pre.subset_connectedComponent hzNeg_mem)
  have hcc_pos : connectedComponent zPos = Upos :=
    Set.Subset.antisymm (hUpos_clopen.connectedComponent_subset hzPos_mem)
      (hUpos_pre.subset_connectedComponent hzPos_mem)
  let f : Bool → ConnectedComponents ↥R := fun b ↦
    if b then ConnectedComponents.mk zPos else ConnectedComponents.mk zNeg
  have hf_bij : Function.Bijective f := by
    refine ⟨fun b₁ b₂ heq ↦ ?_, fun c ↦ ?_⟩
    · cases b₁ <;> cases b₂
      · rfl
      · exfalso
        have hmem : zPos ∈ Uneg := by
          rw [← hcc_neg, ConnectedComponents.coe_eq_coe.1 heq]; exact mem_connectedComponent
        have hlt : |a| < 0 := by simpa [Uneg, zPos] using hmem
        linarith
      · exfalso
        have hmem : zPos ∈ Uneg := by
          rw [← hcc_neg, ← ConnectedComponents.coe_eq_coe.1 heq]; exact mem_connectedComponent
        have hlt : |a| < 0 := by simpa [Uneg, zPos] using hmem
        linarith
      · rfl
    · obtain ⟨z, rfl⟩ := ConnectedComponents.surjective_coe c
      rcases hpart z with hz | hz
      · exact ⟨false, ConnectedComponents.coe_eq_coe.2 (connectedComponent_eq (hcc_neg.symm ▸ hz))⟩
      · exact ⟨true, ConnectedComponents.coe_eq_coe.2 (connectedComponent_eq (hcc_pos.symm ▸ hz))⟩
  rw [← ENat.card_congr (Equiv.ofBijective f hf_bij)]
  simp

/-- Conditional upper bound `valence (hessPosSet (cassiniFun a)) (∇ (cassiniFun a)) ≤ 3` (`a ≠ 0`)
when `∇ (cassiniFun a)` is injective on each of the two connected components of
`↥(hessRemainder (cassiniFun a))`. -/
theorem valence_gradient_hessPosSet_cassiniFun_le_three {a : ℝ} (ha : a ≠ 0)
    (hcomp : ∀ c : ConnectedComponents ↥(hessRemainder (cassiniFun a)),
      Set.InjOn (fun z : ↥(hessRemainder (cassiniFun a)) ↦ ∇ (cassiniFun a) z.1)
        (ConnectedComponents.mk ⁻¹' {c})) :
    valence (hessPosSet (cassiniFun a)) (∇ (cassiniFun a)) ≤ 3 := by
  have hle := (valence_gradient_hessPosSet_le_add_one_of_injOn_components
    ((contDiff_cassiniFun a).of_le le_top) (isTruncatedConvex_cassiniFun a)
    (sql_eq_scl_eq_hMax_cassiniFun a).2.2.2 hcomp).2
  rw [card_connectedComponents_hessRemainder_cassiniFun ha] at hle
  exact hle.trans (by norm_num)

/-- Conditional global valence bound: if
`valence (hessPosSet (cassiniFun a)) (∇ (cassiniFun a)) ≤ 3` and `∇ (cassiniFun a)` is injective on
`Set.univ \ hessPosSet (cassiniFun a)`, then `valence Set.univ (∇ (cassiniFun a)) ≤ 4`. -/
theorem valence_gradient_cassiniFun_le_four {a : ℝ}
    (hH : valence (hessPosSet (cassiniFun a)) (∇ (cassiniFun a)) ≤ 3)
    (hC : Set.InjOn (∇ (cassiniFun a)) (Set.univ \ hessPosSet (cassiniFun a))) :
    valence Set.univ (∇ (cassiniFun a)) ≤ 4 := by
  have huniv : (Set.univ : Set (EuclideanSpace ℝ (Fin 2))) =
      hessPosSet (cassiniFun a) ∪ (Set.univ \ hessPosSet (cassiniFun a)) :=
    (Set.union_sdiff_self.trans (Set.union_univ _)).symm
  calc valence Set.univ (∇ (cassiniFun a))
      = valence (hessPosSet (cassiniFun a) ∪ (Set.univ \ hessPosSet (cassiniFun a)))
          (∇ (cassiniFun a)) := by rw [← huniv]
    _ ≤ valence (hessPosSet (cassiniFun a)) (∇ (cassiniFun a)) +
          valence (Set.univ \ hessPosSet (cassiniFun a)) (∇ (cassiniFun a)) :=
        valence_union_le _ _ _
    _ ≤ 3 + 1 := add_le_add hH (valence_le_one_iff_injOn.2 hC)
    _ = 4 := by norm_num

/-- For `a ≠ 0`, `interior (Set.univ \ hessPosSet (cassiniFun a))` is the strict sublevel locus
`{p | 3 * ((p 0) ^ 2 + (p 1) ^ 2) ^ 2 + 2 * a ^ 2 * ((p 0) ^ 2 - (p 1) ^ 2) < a ^ 4}`. -/
theorem interior_compl_hessPosSet_cassiniFun {a : ℝ} (ha : a ≠ 0) :
    interior (Set.univ \ hessPosSet (cassiniFun a)) =
      {p : EuclideanSpace ℝ (Fin 2) |
        3 * ((p 0) ^ 2 + (p 1) ^ 2) ^ 2 + 2 * a ^ 2 * ((p 0) ^ 2 - (p 1) ^ 2) < a ^ 4} := by
  rw [← Set.compl_eq_univ_sdiff, interior_compl, closure_eq_self_union_frontier,
    frontier_hessPosSet_cassiniFun ha, hessPosSet_cassiniFun ha]
  ext p
  simp only [Set.mem_compl_iff, Set.mem_union, Set.mem_ofPred_eq]
  constructor
  · intro h; push Not at h; exact lt_of_le_of_ne h.1 h.2
  · intro h; push Not; exact ⟨h.le, h.ne⟩

/-- On `interior (Set.univ \ hessPosSet (cassiniFun a))` (`a ≠ 0`), characterized by
`3 * ((p 0) ^ 2 + (p 1) ^ 2) ^ 2 + 2 * a ^ 2 * ((p 0) ^ 2 - (p 1) ^ 2) < a ^ 4`, the `2 × 2`
Hessian determinant of `cassiniFun a` is strictly negative (and hence nonzero). -/
theorem det_hessianMatrix_cassiniFun_neg_on_interior_compl {a : ℝ} (ha : a ≠ 0) :
    interior (Set.univ \ hessPosSet (cassiniFun a)) =
      {p : EuclideanSpace ℝ (Fin 2) |
        3 * ((p 0) ^ 2 + (p 1) ^ 2) ^ 2 + 2 * a ^ 2 * ((p 0) ^ 2 - (p 1) ^ 2) < a ^ 4} ∧
    ∀ p ∈ interior (Set.univ \ hessPosSet (cassiniFun a)),
      (hessianMatrix (cassiniFun a) p).det < 0 ∧ (hessianMatrix (cassiniFun a) p).det ≠ 0 := by
  have hint := interior_compl_hessPosSet_cassiniFun ha
  refine ⟨hint, fun p hp ↦ ?_⟩
  rw [hint, Set.mem_ofPred_eq] at hp
  have hneg : (hessianMatrix (cassiniFun a) p).det < 0 := by
    rw [det_hessianMatrix_cassiniFun]; linarith
  exact ⟨hneg, hneg.ne⟩

/-- For `0 < a` and every `r > 0`, `∇ (cassiniFun a)` is not injective on
`Metric.ball (planePoint 0 a) r`, witnessed by `cassiniCollisionPoint a c (±1)` as `c → 3 * a ^ 4`
from below. -/
theorem not_injOn_gradient_cassiniFun_ball_zero_param {a : ℝ} (ha : 0 < a) {r : ℝ} (hr : 0 < r) :
    ¬ Set.InjOn (∇ (cassiniFun a)) (Metric.ball (planePoint 0 a) r) := by
  intro hinj
  have ha2 : 0 < a ^ 2 := sq_pos_of_pos ha
  have ha4 : 0 < a ^ 4 := by positivity
  let δ : ℝ := min (a ^ 4) (a ^ 2 * r ^ 2)
  have hδ_pos : 0 < δ := lt_min ha4 (by positivity)
  let c : ℝ := 3 * a ^ 4 - δ
  have hc_Ico : c ∈ Set.Ico (-a ^ 4) (3 * a ^ 4) :=
    ⟨by dsimp [c]; linarith [min_le_left (a ^ 4) (a ^ 2 * r ^ 2)], by dsimp [c]; linarith⟩
  have hball : ∀ s : ℝ, s ^ 2 = 1 →
      cassiniCollisionPoint a c s ∈ Metric.ball (planePoint 0 a) r := by
    intro s hs
    rw [Metric.mem_ball, dist_eq_norm]
    let p := cassiniCollisionPoint a c s
    have hca4_nn : 0 ≤ c + a ^ 4 := by linarith [hc_Ico.1]
    have hsum_sq : (p 0) ^ 2 + (p 1) ^ 2 = a ^ 2 := by
      dsimp [p]
      rw [cassiniCollisionPoint_apply_zero, cassiniCollisionPoint_apply_one, div_pow, div_pow,
        mul_pow, hs, one_mul, Real.sq_sqrt (sub_nonneg.2 hc_Ico.2.le), Real.sq_sqrt hca4_nn]
      field_simp [ha.ne']; ring
    have h2ap1 : 2 * a * p 1 = √(c + a ^ 4) := by
      dsimp [p]; rw [cassiniCollisionPoint_apply_one]; field_simp [ha.ne']
    have hnorm_sq : ‖p - planePoint 0 a‖ ^ 2 = 2 * a ^ 2 - √(c + a ^ 4) := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs,
        sq_abs, PiLp.sub_apply, PiLp.sub_apply, planePoint_apply_zero, planePoint_apply_one]
      linear_combination hsum_sq - h2ap1
    have hconj : (2 * a ^ 2 - √(c + a ^ 4)) * (2 * a ^ 2 + √(c + a ^ 4)) = δ := by
      have hsq : (√(c + a ^ 4)) ^ 2 = c + a ^ 4 := Real.sq_sqrt hca4_nn
      dsimp [c] at hsq ⊢; linear_combination -hsq
    have hden_ge : 2 * a ^ 2 ≤ 2 * a ^ 2 + √(c + a ^ 4) :=
      le_add_of_nonneg_right (Real.sqrt_nonneg _)
    have hnsq_nn : 0 ≤ 2 * a ^ 2 - √(c + a ^ 4) := by rw [← hnorm_sq]; positivity
    have hnsq_lt : ‖p - planePoint 0 a‖ ^ 2 < r ^ 2 := by
      rw [hnorm_sq]
      have h1 : (2 * a ^ 2 - √(c + a ^ 4)) * (2 * a ^ 2) ≤ a ^ 2 * r ^ 2 :=
        (by nlinarith : (2 * a ^ 2 - √(c + a ^ 4)) * (2 * a ^ 2) ≤ δ).trans (min_le_right _ _)
      have h2 : 2 * (2 * a ^ 2 - √(c + a ^ 4)) ≤ r ^ 2 := by nlinarith
      linarith [sq_pos_of_pos hr]
    nlinarith [norm_nonneg (p - planePoint 0 a)]
  obtain ⟨-, -, hne, hg1, hg2⟩ := cassiniCollisionPoint_spec ha.ne' hc_Ico
  exact hne (hinj (hball 1 (by norm_num)) (hball (-1) (by norm_num)) (hg1.trans hg2.symm))

/-- Every point `p ∈ frontier (hessPosSet (cassiniFun a))` (`a ≠ 0`) belongs to
`Set.univ \ hessPosSet (cassiniFun a)` and satisfies `(hessianMatrix (cassiniFun a) p).det = 0`; in
particular `planePoint 0 a ∈ Set.univ \ hessPosSet (cassiniFun a)` has singular Hessian matrix, and
for `0 < a` the gradient `∇ (cassiniFun a)` is not locally injective at `planePoint 0 a`. -/
theorem det_hessianMatrix_cassiniFun_eq_zero_on_frontier {a : ℝ} (ha : a ≠ 0) :
    (∀ p ∈ frontier (hessPosSet (cassiniFun a)),
      p ∈ Set.univ \ hessPosSet (cassiniFun a) ∧ (hessianMatrix (cassiniFun a) p).det = 0) ∧
    planePoint 0 a ∈ frontier (hessPosSet (cassiniFun a)) ∧
    planePoint 0 a ∈ Set.univ \ hessPosSet (cassiniFun a) ∧
    (hessianMatrix (cassiniFun a) (planePoint 0 a)).det = 0 ∧
    (0 < a → ∀ r > 0, ¬ Set.InjOn (∇ (cassiniFun a)) (Metric.ball (planePoint 0 a) r)) := by
  have hfront : ∀ p ∈ frontier (hessPosSet (cassiniFun a)),
      p ∈ Set.univ \ hessPosSet (cassiniFun a) ∧ (hessianMatrix (cassiniFun a) p).det = 0 := by
    intro p hp
    rw [frontier_hessPosSet_cassiniFun ha, Set.mem_ofPred_eq] at hp
    refine ⟨⟨Set.mem_univ p, ?_⟩, ?_⟩
    · rw [hessPosSet_cassiniFun ha, Set.mem_ofPred_eq]; linarith
    · rw [det_hessianMatrix_cassiniFun, hp, sub_self, mul_zero]
  have hp0a_front : planePoint 0 a ∈ frontier (hessPosSet (cassiniFun a)) :=
    (isMaxOn_frontier_hessPosSet_cassiniFun ha).1
  obtain ⟨hp0a_compl, hp0a_det⟩ := hfront (planePoint 0 a) hp0a_front
  exact ⟨hfront, hp0a_front, hp0a_compl, hp0a_det,
    fun ha_pos _ hr ↦ not_injOn_gradient_cassiniFun_ball_zero_param ha_pos hr⟩

end CassiniValenceAndComplement

/-! ### The Bernoulli lemniscate lobes `cassiniLobeNeg` (`C^-`) and `cassiniLobePos` (`C^+`) -/

section CassiniLobeDefs

/-- The left open lobe `C^- = {p | p 0 < 0 ∧ -a ^ 4 ≤ cassiniFun a p ∧ cassiniFun a p < 0}`
bounded by the Bernoulli lemniscate `cassiniFun a p = 0` in the left half-plane. -/
def cassiniLobeNeg (a : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {p | p 0 < 0 ∧ -a ^ 4 ≤ cassiniFun a p ∧ cassiniFun a p < 0}

/-- The right open lobe `C^+ = {p | 0 < p 0 ∧ -a ^ 4 ≤ cassiniFun a p ∧ cassiniFun a p < 0}`
bounded by the Bernoulli lemniscate `cassiniFun a p = 0` in the right half-plane. -/
def cassiniLobePos (a : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {p | 0 < p 0 ∧ -a ^ 4 ≤ cassiniFun a p ∧ cassiniFun a p < 0}

theorem cassiniLobeNeg_def (a : ℝ) :
    cassiniLobeNeg a = {p | p 0 < 0 ∧ -a ^ 4 ≤ cassiniFun a p ∧ cassiniFun a p < 0} := (rfl)

theorem cassiniLobePos_def (a : ℝ) :
    cassiniLobePos a = {p | 0 < p 0 ∧ -a ^ 4 ≤ cassiniFun a p ∧ cassiniFun a p < 0} := (rfl)

@[simp, grind =]
theorem mem_cassiniLobeNeg_iff {a : ℝ} {p : EuclideanSpace ℝ (Fin 2)} :
    p ∈ cassiniLobeNeg a ↔ p 0 < 0 ∧ -a ^ 4 ≤ cassiniFun a p ∧ cassiniFun a p < 0 := Iff.rfl

@[simp, grind =]
theorem mem_cassiniLobePos_iff {a : ℝ} {p : EuclideanSpace ℝ (Fin 2)} :
    p ∈ cassiniLobePos a ↔ 0 < p 0 ∧ -a ^ 4 ≤ cassiniFun a p ∧ cassiniFun a p < 0 := Iff.rfl

/-- Simplified characterization `cassiniLobeNeg a = {p | p 0 < 0 ∧ cassiniFun a p < 0}`. -/
theorem cassiniLobeNeg_eq_setOf (a : ℝ) :
    cassiniLobeNeg a = {p : EuclideanSpace ℝ (Fin 2) | p 0 < 0 ∧ cassiniFun a p < 0} := by
  ext p; simp only [mem_cassiniLobeNeg_iff, Set.mem_ofPred_eq]
  exact ⟨fun ⟨h0, _, hf⟩ ↦ ⟨h0, hf⟩, fun ⟨h0, hf⟩ ↦ ⟨h0, neg_pow_four_le_cassiniFun a p, hf⟩⟩

/-- Simplified characterization `cassiniLobePos a = {p | 0 < p 0 ∧ cassiniFun a p < 0}`. -/
theorem cassiniLobePos_eq_setOf (a : ℝ) :
    cassiniLobePos a = {p : EuclideanSpace ℝ (Fin 2) | 0 < p 0 ∧ cassiniFun a p < 0} := by
  ext p; simp only [mem_cassiniLobePos_iff, Set.mem_ofPred_eq]
  exact ⟨fun ⟨h0, _, hf⟩ ↦ ⟨h0, hf⟩, fun ⟨h0, hf⟩ ↦ ⟨h0, neg_pow_four_le_cassiniFun a p, hf⟩⟩

/-- Central reflection exchanges `cassiniLobeNeg a` and `cassiniLobePos a`. -/
@[grind =]
theorem neg_mem_cassiniLobeNeg_iff {a : ℝ} {p : EuclideanSpace ℝ (Fin 2)} :
    -p ∈ cassiniLobeNeg a ↔ p ∈ cassiniLobePos a := by simp

/-- Central reflection symmetry `-p ∈ cassiniLobePos a ↔ p ∈ cassiniLobeNeg a`. -/
@[grind =]
theorem neg_mem_cassiniLobePos_iff {a : ℝ} {p : EuclideanSpace ℝ (Fin 2)} :
    -p ∈ cassiniLobePos a ↔ p ∈ cassiniLobeNeg a := by simp

/-- Disjointness of `cassiniLobeNeg a` and `cassiniLobePos a`. -/
theorem disjoint_cassiniLobeNeg_cassiniLobePos (a : ℝ) :
    Disjoint (cassiniLobeNeg a) (cassiniLobePos a) :=
  Set.disjoint_left.2 fun _ hneg hpos ↦ (hneg.1.trans hpos.1).false

/-- Decomposition of `{p | cassiniFun a p < 0}` into `cassiniLobeNeg a ∪ cassiniLobePos a`. -/
theorem setOf_cassiniFun_lt_zero_eq_union (a : ℝ) :
    {p : EuclideanSpace ℝ (Fin 2) | cassiniFun a p < 0} =
      cassiniLobeNeg a ∪ cassiniLobePos a := by
  ext p; rw [cassiniLobeNeg_eq_setOf, cassiniLobePos_eq_setOf]
  simp only [Set.mem_union, Set.mem_ofPred_eq]
  refine ⟨fun hp ↦ ?_, fun h ↦ h.elim And.right And.right⟩
  rcases lt_trichotomy (p 0) 0 with hlt | hp0 | hgt
  · exact Or.inl ⟨hlt, hp⟩
  · exfalso; rw [cassiniFun_apply, hp0] at hp
    have hid : ((0 : ℝ) ^ 2 + (p 1) ^ 2) ^ 2 - 2 * a ^ 2 * (0 ^ 2 - (p 1) ^ 2) =
        (p 1) ^ 4 + 2 * a ^ 2 * (p 1) ^ 2 := by ring
    rw [hid] at hp; linarith [show 0 ≤ (p 1) ^ 4 + 2 * a ^ 2 * (p 1) ^ 2 by positivity]
  · exact Or.inr ⟨hgt, hp⟩

/-- For `0 < a`, both `cassiniLobeNeg a` and `cassiniLobePos a` have nonempty intersection with
`hessPosSet (cassiniFun a)` and with `Set.univ \ hessPosSet (cassiniFun a)`. -/
theorem cassiniLobe_inter_hessPosSet_and_compl_nonempty {a : ℝ} (ha : 0 < a) :
    (cassiniLobeNeg a ∩ hessPosSet (cassiniFun a)).Nonempty ∧
      (cassiniLobeNeg a ∩ (Set.univ \ hessPosSet (cassiniFun a))).Nonempty ∧
      (cassiniLobePos a ∩ hessPosSet (cassiniFun a)).Nonempty ∧
      (cassiniLobePos a ∩ (Set.univ \ hessPosSet (cassiniFun a))).Nonempty := by
  have ha4 : 0 < a ^ 4 := by positivity
  obtain ⟨hL, hR⟩ := cassiniFocus_mem_hessPosSet_inter_criticalSet ha.ne'
  have hfocus_pos : cassiniFocus a ∈ cassiniLobePos a := by
    rw [cassiniLobePos_eq_setOf, Set.mem_ofPred_eq, cassiniFocus_apply_zero,
      cassiniFun_cassiniFocus]; exact ⟨ha, by linarith⟩
  have hfocus_neg : cassiniFocus (-a) ∈ cassiniLobeNeg a := by
    rw [← neg_cassiniFocus, neg_mem_cassiniLobeNeg_iff]; exact hfocus_pos
  have hhalf_pos : planePoint (a / 2) 0 ∈ cassiniLobePos a := by
    rw [cassiniLobePos_eq_setOf, Set.mem_ofPred_eq, planePoint_apply_zero, cassiniFun_planePoint]
    exact ⟨by linarith, by linarith⟩
  have hhalf_neg : planePoint (-(a / 2)) 0 ∈ cassiniLobeNeg a := by
    rw [← neg_zero, ← planePoint_neg, neg_mem_cassiniLobeNeg_iff]; exact hhalf_pos
  have hcompl : ∀ s : ℝ, s ^ 2 = 1 →
      planePoint (s * (a / 2)) 0 ∈ Set.univ \ hessPosSet (cassiniFun a) := fun s hs ↦ by
    refine ⟨Set.mem_univ _, ?_⟩
    rw [hessPosSet_cassiniFun ha.ne', Set.mem_ofPred_eq, planePoint_apply_zero,
      planePoint_apply_one, mul_pow, hs, one_mul]; linarith
  exact ⟨⟨cassiniFocus (-a), hfocus_neg, hL.1⟩,
    ⟨planePoint (-(a / 2)) 0, hhalf_neg, by simpa using hcompl (-1) (by norm_num)⟩,
    ⟨cassiniFocus a, hfocus_pos, hR.1⟩,
    ⟨planePoint (a / 2) 0, hhalf_pos, by simpa using hcompl 1 (by norm_num)⟩⟩

end CassiniLobeDefs

/-! ### Gradient norm variation on level curves and lobe valence lower bounds -/

section GradientNormAndLobeValence

/-- Squared gradient norm of `cassiniFun a` along the horizontal axis `(t, 0)`. -/
theorem norm_sq_gradient_cassiniFun_axis (a t : ℝ) :
    ‖∇ (cassiniFun a) (planePoint t 0)‖ ^ 2 = 16 * (t ^ 6 - 2 * a ^ 2 * t ^ 4 + a ^ 4 * t ^ 2) := by
  rw [gradient_cassiniFun, norm_sq_planePoint, planePoint_apply_zero, planePoint_apply_one]; ring

/-- Derivative of `t ↦ ‖∇ (cassiniFun a) (planePoint t 0)‖ ^ 2` along the horizontal axis. -/
theorem hasDerivAt_norm_sq_gradient_cassiniFun_axis (a t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ ‖∇ (cassiniFun a) (planePoint s 0)‖ ^ 2)
      (32 * t * (3 * t ^ 4 - 4 * a ^ 2 * t ^ 2 + a ^ 4)) t := by
  have h6 : HasDerivAt (fun s : ℝ ↦ s ^ 6) (6 * t ^ 5) t := by simpa using hasDerivAt_pow 6 t
  have h4 : HasDerivAt (fun s : ℝ ↦ 2 * a ^ 2 * s ^ 4) (2 * a ^ 2 * (4 * t ^ 3)) t :=
    (hasDerivAt_pow 4 t).const_mul (2 * a ^ 2)
  have h2 : HasDerivAt (fun s : ℝ ↦ a ^ 4 * s ^ 2) (a ^ 4 * (2 * t)) t := by
    simpa using (hasDerivAt_pow 2 t).const_mul (a ^ 4)
  have hcomb : HasDerivAt (fun s : ℝ ↦ s ^ 6 - 2 * a ^ 2 * s ^ 4 + a ^ 4 * s ^ 2)
      (6 * t ^ 5 - 2 * a ^ 2 * (4 * t ^ 3) + a ^ 4 * (2 * t)) t := (h6.sub h4).add h2
  exact ((hcomb.const_mul 16).congr_deriv (by ring)).congr_of_eventuallyEq
    (Eventually.of_forall fun s ↦ norm_sq_gradient_cassiniFun_axis a s)

/-- Exact identity
`‖∇ (cassiniFun a) p‖ ^ 2 = 16 * ((p 0) ^ 2 + (p 1) ^ 2) * (a ^ 4 + cassiniFun a p)` for all
`a : ℝ` and `p : EuclideanSpace ℝ (Fin 2)`. -/
theorem norm_sq_gradient_cassiniFun_eq (a : ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    ‖∇ (cassiniFun a) p‖ ^ 2 = 16 * ((p 0) ^ 2 + (p 1) ^ 2) * (a ^ 4 + cassiniFun a p) := by
  rw [gradient_cassiniFun, norm_sq_planePoint, cassiniFun_apply]; ring

/-- Concrete witness at `a = 1, c = -3 / 4` showing that on the level curve
`Γ_c = {p ∈ cassiniLobeNeg 1 | cassiniFun 1 p = -3 / 4}`, the squared gradient norm at
`(-√(1 ^ 2 + √(1 ^ 4 + c)), 0) = (-√(3 / 2), 0)` is `6` (matching
`16 * (a ^ 4 + c) * (a ^ 2 + √(a ^ 4 + c))`) rather than `16 * a ^ 4 * (a ^ 2 + √(a ^ 4 + c)) = 24`,
and at `(-√(1 / 2), 0)` is `2` rather than `8`. -/
theorem norm_sq_gradient_cassiniFun_level_discrepancy :
    let c : ℝ := -3 / 4
    let pMax : EuclideanSpace ℝ (Fin 2) := planePoint (-√(1 ^ 2 + √(1 ^ 4 + c))) 0
    let pMin : EuclideanSpace ℝ (Fin 2) := planePoint (-√(1 ^ 2 - √(1 ^ 4 + c))) 0
    c ∈ Set.Ioo (-(1 : ℝ) ^ 4) 0 ∧
      pMax ∈ cassiniLobeNeg 1 ∧ cassiniFun 1 pMax = c ∧
      pMin ∈ cassiniLobeNeg 1 ∧ cassiniFun 1 pMin = c ∧
      ‖∇ (cassiniFun 1) pMax‖ ^ 2 = 6 ∧
      16 * (1 : ℝ) ^ 4 * (1 ^ 2 + √(1 ^ 4 + c)) = 24 ∧
      ‖∇ (cassiniFun 1) pMax‖ ^ 2 ≠ 16 * (1 : ℝ) ^ 4 * (1 ^ 2 + √(1 ^ 4 + c)) ∧
      ‖∇ (cassiniFun 1) pMin‖ ^ 2 = 2 ∧
      16 * (1 : ℝ) ^ 4 * (1 ^ 2 - √(1 ^ 4 + c)) = 8 ∧
      ‖∇ (cassiniFun 1) pMin‖ ^ 2 ≠ 16 * (1 : ℝ) ^ 4 * (1 ^ 2 - √(1 ^ 4 + c)) := by
  dsimp only
  have hsqrt_q : √((1 : ℝ) ^ 4 + (-3 / 4)) = 1 / 2 := by
    rw [show (1 : ℝ) ^ 4 + (-3 / 4) = (1 / 2) ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  have hmax_sq : (-√((1 : ℝ) ^ 2 + √(1 ^ 4 + (-3 / 4)))) ^ 2 = 3 / 2 := by
    rw [neg_sq, hsqrt_q, show (1 : ℝ) ^ 2 + 1 / 2 = 3 / 2 by norm_num,
      Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3 / 2)]
  have hmin_sq : (-√((1 : ℝ) ^ 2 - √(1 ^ 4 + (-3 / 4)))) ^ 2 = 1 / 2 := by
    rw [neg_sq, hsqrt_q, show (1 : ℝ) ^ 2 - 1 / 2 = 1 / 2 by norm_num,
      Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  have hfMax :
      cassiniFun 1 (planePoint (-√((1 : ℝ) ^ 2 + √(1 ^ 4 + (-3 / 4)))) 0) = -3 / 4 := by
    rw [cassiniFun_planePoint, hmax_sq]; norm_num
  have hfMin :
      cassiniFun 1 (planePoint (-√((1 : ℝ) ^ 2 - √(1 ^ 4 + (-3 / 4)))) 0) = -3 / 4 := by
    rw [cassiniFun_planePoint, hmin_sq]; norm_num
  have hgMax :
      ‖∇ (cassiniFun 1) (planePoint (-√((1 : ℝ) ^ 2 + √(1 ^ 4 + (-3 / 4)))) 0)‖ ^ 2 = 6 := by
    rw [norm_sq_gradient_cassiniFun_eq, hfMax, planePoint_apply_zero, planePoint_apply_one,
      hmax_sq]; norm_num
  have hgMin :
      ‖∇ (cassiniFun 1) (planePoint (-√((1 : ℝ) ^ 2 - √(1 ^ 4 + (-3 / 4)))) 0)‖ ^ 2 = 2 := by
    rw [norm_sq_gradient_cassiniFun_eq, hfMin, planePoint_apply_zero, planePoint_apply_one,
      hmin_sq]; norm_num
  refine ⟨⟨by norm_num, by norm_num⟩, ?_, hfMax, ?_, hfMin, hgMax, ?_, ?_, hgMin, ?_, ?_⟩
  · rw [cassiniLobeNeg_eq_setOf, Set.mem_ofPred_eq, planePoint_apply_zero, hfMax, hsqrt_q]
    exact ⟨neg_lt_zero.2 (Real.sqrt_pos.2 (by norm_num)), by norm_num⟩
  · rw [cassiniLobeNeg_eq_setOf, Set.mem_ofPred_eq, planePoint_apply_zero, hfMin, hsqrt_q]
    exact ⟨neg_lt_zero.2 (Real.sqrt_pos.2 (by norm_num)), by norm_num⟩
  · rw [hsqrt_q]; norm_num
  · rw [hgMax, hsqrt_q]; norm_num
  · rw [hsqrt_q]; norm_num
  · rw [hgMin, hsqrt_q]; norm_num

/-- Sharp level-curve maximum and minimum of `‖∇ (cassiniFun a) p‖ ^ 2` on
`Γ_k = {p ∈ cassiniLobeNeg a | cassiniFun a p = k}` for `k ∈ (-a ^ 4, 0)`:
`planePoint (-√(a ^ 2 + √(a ^ 4 + k))) 0` attains the maximum
`16 * (a ^ 4 + k) * (a ^ 2 + √(a ^ 4 + k))` and `planePoint (-√(a ^ 2 - √(a ^ 4 + k))) 0` attains
the minimum `16 * (a ^ 4 + k) * (a ^ 2 - √(a ^ 4 + k))`. -/
theorem isMaxOn_and_isMinOn_norm_sq_gradient_cassiniLobeNeg_level {a k : ℝ}
    (hk : k ∈ Set.Ioo (-a ^ 4) 0) :
    let Γ := {p ∈ cassiniLobeNeg a | cassiniFun a p = k}
    let pMax := planePoint (-√(a ^ 2 + √(a ^ 4 + k))) 0
    let pMin := planePoint (-√(a ^ 2 - √(a ^ 4 + k))) 0
    pMax ∈ Γ ∧
      ‖∇ (cassiniFun a) pMax‖ ^ 2 = 16 * (a ^ 4 + k) * (a ^ 2 + √(a ^ 4 + k)) ∧
      IsMaxOn (fun p ↦ ‖∇ (cassiniFun a) p‖ ^ 2) Γ pMax ∧
      pMin ∈ Γ ∧
      ‖∇ (cassiniFun a) pMin‖ ^ 2 = 16 * (a ^ 4 + k) * (a ^ 2 - √(a ^ 4 + k)) ∧
      IsMinOn (fun p ↦ ‖∇ (cassiniFun a) p‖ ^ 2) Γ pMin := by
  intro Γ pMax pMin
  have hk_pos : 0 < a ^ 4 + k := by linarith [hk.1]
  have hs_pos : 0 < √(a ^ 4 + k) := Real.sqrt_pos.2 hk_pos
  have hs_sq : (√(a ^ 4 + k)) ^ 2 = a ^ 4 + k := Real.sq_sqrt hk_pos.le
  have hs_lt_a2 : √(a ^ 4 + k) < a ^ 2 :=
    lt_of_pow_lt_pow_left₀ 2 (sq_nonneg a) (by rw [hs_sq]; linarith [hk.2])
  have hplus_pos : 0 < a ^ 2 + √(a ^ 4 + k) := add_pos_of_nonneg_of_pos (sq_nonneg a) hs_pos
  have hminus_pos : 0 < a ^ 2 - √(a ^ 4 + k) := sub_pos.2 hs_lt_a2
  have hpMax0 : pMax 0 = -√(a ^ 2 + √(a ^ 4 + k)) := planePoint_apply_zero _ _
  have hpMax1 : pMax 1 = 0 := planePoint_apply_one _ _
  have hpMin0 : pMin 0 = -√(a ^ 2 - √(a ^ 4 + k)) := planePoint_apply_zero _ _
  have hpMin1 : pMin 1 = 0 := planePoint_apply_one _ _
  have hpMax_sq : (pMax 0) ^ 2 = a ^ 2 + √(a ^ 4 + k) := by
    rw [hpMax0, neg_sq, Real.sq_sqrt hplus_pos.le]
  have hpMin_sq : (pMin 0) ^ 2 = a ^ 2 - √(a ^ 4 + k) := by
    rw [hpMin0, neg_sq, Real.sq_sqrt hminus_pos.le]
  have hfMax : cassiniFun a pMax = k := by
    rw [cassiniFun_eq_sq_add_sq_sub, hpMax_sq, hpMax1]; linear_combination hs_sq
  have hfMin : cassiniFun a pMin = k := by
    rw [cassiniFun_eq_sq_add_sq_sub, hpMin_sq, hpMin1]; linear_combination hs_sq
  have hpMax_mem : pMax ∈ Γ := ⟨by
    rw [cassiniLobeNeg_eq_setOf, Set.mem_ofPred_eq, hpMax0, hfMax]
    exact ⟨neg_lt_zero.2 (Real.sqrt_pos.2 hplus_pos), hk.2⟩, hfMax⟩
  have hpMin_mem : pMin ∈ Γ := ⟨by
    rw [cassiniLobeNeg_eq_setOf, Set.mem_ofPred_eq, hpMin0, hfMin]
    exact ⟨neg_lt_zero.2 (Real.sqrt_pos.2 hminus_pos), hk.2⟩, hfMin⟩
  have hgMax : ‖∇ (cassiniFun a) pMax‖ ^ 2 = 16 * (a ^ 4 + k) * (a ^ 2 + √(a ^ 4 + k)) := by
    rw [norm_sq_gradient_cassiniFun_eq, hfMax, hpMax_sq, hpMax1]; ring
  have hgMin : ‖∇ (cassiniFun a) pMin‖ ^ 2 = 16 * (a ^ 4 + k) * (a ^ 2 - √(a ^ 4 + k)) := by
    rw [norm_sq_gradient_cassiniFun_eq, hfMin, hpMin_sq, hpMin1]; ring
  have hbounds : ∀ p ∈ Γ,
      a ^ 2 - √(a ^ 4 + k) ≤ (p 0) ^ 2 + (p 1) ^ 2 ∧
        (p 0) ^ 2 + (p 1) ^ 2 ≤ a ^ 2 + √(a ^ 4 + k) := by
    rintro p ⟨-, hpk⟩
    rw [cassiniFun_eq_sq_add_sq_sub] at hpk
    have hdiff_sq : ((p 0) ^ 2 + (p 1) ^ 2 - a ^ 2) ^ 2 ≤ (√(a ^ 4 + k)) ^ 2 := by
      rw [hs_sq]; nlinarith [sq_nonneg (a * p 1)]
    have habs : |(p 0) ^ 2 + (p 1) ^ 2 - a ^ 2| ≤ √(a ^ 4 + k) := by
      rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_sq hs_pos.le]; exact Real.sqrt_le_sqrt hdiff_sq
    obtain ⟨hl, hu⟩ := abs_le.1 habs
    exact ⟨by linarith, by linarith⟩
  refine ⟨hpMax_mem, hgMax, fun p hp ↦ ?_, hpMin_mem, hgMin, fun p hp ↦ ?_⟩
  · change ‖∇ (cassiniFun a) p‖ ^ 2 ≤ ‖∇ (cassiniFun a) pMax‖ ^ 2
    rw [hgMax, norm_sq_gradient_cassiniFun_eq, hp.2]; nlinarith [(hbounds p hp).2]
  · change ‖∇ (cassiniFun a) pMin‖ ^ 2 ≤ ‖∇ (cassiniFun a) p‖ ^ 2
    rw [hgMin, norm_sq_gradient_cassiniFun_eq, hp.2]; nlinarith [(hbounds p hp).1]

/-- Limits as `k → 0` within `(-a ^ 4, 0)` of the level-curve gradient norm-squared maximum
`16 * (a ^ 4 + k) * (a ^ 2 + √(a ^ 4 + k)) → 32 * a ^ 6` and minimum
`16 * (a ^ 4 + k) * (a ^ 2 - √(a ^ 4 + k)) → 0`. -/
theorem tendsto_norm_sq_gradient_cassiniLobeNeg_level_zero (a : ℝ) :
    Tendsto (fun k : ℝ ↦ ‖∇ (cassiniFun a) (planePoint (-√(a ^ 2 + √(a ^ 4 + k))) 0)‖ ^ 2)
        (𝓝[Set.Ioo (-a ^ 4) 0] 0) (𝓝 (32 * a ^ 6)) ∧
      Tendsto (fun k : ℝ ↦ 16 * (a ^ 4 + k) * (a ^ 2 + √(a ^ 4 + k)))
        (𝓝[Set.Ioo (-a ^ 4) 0] 0) (𝓝 (32 * a ^ 6)) ∧
      Tendsto (fun k : ℝ ↦ ‖∇ (cassiniFun a) (planePoint (-√(a ^ 2 - √(a ^ 4 + k))) 0)‖ ^ 2)
        (𝓝[Set.Ioo (-a ^ 4) 0] 0) (𝓝 0) ∧
      Tendsto (fun k : ℝ ↦ 16 * (a ^ 4 + k) * (a ^ 2 - √(a ^ 4 + k)))
        (𝓝[Set.Ioo (-a ^ 4) 0] 0) (𝓝 0) := by
  have hsqrt_a4 : √(a ^ 4 + 0) = a ^ 2 := by
    rw [add_zero, show a ^ 4 = (a ^ 2) ^ 2 by ring, Real.sqrt_sq (sq_nonneg a)]
  have hcont_max : Continuous fun k : ℝ ↦ 16 * (a ^ 4 + k) * (a ^ 2 + √(a ^ 4 + k)) :=
    (continuous_const.mul (continuous_const.add continuous_id)).mul
      (continuous_const.add (Real.continuous_sqrt.comp (continuous_const.add continuous_id)))
  have hcont_min : Continuous fun k : ℝ ↦ 16 * (a ^ 4 + k) * (a ^ 2 - √(a ^ 4 + k)) :=
    (continuous_const.mul (continuous_const.add continuous_id)).mul
      (continuous_const.sub (Real.continuous_sqrt.comp (continuous_const.add continuous_id)))
  have ht_max : Tendsto (fun k : ℝ ↦ 16 * (a ^ 4 + k) * (a ^ 2 + √(a ^ 4 + k)))
      (𝓝[Set.Ioo (-a ^ 4) 0] 0) (𝓝 (32 * a ^ 6)) := by
    have hval : 16 * (a ^ 4 + 0) * (a ^ 2 + √(a ^ 4 + 0)) = 32 * a ^ 6 := by rw [hsqrt_a4]; ring
    rw [← hval]; exact hcont_max.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have ht_min : Tendsto (fun k : ℝ ↦ 16 * (a ^ 4 + k) * (a ^ 2 - √(a ^ 4 + k)))
      (𝓝[Set.Ioo (-a ^ 4) 0] 0) (𝓝 0) := by
    have hval : 16 * (a ^ 4 + 0) * (a ^ 2 - √(a ^ 4 + 0)) = 0 := by rw [hsqrt_a4]; ring
    have ht0 := hcont_min.continuousAt (x := 0).tendsto
    rw [hval] at ht0; exact ht0.mono_left nhdsWithin_le_nhds
  have heq_max : (fun k : ℝ ↦ ‖∇ (cassiniFun a) (planePoint (-√(a ^ 2 + √(a ^ 4 + k))) 0)‖ ^ 2)
      =ᶠ[𝓝[Set.Ioo (-a ^ 4) 0] 0]
      fun k : ℝ ↦ 16 * (a ^ 4 + k) * (a ^ 2 + √(a ^ 4 + k)) := by
    filter_upwards [self_mem_nhdsWithin] with k hk
    exact (isMaxOn_and_isMinOn_norm_sq_gradient_cassiniLobeNeg_level hk).2.1
  have heq_min : (fun k : ℝ ↦ ‖∇ (cassiniFun a) (planePoint (-√(a ^ 2 - √(a ^ 4 + k))) 0)‖ ^ 2)
      =ᶠ[𝓝[Set.Ioo (-a ^ 4) 0] 0]
      fun k : ℝ ↦ 16 * (a ^ 4 + k) * (a ^ 2 - √(a ^ 4 + k)) := by
    filter_upwards [self_mem_nhdsWithin] with k hk
    exact (isMaxOn_and_isMinOn_norm_sq_gradient_cassiniLobeNeg_level hk).2.2.2.2.1
  exact ⟨ht_max.congr' heq_max.symm, ht_max, ht_min.congr' heq_min.symm, ht_min⟩

/-- For `a ≠ 0`, `0` lies in `closure (Set.Ioo (-a ^ 4) 0)`, so `𝓝[Set.Ioo (-a ^ 4) 0] 0` is
`NeBot`. -/
theorem nhdsWithin_Ioo_neg_pow_four_zero_neBot {a : ℝ} (ha : a ≠ 0) :
    (𝓝[Set.Ioo (-a ^ 4) 0] (0 : ℝ)).NeBot := by
  have ha4 : -a ^ 4 < 0 := neg_lt_zero.2 (by have := sq_pos_of_ne_zero ha; positivity)
  exact mem_closure_iff_nhdsWithin_neBot.1 (by rw [closure_Ioo ha4.ne]; exact ⟨ha4.le, le_rfl⟩)

/-- For every `k ∈ (-a ^ 4, 0)`, there exists `c ∈ (-a ^ 4, 0)` whose axis points on `Γ_c` strictly
bracket `‖∇ (cassiniFun a) q‖ ^ 2` for every `q ∈ {p ∈ cassiniLobeNeg a | cassiniFun a p = k}`. -/
theorem exists_norm_sq_gradient_level_separation {a k : ℝ} (hk : k ∈ Set.Ioo (-a ^ 4) 0) :
    ∃ c ∈ Set.Ioo (-a ^ 4) 0, ∀ q ∈ {p ∈ cassiniLobeNeg a | cassiniFun a p = k},
      ‖∇ (cassiniFun a) (planePoint (-√(a ^ 2 - √(a ^ 4 + c))) 0)‖ ^ 2 <
        ‖∇ (cassiniFun a) q‖ ^ 2 ∧
      ‖∇ (cassiniFun a) q‖ ^ 2 <
        ‖∇ (cassiniFun a) (planePoint (-√(a ^ 2 + √(a ^ 4 + c))) 0)‖ ^ 2 := by
  have ha : a ≠ 0 := fun h0 ↦ by subst h0; simp at hk
  obtain ⟨-, hgMax_k, hmax_k, -, hgMin_k, hmin_k⟩ :=
    isMaxOn_and_isMinOn_norm_sq_gradient_cassiniLobeNeg_level hk
  have hk_pos : 0 < a ^ 4 + k := by linarith [hk.1]
  have hs_lt_a2 : √(a ^ 4 + k) < a ^ 2 :=
    lt_of_pow_lt_pow_left₀ 2 (sq_nonneg a) (by rw [Real.sq_sqrt hk_pos.le]; linarith [hk.2])
  have hmin_pos : 0 < 16 * (a ^ 4 + k) * (a ^ 2 - √(a ^ 4 + k)) :=
    mul_pos (by positivity) (sub_pos.2 hs_lt_a2)
  have hmax_lt : 16 * (a ^ 4 + k) * (a ^ 2 + √(a ^ 4 + k)) < 32 * a ^ 6 := by
    nlinarith [hk.2, hs_lt_a2, Real.sqrt_nonneg (a ^ 4 + k), sq_pos_of_ne_zero ha]
  obtain ⟨ht_max, -, ht_min, -⟩ := tendsto_norm_sq_gradient_cassiniLobeNeg_level_zero a
  have hev : ∀ᶠ c in 𝓝[Set.Ioo (-a ^ 4) 0] 0, c ∈ Set.Ioo (-a ^ 4) 0 ∧
      ∀ q ∈ {p ∈ cassiniLobeNeg a | cassiniFun a p = k},
        ‖∇ (cassiniFun a) (planePoint (-√(a ^ 2 - √(a ^ 4 + c))) 0)‖ ^ 2 <
          ‖∇ (cassiniFun a) q‖ ^ 2 ∧
        ‖∇ (cassiniFun a) q‖ ^ 2 <
          ‖∇ (cassiniFun a) (planePoint (-√(a ^ 2 + √(a ^ 4 + c))) 0)‖ ^ 2 := by
    filter_upwards [self_mem_nhdsWithin, ht_min.eventually (gt_mem_nhds hmin_pos),
      ht_max.eventually (lt_mem_nhds hmax_lt)] with c hc_mem hc_min hc_max
    exact ⟨hc_mem, fun q hq ↦
      ⟨hc_min.trans_le (hgMin_k ▸ isMinOn_iff.1 hmin_k q hq),
        (hgMax_k ▸ isMaxOn_iff.1 hmax_k q hq).trans_lt hc_max⟩⟩
  obtain ⟨c, hc_mem, hcq⟩ := (nhdsWithin_Ioo_neg_pow_four_zero_neBot ha).nonempty_of_mem hev
  exact ⟨c, hc_mem, hcq⟩

/-- For `0 < a`, `cassiniFun a` is not injective on `cassiniLobePos a`. -/
theorem not_injOn_cassiniFun_cassiniLobePos {a : ℝ} (ha : 0 < a) :
    ¬ Set.InjOn (cassiniFun a) (cassiniLobePos a) := by
  intro hinj
  have ha4 : 0 < a ^ 4 := by positivity
  let p₁ : EuclideanSpace ℝ (Fin 2) := planePoint a (a / 3)
  let p₂ : EuclideanSpace ℝ (Fin 2) := planePoint a (-(a / 3))
  have hp₁ : p₁ ∈ cassiniLobePos a := by
    rw [cassiniLobePos_eq_setOf, Set.mem_ofPred_eq]
    dsimp [p₁]; rw [planePoint_apply_zero, cassiniFun_planePoint]; exact ⟨ha, by linarith⟩
  have hp₂ : p₂ ∈ cassiniLobePos a := by
    rw [cassiniLobePos_eq_setOf, Set.mem_ofPred_eq]
    dsimp [p₂]; rw [planePoint_apply_zero, cassiniFun_planePoint]; exact ⟨ha, by linarith⟩
  have heq : cassiniFun a p₁ = cassiniFun a p₂ := by
    dsimp [p₁, p₂]; rw [cassiniFun_planePoint, cassiniFun_planePoint]; ring
  have h1 := congrArg (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 1) (hinj hp₁ hp₂ heq)
  simp only [p₁, p₂, planePoint_apply_one] at h1; linarith

/-- For `0 < a`, `cassiniFun a` is not injective on `cassiniLobeNeg a`. -/
theorem not_injOn_cassiniFun_cassiniLobeNeg {a : ℝ} (ha : 0 < a) :
    ¬ Set.InjOn (cassiniFun a) (cassiniLobeNeg a) := by
  intro hinj
  refine not_injOn_cassiniFun_cassiniLobePos ha fun p hp q hq heq ↦ ?_
  exact neg_injective (hinj (neg_mem_cassiniLobeNeg_iff.2 hp) (neg_mem_cassiniLobeNeg_iff.2 hq)
    (by rwa [cassiniFun_neg, cassiniFun_neg]))

private lemma cassiniLobePos_eisenstein_pair {a : ℝ} (ha : 0 < a) :
    let p₁ := planePoint (3 * a / 7) 0
    let p₂ := planePoint (5 * a / 7) 0
    p₁ ∈ cassiniLobePos a ∧ p₂ ∈ cassiniLobePos a ∧ p₁ ≠ p₂ ∧
      ∇ (cassiniFun a) p₁ = planePoint (-480 * a ^ 3 / 343) 0 ∧
      ∇ (cassiniFun a) p₂ = planePoint (-480 * a ^ 3 / 343) 0 := by
  intro p₁ p₂
  have ha4 : 0 < a ^ 4 := by positivity
  have hp₁ : p₁ ∈ cassiniLobePos a := by
    rw [cassiniLobePos_eq_setOf, Set.mem_ofPred_eq]
    dsimp [p₁]; rw [planePoint_apply_zero, cassiniFun_planePoint]
    exact ⟨by linarith, by linarith⟩
  have hp₂ : p₂ ∈ cassiniLobePos a := by
    rw [cassiniLobePos_eq_setOf, Set.mem_ofPred_eq]
    dsimp [p₂]; rw [planePoint_apply_zero, cassiniFun_planePoint]
    exact ⟨by linarith, by linarith⟩
  have hne : p₁ ≠ p₂ := fun h ↦ by
    have h0 := congrArg (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 0) h
    simp only [p₁, p₂, planePoint_apply_zero] at h0; linarith
  have hg₁ : ∇ (cassiniFun a) p₁ = planePoint (-480 * a ^ 3 / 343) 0 := by
    dsimp [p₁]; rw [gradient_cassiniFun, planePoint_eq_iff]
    simp only [planePoint_apply_zero, planePoint_apply_one]; constructor <;> ring
  have hg₂ : ∇ (cassiniFun a) p₂ = planePoint (-480 * a ^ 3 / 343) 0 := by
    dsimp [p₂]; rw [gradient_cassiniFun, planePoint_eq_iff]
    simp only [planePoint_apply_zero, planePoint_apply_one]; constructor <;> ring
  exact ⟨hp₁, hp₂, hne, hg₁, hg₂⟩

/-- For `0 < a`, `∇ (cassiniFun a)` is not injective on `cassiniLobePos a` (witnessed by the
rational Eisenstein pair `(3a/7, 0)` and `(5a/7, 0)`). -/
theorem not_injOn_gradient_cassiniLobePos {a : ℝ} (ha : 0 < a) :
    ¬ Set.InjOn (∇ (cassiniFun a)) (cassiniLobePos a) := by
  obtain ⟨hp₁, hp₂, hne, hg₁, hg₂⟩ := cassiniLobePos_eisenstein_pair ha
  exact fun hinj ↦ hne (hinj hp₁ hp₂ (hg₁.trans hg₂.symm))

/-- For `0 < a`, `∇ (cassiniFun a)` is not injective on `cassiniLobeNeg a`. -/
theorem not_injOn_gradient_cassiniLobeNeg {a : ℝ} (ha : 0 < a) :
    ¬ Set.InjOn (∇ (cassiniFun a)) (cassiniLobeNeg a) := by
  obtain ⟨hp₁, hp₂, hne, hg₁, hg₂⟩ := cassiniLobePos_eisenstein_pair ha
  intro hinj
  have hneg_grad : ∀ p : EuclideanSpace ℝ (Fin 2),
      ∇ (cassiniFun a) (-p) = -∇ (cassiniFun a) p := fun p ↦ by
    rw [gradient_cassiniFun, gradient_cassiniFun, planePoint_neg, planePoint_eq_iff]
    simp only [PiLp.neg_apply]; constructor <;> ring
  have heq : ∇ (cassiniFun a) (-planePoint (3 * a / 7) 0) =
      ∇ (cassiniFun a) (-planePoint (5 * a / 7) 0) := by
    rw [hneg_grad, hneg_grad, hg₁, hg₂]
  exact hne (neg_injective
    (hinj (neg_mem_cassiniLobeNeg_iff.2 hp₁) (neg_mem_cassiniLobeNeg_iff.2 hp₂) heq))

/-- For `0 < a`, `2 ≤ valence (cassiniLobePos a) (∇ (cassiniFun a))`. -/
theorem two_le_valence_gradient_cassiniLobePos {a : ℝ} (ha : 0 < a) :
    2 ≤ valence (cassiniLobePos a) (∇ (cassiniFun a)) :=
  Order.succ_le_of_lt
    ((not_le.1 (valence_le_one_iff_injOn.not.2 (not_injOn_gradient_cassiniLobePos ha))))

/-- For `0 < a`, `2 ≤ valence (cassiniLobeNeg a) (∇ (cassiniFun a))`. -/
theorem two_le_valence_gradient_cassiniLobeNeg {a : ℝ} (ha : 0 < a) :
    2 ≤ valence (cassiniLobeNeg a) (∇ (cassiniFun a)) :=
  Order.succ_le_of_lt
    ((not_le.1 (valence_le_one_iff_injOn.not.2 (not_injOn_gradient_cassiniLobeNeg ha))))

end GradientNormAndLobeValence

/-! ### Openness, convexity of `C^±`, and quasiconvexity of `cassiniFun a` on `C^±` -/

section LobeConvexityAndQuasiconvexity

/-- For every `a : ℝ`, `cassiniLobeNeg a` is open. -/
theorem isOpen_cassiniLobeNeg (a : ℝ) : IsOpen (cassiniLobeNeg a) := by
  rw [cassiniLobeNeg_eq_setOf]
  exact (isOpen_lt (EuclideanSpace.proj 0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).continuous
    continuous_const).inter (isOpen_lt (contDiff_cassiniFun a).continuous continuous_const)

/-- For every `a : ℝ`, `cassiniLobePos a` is open. -/
theorem isOpen_cassiniLobePos (a : ℝ) : IsOpen (cassiniLobePos a) := by
  rw [cassiniLobePos_eq_setOf]
  exact (isOpen_lt continuous_const
    (EuclideanSpace.proj 0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).continuous).inter
    (isOpen_lt (contDiff_cassiniFun a).continuous continuous_const)

/-- Strict sublevel set `{p ∈ cassiniLobeNeg a | cassiniFun a p < c}` inside `cassiniLobeNeg a`. -/
def cassiniLobeNegStrictSublevel (a c : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {p ∈ cassiniLobeNeg a | cassiniFun a p < c}

/-- Strict sublevel set `{p ∈ cassiniLobePos a | cassiniFun a p < c}` inside `cassiniLobePos a`. -/
def cassiniLobePosStrictSublevel (a c : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {p ∈ cassiniLobePos a | cassiniFun a p < c}

/-- Non-strict sublevel set `{p ∈ cassiniLobeNeg a | cassiniFun a p ≤ c}` inside
`cassiniLobeNeg a`. -/
def cassiniLobeNegSublevel (a c : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {p ∈ cassiniLobeNeg a | cassiniFun a p ≤ c}

/-- Non-strict sublevel set `{p ∈ cassiniLobePos a | cassiniFun a p ≤ c}` inside
`cassiniLobePos a`. -/
def cassiniLobePosSublevel (a c : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {p ∈ cassiniLobePos a | cassiniFun a p ≤ c}

theorem cassiniLobeNegStrictSublevel_def (a c : ℝ) :
    cassiniLobeNegStrictSublevel a c = {p ∈ cassiniLobeNeg a | cassiniFun a p < c} := (rfl)

theorem cassiniLobePosStrictSublevel_def (a c : ℝ) :
    cassiniLobePosStrictSublevel a c = {p ∈ cassiniLobePos a | cassiniFun a p < c} := (rfl)

theorem cassiniLobeNegSublevel_def (a c : ℝ) :
    cassiniLobeNegSublevel a c = {p ∈ cassiniLobeNeg a | cassiniFun a p ≤ c} := (rfl)

theorem cassiniLobePosSublevel_def (a c : ℝ) :
    cassiniLobePosSublevel a c = {p ∈ cassiniLobePos a | cassiniFun a p ≤ c} := (rfl)

@[simp, grind =]
theorem mem_cassiniLobeNegStrictSublevel_iff {a c : ℝ} {p : EuclideanSpace ℝ (Fin 2)} :
    p ∈ cassiniLobeNegStrictSublevel a c ↔ p ∈ cassiniLobeNeg a ∧ cassiniFun a p < c := Iff.rfl

@[simp, grind =]
theorem mem_cassiniLobePosStrictSublevel_iff {a c : ℝ} {p : EuclideanSpace ℝ (Fin 2)} :
    p ∈ cassiniLobePosStrictSublevel a c ↔ p ∈ cassiniLobePos a ∧ cassiniFun a p < c := Iff.rfl

@[simp, grind =]
theorem mem_cassiniLobeNegSublevel_iff {a c : ℝ} {p : EuclideanSpace ℝ (Fin 2)} :
    p ∈ cassiniLobeNegSublevel a c ↔ p ∈ cassiniLobeNeg a ∧ cassiniFun a p ≤ c := Iff.rfl

@[simp, grind =]
theorem mem_cassiniLobePosSublevel_iff {a c : ℝ} {p : EuclideanSpace ℝ (Fin 2)} :
    p ∈ cassiniLobePosSublevel a c ↔ p ∈ cassiniLobePos a ∧ cassiniFun a p ≤ c := Iff.rfl

/-- At `-a ^ 4` (`0 < a`), `cassiniLobePosSublevel a (-a ^ 4) = {cassiniFocus a}`. -/
theorem cassiniLobePosSublevel_neg_pow_four {a : ℝ} (ha : 0 < a) :
    cassiniLobePosSublevel a (-a ^ 4) = {cassiniFocus a} := by
  have ha4 : 0 < a ^ 4 := by positivity
  ext p
  rw [mem_cassiniLobePosSublevel_iff, cassiniLobePos_eq_setOf, Set.mem_ofPred_eq,
    Set.mem_singleton_iff]
  refine ⟨fun ⟨⟨hp0, _⟩, hle⟩ ↦ ?_, fun hp ↦ ?_⟩
  · rcases (cassiniFun_eq_neg_pow_four_iff ha.ne' p).1
        (le_antisymm hle (neg_pow_four_le_cassiniFun a p)) with rfl | rfl
    · rw [cassiniFocus_apply_zero] at hp0; linarith
    · rfl
  · subst hp; rw [cassiniFocus_apply_zero, cassiniFun_cassiniFocus]
    exact ⟨⟨ha, by linarith⟩, le_rfl⟩

/-- At `-a ^ 4` (`0 < a`), `cassiniLobeNegSublevel a (-a ^ 4) = {cassiniFocus (-a)}`. -/
theorem cassiniLobeNegSublevel_neg_pow_four {a : ℝ} (ha : 0 < a) :
    cassiniLobeNegSublevel a (-a ^ 4) = {cassiniFocus (-a)} := by
  ext p
  have hmem : p ∈ cassiniLobeNegSublevel a (-a ^ 4) ↔ -p ∈ cassiniLobePosSublevel a (-a ^ 4) := by
    rw [mem_cassiniLobeNegSublevel_iff, mem_cassiniLobePosSublevel_iff,
      neg_mem_cassiniLobePos_iff, cassiniFun_neg]
  rw [hmem, cassiniLobePosSublevel_neg_pow_four ha, Set.mem_singleton_iff, Set.mem_singleton_iff,
    ← neg_cassiniFocus, neg_eq_iff_eq_neg]

/-- Monotonicity of the exhaustion thresholds `n ↦ -a ^ 4 / (n + 1 : ℝ)`. -/
theorem monotone_cassiniExhaustionThreshold (a : ℝ) :
    Monotone fun n : ℕ ↦ -a ^ 4 / (n + 1 : ℝ) := by
  intro m n hmn
  simp only [neg_div]
  exact neg_le_neg (div_le_div_of_nonneg_left (by positivity) (by positivity)
    (by exact_mod_cast Nat.add_le_add_right hmn 1))

/-- Countable increasing exhaustion of `cassiniLobePos a` by strict and non-strict sublevels at
`-a ^ 4 / (n + 1)`. -/
theorem cassiniLobePos_eq_iUnion_strictSublevel (a : ℝ) :
    cassiniLobePos a = ⋃ n : ℕ, cassiniLobePosStrictSublevel a (-a ^ 4 / (n + 1 : ℝ)) ∧
      cassiniLobePos a = ⋃ n : ℕ, cassiniLobePosSublevel a (-a ^ 4 / (n + 1 : ℝ)) := by
  have hstrict : cassiniLobePos a =
      ⋃ n : ℕ, cassiniLobePosStrictSublevel a (-a ^ 4 / (n + 1 : ℝ)) := by
    ext p; simp only [Set.mem_iUnion, mem_cassiniLobePosStrictSublevel_iff]
    refine ⟨fun hp ↦ ?_, fun ⟨_, hp, _⟩ ↦ hp⟩
    have hpos : 0 < -cassiniFun a p := neg_pos.2 hp.2.2
    obtain ⟨n, hn⟩ := exists_nat_gt (a ^ 4 / (-cassiniFun a p))
    have hn1 : a ^ 4 / (-cassiniFun a p) < (n + 1 : ℝ) := hn.trans (by linarith)
    have hmul : a ^ 4 < (n + 1 : ℝ) * (-cassiniFun a p) := (div_lt_iff₀ hpos).1 hn1
    have hn1_pos : (0 : ℝ) < n + 1 := by positivity
    have hdiv : a ^ 4 / (n + 1 : ℝ) < -cassiniFun a p :=
      (div_lt_iff₀ hn1_pos).2 (by linarith)
    exact ⟨n, hp, by rw [neg_div]; linarith⟩
  exact ⟨hstrict, Set.Subset.antisymm
    (hstrict ▸ Set.iUnion_mono fun _ _ hp ↦ ⟨hp.1, hp.2.le⟩)
    (Set.iUnion_subset fun _ _ hp ↦ hp.1)⟩

/-- Countable increasing exhaustion of `cassiniLobeNeg a` by strict and non-strict sublevels at
`-a ^ 4 / (n + 1)`. -/
theorem cassiniLobeNeg_eq_iUnion_strictSublevel (a : ℝ) :
    cassiniLobeNeg a = ⋃ n : ℕ, cassiniLobeNegStrictSublevel a (-a ^ 4 / (n + 1 : ℝ)) ∧
      cassiniLobeNeg a = ⋃ n : ℕ, cassiniLobeNegSublevel a (-a ^ 4 / (n + 1 : ℝ)) := by
  obtain ⟨hstrict, hnonstrict⟩ := cassiniLobePos_eq_iUnion_strictSublevel a
  refine ⟨?_, ?_⟩ <;> ext p
  · rw [← neg_mem_cassiniLobePos_iff, hstrict]; simp
  · rw [← neg_mem_cassiniLobePos_iff, hnonstrict]; simp

/-- Positivity characterization and concavity of the upper vertical profile
`ψ(x) = √(√(4 * a ^ 2 * x ^ 2 + B) - x ^ 2 - a ^ 2)` on `[√(a ^ 2 - √B), √(a ^ 2 + √B)]` for
`0 < a` and `B ∈ (0, a ^ 4)`. -/
private lemma cassiniProfile_spec {a B : ℝ} (ha : 0 < a) (hB_pos : 0 < B) (hB_lt : B < a ^ 4) :
    let xMin := √(a ^ 2 - √B)
    let xMax := √(a ^ 2 + √B)
    let u := fun x : ℝ ↦ √(4 * a ^ 2 * x ^ 2 + B) - x ^ 2 - a ^ 2
    0 < xMin ∧
      (∀ x : ℝ, 0 < x → (0 ≤ u x ↔ x ∈ Set.Icc xMin xMax)) ∧
      ConcaveOn ℝ (Set.Icc xMin xMax) (fun x : ℝ ↦ √(u x)) := by
  intro xMin xMax u
  have ha2 : 0 < a ^ 2 := sq_pos_of_pos ha
  have hsB_pos : 0 < √B := Real.sqrt_pos.2 hB_pos
  have hsB_sq : (√B) ^ 2 = B := Real.sq_sqrt hB_pos.le
  have hsB_lt : √B < a ^ 2 :=
    lt_of_pow_lt_pow_left₀ 2 ha2.le (by rw [hsB_sq]; linarith)
  have hxMin_pos : 0 < xMin := Real.sqrt_pos.2 (sub_pos.2 hsB_lt)
  have hxMin_sq : xMin ^ 2 = a ^ 2 - √B := Real.sq_sqrt (sub_pos.2 hsB_lt).le
  have hxMax_nn : 0 ≤ xMax := Real.sqrt_nonneg _
  have hxMax_sq : xMax ^ 2 = a ^ 2 + √B := Real.sq_sqrt (by linarith)
  let S : ℝ → ℝ := fun x ↦ √(4 * a ^ 2 * x ^ 2 + B)
  have hS_pos : ∀ x : ℝ, 0 < S x := fun x ↦ Real.sqrt_pos.2 (by positivity)
  have hS_sq : ∀ x : ℝ, (S x) ^ 2 = 4 * a ^ 2 * x ^ 2 + B := fun x ↦ Real.sq_sqrt (by positivity)
  have hu_id : ∀ x : ℝ, 4 * a ^ 2 * u x = B - (S x - 2 * a ^ 2) ^ 2 := fun x ↦ by
    change 4 * a ^ 2 * (S x - x ^ 2 - a ^ 2) = _; linear_combination hS_sq x
  have hid_minus : (2 * a ^ 2 - √B) ^ 2 = 4 * a ^ 2 * (a ^ 2 - √B) + B := by
    linear_combination hsB_sq
  have hid_plus : (2 * a ^ 2 + √B) ^ 2 = 4 * a ^ 2 * (a ^ 2 + √B) + B := by
    linear_combination hsB_sq
  have hu_nonneg_iff : ∀ x : ℝ, 0 < x → (0 ≤ u x ↔ x ∈ Set.Icc xMin xMax) := fun x hx_pos ↦ by
    refine ⟨fun hu_nn ↦ ?_, fun ⟨hge, hle⟩ ↦ ?_⟩
    · have h4u : 0 ≤ 4 * a ^ 2 * u x := mul_nonneg (by positivity) hu_nn
      have hsq_le : (S x - 2 * a ^ 2) ^ 2 ≤ (√B) ^ 2 := by rw [hsB_sq]; linarith [hu_id x]
      have habs : |S x - 2 * a ^ 2| ≤ √B := by
        rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_sq hsB_pos.le]; exact Real.sqrt_le_sqrt hsq_le
      obtain ⟨hl, hu_b⟩ := abs_le.1 habs
      have hS2_ge : (2 * a ^ 2 - √B) ^ 2 ≤ (S x) ^ 2 :=
        pow_le_pow_left₀ (by linarith) (by linarith) 2
      have hS2_le : (S x) ^ 2 ≤ (2 * a ^ 2 + √B) ^ 2 :=
        pow_le_pow_left₀ (hS_pos x).le (by linarith) 2
      have hx2_ge : xMin ^ 2 ≤ x ^ 2 := by
        rw [hxMin_sq]; rw [hS_sq, hid_minus] at hS2_ge
        exact (mul_le_mul_iff_right₀ (by positivity : 0 < 4 * a ^ 2)).1 (by linarith)
      have hx2_le : x ^ 2 ≤ xMax ^ 2 := by
        rw [hxMax_sq]; rw [hS_sq, hid_plus] at hS2_le
        exact (mul_le_mul_iff_right₀ (by positivity : 0 < 4 * a ^ 2)).1 (by linarith)
      exact ⟨le_of_pow_le_pow_left₀ two_ne_zero hx_pos.le hx2_ge,
        le_of_pow_le_pow_left₀ two_ne_zero hxMax_nn hx2_le⟩
    · have hx2_ge : a ^ 2 - √B ≤ x ^ 2 := by
        rw [← hxMin_sq]; exact pow_le_pow_left₀ hxMin_pos.le hge 2
      have hx2_le : x ^ 2 ≤ a ^ 2 + √B := by
        rw [← hxMax_sq]; exact pow_le_pow_left₀ hx_pos.le hle 2
      have hS2_ge : (2 * a ^ 2 - √B) ^ 2 ≤ (S x) ^ 2 := by
        rw [hS_sq, hid_minus]
        have := mul_le_mul_of_nonneg_left hx2_ge (by positivity : 0 ≤ 4 * a ^ 2); linarith
      have hS2_le : (S x) ^ 2 ≤ (2 * a ^ 2 + √B) ^ 2 := by
        rw [hS_sq, hid_plus]
        have := mul_le_mul_of_nonneg_left hx2_le (by positivity : 0 ≤ 4 * a ^ 2); linarith
      have hS_ge : 2 * a ^ 2 - √B ≤ S x :=
        le_of_pow_le_pow_left₀ two_ne_zero (hS_pos x).le hS2_ge
      have hS_le : S x ≤ 2 * a ^ 2 + √B :=
        le_of_pow_le_pow_left₀ two_ne_zero (by positivity) hS2_le
      have hsq_le : (S x - 2 * a ^ 2) ^ 2 ≤ B := by
        rw [← hsB_sq]
        exact sq_le_sq.2 (by rw [abs_of_pos hsB_pos, abs_le]; exact ⟨by linarith, by linarith⟩)
      have h4u : 0 ≤ 4 * a ^ 2 * u x := by linarith [hu_id x]
      exact (mul_nonneg_iff_of_pos_left (by positivity : 0 < 4 * a ^ 2)).1 h4u
  have hu_pos_Ioo : ∀ x ∈ Set.Ioo xMin xMax, 0 < u x := by
    rintro x ⟨hgt, hlt⟩
    have hx_pos : 0 < x := hxMin_pos.trans hgt
    have hx2_gt : a ^ 2 - √B < x ^ 2 := by
      rw [← hxMin_sq]; exact pow_lt_pow_left₀ hgt hxMin_pos.le two_ne_zero
    have hx2_lt : x ^ 2 < a ^ 2 + √B := by
      rw [← hxMax_sq]; exact pow_lt_pow_left₀ hlt hx_pos.le two_ne_zero
    have hS2_gt : (2 * a ^ 2 - √B) ^ 2 < (S x) ^ 2 := by
      rw [hS_sq, hid_minus]
      have := mul_lt_mul_of_pos_left hx2_gt (by positivity : 0 < 4 * a ^ 2); linarith
    have hS2_lt : (S x) ^ 2 < (2 * a ^ 2 + √B) ^ 2 := by
      rw [hS_sq, hid_plus]
      have := mul_lt_mul_of_pos_left hx2_lt (by positivity : 0 < 4 * a ^ 2); linarith
    have hS_gt : 2 * a ^ 2 - √B < S x := lt_of_pow_lt_pow_left₀ 2 (hS_pos x).le hS2_gt
    have hS_lt : S x < 2 * a ^ 2 + √B := lt_of_pow_lt_pow_left₀ 2 (by positivity) hS2_lt
    have hsq_lt : (S x - 2 * a ^ 2) ^ 2 < B := by
      rw [← hsB_sq]
      exact sq_lt_sq.2 (by rw [abs_of_pos hsB_pos, abs_lt]; exact ⟨by linarith, by linarith⟩)
    have h4u : 0 < 4 * a ^ 2 * u x := by linarith [hu_id x]
    exact (mul_pos_iff_of_pos_left (by positivity : 0 < 4 * a ^ 2)).1 h4u
  let ψ : ℝ → ℝ := fun x ↦ √(u x)
  let u' : ℝ → ℝ := fun x ↦ 2 * x * (2 * a ^ 2 - S x) / S x
  let u'' : ℝ → ℝ := fun x ↦ 4 * a ^ 2 * B / (S x) ^ 3 - 2
  let ψ' : ℝ → ℝ := fun x ↦ u' x / (2 * ψ x)
  let ψ'' : ℝ → ℝ := fun x ↦ (2 * u x * u'' x - (u' x) ^ 2) / (4 * u x * ψ x)
  have hS_deriv : ∀ x : ℝ, HasDerivAt S (4 * a ^ 2 * x / S x) x := fun x ↦ by
    have hquad : HasDerivAt (fun t : ℝ ↦ 4 * a ^ 2 * t ^ 2 + B) (8 * a ^ 2 * x) x := by
      have h1 : HasDerivAt (fun t : ℝ ↦ 4 * a ^ 2 * t ^ 2) (4 * a ^ 2 * (2 * x)) x := by
        simpa using (hasDerivAt_pow 2 x).const_mul (4 * a ^ 2)
      exact (h1.add_const B).congr_deriv (by ring)
    exact (hquad.sqrt (by positivity)).congr_deriv (by dsimp [S]; ring)
  have hu_deriv : ∀ x : ℝ, HasDerivAt u (u' x) x := fun x ↦ by
    have hpow2 : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * x) x := by simpa using hasDerivAt_pow 2 x
    refine (((hS_deriv x).sub hpow2).sub_const (a ^ 2)).congr_deriv ?_
    dsimp [u']; field_simp [(hS_pos x).ne']; ring
  have hu'_deriv : ∀ x : ℝ, HasDerivAt u' (u'' x) x := fun x ↦ by
    have hquot : HasDerivAt (fun t : ℝ ↦ t / S t) (B / (S x) ^ 3) x := by
      refine ((hasDerivAt_id x).div (hS_deriv x) (hS_pos x).ne').congr_deriv ?_
      have hne : S x ≠ 0 := (hS_pos x).ne'
      simp only [id_eq]; field_simp [hne]; linear_combination hS_sq x
    have h2t : HasDerivAt (fun t : ℝ ↦ 2 * t) 2 x := by
      simpa using (hasDerivAt_id x).const_mul 2
    have hlin : HasDerivAt (fun t : ℝ ↦ 4 * a ^ 2 * (t / S t) - 2 * t) (u'' x) x :=
      ((hquot.const_mul (4 * a ^ 2)).sub h2t).congr_deriv (by dsimp [u'']; ring)
    refine hlin.congr_of_eventuallyEq (Eventually.of_forall fun t ↦ ?_)
    dsimp [u']; field_simp [(hS_pos t).ne']; ring
  have hψ_cont : Continuous ψ := by
    have hS_cont : Continuous S :=
      Real.continuous_sqrt.comp ((continuous_const.mul (continuous_id.pow 2)).add continuous_const)
    exact Real.continuous_sqrt.comp ((hS_cont.sub (continuous_id.pow 2)).sub continuous_const)
  have hψ_deriv : ∀ x ∈ Set.Ioo xMin xMax, HasDerivAt ψ (ψ' x) x := fun x hx ↦
    (hu_deriv x).sqrt (hu_pos_Ioo x hx).ne'
  have hψ'_deriv : ∀ x ∈ Set.Ioo xMin xMax, HasDerivAt ψ' (ψ'' x) x := fun x hx ↦ by
    have hu_pos := hu_pos_Ioo x hx
    have hψ_pos : 0 < ψ x := Real.sqrt_pos.2 hu_pos
    have hd := (hu'_deriv x).div ((hψ_deriv x hx).const_mul 2) (by positivity)
    refine hd.congr_deriv ?_
    have hψ_sq : (ψ x) ^ 2 = u x := Real.sq_sqrt hu_pos.le
    have hψ_ne : ψ x ≠ 0 := hψ_pos.ne'
    change (u'' x * (2 * ψ x) - u' x * (2 * (u' x / (2 * ψ x)))) / (2 * ψ x) ^ 2 =
      (2 * u x * u'' x - (u' x) ^ 2) / (4 * u x * ψ x)
    rw [← hψ_sq]
    generalize u' x = DU, u'' x = D2U, ψ x = P at hψ_ne ⊢
    field_simp [hψ_ne]; ring
  have hψ''_nonpos : ∀ x ∈ Set.Ioo xMin xMax, ψ'' x ≤ 0 := fun x hx ↦ by
    have hu_pos := hu_pos_Ioo x hx
    have hψ_pos : 0 < ψ x := Real.sqrt_pos.2 hu_pos
    have hSx_pos := hS_pos x
    have hSx_ne : S x ≠ 0 := hSx_pos.ne'
    have hterm1 : 2 * a ^ 2 * (S x) ^ 3 * (2 * u x * u'' x) =
        (B - (S x - 2 * a ^ 2) ^ 2) * (4 * a ^ 2 * B - 2 * (S x) ^ 3) := by
      dsimp [u'']; field_simp [hSx_ne]
      linear_combination (4 * a ^ 2 * B - 2 * (S x) ^ 3) * hu_id x
    have hu'_sq : (S x) ^ 2 * (u' x) ^ 2 = 4 * x ^ 2 * (2 * a ^ 2 - S x) ^ 2 := by
      dsimp [u']; field_simp [hSx_ne]; ring
    have hterm2 : 2 * a ^ 2 * (S x) ^ 3 * (u' x) ^ 2 =
        2 * S x * ((S x) ^ 2 - B) * (2 * a ^ 2 - S x) ^ 2 := by
      calc 2 * a ^ 2 * (S x) ^ 3 * (u' x) ^ 2
          = 2 * S x * a ^ 2 * ((S x) ^ 2 * (u' x) ^ 2) := by ring
        _ = 2 * S x * (4 * a ^ 2 * x ^ 2) * (2 * a ^ 2 - S x) ^ 2 := by rw [hu'_sq]; ring
        _ = 2 * S x * ((S x) ^ 2 - B) * (2 * a ^ 2 - S x) ^ 2 := by
            linear_combination -2 * S x * (2 * a ^ 2 - S x) ^ 2 * hS_sq x
    have hnum_id : 2 * a ^ 2 * (S x) ^ 3 * (2 * u x * u'' x - (u' x) ^ 2) =
        4 * a ^ 2 * B * ((B - a ^ 4) - 3 * (S x - a ^ 2) ^ 2) := by
      rw [mul_sub, hterm1, hterm2]; ring
    have hRHS_neg : 4 * a ^ 2 * B * ((B - a ^ 4) - 3 * (S x - a ^ 2) ^ 2) < 0 :=
      mul_neg_of_pos_of_neg (by positivity) (by nlinarith [sq_nonneg (S x - a ^ 2)])
    have hnum_neg : 2 * u x * u'' x - (u' x) ^ 2 < 0 := by
      by_contra! hnn
      have hprod_nn := mul_nonneg (by positivity : 0 ≤ 2 * a ^ 2 * (S x) ^ 3) hnn
      linarith
    dsimp [ψ'']
    exact (div_neg_of_neg_of_pos hnum_neg (by positivity)).le
  exact ⟨hxMin_pos, hu_nonneg_iff,
    concaveOn_of_hasDerivWithinAt2_nonpos (convex_Icc xMin xMax) hψ_cont.continuousOn
      (fun x hx ↦ (hψ_deriv x (by rwa [interior_Icc] at hx)).hasDerivWithinAt)
      (fun x hx ↦ (hψ'_deriv x (by rwa [interior_Icc] at hx)).hasDerivWithinAt)
      (fun x hx ↦ hψ''_nonpos x (by rwa [interior_Icc] at hx))⟩

/-- For `0 < a` and every `c < 0`, `cassiniLobePosSublevel a c` is convex. -/
theorem convex_cassiniLobePosSublevel {a c : ℝ} (ha : 0 < a) (hc : c < 0) :
    Convex ℝ (cassiniLobePosSublevel a c) := by
  rcases lt_trichotomy c (-a ^ 4) with hlt | rfl | hgt
  · have hemp : cassiniLobePosSublevel a c = ∅ := by
      ext p; simp only [mem_cassiniLobePosSublevel_iff, Set.mem_empty_iff_false, iff_false]
      rintro ⟨-, hle⟩; linarith [neg_pow_four_le_cassiniFun a p]
    rw [hemp]; exact convex_empty
  · rw [cassiniLobePosSublevel_neg_pow_four ha]; exact convex_singleton _
  · let B : ℝ := a ^ 4 + c
    have hB_pos : 0 < B := by dsimp [B]; linarith
    have hB_lt : B < a ^ 4 := by dsimp [B]; linarith
    obtain ⟨hxMin_pos, hu_nonneg_iff, hconc⟩ := cassiniProfile_spec ha hB_pos hB_lt
    let xMin : ℝ := √(a ^ 2 - √B)
    let xMax : ℝ := √(a ^ 2 + √B)
    let S : ℝ → ℝ := fun x ↦ √(4 * a ^ 2 * x ^ 2 + B)
    let u : ℝ → ℝ := fun x ↦ S x - x ^ 2 - a ^ 2
    let ψ : ℝ → ℝ := fun x ↦ √(u x)
    have hS_pos : ∀ x : ℝ, 0 < S x := fun x ↦ Real.sqrt_pos.2 (by positivity)
    have hS_sq : ∀ x : ℝ, (S x) ^ 2 = 4 * a ^ 2 * x ^ 2 + B := fun x ↦ Real.sq_sqrt (by positivity)
    have hsub_eq : cassiniLobePosSublevel a c =
        {p : EuclideanSpace ℝ (Fin 2) | p 0 ∈ Set.Icc xMin xMax ∧ |p 1| ≤ ψ (p 0)} := by
      ext p
      rw [mem_cassiniLobePosSublevel_iff, cassiniLobePos_eq_setOf]
      simp only [Set.mem_ofPred_eq]
      have hpoly_iff : cassiniFun a p ≤ c ↔ (p 1) ^ 2 ≤ u (p 0) := by
        have hid : cassiniFun a p - c =
            ((p 0) ^ 2 + (p 1) ^ 2 + a ^ 2) ^ 2 - (S (p 0)) ^ 2 := by
          rw [hS_sq, cassiniFun_apply]; dsimp [B]; ring
        refine ⟨fun hle ↦ ?_, fun hle ↦ ?_⟩
        · have hsq_le : ((p 0) ^ 2 + (p 1) ^ 2 + a ^ 2) ^ 2 ≤ (S (p 0)) ^ 2 := by linarith
          have hle_S : (p 0) ^ 2 + (p 1) ^ 2 + a ^ 2 ≤ S (p 0) := by
            nlinarith [hS_pos (p 0), show 0 ≤ (p 0) ^ 2 + (p 1) ^ 2 + a ^ 2 by positivity]
          dsimp [u]; linarith
        · have hle_S : (p 0) ^ 2 + (p 1) ^ 2 + a ^ 2 ≤ S (p 0) := by dsimp [u] at hle; linarith
          have hsq_le : ((p 0) ^ 2 + (p 1) ^ 2 + a ^ 2) ^ 2 ≤ (S (p 0)) ^ 2 :=
            pow_le_pow_left₀ (by positivity) hle_S 2
          linarith
      refine ⟨fun ⟨⟨hp0, _⟩, hle⟩ ↦ ?_, fun ⟨hpIcc, habs⟩ ↦ ?_⟩
      · have hy2 : (p 1) ^ 2 ≤ u (p 0) := hpoly_iff.1 hle
        refine ⟨(hu_nonneg_iff (p 0) hp0).1 ((sq_nonneg (p 1)).trans hy2), ?_⟩
        rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt hy2
      · have hp0 : 0 < p 0 := hxMin_pos.trans_le hpIcc.1
        have hu_nn : 0 ≤ u (p 0) := (hu_nonneg_iff (p 0) hp0).2 hpIcc
        have hy2 : (p 1) ^ 2 ≤ u (p 0) := by
          have hsq : |p 1| ^ 2 ≤ (ψ (p 0)) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) habs 2
          rwa [sq_abs, Real.sq_sqrt hu_nn] at hsq
        have hfc : cassiniFun a p ≤ c := hpoly_iff.2 hy2
        exact ⟨⟨hp0, hfc.trans_lt hc⟩, hfc⟩
    rw [hsub_eq]
    intro p hp q hq s t hs ht hst
    simp only [Set.mem_ofPred_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hp hq ⊢
    refine ⟨convex_Icc xMin xMax hp.1 hq.1 hs ht hst, ?_⟩
    calc |s * p 1 + t * q 1|
        ≤ |s * p 1| + |t * q 1| := abs_add_le _ _
      _ = s * |p 1| + t * |q 1| := by rw [abs_mul, abs_mul, abs_of_nonneg hs, abs_of_nonneg ht]
      _ ≤ s * ψ (p 0) + t * ψ (q 0) :=
          add_le_add (mul_le_mul_of_nonneg_left hp.2 hs) (mul_le_mul_of_nonneg_left hq.2 ht)
      _ ≤ ψ (s * p 0 + t * q 0) := hconc.2 hp.1 hq.1 hs ht hst

/-- For `0 < a` and every `c < 0`, `cassiniLobeNegSublevel a c` is convex. -/
theorem convex_cassiniLobeNegSublevel {a c : ℝ} (ha : 0 < a) (hc : c < 0) :
    Convex ℝ (cassiniLobeNegSublevel a c) := by
  intro p hp q hq s t hs ht hst
  have hp' : -p ∈ cassiniLobePosSublevel a c :=
    ⟨neg_mem_cassiniLobePos_iff.2 hp.1, by rw [cassiniFun_neg]; exact hp.2⟩
  have hq' : -q ∈ cassiniLobePosSublevel a c :=
    ⟨neg_mem_cassiniLobePos_iff.2 hq.1, by rw [cassiniFun_neg]; exact hq.2⟩
  have hcomb := convex_cassiniLobePosSublevel ha hc hp' hq' hs ht hst
  have hneg_eq : -(s • p + t • q) = s • (-p) + t • (-q) := by rw [neg_add, smul_neg, smul_neg]
  rw [← hneg_eq] at hcomb
  exact ⟨neg_mem_cassiniLobePos_iff.1 hcomb.1, by rw [← cassiniFun_neg]; exact hcomb.2⟩

/-- For `0 < a`, the right lobe `cassiniLobePos a` is convex. -/
theorem convex_cassiniLobePos {a : ℝ} (ha : 0 < a) : Convex ℝ (cassiniLobePos a) := by
  have ha4 : 0 < a ^ 4 := by positivity
  rw [(cassiniLobePos_eq_iUnion_strictSublevel a).2]
  intro p hp q hq s t hs ht hst
  rw [Set.mem_iUnion] at hp hq ⊢
  obtain ⟨m, hm⟩ := hp; obtain ⟨n, hn⟩ := hq
  let k : ℕ := max m n
  have hmk := monotone_cassiniExhaustionThreshold a (le_max_left m n)
  have hnk := monotone_cassiniExhaustionThreshold a (le_max_right m n)
  have hk_neg : -a ^ 4 / (k + 1 : ℝ) < 0 := div_neg_of_neg_of_pos (by linarith) (by positivity)
  exact ⟨k, convex_cassiniLobePosSublevel ha hk_neg ⟨hm.1, hm.2.trans hmk⟩ ⟨hn.1, hn.2.trans hnk⟩
    hs ht hst⟩

/-- For `0 < a`, the left lobe `cassiniLobeNeg a` is convex. -/
theorem convex_cassiniLobeNeg {a : ℝ} (ha : 0 < a) : Convex ℝ (cassiniLobeNeg a) := by
  intro p hp q hq s t hs ht hst
  have hcomb := convex_cassiniLobePos ha (neg_mem_cassiniLobePos_iff.2 hp)
    (neg_mem_cassiniLobePos_iff.2 hq) hs ht hst
  have hneg_eq : -(s • p + t • q) = s • (-p) + t • (-q) := by rw [neg_add, smul_neg, smul_neg]
  rw [← hneg_eq] at hcomb
  exact neg_mem_cassiniLobePos_iff.1 hcomb

/-- For `0 < a` and every `c : ℝ`, `cassiniLobePosStrictSublevel a c` and
`cassiniLobeNegStrictSublevel a c` are convex. -/
theorem convex_cassiniLobeStrictSublevel {a : ℝ} (ha : 0 < a) (c : ℝ) :
    Convex ℝ (cassiniLobePosStrictSublevel a c) ∧
      Convex ℝ (cassiniLobeNegStrictSublevel a c) := by
  have hpos_conv : Convex ℝ (cassiniLobePosStrictSublevel a c) := by
    rcases lt_or_ge 0 c with hc_pos | hc_le
    · have heq : cassiniLobePosStrictSublevel a c = cassiniLobePos a := by
        ext p; simp only [mem_cassiniLobePosStrictSublevel_iff]
        exact ⟨And.left, fun hp ↦ ⟨hp, hp.2.2.trans hc_pos⟩⟩
      rw [heq]; exact convex_cassiniLobePos ha
    · intro p hp q hq s t hs ht hst
      let r : ℝ := max (cassiniFun a p) (cassiniFun a q)
      have hr_lt_c : r < c := max_lt hp.2 hq.2
      have hcomb := convex_cassiniLobePosSublevel ha (hr_lt_c.trans_le hc_le)
        ⟨hp.1, le_max_left _ _⟩ ⟨hq.1, le_max_right _ _⟩ hs ht hst
      exact ⟨hcomb.1, hcomb.2.trans_lt hr_lt_c⟩
  refine ⟨hpos_conv, fun p hp q hq s t hs ht hst ↦ ?_⟩
  have hcomb := hpos_conv
    ⟨neg_mem_cassiniLobePos_iff.2 hp.1, by rw [cassiniFun_neg]; exact hp.2⟩
    ⟨neg_mem_cassiniLobePos_iff.2 hq.1, by rw [cassiniFun_neg]; exact hq.2⟩ hs ht hst
  have hneg_eq : -(s • p + t • q) = s • (-p) + t • (-q) := by rw [neg_add, smul_neg, smul_neg]
  rw [← hneg_eq] at hcomb
  exact ⟨neg_mem_cassiniLobePos_iff.1 hcomb.1, by rw [← cassiniFun_neg]; exact hcomb.2⟩

/-- For `0 < a`, `cassiniFun a` is quasiconvex on `cassiniLobePos a`. -/
theorem quasiconvexOn_cassiniLobePos {a : ℝ} (ha : 0 < a) :
    QuasiconvexOn ℝ (cassiniLobePos a) (cassiniFun a) := by
  intro r; change Convex ℝ (cassiniLobePosSublevel a r)
  rcases lt_or_ge r 0 with hr | hr
  · exact convex_cassiniLobePosSublevel ha hr
  · have heq : cassiniLobePosSublevel a r = cassiniLobePos a := by
      ext p; simp only [mem_cassiniLobePosSublevel_iff]
      exact ⟨And.left, fun hp ↦ ⟨hp, hp.2.2.le.trans hr⟩⟩
    rw [heq]; exact convex_cassiniLobePos ha

/-- For `0 < a`, `cassiniFun a` is quasiconvex on `cassiniLobeNeg a`. -/
theorem quasiconvexOn_cassiniLobeNeg {a : ℝ} (ha : 0 < a) :
    QuasiconvexOn ℝ (cassiniLobeNeg a) (cassiniFun a) := by
  intro r; change Convex ℝ (cassiniLobeNegSublevel a r)
  rcases lt_or_ge r 0 with hr | hr
  · exact convex_cassiniLobeNegSublevel ha hr
  · have heq : cassiniLobeNegSublevel a r = cassiniLobeNeg a := by
      ext p; simp only [mem_cassiniLobeNegSublevel_iff]
      exact ⟨And.left, fun hp ↦ ⟨hp, hp.2.2.le.trans hr⟩⟩
    rw [heq]; exact convex_cassiniLobeNeg ha

end LobeConvexityAndQuasiconvexity

/-! ### Inflection along the horizontal axis and nonconvexity of `cassiniFun a` on `C^±` -/

section LobeNonconvexity

/-- Horizontal-axis restriction `cassiniFun a (planePoint t 0) = t ^ 4 - 2 * a ^ 2 * t ^ 2`. -/
theorem cassiniFun_axis (a t : ℝ) :
    cassiniFun a (planePoint t 0) = t ^ 4 - 2 * a ^ 2 * t ^ 2 := by
  rw [cassiniFun_planePoint]; ring

/-- First and second derivatives of `t ↦ cassiniFun a (planePoint t 0)` and its inflection points
`±a / √3` inside `(-√2 * a, 0)` and `(0, √2 * a)` (`0 < a`). -/
theorem hasDerivAt_cassiniFun_axis_second {a : ℝ} (ha : 0 < a) :
    (∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ cassiniFun a (planePoint s 0))
      (4 * t ^ 3 - 4 * a ^ 2 * t) t) ∧
    (∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ 4 * s ^ 3 - 4 * a ^ 2 * s)
      (12 * t ^ 2 - 4 * a ^ 2) t) ∧
    (∀ t : ℝ, |t| < a / √3 → 12 * t ^ 2 - 4 * a ^ 2 < 0) ∧
    (∀ t : ℝ, a / √3 < |t| → 0 < 12 * t ^ 2 - 4 * a ^ 2) ∧
    planePoint (a / √3) 0 ∈ cassiniLobePos a ∧
    planePoint (-(a / √3)) 0 ∈ cassiniLobeNeg a := by
  have ha2 : 0 < a ^ 2 := sq_pos_of_pos ha
  have ha4 : 0 < a ^ 4 := by positivity
  have hd1 : ∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ cassiniFun a (planePoint s 0))
      (4 * t ^ 3 - 4 * a ^ 2 * t) t := fun t ↦ by
    have hp4 : HasDerivAt (fun s : ℝ ↦ s ^ 4) (4 * t ^ 3) t := by simpa using hasDerivAt_pow 4 t
    have hp2 : HasDerivAt (fun s : ℝ ↦ 2 * a ^ 2 * s ^ 2) (2 * a ^ 2 * (2 * t)) t := by
      simpa using (hasDerivAt_pow 2 t).const_mul (2 * a ^ 2)
    have hcomb : HasDerivAt (fun s : ℝ ↦ s ^ 4 - 2 * a ^ 2 * s ^ 2)
        (4 * t ^ 3 - 4 * a ^ 2 * t) t := (hp4.sub hp2).congr_deriv (by ring)
    exact hcomb.congr_of_eventuallyEq (Eventually.of_forall fun s ↦ cassiniFun_axis a s)
  have hd2 : ∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ 4 * s ^ 3 - 4 * a ^ 2 * s)
      (12 * t ^ 2 - 4 * a ^ 2) t := fun t ↦ by
    have hp3 : HasDerivAt (fun s : ℝ ↦ 4 * s ^ 3) (4 * (3 * t ^ 2)) t :=
      (hasDerivAt_pow 3 t).const_mul 4
    have hp1 : HasDerivAt (fun s : ℝ ↦ 4 * a ^ 2 * s) (4 * a ^ 2) t := by
      simpa using (hasDerivAt_id t).const_mul (4 * a ^ 2)
    exact (hp3.sub hp1).congr_deriv (by ring)
  have hsq_inf : (a / √3) ^ 2 = a ^ 2 / 3 := by
    rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
  have hpos_inf : planePoint (a / √3) 0 ∈ cassiniLobePos a := by
    rw [cassiniLobePos_eq_setOf, Set.mem_ofPred_eq, planePoint_apply_zero, cassiniFun_axis,
      show (a / √3) ^ 4 = ((a / √3) ^ 2) ^ 2 by ring, hsq_inf]
    exact ⟨div_pos ha (Real.sqrt_pos.2 (by norm_num)), by linarith⟩
  have hneg_inf : planePoint (-(a / √3)) 0 ∈ cassiniLobeNeg a := by
    rw [← neg_zero, ← planePoint_neg, neg_mem_cassiniLobeNeg_iff]; exact hpos_inf
  refine ⟨hd1, hd2, fun t ht ↦ ?_, fun t ht ↦ ?_, hpos_inf, hneg_inf⟩
  · have hsq : t ^ 2 < (a / √3) ^ 2 := by
      rw [← sq_abs t]; exact pow_lt_pow_left₀ ht (abs_nonneg t) two_ne_zero
    rw [hsq_inf] at hsq; linarith
  · have hsq : (a / √3) ^ 2 < t ^ 2 := by
      rw [← sq_abs t]; exact pow_lt_pow_left₀ ht (by positivity) two_ne_zero
    rw [hsq_inf] at hsq; linarith

/-- For `0 < a`, `cassiniFun a` is not convex on `cassiniLobePos a`. -/
theorem not_convexOn_cassiniLobePos {a : ℝ} (ha : 0 < a) :
    ¬ ConvexOn ℝ (cassiniLobePos a) (cassiniFun a) := by
  intro hconv
  have ha4 : 0 < a ^ 4 := by positivity
  let p₁ : EuclideanSpace ℝ (Fin 2) := planePoint (a / 4) 0
  let p₂ : EuclideanSpace ℝ (Fin 2) := planePoint (a / 2) 0
  have hp₁ : p₁ ∈ cassiniLobePos a := by
    rw [cassiniLobePos_eq_setOf, Set.mem_ofPred_eq]
    dsimp [p₁]; rw [planePoint_apply_zero, cassiniFun_axis]; exact ⟨by linarith, by linarith⟩
  have hp₂ : p₂ ∈ cassiniLobePos a := by
    rw [cassiniLobePos_eq_setOf, Set.mem_ofPred_eq]
    dsimp [p₂]; rw [planePoint_apply_zero, cassiniFun_axis]; exact ⟨by linarith, by linarith⟩
  have hmid := hconv.2 hp₁ hp₂ (show (0 : ℝ) ≤ 1 / 2 by norm_num)
    (show (0 : ℝ) ≤ 1 / 2 by norm_num) (by norm_num)
  have hmid_eq : (1 / 2 : ℝ) • p₁ + (1 / 2 : ℝ) • p₂ = planePoint (3 * a / 8) 0 := by
    dsimp [p₁, p₂]; rw [planePoint_smul, planePoint_smul, planePoint_add]; congr 1 <;> ring
  rw [hmid_eq] at hmid
  dsimp [p₁, p₂] at hmid
  rw [cassiniFun_axis, cassiniFun_axis, cassiniFun_axis] at hmid
  ring_nf at hmid
  linarith

/-- For `0 < a`, `cassiniFun a` is not convex on `cassiniLobeNeg a`. -/
theorem not_convexOn_cassiniLobeNeg {a : ℝ} (ha : 0 < a) :
    ¬ ConvexOn ℝ (cassiniLobeNeg a) (cassiniFun a) := by
  intro hconv
  refine not_convexOn_cassiniLobePos ha
    ⟨convex_cassiniLobePos ha, fun p hp q hq s t hs ht hst ↦ ?_⟩
  have hmid := hconv.2 (neg_mem_cassiniLobeNeg_iff.2 hp) (neg_mem_cassiniLobeNeg_iff.2 hq)
    hs ht hst
  have hneg_eq : s • (-p) + t • (-q) = -(s • p + t • q) := by rw [neg_add, smul_neg, smul_neg]
  rw [hneg_eq, cassiniFun_neg, cassiniFun_neg, cassiniFun_neg] at hmid
  exact hmid

end LobeNonconvexity

end Papers.arxiv_2603_03516
