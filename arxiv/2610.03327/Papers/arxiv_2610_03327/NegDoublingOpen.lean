module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yiming Ding, Wolfgang Steiner, Yun Sun,
   "Open dynamical systems in topologically expansive decreasing Lorenz maps", arXiv:2610.03327,
   https://arxiv.org/abs/2610.03327. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2610_03327/README.md.
-/

public import Papers.arxiv_2610_03327.LorenzOrder

/-!
# Negative Doubling Map $T_{-2}$, Completed Maps, Survivor Sets, and Entropies

This module defines and verifies, in Lean with standard axioms, the canonical negative doubling
map $T_{-2}$, its address recovery identities, its kneading invariants $(\ell_0, r_0)$ and full
kneading space $\Omega(T_{-2}) = \{1, 2\}^{\mathbb{N}}$, the $3 / 8$ precritical boundary remark,
left/right completed maps for holes $(a, b)$ around $c$, compactness and forward invariance of
survivor sets $S_f(a, b)$, topological cover entropies `dlmEntropy` and `survivorEntropy`, and
countability of the degenerate endpoint-hole survivor sets $S_{-2}(0, b)$ ($b \ge 1 / 2$) and
$S_{-2}(a, 1)$ ($a \le 1 / 2$).

## Main declarations

* `Papers.arxiv_2610_03327.negDoublingMap`: the negative doubling map $T_{-2}$ on $[0, 1]$
  together with `isDecreasingLorenzMap_negDoublingMap`,
  `isExpansiveDecreasingLorenzMap_negDoublingMap`, `kneadingNeg_negDoublingMap`,
  `kneadingPos_negDoublingMap`, and `kneadingSpace_negDoublingMap`.
* `Papers.arxiv_2610_03327.piNegTwo_itinerary_negDoublingMap`,
  `piNegTwo_lowerItinerary_negDoublingMap`, `piNegTwo_upperItinerary_negDoublingMap`,
  `itinerary_negDoublingMap_piNegTwo`, `lowerItinerary_negDoublingMap_three_eighths`: address
  recovery and the $3 / 8$ precritical boundary identity.
* `Papers.arxiv_2610_03327.leftCompletedMap`, `rightCompletedMap`, `completedMap`,
  `survivorSet`, `dlmEntropy`, `survivorEntropy`: completed open dynamical systems, survivor
  compactness (`IsDecreasingLorenzMap.isCompact_survivorSet`), empty-hole identities, and
  countability of $S_{-2}(0, b)$ ($b \ge 1 / 2$) and $S_{-2}(a, 1)$ ($a \le 1 / 2$).

## Source correspondence

* `revised.tex` (`arXiv:2610.03327`):
  - Section 1.2 (`\label{thm:dlm-hole}` converse): degenerate endpoint-hole survivor set
    countability `countable_survivorSet_negDoublingMap_zero_left` and
    `countable_survivorSet_negDoublingMap_one_right`.
  - Section 3.2: `kneadingSpace_negDoublingMap`.
  - Section 4 (`\label{rem:left-completion}` and Section 4 precritical address remark):
    `piNegTwo_consSym_one_one_rZero`, `lowerItinerary_negDoublingMap_three_eighths`.
  - Section 5: `survivorSet_empty_hole`,
    `survivorEntropy_empty_hole`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2610_03327

open Filter Function Set SymbolicDynamics.FullShift
open scoped Topology

/-! ### 1. The negative doubling map $T_{-2}$ -/

/-- The interval negative doubling map $T_{-2} : [0, 1] \to [0, 1]$ with critical point $1 / 2$. -/
noncomputable def negDoublingMap (x : ℝ) : ℝ :=
  if x < 1 / 2 then 1 - 2 * x else if 1 / 2 < x then 2 - 2 * x else 1 / 2

theorem negDoublingMap_def (x : ℝ) :
    negDoublingMap x =
      if x < 1 / 2 then 1 - 2 * x else if 1 / 2 < x then 2 - 2 * x else 1 / 2 := rfl

/-- Left branch evaluation $T_{-2}(x) = 1 - 2x$ for $x < 1 / 2$. -/
theorem negDoublingMap_of_lt {x : ℝ} (hx : x < 1 / 2) : negDoublingMap x = 1 - 2 * x :=
  ite_eq_left hx

/-- Right branch evaluation $T_{-2}(x) = 2 - 2x$ for $1 / 2 < x$. -/
theorem negDoublingMap_of_gt {x : ℝ} (hx : 1 / 2 < x) : negDoublingMap x = 2 - 2 * x := by
  rw [negDoublingMap_def, ite_eq_right (not_lt_of_gt hx), ite_eq_left hx]

@[simp] theorem negDoublingMap_zero : negDoublingMap 0 = 1 := by
  rw [negDoublingMap_of_lt (by norm_num)]; norm_num

@[simp] theorem negDoublingMap_one : negDoublingMap 1 = 0 := by
  rw [negDoublingMap_of_gt (by norm_num)]; norm_num

theorem negDoublingMap_half : negDoublingMap (1 / 2) = 1 / 2 := by
  rw [negDoublingMap_def, ite_eq_right (lt_irrefl _), ite_eq_right (lt_irrefl _)]

/-- Left critical limit $T_{-2}(1 / 2-) = 0$. -/
theorem limLeft_negDoublingMap : limLeft negDoublingMap (1 / 2) = 0 := by
  refine le_antisymm ?_ (le_csInf ⟨1, 0, ⟨le_rfl, by norm_num⟩, negDoublingMap_zero⟩ ?_)
  · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    let δ := min (ε / 4) (1 / 4)
    have hδ_le4 : δ ≤ 1 / 4 := min_le_right _ _
    have hδ_le_eps : δ ≤ ε / 4 := min_le_left _ _
    have hδ : 0 < δ := lt_min (by linarith) (by norm_num)
    let x : ℝ := 1 / 2 - δ
    have hx : x ∈ Ico (0 : ℝ) (1 / 2) := ⟨by dsimp [x]; linarith, by dsimp [x]; linarith⟩
    have hmem : negDoublingMap x ∈ negDoublingMap '' Ico 0 (1 / 2) := mem_image_of_mem _ hx
    have hfx : negDoublingMap x = 2 * δ := by
      rw [negDoublingMap_of_lt hx.2]; dsimp [x]; ring
    have hle :=
      csInf_le ⟨0, by rintro _ ⟨y, hy, rfl⟩; rw [negDoublingMap_of_lt hy.2]; linarith [hy.2]⟩ hmem
    rw [limLeft_def]; linarith
  · rintro _ ⟨y, hy, rfl⟩; rw [negDoublingMap_of_lt hy.2]; linarith [hy.2]

/-- Right critical limit $T_{-2}(1 / 2+) = 1$. -/
theorem limRight_negDoublingMap : limRight negDoublingMap (1 / 2) = 1 := by
  refine le_antisymm (csSup_le ⟨0, 1, ⟨by norm_num, le_rfl⟩, negDoublingMap_one⟩ ?_) ?_
  · rintro _ ⟨y, hy, rfl⟩; rw [negDoublingMap_of_gt hy.1]; linarith [hy.1]
  · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    let δ := min (ε / 4) (1 / 4)
    have hδ_le4 : δ ≤ 1 / 4 := min_le_right _ _
    have hδ_le_eps : δ ≤ ε / 4 := min_le_left _ _
    have hδ : 0 < δ := lt_min (by linarith) (by norm_num)
    let x : ℝ := 1 / 2 + δ
    have hx : x ∈ Ioc (1 / 2 : ℝ) 1 := ⟨by dsimp [x]; linarith, by dsimp [x]; linarith⟩
    have hmem : negDoublingMap x ∈ negDoublingMap '' Ioc (1 / 2) 1 := mem_image_of_mem _ hx
    have hfx : negDoublingMap x = 1 - 2 * δ := by
      rw [negDoublingMap_of_gt hx.1]; dsimp [x]; ring
    have hle :=
      le_csSup ⟨1, by rintro _ ⟨y, hy, rfl⟩; rw [negDoublingMap_of_gt hy.1]; linarith [hy.1]⟩ hmem
    rw [limRight_def]; linarith

/-- $T_{-2}$ is a decreasing Lorenz map with critical point $1 / 2$. -/
theorem isDecreasingLorenzMap_negDoublingMap : IsDecreasingLorenzMap negDoublingMap (1 / 2) := by
  refine ⟨⟨by norm_num, by norm_num⟩, ?_, ?_, ?_, ?_, ?_, negDoublingMap_zero, negDoublingMap_one,
    by rw [limLeft_negDoublingMap, limRight_negDoublingMap]; norm_num⟩
  · intro x hx
    rcases lt_trichotomy x (1 / 2) with h | rfl | h
    · rw [negDoublingMap_of_lt h]; exact ⟨by linarith, by linarith [hx.1]⟩
    · rw [negDoublingMap_half]; norm_num
    · rw [negDoublingMap_of_gt h]; exact ⟨by linarith [hx.2], by linarith⟩
  · have hEq : EqOn negDoublingMap (fun x : ℝ ↦ 1 - 2 * x) (Ico 0 (1 / 2)) :=
      fun _ hx ↦ negDoublingMap_of_lt hx.2
    exact (ContinuousOn.congr (by fun_prop) hEq)
  · intro x hx y hy hxy
    rw [negDoublingMap_of_lt hx.2, negDoublingMap_of_lt hy.2]; linarith
  · have hEq : EqOn negDoublingMap (fun x : ℝ ↦ 2 - 2 * x) (Ioc (1 / 2) 1) :=
      fun _ hx ↦ negDoublingMap_of_gt hx.1
    exact (ContinuousOn.congr (by fun_prop) hEq)
  · intro x hx y hy hxy
    rw [negDoublingMap_of_gt hx.1, negDoublingMap_of_gt hy.1]; linarith

/-- Branch relation between $T_{-2}$ and $\pi_{-2}$: $T_{-2}(\pi_{-2}(u)) = \pi_{-2}(\sigma(u))$
whenever $\pi_{-2}(u) \ne 1 / 2$. -/
theorem negDoublingMap_piNegTwo_of_ne_half {u : ℕ → Sym} (h : piNegTwo u ≠ 1 / 2) :
    negDoublingMap (piNegTwo u) = piNegTwo (shift 1 u) := by
  have hrec := piNegTwo_eq_head_shift u
  rcases Sym.eq_one_or_eq_two (u 0) with hu0 | hu0
  · have hlt : piNegTwo u < 1 / 2 :=
      lt_of_le_of_ne (piNegTwo_le_half_of_head_one hu0) h
    rw [negDoublingMap_of_lt hlt, hrec, hu0, Sym.toReal_one]; ring
  · have hgt : 1 / 2 < piNegTwo u :=
      lt_of_le_of_ne (half_le_piNegTwo_of_head_two hu0) h.symm
    rw [negDoublingMap_of_gt hgt, hrec, hu0, Sym.toReal_two]; ring

private theorem abs_sub_piNegTwo_itinerary_le (n : ℕ) {x : ℝ} (hx : x ∈ Icc 0 1)
    (hx_not : x ∉ precriticalSet negDoublingMap (1 / 2)) :
    |x - piNegTwo (itinerary negDoublingMap (1 / 2) x)| ≤ (1 / 2 : ℝ) ^ n := by
  induction n generalizing x with
  | zero =>
    rw [pow_zero, abs_sub_le_iff]
    exact ⟨by linarith [hx.2, piNegTwo_nonneg (itinerary negDoublingMap (1 / 2) x)],
      by linarith [hx.1, piNegTwo_le_one (itinerary negDoublingMap (1 / 2) x)]⟩
  | succ n ih =>
    have hx_ne : x ≠ 1 / 2 := fun h ↦ by
      apply hx_not
      rw [mem_precriticalSet_iff]
      exact ⟨0, by rw [isDecreasingLorenzMap_negDoublingMap.precriticalLevel_zero,
        mem_singleton_iff]; exact h⟩
    have hfx_not : negDoublingMap x ∉ precriticalSet negDoublingMap (1 / 2) :=
      (isDecreasingLorenzMap_negDoublingMap.mem_precriticalSet_iff_of_ne hx hx_ne).not.mp hx_not
    have hfx_mem : negDoublingMap x ∈ Icc 0 1 := isDecreasingLorenzMap_negDoublingMap.mapsTo hx
    have ih' := ih hfx_mem hfx_not
    rw [← shift_one_itinerary] at ih'
    have hrec := piNegTwo_eq_head_shift (itinerary negDoublingMap (1 / 2) x)
    rcases lt_or_gt_of_ne hx_ne with hlt | hgt
    · have h0 : itinerary negDoublingMap (1 / 2) x 0 = .one :=
        itinerary_zero_eq_one_iff.mpr hlt
      rw [h0, Sym.toReal_one] at hrec
      have hfx : negDoublingMap x = 1 - 2 * x := negDoublingMap_of_lt hlt
      have hdiff : x - piNegTwo (itinerary negDoublingMap (1 / 2) x) =
          -(negDoublingMap x - piNegTwo (shift 1 (itinerary negDoublingMap (1 / 2) x))) / 2 := by
        rw [hrec, hfx]; ring
      rw [hdiff, abs_div, abs_neg, show |(2 : ℝ)| = 2 by norm_num, pow_succ]
      linarith
    · have h0 : itinerary negDoublingMap (1 / 2) x 0 = .two :=
        itinerary_zero_eq_two_iff.mpr hgt.le
      rw [h0, Sym.toReal_two] at hrec
      have hfx : negDoublingMap x = 2 - 2 * x := negDoublingMap_of_gt hgt
      have hdiff : x - piNegTwo (itinerary negDoublingMap (1 / 2) x) =
          -(negDoublingMap x - piNegTwo (shift 1 (itinerary negDoublingMap (1 / 2) x))) / 2 := by
        rw [hrec, hfx]; ring
      rw [hdiff, abs_div, abs_neg, show |(2 : ℝ)| = 2 by norm_num, pow_succ]
      linarith

/-- For every non-precritical $x \in [0, 1]$, $\pi_{-2}(\tau_{-2}(x)) = x$. -/
theorem piNegTwo_itinerary_negDoublingMap {x : ℝ} (hx : x ∈ Icc 0 1)
    (hx_not : x ∉ precriticalSet negDoublingMap (1 / 2)) :
    piNegTwo (itinerary negDoublingMap (1 / 2) x) = x := by
  have h0 : |x - piNegTwo (itinerary negDoublingMap (1 / 2) x)| = 0 := by
    refine le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ ?_) (abs_nonneg _)
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (1 / 2 : ℝ) < 1)
    linarith [abs_sub_piNegTwo_itinerary_le n hx hx_not]
  exact (sub_eq_zero.mp (abs_eq_zero.mp h0)).symm

/-- For every $x \in [0, 1]$, $\pi_{-2}(\tau_{-2}(x-)) = x$. -/
theorem piNegTwo_lowerItinerary_negDoublingMap {x : ℝ} (hx : x ∈ Icc 0 1) :
    piNegTwo (lowerItinerary negDoublingMap (1 / 2) x) = x := by
  by_contra hne
  let ε := |piNegTwo (lowerItinerary negDoublingMap (1 / 2) x) - x| / 2
  have hε : 0 < ε := half_pos (abs_pos.mpr (sub_ne_zero.mpr hne))
  rcases hx.1.eq_or_lt with rfl | hx_pos
  · rw [isDecreasingLorenzMap_negDoublingMap.lowerItinerary_zero, piNegTwo_eZero] at hne
    exact hne rfl
  · have htend_pi : Tendsto (fun y ↦ piNegTwo (itinerary negDoublingMap (1 / 2) y)) (𝓝[<] x)
        (𝓝 (piNegTwo (lowerItinerary negDoublingMap (1 / 2) x))) :=
      continuous_piNegTwo.continuousAt.tendsto.comp
        (isDecreasingLorenzMap_negDoublingMap.tendsto_itinerary_nhdsLT ⟨hx_pos, hx.2⟩)
    have hmem₁ : Metric.ball (piNegTwo (lowerItinerary negDoublingMap (1 / 2) x)) ε ∈
        𝓝 (piNegTwo (lowerItinerary negDoublingMap (1 / 2) x)) := Metric.ball_mem_nhds _ hε
    obtain ⟨u, hu, hsub⟩ := (mem_nhdsLT_iff_exists_Ioo_subset' hx_pos).mp (htend_pi hmem₁)
    let a := max (max u 0) (x - ε)
    have ha : a < x := max_lt (max_lt hu hx_pos) (by linarith)
    obtain ⟨y, hyIoo, hy_not⟩ :=
      isDecreasingLorenzMap_negDoublingMap.nonempty_Ioo_sdiff_precriticalSet ha
    have ha_y : max u 0 < y := (le_max_left _ _).trans_lt hyIoo.1
    have hy_mem : y ∈ Icc 0 1 := ⟨(le_max_right u 0).trans ha_y.le, hyIoo.2.le.trans hx.2⟩
    have hy_in : y ∈ Ioo u x := ⟨(le_max_left u 0).trans_lt ha_y, hyIoo.2⟩
    have hdist1 : |piNegTwo (lowerItinerary negDoublingMap (1 / 2) x) - y| < ε := by
      have hb : piNegTwo (itinerary negDoublingMap (1 / 2) y) ∈
          Metric.ball (piNegTwo (lowerItinerary negDoublingMap (1 / 2) x)) ε := hsub hy_in
      rw [Metric.mem_ball, Real.dist_eq, piNegTwo_itinerary_negDoublingMap hy_mem hy_not,
        abs_sub_comm] at hb
      exact hb
    have hdist2 : |y - x| < ε := by
      rw [abs_sub_comm, abs_of_pos (sub_pos.mpr hyIoo.2)]
      linarith [hyIoo.1, le_max_right (max u 0) (x - ε)]
    have htri := abs_sub_le (piNegTwo (lowerItinerary negDoublingMap (1 / 2) x)) y x
    dsimp [ε] at hdist1 hdist2
    linarith

/-- For every $x \in [0, 1]$, $\pi_{-2}(\tau_{-2}(x+)) = x$. -/
theorem piNegTwo_upperItinerary_negDoublingMap {x : ℝ} (hx : x ∈ Icc 0 1) :
    piNegTwo (upperItinerary negDoublingMap (1 / 2) x) = x := by
  by_contra hne
  let ε := |piNegTwo (upperItinerary negDoublingMap (1 / 2) x) - x| / 2
  have hε : 0 < ε := half_pos (abs_pos.mpr (sub_ne_zero.mpr hne))
  rcases hx.2.eq_or_lt with rfl | hx_lt
  · rw [isDecreasingLorenzMap_negDoublingMap.upperItinerary_one, piNegTwo_eOne] at hne
    exact hne rfl
  · have htend_pi : Tendsto (fun y ↦ piNegTwo (itinerary negDoublingMap (1 / 2) y)) (𝓝[>] x)
        (𝓝 (piNegTwo (upperItinerary negDoublingMap (1 / 2) x))) :=
      continuous_piNegTwo.continuousAt.tendsto.comp
        (isDecreasingLorenzMap_negDoublingMap.tendsto_itinerary_nhdsGT ⟨hx.1, hx_lt⟩)
    have hmem₁ : Metric.ball (piNegTwo (upperItinerary negDoublingMap (1 / 2) x)) ε ∈
        𝓝 (piNegTwo (upperItinerary negDoublingMap (1 / 2) x)) := Metric.ball_mem_nhds _ hε
    obtain ⟨u, hu, hsub⟩ := (mem_nhdsGT_iff_exists_Ioo_subset' hx_lt).mp (htend_pi hmem₁)
    let b := min (min u 1) (x + ε)
    have hb : x < b := lt_min (lt_min hu hx_lt) (by linarith)
    obtain ⟨y, hyIoo, hy_not⟩ :=
      isDecreasingLorenzMap_negDoublingMap.nonempty_Ioo_sdiff_precriticalSet hb
    have hy_le1 : y ≤ 1 := hyIoo.2.le.trans ((min_le_left _ _).trans (min_le_right u 1))
    have hy_mem : y ∈ Icc 0 1 := ⟨hx.1.trans hyIoo.1.le, hy_le1⟩
    have hy_u : y < u := hyIoo.2.trans_le ((min_le_left _ _).trans (min_le_left u 1))
    have hy_in : y ∈ Ioo x u := ⟨hyIoo.1, hy_u⟩
    have hdist1 : |piNegTwo (upperItinerary negDoublingMap (1 / 2) x) - y| < ε := by
      have hb' : piNegTwo (itinerary negDoublingMap (1 / 2) y) ∈
          Metric.ball (piNegTwo (upperItinerary negDoublingMap (1 / 2) x)) ε := hsub hy_in
      rw [Metric.mem_ball, Real.dist_eq, piNegTwo_itinerary_negDoublingMap hy_mem hy_not,
        abs_sub_comm] at hb'
      exact hb'
    have hdist2 : |y - x| < ε := by
      rw [abs_of_pos (sub_pos.mpr hyIoo.1)]
      linarith [hyIoo.2, min_le_right (min u 1) (x + ε)]
    have htri := abs_sub_le (piNegTwo (upperItinerary negDoublingMap (1 / 2) x)) y x
    dsimp [ε] at hdist1 hdist2
    linarith

private theorem negDoublingMap_precritical_inter_nonempty {u v : ℝ}
    (hu : 0 ≤ u) (huv : u < v) (hv : v ≤ 1) :
    (Ioo u v ∩ precriticalSet negDoublingMap (1 / 2)).Nonempty := by
  by_contra hnone
  rw [not_nonempty_iff_eq_empty, eq_empty_iff_forall_notMem] at hnone
  have hstep : ∀ n : ℕ, ∃ a b : ℝ, 0 ≤ a ∧ b ≤ 1 ∧ b - a = (2 : ℝ) ^ n * (v - u) ∧
      negDoublingMap^[n] '' Ioo u v = Ioo a b := by
    intro n
    induction n with
    | zero => exact ⟨u, v, hu, hv, by ring, by simp⟩
    | succ n ih =>
      obtain ⟨a, b, ha, hb, hlen, himg⟩ := ih
      have hno_half : (1 / 2 : ℝ) ∉ Ioo a b := by
        intro hc
        rw [← himg] at hc
        obtain ⟨y, hy, hy_eq⟩ := hc
        have hy_mem : y ∈ Icc 0 1 := ⟨hu.trans hy.1.le, hy.2.le.trans hv⟩
        classical
        have hex : ∃ m ≤ n, negDoublingMap^[m] y = 1 / 2 := ⟨n, le_rfl, hy_eq⟩
        let m := Nat.find hex
        have hm := Nat.find_spec hex
        refine hnone y ⟨hy, mem_precriticalSet_iff.mpr
          ⟨m, hy_mem, fun j hj hfj ↦ Nat.find_min hex hj ⟨hj.le.trans hm.1, hfj⟩, hm.2⟩⟩
      have hpos_len : a < b := by
        have h2 : (0 : ℝ) < (2 : ℝ) ^ n * (v - u) := mul_pos (pow_pos two_pos n) (sub_pos.mpr huv)
        linarith
      rcases le_or_gt b (1 / 2) with hb_half | ha_half
      · refine ⟨1 - 2 * b, 1 - 2 * a, by linarith, by linarith, by rw [pow_succ]; linarith, ?_⟩
        rw [Function.iterate_succ', image_comp, himg]
        ext z; simp only [mem_image, mem_Ioo]
        refine ⟨fun ⟨w, ⟨haw, hwb⟩, hwz⟩ ↦ ?_, fun ⟨hz1, hz2⟩ ↦ ?_⟩
        · rw [negDoublingMap_of_lt (hwb.trans_le hb_half)] at hwz
          exact ⟨by linarith, by linarith⟩
        · refine ⟨(1 - z) / 2, ⟨by linarith, by linarith⟩, ?_⟩
          rw [negDoublingMap_of_lt (by linarith)]; ring
      · have hle_a : 1 / 2 ≤ a := by
          by_contra hlt
          exact hno_half ⟨not_le.mp hlt, ha_half⟩
        refine ⟨2 - 2 * b, 2 - 2 * a, by linarith, by linarith, by rw [pow_succ]; linarith, ?_⟩
        rw [Function.iterate_succ', image_comp, himg]
        ext z; simp only [mem_image, mem_Ioo]
        refine ⟨fun ⟨w, ⟨haw, hwb⟩, hwz⟩ ↦ ?_, fun ⟨hz1, hz2⟩ ↦ ?_⟩
        · rw [negDoublingMap_of_gt (hle_a.trans_lt haw)] at hwz
          exact ⟨by linarith, by linarith⟩
        · refine ⟨(2 - z) / 2, ⟨by linarith, by linarith⟩, ?_⟩
          rw [negDoublingMap_of_gt (by linarith)]; ring
  obtain ⟨N, hN⟩ := pow_unbounded_of_one_lt (2 / (v - u)) (by norm_num : (1 : ℝ) < 2)
  obtain ⟨a, b, ha, hb, hlen, _⟩ := hstep N
  have h1 : 1 < (2 : ℝ) ^ N * (v - u) := by
    have hvu : 0 < v - u := sub_pos.mpr huv
    have : 2 < (2 : ℝ) ^ N * (v - u) := (div_lt_iff₀ hvu).mp hN
    linarith
  linarith

/-- $T_{-2}$ is a topologically expansive decreasing Lorenz map with critical point $1 / 2$. -/
theorem isExpansiveDecreasingLorenzMap_negDoublingMap :
    IsExpansiveDecreasingLorenzMap negDoublingMap (1 / 2) :=
  isExpansiveDecreasingLorenzMap_iff_inter_Ioo.mpr
    ⟨isDecreasingLorenzMap_negDoublingMap, fun _ _ hu huv hv ↦
      negDoublingMap_precritical_inter_nonempty hu huv hv⟩

/-- Left kneading invariant $k_-(T_{-2}) = \ell_0 = 1(12)^\infty$. -/
theorem kneadingNeg_negDoublingMap : kneadingNeg negDoublingMap (1 / 2) = ellZero := by
  have hpi : piNegTwo (kneadingNeg negDoublingMap (1 / 2)) = 1 / 2 :=
    piNegTwo_lowerItinerary_negDoublingMap isDecreasingLorenzMap_negDoublingMap.c_mem_Icc
  rcases piNegTwo_eq_half_iff.mp hpi with h | h
  · exact h
  · have h0 := isDecreasingLorenzMap_negDoublingMap.kneadingNeg_zero
    rw [h, rZero_zero] at h0; cases h0

/-- Right kneading invariant $k_+(T_{-2}) = r_0 = 2(21)^\infty$. -/
theorem kneadingPos_negDoublingMap : kneadingPos negDoublingMap (1 / 2) = rZero := by
  have hpi : piNegTwo (kneadingPos negDoublingMap (1 / 2)) = 1 / 2 :=
    piNegTwo_upperItinerary_negDoublingMap isDecreasingLorenzMap_negDoublingMap.c_mem_Icc
  rcases piNegTwo_eq_half_iff.mp hpi with h | h
  · have h0 := isDecreasingLorenzMap_negDoublingMap.kneadingPos_zero
    rw [h, ellZero_zero] at h0; cases h0
  · exact h

/-- Remark: the kneading space of $T_{-2}$ is the full two-symbol shift
$\Omega(T_{-2}) = \{1, 2\}^{\mathbb{N}}$. -/
theorem kneadingSpace_negDoublingMap :
    kneadingSpace negDoublingMap (1 / 2) = Set.univ := by
  rw [isDecreasingLorenzMap_negDoublingMap.kneadingSpace_eq_omegaSpace,
    kneadingNeg_negDoublingMap, kneadingPos_negDoublingMap, omegaSpace_ellZero_rZero_eq_univ]

/-- For any sequence $u \in \{1, 2\}^{\mathbb{N}}$ whose forward shifts never hit $\ell_0$ or $r_0$,
the address $\pi_{-2}(u)$ is non-precritical and $\tau_{-2}(\pi_{-2}(u)) = u$. -/
theorem itinerary_negDoublingMap_piNegTwo {u : ℕ → Sym}
    (hno : ∀ n : ℕ, shift n u ≠ ellZero ∧ shift n u ≠ rZero) :
    itinerary negDoublingMap (1 / 2) (piNegTwo u) = u := by
  have hne : ∀ n : ℕ, negDoublingMap^[n] (piNegTwo u) = piNegTwo (shift n u) ∧
      piNegTwo (shift n u) ≠ 1 / 2 := by
    intro n
    induction n with
    | zero =>
      refine ⟨by simp, fun h ↦ ?_⟩
      rcases piNegTwo_eq_half_iff.mp h with heq | heq
      · exact (hno 0).1 (by simpa using heq)
      · exact (hno 0).2 (by simpa using heq)
    | succ n ih =>
      obtain ⟨hfn, hne_half⟩ := ih
      have hfn1 : negDoublingMap^[n + 1] (piNegTwo u) = piNegTwo (shift (n + 1) u) := by
        rw [Function.iterate_succ_apply', hfn, negDoublingMap_piNegTwo_of_ne_half hne_half,
          ← shift_add, add_comm]
      refine ⟨hfn1, fun h ↦ ?_⟩
      rcases piNegTwo_eq_half_iff.mp h with heq | heq
      · exact (hno (n + 1)).1 heq
      · exact (hno (n + 1)).2 heq
  ext n
  rw [itinerary_apply, (hne n).1]
  have hhalf := (hne n).2
  rcases Sym.eq_one_or_eq_two (u n) with hn | hn
  · have hn0 : shift n u 0 = .one := by simpa using hn
    have hlt : piNegTwo (shift n u) < 1 / 2 :=
      lt_of_le_of_ne (piNegTwo_le_half_of_head_one hn0) hhalf
    rw [ite_eq_left hlt, hn]
  · have hn0 : shift n u 0 = .two := by simpa using hn
    have hgt : 1 / 2 < piNegTwo (shift n u) :=
      lt_of_le_of_ne (half_le_piNegTwo_of_head_two hn0) hhalf.symm
    rw [ite_eq_right (not_lt_of_gt hgt), hn]

/-- The $3 / 8$ counterexample remark (Section 4): $\pi_{-2}(1 1 r_0) = 3 / 8$, whereas
$\tau_{-2}(3 / 8-) = 1 1 \ell_0 \ne 1 1 r_0$. -/
theorem piNegTwo_consSym_one_one_rZero :
    piNegTwo (consSym .one (consSym .one rZero)) = 3 / 8 := by
  simp only [piNegTwo_consSym_one, piNegTwo_rZero]
  norm_num

/-- The lower itinerary of $T_{-2}$ at $3 / 8$ is $1 1 \ell_0$. -/
theorem lowerItinerary_negDoublingMap_three_eighths :
    lowerItinerary negDoublingMap (1 / 2) (3 / 8) = consSym .one (consSym .one ellZero) := by
  have hmem : (3 / 8 : ℝ) ∈ precriticalLevel negDoublingMap (1 / 2) 2 := by
    refine ⟨⟨by norm_num, by norm_num⟩, fun j hj ↦ ?_, ?_⟩
    · interval_cases j
      · norm_num
      · rw [Function.iterate_one, negDoublingMap_of_lt (by norm_num)]; norm_num
    · have h1 : negDoublingMap (3 / 8) = 1 / 4 := by
        rw [negDoublingMap_of_lt (by norm_num)]; norm_num
      change negDoublingMap^[1 + 1] (3 / 8) = 1 / 2
      rw [Function.iterate_succ_apply, Function.iterate_one, h1, negDoublingMap_of_lt (by norm_num)]
      norm_num
  have hLU :=
    (isDecreasingLorenzMap_negDoublingMap.lower_upper_itinerary_of_mem_precriticalLevel 2 hmem).1
      (by decide)
  rw [hLU.1, kneadingNeg_negDoublingMap]
  have h0 : itinerary negDoublingMap (1 / 2) (3 / 8) 0 = .one := by
    rw [itinerary_zero_eq_one_iff]; norm_num
  have h1 : itinerary negDoublingMap (1 / 2) (3 / 8) 1 = .one := by
    rw [itinerary_apply, Function.iterate_one, negDoublingMap_of_lt (by norm_num)]
    rw [ite_eq_left (by norm_num : 1 - 2 * (3 / 8 : ℝ) < 1 / 2)]
  ext (_ | _ | k)
  · rw [prependWord_lt _ _ (by omega), prefixWord_apply]; exact h0
  · rw [prependWord_lt _ _ (by omega), prefixWord_apply]; exact h1
  · rw [consSym_succ, consSym_succ, prependWord_ge _ _ (by omega), show k + 2 - 2 = k by omega]

/-! ### 2. Completed maps, survivor sets, and topological cover entropies -/

/-- Left-completed map $\widetilde{f}_-(x)$, replacing $f(c)$ with $f(c-)$. -/
noncomputable def leftCompletedMap (f : ℝ → ℝ) (c : ℝ) : ℝ → ℝ :=
  Function.update f c (limLeft f c)

theorem leftCompletedMap_def (f : ℝ → ℝ) (c : ℝ) :
    leftCompletedMap f c = Function.update f c (limLeft f c) := rfl

@[simp] theorem leftCompletedMap_self (f : ℝ → ℝ) (c : ℝ) :
    leftCompletedMap f c c = limLeft f c := by
  rw [leftCompletedMap_def, Function.update_self]

@[simp] theorem leftCompletedMap_of_ne (f : ℝ → ℝ) {c x : ℝ} (hx : x ≠ c) :
    leftCompletedMap f c x = f x := by
  rw [leftCompletedMap_def, Function.update_of_ne hx]

/-- Right-completed map $\widetilde{f}_+(x)$, replacing $f(c)$ with $f(c+)$. -/
noncomputable def rightCompletedMap (f : ℝ → ℝ) (c : ℝ) : ℝ → ℝ :=
  Function.update f c (limRight f c)

theorem rightCompletedMap_def (f : ℝ → ℝ) (c : ℝ) :
    rightCompletedMap f c = Function.update f c (limRight f c) := rfl

@[simp] theorem rightCompletedMap_self (f : ℝ → ℝ) (c : ℝ) :
    rightCompletedMap f c c = limRight f c := by
  rw [rightCompletedMap_def, Function.update_self]

@[simp] theorem rightCompletedMap_of_ne (f : ℝ → ℝ) {c x : ℝ} (hx : x ≠ c) :
    rightCompletedMap f c x = f x := by
  rw [rightCompletedMap_def, Function.update_of_ne hx]

/-- Completed map adapted to a hole $(a, b)$ around $c$: uses `leftCompletedMap` when $a = c < b$,
`rightCompletedMap` when $a < c = b$, and $f$ otherwise. -/
noncomputable def completedMap (f : ℝ → ℝ) (c a b : ℝ) : ℝ → ℝ :=
  if a = c ∧ c < b then leftCompletedMap f c
  else if a < c ∧ c = b then rightCompletedMap f c
  else f

theorem completedMap_def (f : ℝ → ℝ) (c a b : ℝ) :
    completedMap f c a b =
      if a = c ∧ c < b then leftCompletedMap f c
      else if a < c ∧ c = b then rightCompletedMap f c
      else f := rfl

/-- Away from $c$, `completedMap f c a b x = f x`. -/
@[simp] theorem completedMap_of_ne (f : ℝ → ℝ) {c a b x : ℝ} (hx : x ≠ c) :
    completedMap f c a b x = f x := by
  rw [completedMap_def]
  split_ifs <;> simp [hx]

/-- Survivor set $S_f(a, b)$ of points in $[0, 1]$ whose orbits under the completed map never
enter $(a, b)$ (and all of $[0, 1]$ when $b \le a$, i.e., for empty holes). -/
noncomputable def survivorSet (f : ℝ → ℝ) (c a b : ℝ) : Set ℝ :=
  if a < b then {x ∈ Icc 0 1 | ∀ n : ℕ, (completedMap f c a b)^[n] x ∉ Ioo a b} else Icc 0 1

theorem survivorSet_def (f : ℝ → ℝ) (c a b : ℝ) :
    survivorSet f c a b =
      if a < b then {x ∈ Icc 0 1 | ∀ n : ℕ, (completedMap f c a b)^[n] x ∉ Ioo a b}
      else Icc 0 1 := rfl

/-- Topological entropy of a decreasing Lorenz map, defined via its kneading shift
$\Omega(f)$ under the left shift $\sigma$. -/
noncomputable def dlmEntropy (f : ℝ → ℝ) (c : ℝ) : ℝ :=
  (Dynamics.coverEntropy (SymbolicDynamics.FullShift.shift 1) (kneadingSpace f c)).toReal

theorem dlmEntropy_def (f : ℝ → ℝ) (c : ℝ) :
    dlmEntropy f c =
      (Dynamics.coverEntropy (SymbolicDynamics.FullShift.shift 1) (kneadingSpace f c)).toReal := rfl

/-- Topological entropy of the survivor system $(S_f(a, b), \widetilde{f}_{a, b})$, coinciding
with `dlmEntropy f c` when $b \le a$ (empty hole). -/
noncomputable def survivorEntropy (f : ℝ → ℝ) (c a b : ℝ) : ℝ :=
  if a < b then (Dynamics.coverEntropy (completedMap f c a b) (survivorSet f c a b)).toReal
  else dlmEntropy f c

theorem survivorEntropy_def (f : ℝ → ℝ) (c a b : ℝ) :
    survivorEntropy f c a b =
      if a < b then (Dynamics.coverEntropy (completedMap f c a b) (survivorSet f c a b)).toReal
      else dlmEntropy f c := rfl

/-- Empty-hole remark: $S_f(c, c) = [0, 1]$ and
$h_{\mathrm{top}}(S_f(c, c)) = h_{\mathrm{top}}(f)$. -/
@[simp] theorem survivorSet_empty_hole (f : ℝ → ℝ) (c : ℝ) :
    survivorSet f c c c = Icc 0 1 := by
  rw [survivorSet_def, ite_eq_right (lt_irrefl c)]

/-- Empty-hole entropy coincides with full DLM entropy. -/
@[simp] theorem survivorEntropy_empty_hole (f : ℝ → ℝ) (c : ℝ) :
    survivorEntropy f c c c = dlmEntropy f c := by
  rw [survivorEntropy_def, ite_eq_right (lt_irrefl c)]

namespace IsDecreasingLorenzMap

variable {f : ℝ → ℝ} {c : ℝ}

/-- Left-completed map maps $[0, 1]$ to $[0, 1]$. -/
theorem mapsTo_leftCompletedMap (hf : IsDecreasingLorenzMap f c) :
    MapsTo (leftCompletedMap f c) (Icc 0 1) (Icc 0 1) := by
  intro x hx
  by_cases hxc : x = c
  · subst hxc; simpa using hf.limLeft_mem_Icc
  · rw [leftCompletedMap_of_ne f hxc]; exact hf.mapsTo hx

/-- Right-completed map maps $[0, 1]$ to $[0, 1]$. -/
theorem mapsTo_rightCompletedMap (hf : IsDecreasingLorenzMap f c) :
    MapsTo (rightCompletedMap f c) (Icc 0 1) (Icc 0 1) := by
  intro x hx
  by_cases hxc : x = c
  · subst hxc; simpa using hf.limRight_mem_Icc
  · rw [rightCompletedMap_of_ne f hxc]; exact hf.mapsTo hx

/-- `completedMap f c a b` maps $[0, 1]$ into $[0, 1]$. -/
theorem mapsTo_completedMap (hf : IsDecreasingLorenzMap f c) (a b : ℝ) :
    MapsTo (completedMap f c a b) (Icc 0 1) (Icc 0 1) := by
  rw [completedMap_def]
  split_ifs
  · exact hf.mapsTo_leftCompletedMap
  · exact hf.mapsTo_rightCompletedMap
  · exact hf.mapsTo

/-- `leftCompletedMap f c` is continuous on $[0, c]$. -/
theorem continuousOn_leftCompletedMap (hf : IsDecreasingLorenzMap f c) :
    ContinuousOn (leftCompletedMap f c) (Icc 0 c) := by
  intro x hx
  rcases hx.2.eq_or_lt with rfl | hxc
  · rw [ContinuousWithinAt, leftCompletedMap_self, ← insert_right_Ico hx.1, nhdsWithin_insert,
      tendsto_sup]
    refine ⟨?_, ?_⟩
    · rw [tendsto_pure_left]; intro s hs
      have hmem : leftCompletedMap f x x ∈ s := by
        simpa [leftCompletedMap_self] using mem_of_mem_nhds hs
      exact hmem
    · rw [nhdsWithin_Ico_eq_nhdsLT hf.c_pos]
      exact hf.tendsto_nhdsLT.congr' (by
        filter_upwards [self_mem_nhdsWithin] with y (hy : y < x)
        exact (leftCompletedMap_of_ne f hy.ne).symm)
  · have hc : ContinuousWithinAt f (Ico 0 c) x := hf.continuousOn_left x ⟨hx.1, hxc⟩
    have hmem : Ico 0 c ∈ 𝓝[Icc 0 c] x :=
      mem_nhdsWithin.mpr ⟨Iio c, isOpen_Iio, hxc, fun _ hy ↦ ⟨hy.2.1, hy.1⟩⟩
    have hc' : ContinuousWithinAt f (Icc 0 c) x := hc.mono_of_mem_nhdsWithin hmem
    have hev : leftCompletedMap f c =ᶠ[𝓝[Icc 0 c] x] f := by
      filter_upwards [hmem] with y hy
      exact leftCompletedMap_of_ne f hy.2.ne
    exact hc'.congr_of_eventuallyEq hev (leftCompletedMap_of_ne f hxc.ne)

/-- `rightCompletedMap f c` is continuous on $[c, 1]$. -/
theorem continuousOn_rightCompletedMap (hf : IsDecreasingLorenzMap f c) :
    ContinuousOn (rightCompletedMap f c) (Icc c 1) := by
  intro x hx
  rcases hx.1.eq_or_lt with hcx | hcx
  · subst hcx
    rw [ContinuousWithinAt, rightCompletedMap_self, ← insert_left_Ioc hx.2, nhdsWithin_insert,
      tendsto_sup]
    refine ⟨?_, ?_⟩
    · rw [tendsto_pure_left]; intro s hs
      have hmem : rightCompletedMap f c c ∈ s := by
        simpa [rightCompletedMap_self] using mem_of_mem_nhds hs
      exact hmem
    · rw [nhdsWithin_Ioc_eq_nhdsGT hf.c_lt_one]
      exact hf.tendsto_nhdsGT.congr' (by
        filter_upwards [self_mem_nhdsWithin] with y (hy : c < y)
        exact (rightCompletedMap_of_ne f hy.ne').symm)
  · have hc : ContinuousWithinAt f (Ioc c 1) x := hf.continuousOn_right x ⟨hcx, hx.2⟩
    have hmem : Ioc c 1 ∈ 𝓝[Icc c 1] x :=
      mem_nhdsWithin.mpr ⟨Ioi c, isOpen_Ioi, hcx, fun _ hy ↦ ⟨hy.1, hy.2.2⟩⟩
    have hc' : ContinuousWithinAt f (Icc c 1) x := hc.mono_of_mem_nhdsWithin hmem
    have hev : rightCompletedMap f c =ᶠ[𝓝[Icc c 1] x] f := by
      filter_upwards [hmem] with y hy
      exact rightCompletedMap_of_ne f hy.1.ne'
    exact hc'.congr_of_eventuallyEq hev (rightCompletedMap_of_ne f hcx.ne')

/-- For $a \le c \le b$ with $a < b$, `completedMap f c a b` is continuous on
$[0, 1] \setminus (a, b)$. -/
theorem continuousOn_completedMap (hf : IsDecreasingLorenzMap f c) {a b : ℝ}
    (hac : a ≤ c) (hcb : c ≤ b) (hab : a < b) :
    ContinuousOn (completedMap f c a b) (Icc 0 1 \ Ioo a b) := by
  have hsub : Icc 0 1 \ Ioo a b ⊆ Icc 0 a ∪ Icc b 1 := by
    rintro x ⟨⟨hx0, hx1⟩, hx_not⟩
    rw [mem_Ioo, not_and_or, not_lt, not_lt] at hx_not
    exact hx_not.elim (fun hxa ↦ Or.inl ⟨hx0, hxa⟩) (fun hbx ↦ Or.inr ⟨hbx, hx1⟩)
  have hleft : ContinuousOn (completedMap f c a b) (Icc 0 a) := by
    by_cases heq : a = c
    · subst heq
      rw [completedMap_def, ite_eq_left ⟨rfl, hab⟩]
      exact hf.continuousOn_leftCompletedMap
    · have hac_lt : a < c := lt_of_le_of_ne hac heq
      have hsub_a : Icc 0 a ⊆ Ico 0 c := fun x hx ↦ ⟨hx.1, hx.2.trans_lt hac_lt⟩
      have heq_on : EqOn (completedMap f c a b) f (Icc 0 a) := fun x hx ↦
        completedMap_of_ne f (hx.2.trans_lt hac_lt).ne
      exact (hf.continuousOn_left.mono hsub_a).congr heq_on
  have hright : ContinuousOn (completedMap f c a b) (Icc b 1) := by
    by_cases heq : c = b
    · subst heq
      rw [completedMap_def, ite_eq_right (fun h ↦ h.2.ne rfl), ite_eq_left ⟨hab, rfl⟩]
      exact hf.continuousOn_rightCompletedMap
    · have hcb_lt : c < b := lt_of_le_of_ne hcb heq
      have hsub_b : Icc b 1 ⊆ Ioc c 1 := fun x hx ↦ ⟨hcb_lt.trans_le hx.1, hx.2⟩
      have heq_on : EqOn (completedMap f c a b) f (Icc b 1) := fun x hx ↦
        completedMap_of_ne f (hcb_lt.trans_le hx.1).ne'
      exact (hf.continuousOn_right.mono hsub_b).congr heq_on
  exact (hleft.union_of_isClosed hright isClosed_Icc isClosed_Icc).mono hsub

/-- Forward invariance of the survivor set $S_f(a, b)$ under `completedMap f c a b`. -/
theorem mapsTo_survivorSet (hf : IsDecreasingLorenzMap f c) (a b : ℝ) :
    MapsTo (completedMap f c a b) (survivorSet f c a b) (survivorSet f c a b) := by
  rw [survivorSet_def]
  split_ifs with hab
  · rintro x ⟨hx, hx_surv⟩
    refine ⟨hf.mapsTo_completedMap a b hx, fun n ↦ ?_⟩
    rw [← Function.iterate_succ_apply]
    exact hx_surv (n + 1)
  · exact hf.mapsTo_completedMap a b

private noncomputable def survivorLevel (T : ℝ → ℝ) (S₀ : Set ℝ) : ℕ → Set ℝ
  | 0 => S₀
  | n + 1 => S₀ ∩ T ⁻¹' survivorLevel T S₀ n

/-- Closedness of the survivor set $S_f(a, b)$ whenever $a \le c \le b$. -/
theorem isClosed_survivorSet (hf : IsDecreasingLorenzMap f c) {a b : ℝ}
    (hac : a ≤ c) (hcb : c ≤ b) : IsClosed (survivorSet f c a b) := by
  rw [survivorSet_def]
  split_ifs with hab
  · let T := completedMap f c a b
    let S₀ : Set ℝ := Icc 0 1 \ Ioo a b
    have hS₀_closed : IsClosed S₀ := isClosed_Icc.sdiff isOpen_Ioo
    have hcont : ContinuousOn T S₀ := hf.continuousOn_completedMap hac hcb hab
    have hS_closed : ∀ n : ℕ, IsClosed (survivorLevel T S₀ n) ∧
        (∀ x, x ∈ survivorLevel T S₀ n ↔ x ∈ Icc 0 1 ∧ ∀ j ≤ n, T^[j] x ∉ Ioo a b) := by
      intro n
      induction n with
      | zero =>
        refine ⟨hS₀_closed, fun x ↦ ⟨fun ⟨hx, hnot⟩ ↦ ⟨hx, fun j hj ↦ ?_⟩, fun ⟨hx, hnot⟩ ↦ ?_⟩⟩
        · rw [Nat.le_zero.mp hj]; exact hnot
        · exact ⟨hx, hnot 0 le_rfl⟩
      | succ n ih =>
        refine ⟨hcont.preimage_isClosed_of_isClosed hS₀_closed ih.1, fun x ↦ ?_⟩
        rw [survivorLevel, mem_inter_iff, mem_preimage, ih.2]
        refine ⟨fun ⟨⟨hx, hx0⟩, _, hTnot⟩ ↦ ⟨hx, fun j hj ↦ ?_⟩, fun ⟨hx, hnot⟩ ↦ ?_⟩
        · cases j with
          | zero => exact hx0
          | succ j =>
            rw [Function.iterate_succ_apply]
            exact hTnot j (Nat.le_of_succ_le_succ hj)
        · refine ⟨⟨hx, hnot 0 (Nat.zero_le _)⟩, hf.mapsTo_completedMap a b hx, fun j hj ↦ ?_⟩
          rw [← Function.iterate_succ_apply]
          exact hnot (j + 1) (Nat.succ_le_succ hj)
    have h_eq : {x ∈ Icc 0 1 | ∀ n : ℕ, T^[n] x ∉ Ioo a b} = ⋂ n : ℕ, survivorLevel T S₀ n := by
      ext x
      simp only [Set.mem_ofPred_eq, mem_iInter, (hS_closed _).2]
      exact ⟨fun ⟨hx, hnot⟩ n ↦ ⟨hx, fun j _ ↦ hnot j⟩,
        fun h ↦ ⟨(h 0).1, fun n ↦ (h n).2 n le_rfl⟩⟩
    rw [h_eq]
    exact isClosed_iInter fun n ↦ (hS_closed n).1
  · exact isClosed_Icc

/-- Compactness of the survivor set $S_f(a, b)$ whenever $a \le c \le b$. -/
theorem isCompact_survivorSet (hf : IsDecreasingLorenzMap f c) {a b : ℝ}
    (hac : a ≤ c) (hcb : c ≤ b) : IsCompact (survivorSet f c a b) := by
  refine (isCompact_Icc (a := (0 : ℝ)) (b := 1)).of_isClosed_subset
    (hf.isClosed_survivorSet hac hcb) ?_
  rw [survivorSet_def]
  split_ifs
  · exact fun _ hx ↦ hx.1
  · exact Subset.rfl

end IsDecreasingLorenzMap

/-- For the left endpoint hole $(0, b)$ with $1 / 2 \le b$, any survivor of $T_{-2}$ is either the
fixed point $2 / 3$ or eventually maps into $\{0, 1\}$. -/
theorem survivorSet_negDoublingMap_zero_left_subset {b : ℝ} (hb : 1 / 2 ≤ b) :
    survivorSet negDoublingMap (1 / 2) 0 b ⊆
      {2 / 3} ∪ ⋃ n : ℕ, (completedMap negDoublingMap (1 / 2) 0 b)^[n] ⁻¹' {0, 1} := by
  rw [survivorSet_def, ite_eq_left (by linarith)]
  let T := completedMap negDoublingMap (1 / 2) 0 b
  rintro x ⟨hxIcc, hx_surv⟩
  have hT_half : T (1 / 2) = 0 ∨ T (1 / 2) = 1 ∨ T (1 / 2) = 1 / 2 := by
    change completedMap negDoublingMap (1 / 2) 0 b (1 / 2) = 0 ∨
      completedMap negDoublingMap (1 / 2) 0 b (1 / 2) = 1 ∨
      completedMap negDoublingMap (1 / 2) 0 b (1 / 2) = 1 / 2
    rw [completedMap_def]
    split_ifs
    · exact Or.inl (by simpa [leftCompletedMap_self] using limLeft_negDoublingMap)
    · exact Or.inr (Or.inl (by simpa [rightCompletedMap_self] using limRight_negDoublingMap))
    · exact Or.inr (Or.inr negDoublingMap_half)
  by_cases hev : ∃ n : ℕ, T^[n] x = 0 ∨ T^[n] x = 1
  · obtain ⟨n, hn⟩ := hev
    exact Or.inr (mem_iUnion.mpr ⟨n, hn⟩)
  · push Not at hev
    left
    have hge : ∀ n : ℕ, 1 / 2 < T^[n] x := by
      intro n
      have hx_not_Ioo := hx_surv n
      have hx_Icc := (isDecreasingLorenzMap_negDoublingMap.mapsTo_completedMap 0 b).iterate n hxIcc
      rw [mem_Ioo, not_and_or, not_lt, not_lt] at hx_not_Ioo
      rcases hx_not_Ioo with hle0 | hge_b
      · exfalso; exact (hev n).1 (le_antisymm hle0 hx_Icc.1)
      · have hne_half : T^[n] x ≠ 1 / 2 := by
          intro hhalf
          have hb_eq : b = 1 / 2 := le_antisymm (hhalf ▸ hge_b) hb
          rcases hT_half with h0 | h1 | hhalf'
          · exact (hev (n + 1)).1 (by rw [Function.iterate_succ_apply', hhalf]; exact h0)
          · exact (hev (n + 1)).2 (by rw [Function.iterate_succ_apply', hhalf]; exact h1)
          · have h12 : (0 : ℝ) < 1 / 2 ∧ (1 / 2 : ℝ) = b := ⟨by norm_num, hb_eq.symm⟩
            have hT_eq : T (1 / 2) = 1 := by
              change completedMap negDoublingMap (1 / 2) 0 b (1 / 2) = 1
              rw [completedMap_def, ite_eq_right (fun h ↦ by norm_num at h), ite_eq_left h12,
                rightCompletedMap_self, limRight_negDoublingMap]
            linarith
        exact lt_of_le_of_ne (hb.trans hge_b) hne_half.symm
    have hstep : ∀ n : ℕ, T^[n + 1] x - 2 / 3 = (-2 : ℝ) * (T^[n] x - 2 / 3) := by
      intro n
      have hgt := hge n
      have hne : T^[n] x ≠ 1 / 2 := hgt.ne'
      rw [Function.iterate_succ_apply']
      change completedMap negDoublingMap (1 / 2) 0 b (T^[n] x) - 2 / 3 =
        (-2 : ℝ) * (T^[n] x - 2 / 3)
      rw [completedMap_of_ne _ hne, negDoublingMap_of_gt hgt]
      ring
    have hpow : ∀ n : ℕ, |T^[n] x - 2 / 3| = (2 : ℝ) ^ n * |x - 2 / 3| := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        rw [hstep n, abs_mul, show |(-2 : ℝ)| = 2 by norm_num, ih, pow_succ]; ring
    by_contra hne23
    have hpos : 0 < |x - 2 / 3| := abs_pos.mpr (sub_ne_zero.mpr hne23)
    obtain ⟨N, hN⟩ := pow_unbounded_of_one_lt (2 / |x - 2 / 3|) (by norm_num : (1 : ℝ) < 2)
    have hbd : |T^[N] x - 2 / 3| ≤ 1 := by
      have hmem := (isDecreasingLorenzMap_negDoublingMap.mapsTo_completedMap 0 b).iterate N hxIcc
      exact abs_le.mpr ⟨by linarith [hmem.1], by linarith [hmem.2]⟩
    have h2 : 2 < (2 : ℝ) ^ N * |x - 2 / 3| := (div_lt_iff₀ hpos).mp hN
    linarith [hpow N]

/-- Countability of the left-endpoint hole survivor set $S_{-2}(0, b)$ for $b \ge 1 / 2$. -/
theorem countable_survivorSet_negDoublingMap_zero_left {b : ℝ} (hb : 1 / 2 ≤ b) :
    (survivorSet negDoublingMap (1 / 2) 0 b).Countable := by
  refine Countable.mono (survivorSet_negDoublingMap_zero_left_subset hb) ?_
  refine (countable_singleton (2 / 3)).union (countable_iUnion fun n ↦ ?_)
  let T := completedMap negDoublingMap (1 / 2) 0 b
  have hfin : ∀ m : ℕ, (T^[m] ⁻¹' ({0, 1} : Set ℝ)).Finite := by
    intro m
    induction m with
    | zero => exact (finite_singleton 0).union (finite_singleton 1)
    | succ m ih =>
      have hpre : T^[m + 1] ⁻¹' ({0, 1} : Set ℝ) = T ⁻¹' (T^[m] ⁻¹' ({0, 1} : Set ℝ)) := by
        ext y; simp only [mem_preimage, Function.iterate_succ_apply]
      rw [hpre]
      let L : Set ℝ := Iio (1 / 2) ∩ negDoublingMap ⁻¹' (T^[m] ⁻¹' ({0, 1} : Set ℝ))
      let R : Set ℝ := Ioi (1 / 2) ∩ negDoublingMap ⁻¹' (T^[m] ⁻¹' ({0, 1} : Set ℝ))
      have hsub : T ⁻¹' (T^[m] ⁻¹' ({0, 1} : Set ℝ)) ⊆ {(1 / 2 : ℝ)} ∪ (L ∪ R) := by
        intro y hy
        rcases lt_trichotomy y (1 / 2) with h | rfl | h
        · refine Or.inr (Or.inl ⟨h, ?_⟩)
          simpa only [mem_preimage, T, completedMap_of_ne _ h.ne] using hy
        · exact Or.inl rfl
        · refine Or.inr (Or.inr ⟨h, ?_⟩)
          simpa only [mem_preimage, T, completedMap_of_ne _ h.ne'] using hy
      have hinjL : InjOn negDoublingMap L := fun x hx y hy hxy ↦ by
        rw [negDoublingMap_of_lt hx.1, negDoublingMap_of_lt hy.1] at hxy; linarith
      have hinjR : InjOn negDoublingMap R := fun x hx y hy hxy ↦ by
        rw [negDoublingMap_of_gt hx.1, negDoublingMap_of_gt hy.1] at hxy; linarith
      have hL_sub : negDoublingMap '' L ⊆ T^[m] ⁻¹' ({0, 1} : Set ℝ) := by
        rintro _ ⟨y, hy, rfl⟩; exact hy.2
      have hR_sub : negDoublingMap '' R ⊆ T^[m] ⁻¹' ({0, 1} : Set ℝ) := by
        rintro _ ⟨y, hy, rfl⟩; exact hy.2
      have hL_fin : L.Finite := (Set.finite_image_iff hinjL).mp (ih.subset hL_sub)
      have hR_fin : R.Finite := (Set.finite_image_iff hinjR).mp (ih.subset hR_sub)
      exact ((finite_singleton (1 / 2 : ℝ)).union (hL_fin.union hR_fin)).subset hsub
  exact (hfin n).countable

/-- Symmetric right-endpoint hole survivor set inclusion for $S_{-2}(a, 1)$ ($a \le 1 / 2$). -/
theorem survivorSet_negDoublingMap_one_right_subset {a : ℝ} (ha : a ≤ 1 / 2) :
    survivorSet negDoublingMap (1 / 2) a 1 ⊆
      {1 / 3} ∪ ⋃ n : ℕ, (completedMap negDoublingMap (1 / 2) a 1)^[n] ⁻¹' {0, 1} := by
  rw [survivorSet_def, ite_eq_left (by linarith)]
  let T := completedMap negDoublingMap (1 / 2) a 1
  rintro x ⟨hxIcc, hx_surv⟩
  by_cases hev : ∃ n : ℕ, T^[n] x = 0 ∨ T^[n] x = 1
  · obtain ⟨n, hn⟩ := hev
    exact Or.inr (mem_iUnion.mpr ⟨n, hn⟩)
  · push Not at hev
    left
    have hlt : ∀ n : ℕ, T^[n] x < 1 / 2 := by
      intro n
      have hx_not_Ioo := hx_surv n
      have hx_Icc := (isDecreasingLorenzMap_negDoublingMap.mapsTo_completedMap a 1).iterate n hxIcc
      rw [mem_Ioo, not_and_or, not_lt, not_lt] at hx_not_Ioo
      rcases hx_not_Ioo with hle_a | hge1
      · have hne_half : T^[n] x ≠ 1 / 2 := by
          intro hhalf
          have ha_eq : a = 1 / 2 := le_antisymm ha (hhalf ▸ hle_a)
          have hT_eq : T (1 / 2) = 0 := by
            change completedMap negDoublingMap (1 / 2) a 1 (1 / 2) = 0
            rw [completedMap_def, ite_eq_left ⟨ha_eq, by norm_num⟩, leftCompletedMap_self,
              limLeft_negDoublingMap]
          exact (hev (n + 1)).1 (by rw [Function.iterate_succ_apply', hhalf]; exact hT_eq)
        exact lt_of_le_of_ne (hle_a.trans ha) hne_half
      · exfalso; exact (hev n).2 (le_antisymm hx_Icc.2 hge1)
    have hstep : ∀ n : ℕ, T^[n + 1] x - 1 / 3 = (-2 : ℝ) * (T^[n] x - 1 / 3) := by
      intro n
      have hlt_n := hlt n
      rw [Function.iterate_succ_apply']
      change completedMap negDoublingMap (1 / 2) a 1 (T^[n] x) - 1 / 3 =
        (-2 : ℝ) * (T^[n] x - 1 / 3)
      rw [completedMap_of_ne _ hlt_n.ne, negDoublingMap_of_lt hlt_n]
      ring
    have hpow : ∀ n : ℕ, |T^[n] x - 1 / 3| = (2 : ℝ) ^ n * |x - 1 / 3| := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        rw [hstep n, abs_mul, show |(-2 : ℝ)| = 2 by norm_num, ih, pow_succ]; ring
    by_contra hne13
    have hpos : 0 < |x - 1 / 3| := abs_pos.mpr (sub_ne_zero.mpr hne13)
    obtain ⟨N, hN⟩ := pow_unbounded_of_one_lt (2 / |x - 1 / 3|) (by norm_num : (1 : ℝ) < 2)
    have hbd : |T^[N] x - 1 / 3| ≤ 1 := by
      have hmem := (isDecreasingLorenzMap_negDoublingMap.mapsTo_completedMap a 1).iterate N hxIcc
      exact abs_le.mpr ⟨by linarith [hmem.1], by linarith [hmem.2]⟩
    have h2 : 2 < (2 : ℝ) ^ N * |x - 1 / 3| := (div_lt_iff₀ hpos).mp hN
    linarith [hpow N]

/-- Countability of the right-endpoint hole survivor set $S_{-2}(a, 1)$ for $a \le 1 / 2$. -/
theorem countable_survivorSet_negDoublingMap_one_right {a : ℝ} (ha : a ≤ 1 / 2) :
    (survivorSet negDoublingMap (1 / 2) a 1).Countable := by
  refine Countable.mono (survivorSet_negDoublingMap_one_right_subset ha) ?_
  refine (countable_singleton (1 / 3)).union (countable_iUnion fun n ↦ ?_)
  let T := completedMap negDoublingMap (1 / 2) a 1
  have hfin : ∀ m : ℕ, (T^[m] ⁻¹' ({0, 1} : Set ℝ)).Finite := by
    intro m
    induction m with
    | zero => exact (finite_singleton 0).union (finite_singleton 1)
    | succ m ih =>
      have hpre : T^[m + 1] ⁻¹' ({0, 1} : Set ℝ) = T ⁻¹' (T^[m] ⁻¹' ({0, 1} : Set ℝ)) := by
        ext y; simp only [mem_preimage, Function.iterate_succ_apply]
      rw [hpre]
      let L : Set ℝ := Iio (1 / 2) ∩ negDoublingMap ⁻¹' (T^[m] ⁻¹' ({0, 1} : Set ℝ))
      let R : Set ℝ := Ioi (1 / 2) ∩ negDoublingMap ⁻¹' (T^[m] ⁻¹' ({0, 1} : Set ℝ))
      have hsub : T ⁻¹' (T^[m] ⁻¹' ({0, 1} : Set ℝ)) ⊆ {(1 / 2 : ℝ)} ∪ (L ∪ R) := by
        intro y hy
        rcases lt_trichotomy y (1 / 2) with h | rfl | h
        · refine Or.inr (Or.inl ⟨h, ?_⟩)
          simpa only [mem_preimage, T, completedMap_of_ne _ h.ne] using hy
        · exact Or.inl rfl
        · refine Or.inr (Or.inr ⟨h, ?_⟩)
          simpa only [mem_preimage, T, completedMap_of_ne _ h.ne'] using hy
      have hinjL : InjOn negDoublingMap L := fun x hx y hy hxy ↦ by
        rw [negDoublingMap_of_lt hx.1, negDoublingMap_of_lt hy.1] at hxy; linarith
      have hinjR : InjOn negDoublingMap R := fun x hx y hy hxy ↦ by
        rw [negDoublingMap_of_gt hx.1, negDoublingMap_of_gt hy.1] at hxy; linarith
      have hL_sub : negDoublingMap '' L ⊆ T^[m] ⁻¹' ({0, 1} : Set ℝ) := by
        rintro _ ⟨y, hy, rfl⟩; exact hy.2
      have hR_sub : negDoublingMap '' R ⊆ T^[m] ⁻¹' ({0, 1} : Set ℝ) := by
        rintro _ ⟨y, hy, rfl⟩; exact hy.2
      have hL_fin : L.Finite := (Set.finite_image_iff hinjL).mp (ih.subset hL_sub)
      have hR_fin : R.Finite := (Set.finite_image_iff hinjR).mp (ih.subset hR_sub)
      exact ((finite_singleton (1 / 2 : ℝ)).union (hL_fin.union hR_fin)).subset hsub
  exact (hfin n).countable

end Papers.arxiv_2610_03327
