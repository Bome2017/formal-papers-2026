module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicolás Honorato-Droguett, "Linear-Time
   Transformations Between Connectivity Maintenance and Points Spreading on Linear and Cyclic
   Domains", arXiv:2608.22219, https://arxiv.org/abs/2608.22219. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2608_22219.CyclicUnwrap

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Cyclic Transformation and Theorem 1

This module formalizes the cyclic linear-time transformation of Section 3 (`sec:cyclic_case`)
in `arXiv:2608.22219`:

* `cyclicLength'`, `cyclicTransform`, `cyclicRecover`: the closed-form instance transformation
  and inverse solution recovery on `AddCircle L`.
* `thm_conn_edg_cyclic_conn_to_spread`, `thm_conn_edg_cyclic_spread_to_conn`,
  `thm_conn_edg_cyclic`: **Theorem 1** establishing
  `OPT_conn(P) = (|C| / r) * OPT_spread(P')` and `OPT_spread(P) = (|C| / r) * OPT_conn(P')`
  for both `minSum` and `minMax` objectives.
* `mapFinM`, `cyclicTransformM`, `cyclicRecoverM`: verified `FreeM RealRAMOp` algorithms
  executing in `3 * n + 5` and `3 * n + 1` Real-RAM operations (`O(n)`).
-/

public section

namespace Papers.arxiv_2608_22219

open Cslib (FreeM)

/-! ### Cyclic Transformation and Properties -/

/-- Transformed cycle length `|C'| = (r / |C|) * (n * (|C| + r) - |C|)`. -/
noncomputable def cyclicLength' (n : ℕ) (L r : ℝ) : ℝ :=
  (r / L) * ((n : ℝ) * (L + r) - L)

/-- Equation lemma for `cyclicLength'`. -/
theorem cyclicLength'_eq (n : ℕ) (L r : ℝ) :
    cyclicLength' n L r = (r / L) * ((n : ℝ) * (L + r) - L) := by rfl

/-- Transformed cyclic positions `p'_i = (r / |C|) * (i * (|C| + r) - p_i)` (0-indexed). -/
noncomputable def cyclicTransform {n : ℕ} (L r : ℝ) (P : Fin n → ℝ) (i : Fin n) : ℝ :=
  (r / L) * ((i.1 : ℝ) * (L + r) - P i)

/-- Equation lemma for `cyclicTransform`. -/
theorem cyclicTransform_eq {n : ℕ} (L r : ℝ) (P : Fin n → ℝ) (i : Fin n) :
    cyclicTransform L r P i = (r / L) * ((i.1 : ℝ) * (L + r) - P i) := by rfl

/-- Backward solution recovery `q_i = p_i - (|C| / r) * (q''_i - p'_i)` in lifted coordinates. -/
noncomputable def cyclicRecover {n : ℕ} (L r : ℝ) (P P' Q'' : Fin n → ℝ) (i : Fin n) : ℝ :=
  P i - (L / r) * (Q'' i - P' i)

/-- Equation lemma for `cyclicRecover`. -/
theorem cyclicRecover_eq {n : ℕ} (L r : ℝ) (P P' Q'' : Fin n → ℝ) (i : Fin n) :
    cyclicRecover L r P P' Q'' i = P i - (L / r) * (Q'' i - P' i) := by rfl

/-- For `n ≥ 2`, `0 < L`, `0 < r`, the transformed cycle length satisfies
`r < cyclicLength' n L r`. -/
theorem r_lt_cyclicLength' {n : ℕ} (hn : 2 ≤ n) {L r : ℝ} (hL : 0 < L) (hr : 0 < r) :
    r < cyclicLength' n L r := by
  rw [cyclicLength'_eq]
  have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have h1 : L < (n : ℝ) * (L + r) - L := by nlinarith
  have h2 : 1 < ((n : ℝ) * (L + r) - L) / L := (one_lt_div hL).mpr h1
  calc r = r * 1 := (mul_one r).symm
    _ < r * (((n : ℝ) * (L + r) - L) / L) := mul_lt_mul_of_pos_left h2 hr
    _ = (r / L) * ((n : ℝ) * (L + r) - L) := by ring

/-- Positivity of `cyclicLength' n L r` for `n ≥ 1`, `0 < L`, `0 < r`. -/
theorem cyclicLength'_pos {n : ℕ} (hn : 0 < n) {L r : ℝ} (hL : 0 < L) (hr : 0 < r) :
    0 < cyclicLength' n L r := by
  rw [cyclicLength'_eq]
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have h1 : (0 : ℝ) < (n : ℝ) * (L + r) - L := by nlinarith
  exact mul_pos (div_pos hr hL) h1

/-- Feasibility correspondence: `L ≤ n * r` implies `n * r ≤ cyclicLength' n L r`. -/
theorem cyclicLength'_ge_of_le {n : ℕ} {L r : ℝ} (hL : 0 < L) (hr : 0 < r) (hlen : L ≤ n * r) :
    n * r ≤ cyclicLength' n L r := by
  rw [cyclicLength'_eq]
  have hdiff : (r / L) * ((n : ℝ) * (L + r) - L) - n * r = r * (n * r - L) / L := by
    field_simp [hL.ne']
    ring
  have hnonneg : 0 ≤ r * (n * r - L) / L := div_nonneg (mul_nonneg hr.le (by linarith)) hL.le
  linarith

/-- Feasibility correspondence: `n * r ≤ L` implies `cyclicLength' n L r ≤ n * r`. -/
theorem cyclicLength'_le_of_ge {n : ℕ} {L r : ℝ} (hL : 0 < L) (hr : 0 < r) (hlen : n * r ≤ L) :
    cyclicLength' n L r ≤ n * r := by
  rw [cyclicLength'_eq]
  have hdiff : n * r - (r / L) * ((n : ℝ) * (L + r) - L) = r * (L - n * r) / L := by
    field_simp [hL.ne']
    ring
  have hnonneg : 0 ≤ r * (L - n * r) / L := div_nonneg (mul_nonneg hr.le (by linarith)) hL.le
  linarith

/-- Gap correspondence for `cyclicTransform`:
`g_i(P') = (r / L) * (L + r - g_i(P))` for every `i : Fin n`. -/
theorem cyclicGap_cyclicTransform {n : ℕ} (hn : 0 < n) (L r : ℝ) (P : Fin n → ℝ) (i : Fin n) :
    cyclicGap (cyclicLength' n L r) (cyclicTransform L r P) i =
      (r / L) * (L + r - cyclicGap L P i) := by
  by_cases hlt : i.1 + 1 < n
  · rw [cyclicGap_lt _ _ i hlt, cyclicGap_lt L P i hlt, cyclicTransform_eq, cyclicTransform_eq]
    push_cast
    ring
  · rw [cyclicGap_last _ _ i hlt, cyclicGap_last L P i hlt, cyclicTransform_eq, cyclicTransform_eq,
      cyclicLength'_eq]
    have hi_cast : (i.1 : ℝ) = (n : ℝ) - 1 := by
      have hi : i.1 = n - 1 := by omega
      rw [hi, Nat.cast_sub hn]
      simp
    simp only [Nat.cast_zero, zero_mul]
    rw [hi_cast]
    ring

/-- The transformed positions `cyclicTransform L r P` form a monotone lift within one revolution
of `cyclicLength' n L r` whenever `P` is a sorted lift within one revolution of `L`. -/
theorem cyclicTransform_isLift {n : ℕ} (hn : 0 < n) {L r : ℝ} (hL : 0 < L) (hr : 0 < r)
    {P : Fin n → ℝ} (hP_mono : Monotone P)
    (hP_wrap : P ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ ≤ P ⟨0, hn⟩ + L) :
    Monotone (cyclicTransform L r P) ∧
    cyclicTransform L r P ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ ≤
      cyclicTransform L r P ⟨0, hn⟩ + cyclicLength' n L r := by
  have hP_lift : IsCyclicLift L (fun i ↦ (P i : AddCircle L)) P :=
    isCyclicLift_iff.mpr ⟨hP_mono, fun _ ↦ hP_wrap, Equiv.refl _, fun _ ↦ rfl⟩
  have hgap_pos : ∀ i : Fin n, 0 < cyclicGap (cyclicLength' n L r) (cyclicTransform L r P) i := by
    intro i
    rw [cyclicGap_cyclicTransform hn L r P i]
    have hle_L : cyclicGap L P i ≤ L := by
      have hsum := sum_cyclicGap hn L P
      have hle := Finset.single_le_sum (fun j _ ↦ cyclicGap_nonneg_of_lift hP_lift j)
        (Finset.mem_univ i)
      linarith
    exact mul_pos (div_pos hr hL) (by linarith)
  constructor
  · exact monotone_of_cyclicGap_nonneg fun i ↦ (hgap_pos i).le
  · have hlast := hgap_pos ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩
    rw [cyclicGap_last _ _ ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ (by dsimp only; omega)] at hlast
    linarith

/-- Gap identity for backward recovery `cyclicRecover`:
`g_i(Q) = L + r - (L / r) * g_i(Q'')` for every `i : Fin n`. -/
theorem cyclicGap_cyclicRecover {n : ℕ} (hn : 0 < n) {L r : ℝ} (hL : 0 < L) (hr : 0 < r)
    (P Q'' : Fin n → ℝ) (i : Fin n) :
    cyclicGap L (cyclicRecover L r P (cyclicTransform L r P) Q'') i =
      L + r - (L / r) * cyclicGap (cyclicLength' n L r) Q'' i := by
  have hP'_gap := cyclicGap_cyclicTransform hn L r P i
  by_cases hlt : i.1 + 1 < n
  · rw [cyclicGap_lt L _ i hlt, cyclicGap_lt _ Q'' i hlt, cyclicRecover_eq, cyclicRecover_eq]
    rw [cyclicGap_lt _ _ i hlt, cyclicGap_lt L P i hlt] at hP'_gap
    have hmul : (L / r) * (cyclicTransform L r P ⟨i.1 + 1, hlt⟩ - cyclicTransform L r P i) =
        L + r - (P ⟨i.1 + 1, hlt⟩ - P i) := by
      rw [hP'_gap]
      field_simp [hL.ne', hr.ne']
    linarith
  · rw [cyclicGap_last L _ i hlt, cyclicGap_last _ Q'' i hlt, cyclicRecover_eq, cyclicRecover_eq]
    rw [cyclicGap_last _ _ i hlt, cyclicGap_last L P i hlt] at hP'_gap
    have hmul : (L / r) * (cyclicTransform L r P ⟨0, Nat.lt_of_le_of_lt (Nat.zero_le i.1) i.2⟩ +
        cyclicLength' n L r - cyclicTransform L r P i) =
        L + r - (P ⟨0, Nat.lt_of_le_of_lt (Nat.zero_le i.1) i.2⟩ + L - P i) := by
      rw [hP'_gap]
      field_simp [hL.ne', hr.ne']
    linarith

/-! ### Theorem 1 -/

private theorem cyclicCost_self {n : ℕ} {L : ℝ} (obj : Objective) (P : Fin n → AddCircle L) :
    cyclicCost L obj P P = 0 := by
  cases obj
  · rw [cyclicCost_minSum, cyclicCostOne_eq_sum_dist]
    simp
  · rw [cyclicCost_minMax]
    by_cases hn : 0 < n
    · apply le_antisymm
      · rw [cyclicCostInf_le_iff hn]
        intro i
        simp
      · exact cyclicCostInf_nonneg L P P
    · exact cyclicCostInf_of_not_pos hn L P P

/-- **Theorem 1 (Connectivity → Spreading direction)**:
for `n ≥ 1`, `r > 0`, `0 < L ≤ n * r`, and any sorted cyclic lift `P` on `AddCircle L`, the
transformed instance `P' = cyclicTransform L r P` on `AddCircle L'` (`L' = cyclicLength' n L r`)
satisfies `OPT_conn(P) = (L / r) * OPT_spread(P')` for both `minSum` and `minMax` objectives. -/
theorem thm_conn_edg_cyclic_conn_to_spread {n : ℕ} (hn : 0 < n) {L r : ℝ}
    (hL : 0 < L) (hr : 0 < r) (hlen : L ≤ n * r) (obj : Objective) {P : Fin n → ℝ}
    (hP_mono : Monotone P)
    (hP_wrap : P ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ ≤ P ⟨0, hn⟩ + L) :
    optCyclicConn L obj (fun i ↦ (P i : AddCircle L)) r =
      (L / r) * optCyclicSpread (cyclicLength' n L r) obj
        (fun i ↦ (cyclicTransform L r P i : AddCircle (cyclicLength' n L r))) r := by
  set L' := cyclicLength' n L r
  set P' := cyclicTransform L r P
  have hL'_pos : 0 < L' := cyclicLength'_pos hn hL hr
  have hL'_ge : n * r ≤ L' := cyclicLength'_ge_of_le hL hr hlen
  obtain ⟨hP'_mono, hP'_wrap⟩ := cyclicTransform_isLift hn hL hr hP_mono hP_wrap
  by_cases hn2 : 2 ≤ n
  · have hn0 : 0 < n := hn
    have hL'_gt_r : r < L' := r_lt_cyclicLength' hn2 hL hr
    apply le_antisymm
    · obtain ⟨Q'', _, _, hQ''_gaps, _, hQ''_dist, hQ''_opt⟩ :=
        exists_unwrapped_optimal_cyclicSpread hn0 hL'_pos hL'_ge obj hP'_mono hP'_wrap
      let Q := cyclicRecover L r P P' Q''
      have hQ_step : ∀ i : Fin n, cyclicGap L Q i ≤ r := by
        intro i
        rw [cyclicGap_cyclicRecover hn0 hL hr P Q'' i]
        have h2 : L ≤ (L / r) * cyclicGap L' Q'' i := by
          have := mul_le_mul_of_nonneg_left (hQ''_gaps i) (div_nonneg hL.le hr.le)
          rwa [div_mul_cancel₀ L hr.ne'] at this
        linarith
      have hQ_feas : IsCyclicConnFeasible L r (fun i ↦ (Q i : AddCircle L)) :=
        isCyclicConnFeasible_of_step_le hn0 hL hQ_step
      have hdist_le : ∀ i : Fin n,
          dist (P i : AddCircle L) (Q i : AddCircle L) ≤
            (L / r) * dist (P' i : AddCircle L') (Q'' i : AddCircle L') := by
        intro i
        rw [hQ''_dist i]
        calc dist (P i : AddCircle L) (Q i : AddCircle L)
            ≤ |P i - Q i| := addCircle_dist_coe_le_abs L (P i) (Q i)
          _ = |(L / r) * (Q'' i - P' i)| := by
              dsimp only [Q]; rw [cyclicRecover_eq, sub_sub_cancel]
          _ = (L / r) * |Q'' i - P' i| := by
              rw [abs_mul, abs_of_pos (div_pos hL hr)]
      calc optCyclicConn L obj (fun i ↦ (P i : AddCircle L)) r
          ≤ cyclicCost L obj (fun i ↦ (P i : AddCircle L)) (fun i ↦ (Q i : AddCircle L)) :=
            optCyclicConn_le L obj hQ_feas
        _ ≤ (L / r) * cyclicCost L' obj (fun i ↦ (P' i : AddCircle L'))
              (fun i ↦ (Q'' i : AddCircle L')) :=
            cyclicCost_le_mul_of_dist_le obj (div_nonneg hL.le hr.le) hdist_le
        _ = (L / r) * optCyclicSpread L' obj (fun i ↦ (P' i : AddCircle L')) r := by
            rw [hQ''_opt]
    · obtain ⟨Q, hQ_mono, hQ_wrap, hQ_gaps, hQ_disp, hQ_dist, hQ_opt⟩ :=
        exists_unwrapped_optimal_cyclicConn hn0 hL hlen obj hP_mono hP_wrap
      let Q' := cyclicTransform L r Q
      obtain ⟨hQ'_mono, hQ'_wrap⟩ := cyclicTransform_isLift hn0 hL hr hQ_mono hQ_wrap
      have hQ'_gaps : ∀ i : Fin n, r ≤ cyclicGap L' Q' i := by
        intro i
        rw [cyclicGap_cyclicTransform hn0 L r Q i]
        have hle : L ≤ L + r - cyclicGap L Q i := by linarith [hQ_gaps i]
        have := mul_le_mul_of_nonneg_left hle (div_nonneg hr.le hL.le)
        rwa [div_mul_cancel₀ r hL.ne'] at this
      have hQ'_feas : IsCyclicSpreadFeasible L' r (fun i ↦ (Q' i : AddCircle L')) :=
        isCyclicSpreadFeasible_iff.mpr
          ⟨Q', isCyclicLift_iff.mpr ⟨hQ'_mono, fun _ ↦ hQ'_wrap, Equiv.refl _, fun _ ↦ rfl⟩,
            hQ'_gaps⟩
      have hdist_eq : ∀ i : Fin n,
          dist (P i : AddCircle L) (Q i : AddCircle L) =
            (L / r) * dist (P' i : AddCircle L') (Q' i : AddCircle L') := by
        intro i
        have hdiff' : Q' i - P' i = -(r / L) * (Q i - P i) := by
          dsimp only [Q', P']
          rw [cyclicTransform_eq, cyclicTransform_eq]
          ring
        have hdisp' : |Q' i - P' i| ≤ L' / 2 := by
          rw [hdiff', abs_mul, abs_neg, abs_of_pos (div_pos hr hL)]
          have h1 : (r / L) * |Q i - P i| ≤ (r / L) * (L / 2) :=
            mul_le_mul_of_nonneg_left (hQ_disp i) (div_nonneg hr.le hL.le)
          have h2 : (r / L) * (L / 2) = r / 2 := by field_simp [hL.ne']
          linarith
        have hdist' : dist (P' i : AddCircle L') (Q' i : AddCircle L') = |Q' i - P' i| := by
          rw [dist_comm, dist_eq_norm, ← AddCircle.coe_sub,
            (AddCircle.norm_coe_eq_abs_iff L' hL'_pos.ne').mpr
              (by rw [abs_of_pos hL'_pos]; exact hdisp')]
        rw [hQ_dist i, hdist', hdiff', abs_mul, abs_neg, abs_of_pos (div_pos hr hL)]
        field_simp [hL.ne', hr.ne']
      calc (L / r) * optCyclicSpread L' obj (fun i ↦ (P' i : AddCircle L')) r
          ≤ (L / r) * cyclicCost L' obj (fun i ↦ (P' i : AddCircle L'))
              (fun i ↦ (Q' i : AddCircle L')) :=
            mul_le_mul_of_nonneg_left (optCyclicSpread_le L' obj hQ'_feas) (div_nonneg hL.le hr.le)
        _ = cyclicCost L obj (fun i ↦ (P i : AddCircle L)) (fun i ↦ (Q i : AddCircle L)) :=
            (cyclicCost_eq_mul_of_dist_eq obj (div_nonneg hL.le hr.le) hdist_eq).symm
        _ = optCyclicConn L obj (fun i ↦ (P i : AddCircle L)) r := hQ_opt
  · have hn1 : n = 1 := by omega
    subst hn1
    have hP_feas : IsCyclicConnFeasible L r (fun i ↦ (P i : AddCircle L)) := by
      refine isCyclicConnFeasible_iff.mpr
        ⟨P, isCyclicLift_iff.mpr ⟨hP_mono, fun _ ↦ hP_wrap, Equiv.refl _, fun _ ↦ rfl⟩, fun i ↦ ?_⟩
      rw [cyclicGap_last L P i (by omega)]
      have hi0 : i = ⟨0, by omega⟩ := Fin.ext (by omega)
      rw [hi0]
      simp only [Nat.cast_one, one_mul] at hlen
      linarith
    have hP'_feas : IsCyclicSpreadFeasible L' r (fun i ↦ (P' i : AddCircle L')) := by
      refine isCyclicSpreadFeasible_iff.mpr
        ⟨P', isCyclicLift_iff.mpr ⟨hP'_mono, fun _ ↦ hP'_wrap, Equiv.refl _, fun _ ↦ rfl⟩,
          fun i ↦ ?_⟩
      rw [cyclicGap_last L' P' i (by omega)]
      have hi0 : i = ⟨0, by omega⟩ := Fin.ext (by omega)
      rw [hi0]
      simp only [Nat.cast_one, one_mul] at hL'_ge
      linarith
    have hopt1 : optCyclicConn L obj (fun i ↦ (P i : AddCircle L)) r = 0 :=
      le_antisymm
        (le_trans (optCyclicConn_le L obj hP_feas) (le_of_eq (cyclicCost_self obj _)))
        (le_optCyclicConn L obj ⟨_, hP_feas⟩ fun Q _ ↦ cyclicCost_nonneg L obj _ Q)
    have hopt2 : optCyclicSpread L' obj (fun i ↦ (P' i : AddCircle L')) r = 0 :=
      le_antisymm
        (le_trans (optCyclicSpread_le L' obj hP'_feas) (le_of_eq (cyclicCost_self obj _)))
        (le_optCyclicSpread L' obj ⟨_, hP'_feas⟩ fun Q _ ↦ cyclicCost_nonneg L' obj _ Q)
    rw [hopt1, hopt2, mul_zero]

/-- **Theorem 1 (Spreading → Connectivity direction)**:
for `n ≥ 1`, `r > 0`, `n * r ≤ L`, and any sorted cyclic lift `P` on `AddCircle L`, the
transformed instance `P' = cyclicTransform L r P` on `AddCircle L'` (`L' = cyclicLength' n L r`)
satisfies `OPT_spread(P) = (L / r) * OPT_conn(P')` for both `minSum` and `minMax` objectives. -/
theorem thm_conn_edg_cyclic_spread_to_conn {n : ℕ} (hn : 0 < n) {L r : ℝ}
    (hL : 0 < L) (hr : 0 < r) (hlen : n * r ≤ L) (obj : Objective) {P : Fin n → ℝ}
    (hP_mono : Monotone P)
    (hP_wrap : P ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ ≤ P ⟨0, hn⟩ + L) :
    optCyclicSpread L obj (fun i ↦ (P i : AddCircle L)) r =
      (L / r) * optCyclicConn (cyclicLength' n L r) obj
        (fun i ↦ (cyclicTransform L r P i : AddCircle (cyclicLength' n L r))) r := by
  set L' := cyclicLength' n L r
  set P' := cyclicTransform L r P
  have hL'_pos : 0 < L' := cyclicLength'_pos hn hL hr
  have hL'_le : L' ≤ n * r := cyclicLength'_le_of_ge hL hr hlen
  obtain ⟨hP'_mono, hP'_wrap⟩ := cyclicTransform_isLift hn hL hr hP_mono hP_wrap
  by_cases hn2 : 2 ≤ n
  · have hn0 : 0 < n := hn
    have hL'_gt_r : r < L' := r_lt_cyclicLength' hn2 hL hr
    apply le_antisymm
    · obtain ⟨Q'', _, _, hQ''_gaps, _, hQ''_dist, hQ''_opt⟩ :=
        exists_unwrapped_optimal_cyclicConn hn0 hL'_pos hL'_le obj hP'_mono hP'_wrap
      let Q := cyclicRecover L r P P' Q''
      have hQ_gaps : ∀ i : Fin n, r ≤ cyclicGap L Q i := by
        intro i
        rw [cyclicGap_cyclicRecover hn0 hL hr P Q'' i]
        have h2 : (L / r) * cyclicGap L' Q'' i ≤ L := by
          have := mul_le_mul_of_nonneg_left (hQ''_gaps i) (div_nonneg hL.le hr.le)
          rwa [div_mul_cancel₀ L hr.ne'] at this
        linarith
      have hQ_mono : Monotone Q :=
        monotone_of_cyclicGap_nonneg fun i ↦ le_trans hr.le (hQ_gaps i)
      have hQ_wrap : Q ⟨n - 1, Nat.sub_lt hn0 Nat.one_pos⟩ ≤ Q ⟨0, hn0⟩ + L := by
        have hlast := hQ_gaps ⟨n - 1, Nat.sub_lt hn0 Nat.one_pos⟩
        rw [cyclicGap_last L Q ⟨n - 1, Nat.sub_lt hn0 Nat.one_pos⟩ (by dsimp only; omega)] at hlast
        linarith
      have hQ_feas : IsCyclicSpreadFeasible L r (fun i ↦ (Q i : AddCircle L)) :=
        isCyclicSpreadFeasible_iff.mpr
          ⟨Q, isCyclicLift_iff.mpr ⟨hQ_mono, fun _ ↦ hQ_wrap, Equiv.refl _, fun _ ↦ rfl⟩, hQ_gaps⟩
      have hdist_le : ∀ i : Fin n,
          dist (P i : AddCircle L) (Q i : AddCircle L) ≤
            (L / r) * dist (P' i : AddCircle L') (Q'' i : AddCircle L') := by
        intro i
        rw [hQ''_dist i]
        calc dist (P i : AddCircle L) (Q i : AddCircle L)
            ≤ |P i - Q i| := addCircle_dist_coe_le_abs L (P i) (Q i)
          _ = |(L / r) * (Q'' i - P' i)| := by
              dsimp only [Q]; rw [cyclicRecover_eq, sub_sub_cancel]
          _ = (L / r) * |Q'' i - P' i| := by
              rw [abs_mul, abs_of_pos (div_pos hL hr)]
      calc optCyclicSpread L obj (fun i ↦ (P i : AddCircle L)) r
          ≤ cyclicCost L obj (fun i ↦ (P i : AddCircle L)) (fun i ↦ (Q i : AddCircle L)) :=
            optCyclicSpread_le L obj hQ_feas
        _ ≤ (L / r) * cyclicCost L' obj (fun i ↦ (P' i : AddCircle L'))
              (fun i ↦ (Q'' i : AddCircle L')) :=
            cyclicCost_le_mul_of_dist_le obj (div_nonneg hL.le hr.le) hdist_le
        _ = (L / r) * optCyclicConn L' obj (fun i ↦ (P' i : AddCircle L')) r := by
            rw [hQ''_opt]
    · obtain ⟨Q, hQ_mono, hQ_wrap, hQ_gaps, hQ_disp, hQ_dist, hQ_opt⟩ :=
        exists_unwrapped_optimal_cyclicSpread hn0 hL hlen obj hP_mono hP_wrap
      let Q' := cyclicTransform L r Q
      obtain ⟨hQ'_mono, hQ'_wrap⟩ := cyclicTransform_isLift hn0 hL hr hQ_mono hQ_wrap
      have hQ'_gaps : ∀ i : Fin n, cyclicGap L' Q' i ≤ r := by
        intro i
        rw [cyclicGap_cyclicTransform hn0 L r Q i]
        have hle : L + r - cyclicGap L Q i ≤ L := by linarith [hQ_gaps i]
        have := mul_le_mul_of_nonneg_left hle (div_nonneg hr.le hL.le)
        rwa [div_mul_cancel₀ r hL.ne'] at this
      have hQ'_feas : IsCyclicConnFeasible L' r (fun i ↦ (Q' i : AddCircle L')) :=
        isCyclicConnFeasible_iff.mpr
          ⟨Q', isCyclicLift_iff.mpr ⟨hQ'_mono, fun _ ↦ hQ'_wrap, Equiv.refl _, fun _ ↦ rfl⟩,
            hQ'_gaps⟩
      have hdist_eq : ∀ i : Fin n,
          dist (P i : AddCircle L) (Q i : AddCircle L) =
            (L / r) * dist (P' i : AddCircle L') (Q' i : AddCircle L') := by
        intro i
        have hdiff' : Q' i - P' i = -(r / L) * (Q i - P i) := by
          dsimp only [Q', P']
          rw [cyclicTransform_eq, cyclicTransform_eq]
          ring
        have hdisp' : |Q' i - P' i| ≤ L' / 2 := by
          rw [hdiff', abs_mul, abs_neg, abs_of_pos (div_pos hr hL)]
          have h1 : (r / L) * |Q i - P i| ≤ (r / L) * (L / 2) :=
            mul_le_mul_of_nonneg_left (hQ_disp i) (div_nonneg hr.le hL.le)
          have h2 : (r / L) * (L / 2) = r / 2 := by field_simp [hL.ne']
          linarith
        have hdist' : dist (P' i : AddCircle L') (Q' i : AddCircle L') = |Q' i - P' i| := by
          rw [dist_comm, dist_eq_norm, ← AddCircle.coe_sub,
            (AddCircle.norm_coe_eq_abs_iff L' hL'_pos.ne').mpr
              (by rw [abs_of_pos hL'_pos]; exact hdisp')]
        rw [hQ_dist i, hdist', hdiff', abs_mul, abs_neg, abs_of_pos (div_pos hr hL)]
        field_simp [hL.ne', hr.ne']
      calc (L / r) * optCyclicConn L' obj (fun i ↦ (P' i : AddCircle L')) r
          ≤ (L / r) * cyclicCost L' obj (fun i ↦ (P' i : AddCircle L'))
              (fun i ↦ (Q' i : AddCircle L')) :=
            mul_le_mul_of_nonneg_left (optCyclicConn_le L' obj hQ'_feas) (div_nonneg hL.le hr.le)
        _ = cyclicCost L obj (fun i ↦ (P i : AddCircle L)) (fun i ↦ (Q i : AddCircle L)) :=
            (cyclicCost_eq_mul_of_dist_eq obj (div_nonneg hL.le hr.le) hdist_eq).symm
        _ = optCyclicSpread L obj (fun i ↦ (P i : AddCircle L)) r := hQ_opt
  · have hn1 : n = 1 := by omega
    subst hn1
    have hP_feas : IsCyclicSpreadFeasible L r (fun i ↦ (P i : AddCircle L)) := by
      refine isCyclicSpreadFeasible_iff.mpr
        ⟨P, isCyclicLift_iff.mpr ⟨hP_mono, fun _ ↦ hP_wrap, Equiv.refl _, fun _ ↦ rfl⟩, fun i ↦ ?_⟩
      rw [cyclicGap_last L P i (by omega)]
      have hi0 : i = ⟨0, by omega⟩ := Fin.ext (by omega)
      rw [hi0]
      simp only [Nat.cast_one, one_mul] at hlen
      linarith
    have hP'_feas : IsCyclicConnFeasible L' r (fun i ↦ (P' i : AddCircle L')) := by
      refine isCyclicConnFeasible_iff.mpr
        ⟨P', isCyclicLift_iff.mpr ⟨hP'_mono, fun _ ↦ hP'_wrap, Equiv.refl _, fun _ ↦ rfl⟩,
          fun i ↦ ?_⟩
      rw [cyclicGap_last L' P' i (by omega)]
      have hi0 : i = ⟨0, by omega⟩ := Fin.ext (by omega)
      rw [hi0]
      simp only [Nat.cast_one, one_mul] at hL'_le
      linarith
    have hopt1 : optCyclicSpread L obj (fun i ↦ (P i : AddCircle L)) r = 0 :=
      le_antisymm
        (le_trans (optCyclicSpread_le L obj hP_feas) (le_of_eq (cyclicCost_self obj _)))
        (le_optCyclicSpread L obj ⟨_, hP_feas⟩ fun Q _ ↦ cyclicCost_nonneg L obj _ Q)
    have hopt2 : optCyclicConn L' obj (fun i ↦ (P' i : AddCircle L')) r = 0 :=
      le_antisymm
        (le_trans (optCyclicConn_le L' obj hP'_feas) (le_of_eq (cyclicCost_self obj _)))
        (le_optCyclicConn L' obj ⟨_, hP'_feas⟩ fun Q _ ↦ cyclicCost_nonneg L' obj _ Q)
    rw [hopt1, hopt2, mul_zero]

/-- **Theorem 1 (Combined bidirectional statement)**:
the cyclic transformation `cyclicTransform` on `AddCircle L` transforms both Connectivity to
Spreading (when `L ≤ n * r`) and Spreading to Connectivity (when `n * r ≤ L`) with exact
optimal-cost scaling factor `L / r` for both objectives. -/
theorem thm_conn_edg_cyclic {n : ℕ} (hn : 0 < n) {L r : ℝ}
    (hL : 0 < L) (hr : 0 < r) (obj : Objective) {P : Fin n → ℝ}
    (hP_mono : Monotone P)
    (hP_wrap : P ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ ≤ P ⟨0, hn⟩ + L) :
    (L ≤ n * r →
      optCyclicConn L obj (fun i ↦ (P i : AddCircle L)) r =
        (L / r) * optCyclicSpread (cyclicLength' n L r) obj
          (fun i ↦ (cyclicTransform L r P i : AddCircle (cyclicLength' n L r))) r) ∧
    (n * r ≤ L →
      optCyclicSpread L obj (fun i ↦ (P i : AddCircle L)) r =
        (L / r) * optCyclicConn (cyclicLength' n L r) obj
          (fun i ↦ (cyclicTransform L r P i : AddCircle (cyclicLength' n L r))) r) :=
  ⟨fun hle ↦ thm_conn_edg_cyclic_conn_to_spread hn hL hr hle obj hP_mono hP_wrap,
   fun hge ↦ thm_conn_edg_cyclic_spread_to_conn hn hL hr hge obj hP_mono hP_wrap⟩

/-! ### Linear-Time Real-RAM Cyclic Transformation and Recovery Programs -/

/-- Helper iterating a `FreeM RealRAMOp` step across `Fin n` coordinates in `O(n)` operations. -/
def mapFinM {α : Type} : (n : ℕ) → (Fin n → FreeM RealRAMOp α) → FreeM RealRAMOp (Fin n → α)
  | 0, _ => pure Fin.elim0
  | n + 1, f => do
    let init ← mapFinM n (fun i ↦ f i.castSucc)
    let last ← f (Fin.last n)
    pure (Fin.snoc init last)

/-- Evaluation of `mapFinM` under the honest Real-RAM oracle. -/
theorem eval_mapFinM {α : Type} (n : ℕ) (f : Fin n → FreeM RealRAMOp α) :
    (mapFinM n f).eval RealRAMOp.honest = fun i ↦ (f i).eval RealRAMOp.honest := by
  induction n with
  | zero =>
    ext i
    exact Fin.elim0 i
  | succ m ih =>
    unfold mapFinM
    rw [FreeM.eval_bind, FreeM.eval_bind, FreeM.eval_pure, ih]
    ext i
    refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · simp only [Fin.snoc_last]
    · simp only [Fin.snoc_castSucc]

/-- Operation count of `mapFinM` equals the sum of per-coordinate counts. -/
theorem count_mapFinM {α : Type} (n : ℕ) (f : Fin n → FreeM RealRAMOp α) :
    (mapFinM n f).countQueries RealRAMOp.honest =
      ∑ i : Fin n, (f i).countQueries RealRAMOp.honest := by
  induction n with
  | zero =>
    simp [mapFinM]
  | succ m ih =>
    unfold mapFinM
    rw [FreeM.countQueries_bind, FreeM.countQueries_bind, FreeM.countQueries_pure,
      add_zero, ih, Fin.sum_univ_castSucc]

/-- Linear-time Real-RAM algorithm computing `(cyclicLength' n L r, cyclicTransform L r P)`. -/
def cyclicTransformM {n : ℕ} (L r : ℝ) (P : Fin n → ℝ) :
    FreeM RealRAMOp (ℝ × (Fin n → ℝ)) := do
  let scale ← RealRAMOp.doDiv r L
  let sumLR ← RealRAMOp.doAdd L r
  let nSum ← RealRAMOp.doMul (n : ℝ) sumLR
  let numL' ← RealRAMOp.doSub nSum L
  let L' ← RealRAMOp.doMul scale numL'
  let P' ← mapFinM n fun i ↦ do
    let t1 ← RealRAMOp.doMul (i.1 : ℝ) sumLR
    let t2 ← RealRAMOp.doSub t1 (P i)
    RealRAMOp.doMul scale t2
  pure (L', P')

/-- `cyclicTransformM` evaluates to `(cyclicLength' n L r, cyclicTransform L r P)`. -/
theorem eval_cyclicTransformM {n : ℕ} (L r : ℝ) (P : Fin n → ℝ) :
    (cyclicTransformM L r P).eval RealRAMOp.honest =
      (cyclicLength' n L r, cyclicTransform L r P) := by
  unfold cyclicTransformM
  simp only [FreeM.eval_bind, FreeM.eval_pure, FreeM.eval_lift, RealRAMOp.honest_div,
    RealRAMOp.honest_add, RealRAMOp.honest_mul, RealRAMOp.honest_sub, eval_mapFinM]
  ext
  · exact (cyclicLength'_eq n L r).symm
  · exact (cyclicTransform_eq L r P _).symm

/-- `cyclicTransformM` executes exactly `3 * n + 5` Real-RAM operations (`O(n)`). -/
theorem count_cyclicTransformM {n : ℕ} (L r : ℝ) (P : Fin n → ℝ) :
    (cyclicTransformM L r P).countQueries RealRAMOp.honest = 3 * n + 5 := by
  unfold cyclicTransformM
  simp only [FreeM.countQueries_bind, FreeM.countQueries_pure, FreeM.countQueries_lift,
    count_mapFinM, add_zero, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  ring

/-- Linear-time Real-RAM algorithm computing `cyclicRecover L r P P' Q''`. -/
def cyclicRecoverM {n : ℕ} (L r : ℝ) (P P' Q'' : Fin n → ℝ) :
    FreeM RealRAMOp (Fin n → ℝ) := do
  let invScale ← RealRAMOp.doDiv L r
  mapFinM n fun i ↦ do
    let d ← RealRAMOp.doSub (Q'' i) (P' i)
    let sd ← RealRAMOp.doMul invScale d
    RealRAMOp.doSub (P i) sd

/-- `cyclicRecoverM` evaluates to `cyclicRecover L r P P' Q''`. -/
theorem eval_cyclicRecoverM {n : ℕ} (L r : ℝ) (P P' Q'' : Fin n → ℝ) :
    (cyclicRecoverM L r P P' Q'').eval RealRAMOp.honest =
      cyclicRecover L r P P' Q'' := by
  unfold cyclicRecoverM
  simp only [FreeM.eval_bind, FreeM.eval_lift, RealRAMOp.honest_div, RealRAMOp.honest_sub,
    RealRAMOp.honest_mul, eval_mapFinM]
  ext i
  exact (cyclicRecover_eq L r P P' Q'' i).symm

/-- `cyclicRecoverM` executes exactly `3 * n + 1` Real-RAM operations (`O(n)`). -/
theorem count_cyclicRecoverM {n : ℕ} (L r : ℝ) (P P' Q'' : Fin n → ℝ) :
    (cyclicRecoverM L r P P' Q'').countQueries RealRAMOp.honest = 3 * n + 1 := by
  unfold cyclicRecoverM
  simp only [FreeM.countQueries_bind, FreeM.countQueries_lift, count_mapFinM,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  ring

end Papers.arxiv_2608_22219
