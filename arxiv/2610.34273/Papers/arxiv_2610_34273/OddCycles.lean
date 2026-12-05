module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Huanyi Zhou, "Asymptotic Rank of Weighted
   Graph Tensors via Completely Positive Bounds", arXiv:2610.34273,
   https://arxiv.org/abs/2610.34273. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_34273.Applications

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 6.3: Odd Cycles and the Role of Path Inequalities

This module formalizes Subsection 6.3 (`subsec:odd-cycle-cp`) of Huanyi Zhou, *Asymptotic Rank of
Weighted Graph Tensors via Completely Positive Bounds* (`arXiv:2610.34273`), including the
chord-pairing path inequality (`odd_cycle_chord_pairing`), exact maximum cuts of odd cycles
(`graphMaxCut_cycleGraph_odd`), and Theorem 6.6 (`thm:odd-cycle-cp`: `thm_odd_cycle_cp`).
-/

public section

namespace Papers.arxiv_2610_34273

open PaperLib Matrix

/-- Cyclic vertex index `(x mod m)` in `Fin m` (`1 ≤ m`). -/
@[expose] def cycFin {m : ℕ} (hm : 1 ≤ m) (x : ℕ) : Fin m :=
  ⟨x % m, Nat.mod_lt x hm⟩

@[simp] theorem cycFin_val {m : ℕ} (hm : 1 ≤ m) (x : ℕ) : (cycFin hm x).1 = x % m := rfl

/-- Chord-pairing path inequality on `Fin m` (`Odd m`, `3 ≤ m`): for any symmetric zero-diagonal
matrix `P` satisfying `SatisfiesPathIneq P`,
`(m + 1) * ∑_{e ∈ E(C_m)} P_e ≤ 4 * ∑_{i < j} P_{i, j}` (reused in `thm_wheel_cp`). -/
theorem odd_cycle_chord_pairing {m : ℕ} (hm : 3 ≤ m) (hodd : Odd m)
    {P : Matrix (Fin m) (Fin m) ℝ} (hSymm : P.IsSymm) (hDiag : ∀ i, P i i = 0)
    (hTri : SatisfiesPathIneq P) :
    ((m : ℝ) + 1) * (∑ p ∈ upperPairs m, graphWeightMatrix (cycleGraph m) p.1 p.2 * P p.1 p.2) ≤
      4 * ∑ p ∈ upperPairs m, P p.1 p.2 := by
  have hm1 : 1 ≤ m := by omega
  obtain ⟨k, hk_eq⟩ := hodd
  have hk1 : 1 ≤ k := by omega
  set A := ∑ v : Fin m, P v (cycFin hm1 (v.1 + 1))
  have hA_eq : ∑ p ∈ upperPairs m, graphWeightMatrix (cycleGraph m) p.1 p.2 * P p.1 p.2 = A := by
    classical
    rw [← Finset.sum_filter_add_sum_filter_not (upperPairs m) (fun p ↦ (cycleGraph m).Adj p.1 p.2)]
    have h0 : ∑ p ∈ (upperPairs m).filter (fun p ↦ ¬ (cycleGraph m).Adj p.1 p.2),
        graphWeightMatrix (cycleGraph m) p.1 p.2 * P p.1 p.2 = 0 :=
      Finset.sum_eq_zero fun p hp ↦ by
        rw [graphWeightMatrix_apply_of_not_adj (Finset.mem_filter.mp hp).2, zero_mul]
    rw [h0, add_zero, upperPairs_filter_cycleGraph hm,
      Finset.sum_image (fun _ _ _ _ h ↦ cycleUpperEdge_injective hm h)]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    have hadj : (cycleGraph m).Adj (cycleUpperEdge hm v).1 (cycleUpperEdge hm v).2 := by
      have hmem : cycleUpperEdge hm v ∈ (upperPairs m).filter
          (fun p ↦ (cycleGraph m).Adj p.1 p.2) := by
        rw [upperPairs_filter_cycleGraph hm]
        exact Finset.mem_image_of_mem _ (Finset.mem_univ v)
      exact (Finset.mem_filter.mp hmem).2
    rw [graphWeightMatrix_apply_of_adj hadj, one_mul]
    by_cases hv : v.1 + 1 < m
    · rw [cycleUpperEdge_of_lt hm hv]; dsimp only [cycFin]
      congr 1; exact Fin.ext (Nat.mod_eq_of_lt hv).symm
    · rw [cycleUpperEdge_of_not_lt hm hv]; dsimp only [cycFin]
      have hv_eq : v.1 + 1 = m := by have := v.2; omega
      simp only [hv_eq, Nat.mod_self]
      exact Matrix.IsSymm.ext_iff.mp hSymm v ⟨0, by omega⟩
  have hdouble : ∑ u : Fin m, ∑ v : Fin m, P u v = 2 * ∑ p ∈ upperPairs m, P p.1 p.2 := by
    have hq := quadForm_allOnes_sub_two hSymm hDiag (fun _ : Fin m ↦ (1 : ℝ))
    have hJ : (fun _ : Fin m ↦ (1 : ℝ)) ⬝ᵥ (allOnesMatrix m *ᵥ fun _ ↦ 1) = (m : ℝ) ^ 2 := by
      simp [dotProduct, Matrix.mulVec, sq]
    have hJP : (fun _ : Fin m ↦ (1 : ℝ)) ⬝ᵥ
        ((allOnesMatrix m - (2 : ℝ) • P) *ᵥ fun _ ↦ 1) =
        (m : ℝ) ^ 2 - 2 * ∑ u : Fin m, ∑ v : Fin m, P u v := by
      rw [Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, hJ]
      simp [dotProduct, Matrix.mulVec]
    have hsum1 : (∑ _ : Fin m, (1 : ℝ)) ^ 2 = (m : ℝ) ^ 2 := by simp
    have hp1 : ∑ p ∈ upperPairs m, (1 : ℝ) * 1 * P p.1 p.2 = ∑ p ∈ upperPairs m, P p.1 p.2 := by
      simp
    rw [hJP, hsum1, hp1] at hq
    linarith
  let shiftEquiv (s : ℕ) : Fin m ≃ Fin m :=
    { toFun := fun v ↦ cycFin hm1 (v.1 + s)
      invFun := fun u ↦ cycFin hm1 (u.1 + (m - s % m))
      left_inv := fun v ↦ Fin.ext <| by
        dsimp [cycFin]
        have hdiv := Nat.div_add_mod s m
        have hs_lt : s % m < m := Nat.mod_lt s hm1
        have hsum : s + (m - s % m) = (s / m + 1) * m := by
          calc s + (m - s % m) = (m * (s / m) + s % m) + (m - s % m) := by rw [hdiv]
            _ = m * (s / m) + (s % m + (m - s % m)) := add_assoc _ _ _
            _ = m * (s / m) + m := by rw [Nat.add_sub_of_le hs_lt.le]
            _ = (s / m + 1) * m := by ring
        rw [Nat.mod_add_mod, add_assoc, hsum, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt v.2]
      right_inv := fun u ↦ Fin.ext <| by
        dsimp [cycFin]
        have hdiv := Nat.div_add_mod s m
        have hs_lt : s % m < m := Nat.mod_lt s hm1
        have hsum : (m - s % m) + s = (s / m + 1) * m := by
          calc (m - s % m) + s = s + (m - s % m) := add_comm _ _
            _ = (m * (s / m) + s % m) + (m - s % m) := by rw [hdiv]
            _ = m * (s / m) + (s % m + (m - s % m)) := add_assoc _ _ _
            _ = m * (s / m) + m := by rw [Nat.add_sub_of_le hs_lt.le]
            _ = (s / m + 1) * m := by ring
        rw [Nat.mod_add_mod, add_assoc, hsum, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt u.2] }
  have hcyc_add : ∀ (v : Fin m) (a b : ℕ),
      cycFin hm1 ((cycFin hm1 (v.1 + a)).1 + b) = cycFin hm1 (v.1 + (a + b)) := fun v a b ↦ by
    apply Fin.ext; dsimp [cycFin]; rw [Nat.mod_add_mod, Nat.add_assoc]
  have hoff_total : ∑ v : Fin m, ∑ s ∈ Finset.Icc 1 (2 * k), P v (cycFin hm1 (v.1 + s)) =
      ∑ u : Fin m, ∑ v : Fin m, P u v := by
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    have himg : (Finset.Icc 1 (2 * k)).image (fun s ↦ cycFin hm1 (v.1 + s)) =
        Finset.univ.erase v := by
      ext u
      simp only [Finset.mem_image, Finset.mem_Icc, Finset.mem_erase, Finset.mem_univ, and_true]
      constructor
      · rintro ⟨s, ⟨hs1, hs2⟩, rfl⟩
        intro heq
        have hmod : (v.1 + s) % m = v.1 := congrArg Fin.val heq
        have hv_lt : v.1 < m := v.2
        by_cases hlt : v.1 + s < m
        · rw [Nat.mod_eq_of_lt hlt] at hmod; omega
        · have hlt2 : v.1 + s - m < m := by omega
          have heq2 : (v.1 + s) % m = v.1 + s - m := by
            conv_lhs => rw [show v.1 + s = (v.1 + s - m) + m by omega]
            rw [Nat.add_mod_right, Nat.mod_eq_of_lt hlt2]
          rw [heq2] at hmod; omega
      · intro hne
        let s : ℕ := if v.1 < u.1 then u.1 - v.1 else u.1 + m - v.1
        refine ⟨s, ⟨by dsimp [s]; split_ifs <;> omega, by
          dsimp [s]; split_ifs with hlt
          · have := u.2; omega
          · have : u.1 < v.1 := lt_of_le_of_ne (not_lt.mp hlt) (Fin.val_ne_of_ne hne)
            omega⟩, Fin.ext ?_⟩
        dsimp [cycFin, s]
        split_ifs with hlt
        · rw [show v.1 + (u.1 - v.1) = u.1 by omega, Nat.mod_eq_of_lt u.2]
        · rw [show v.1 + (u.1 + m - v.1) = u.1 + m by omega, Nat.add_mod_right,
            Nat.mod_eq_of_lt u.2]
    have hinj : Set.InjOn (fun s ↦ cycFin hm1 (v.1 + s)) (Finset.Icc 1 (2 * k)) := by
      intro s₁ hs₁ s₂ hs₂ heq
      rw [Finset.mem_coe, Finset.mem_Icc] at hs₁ hs₂
      have hmod : (v.1 + s₁) % m = (v.1 + s₂) % m := congrArg Fin.val heq
      by_cases c1 : v.1 + s₁ < m <;> by_cases c2 : v.1 + s₂ < m
      · rw [Nat.mod_eq_of_lt c1, Nat.mod_eq_of_lt c2] at hmod; omega
      · have h2 : (v.1 + s₂) % m = v.1 + s₂ - m := by
          conv_lhs => rw [show v.1 + s₂ = (v.1 + s₂ - m) + m by omega]
          rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        rw [Nat.mod_eq_of_lt c1, h2] at hmod; omega
      · have h1 : (v.1 + s₁) % m = v.1 + s₁ - m := by
          conv_lhs => rw [show v.1 + s₁ = (v.1 + s₁ - m) + m by omega]
          rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        rw [h1, Nat.mod_eq_of_lt c2] at hmod; omega
      · have h1 : (v.1 + s₁) % m = v.1 + s₁ - m := by
          conv_lhs => rw [show v.1 + s₁ = (v.1 + s₁ - m) + m by omega]
          rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        have h2 : (v.1 + s₂) % m = v.1 + s₂ - m := by
          conv_lhs => rw [show v.1 + s₂ = (v.1 + s₂ - m) + m by omega]
          rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        rw [h1, h2] at hmod; omega
    rw [← Finset.sum_image hinj, himg, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ v),
      hDiag v, zero_add]
  have hoff_last : ∑ v : Fin m, P v (cycFin hm1 (v.1 + 2 * k)) = A := by
    symm
    dsimp [A]
    rw [← (shiftEquiv (2 * k)).sum_comp]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    dsimp only [shiftEquiv, Equiv.coe_fn_mk]
    rw [hcyc_add v (2 * k) 1, show 2 * k + 1 = m from hk_eq.symm]
    have hv_self : cycFin hm1 (v.1 + m) = v := Fin.ext <| by
      dsimp [cycFin]; rw [Nat.add_mod_right, Nat.mod_eq_of_lt v.2]
    rw [hv_self]
    exact Matrix.IsSymm.ext_iff.mp hSymm v (cycFin hm1 (v.1 + 2 * k))
  have hpair_ge : ∀ r ∈ Finset.Icc 1 (k - 1),
      A ≤ ∑ v : Fin m, (P v (cycFin hm1 (v.1 + 2 * r)) + P v (cycFin hm1 (v.1 + (2 * r + 1)))) := by
    intro r hr
    rw [Finset.mem_Icc] at hr
    have hshift_A : A = ∑ v : Fin m,
        P (cycFin hm1 (v.1 + 2 * r)) (cycFin hm1 (v.1 + (2 * r + 1))) := by
      dsimp [A]
      rw [← (shiftEquiv (2 * r)).sum_comp]
      exact Finset.sum_congr rfl fun v _ ↦ by
        dsimp only [shiftEquiv, Equiv.coe_fn_mk]; rw [hcyc_add v (2 * r) 1]
    rw [hshift_A]
    refine Finset.sum_le_sum fun v _ ↦ ?_
    set u₁ := cycFin hm1 (v.1 + 2 * r)
    set u₂ := cycFin hm1 (v.1 + (2 * r + 1))
    have hdistinct : ∀ (a b : ℕ), a < b → b < m →
        cycFin hm1 (v.1 + a) ≠ cycFin hm1 (v.1 + b) := fun a b hab hbm heq ↦ by
      have hmod : (v.1 + a) % m = (v.1 + b) % m := congrArg Fin.val heq
      by_cases c1 : v.1 + a < m <;> by_cases c2 : v.1 + b < m
      · rw [Nat.mod_eq_of_lt c1, Nat.mod_eq_of_lt c2] at hmod; omega
      · have h2 : (v.1 + b) % m = v.1 + b - m := by
          conv_lhs => rw [show v.1 + b = (v.1 + b - m) + m by omega]
          rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        rw [Nat.mod_eq_of_lt c1, h2] at hmod; omega
      · omega
      · have h1 : (v.1 + a) % m = v.1 + a - m := by
          conv_lhs => rw [show v.1 + a = (v.1 + a - m) + m by omega]
          rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        have h2 : (v.1 + b) % m = v.1 + b - m := by
          conv_lhs => rw [show v.1 + b = (v.1 + b - m) + m by omega]
          rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        rw [h1, h2] at hmod; omega
    have hv_eq : cycFin hm1 (v.1 + 0) = v := Fin.ext (by simp [cycFin, Nat.mod_eq_of_lt v.2])
    have hu12 : u₁ ≠ u₂ := hdistinct (2 * r) (2 * r + 1) (by omega) (by omega)
    have hu1v : u₁ ≠ v := by rw [← hv_eq]; exact (hdistinct 0 (2 * r) (by omega) (by omega)).symm
    have hu2v : u₂ ≠ v := by
      rw [← hv_eq]; exact (hdistinct 0 (2 * r + 1) (by omega) (by omega)).symm
    have htri := hTri u₁ u₂ v hu12 hu1v hu2v
    have hs1 : P u₁ v = P v u₁ := Matrix.IsSymm.ext_iff.mp hSymm v u₁
    linarith
  have hIcc_part : ∀ f : ℕ → ℝ,
      ∑ s ∈ Finset.Icc 1 (2 * k), f s =
        f 1 + f (2 * k) + ∑ r ∈ Finset.Icc 1 (k - 1), (f (2 * r) + f (2 * r + 1)) := by
    intro f
    clear hk_eq hm hA_eq hdouble hoff_total hoff_last hpair_ge shiftEquiv hcyc_add A hm1
    induction k, hk1 using Nat.le_induction with
    | base =>
      have h12 : Finset.Icc 1 2 = {1, 2} := by decide
      have hemp : Finset.Icc 1 0 = ∅ := by decide
      rw [Nat.mul_one, h12, Finset.sum_pair (by decide), Nat.sub_self, hemp, Finset.sum_empty,
        add_zero]
    | succ q hq1 ih =>
      have hsplit : Finset.Icc 1 (2 * (q + 1)) =
          insert (2 * q + 1) (insert (2 * (q + 1)) (Finset.Icc 1 (2 * q))) := by
        ext s; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hsplit_r : Finset.Icc 1 q = insert q (Finset.Icc 1 (q - 1)) := by
        ext r; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hsplit, Finset.sum_insert (by simp; omega), Finset.sum_insert (by simp), ih,
        Nat.add_sub_cancel, hsplit_r, Finset.sum_insert (by simp; omega)]
      ring
  have hsum_ge : ((k + 1 : ℕ) : ℝ) * A ≤ ∑ u : Fin m, ∑ v : Fin m, P u v := by
    rw [← hoff_total]
    simp_rw [hIcc_part]
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_comm]
    have hmid : ((k - 1 : ℕ) : ℝ) * A ≤
        ∑ r ∈ Finset.Icc 1 (k - 1),
          ∑ v : Fin m, (P v (cycFin hm1 (v.1 + 2 * r)) + P v (cycFin hm1 (v.1 + (2 * r + 1)))) := by
      calc ((k - 1 : ℕ) : ℝ) * A
          = ∑ _ ∈ Finset.Icc 1 (k - 1), A := by simp [Nat.card_Icc]
        _ ≤ _ := Finset.sum_le_sum hpair_ge
    rw [hoff_last]
    have hk_cast : ((k + 1 : ℕ) : ℝ) = 2 + ((k - 1 : ℕ) : ℝ) := by
      rw [Nat.cast_add, Nat.cast_one, Nat.cast_sub hk1, Nat.cast_one]; ring
    change ((k + 1 : ℕ) : ℝ) * A ≤ A + A + _
    rw [hk_cast]; linarith
  have hm_cast : (m : ℝ) + 1 = 2 * ((k + 1 : ℕ) : ℝ) := by
    rw [hk_eq]; push_cast; ring
  rw [hA_eq, hm_cast]
  linarith

/-- Rotated alternating sign vectors `s^{(h)}_i ∈ {1, -1}` on an odd cycle `C_m` (`Odd m`, `3 ≤ m`),
used in both `thm_odd_cycle_cp` and `thm_wheel_cp`. -/
@[expose] def oddCycleSign {m : ℕ} (h i : Fin m) : ℝ :=
  if Even ((i.1 + m - h.1) % m) then 1 else -1

theorem oddCycleSign_apply {m : ℕ} (h i : Fin m) :
    oddCycleSign h i = if Even ((i.1 + m - h.1) % m) then 1 else -1 := rfl

theorem oddCycleSign_properties {m : ℕ} (hm : 3 ≤ m) (hodd : Odd m) :
    (∀ h i : Fin m, (oddCycleSign h i) ^ 2 = 1) ∧
    (∀ h : Fin m, ∑ i : Fin m, oddCycleSign h i = 1) ∧
    (∀ i : Fin m, ∑ h : Fin m, oddCycleSign h i = 1) ∧
    (∀ p ∈ upperPairs m, (cycleGraph m).Adj p.1 p.2 →
      ∑ h : Fin m, (1 - oddCycleSign h p.1 * oddCycleSign h p.2) / 2 = (m : ℝ) - 1) := by
  have hm1 : 1 ≤ m := by omega
  obtain ⟨k, hk_eq⟩ := hodd
  have hsq : ∀ h i : Fin m, (oddCycleSign h i) ^ 2 = 1 := fun h i ↦ by
    dsimp [oddCycleSign]; split_ifs <;> norm_num
  have hbase_sum : ∑ r : Fin m, (if Even r.1 then (1 : ℝ) else -1) = 1 := by
    have hrange : ∑ r : Fin m, (if Even r.1 then (1 : ℝ) else -1) =
        ∑ r ∈ Finset.range m, (if Even r then (1 : ℝ) else -1) :=
      (Fin.sum_univ_eq_sum_range (fun r ↦ if Even r then (1 : ℝ) else -1) m)
    rw [hrange, hk_eq]
    clear hk_eq hm hm1 hsq hrange
    induction k with
    | zero => simp
    | succ q ih =>
      rw [show 2 * (q + 1) + 1 = (2 * q + 1) + 1 + 1 by omega,
        Finset.sum_range_succ, Finset.sum_range_succ, ih]
      have hnot : ¬ Even (2 * q + 1) := by simp
      have hev : Even (2 * q + 2) := ⟨q + 1, by omega⟩
      simp [hnot, hev]
  let rotI (h : Fin m) : Fin m ≃ Fin m :=
    { toFun := fun i ↦ ⟨(i.1 + m - h.1) % m, Nat.mod_lt _ hm1⟩
      invFun := fun r ↦ ⟨(r.1 + h.1) % m, Nat.mod_lt _ hm1⟩
      left_inv := fun i ↦ Fin.ext <| by
        dsimp
        calc ((i.1 + m - h.1) % m + h.1) % m
            = (i.1 + m - h.1 + h.1) % m := Nat.mod_add_mod _ _ _
          _ = (i.1 + m) % m := by rw [Nat.sub_add_cancel (by have := h.2; omega)]
          _ = i.1 := by rw [Nat.add_mod_right, Nat.mod_eq_of_lt i.2]
      right_inv := fun r ↦ Fin.ext <| by
        dsimp
        calc ((r.1 + h.1) % m + m - h.1) % m
            = ((r.1 + h.1) % m + (m - h.1)) % m := by
              congr 1; omega
          _ = (r.1 + h.1 + (m - h.1)) % m := Nat.mod_add_mod _ _ _
          _ = (r.1 + m) % m := by congr 1; have := h.2; omega
          _ = r.1 := by rw [Nat.add_mod_right, Nat.mod_eq_of_lt r.2] }
  let rotH (i : Fin m) : Fin m ≃ Fin m :=
    { toFun := fun h ↦ ⟨(i.1 + m - h.1) % m, Nat.mod_lt _ hm1⟩
      invFun := fun r ↦ ⟨(i.1 + m - r.1) % m, Nat.mod_lt _ hm1⟩
      left_inv := fun h ↦ Fin.ext <| by
        dsimp
        by_cases hle : h.1 ≤ i.1
        · have hr : (i.1 + m - h.1) % m = i.1 - h.1 := by
            rw [show i.1 + m - h.1 = (i.1 - h.1) + m by omega, Nat.add_mod_right,
              Nat.mod_eq_of_lt (by have := i.2; omega)]
          rw [hr, show i.1 + m - (i.1 - h.1) = h.1 + m by omega, Nat.add_mod_right,
            Nat.mod_eq_of_lt h.2]
        · have hr : (i.1 + m - h.1) % m = i.1 + m - h.1 :=
            Nat.mod_eq_of_lt (by have := h.2; omega)
          rw [hr, show i.1 + m - (i.1 + m - h.1) = h.1 by have := h.2; omega,
            Nat.mod_eq_of_lt h.2]
      right_inv := fun r ↦ Fin.ext <| by
        dsimp
        by_cases hle : r.1 ≤ i.1
        · have hr : (i.1 + m - r.1) % m = i.1 - r.1 := by
            rw [show i.1 + m - r.1 = (i.1 - r.1) + m by omega, Nat.add_mod_right,
              Nat.mod_eq_of_lt (by have := i.2; omega)]
          rw [hr, show i.1 + m - (i.1 - r.1) = r.1 + m by omega, Nat.add_mod_right,
            Nat.mod_eq_of_lt r.2]
        · have hr : (i.1 + m - r.1) % m = i.1 + m - r.1 :=
            Nat.mod_eq_of_lt (by have := r.2; omega)
          rw [hr, show i.1 + m - (i.1 + m - r.1) = r.1 by have := r.2; omega,
            Nat.mod_eq_of_lt r.2] }
  refine ⟨hsq, fun h ↦ ?_, fun i ↦ ?_, fun p hp hadj ↦ ?_⟩
  · rw [← (rotI h).symm.sum_comp]
    refine (Finset.sum_congr rfl fun r _ ↦ ?_).trans hbase_sum
    dsimp only [oddCycleSign]
    have hval : (((rotI h).symm r).1 + m - h.1) % m = r.1 :=
      congrArg Fin.val ((rotI h).apply_symm_apply r)
    rw [hval]
  · rw [← (rotH i).symm.sum_comp]
    refine (Finset.sum_congr rfl fun r _ ↦ ?_).trans hbase_sum
    dsimp only [oddCycleSign]
    have hval : (i.1 + m - ((rotH i).symm r).1) % m = r.1 :=
      congrArg Fin.val ((rotH i).apply_symm_apply r)
    rw [hval]
  · have hedge_step : ∀ u v : Fin m, (u.1 + 1) % m = v.1 →
        ∑ h : Fin m, (1 - oddCycleSign h u * oddCycleSign h v) / 2 = (m : ℝ) - 1 := by
      intro u v huv
      have hrel : ∀ h : Fin m, (v.1 + m - h.1) % m = ((u.1 + m - h.1) % m + 1) % m := fun h ↦ by
        rw [← huv]
        calc ((u.1 + 1) % m + m - h.1) % m
            = ((u.1 + 1) % m + (m - h.1)) % m := by congr 1; omega
          _ = (u.1 + 1 + (m - h.1)) % m := Nat.mod_add_mod _ _ _
          _ = ((u.1 + m - h.1) + 1) % m := by congr 1; have := h.2; omega
          _ = ((u.1 + m - h.1) % m + 1) % m := (Nat.mod_add_mod _ _ _).symm
      have hterm : ∀ h : Fin m, (1 - oddCycleSign h u * oddCycleSign h v) / 2 =
          if (u.1 + m - h.1) % m = m - 1 then 0 else 1 := fun h ↦ by
        dsimp only [oddCycleSign]
        rw [hrel h]
        set r := (u.1 + m - h.1) % m
        have hr_lt : r < m := Nat.mod_lt _ hm1
        by_cases hrm : r = m - 1
        · rw [ifPos hrm, hrm, show m - 1 + 1 = m by omega, Nat.mod_self]
          have hev_m1 : Even (m - 1) := ⟨k, by omega⟩
          simp [hev_m1]
        · rw [ifNeg hrm, Nat.mod_eq_of_lt (by omega : r + 1 < m)]
          by_cases hr_ev : Even r
          · have hnot : ¬ Even (r + 1) := by simpa [Nat.even_add_one] using hr_ev
            simp [hr_ev, hnot]
          · have hev1 : Even (r + 1) := Nat.even_add_one.mpr hr_ev
            simp [hr_ev, hev1]
      simp_rw [hterm]
      rw [← (rotH u).symm.sum_comp]
      have hsub : ∑ x : Fin m,
          (if (u.1 + m - ((rotH u).symm x).1) % m = m - 1 then (0 : ℝ) else 1) =
          ∑ x : Fin m, (if x.1 = m - 1 then (0 : ℝ) else 1) :=
        Finset.sum_congr rfl fun x _ ↦ by
          have hval : (u.1 + m - ((rotH u).symm x).1) % m = x.1 :=
            congrArg Fin.val ((rotH u).apply_symm_apply x)
          rw [hval]
      rw [hsub, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (⟨m - 1, by omega⟩ : Fin m))]
      have hrest : ∑ x ∈ Finset.univ.erase (⟨m - 1, by omega⟩ : Fin m),
          (if x.1 = m - 1 then (0 : ℝ) else 1) = (m : ℝ) - 1 := by
        have h1 : ∀ x ∈ Finset.univ.erase (⟨m - 1, by omega⟩ : Fin m),
            (if x.1 = m - 1 then (0 : ℝ) else 1) = 1 := fun x hx ↦
          ifNeg (fun h ↦ (Finset.ne_of_mem_erase hx) (Fin.ext h))
        rw [Finset.sum_congr rfl h1, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _),
          Finset.card_fin, nsmul_eq_mul, mul_one, Nat.cast_sub hm1, Nat.cast_one]
      rw [hrest]; simp
    rcases hadj.2 with h1 | h2
    · exact hedge_step p.1 p.2 h1
    · have hcomm : ∑ h : Fin m, (1 - oddCycleSign h p.1 * oddCycleSign h p.2) / 2 =
          ∑ h : Fin m, (1 - oddCycleSign h p.2 * oddCycleSign h p.1) / 2 :=
        Finset.sum_congr rfl fun h _ ↦ by ring
      rw [hcomm]
      exact hedge_step p.2 p.1 h2

/-- Exact maximum cut `MaxCut(C_m) = m - 1` for odd `m ≥ 3`. -/
theorem graphMaxCut_cycleGraph_odd {m : ℕ} (hm : 3 ≤ m) (hodd : Odd m) :
    have : Fact (2 ≤ m) := ⟨by omega⟩
    graphMaxCut (cycleGraph m) = (m : ℝ) - 1 := by
  have : Fact (2 ≤ m) := ⟨by omega⟩
  have hm1 : 1 ≤ m := by omega
  refine le_antisymm ?_ ?_
  · rw [graphMaxCut_eq_maxCut, maxCut_eq_sup']
    refine Finset.sup'_le properCuts_nonempty _ fun S _ ↦ ?_
    classical
    let cutEdges := ((upperPairs m).filter (fun p ↦ (cycleGraph m).Adj p.1 p.2)).filter
      (fun p ↦ (p.1 ∈ S ∧ p.2 ∉ S) ∨ (p.1 ∉ S ∧ p.2 ∈ S))
    have hval : cutWeight (graphWeightMatrix (cycleGraph m)) S = (cutEdges.card : ℝ) := by
      rw [cutWeight_eq_sum]
      rw [← Finset.sum_filter_add_sum_filter_not
        ((upperPairs m).filter fun p ↦ (p.1 ∈ S ∧ p.2 ∉ S) ∨ (p.1 ∉ S ∧ p.2 ∈ S))
        (fun p ↦ (cycleGraph m).Adj p.1 p.2)]
      have h0 : ∑ p ∈ ((upperPairs m).filter
          fun p ↦ (p.1 ∈ S ∧ p.2 ∉ S) ∨ (p.1 ∉ S ∧ p.2 ∈ S)).filter
          (fun p ↦ ¬ (cycleGraph m).Adj p.1 p.2),
          graphWeightMatrix (cycleGraph m) p.1 p.2 = 0 :=
        Finset.sum_eq_zero fun p hp ↦
          graphWeightMatrix_apply_of_not_adj (Finset.mem_filter.mp hp).2
      have h1 : ∑ p ∈ cutEdges, graphWeightMatrix (cycleGraph m) p.1 p.2 = (cutEdges.card : ℝ) := by
        rw [Finset.card_eq_sum_ones, Nat.cast_sum]
        exact Finset.sum_congr rfl fun p hp ↦ by
          have hadj := (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2
          exact (graphWeightMatrix_apply_of_adj hadj).trans Nat.cast_one.symm
      dsimp [cutEdges] at h1
      rw [Finset.filter_comm] at h1
      rw [h0, add_zero, h1]
      dsimp [cutEdges]; rw [Finset.filter_comm]
    rw [hval]
    have hcard_all : ((upperPairs m).filter (fun p ↦ (cycleGraph m).Adj p.1 p.2)).card = m := by
      rw [upperPairs_filter_cycleGraph hm,
        Finset.card_image_of_injective _ (cycleUpperEdge_injective hm), Finset.card_fin]
    have hle_m : cutEdges.card ≤ m :=
      (Finset.card_le_card (Finset.filter_subset _ _)).trans_eq hcard_all
    have hne_m : cutEdges.card ≠ m := by
      intro heq
      have hall_eq : cutEdges = (upperPairs m).filter (fun p ↦ (cycleGraph m).Adj p.1 p.2) :=
        Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) (by omega)
      have hstep : ∀ k : ℕ, (h : k + 1 < m) →
          ((⟨k, by omega⟩ : Fin m) ∈ S ↔ ¬ (⟨k + 1, h⟩ : Fin m) ∈ S) := by
        intro k hk
        have hmem_all : cycleUpperEdge hm ⟨k, by omega⟩ ∈ cutEdges := by
          rw [hall_eq, upperPairs_filter_cycleGraph hm]
          exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
        have hcross := (Finset.mem_filter.mp hmem_all).2
        rw [cycleUpperEdge_of_lt hm hk] at hcross
        tauto
      have hpar : ∀ k : ℕ, (hk : k < m) →
          ((⟨k, hk⟩ : Fin m) ∈ S ↔ (Even k ↔ (⟨0, by omega⟩ : Fin m) ∈ S)) := by
        intro k
        induction k with
        | zero => intro _; simp
        | succ k ih =>
          intro hk1
          rw [← not_iff_not, ← (hstep k hk1), ih (by omega)]
          have : ¬ Even (k + 1) ↔ Even k := by simp [Nat.even_add_one]
          tauto
      have hwrap_mem : cycleUpperEdge hm ⟨m - 1, by omega⟩ ∈ cutEdges := by
        rw [hall_eq, upperPairs_filter_cycleGraph hm]
        exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
      have hwrap_cross := (Finset.mem_filter.mp hwrap_mem).2
      rw [cycleUpperEdge_of_not_lt hm (by omega : ¬ (m - 1 + 1 < m))] at hwrap_cross
      obtain ⟨q, hq⟩ := hodd
      have hev_m1 : Even (m - 1) := ⟨q, by omega⟩
      have hsame : (⟨m - 1, by omega⟩ : Fin m) ∈ S ↔ (⟨0, by omega⟩ : Fin m) ∈ S := by
        simpa [hev_m1] using hpar (m - 1) (by omega)
      tauto
    have hlt_m : cutEdges.card ≤ m - 1 := by omega
    calc (cutEdges.card : ℝ) ≤ ((m - 1 : ℕ) : ℝ) := by exact_mod_cast hlt_m
      _ = (m : ℝ) - 1 := by rw [Nat.cast_sub hm1, Nat.cast_one]
  · let S₀ : Finset (Fin m) := Finset.univ.filter fun i : Fin m ↦ Even i.1
    have hS₀_mem : S₀ ∈ properCuts m := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨⟨0, by omega⟩, by simp [S₀]⟩, ?_⟩
      intro huniv
      have h1 : (⟨1, by omega⟩ : Fin m) ∈ S₀ := huniv ▸ Finset.mem_univ _
      simp [S₀] at h1
    have hcut_eq : cutWeight (graphWeightMatrix (cycleGraph m)) S₀ = (m : ℝ) - 1 := by
      classical
      rw [cutWeight_eq_sum]
      rw [← Finset.sum_filter_add_sum_filter_not
        ((upperPairs m).filter fun p ↦ (p.1 ∈ S₀ ∧ p.2 ∉ S₀) ∨ (p.1 ∉ S₀ ∧ p.2 ∈ S₀))
        (fun p ↦ (cycleGraph m).Adj p.1 p.2)]
      have h0 : ∑ p ∈ ((upperPairs m).filter
          fun p ↦ (p.1 ∈ S₀ ∧ p.2 ∉ S₀) ∨ (p.1 ∉ S₀ ∧ p.2 ∈ S₀)).filter
          (fun p ↦ ¬ (cycleGraph m).Adj p.1 p.2),
          graphWeightMatrix (cycleGraph m) p.1 p.2 = 0 :=
        Finset.sum_eq_zero fun p hp ↦
          graphWeightMatrix_apply_of_not_adj (Finset.mem_filter.mp hp).2
      rw [h0, add_zero, Finset.filter_comm, upperPairs_filter_cycleGraph hm]
      have hfilt_img : (Finset.univ.image (cycleUpperEdge hm)).filter
          (fun p ↦ (p.1 ∈ S₀ ∧ p.2 ∉ S₀) ∨ (p.1 ∉ S₀ ∧ p.2 ∈ S₀)) =
          (Finset.univ.erase (⟨m - 1, by omega⟩ : Fin m)).image (cycleUpperEdge hm) := by
        ext p
        simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and, and_true,
          Finset.mem_erase]
        obtain ⟨q, hq⟩ := hodd
        constructor
        · rintro ⟨⟨k, rfl⟩, hcross⟩
          refine ⟨k, ⟨fun hk_last ↦ ?_, rfl⟩⟩
          subst hk_last
          rw [cycleUpperEdge_of_not_lt hm (by change ¬ (m - 1 + 1 < m); omega)] at hcross
          have h0_in : (⟨0, by omega⟩ : Fin m) ∈ S₀ := by simp [S₀]
          have hm1_in : (⟨m - 1, by omega⟩ : Fin m) ∈ S₀ := by
            simp [S₀, show Even (m - 1) from ⟨q, by omega⟩]
          tauto
        · rintro ⟨k, ⟨hk_ne, rfl⟩⟩
          refine ⟨⟨k, rfl⟩, ?_⟩
          have hk_lt : k.1 + 1 < m := by
            have := k.2
            have : k.1 ≠ m - 1 := fun h ↦ hk_ne (Fin.ext h)
            omega
          rw [cycleUpperEdge_of_lt hm hk_lt]
          by_cases hev : Even k.1
          · have hnot : ¬ Even (k.1 + 1) := by simpa [Nat.even_add_one] using hev
            exact .inl ⟨by simp [S₀, hev], by simp [S₀, hnot]⟩
          · have hev1 : Even (k.1 + 1) := Nat.even_add_one.mpr hev
            exact .inr ⟨by simp [S₀, hev], by simp [S₀, hev1]⟩
      rw [hfilt_img, Finset.sum_image (fun _ _ _ _ h ↦ cycleUpperEdge_injective hm h)]
      have h1_all : ∀ k ∈ Finset.univ.erase (⟨m - 1, by omega⟩ : Fin m),
          graphWeightMatrix (cycleGraph m) (cycleUpperEdge hm k).1 (cycleUpperEdge hm k).2 = 1 := by
        intro k _
        have hmem : cycleUpperEdge hm k ∈ (upperPairs m).filter
            (fun p ↦ (cycleGraph m).Adj p.1 p.2) := by
          rw [upperPairs_filter_cycleGraph hm]
          exact Finset.mem_image_of_mem _ (Finset.mem_univ k)
        exact graphWeightMatrix_apply_of_adj (Finset.mem_filter.mp hmem).2
      rw [Finset.sum_congr rfl h1_all, Finset.sum_const,
        Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_fin, nsmul_eq_mul, mul_one,
        Nat.cast_sub hm1, Nat.cast_one]
    rw [← hcut_eq]
    exact Finset.le_sup' (cutWeight (graphWeightMatrix (cycleGraph m))) hS₀_mem

/-- **Theorem 6.6 (`thm:odd-cycle-cp`)**: for every odd integer `m ≥ 3`,
`m - 1 ≤ Γ_F(C_m) ≤ U_CP^Δ(C_m) = U_SDP^Δ(C_m) = m^2 / (m + 1) = m - 1 + 1 / (m + 1)`. -/
theorem thm_odd_cycle_cp (F : Type*) [Field F] {m : ℕ} (hm : 3 ≤ m) (hodd : Odd m) :
    (m : ℝ) - 1 ≤ graphExponent F (cycleGraph m) ∧
    graphExponent F (cycleGraph m) ≤ uCpDeltaGraph (cycleGraph m) ∧
    uCpDeltaGraph (cycleGraph m) = uSdpDeltaGraph (cycleGraph m) ∧
    uSdpDeltaGraph (cycleGraph m) = (m : ℝ) ^ 2 / ((m : ℝ) + 1) ∧
    (m : ℝ) ^ 2 / ((m : ℝ) + 1) = (m : ℝ) - 1 + 1 / ((m : ℝ) + 1) := by
  have : Fact (2 ≤ m) := ⟨by omega⟩
  have hmR_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hmR_gt2 : (3 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hWC := isWeightMatrix_graphWeightMatrix (cycleGraph m)
  have hcpD_le : uCpDeltaGraph (cycleGraph m) ≤ (m : ℝ) ^ 2 / ((m : ℝ) + 1) := by
    obtain ⟨⟨P, ⟨⟨hPW, hPcop⟩, hPtri⟩, hPval⟩, _⟩ :=
      isGreatest_uCpDelta (graphWeightMatrix (cycleGraph m))
    dsimp only at hPval
    rw [uCpDeltaGraph_eq_uCpDelta, ← hPval]
    have hchord := odd_cycle_chord_pairing hm hodd hPW.symm hPW.diag_zero hPtri
    have hcop1 := hPcop (fun _ ↦ 1) (fun _ ↦ zero_le_one)
    rw [quadForm_allOnes_sub_two hPW.symm hPW.diag_zero] at hcop1
    have hsum1 : (∑ _ : Fin m, (1 : ℝ)) ^ 2 = (m : ℝ) ^ 2 := by simp
    have hp1 : ∑ p ∈ upperPairs m, (1 : ℝ) * 1 * P p.1 p.2 = ∑ p ∈ upperPairs m, P p.1 p.2 := by
      simp
    rw [hsum1, hp1] at hcop1
    rw [le_div_iff₀ (by linarith)]
    linarith
  have hsdpD_ge : (m : ℝ) ^ 2 / ((m : ℝ) + 1) ≤ uSdpDeltaGraph (cycleGraph m) := by
    obtain ⟨hsq, hsum_i, hsum_h, hedge_cut⟩ := oddCycleSign_properties hm hodd
    set c := (m : ℝ) ^ 2 / ((m : ℝ) ^ 2 - 1)
    have hc_pos : 0 < c := div_pos (by positivity) (by nlinarith)
    let P_h (h : Fin m) : Matrix (Fin m) (Fin m) ℝ :=
      Matrix.of fun i j ↦ (1 - oddCycleSign h i * oddCycleSign h j) / 2
    let P : Matrix (Fin m) (Fin m) ℝ := (c / (m : ℝ)) • ∑ h : Fin m, P_h h
    have hPsym : P.IsSymm := by
      ext i j
      simp [P, P_h, mul_comm]
    have hPdiag : ∀ i, P i i = 0 := fun i ↦ by
      simp [P, P_h, ← sq, hsq]
    have hP_psd : (allOnesMatrix m - (2 : ℝ) • P).PosSemidef := by
      refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
        ((allOnesMatrix_isSymm m).sub (hPsym.smul 2)) fun v ↦ ?_
      simp only [star_trivial]
      set V := ∑ i : Fin m, v i
      let A : Fin m → ℝ := fun h ↦ ∑ i : Fin m, oddCycleSign h i * v i
      have hsum_A : ∑ h : Fin m, A h = V := by
        dsimp [A, V]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [← Finset.sum_mul, hsum_h i, one_mul]
      have hJ : v ⬝ᵥ (allOnesMatrix m *ᵥ v) = V ^ 2 := by
        simp [dotProduct, Matrix.mulVec, ← Finset.sum_mul, sq, V]
      have h2P : v ⬝ᵥ (((2 : ℝ) • P) *ᵥ v) =
        c * V ^ 2 - (c / (m : ℝ)) * ∑ h : Fin m, (A h) ^ 2 := by
        rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
        have hvPv : v ⬝ᵥ (P *ᵥ v) = (c / (2 * (m : ℝ))) *
            ((m : ℝ) * V ^ 2 - ∑ h : Fin m, (A h) ^ 2) := by
          have hexp_h : ∀ h : Fin m,
              ∑ i : Fin m, v i * ∑ j : Fin m, P_h h i j * v j = (V ^ 2 - (A h) ^ 2) / 2 :=
                fun h ↦ by
            have h1 : ∀ i j : Fin m, v i * (P_h h i j * v j) =
                (v i * v j - (oddCycleSign h i * v i) * (oddCycleSign h j * v j)) / 2 :=
                  fun i j ↦ by dsimp [P_h]; ring
            simp_rw [Finset.mul_sum, h1, sub_div, Finset.sum_sub_distrib, ← Finset.sum_div]
            have hV2 : ∑ i : Fin m, ∑ j : Fin m, v i * v j = V ^ 2 := by
              simp [V, sq, ← Finset.mul_sum, ← Finset.sum_mul]
            have hA2 : ∑ i : Fin m, ∑ j : Fin m,
                (oddCycleSign h i * v i) * (oddCycleSign h j * v j) = (A h) ^ 2 := by
              simp [A, sq, ← Finset.mul_sum, ← Finset.sum_mul]
            rw [hV2, hA2]
          have hstep : v ⬝ᵥ (P *ᵥ v) =
              (c / (m : ℝ)) * ∑ h : Fin m, ∑ i : Fin m, v i * ∑ j : Fin m, P_h h i j * v j := by
            simp only [P, dotProduct, Matrix.mulVec, Matrix.smul_apply, Matrix.sum_apply,
              smul_eq_mul, Finset.mul_sum, Finset.sum_mul]
            conv_lhs => arg 2; ext i; rw [Finset.sum_comm]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun h _ ↦ Finset.sum_congr rfl fun i _ ↦
              Finset.sum_congr rfl fun j _ ↦ by ring
          rw [hstep]
          simp_rw [hexp_h]
          rw [← Finset.sum_div, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin,
            nsmul_eq_mul]
          field_simp [hmR_pos.ne']
        rw [hvPv]
        field_simp [hmR_pos.ne']
      have hquad : v ⬝ᵥ ((allOnesMatrix m - (2 : ℝ) • P) *ᵥ v) =
          (c / (m : ℝ)) * ∑ h : Fin m, (A h - V / (m : ℝ)) ^ 2 := by
        rw [Matrix.sub_mulVec, dotProduct_sub, hJ, h2P]
        have hsos : ∑ h : Fin m, (A h - V / (m : ℝ)) ^ 2 =
            (∑ h : Fin m, (A h) ^ 2) - V ^ 2 / (m : ℝ) := by
          have h1 : ∀ h : Fin m, (A h - V / (m : ℝ)) ^ 2 =
              (A h) ^ 2 - 2 * (V / (m : ℝ)) * A h + (V / (m : ℝ)) ^ 2 := fun _ ↦ by ring
          simp_rw [h1]
          rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hsum_A,
            Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
          field_simp [hmR_pos.ne']; ring
        rw [hsos]
        dsimp [c]
        have hm2_ne : (m : ℝ) ^ 2 - 1 ≠ 0 := by nlinarith
        field_simp [hmR_pos.ne', hm2_ne]; ring
      rw [hquad]
      exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    have hP_tri : SatisfiesPathIneq P := by
      intro i j k hij hik hjk
      simp only [P, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul, ← mul_add,
        ← Finset.sum_add_distrib]
      refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun h _ ↦ ?_) (by positivity)
      dsimp [P_h]
      by_cases hi : Even ((i.1 + m - h.1) % m) <;>
        by_cases hj : Even ((j.1 + m - h.1) % m) <;>
        by_cases hk : Even ((k.1 + m - h.1) % m) <;>
        simp [oddCycleSign, hi, hj, hk]
    have hP_obj : ∑ p ∈ upperPairs m, graphWeightMatrix (cycleGraph m) p.1 p.2 * P p.1 p.2 =
        (m : ℝ) ^ 2 / ((m : ℝ) + 1) := by
      classical
      rw [← Finset.sum_filter_add_sum_filter_not (upperPairs m)
        (fun p ↦ (cycleGraph m).Adj p.1 p.2)]
      have h0 : ∑ p ∈ (upperPairs m).filter (fun p ↦ ¬ (cycleGraph m).Adj p.1 p.2),
          graphWeightMatrix (cycleGraph m) p.1 p.2 * P p.1 p.2 = 0 :=
        Finset.sum_eq_zero fun p hp ↦ by
          rw [graphWeightMatrix_apply_of_not_adj (Finset.mem_filter.mp hp).2, zero_mul]
      rw [h0, add_zero]
      have hconst_edge : ∀ p ∈ (upperPairs m).filter (fun p ↦ (cycleGraph m).Adj p.1 p.2),
          graphWeightMatrix (cycleGraph m) p.1 p.2 * P p.1 p.2 = (m : ℝ) / ((m : ℝ) + 1) := by
        intro p hp
        obtain ⟨hp_up, hadj⟩ := Finset.mem_filter.mp hp
        rw [graphWeightMatrix_apply_of_adj hadj, one_mul]
        simp only [P, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul, P_h, Matrix.of_apply]
        rw [hedge_cut p hp_up hadj]
        dsimp [c]
        have hm1_ne : (m : ℝ) - 1 ≠ 0 := by linarith
        have hm1_pos' : (m : ℝ) + 1 ≠ 0 := by linarith
        have hm2_ne : (m : ℝ) ^ 2 - 1 ≠ 0 := by nlinarith
        field_simp [hmR_pos.ne', hm1_ne, hm1_pos', hm2_ne]; ring
      have hcard : ((upperPairs m).filter (fun p ↦ (cycleGraph m).Adj p.1 p.2)).card = m := by
        rw [upperPairs_filter_cycleGraph hm,
          Finset.card_image_of_injective _ (cycleUpperEdge_injective hm), Finset.card_fin]
      rw [Finset.sum_congr rfl hconst_edge, Finset.sum_const, hcard, nsmul_eq_mul]
      field_simp [(show (m : ℝ) + 1 ≠ 0 by linarith)]
    rw [uSdpDeltaGraph_eq_uSdpDelta, ← hP_obj]
    exact (isGreatest_uSdpDelta _).2 ⟨P, ⟨⟨hPsym, hPdiag, hP_psd⟩, hP_tri⟩, rfl⟩
  have hsdpD_le_cpD : uSdpDeltaGraph (cycleGraph m) ≤ uCpDeltaGraph (cycleGraph m) :=
    (sdp_triangle_comparison hWC).2.trans (min_le_right _ _)
  have hcut_le_exp : (m : ℝ) - 1 ≤ graphExponent F (cycleGraph m) := by
    rw [← graphMaxCut_cycleGraph_odd hm hodd]
    exact ((thm_weighted_cp F).2.1 hWC).1
  have hexp_le_cpD : graphExponent F (cycleGraph m) ≤ uCpDeltaGraph (cycleGraph m) :=
    ((thm_weighted_cp F).2.1 hWC).2.1
  have hid_alg : (m : ℝ) ^ 2 / ((m : ℝ) + 1) = (m : ℝ) - 1 + 1 / ((m : ℝ) + 1) := by
    field_simp [(show (m : ℝ) + 1 ≠ 0 by linarith)]; ring
  exact ⟨hcut_le_exp, hexp_le_cpD, by linarith, by linarith, hid_alg⟩

end Papers.arxiv_2610_34273
