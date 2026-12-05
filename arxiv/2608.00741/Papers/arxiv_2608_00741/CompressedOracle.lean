module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chengshen Gao, Yongzhen Xu, Shenggen Zheng,
   Lvzhou Li, "Quantum Speedups for Testing Similar Means", arXiv:2608.00741,
   https://arxiv.org/abs/2608.00741. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_00741.CompressedOracleCoupling

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Compressed-Oracle `Ω(m^{1/3})` Indistinguishability

This module proves the main compressed-oracle indistinguishability theorem
(`compressed_oracle_indistinguishability`) for additive quantum oracles on `(ZMod m × Bool) × Fin L`
by telescoping the collision-free leakage bound (`norm_sq_oracleY_leak_le`) and the exact
YES/NO compressed-oracle coupling bound (`norm_sq_oracleN_coupling_le`) across `T` queries:
`|𝔼_𝒴[C.acceptProb] - 𝔼_𝒩[C.acceptProb]| ≤ 16 * T * √(T / m)`.
-/

public section

namespace Papers.arxiv_2608_00741

open Cslib.Quantum
open scoped BigOperators

/-- Truncated collision-free hybrid state `truncChi C t ht` for `0 ≤ t ≤ C.queries`. -/
private noncomputable def truncChi {m L : ℕ} [NeZero m] {W : Type*} [Fintype W]
    (C : QuantumOracleCircuit ((ZMod m × Bool) × Fin L) W) :
    (t : ℕ) → t ≤ C.queries →
      EuclideanSpace ℂ ((((ZMod m × Bool) × Fin L) × OracleMode × W) ×
        ((Fin L → Option (ZMod m)) × (Fin L → Bool)))
  | 0, _ => runCompressedY C 0 (Nat.zero_le _)
  | t + 1, ht =>
      projCF (oracleY (tensorUnitary (C.step ⟨t, ht⟩) (LinearIsometryEquiv.refl ℂ _)
        (truncChi C t (Nat.le_of_succ_le ht))))

private lemma truncChi_invariant {m L : ℕ} [NeZero m] {W : Type*} [Fintype W]
    (C' : QuantumOracleCircuit ((ZMod m × Bool) × Fin L) W) :
    ∀ (t : ℕ) (ht : t ≤ C'.queries),
      SupportedCF t (truncChi C' t ht) ∧
      ‖truncChi C' t ht‖ ≤ 1 ∧
      ‖runCompressedY C' t ht - truncChi C' t ht‖ ≤
        ∑ k ∈ Finset.range t, 4 * Real.sqrt (((k : ℝ) + 1) / (m : ℝ)) ∧
      ‖runCompressedN C' t ht - embedCF (truncChi C' t ht)‖ ≤
        ∑ k ∈ Finset.range t, 4 * Real.sqrt (((k : ℝ) + 1) / (m : ℝ)) := by
  classical
  let DbY := (Fin L → Option (ZMod m)) × (Fin L → Bool)
  let DbN := (Fin L → Option (ZMod m)) × (ZMod m → Bool)
  intro t
  induction t with
  | zero =>
    intro ht
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro s D Db hne
      simp only [truncChi, runCompressedY_zero, prodState_apply, ket_apply] at hne
      have hp : (D, Db) = (fun _ ↦ none, fun _ ↦ false) := by
        by_contra h; simp [h] at hne
      rcases Prod.mk.inj hp with ⟨rfl, rfl⟩
      refine ⟨⟨fun _ _ ↦ rfl, fun _ _ _ h _ ↦ by simp at h⟩, ?_⟩
      simp [suppDb_none]
    · simp only [truncChi, runCompressedY_zero, norm_prodState, C'.init_norm, norm_ket, mul_one,
        le_rfl]
    · simp [truncChi]
    · have hinitN : embedCF (truncChi C' 0 ht) = runCompressedN C' 0 ht := by
        ext ⟨s, D, Dx⟩
        simp only [embedCF_apply, truncChi, runCompressedY_zero, runCompressedN_zero,
          prodState_apply, ket_apply]
        by_cases h0 : (D, Dx) = (fun _ ↦ none, fun _ ↦ false)
        · rcases Prod.mk.inj h0 with ⟨rfl, rfl⟩
          have hcfn : IsCFN (fun _ : Fin L ↦ (none : Option (ZMod m)))
              (fun _ : ZMod m ↦ false) :=
            ⟨fun _ _ _ h _ ↦ by simp at h, fun _ h ↦ by simp at h⟩
          have hpull : pullDb (fun _ : Fin L ↦ (none : Option (ZMod m)))
              (fun _ : ZMod m ↦ false) = fun _ ↦ false := by funext _; rfl
          simp [hcfn, hpull]
        · simp only [h0, ite_false, mul_zero]
          by_cases hcfn : IsCFN D Dx
          · have hneY : (D, pullDb D Dx) ≠ (fun _ ↦ none, fun _ ↦ false) := by
              intro hEq; apply h0
              rcases Prod.mk.inj hEq with ⟨rfl, hpull⟩
              have hDx0 : Dx = fun _ ↦ false := by
                funext y; cases hxy : Dx y
                · rfl
                · rcases hcfn.2 y hxy with ⟨i, hi⟩; simp at hi
              exact Prod.ext rfl hDx0
            simp [hcfn, hneY]
          · simp [hcfn]
      rw [hinitN, sub_self, norm_zero]; simp
  | succ t ih =>
    intro ht
    have htle : t ≤ C'.queries := Nat.le_of_succ_le ht
    rcases ih htle with ⟨hsupp, hnorm, hdY, hdN⟩
    let V := tensorUnitary (C'.step ⟨t, ht⟩)
      (LinearIsometryEquiv.refl ℂ (EuclideanSpace ℂ DbY))
    let VN := tensorUnitary (C'.step ⟨t, ht⟩)
      (LinearIsometryEquiv.refl ℂ (EuclideanSpace ℂ DbN))
    let φ := V (truncChi C' t htle)
    have hφ_supp : SupportedCF t φ := supportedCF_tensorUnitary _ hsupp
    have hφ_norm : ‖φ‖ ≤ 1 := by rw [V.norm_map]; exact hnorm
    have hstep_Y :
        ‖oracleY φ - projCF (oracleY φ)‖ ≤ 4 * Real.sqrt (((t : ℝ) + 1) / (m : ℝ)) := by
      have hsq := norm_sq_oracleY_leak_le hφ_supp
      have h1 : (12 * (t : ℝ) / (m : ℝ)) * ‖φ‖ ^ 2 ≤ 16 * (((t : ℝ) + 1) / (m : ℝ)) := by
        have hm : (0 : ℝ) < m := Nat.cast_pos.mpr (NeZero.pos m)
        have hφ2 : ‖φ‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg φ]
        calc (12 * (t : ℝ) / (m : ℝ)) * ‖φ‖ ^ 2
            ≤ (12 * (t : ℝ) / (m : ℝ)) * 1 := mul_le_mul_of_nonneg_left hφ2 (by positivity)
          _ ≤ 16 * (((t : ℝ) + 1) / (m : ℝ)) := by
              rw [mul_one, mul_div_assoc', div_le_div_iff_of_pos_right hm]
              linarith [Nat.cast_nonneg (α := ℝ) t]
      have hsq' : ‖oracleY φ - projCF (oracleY φ)‖ ^ 2 ≤
          (4 * Real.sqrt (((t : ℝ) + 1) / (m : ℝ))) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by positivity)]; linarith
      nlinarith [norm_nonneg (oracleY φ - projCF (oracleY φ)),
        Real.sqrt_nonneg (((t : ℝ) + 1) / (m : ℝ))]
    have hstep_N : ‖oracleN (embedCF φ) - embedCF (projCF (oracleY φ))‖ ≤
        4 * Real.sqrt (((t : ℝ) + 1) / (m : ℝ)) := by
      have hsq := norm_sq_oracleN_coupling_le hφ_supp
      have h1 : (16 * ((t : ℝ) + 1) / (m : ℝ)) * ‖φ‖ ^ 2 ≤ 16 * (((t : ℝ) + 1) / (m : ℝ)) := by
        have hφ2 : ‖φ‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg φ]
        calc (16 * ((t : ℝ) + 1) / (m : ℝ)) * ‖φ‖ ^ 2
            ≤ (16 * ((t : ℝ) + 1) / (m : ℝ)) * 1 := mul_le_mul_of_nonneg_left hφ2 (by positivity)
          _ = 16 * (((t : ℝ) + 1) / (m : ℝ)) := by ring
      have hsq' : ‖oracleN (embedCF φ) - embedCF (projCF (oracleY φ))‖ ^ 2 ≤
          (4 * Real.sqrt (((t : ℝ) + 1) / (m : ℝ))) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by positivity)]; linarith
      nlinarith [norm_nonneg (oracleN (embedCF φ) - embedCF (projCF (oracleY φ))),
        Real.sqrt_nonneg (((t : ℝ) + 1) / (m : ℝ))]
    refine ⟨supportedCF_projCF_oracleY hφ_supp, ?_, ?_, ?_⟩
    · exact (norm_projCF_le _).trans (by rw [oracleY.norm_map]; exact hφ_norm)
    · rw [Finset.sum_range_succ]
      have htri : ‖runCompressedY C' (t + 1) ht - truncChi C' (t + 1) ht‖ ≤
          ‖oracleY (V (runCompressedY C' t htle)) - oracleY φ‖ +
          ‖oracleY φ - projCF (oracleY φ)‖ := by
        have hEq : runCompressedY C' (t + 1) ht - truncChi C' (t + 1) ht =
            (oracleY (V (runCompressedY C' t htle)) - oracleY φ) +
              (oracleY φ - projCF (oracleY φ)) := by
          simp only [runCompressedY_succ, truncChi, V, φ]; abel
        rw [hEq]; exact norm_add_le _ _
      have hterm1 : ‖oracleY (V (runCompressedY C' t htle)) - oracleY φ‖ =
          ‖runCompressedY C' t htle - truncChi C' t htle‖ := by
        rw [← map_sub, oracleY.norm_map, ← map_sub, V.norm_map]
      linarith
    · rw [Finset.sum_range_succ]
      have hcomm : VN (embedCF (truncChi C' t htle)) = embedCF φ :=
        (embedCF_tensorUnitary (C'.step ⟨t, ht⟩) (truncChi C' t htle)).symm
      have htri : ‖runCompressedN C' (t + 1) ht - embedCF (truncChi C' (t + 1) ht)‖ ≤
          ‖oracleN (VN (runCompressedN C' t htle)) -
              oracleN (VN (embedCF (truncChi C' t htle)))‖ +
          ‖oracleN (embedCF φ) - embedCF (projCF (oracleY φ))‖ := by
        have hEq : runCompressedN C' (t + 1) ht - embedCF (truncChi C' (t + 1) ht) =
            (oracleN (VN (runCompressedN C' t htle)) -
              oracleN (VN (embedCF (truncChi C' t htle)))) +
              (oracleN (embedCF φ) - embedCF (projCF (oracleY φ))) := by
          simp only [runCompressedN_succ, truncChi, VN, hcomm]; abel
        rw [hEq]; exact norm_add_le _ _
      have hterm1 : ‖oracleN (VN (runCompressedN C' t htle)) -
            oracleN (VN (embedCF (truncChi C' t htle)))‖ =
          ‖runCompressedN C' t htle - embedCF (truncChi C' t htle)‖ := by
        rw [← map_sub, oracleN.norm_map, ← map_sub, VN.norm_map]
      linarith

private lemma accept_prob_diff_le {H α : Type*} [Fintype H] [Fintype α]
    (acc : Finset H) (u v : EuclideanSpace ℂ (H × α)) (hu : ‖u‖ ≤ 1) (hv : ‖v‖ ≤ 1) :
    |(∑ s ∈ acc, ∑ a : α, ‖u.ofLp (s, a)‖ ^ 2) - (∑ s ∈ acc, ∑ a : α, ‖v.ofLp (s, a)‖ ^ 2)| ≤
      2 * ‖u - v‖ := by
  classical
  let Pu : EuclideanSpace ℂ (H × α) :=
    WithLp.toLp 2 fun ⟨s, a⟩ ↦ if s ∈ acc then u.ofLp (s, a) else 0
  let Pv : EuclideanSpace ℂ (H × α) :=
    WithLp.toLp 2 fun ⟨s, a⟩ ↦ if s ∈ acc then v.ofLp (s, a) else 0
  have hPu_sq : ‖Pu‖ ^ 2 = ∑ s ∈ acc, ∑ a : α, ‖u.ofLp (s, a)‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
    have hflt : Finset.univ.filter (fun s : H ↦ s ∈ acc) = acc := by ext s; simp
    rw [← hflt, Finset.sum_filter]
    refine Finset.sum_congr rfl fun s _ ↦ by by_cases hs : s ∈ acc <;> simp [Pu, hs]
  have hPv_sq : ‖Pv‖ ^ 2 = ∑ s ∈ acc, ∑ a : α, ‖v.ofLp (s, a)‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
    have hflt : Finset.univ.filter (fun s : H ↦ s ∈ acc) = acc := by ext s; simp
    rw [← hflt, Finset.sum_filter]
    refine Finset.sum_congr rfl fun s _ ↦ by by_cases hs : s ∈ acc <;> simp [Pv, hs]
  have hPu_le : ‖Pu‖ ≤ 1 := by
    have hsq : ‖Pu‖ ^ 2 ≤ ‖u‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      refine Finset.sum_le_sum fun ⟨s, a⟩ _ ↦ by dsimp [Pu]; split_ifs <;> simp
    nlinarith [norm_nonneg Pu, norm_nonneg u]
  have hPv_le : ‖Pv‖ ≤ 1 := by
    have hsq : ‖Pv‖ ^ 2 ≤ ‖v‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      refine Finset.sum_le_sum fun ⟨s, a⟩ _ ↦ by dsimp [Pv]; split_ifs <;> simp
    nlinarith [norm_nonneg Pv, norm_nonneg v]
  have hdiff_le : ‖Pu - Pv‖ ≤ ‖u - v‖ := by
    have hsq : ‖Pu - Pv‖ ^ 2 ≤ ‖u - v‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      refine Finset.sum_le_sum fun ⟨s, a⟩ _ ↦ ?_
      rw [PiLp.sub_apply, PiLp.sub_apply]
      dsimp [Pu, Pv]; split_ifs <;> simp
    nlinarith [norm_nonneg (Pu - Pv), norm_nonneg (u - v)]
  rw [← hPu_sq, ← hPv_sq, show ‖Pu‖ ^ 2 - ‖Pv‖ ^ 2 = (‖Pu‖ + ‖Pv‖) * (‖Pu‖ - ‖Pv‖) by ring,
    abs_mul, abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
  calc (‖Pu‖ + ‖Pv‖) * |‖Pu‖ - ‖Pv‖|
      ≤ 2 * ‖Pu - Pv‖ := by
        have h1 : |‖Pu‖ - ‖Pv‖| ≤ ‖Pu - Pv‖ := abs_norm_sub_norm_le Pu Pv
        have h2 : ‖Pu‖ + ‖Pv‖ ≤ 2 := by linarith
        calc (‖Pu‖ + ‖Pv‖) * |‖Pu‖ - ‖Pv‖|
            ≤ 2 * |‖Pu‖ - ‖Pv‖| := mul_le_mul_of_nonneg_right h2 (abs_nonneg _)
          _ ≤ 2 * ‖Pu - Pv‖ := mul_le_mul_of_nonneg_left h1 (by norm_num)
    _ ≤ 2 * ‖u - v‖ := mul_le_mul_of_nonneg_left hdiff_le (by norm_num)

/-- **Compressed-Oracle Indistinguishability (`Ω(m^{1/3})`)**:
for any `m, L` with `NeZero m`, any `T`-query circuit `C` over `(ZMod m × Bool) × Fin L`, and any
acceptance set `acc`, the average acceptance probabilities under
- `𝒴`: i.i.d. uniform `(g, b) : (Fin L → ZMod m) × (Fin L → Bool)`, and
- `𝒩`: `(g, x ∘ g)` for uniform `(g, x) : (Fin L → ZMod m) × (ZMod m → Bool)`
differ by at most `16 * T * √(T / m)`. -/
theorem compressed_oracle_indistinguishability {m L : ℕ} [NeZero m] {W : Type*} [Fintype W]
    (C : QuantumOracleCircuit ((ZMod m × Bool) × Fin L) W)
    (acc : Finset (((ZMod m × Bool) × Fin L) × OracleMode × W)) :
    |(1 / ((m : ℝ) ^ L * (2 : ℝ) ^ L)) *
        (∑ g : Fin L → ZMod m, ∑ b : Fin L → Bool, C.acceptProb acc (addOracle g b)) -
      (1 / ((m : ℝ) ^ L * (2 : ℝ) ^ m)) *
        (∑ g : Fin L → ZMod m, ∑ x : ZMod m → Bool,
          C.acceptProb acc (addOracle g (fun z ↦ x (g z))))| ≤
      16 * (C.queries : ℝ) * Real.sqrt ((C.queries : ℝ) / (m : ℝ)) := by
  classical
  obtain ⟨C', hq', hacc'⟩ := exists_phase_circuit_eq C
  have hL_eq : ∑ g : Fin L → ZMod m, ∑ b : Fin L → Bool, C.acceptProb acc (addOracle g b) =
      ∑ g : Fin L → ZMod m, ∑ b : Fin L → Bool, C'.acceptProb acc (phaseOracle g b) :=
    Finset.sum_congr rfl fun g _ ↦ Finset.sum_congr rfl fun b _ ↦ by
      rw [QuantumOracleCircuit.acceptProb_eq_sum, QuantumOracleCircuit.acceptProb_eq_sum, hacc' g b]
  have hR_eq : ∑ g : Fin L → ZMod m, ∑ x : ZMod m → Bool,
        C.acceptProb acc (addOracle g (fun z ↦ x (g z))) =
      ∑ g : Fin L → ZMod m, ∑ x : ZMod m → Bool,
        C'.acceptProb acc (phaseOracle g (fun z ↦ x (g z))) :=
    Finset.sum_congr rfl fun g _ ↦ Finset.sum_congr rfl fun x _ ↦ by
      rw [QuantumOracleCircuit.acceptProb_eq_sum, QuantumOracleCircuit.acceptProb_eq_sum,
        hacc' g (fun z ↦ x (g z))]
  rw [hL_eq, hR_eq, ← hq', ← norm_sq_acc_runCompressedY C' acc,
    ← norm_sq_acc_runCompressedN C' acc]
  let DbY := (Fin L → Option (ZMod m)) × (Fin L → Bool)
  let DbN := (Fin L → Option (ZMod m)) × (ZMod m → Bool)
  rcases truncChi_invariant C' C'.queries le_rfl with ⟨hsuppT, hnormT, hdYT, hdNT⟩
  let VF := tensorUnitary C'.final (LinearIsometryEquiv.refl ℂ (EuclideanSpace ℂ DbY))
  let VFN := tensorUnitary C'.final (LinearIsometryEquiv.refl ℂ (EuclideanSpace ℂ DbN))
  let finY := VF (runCompressedY C' C'.queries le_rfl)
  let finN := VFN (runCompressedN C' C'.queries le_rfl)
  let finChi := VF (truncChi C' C'.queries le_rfl)
  have hfinChi_supp : SupportedCF C'.queries finChi := supportedCF_tensorUnitary _ hsuppT
  have hsum_le : ∑ k ∈ Finset.range C'.queries, 4 * Real.sqrt (((k : ℝ) + 1) / (m : ℝ)) ≤
      4 * (C'.queries : ℝ) * Real.sqrt ((C'.queries : ℝ) / (m : ℝ)) := by
    calc ∑ k ∈ Finset.range C'.queries, 4 * Real.sqrt (((k : ℝ) + 1) / (m : ℝ))
        ≤ ∑ _k ∈ Finset.range C'.queries, 4 * Real.sqrt ((C'.queries : ℝ) / (m : ℝ)) := by
          refine Finset.sum_le_sum fun k hk ↦ mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_)
            (by norm_num)
          have hk' : k + 1 ≤ C'.queries := Finset.mem_range.mp hk
          exact div_le_div_of_nonneg_right (by exact_mod_cast hk') (Nat.cast_nonneg _)
      _ = 4 * (C'.queries : ℝ) * Real.sqrt ((C'.queries : ℝ) / (m : ℝ)) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
  have hacc_chi_eq : ∑ s ∈ acc, ∑ q : DbN, ‖(embedCF finChi).ofLp (s, q)‖ ^ 2 =
      ∑ s ∈ acc, ∑ p : DbY, ‖finChi.ofLp (s, p)‖ ^ 2 := by
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun D _ ↦ ?_
    have hL : ∑ Dx : ZMod m → Bool, ‖(embedCF finChi).ofLp (s, D, Dx)‖ ^ 2 =
        ∑ Dx ∈ Finset.univ.filter (fun Dx : ZMod m → Bool ↦ IsCFN D Dx),
          ‖finChi.ofLp (s, D, pullDb D Dx)‖ ^ 2 := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun Dx _ ↦ ?_
      rw [embedCF_apply]; split_ifs <;> simp
    have hR : ∑ Db : Fin L → Bool, ‖finChi.ofLp (s, D, Db)‖ ^ 2 =
        ∑ Db ∈ Finset.univ.filter (fun Db : Fin L → Bool ↦ IsCF D Db),
          ‖finChi.ofLp (s, D, Db)‖ ^ 2 := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun Db _ ↦ ?_
      by_cases hcf : IsCF D Db
      · simp [hcf]
      · simp only [hcf, ite_false]
        have hz : finChi.ofLp (s, D, Db) = 0 := by
          by_contra hne; exact hcf (hfinChi_supp s D Db hne).1
        simp [hz]
    rw [hL, hR]
    refine Finset.sum_bij (fun Dx _ ↦ pullDb D Dx) ?_ ?_ ?_ ?_
    · intro Dx hDx; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        isCF_pullDb (Finset.mem_filter.mp hDx).2⟩
    · intro Dx₁ h₁ Dx₂ h₂ hEq
      rw [← pushDb_pullDb (Finset.mem_filter.mp h₁).2,
        ← pushDb_pullDb (Finset.mem_filter.mp h₂).2, hEq]
    · intro Db hDb
      have h1 := (Finset.mem_filter.mp hDb).2
      exact ⟨pushDb D Db, Finset.mem_filter.mpr ⟨Finset.mem_univ _, isCFN_pushDb h1⟩,
        pullDb_pushDb h1⟩
    · intro _ _; rfl
  have hnorm_finY : ‖finY‖ ≤ 1 := by
    have h1 : ∀ (t : ℕ) (ht : t ≤ C'.queries), ‖runCompressedY C' t ht‖ = 1 := by
      intro t; induction t with
      | zero => intro _; simp [runCompressedY_zero, norm_prodState, C'.init_norm, norm_ket]
      | succ t ih =>
        intro ht; simp only [runCompressedY_succ, LinearIsometryEquiv.norm_map]
        exact ih (Nat.le_of_succ_le ht)
    rw [show ‖finY‖ = ‖runCompressedY C' C'.queries le_rfl‖ from VF.norm_map _, h1]
  have hnorm_finN : ‖finN‖ ≤ 1 := by
    have h1 : ∀ (t : ℕ) (ht : t ≤ C'.queries), ‖runCompressedN C' t ht‖ = 1 := by
      intro t; induction t with
      | zero => intro _; simp [runCompressedN_zero, norm_prodState, C'.init_norm, norm_ket]
      | succ t ih =>
        intro ht; simp only [runCompressedN_succ, LinearIsometryEquiv.norm_map]
        exact ih (Nat.le_of_succ_le ht)
    rw [show ‖finN‖ = ‖runCompressedN C' C'.queries le_rfl‖ from VFN.norm_map _, h1]
  have hnorm_finChi : ‖finChi‖ ≤ 1 := by rw [VF.norm_map]; exact hnormT
  have hnorm_emb : ‖embedCF finChi‖ ≤ 1 := (norm_embedCF_le finChi).trans hnorm_finChi
  have hdistY : ‖finY - finChi‖ ≤
      4 * (C'.queries : ℝ) * Real.sqrt ((C'.queries : ℝ) / (m : ℝ)) := by
    rw [show finY - finChi =
        VF (runCompressedY C' C'.queries le_rfl - truncChi C' C'.queries le_rfl)
      from (map_sub VF _ _).symm, VF.norm_map]
    exact hdYT.trans hsum_le
  have hdistN : ‖finN - embedCF finChi‖ ≤
      4 * (C'.queries : ℝ) * Real.sqrt ((C'.queries : ℝ) / (m : ℝ)) := by
    have hcomm : embedCF finChi = VFN (embedCF (truncChi C' C'.queries le_rfl)) :=
      embedCF_tensorUnitary C'.final (truncChi C' C'.queries le_rfl)
    rw [hcomm, show finN - VFN (embedCF (truncChi C' C'.queries le_rfl)) =
      VFN (runCompressedN C' C'.queries le_rfl - embedCF (truncChi C' C'.queries le_rfl)) from
        (map_sub VFN _ _).symm, VFN.norm_map]
    exact hdNT.trans hsum_le
  have hdiffY := accept_prob_diff_le acc finY finChi hnorm_finY hnorm_finChi
  have hdiffN := accept_prob_diff_le acc finN (embedCF finChi) hnorm_finN hnorm_emb
  dsimp only
  calc |(∑ s ∈ acc, ∑ p : DbY, ‖finY.ofLp (s, p)‖ ^ 2) -
          (∑ s ∈ acc, ∑ q : DbN, ‖finN.ofLp (s, q)‖ ^ 2)|
      = |((∑ s ∈ acc, ∑ p : DbY, ‖finY.ofLp (s, p)‖ ^ 2) -
            (∑ s ∈ acc, ∑ p : DbY, ‖finChi.ofLp (s, p)‖ ^ 2)) -
         ((∑ s ∈ acc, ∑ q : DbN, ‖finN.ofLp (s, q)‖ ^ 2) -
            (∑ s ∈ acc, ∑ q : DbN, ‖(embedCF finChi).ofLp (s, q)‖ ^ 2))| := by
        rw [hacc_chi_eq]; ring_nf
    _ ≤ |(∑ s ∈ acc, ∑ p : DbY, ‖finY.ofLp (s, p)‖ ^ 2) -
            (∑ s ∈ acc, ∑ p : DbY, ‖finChi.ofLp (s, p)‖ ^ 2)| +
        |(∑ s ∈ acc, ∑ q : DbN, ‖finN.ofLp (s, q)‖ ^ 2) -
            (∑ s ∈ acc, ∑ q : DbN, ‖(embedCF finChi).ofLp (s, q)‖ ^ 2)| := abs_sub _ _
    _ ≤ 2 * ‖finY - finChi‖ + 2 * ‖finN - embedCF finChi‖ := by linarith
    _ ≤ 16 * (C'.queries : ℝ) * Real.sqrt ((C'.queries : ℝ) / (m : ℝ)) := by linarith

end Papers.arxiv_2608_00741
