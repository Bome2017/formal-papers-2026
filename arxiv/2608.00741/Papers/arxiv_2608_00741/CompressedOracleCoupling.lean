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

public import Papers.arxiv_2608_00741.CompressedOracleLeak

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Compressed-Oracle Single-Step Coupling Discrepancy Bound (`E₂`)

This module proves the single-step coupling discrepancy bound `norm_sq_oracleN_coupling_le`:
for any state `χ` supported on collision-free YES databases with `|suppDb D| ≤ t`,
`‖oracleN (embedCF χ) - embedCF (projCF (oracleY χ))‖^2 ≤ (16 * (t + 1) / m) * ‖χ‖^2`.
-/

public section

namespace Papers.arxiv_2608_00741

open Cslib.Quantum
open scoped BigOperators ComplexConjugate

/-! ### Database Support Characterizations on Fibers -/

private theorem isCFN_update_none_iff {m L : ℕ} [NeZero m]
    {D₀ : Fin L → Option (ZMod m)} {z : Fin L} (hDz : D₀ z = none) (hInj : InjD D₀)
    (Dx : ZMod m → Bool) :
    IsCFN (Function.update D₀ z none) Dx ↔ outSet (valSet D₀) Dx = ∅ := by
  have hEq : Function.update D₀ z none = D₀ := by
    funext i; by_cases hi : i = z <;> simp [hi, hDz]
  rw [hEq, isCFN_iff, Finset.eq_empty_iff_forall_notMem]
  refine ⟨fun ⟨_, h2⟩ y hy ↦ ?_, fun h ↦ ⟨hInj, fun y hy ↦ ?_⟩⟩
  · rcases (Finset.mem_filter.mp hy).2 with ⟨hyS, hxy⟩
    exact hyS (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2 y hxy⟩)
  · by_contra hno
    have hyS : y ∉ valSet D₀ := fun hm' ↦ hno (Finset.mem_filter.mp hm').2
    exact h y (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hyS, hy⟩)

private theorem isCFN_update_some_iff {m L : ℕ} [NeZero m]
    {D₀ : Fin L → Option (ZMod m)} {z : Fin L} (hDz : D₀ z = none) (hInj : InjD D₀)
    (Dx : ZMod m → Bool) (y : ZMod m) :
    IsCFN (Function.update D₀ z (some y)) Dx ↔
      y ∉ valSet D₀ ∧ (outSet (valSet D₀) Dx = ∅ ∨ outSet (valSet D₀) Dx = {y}) := by
  rw [isCFN_iff, injD_update_iff hDz hInj (some y)]
  constructor
  · intro ⟨h1, h2⟩
    have hyS : y ∉ valSet D₀ := h1 y rfl
    refine ⟨hyS, ?_⟩
    by_cases hxy : Dx y = true
    · right; ext y'
      simp only [mem_outSet_iff, Finset.mem_singleton]
      constructor
      · intro ⟨hy'S, hxy'⟩
        rcases h2 y' hxy' with ⟨i, hi⟩
        by_cases hiz : i = z
        · subst hiz; rw [Function.update_self] at hi; cases hi; rfl
        · rw [Function.update_of_ne hiz] at hi
          exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨i, hi⟩⟩) hy'S
      · rintro rfl; exact ⟨hyS, hxy⟩
    · left; rw [Finset.eq_empty_iff_forall_notMem]
      intro y' hy'
      rcases (Finset.mem_filter.mp hy').2 with ⟨hy'S, hxy'⟩
      rcases h2 y' hxy' with ⟨i, hi⟩
      by_cases hiz : i = z
      · subst hiz; rw [Function.update_self] at hi; cases hi; exact hxy hxy'
      · rw [Function.update_of_ne hiz] at hi
        exact hy'S (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨i, hi⟩⟩)
  · intro ⟨hyS, hout⟩
    refine ⟨fun y' hy' ↦ by cases hy'; exact hyS, fun y' hxy' ↦ ?_⟩
    by_cases hy'S : y' ∈ valSet D₀
    · rcases (Finset.mem_filter.mp hy'S).2 with ⟨i, hi⟩
      have hiz : i ≠ z := fun heq ↦ by rw [heq, hDz] at hi; simp at hi
      exact ⟨i, by simpa [Function.update_of_ne hiz] using hi⟩
    · have hmem : y' ∈ outSet (valSet D₀) Dx :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy'S, hxy'⟩
      rcases hout with h0 | h1
      · rw [h0] at hmem; simp at hmem
      · rw [h1, Finset.mem_singleton] at hmem; subst hmem; exact ⟨z, by simp⟩

private theorem pullDb_update_eq {m L : ℕ}
    {D₀ : Fin L → Option (ZMod m)} {z : Fin L} (hDz : D₀ z = none)
    (Dx : ZMod m → Bool) (a : Option (ZMod m)) :
    pullDb (Function.update D₀ z a) Dx =
      match a with
      | none => pullDb D₀ Dx
      | some y => Function.update (pullDb D₀ Dx) z (Dx y) := by
  funext i
  by_cases hiz : i = z
  · subst hiz; cases a <;> simp [pullDb_apply, hDz]
  · cases a <;> simp [pullDb_apply, Function.update_of_ne hiz]

/-- When `outSet (valSet D₀) Dx = ∅`, updating `D₀` at `z` (`D₀ z = none`) matches `embedCF χ`
against `χ` evaluated at `pullDb D₀ Dx`. -/
private theorem embedCF_eq_chi_of_outSet_empty {m L : ℕ} [NeZero m] {W : Type*}
    {t : ℕ} {χ : EuclideanSpace ℂ ((((ZMod m × Bool) × Fin L) × OracleMode × W) ×
      ((Fin L → Option (ZMod m)) × (Fin L → Bool)))}
    (hχ : SupportedCF t χ) (s : ((ZMod m × Bool) × Fin L) × OracleMode × W)
    {D₀ : Fin L → Option (ZMod m)} {z : Fin L} (hDz : D₀ z = none) (hInj : InjD D₀)
    {Dx : ZMod m → Bool} (h0 : outSet (valSet D₀) Dx = ∅) (a : Option (ZMod m)) :
    (embedCF χ).ofLp (s, Function.update D₀ z a, Dx) =
      χ.ofLp (s, Function.update D₀ z a, pullDb D₀ Dx) := by
  classical
  have hDbOf_z : pullDb D₀ Dx z = false := by simp [pullDb_apply, hDz]
  rw [embedCF_apply]
  cases a with
  | none =>
    simp [(isCFN_update_none_iff hDz hInj Dx).mpr h0, pullDb_update_eq hDz]
  | some y =>
    by_cases hyS : y ∈ valSet D₀
    · have hno : ¬ IsCFN (Function.update D₀ z (some y)) Dx := fun h ↦
        ((isCFN_update_some_iff hDz hInj Dx y).mp h).1 hyS
      simp only [hno, ite_false]; symm
      by_contra hne
      exact ((injD_update_iff hDz hInj (some y)).mp
        (hχ s (Function.update D₀ z (some y)) (pullDb D₀ Dx) hne).1.2) y rfl hyS
    · have hxy : Dx y = false := by
        by_contra htrue
        have : y ∈ outSet (valSet D₀) Dx :=
          mem_outSet_iff.mpr ⟨hyS, Bool.eq_true_of_not_eq_false htrue⟩
        rw [h0] at this; simp at this
      simp [(isCFN_update_some_iff hDz hInj Dx y).mpr ⟨hyS, Or.inl h0⟩,
        pullDb_update_eq hDz, hxy,
        (Function.update_eq_self_iff (f := pullDb D₀ Dx) (a := z)).mpr
          (show false = pullDb D₀ Dx z from hDbOf_z.symm)]

private theorem stdDecomp_ket_some_some_ne (m : ℕ) [NeZero m] {y y' : ZMod m} (hne : y' ≠ y) :
    (stdDecomp m (ket (some y'))).ofLp (some y) = -((1 / (m : ℝ) : ℝ) : ℂ) := by
  have hm : (0 : ℝ) < m := Nat.cast_pos.mpr (NeZero.pos m)
  rw [stdDecomp_apply_some, ket_apply, ket_apply]
  simp only [Option.some.injEq, hne.symm, reduceCtorEq, ite_false, zero_add, zero_sub, mul_neg]
  rw [Finset.sum_eq_single y']
  · simp only [ket_apply, ite_true, mul_one]
    rw [← Complex.ofReal_mul, div_mul_div_comm, one_mul, Real.mul_self_sqrt hm.le]
  · intro y'' _ hy''; simp [ket_apply, hy'']
  · intro h; exact absurd (Finset.mem_univ _) h

private theorem stdDecomp_ket_some_some_self (m : ℕ) [NeZero m] (y : ZMod m) :
    (stdDecomp m (ket (some y))).ofLp (some y) = 1 - ((1 / (m : ℝ) : ℝ) : ℂ) := by
  have hm : (0 : ℝ) < m := Nat.cast_pos.mpr (NeZero.pos m)
  rw [stdDecomp_apply_some, ket_apply, ket_apply]
  simp only [ite_true, reduceCtorEq, ite_false, zero_sub, mul_neg]
  rw [Finset.sum_eq_single y]
  · simp only [ket_apply, ite_true, mul_one]
    rw [← Complex.ofReal_mul, div_mul_div_comm, one_mul, Real.mul_self_sqrt hm.le]; ring
  · intro y' _ hy'; simp [ket_apply, hy']
  · intro h; exact absurd (Finset.mem_univ _) h

/-! ### Factored Fiber Bounds (`v = false` and `v = true`) -/

/-- Fiber coupling bound for `effV s = false` on a collision-free base `D₀` (`D₀ z = none`). -/
private theorem fiber_coupling_false {m L : ℕ} [NeZero m] {W : Type*} [Fintype W]
    {t : ℕ} {χ : EuclideanSpace ℂ ((((ZMod m × Bool) × Fin L) × OracleMode × W) ×
      ((Fin L → Option (ZMod m)) × (Fin L → Bool)))}
    (hχ : SupportedCF t χ)
    (s : ((ZMod m × Bool) × Fin L) × OracleMode × W) (hv : effV s = false)
    (D₀ : Fin L → Option (ZMod m)) (hDz : D₀ (effZ s) = none)
    (hInj : InjD D₀) (hcard : (suppDb D₀).card ≤ t) :
    ∑ Dx : ZMod m → Bool, ∑ c : Option (ZMod m),
        ‖(oracleN (embedCF χ) - embedCF (projCF (oracleY χ))).ofLp
          (s, Function.update D₀ (effZ s) c, Dx)‖ ^ 2 ≤
      (16 * ((t : ℝ) + 1) / (m : ℝ)) *
        ∑ Dx : ZMod m → Bool, ∑ c : Option (ZMod m),
          ‖(embedCF χ).ofLp (s, Function.update D₀ (effZ s) c, Dx)‖ ^ 2 := by
  classical
  have hm : (0 : ℝ) < m := Nat.cast_pos.mpr (NeZero.pos m)
  let z := effZ s
  let u := effU s
  let S := valSet D₀
  have hS_le : (S.card : ℝ) ≤ (t : ℝ) :=
    Nat.cast_le.mpr ((card_valSet_le_suppDb D₀).trans hcard)
  let fDx (Dx : ZMod m → Bool) : EuclideanSpace ℂ (Option (ZMod m)) :=
    WithLp.toLp 2 fun a ↦ (embedCF χ).ofLp (s, Function.update D₀ z a, Dx)
  have hfDx_zero_S : ∀ (Dx : ZMod m → Bool), ∀ y ∈ S, (fDx Dx).ofLp (some y) = 0 := fun Dx y hy ↦ by
    change (embedCF χ).ofLp (s, Function.update D₀ z (some y), Dx) = 0
    rw [embedCF_apply]
    have hno : ¬ IsCFN (Function.update D₀ z (some y)) Dx := fun h ↦
      ((isCFN_update_some_iff hDz hInj Dx y).mp h).1 hy
    simp [hno]
  have hN_eq : ∀ (Dx : ZMod m → Bool) (c : Option (ZMod m)),
      (oracleN (embedCF χ)).ofLp (s, Function.update D₀ z c, Dx) =
        (kmOp m u (fDx Dx)).ofLp c := fun Dx c ↦ by
    rw [oracleN_apply, kmOp_apply]
    dsimp only [z, u] at hv ⊢
    simp only [hv, Bool.false_eq_true, ite_false, Function.update_self]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    have hupd : Function.update (Function.update D₀ z c) z a = Function.update D₀ z a := by
      funext i; by_cases hi : i = z <;> simp [hi]
    rw [hupd]
    change _ * (fDx Dx).ofLp a + ∑ y : ZMod m, _ * (fDx Dx).ofLp a = _
    rw [← Finset.sum_mul, ← add_mul]
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun Dx _ ↦ ?_
  have hR_norm : ∑ c : Option (ZMod m), ‖(embedCF χ).ofLp (s, Function.update D₀ z c, Dx)‖ ^ 2 =
      ‖fDx Dx‖ ^ 2 := (EuclideanSpace.norm_sq_eq (fDx Dx)).symm
  rw [hR_norm]
  have hDbOf_z : pullDb D₀ Dx z = false := by simp [pullDb_apply, z, hDz]
  by_cases h0 : outSet S Dx = ∅
  · have hmatch : ∀ c : Option (ZMod m),
        (embedCF (projCF (oracleY χ))).ofLp (s, Function.update D₀ z c, Dx) =
          if ∀ y : ZMod m, c = some y → y ∉ S then (kmOp m u (fDx Dx)).ofLp c else 0 := fun c ↦ by
      rw [embedCF_apply]
      have hcfn_c : IsCFN (Function.update D₀ z c) Dx ↔ ∀ y, c = some y → y ∉ S := by
        cases c with
        | none =>
          rw [show z = effZ s from rfl, isCFN_update_none_iff hDz hInj]
          simp [S, h0]
        | some y =>
          rw [show z = effZ s from rfl, isCFN_update_some_iff hDz hInj]
          simp [S, h0]
      by_cases hc : ∀ y : ZMod m, c = some y → y ∉ S
      · have hcfn' : IsCFN (Function.update D₀ z c) Dx := hcfn_c.mpr hc
        simp only [hcfn', eq_true hc, ite_true]
        rw [projCF_apply]
        have hcf' : IsCF (Function.update D₀ z c) (pullDb (Function.update D₀ z c) Dx) :=
          isCF_pullDb hcfn'
        simp only [hcf', ite_true]
        have hpull_eq : pullDb (Function.update D₀ z c) Dx = pullDb D₀ Dx := by
          rw [show z = effZ s from rfl, pullDb_update_eq hDz]
          cases c with
          | none => rfl
          | some y =>
            have hyS : y ∉ S := hc y rfl
            have hxy : Dx y = false := by
              by_contra htrue
              have : y ∈ outSet S Dx := Finset.mem_filter.mpr
                ⟨Finset.mem_univ _, hyS, Bool.eq_true_of_not_eq_false htrue⟩
              rw [h0] at this; simp at this
            simp [hxy, show pullDb D₀ Dx (effZ s) = false from hDbOf_z]
        rw [hpull_eq, oracleY_apply, kmOp_apply]
        dsimp only
        simp only [show effZ s = z from rfl, show effU s = u from rfl,
          show effV s = false from hv, Bool.false_eq_true, ite_false, Function.update_self,
          hDbOf_z, siteUY_false_eq]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        have hupd : Function.update (Function.update D₀ z c) z a = Function.update D₀ z a := by
          funext i; by_cases hi : i = z <;> simp [hi]
        rw [hupd]
        have hfa : (fDx Dx).ofLp a = χ.ofLp (s, Function.update D₀ z a, pullDb D₀ Dx) :=
          embedCF_eq_chi_of_outSet_empty hχ s hDz hInj h0 a
        rw [hfa, add_mul]
      · have hno : ¬ IsCFN (Function.update D₀ z c) Dx := fun h ↦ hc (hcfn_c.mp h)
        simp [hno, hc]
    rw [Fintype.sum_option]
    have hnone_diff : ‖(oracleN (embedCF χ) - embedCF (projCF (oracleY χ))).ofLp
        (s, Function.update D₀ z none, Dx)‖ ^ 2 = 0 := by
      rw [PiLp.sub_apply, hN_eq, hmatch]; simp
    rw [hnone_diff, zero_add]
    calc ∑ y : ZMod m, ‖(oracleN (embedCF χ) - embedCF (projCF (oracleY χ))).ofLp
            (s, Function.update D₀ z (some y), Dx)‖ ^ 2
        = ∑ y ∈ S, ‖(kmOp m u (fDx Dx)).ofLp (some y)‖ ^ 2 := by
          have hS_flt : Finset.univ.filter (· ∈ S) = S := by ext y; simp
          rw [← hS_flt, Finset.sum_filter]
          refine Finset.sum_congr rfl fun y _ ↦ ?_
          rw [PiLp.sub_apply, hN_eq, hmatch]
          by_cases hy : y ∈ S
          · have hnot : ¬ (∀ y', some y = some y' → y' ∉ S) := fun h ↦ h y rfl hy
            simp only [hy, ite_true, eq_false hnot, ite_false, sub_zero]
          · have hok : ∀ y', some y = some y' → y' ∉ S := fun y' h ↦ by cases h; exact hy
            simp only [hy, ite_false, eq_true hok, ite_true, sub_self, norm_zero,
              zero_pow two_ne_zero]
      _ ≤ ∑ _y ∈ S, (12 / (m : ℝ)) * ‖fDx Dx‖ ^ 2 :=
          Finset.sum_le_sum fun y hy ↦ norm_sq_kmOp_some_of_zero m u (fDx Dx) (hfDx_zero_S Dx y hy)
      _ = (S.card : ℝ) * ((12 / (m : ℝ)) * ‖fDx Dx‖ ^ 2) := by simp
      _ ≤ (16 * ((t : ℝ) + 1) / (m : ℝ)) * ‖fDx Dx‖ ^ 2 := by
          have h1 : (S.card : ℝ) * (12 / (m : ℝ)) ≤ 16 * ((t : ℝ) + 1) / (m : ℝ) := by
            rw [mul_div_assoc', div_le_div_iff_of_pos_right hm]; linarith
          calc (S.card : ℝ) * ((12 / (m : ℝ)) * ‖fDx Dx‖ ^ 2)
              = ((S.card : ℝ) * (12 / (m : ℝ))) * ‖fDx Dx‖ ^ 2 := by ring
            _ ≤ (16 * ((t : ℝ) + 1) / (m : ℝ)) * ‖fDx Dx‖ ^ 2 :=
                mul_le_mul_of_nonneg_right h1 (sq_nonneg _)
  · by_cases h1 : (outSet S Dx).card = 1
    · rcases Finset.card_eq_one.mp h1 with ⟨y₁, hy₁_eq⟩
      have hy₁_mem : y₁ ∈ outSet S Dx := by rw [hy₁_eq]; exact Finset.mem_singleton_self y₁
      have hy₁S : y₁ ∉ S := (Finset.mem_filter.mp hy₁_mem).2.1
      have hxy₁ : Dx y₁ = true := (Finset.mem_filter.mp hy₁_mem).2.2
      let α : ℂ := χ.ofLp (s, Function.update D₀ z (some y₁), Function.update (pullDb D₀ Dx) z true)
      have hfDx_ket : fDx Dx = α • ket (some y₁) := by
        ext a; change (embedCF χ).ofLp (s, Function.update D₀ z a, Dx) = _
        rw [embedCF_apply, PiLp.smul_apply, ket_apply, smul_eq_mul]
        cases a with
        | none =>
          have hno : ¬ IsCFN (Function.update D₀ z none) Dx := by
            rw [isCFN_update_none_iff hDz hInj]; exact h0
          simp [hno]
        | some y =>
          by_cases hy : y = y₁
          · subst hy
            have hok : IsCFN (Function.update D₀ z (some y)) Dx :=
              (isCFN_update_some_iff hDz hInj Dx y).mpr ⟨hy₁S, Or.inr hy₁_eq⟩
            simp only [hok, ite_true, mul_one]
            rw [show z = effZ s from rfl, pullDb_update_eq hDz]
            simp [hxy₁, α, z]
          · have hno : ¬ IsCFN (Function.update D₀ z (some y)) Dx := by
              rw [isCFN_update_some_iff hDz hInj]; rintro ⟨_, hE | hS1⟩
              · exact h0 hE
              · have : y₁ ∈ ({y} : Finset (ZMod m)) := by rw [← hS1]; exact hy₁_mem
                exact hy (Finset.mem_singleton.mp this).symm
            simp [hno, hy]
      have hY_ket : ∀ c : Option (ZMod m),
          (embedCF (projCF (oracleY χ))).ofLp (s, Function.update D₀ z c, Dx) =
            ((zmodChar m u y₁ * α) • ket (some y₁)).ofLp c := fun c ↦ by
        rw [embedCF_apply, PiLp.smul_apply, ket_apply, smul_eq_mul]
        by_cases hc : c = some y₁
        · subst hc
          have hok : IsCFN (Function.update D₀ z (some y₁)) Dx :=
            (isCFN_update_some_iff hDz hInj Dx y₁).mpr ⟨hy₁S, Or.inr hy₁_eq⟩
          simp only [hok, ite_true, mul_one]
          rw [projCF_apply]
          simp only [isCF_pullDb hok, ite_true]
          rw [show pullDb (Function.update D₀ z (some y₁)) Dx =
              Function.update (pullDb D₀ Dx) z true by
            rw [show z = effZ s from rfl, pullDb_update_eq hDz]; simp [hxy₁]]
          rw [oracleY_apply]
          dsimp only
          simp only [show effZ s = z from rfl, show effU s = u from rfl,
            show effV s = false from hv, Bool.false_eq_true, ite_false, Function.update_self,
            siteUY_true_ket_apply]
          rw [Finset.sum_eq_single (some y₁)]
          · simp only [reduceCtorEq, ite_false, zero_mul, zero_add]
            rw [Finset.sum_eq_single y₁]
            · have hupd : Function.update (Function.update D₀ z (some y₁)) z (some y₁) =
                  Function.update D₀ z (some y₁) := by
                funext i; by_cases hi : i = z <;> simp [hi]
              simp [hupd, α]
            · intro y _ hy; simp [hy.symm]
            · intro h; exact absurd (Finset.mem_univ _) h
          · intro a _ ha
            simp only [reduceCtorEq, ite_false, zero_mul, zero_add]
            have hz' : ∑ y : ZMod m, (if some y₁ = some y then (1 : ℂ) else 0) * zmodChar m u y *
                (if some y = a then (1 : ℂ) else 0) = 0 :=
              Finset.sum_eq_zero fun y _ ↦ by
                by_cases hy : y₁ = y
                · subst hy; simp [Ne.symm ha]
                · simp [hy]
            rw [hz', zero_mul]
          · intro h; exact absurd (Finset.mem_univ _) h
        · have hno : ¬ IsCFN (Function.update D₀ z c) Dx := by
            cases c with
            | none => rw [isCFN_update_none_iff hDz hInj]; exact h0
            | some y =>
              rw [isCFN_update_some_iff hDz hInj]; rintro ⟨_, hE | hS1⟩
              · exact h0 hE
              · have : y₁ ∈ ({y} : Finset (ZMod m)) := by rw [← hS1]; exact hy₁_mem
                exact hc (by rw [Finset.mem_singleton.mp this])
          simp [hno, hc]
      have hLHS_eq : ∑ c : Option (ZMod m),
            ‖(oracleN (embedCF χ) - embedCF (projCF (oracleY χ))).ofLp
              (s, Function.update D₀ z c, Dx)‖ ^ 2 =
          ‖kmOp m u (α • ket (some y₁)) - (zmodChar m u y₁ * α) • ket (some y₁)‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        refine Finset.sum_congr rfl fun c _ ↦ by
          rw [PiLp.sub_apply, PiLp.sub_apply, hN_eq, hfDx_ket, hY_ket]
      have hnorm_f : ‖fDx Dx‖ ^ 2 = ‖α‖ ^ 2 := by rw [hfDx_ket, norm_smul, norm_ket, mul_one]
      rw [hLHS_eq, hnorm_f]
      calc _ ≤ (8 / (m : ℝ)) * ‖α‖ ^ 2 := norm_sq_kmOp_ket_some_sub m u y₁ α
        _ ≤ (16 * ((t : ℝ) + 1) / (m : ℝ)) * ‖α‖ ^ 2 := by
            refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
            rw [div_le_div_iff_of_pos_right hm]; linarith [Nat.cast_nonneg (α := ℝ) t]
    · have hno_c : ∀ c : Option (ZMod m), ¬ IsCFN (Function.update D₀ z c) Dx := fun c ↦ by
        cases c with
        | none => rw [isCFN_update_none_iff hDz hInj]; exact h0
        | some y =>
          rw [isCFN_update_some_iff hDz hInj]; rintro ⟨_, hE | hS1⟩
          · exact h0 hE
          · exact h1 (by rw [hS1, Finset.card_singleton])
      have hf0 : fDx Dx = 0 := by
        ext a; change (embedCF χ).ofLp (s, Function.update D₀ z a, Dx) = 0
        rw [embedCF_apply]; simp [hno_c a]
      have hLHS0 : ∑ c : Option (ZMod m),
          ‖(oracleN (embedCF χ) - embedCF (projCF (oracleY χ))).ofLp
            (s, Function.update D₀ z c, Dx)‖ ^ 2 = 0 :=
        Finset.sum_eq_zero fun c _ ↦ by
          rw [PiLp.sub_apply, hN_eq, hf0, kmOp_zero, embedCF_apply]; simp [hno_c c]
      rw [hLHS0]; positivity

/-- Helper for `effV s = true`: on any `Dx` with `outSet S Dx = {y₁}`, the slice vector `fDx Dx`
is a single ket at `some y₁`. -/
private theorem fDx_eq_ket_of_outSet_singleton {m L : ℕ} [NeZero m] {W : Type*}
    (χ : EuclideanSpace ℂ ((((ZMod m × Bool) × Fin L) × OracleMode × W) ×
      ((Fin L → Option (ZMod m)) × (Fin L → Bool))))
    (s : ((ZMod m × Bool) × Fin L) × OracleMode × W)
    (D₀ : Fin L → Option (ZMod m)) (hDz : D₀ (effZ s) = none) (hInj : InjD D₀)
    (Dx : ZMod m → Bool) (y₁ : ZMod m) (hEq : outSet (valSet D₀) Dx = {y₁}) :
    (WithLp.toLp 2 fun a ↦ (embedCF χ).ofLp (s, Function.update D₀ (effZ s) a, Dx)) =
      ((embedCF χ).ofLp (s, Function.update D₀ (effZ s) (some y₁), Dx)) • ket (some y₁) := by
  classical
  have h0 : outSet (valSet D₀) Dx ≠ ∅ := by rw [hEq]; exact Finset.singleton_ne_empty y₁
  ext a
  rw [PiLp.smul_apply, ket_apply, smul_eq_mul]
  by_cases ha : a = some y₁
  · subst ha; simp
  · simp only [ha, ite_false, mul_zero]
    rw [embedCF_apply]
    have hno : ¬ IsCFN (Function.update D₀ (effZ s) a) Dx := by
      cases a with
      | none => rw [isCFN_update_none_iff hDz hInj]; exact h0
      | some y =>
        rw [isCFN_update_some_iff hDz hInj]; rintro ⟨_, hE | hS1⟩
        · exact h0 hE
        · have : y₁ ∈ ({y} : Finset (ZMod m)) := by
            rw [← hS1, hEq]; exact Finset.mem_singleton_self y₁
          exact ha (by rw [Finset.mem_singleton.mp this])
    simp [hno]

/-- Helper for `effV s = true`: rewrite `oracleN (embedCF χ)` at `(s, update D₀ z c, Dx)` as
`stdDecomp m (gN Dx)`. -/
private theorem oracleN_embedCF_true_eq {m L : ℕ} [NeZero m] {W : Type*} [Fintype W]
    (χ : EuclideanSpace ℂ ((((ZMod m × Bool) × Fin L) × OracleMode × W) ×
      ((Fin L → Option (ZMod m)) × (Fin L → Bool))))
    (s : ((ZMod m × Bool) × Fin L) × OracleMode × W) (hv : effV s = true)
    (D₀ : Fin L → Option (ZMod m)) (Dx : ZMod m → Bool) (c : Option (ZMod m)) :
    let fDx : (ZMod m → Bool) → EuclideanSpace ℂ (Option (ZMod m)) := fun Dx' ↦
      WithLp.toLp 2 fun a ↦ (embedCF χ).ofLp (s, Function.update D₀ (effZ s) a, Dx')
    let gN : EuclideanSpace ℂ (Option (ZMod m)) := WithLp.toLp 2 fun o ↦ match o with
      | none => (stdDecomp m (fDx Dx)).ofLp none
      | some y => zmodChar m (effU s) y *
          (stdDecomp m (fDx (Function.update Dx y (!Dx y)))).ofLp (some y)
    (oracleN (embedCF χ)).ofLp (s, Function.update D₀ (effZ s) c, Dx) =
      (stdDecomp m gN).ofLp c := by
  intro fDx gN
  let z := effZ s
  have hlin : ∀ w : EuclideanSpace ℂ (Option (ZMod m)),
      (stdDecomp m w).ofLp c =
        ∑ b : Option (ZMod m), (stdDecomp m (ket b)).ofLp c * w.ofLp b := fun w ↦ by
    conv_lhs => rw [← sum_smul_ket w]
    simp only [map_sum, map_smul, ofLp_sum, ofLp_smul]
    refine Finset.sum_congr rfl fun b _ ↦ by ring
  have hinner : ∀ (Dx' : ZMod m → Bool) (b : Option (ZMod m)),
      (stdDecomp m (fDx Dx')).ofLp b =
        ∑ a : Option (ZMod m), (stdDecomp m (ket a)).ofLp b * (fDx Dx').ofLp a := fun Dx' b ↦ by
    conv_lhs => rw [← sum_smul_ket (fDx Dx')]
    simp only [map_sum, map_smul, ofLp_sum, ofLp_smul]
    refine Finset.sum_congr rfl fun a _ ↦ by ring
  rw [oracleN_apply, hlin gN]
  conv_rhs => rw [Fintype.sum_option]
  dsimp only [gN]
  simp only [show effZ s = z from rfl, show effV s = true from hv, ite_true, Function.update_self]
  simp_rw [hinner, Finset.mul_sum]
  conv_rhs => rhs; rw [Finset.sum_comm]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  have hupd : Function.update (Function.update D₀ z c) z a = Function.update D₀ z a := by
    funext i; by_cases hi : i = z <;> simp [hi]
  rw [hupd]
  congr 1
  · dsimp only [fDx]; ring
  · refine Finset.sum_congr rfl fun y _ ↦ by dsimp only [fDx]; ring

/-- Pointwise `C0` bound (`effV s = true`, `outSet S Dx = ∅`). -/
private theorem fiber_true_C0_pt {m L : ℕ} [NeZero m] {W : Type*} [Fintype W]
    {t : ℕ} {χ : EuclideanSpace ℂ ((((ZMod m × Bool) × Fin L) × OracleMode × W) ×
      ((Fin L → Option (ZMod m)) × (Fin L → Bool)))}
    (hχ : SupportedCF t χ)
    (s : ((ZMod m × Bool) × Fin L) × OracleMode × W) (hv : effV s = true)
    (D₀ : Fin L → Option (ZMod m)) (hDz : D₀ (effZ s) = none)
    (hInj : InjD D₀) (hcard : (suppDb D₀).card ≤ t)
    (Dx : ZMod m → Bool) (h0 : outSet (valSet D₀) Dx = ∅) :
    let z := effZ s
    let S := valSet D₀
    let fDx : (ZMod m → Bool) → EuclideanSpace ℂ (Option (ZMod m)) := fun Dx' ↦
      WithLp.toLp 2 fun a ↦ (embedCF χ).ofLp (s, Function.update D₀ z a, Dx')
    (∑ c : Option (ZMod m),
        ‖(oracleN (embedCF χ) - embedCF (projCF (oracleY χ))).ofLp
          (s, Function.update D₀ z c, Dx)‖ ^ 2) ≤
      3 * ((1 / (m : ℝ) ^ 2) * ∑ y ∈ Finset.univ \ S,
            ‖fDx (Function.update Dx y (!Dx y))‖ ^ 2) +
      3 * (∑ y ∈ S, (2 / (m : ℝ)) * ‖fDx (Function.update Dx y (!Dx y))‖ ^ 2) +
      3 * ((2 * (t : ℝ) / (m : ℝ)) *
            (‖fDx Dx‖ ^ 2 + ∑ y ∈ Finset.univ \ S, ‖fDx (Function.update Dx y (!Dx y))‖ ^ 2)) := by
  classical
  intro z S fDx
  have hm : (0 : ℝ) < m := Nat.cast_pos.mpr (NeZero.pos m)
  let u := effU s
  have hS_le : (S.card : ℝ) ≤ (t : ℝ) :=
    Nat.cast_le.mpr ((card_valSet_le_suppDb D₀).trans hcard)
  have hDbOf_z : pullDb D₀ Dx z = false := by simp [pullDb_apply, z, hDz]
  let gN : EuclideanSpace ℂ (Option (ZMod m)) := WithLp.toLp 2 fun o ↦ match o with
    | none => (stdDecomp m (fDx Dx)).ofLp none
    | some y => zmodChar m u y * (stdDecomp m (fDx (Function.update Dx y (!Dx y)))).ofLp (some y)
  let gY : EuclideanSpace ℂ (Option (ZMod m)) := WithLp.toLp 2 fun o ↦ match o with
    | none => (stdDecomp m (fDx Dx)).ofLp none
    | some y => if y ∈ S then 0
        else zmodChar m u y * (fDx (Function.update Dx y (!Dx y))).ofLp (some y)
  have hY_eq : ∀ c : Option (ZMod m),
      (embedCF (projCF (oracleY χ))).ofLp (s, Function.update D₀ z c, Dx) =
        if ∀ y : ZMod m, c = some y → y ∉ S then (stdDecomp m gY).ofLp c else 0 := fun c ↦ by
    rw [embedCF_apply]
    have hcfn_c : IsCFN (Function.update D₀ z c) Dx ↔ ∀ y, c = some y → y ∉ S := by
      cases c with
      | none =>
        rw [show z = effZ s from rfl, isCFN_update_none_iff hDz hInj]
        simp [S, h0]
      | some y =>
        rw [show z = effZ s from rfl, isCFN_update_some_iff hDz hInj]
        simp [S, h0]
    by_cases hc : ∀ y : ZMod m, c = some y → y ∉ S
    · have hok : IsCFN (Function.update D₀ z c) Dx := hcfn_c.mpr hc
      simp only [hok, eq_true hc, ite_true]
      rw [projCF_apply]
      simp only [isCF_pullDb hok, ite_true]
      have hpull_eq : pullDb (Function.update D₀ z c) Dx = pullDb D₀ Dx := by
        rw [show z = effZ s from rfl, pullDb_update_eq hDz]
        cases c with
        | none => rfl
        | some y =>
          have hyS : y ∉ S := hc y rfl
          have hxy : Dx y = false := by
            by_contra htrue
            have : y ∈ outSet S Dx := Finset.mem_filter.mpr
              ⟨Finset.mem_univ _, hyS, Bool.eq_true_of_not_eq_false htrue⟩
            rw [h0] at this; simp at this
          simp [hxy, show pullDb D₀ Dx (effZ s) = false from hDbOf_z]
      rw [hpull_eq, oracleY_apply]
      dsimp only
      simp only [show effZ s = z from rfl, show effU s = u from rfl, show effV s = true from hv,
        ite_true, Function.update_self, hDbOf_z, Bool.not_false, siteUY_false_eq,
        siteUY_true_ket_apply]
      have hlin : (stdDecomp m gY).ofLp c =
          (stdDecomp m (ket none)).ofLp c * (stdDecomp m (fDx Dx)).ofLp none +
          ∑ y : ZMod m, (stdDecomp m (ket (some y))).ofLp c *
            (if y ∈ S then 0 else
              zmodChar m u y * (fDx (Function.update Dx y (!Dx y))).ofLp (some y)) := by
        conv_lhs => rw [← sum_smul_ket gY, map_sum, ofLp_sum]
        simp only [map_smul, PiLp.smul_apply, smul_eq_mul, Fintype.sum_option]
        congr 1
        · dsimp only [gY]; ring
        · refine Finset.sum_congr rfl fun y _ ↦ by dsimp only [gY]; ring
      rw [hlin, Finset.sum_add_distrib]
      congr 1
      · have hinner : (stdDecomp m (fDx Dx)).ofLp none =
            ∑ a : Option (ZMod m), (stdDecomp m (ket a)).ofLp none * (fDx Dx).ofLp a := by
          conv_lhs => rw [← sum_smul_ket (fDx Dx)]
          simp only [map_sum, map_smul, ofLp_sum, ofLp_smul]
          refine Finset.sum_congr rfl fun a _ ↦ by ring
        rw [hinner, Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        have hupd : Function.update (Function.update D₀ z c) z a = Function.update D₀ z a := by
          funext i; by_cases hi : i = z <;> simp [hi]
        rw [hupd]
        have hfa : (fDx Dx).ofLp a = χ.ofLp (s, Function.update D₀ z a, pullDb D₀ Dx) :=
          embedCF_eq_chi_of_outSet_empty hχ s hDz hInj h0 a
        rw [hfa]; ring
      · rw [Fintype.sum_option]
        have hnone0 : (∑ y : ZMod m, (stdDecomp m (ket (some y))).ofLp c * zmodChar m u y *
            (if some y = (none : Option (ZMod m)) then (1 : ℂ) else 0)) = 0 :=
          Finset.sum_eq_zero fun _ _ ↦ by simp
        rw [hnone0, zero_mul, zero_add]
        refine Finset.sum_congr rfl fun y _ ↦ ?_
        have hupd : Function.update (Function.update D₀ z c) z (some y) =
            Function.update D₀ z (some y) := by funext i; by_cases hi : i = z <;> simp [hi]
        rw [hupd, Finset.sum_eq_single y]
        · simp only [ite_true, mul_one]
          by_cases hyS : y ∈ S
          · simp only [hyS, ite_true, mul_zero]
            have hzero : χ.ofLp (s, Function.update D₀ z (some y),
                Function.update (pullDb D₀ Dx) z true) = 0 := by
              by_contra hne
              exact ((injD_update_iff hDz hInj (some y)).mp
                (hχ s (Function.update D₀ z (some y)) _ hne).1.2) y rfl hyS
            rw [hzero, mul_zero]
          · simp only [hyS, ite_false]
            have hfy : (fDx (Function.update Dx y (!Dx y))).ofLp (some y) =
                χ.ofLp (s, Function.update D₀ z (some y),
                  Function.update (pullDb D₀ Dx) z true) := by
              change (embedCF χ).ofLp (s, Function.update D₀ z (some y),
                Function.update Dx y (!Dx y)) = _
              rw [embedCF_apply]
              have hout1 := outSet_upd_C0 S h0 hyS
              have hok' : IsCFN (Function.update D₀ z (some y)) (Function.update Dx y (!Dx y)) :=
                (isCFN_update_some_iff hDz hInj _ y).mpr ⟨hyS, Or.inr hout1⟩
              have hxy : Dx y = false := by
                by_contra htrue
                have : y ∈ outSet S Dx := Finset.mem_filter.mpr
                  ⟨Finset.mem_univ _, hyS, Bool.eq_true_of_not_eq_false htrue⟩
                rw [h0] at this; simp at this
              have hDb_eq : pullDb D₀ (Function.update Dx y (!Dx y)) = pullDb D₀ Dx := by
                funext i; rw [pullDb_apply, pullDb_apply]
                cases hDi : D₀ i with
                | none => rfl
                | some y' =>
                  have hne : y' ≠ y := fun heq ↦ hyS (Finset.mem_filter.mpr
                    ⟨Finset.mem_univ _, ⟨i, heq ▸ hDi⟩⟩)
                  simp [Function.update_of_ne hne]
              simp only [hok', ite_true]
              rw [show z = effZ s from rfl, pullDb_update_eq hDz, hDb_eq]
              simp [hxy]
            rw [hfy]; ring
        · intro y' _ hy'; simp [hy']
        · intro h; exact absurd (Finset.mem_univ _) h
    · have hno : ¬ IsCFN (Function.update D₀ z c) Dx := fun h ↦ hc (hcfn_c.mp h)
      simp [hno, hc]
  let d1 : EuclideanSpace ℂ (Option (ZMod m)) := WithLp.toLp 2 fun o ↦ match o with
    | none => 0
    | some y => if y ∈ S then 0 else gN.ofLp (some y) - gY.ofLp (some y)
  let d2 : EuclideanSpace ℂ (Option (ZMod m)) := WithLp.toLp 2 fun o ↦ match o with
    | none => 0
    | some y => if y ∈ S then gN.ofLp (some y) else 0
  let d3 : EuclideanSpace ℂ (Option (ZMod m)) := WithLp.toLp 2 fun c ↦ match c with
    | none => 0
    | some y => if y ∈ S then (stdDecomp m gY).ofLp (some y) else 0
  have hdiff_eq : ∀ c : Option (ZMod m),
      (oracleN (embedCF χ) - embedCF (projCF (oracleY χ))).ofLp
        (s, Function.update D₀ z c, Dx) =
      (stdDecomp m d1).ofLp c + (stdDecomp m d2).ofLp c + d3.ofLp c := fun c ↦ by
    have hg : gN - gY = d1 + d2 := by
      ext o; cases o with
      | none => simp [d1, d2, gN, gY]
      | some y =>
        simp only [PiLp.sub_apply, PiLp.add_apply, d1, d2]
        by_cases hy : y ∈ S <;> simp [hy, gY]
    have hlin_sub : (stdDecomp m gN).ofLp c - (stdDecomp m gY).ofLp c =
        (stdDecomp m d1).ofLp c + (stdDecomp m d2).ofLp c := by
      rw [← PiLp.sub_apply, ← map_sub, hg, map_add, PiLp.add_apply]
    rw [PiLp.sub_apply, oracleN_embedCF_true_eq χ s hv D₀ Dx c, hY_eq]
    cases c with
    | none =>
      have h1 : ∀ y : ZMod m, (none : Option (ZMod m)) = some y → y ∉ S := by simp
      dsimp only [d3]; simp only [eq_true h1, ite_true, add_zero]; exact hlin_sub
    | some y =>
      by_cases hy : y ∈ S
      · have h1 : ¬ (∀ y' : ZMod m, some y = some y' → y' ∉ S) := fun h ↦ h y rfl hy
        dsimp only [d3]; simp only [eq_false h1, ite_false, sub_zero, hy, ite_true]
        linear_combination hlin_sub
      · have h1 : ∀ y' : ZMod m, some y = some y' → y' ∉ S := fun y' h ↦ by cases h; exact hy
        dsimp only [d3]; simp only [eq_true h1, ite_true, hy, ite_false, add_zero]; exact hlin_sub
  have hd1 : ‖d1‖ ^ 2 ≤ (1 / (m : ℝ) ^ 2) * ∑ y ∈ Finset.univ \ S,
      ‖fDx (Function.update Dx y (!Dx y))‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fintype.sum_option]
    simp only [d1, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_add,
      Finset.mul_sum]
    have hflt : Finset.univ.filter (fun y : ZMod m ↦ y ∉ S) = Finset.univ \ S := by ext y; simp
    calc ∑ y : ZMod m, ‖if y ∈ S then (0 : ℂ) else gN.ofLp (some y) - gY.ofLp (some y)‖ ^ 2
        = ∑ y ∈ Finset.univ \ S, ‖gN.ofLp (some y) - gY.ofLp (some y)‖ ^ 2 := by
          rw [← hflt, Finset.sum_filter]
          refine Finset.sum_congr rfl fun y _ ↦ by by_cases hy : y ∈ S <;> simp [hy]
      _ ≤ ∑ y ∈ Finset.univ \ S, (1 / (m : ℝ) ^ 2) * ‖fDx (Function.update Dx y (!Dx y))‖ ^ 2 := by
          refine Finset.sum_le_sum fun y hy ↦ ?_
          have hyS : y ∉ S := (Finset.mem_sdiff.mp hy).2
          have hket := fDx_eq_ket_of_outSet_singleton χ s D₀ hDz hInj
            (Function.update Dx y (!Dx y)) y (outSet_upd_C0 S h0 hyS)
          have hsub : gN.ofLp (some y) - gY.ofLp (some y) =
              zmodChar m u y * (fDx (Function.update Dx y (!Dx y))).ofLp (some y) *
                (-((1 / (m : ℝ) : ℝ) : ℂ)) := by
            simp only [gN, gY, hyS, ite_false]
            change zmodChar m u y * (stdDecomp m (fDx (Function.update Dx y (!Dx y)))).ofLp (some y)
              - zmodChar m u y * (fDx (Function.update Dx y (!Dx y))).ofLp (some y) = _
            have hsd : (stdDecomp m (fDx (Function.update Dx y (!Dx y)))).ofLp (some y) =
                (fDx (Function.update Dx y (!Dx y))).ofLp (some y) *
                  (1 - ((1 / (m : ℝ) : ℝ) : ℂ)) := by
              conv_lhs => rw [show fDx (Function.update Dx y (!Dx y)) =
                (fDx (Function.update Dx y (!Dx y))).ofLp (some y) • ket (some y) from hket]
              rw [map_smul, PiLp.smul_apply, smul_eq_mul, stdDecomp_ket_some_some_self]
            rw [hsd]; ring
          rw [hsub, norm_mul, norm_mul, zmodChar_norm, one_mul, norm_neg, Complex.norm_real,
            Real.norm_eq_abs, mul_pow, sq_abs, div_pow, one_pow, mul_comm]
          have hnorm1 : ‖fDx (Function.update Dx y (!Dx y))‖ =
              ‖(fDx (Function.update Dx y (!Dx y))).ofLp (some y)‖ := by
            conv_lhs => rw [show fDx (Function.update Dx y (!Dx y)) =
              (fDx (Function.update Dx y (!Dx y))).ofLp (some y) • ket (some y) from hket,
              norm_smul, norm_ket, mul_one]
          rw [hnorm1]
  have hd2 : ‖d2‖ ^ 2 ≤ ∑ y ∈ S, (2 / (m : ℝ)) * ‖fDx (Function.update Dx y (!Dx y))‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fintype.sum_option]
    simp only [d2, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_add]
    calc ∑ y : ZMod m, ‖if y ∈ S then gN.ofLp (some y) else 0‖ ^ 2
        = ∑ y ∈ S, ‖gN.ofLp (some y)‖ ^ 2 := by
          have hS_flt : Finset.univ.filter (· ∈ S) = S := by ext y; simp
          rw [← hS_flt, Finset.sum_filter]
          refine Finset.sum_congr rfl fun y _ ↦ by by_cases hy : y ∈ S <;> simp [hy]
      _ ≤ ∑ y ∈ S, (2 / (m : ℝ)) * ‖fDx (Function.update Dx y (!Dx y))‖ ^ 2 := by
          refine Finset.sum_le_sum fun y hy ↦ ?_
          change ‖zmodChar m u y * (stdDecomp m (fDx (Function.update Dx y (!Dx y)))).ofLp
            (some y)‖ ^ 2 ≤ _
          rw [norm_mul, zmodChar_norm, one_mul]
          refine norm_sq_stdDecomp_some_of_zero m _ ?_
          change (embedCF χ).ofLp (s, Function.update D₀ z (some y), _) = 0
          rw [embedCF_apply]
          have hno : ¬ IsCFN (Function.update D₀ z (some y)) (Function.update Dx y (!Dx y)) :=
            fun h ↦ ((isCFN_update_some_iff hDz hInj _ y).mp h).1 hy
          simp [hno]
  have hd3 : ‖d3‖ ^ 2 ≤ (2 * (t : ℝ) / (m : ℝ)) *
      (‖fDx Dx‖ ^ 2 + ∑ y ∈ Finset.univ \ S, ‖fDx (Function.update Dx y (!Dx y))‖ ^ 2) := by
    rw [EuclideanSpace.norm_sq_eq, Fintype.sum_option]
    simp only [d3, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_add]
    have hgY_norm : ‖gY‖ ^ 2 ≤ ‖fDx Dx‖ ^ 2 +
        ∑ y ∈ Finset.univ \ S, ‖fDx (Function.update Dx y (!Dx y))‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fintype.sum_option]
      have h1 : ‖gY.ofLp none‖ ^ 2 ≤ ‖fDx Dx‖ ^ 2 := by
        change ‖(stdDecomp m (fDx Dx)).ofLp none‖ ^ 2 ≤ _
        calc _ ≤ ‖stdDecomp m (fDx Dx)‖ ^ 2 := by
              rw [EuclideanSpace.norm_sq_eq, Fintype.sum_option]
              linarith [Finset.sum_nonneg (s := Finset.univ) fun y _ ↦
                sq_nonneg ‖(stdDecomp m (fDx Dx)).ofLp (some y)‖]
          _ = ‖fDx Dx‖ ^ 2 := by rw [(stdDecomp m).norm_map]
      have h2 : ∑ y : ZMod m, ‖gY.ofLp (some y)‖ ^ 2 ≤
          ∑ y ∈ Finset.univ \ S, ‖fDx (Function.update Dx y (!Dx y))‖ ^ 2 := by
        have hflt : Finset.univ.filter (fun y : ZMod m ↦ y ∉ S) = Finset.univ \ S := by ext y; simp
        rw [← hflt, Finset.sum_filter]
        refine Finset.sum_le_sum fun y _ ↦ ?_
        dsimp [gY]
        by_cases hy : y ∈ S
        · simp [hy]
        · simp only [hy, ite_false, not_false_eq_true, ite_true, norm_mul, zmodChar_norm, one_mul]
          have hket := fDx_eq_ket_of_outSet_singleton χ s D₀ hDz hInj
            (Function.update Dx y (!Dx y)) y (outSet_upd_C0 S h0 hy)
          conv_rhs => rw [show fDx (Function.update Dx y (!Dx y)) =
            (fDx (Function.update Dx y (!Dx y))).ofLp (some y) • ket (some y) from hket,
            norm_smul, norm_ket, mul_one]
      linarith
    calc ∑ y : ZMod m, ‖if y ∈ S then (stdDecomp m gY).ofLp (some y) else 0‖ ^ 2
        = ∑ y ∈ S, ‖(stdDecomp m gY).ofLp (some y)‖ ^ 2 := by
          have hS_flt : Finset.univ.filter (· ∈ S) = S := by ext y; simp
          rw [← hS_flt, Finset.sum_filter]
          refine Finset.sum_congr rfl fun y _ ↦ by by_cases hy : y ∈ S <;> simp [hy]
      _ ≤ ∑ _y ∈ S, (2 / (m : ℝ)) * ‖gY‖ ^ 2 :=
          Finset.sum_le_sum fun y hy ↦ norm_sq_stdDecomp_some_of_zero m gY (by simp [gY, hy])
      _ = (S.card : ℝ) * ((2 / (m : ℝ)) * ‖gY‖ ^ 2) := by simp
      _ ≤ (t : ℝ) * ((2 / (m : ℝ)) * (‖fDx Dx‖ ^ 2 + ∑ y ∈ Finset.univ \ S,
            ‖fDx (Function.update Dx y (!Dx y))‖ ^ 2)) := by
          have h1 := mul_le_mul_of_nonneg_left hgY_norm (by positivity : (0 : ℝ) ≤ 2 / (m : ℝ))
          exact (mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)).trans
            (mul_le_mul_of_nonneg_right hS_le (by positivity))
      _ = _ := by ring
  calc ∑ c : Option (ZMod m),
        ‖(oracleN (embedCF χ) - embedCF (projCF (oracleY χ))).ofLp
          (s, Function.update D₀ z c, Dx)‖ ^ 2
      = ∑ c : Option (ZMod m),
          ‖(stdDecomp m d1).ofLp c + (stdDecomp m d2).ofLp c + d3.ofLp c‖ ^ 2 :=
        Finset.sum_congr rfl fun c _ ↦ by rw [hdiff_eq c]
    _ ≤ ∑ c : Option (ZMod m),
          3 * (‖(stdDecomp m d1).ofLp c‖ ^ 2 + ‖(stdDecomp m d2).ofLp c‖ ^ 2 + ‖d3.ofLp c‖ ^ 2) :=
        Finset.sum_le_sum fun c _ ↦ norm_add3_sq_le_three _ _ _
    _ = 3 * (‖stdDecomp m d1‖ ^ 2 + ‖stdDecomp m d2‖ ^ 2 + ‖d3‖ ^ 2) := by
        rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib,
          EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    _ = 3 * (‖d1‖ ^ 2 + ‖d2‖ ^ 2 + ‖d3‖ ^ 2) := by
        rw [(stdDecomp m).norm_map, (stdDecomp m).norm_map]
    _ ≤ _ := by linarith

/-- Pointwise `C1` bound (`effV s = true`, `outSet S Dx = {y₁}`). -/
private theorem fiber_true_C1_pt {m L : ℕ} [NeZero m] {W : Type*} [Fintype W]
    {t : ℕ} {χ : EuclideanSpace ℂ ((((ZMod m × Bool) × Fin L) × OracleMode × W) ×
      ((Fin L → Option (ZMod m)) × (Fin L → Bool)))}
    (hχ : SupportedCF t χ)
    (s : ((ZMod m × Bool) × Fin L) × OracleMode × W) (hv : effV s = true)
    (D₀ : Fin L → Option (ZMod m)) (hDz : D₀ (effZ s) = none) (hInj : InjD D₀)
    (Dx : ZMod m → Bool) (y₁ : ZMod m) (hy₁_eq : outSet (valSet D₀) Dx = {y₁}) :
    let z := effZ s
    let S := valSet D₀
    let fDx : (ZMod m → Bool) → EuclideanSpace ℂ (Option (ZMod m)) := fun Dx' ↦
      WithLp.toLp 2 fun a ↦ (embedCF χ).ofLp (s, Function.update D₀ z a, Dx')
    (∑ c : Option (ZMod m),
        ‖(oracleN (embedCF χ) - embedCF (projCF (oracleY χ))).ofLp
          (s, Function.update D₀ z c, Dx)‖ ^ 2) ≤
      3 * ((1 / (m : ℝ)) * ‖fDx Dx‖ ^ 2) +
      3 * ((2 / (m : ℝ)) *
            ‖(stdDecomp m (fDx (Function.update Dx y₁ (!Dx y₁)))).ofLp (some y₁)‖ ^ 2) +
      3 * (∑ y ∈ S, (1 / (m : ℝ) ^ 2) * ‖fDx (Function.update Dx y (!Dx y))‖ ^ 2) := by
  classical
  intro z S fDx
  have hm : (0 : ℝ) < m := Nat.cast_pos.mpr (NeZero.pos m)
  let u := effU s
  have hy₁_mem : y₁ ∈ outSet S Dx := by rw [hy₁_eq]; exact Finset.mem_singleton_self y₁
  have hy₁S : y₁ ∉ S := (Finset.mem_filter.mp hy₁_mem).2.1
  have hxy₁ : Dx y₁ = true := (Finset.mem_filter.mp hy₁_mem).2.2
  have h0 : outSet S Dx ≠ ∅ := by rw [hy₁_eq]; exact Finset.singleton_ne_empty y₁
  have hDbOf_z : pullDb D₀ Dx z = false := by simp [pullDb_apply, z, hDz]
  have hket := fDx_eq_ket_of_outSet_singleton χ s D₀ hDz hInj Dx y₁ hy₁_eq
  let Dx₀ := Function.update Dx y₁ (!Dx y₁)
  have hDx₀_0 : outSet S Dx₀ = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro y' hy'
    by_cases hy'1 : y' = y₁
    · subst hy'1; simp [mem_outSet_iff, Dx₀, hxy₁] at hy'
    · have : y' ∈ outSet S Dx := Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (Finset.mem_filter.mp hy').2.1, by
          have h2 := (Finset.mem_filter.mp hy').2.2
          simpa [Dx₀, Function.update_of_ne hy'1] using h2⟩
      rw [hy₁_eq, Finset.mem_singleton] at this; exact hy'1 this
  let gN : EuclideanSpace ℂ (Option (ZMod m)) := WithLp.toLp 2 fun o ↦ match o with
    | none => (stdDecomp m (fDx Dx)).ofLp none
    | some y => zmodChar m u y * (stdDecomp m (fDx (Function.update Dx y (!Dx y)))).ofLp (some y)
  let lam1 : ℂ := zmodChar m u y₁ * (stdDecomp m (fDx Dx₀)).ofLp (some y₁)
  have hY_eq : ∀ c : Option (ZMod m),
      (embedCF (projCF (oracleY χ))).ofLp (s, Function.update D₀ z c, Dx) =
        (lam1 • ket (some y₁)).ofLp c := fun c ↦ by
    rw [embedCF_apply, PiLp.smul_apply, ket_apply, smul_eq_mul]
    by_cases hc : c = some y₁
    · subst hc
      have hok : IsCFN (Function.update D₀ z (some y₁)) Dx :=
        (isCFN_update_some_iff hDz hInj Dx y₁).mpr ⟨hy₁S, Or.inr hy₁_eq⟩
      simp only [hok, ite_true, mul_one]
      rw [projCF_apply]
      simp only [isCF_pullDb hok, ite_true]
      rw [show pullDb (Function.update D₀ z (some y₁)) Dx =
          Function.update (pullDb D₀ Dx) z true by
        rw [show z = effZ s from rfl, pullDb_update_eq hDz]; simp [hxy₁]]
      rw [oracleY_apply]
      dsimp only
      have hflip : Function.update (Function.update (pullDb D₀ Dx) z true) z false =
          pullDb D₀ Dx := by
        funext i; by_cases hi : i = z
        · subst hi; simp [hDbOf_z]
        · simp [Function.update_of_ne hi]
      simp only [show effZ s = z from rfl, show effU s = u from rfl, show effV s = true from hv,
        ite_true, Function.update_self, Bool.not_true, hflip, hDbOf_z, siteUY_true_ket_apply,
        siteUY_false_eq]
      have hDb_eq : pullDb D₀ Dx₀ = pullDb D₀ Dx := by
        funext i; rw [pullDb_apply, pullDb_apply]
        cases hDi : D₀ i with
        | none => rfl
        | some y' =>
          have hne : y' ≠ y₁ := fun heq ↦ hy₁S (Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, ⟨i, heq ▸ hDi⟩⟩)
          simp [Dx₀, Function.update_of_ne hne]
      have hinner : (stdDecomp m (fDx Dx₀)).ofLp (some y₁) =
          ∑ a : Option (ZMod m), (stdDecomp m (ket a)).ofLp (some y₁) * (fDx Dx₀).ofLp a := by
        conv_lhs => rw [← sum_smul_ket (fDx Dx₀)]
        simp only [map_sum, map_smul, ofLp_sum, ofLp_smul]
        refine Finset.sum_congr rfl fun a _ ↦ by ring
      rw [show lam1 = zmodChar m u y₁ * (stdDecomp m (fDx Dx₀)).ofLp (some y₁) from rfl,
        hinner, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      have hupd : Function.update (Function.update D₀ z (some y₁)) z a =
          Function.update D₀ z a := by funext i; by_cases hi : i = z <;> simp [hi]
      rw [hupd]
      simp only [reduceCtorEq, ite_false, zero_mul, zero_add]
      rw [Finset.sum_eq_single y₁]
      · simp only [ite_true, one_mul]
        have hfa : (fDx Dx₀).ofLp a = χ.ofLp (s, Function.update D₀ z a, pullDb D₀ Dx) := by
          rw [← hDb_eq]
          exact embedCF_eq_chi_of_outSet_empty hχ s hDz hInj hDx₀_0 a
        rw [hfa]; ring
      · intro y _ hy; simp [hy.symm]
      · intro h; exact absurd (Finset.mem_univ _) h
    · have hno : ¬ IsCFN (Function.update D₀ z c) Dx := by
        cases c with
        | none => rw [isCFN_update_none_iff hDz hInj]; exact h0
        | some y =>
          rw [isCFN_update_some_iff hDz hInj]; rintro ⟨_, hE | hS1⟩
          · exact h0 hE
          · have : y₁ ∈ ({y} : Finset (ZMod m)) := by rw [← hS1]; exact hy₁_mem
            exact hc (by rw [Finset.mem_singleton.mp this])
      simp [hno, hc]
  let g1 : EuclideanSpace ℂ (Option (ZMod m)) := ((stdDecomp m (fDx Dx)).ofLp none) • ket none
  let g3 : EuclideanSpace ℂ (Option (ZMod m)) := WithLp.toLp 2 fun o ↦ match o with
    | none => 0
    | some y => if y ∈ S then gN.ofLp (some y) else 0
  have hgN_eq : gN = g1 + lam1 • ket (some y₁) + g3 := by
    ext o; cases o with
    | none => simp [gN, g1, g3, ket_apply]
    | some y =>
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, g1, g3, ket_apply,
        reduceCtorEq, ite_false, mul_zero, zero_add]
      by_cases hy : y = y₁
      · subst hy; simp [gN, lam1, Dx₀, hy₁S]
      · simp only [Option.some.injEq, hy, ite_false, mul_zero, zero_add]
        by_cases hyS : y ∈ S
        · simp [hyS]
        · simp only [hyS, ite_false]
          have hcard2 : (outSet S (Function.update Dx y (!Dx y))).card = 2 := by
            have hxy : Dx y = false := by
              by_contra ht
              have : y ∈ outSet S Dx := Finset.mem_filter.mpr
                ⟨Finset.mem_univ _, hyS, Bool.eq_true_of_not_eq_false ht⟩
              rw [hy₁_eq, Finset.mem_singleton] at this; exact hy this
            have hpair : outSet S (Function.update Dx y (!Dx y)) = {y, y₁} := by
              ext y'; simp only [mem_outSet_iff, Finset.mem_insert, Finset.mem_singleton]
              by_cases hy' : y' = y
              · subst hy'; simp [hyS, hxy]
              · rw [Function.update_of_ne hy']
                constructor
                · intro h'
                  have : y' ∈ outSet S Dx := Finset.mem_filter.mpr ⟨Finset.mem_univ _, h'⟩
                  rw [hy₁_eq, Finset.mem_singleton] at this; exact Or.inr this
                · rintro (rfl | rfl)
                  · exact absurd rfl hy'
                  · exact ⟨hy₁S, hxy₁⟩
            rw [hpair, Finset.card_pair hy]
          have hf_y0 : fDx (Function.update Dx y (!Dx y)) = 0 := by
            ext a; change (embedCF χ).ofLp (s, Function.update D₀ z a, _) = 0
            rw [embedCF_apply]
            have hno : ¬ IsCFN (Function.update D₀ z a) (Function.update Dx y (!Dx y)) := by
              cases a with
              | none =>
                rw [isCFN_update_none_iff hDz hInj]; intro hE; rw [hE] at hcard2; simp at hcard2
              | some y' =>
                rw [isCFN_update_some_iff hDz hInj]; rintro ⟨_, hE | hS1⟩
                · rw [hE] at hcard2; simp at hcard2
                · rw [hS1, Finset.card_singleton] at hcard2; omega
            simp [hno]
          change zmodChar m u y * (stdDecomp m (fDx _)).ofLp (some y) = 0
          rw [hf_y0, map_zero]; simp
  have hg1_norm : ‖g1‖ ^ 2 = (1 / (m : ℝ)) * ‖fDx Dx‖ ^ 2 := by
    rw [norm_smul, norm_ket, mul_one]
    have hval : (stdDecomp m (fDx Dx)).ofLp none =
        ((1 / Real.sqrt (m : ℝ) : ℝ) : ℂ) * (fDx Dx).ofLp (some y₁) := by
      rw [show fDx Dx = (fDx Dx).ofLp (some y₁) • ket (some y₁) from hket, map_smul,
        PiLp.smul_apply, smul_eq_mul, stdDecomp_apply_none, Finset.sum_eq_single y₁]
      · simp [ket_apply]; ring
      · intro y _ hy; simp [ket_apply, hy]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hval, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs, div_pow, one_pow,
      Real.sq_sqrt hm.le]
    have hn1 : ‖fDx Dx‖ = ‖(fDx Dx).ofLp (some y₁)‖ := by
      conv_lhs => rw [show fDx Dx = (fDx Dx).ofLp (some y₁) • ket (some y₁) from hket,
        norm_smul, norm_ket, mul_one]
    rw [hn1]
  have hlam_norm : ‖lam1 • (stdDecomp m (ket (some y₁)) - ket (some y₁))‖ ^ 2 =
      (2 / (m : ℝ)) * ‖(stdDecomp m (fDx Dx₀)).ofLp (some y₁)‖ ^ 2 := by
    rw [norm_smul, mul_pow, norm_sq_stdDecomp_ket_some_sub, norm_mul, zmodChar_norm, one_mul,
      mul_comm]
  have hg3_norm : ‖g3‖ ^ 2 ≤ ∑ y ∈ S, (1 / (m : ℝ) ^ 2) *
      ‖fDx (Function.update Dx y (!Dx y))‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fintype.sum_option]
    simp only [g3, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_add]
    calc ∑ y : ZMod m, ‖if y ∈ S then gN.ofLp (some y) else 0‖ ^ 2
        = ∑ y ∈ S, ‖gN.ofLp (some y)‖ ^ 2 := by
          have hS_flt : Finset.univ.filter (· ∈ S) = S := by ext y; simp
          rw [← hS_flt, Finset.sum_filter]
          refine Finset.sum_congr rfl fun y _ ↦ by by_cases hy : y ∈ S <;> simp [hy]
      _ ≤ ∑ y ∈ S, (1 / (m : ℝ) ^ 2) * ‖fDx (Function.update Dx y (!Dx y))‖ ^ 2 := by
          refine Finset.sum_le_sum fun y hy ↦ ?_
          have hout_y : outSet S (Function.update Dx y (!Dx y)) = {y₁} :=
            (outSet_upd_S S Dx hy).trans hy₁_eq
          have hket_y := fDx_eq_ket_of_outSet_singleton χ s D₀ hDz hInj
            (Function.update Dx y (!Dx y)) y₁ hout_y
          have hy_ne : y₁ ≠ y := fun heq ↦ hy₁S (heq.symm ▸ hy)
          have hnorm_y : ‖fDx (Function.update Dx y (!Dx y))‖ =
              ‖(fDx (Function.update Dx y (!Dx y))).ofLp (some y₁)‖ := by
            conv_lhs => rw [show fDx (Function.update Dx y (!Dx y)) =
              (fDx (Function.update Dx y (!Dx y))).ofLp (some y₁) • ket (some y₁) from hket_y,
              norm_smul, norm_ket, mul_one]
          change ‖zmodChar m u y * (stdDecomp m (fDx (Function.update Dx y (!Dx y)))).ofLp
            (some y)‖ ^ 2 ≤ _
          rw [norm_mul, zmodChar_norm, one_mul, hnorm_y]
          conv_lhs => rw [show fDx (Function.update Dx y (!Dx y)) =
            (fDx (Function.update Dx y (!Dx y))).ofLp (some y₁) • ket (some y₁) from hket_y]
          rw [map_smul, PiLp.smul_apply, smul_eq_mul, norm_mul, mul_pow,
            stdDecomp_ket_some_some_ne m hy_ne, norm_neg, Complex.norm_real,
            Real.norm_eq_abs, sq_abs, div_pow, one_pow, mul_comm]
  have hvec_eq : ∀ c : Option (ZMod m),
      (oracleN (embedCF χ) - embedCF (projCF (oracleY χ))).ofLp (s, Function.update D₀ z c, Dx) =
      (stdDecomp m g1).ofLp c +
        (lam1 • (stdDecomp m (ket (some y₁)) - ket (some y₁))).ofLp c +
        (stdDecomp m g3).ofLp c := fun c ↦ by
    rw [PiLp.sub_apply, oracleN_embedCF_true_eq χ s hv D₀ Dx c, hY_eq]
    change (stdDecomp m gN).ofLp c - _ = _
    rw [hgN_eq]
    simp only [map_add, map_smul, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
    ring
  calc ∑ c : Option (ZMod m),
        ‖(oracleN (embedCF χ) - embedCF (projCF (oracleY χ))).ofLp
          (s, Function.update D₀ z c, Dx)‖ ^ 2
      = ∑ c : Option (ZMod m), ‖(stdDecomp m g1).ofLp c +
          (lam1 • (stdDecomp m (ket (some y₁)) - ket (some y₁))).ofLp c +
          (stdDecomp m g3).ofLp c‖ ^ 2 :=
        Finset.sum_congr rfl fun c _ ↦ by rw [hvec_eq c]
    _ ≤ ∑ c : Option (ZMod m), 3 * (‖(stdDecomp m g1).ofLp c‖ ^ 2 +
          ‖(lam1 • (stdDecomp m (ket (some y₁)) - ket (some y₁))).ofLp c‖ ^ 2 +
          ‖(stdDecomp m g3).ofLp c‖ ^ 2) :=
        Finset.sum_le_sum fun c _ ↦ norm_add3_sq_le_three _ _ _
    _ = 3 * (‖g1‖ ^ 2 + ‖lam1 • (stdDecomp m (ket (some y₁)) - ket (some y₁))‖ ^ 2 + ‖g3‖ ^ 2) := by
        rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib,
          ← EuclideanSpace.norm_sq_eq, ← EuclideanSpace.norm_sq_eq, ← EuclideanSpace.norm_sq_eq,
          (stdDecomp m).norm_map, (stdDecomp m).norm_map]
    _ ≤ _ := by rw [hg1_norm, hlam_norm]; linarith

/-- Fiber coupling bound for `effV s = true` on a collision-free base `D₀` (`D₀ z = none`). -/
private theorem fiber_coupling_true {m L : ℕ} [NeZero m] {W : Type*} [Fintype W]
    {t : ℕ} {χ : EuclideanSpace ℂ ((((ZMod m × Bool) × Fin L) × OracleMode × W) ×
      ((Fin L → Option (ZMod m)) × (Fin L → Bool)))}
    (hχ : SupportedCF t χ)
    (s : ((ZMod m × Bool) × Fin L) × OracleMode × W) (hv : effV s = true)
    (D₀ : Fin L → Option (ZMod m)) (hDz : D₀ (effZ s) = none)
    (hInj : InjD D₀) (hcard : (suppDb D₀).card ≤ t) :
    ∑ Dx : ZMod m → Bool, ∑ c : Option (ZMod m),
        ‖(oracleN (embedCF χ) - embedCF (projCF (oracleY χ))).ofLp
          (s, Function.update D₀ (effZ s) c, Dx)‖ ^ 2 ≤
      (16 * ((t : ℝ) + 1) / (m : ℝ)) *
        ∑ Dx : ZMod m → Bool, ∑ c : Option (ZMod m),
          ‖(embedCF χ).ofLp (s, Function.update D₀ (effZ s) c, Dx)‖ ^ 2 := by
  classical
  have hm : (0 : ℝ) < m := Nat.cast_pos.mpr (NeZero.pos m)
  let z := effZ s
  let u := effU s
  let S := valSet D₀
  have hS_le : (S.card : ℝ) ≤ (t : ℝ) :=
    Nat.cast_le.mpr ((card_valSet_le_suppDb D₀).trans hcard)
  let fDx (Dx : ZMod m → Bool) : EuclideanSpace ℂ (Option (ZMod m)) :=
    WithLp.toLp 2 fun a ↦ (embedCF χ).ofLp (s, Function.update D₀ z a, Dx)
  let E (Dx : ZMod m → Bool) : ℝ :=
    ∑ c : Option (ZMod m),
      ‖(oracleN (embedCF χ) - embedCF (projCF (oracleY χ))).ofLp
        (s, Function.update D₀ z c, Dx)‖ ^ 2
  let C0 := Finset.univ.filter fun Dx : ZMod m → Bool ↦ (outSet S Dx).card = 0
  let C1 := Finset.univ.filter fun Dx : ZMod m → Bool ↦ (outSet S Dx).card = 1
  let C2 := Finset.univ.filter fun Dx : ZMod m → Bool ↦ (outSet S Dx).card = 2
  let C3 := Finset.univ.filter fun Dx : ZMod m → Bool ↦ 3 ≤ (outSet S Dx).card
  have hpart : ∀ F : (ZMod m → Bool) → ℝ,
      ∑ Dx : ZMod m → Bool, F Dx =
        (∑ Dx ∈ C0, F Dx) + (∑ Dx ∈ C1, F Dx) + (∑ Dx ∈ C2, F Dx) + (∑ Dx ∈ C3, F Dx) := fun F ↦ by
    have h1 : ∀ Dx : ZMod m → Bool,
        F Dx = (if Dx ∈ C0 then F Dx else 0) + (if Dx ∈ C1 then F Dx else 0) +
          (if Dx ∈ C2 then F Dx else 0) + (if Dx ∈ C3 then F Dx else 0) := fun Dx ↦ by
      simp only [C0, C1, C2, C3, Finset.mem_filter, Finset.mem_univ, true_and]
      rcases Nat.lt_or_ge (outSet S Dx).card 3 with hlt | hge
      · interval_cases (outSet S Dx).card <;> simp
      · have h0 : (outSet S Dx).card ≠ 0 := by omega
        have h1' : (outSet S Dx).card ≠ 1 := by omega
        have h2' : (outSet S Dx).card ≠ 2 := by omega
        simp [h0, h1', h2', hge]
    calc ∑ Dx : ZMod m → Bool, F Dx
        = ∑ Dx : ZMod m → Bool, ((if Dx ∈ C0 then F Dx else 0) + (if Dx ∈ C1 then F Dx else 0) +
            (if Dx ∈ C2 then F Dx else 0) + (if Dx ∈ C3 then F Dx else 0)) :=
          Finset.sum_congr rfl fun Dx _ ↦ h1 Dx
      _ = _ := by
          simp only [Finset.sum_add_distrib, ← Finset.sum_filter]
          have hC0 : Finset.univ.filter (· ∈ C0) = C0 := by ext Dx; simp
          have hC1 : Finset.univ.filter (· ∈ C1) = C1 := by ext Dx; simp
          have hC2 : Finset.univ.filter (· ∈ C2) = C2 := by ext Dx; simp
          have hC3 : Finset.univ.filter (· ∈ C3) = C3 := by ext Dx; simp
          rw [hC0, hC1, hC2, hC3]
  let M0 : ℝ := ∑ Dx ∈ C0, ‖fDx Dx‖ ^ 2
  let M1 : ℝ := ∑ Dx ∈ C1, ‖fDx Dx‖ ^ 2
  have hM0_nn : 0 ≤ M0 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hM1_nn : 0 ≤ M1 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have h1m2 : 1 / (m : ℝ) ^ 2 ≤ 1 / (m : ℝ) := by
    have hm1 : (1 : ℝ) ≤ m := Nat.one_le_cast.mpr (NeZero.pos m)
    rw [div_le_div_iff₀ (sq_pos_of_pos hm) hm]; nlinarith
  have hM_le : M0 + M1 ≤ ∑ Dx : ZMod m → Bool, ∑ c : Option (ZMod m),
      ‖(embedCF χ).ofLp (s, Function.update D₀ z c, Dx)‖ ^ 2 := by
    have htot : ∑ Dx : ZMod m → Bool, ∑ c : Option (ZMod m),
        ‖(embedCF χ).ofLp (s, Function.update D₀ z c, Dx)‖ ^ 2 =
        ∑ Dx : ZMod m → Bool, ‖fDx Dx‖ ^ 2 :=
      Finset.sum_congr rfl fun Dx _ ↦ (EuclideanSpace.norm_sq_eq (fDx Dx)).symm
    rw [htot, hpart (fun Dx ↦ ‖fDx Dx‖ ^ 2)]
    linarith [Finset.sum_nonneg (s := C2) fun Dx _ ↦ sq_nonneg ‖fDx Dx‖,
      Finset.sum_nonneg (s := C3) fun Dx _ ↦ sq_nonneg ‖fDx Dx‖]
  -- (1) `C3` sum = 0
  have hE3 : ∑ Dx ∈ C3, E Dx = 0 := by
    refine Finset.sum_eq_zero fun Dx hDx ↦ ?_
    have hcard3 : 3 ≤ (outSet S Dx).card := (Finset.mem_filter.mp hDx).2
    have hno_c : ∀ c : Option (ZMod m), ¬ IsCFN (Function.update D₀ z c) Dx := fun c ↦ by
      cases c with
      | none => rw [isCFN_update_none_iff hDz hInj]; intro h0; rw [h0] at hcard3; simp at hcard3
      | some y =>
        rw [isCFN_update_some_iff hDz hInj]; rintro ⟨_, hE | hS1⟩
        · rw [hE] at hcard3; simp at hcard3
        · rw [hS1, Finset.card_singleton] at hcard3; omega
    have hf0 : fDx Dx = 0 := by
      ext a; change (embedCF χ).ofLp (s, Function.update D₀ z a, Dx) = 0
      rw [embedCF_apply]; simp [hno_c a]
    have hf_flip0 : ∀ y : ZMod m, fDx (Function.update Dx y (!Dx y)) = 0 := fun y ↦ by
      have hge2 : 2 ≤ (outSet S (Function.update Dx y (!Dx y))).card := by
        have hsub : (outSet S Dx).erase y ⊆ outSet S (Function.update Dx y (!Dx y)) := by
          intro y' hy'
          have hne : y' ≠ y := Finset.ne_of_mem_erase hy'
          have hm' := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hy')).2
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm'.1,
            by simpa [Function.update_of_ne hne] using hm'.2⟩
        have h1 := Finset.card_le_card hsub
        have h3 : (outSet S Dx).card - 1 ≤ ((outSet S Dx).erase y).card := by
          by_cases hy : y ∈ outSet S Dx
          · rw [Finset.card_erase_of_mem hy]
          · rw [Finset.erase_eq_of_notMem hy]; omega
        omega
      ext a; change (embedCF χ).ofLp (s, Function.update D₀ z a, _) = 0
      rw [embedCF_apply]
      have hno : ¬ IsCFN (Function.update D₀ z a) (Function.update Dx y (!Dx y)) := by
        cases a with
        | none => rw [isCFN_update_none_iff hDz hInj]; intro h0; rw [h0] at hge2; simp at hge2
        | some y' =>
          rw [isCFN_update_some_iff hDz hInj]; rintro ⟨_, hE | hS1⟩
          · rw [hE] at hge2; simp at hge2
          · rw [hS1, Finset.card_singleton] at hge2; omega
      simp [hno]
    refine Finset.sum_eq_zero fun c _ ↦ ?_
    rw [PiLp.sub_apply, oracleN_embedCF_true_eq χ s hv D₀ Dx c, embedCF_apply]
    have hg0 : (WithLp.toLp 2 fun o : Option (ZMod m) ↦ match o with
        | none => (stdDecomp m (fDx Dx)).ofLp none
        | some y => zmodChar m u y *
            (stdDecomp m (fDx (Function.update Dx y (!Dx y)))).ofLp (some y)) = 0 := by
      ext o; cases o with
      | none => change (stdDecomp m (fDx Dx)).ofLp none = 0; rw [hf0, map_zero]; rfl
      | some y => change zmodChar m u y * (stdDecomp m (fDx _)).ofLp (some y) = 0
                  rw [hf_flip0 y, map_zero]; simp
    simp only [hno_c c, ite_false, sub_zero]
    change ‖(stdDecomp m (WithLp.toLp 2 fun o : Option (ZMod m) ↦ match o with
        | none => (stdDecomp m (fDx Dx)).ofLp none
        | some y => zmodChar m u y *
            (stdDecomp m (fDx (Function.update Dx y (!Dx y)))).ofLp (some y))).ofLp c‖ ^ 2 = 0
    rw [hg0, map_zero]; simp
  -- (2) `C2` sum `≤ (1 / m) * M1`
  have hE2 : ∑ Dx ∈ C2, E Dx ≤ (1 / (m : ℝ)) * M1 := by
    have hE2_le : ∀ Dx ∈ C2, E Dx ≤
        (1 / (m : ℝ) ^ 2) * ∑ y ∈ outSet S Dx, ‖fDx (Function.update Dx y (!Dx y))‖ ^ 2 := by
      intro Dx hDx
      have hcard2 : (outSet S Dx).card = 2 := (Finset.mem_filter.mp hDx).2
      have hno_c : ∀ c : Option (ZMod m), ¬ IsCFN (Function.update D₀ z c) Dx := fun c ↦ by
        cases c with
        | none => rw [isCFN_update_none_iff hDz hInj]; intro h0; rw [h0] at hcard2; simp at hcard2
        | some y =>
          rw [isCFN_update_some_iff hDz hInj]; rintro ⟨_, hE | hS1⟩
          · rw [hE] at hcard2; simp at hcard2
          · rw [hS1, Finset.card_singleton] at hcard2; omega
      have hf0 : fDx Dx = 0 := by
        ext a; change (embedCF χ).ofLp (s, Function.update D₀ z a, Dx) = 0
        rw [embedCF_apply]; simp [hno_c a]
      let gN : EuclideanSpace ℂ (Option (ZMod m)) := WithLp.toLp 2 fun o ↦ match o with
        | none => (stdDecomp m (fDx Dx)).ofLp none
        | some y => zmodChar m u y *
            (stdDecomp m (fDx (Function.update Dx y (!Dx y)))).ofLp (some y)
      have hEDx : E Dx = ‖gN‖ ^ 2 := by
        have h1 : E Dx = ‖stdDecomp m gN‖ ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq]
          refine Finset.sum_congr rfl fun c _ ↦ ?_
          rw [PiLp.sub_apply, oracleN_embedCF_true_eq χ s hv D₀ Dx c, embedCF_apply]
          simp [hno_c c, gN, fDx, z, u]
        rw [h1, (stdDecomp m).norm_map]
      rw [hEDx, EuclideanSpace.norm_sq_eq, Fintype.sum_option]
      have hg_none : gN.ofLp none = 0 := by
        change (stdDecomp m (fDx Dx)).ofLp none = 0; rw [hf0, map_zero]; rfl
      rw [hg_none, norm_zero, zero_pow (by norm_num), zero_add, Finset.mul_sum]
      calc ∑ y : ZMod m, ‖gN.ofLp (some y)‖ ^ 2
          = ∑ y ∈ outSet S Dx, ‖gN.ofLp (some y)‖ ^ 2 := by
            symm
            refine Finset.sum_subset (Finset.subset_univ _) fun y _ hy ↦ ?_
            have hge2 : 2 ≤ (outSet S (Function.update Dx y (!Dx y))).card := by
              have hsub : outSet S Dx ⊆ outSet S (Function.update Dx y (!Dx y)) := by
                intro y' hy'
                have hne : y' ≠ y := fun heq ↦ hy (heq ▸ hy')
                have hm' := (Finset.mem_filter.mp hy').2
                exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm'.1,
                  by simpa [Function.update_of_ne hne] using hm'.2⟩
              rw [← hcard2]; exact Finset.card_le_card hsub
            have hf_y0 : fDx (Function.update Dx y (!Dx y)) = 0 := by
              ext a; change (embedCF χ).ofLp (s, Function.update D₀ z a, _) = 0
              rw [embedCF_apply]
              have hno : ¬ IsCFN (Function.update D₀ z a) (Function.update Dx y (!Dx y)) := by
                cases a with
                | none =>
                  rw [isCFN_update_none_iff hDz hInj]; intro h0; rw [h0] at hge2; simp at hge2
                | some y' =>
                  rw [isCFN_update_some_iff hDz hInj]; rintro ⟨_, hE | hS1⟩
                  · rw [hE] at hge2; simp at hge2
                  · rw [hS1, Finset.card_singleton] at hge2; omega
              simp [hno]
            change ‖zmodChar m u y * (stdDecomp m (fDx _)).ofLp (some y)‖ ^ 2 = 0
            rw [hf_y0, map_zero]; simp
        _ ≤ ∑ y ∈ outSet S Dx, (1 / (m : ℝ) ^ 2) * ‖fDx (Function.update Dx y (!Dx y))‖ ^ 2 := by
            refine Finset.sum_le_sum fun y hy ↦ ?_
            have hout_y : outSet S (Function.update Dx y (!Dx y)) = (outSet S Dx).erase y := by
              ext y'
              simp only [mem_outSet_iff, Finset.mem_erase]
              by_cases hy' : y' = y
              · subst hy'; simp [(mem_outSet_iff.mp hy).2]
              · simp [hy']
            have hcard1 : ((outSet S Dx).erase y).card = 1 := by
              rw [Finset.card_erase_of_mem hy, hcard2]
            rcases Finset.card_eq_one.mp hcard1 with ⟨y', hy'_eq⟩
            have hy'_ne : y' ≠ y := Finset.ne_of_mem_erase
              (by rw [hy'_eq]; exact Finset.mem_singleton_self _)
            have hket := fDx_eq_ket_of_outSet_singleton χ s D₀ hDz hInj
              (Function.update Dx y (!Dx y)) y' (hout_y.trans hy'_eq)
            change ‖zmodChar m u y * (stdDecomp m (fDx (Function.update Dx y (!Dx y)))).ofLp
              (some y)‖ ^ 2 ≤ _
            rw [norm_mul, zmodChar_norm, one_mul,
              show fDx (Function.update Dx y (!Dx y)) =
                (fDx (Function.update Dx y (!Dx y))).ofLp (some y') • ket (some y') from hket,
              map_smul, PiLp.smul_apply, smul_eq_mul, norm_mul, mul_pow, norm_smul, norm_ket,
              mul_one, stdDecomp_ket_some_some_ne m hy'_ne, norm_neg, Complex.norm_real,
              Real.norm_eq_abs, sq_abs, div_pow, one_pow, mul_comm]
    calc ∑ Dx ∈ C2, E Dx
        ≤ ∑ Dx ∈ C2, (1 / (m : ℝ) ^ 2) *
            ∑ y ∈ outSet S Dx, ‖fDx (Function.update Dx y (!Dx y))‖ ^ 2 :=
          Finset.sum_le_sum hE2_le
      _ = (1 / (m : ℝ) ^ 2) * ∑ y : ZMod m,
            ∑ Dx ∈ C2.filter (fun Dx ↦ y ∈ outSet S Dx),
              ‖fDx (Function.update Dx y (!Dx y))‖ ^ 2 := by
          rw [← Finset.mul_sum]; congr 1
          simp_rw [Finset.sum_filter]
          calc ∑ Dx ∈ C2, ∑ y ∈ outSet S Dx, ‖fDx (Function.update Dx y (!Dx y))‖ ^ 2
              = ∑ Dx ∈ C2, ∑ y : ZMod m,
                  if y ∈ outSet S Dx then ‖fDx (Function.update Dx y (!Dx y))‖ ^ 2 else 0 :=
                Finset.sum_congr rfl fun Dx _ ↦ by
                  have hflt : Finset.univ.filter (· ∈ outSet S Dx) = outSet S Dx := by ext y; simp
                  conv_lhs => rw [← hflt, Finset.sum_filter]
            _ = _ := Finset.sum_comm
      _ ≤ (1 / (m : ℝ) ^ 2) * ∑ _y : ZMod m, M1 := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun y _ ↦ ?_) (by positivity)
          let invY (Dx : ZMod m → Bool) : ZMod m → Bool := Function.update Dx y (!Dx y)
          have hinv_inj : Function.Injective invY := fun D₁ D₂ h ↦ by
            have h2 := congrArg invY h
            have hself : ∀ D, invY (invY D) = D := fun D ↦ by
              funext y'; by_cases hy' : y' = y <;> simp [invY, hy']
            rwa [hself, hself] at h2
          have hsub : (C2.filter (fun Dx ↦ y ∈ outSet S Dx)).image invY ⊆ C1 := by
            intro Dx' hmem
            rcases Finset.mem_image.mp hmem with ⟨Dx, hDx, rfl⟩
            rcases Finset.mem_filter.mp hDx with ⟨hC2, hy⟩
            have hcard2 : (outSet S Dx).card = 2 := (Finset.mem_filter.mp hC2).2
            have hout_y : outSet S (invY Dx) = (outSet S Dx).erase y := by
              ext y'
              simp only [mem_outSet_iff, Finset.mem_erase, invY]
              by_cases hy' : y' = y
              · subst hy'; simp [(mem_outSet_iff.mp hy).2]
              · simp [hy']
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
              rw [hout_y, Finset.card_erase_of_mem hy, hcard2]⟩
          calc ∑ Dx ∈ C2.filter (fun Dx ↦ y ∈ outSet S Dx), ‖fDx (invY Dx)‖ ^ 2
              = ∑ Dx' ∈ (C2.filter (fun Dx ↦ y ∈ outSet S Dx)).image invY, ‖fDx Dx'‖ ^ 2 :=
                (Finset.sum_image (f := fun Dx' ↦ ‖fDx Dx'‖ ^ 2) (g := invY)
                  fun _ _ _ _ h ↦ hinv_inj h).symm
            _ ≤ ∑ Dx' ∈ C1, ‖fDx Dx'‖ ^ 2 :=
                Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ sq_nonneg _
      _ = (1 / (m : ℝ)) * M1 := by
          rw [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]; field_simp [hm.ne']
  -- (3) `C0` sum `≤ ((12 t + 3) / m) * M0 + ((6 t + 3) / m) * M1`
  have hE0 : ∑ Dx ∈ C0, E Dx ≤
      ((12 * (t : ℝ) + 3) / (m : ℝ)) * M0 + ((6 * (t : ℝ) + 3) / (m : ℝ)) * M1 := by
    have hsum_Sc : ∑ Dx ∈ C0, ∑ y ∈ Finset.univ \ S, ‖fDx (Function.update Dx y (!Dx y))‖ ^ 2 =
        M1 := by
      have h := sum_C0_sdiff_eq_C1 S (fun Dx' _ ↦ ‖fDx Dx'‖ ^ 2)
      rw [h]
      refine Finset.sum_congr rfl fun Dx' hDx' ↦ ?_
      have h1 : (outSet S Dx').card = 1 := (Finset.mem_filter.mp hDx').2
      simp [h1]
    have hsum_S : ∑ Dx ∈ C0, ∑ y ∈ S, (2 / (m : ℝ)) *
        ‖fDx (Function.update Dx y (!Dx y))‖ ^ 2 ≤ (2 * (t : ℝ) / (m : ℝ)) * M0 := by
      rw [Finset.sum_comm]
      calc ∑ y ∈ S, ∑ Dx ∈ C0, (2 / (m : ℝ)) * ‖fDx (Function.update Dx y (!Dx y))‖ ^ 2
          = ∑ _y ∈ S, (2 / (m : ℝ)) * M0 := Finset.sum_congr rfl fun y hy ↦ by
              rw [← Finset.mul_sum, sum_flip_S_eq S 0 hy (fun Dx ↦ ‖fDx Dx‖ ^ 2)]
        _ = (S.card : ℝ) * ((2 / (m : ℝ)) * M0) := by simp
        _ ≤ (t : ℝ) * ((2 / (m : ℝ)) * M0) :=
            mul_le_mul_of_nonneg_right hS_le (mul_nonneg (by positivity) hM0_nn)
        _ = (2 * (t : ℝ) / (m : ℝ)) * M0 := by ring
    calc ∑ Dx ∈ C0, E Dx
        ≤ ∑ Dx ∈ C0, (3 * ((1 / (m : ℝ) ^ 2) * ∑ y ∈ Finset.univ \ S,
              ‖fDx (Function.update Dx y (!Dx y))‖ ^ 2) +
            3 * (∑ y ∈ S, (2 / (m : ℝ)) * ‖fDx (Function.update Dx y (!Dx y))‖ ^ 2) +
            3 * ((2 * (t : ℝ) / (m : ℝ)) * (‖fDx Dx‖ ^ 2 + ∑ y ∈ Finset.univ \ S,
              ‖fDx (Function.update Dx y (!Dx y))‖ ^ 2))) :=
          Finset.sum_le_sum fun Dx hDx ↦ fiber_true_C0_pt hχ s hv D₀ hDz hInj hcard Dx
            (Finset.card_eq_zero.mp (Finset.mem_filter.mp hDx).2)
      _ = 3 * ((1 / (m : ℝ) ^ 2) * M1) +
          3 * (∑ Dx ∈ C0, ∑ y ∈ S, (2 / (m : ℝ)) * ‖fDx (Function.update Dx y (!Dx y))‖ ^ 2) +
          3 * ((2 * (t : ℝ) / (m : ℝ)) * (M0 + M1)) := by
          simp only [Finset.sum_add_distrib, ← Finset.mul_sum, hsum_Sc]; rfl
      _ ≤ 3 * ((1 / (m : ℝ)) * M1) + 3 * ((2 * (t : ℝ) / (m : ℝ)) * M0) +
          3 * ((2 * (t : ℝ) / (m : ℝ)) * (M0 + M1)) := by
          have := mul_le_mul_of_nonneg_right h1m2 hM1_nn; linarith
      _ = (12 * (t : ℝ) / (m : ℝ)) * M0 + ((6 * (t : ℝ) + 3) / (m : ℝ)) * M1 := by ring
      _ ≤ ((12 * (t : ℝ) + 3) / (m : ℝ)) * M0 + ((6 * (t : ℝ) + 3) / (m : ℝ)) * M1 := by
          have : (12 * (t : ℝ) / (m : ℝ)) * M0 ≤ ((12 * (t : ℝ) + 3) / (m : ℝ)) * M0 :=
            mul_le_mul_of_nonneg_right (by rw [div_le_div_iff_of_pos_right hm]; linarith) hM0_nn
          linarith
  -- (4) `C1` sum `≤ (6 / m) * M0 + ((3 t + 3) / m) * M1`
  have hE1 : ∑ Dx ∈ C1, E Dx ≤
      (6 / (m : ℝ)) * M0 + ((3 * (t : ℝ) + 3) / (m : ℝ)) * M1 := by
    have hsum_lam : ∑ Dx ∈ C1,
        (if h : (outSet S Dx).card = 1 then
          ‖(stdDecomp m (fDx (Function.update Dx (Classical.choose (Finset.card_eq_one.mp h))
            (!Dx (Classical.choose (Finset.card_eq_one.mp h)))))).ofLp
              (some (Classical.choose (Finset.card_eq_one.mp h)))‖ ^ 2
        else 0) ≤ M0 := by
      have hbij := sum_C0_sdiff_eq_C1 S (fun Dx' y₁ ↦
        ‖(stdDecomp m (fDx (Function.update Dx' y₁ (!Dx' y₁)))).ofLp (some y₁)‖ ^ 2)
      rw [← hbij]
      refine Finset.sum_le_sum fun Dx₀ _ ↦ ?_
      have hback : ∀ y₁ : ZMod m,
          Function.update (Function.update Dx₀ y₁ (!Dx₀ y₁)) y₁
            (!(Function.update Dx₀ y₁ (!Dx₀ y₁)) y₁) = Dx₀ := fun y₁ ↦ by
        funext y'; by_cases hy' : y' = y₁ <;> simp [hy']
      simp_rw [hback]
      calc ∑ y₁ ∈ Finset.univ \ S, ‖(stdDecomp m (fDx Dx₀)).ofLp (some y₁)‖ ^ 2
          ≤ ∑ y₁ : ZMod m, ‖(stdDecomp m (fDx Dx₀)).ofLp (some y₁)‖ ^ 2 :=
            Finset.sum_le_univ_sum_of_nonneg fun _ ↦ sq_nonneg _
        _ ≤ ‖stdDecomp m (fDx Dx₀)‖ ^ 2 := by
            rw [EuclideanSpace.norm_sq_eq, Fintype.sum_option]
            linarith [sq_nonneg ‖(stdDecomp m (fDx Dx₀)).ofLp none‖]
        _ = ‖fDx Dx₀‖ ^ 2 := by rw [(stdDecomp m).norm_map]
    have hsum_S1 : ∑ Dx ∈ C1, ∑ y ∈ S, (1 / (m : ℝ) ^ 2) *
        ‖fDx (Function.update Dx y (!Dx y))‖ ^ 2 ≤ ((t : ℝ) / (m : ℝ)) * M1 := by
      rw [Finset.sum_comm]
      calc ∑ y ∈ S, ∑ Dx ∈ C1, (1 / (m : ℝ) ^ 2) * ‖fDx (Function.update Dx y (!Dx y))‖ ^ 2
          = ∑ _y ∈ S, (1 / (m : ℝ) ^ 2) * M1 := Finset.sum_congr rfl fun y hy ↦ by
              rw [← Finset.mul_sum, sum_flip_S_eq S 1 hy (fun Dx ↦ ‖fDx Dx‖ ^ 2)]
        _ = (S.card : ℝ) * ((1 / (m : ℝ) ^ 2) * M1) := by simp
        _ ≤ (t : ℝ) * ((1 / (m : ℝ)) * M1) := by
            have h1 := mul_le_mul_of_nonneg_right h1m2 hM1_nn
            exact (mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)).trans
              (mul_le_mul_of_nonneg_right hS_le (by positivity))
        _ = ((t : ℝ) / (m : ℝ)) * M1 := by ring
    calc ∑ Dx ∈ C1, E Dx
        ≤ ∑ Dx ∈ C1, (3 * ((1 / (m : ℝ)) * ‖fDx Dx‖ ^ 2) +
            3 * ((2 / (m : ℝ)) * (if h : (outSet S Dx).card = 1 then
              ‖(stdDecomp m (fDx (Function.update Dx (Classical.choose (Finset.card_eq_one.mp h))
                (!Dx (Classical.choose (Finset.card_eq_one.mp h)))))).ofLp
                  (some (Classical.choose (Finset.card_eq_one.mp h)))‖ ^ 2 else 0)) +
            3 * (∑ y ∈ S, (1 / (m : ℝ) ^ 2) * ‖fDx (Function.update Dx y (!Dx y))‖ ^ 2)) := by
          refine Finset.sum_le_sum fun Dx hDx ↦ ?_
          have hcard1 : (outSet S Dx).card = 1 := (Finset.mem_filter.mp hDx).2
          simp only [hcard1, dite_true]
          exact fiber_true_C1_pt hχ s hv D₀ hDz hInj Dx _
            (Classical.choose_spec (Finset.card_eq_one.mp hcard1))
      _ = 3 * ((1 / (m : ℝ)) * M1) +
          3 * ((2 / (m : ℝ)) * ∑ Dx ∈ C1, (if h : (outSet S Dx).card = 1 then
            ‖(stdDecomp m (fDx (Function.update Dx (Classical.choose (Finset.card_eq_one.mp h))
              (!Dx (Classical.choose (Finset.card_eq_one.mp h)))))).ofLp
                (some (Classical.choose (Finset.card_eq_one.mp h)))‖ ^ 2 else 0)) +
          3 * (∑ Dx ∈ C1, ∑ y ∈ S, (1 / (m : ℝ) ^ 2) *
            ‖fDx (Function.update Dx y (!Dx y))‖ ^ 2) := by
          simp only [Finset.sum_add_distrib, ← Finset.mul_sum]; rfl
      _ ≤ 3 * ((1 / (m : ℝ)) * M1) + 3 * ((2 / (m : ℝ)) * M0) +
          3 * (((t : ℝ) / (m : ℝ)) * M1) := by
          have := mul_le_mul_of_nonneg_left hsum_lam (by positivity : (0 : ℝ) ≤ 2 / (m : ℝ))
          linarith
      _ = (6 / (m : ℝ)) * M0 + ((3 * (t : ℝ) + 3) / (m : ℝ)) * M1 := by ring
  -- Combine `C0`, `C1`, `C2`, `C3`
  calc ∑ Dx : ZMod m → Bool, E Dx
      = (∑ Dx ∈ C0, E Dx) + (∑ Dx ∈ C1, E Dx) + (∑ Dx ∈ C2, E Dx) + (∑ Dx ∈ C3, E Dx) := hpart E
    _ ≤ ((12 * (t : ℝ) + 9) / (m : ℝ)) * M0 + ((9 * (t : ℝ) + 7) / (m : ℝ)) * M1 := by
        have hM0_sum : ((12 * (t : ℝ) + 3) / (m : ℝ)) * M0 + (6 / (m : ℝ)) * M0 =
            ((12 * (t : ℝ) + 9) / (m : ℝ)) * M0 := by ring
        have hM1_sum : ((6 * (t : ℝ) + 3) / (m : ℝ)) * M1 + ((3 * (t : ℝ) + 3) / (m : ℝ)) * M1 +
            (1 / (m : ℝ)) * M1 = ((9 * (t : ℝ) + 7) / (m : ℝ)) * M1 := by ring
        rw [hE3]; linarith
    _ ≤ (16 * ((t : ℝ) + 1) / (m : ℝ)) * (M0 + M1) := by
        have h1 : (12 * (t : ℝ) + 9) / (m : ℝ) ≤ 16 * ((t : ℝ) + 1) / (m : ℝ) := by
          rw [div_le_div_iff_of_pos_right hm]; linarith [Nat.cast_nonneg (α := ℝ) t]
        have h2 : (9 * (t : ℝ) + 7) / (m : ℝ) ≤ 16 * ((t : ℝ) + 1) / (m : ℝ) := by
          rw [div_le_div_iff_of_pos_right hm]; linarith [Nat.cast_nonneg (α := ℝ) t]
        nlinarith [mul_le_mul_of_nonneg_right h1 hM0_nn, mul_le_mul_of_nonneg_right h2 hM1_nn]
    _ ≤ (16 * ((t : ℝ) + 1) / (m : ℝ)) * ∑ Dx : ZMod m → Bool, ∑ c : Option (ZMod m),
          ‖(embedCF χ).ofLp (s, Function.update D₀ z c, Dx)‖ ^ 2 :=
        mul_le_mul_of_nonneg_left hM_le (by positivity)

/-- **Single-Step Coupling Discrepancy Bound (`E₂`)**: on any state `χ` supported on
`IsCF ∧ |suppDb| ≤ t`, `‖oracleN (embedCF χ) - embedCF (projCF (oracleY χ))‖^2
≤ (16 * (t + 1) / m) * ‖χ‖^2`. -/
theorem norm_sq_oracleN_coupling_le {m L : ℕ} [NeZero m] {W : Type*} [Fintype W]
    {t : ℕ} {χ : EuclideanSpace ℂ ((((ZMod m × Bool) × Fin L) × OracleMode × W) ×
      ((Fin L → Option (ZMod m)) × (Fin L → Bool)))}
    (hχ : SupportedCF t χ) :
    ‖oracleN (embedCF χ) - embedCF (projCF (oracleY χ))‖ ^ 2 ≤
      (16 * ((t : ℝ) + 1) / (m : ℝ)) * ‖χ‖ ^ 2 := by
  classical
  have hχ_norm : ‖embedCF χ‖ ^ 2 = ‖χ‖ ^ 2 := by
    rw [norm_embedCF_eq]
    have hproj : projCF χ = χ := by
      ext ⟨s, D, Db⟩; rw [projCF_apply]
      by_cases hcf : IsCF D Db
      · simp [hcf]
      · simp only [hcf, ite_false]; symm; by_contra hne; exact hcf (hχ s D Db hne).1
    rw [hproj]
  rw [← hχ_norm]
  conv_lhs => rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
  conv_rhs => rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type, Finset.mul_sum]
  refine Finset.sum_le_sum fun s _ ↦ ?_
  let z := effZ s
  conv_lhs => rw [Fintype.sum_prod_type, sum_D_split z]
  conv_rhs => rw [Fintype.sum_prod_type, sum_D_split z, Finset.mul_sum]
  refine Finset.sum_le_sum fun D₀ hD₀ ↦ ?_
  have hDz : D₀ z = none := (Finset.mem_filter.mp hD₀).2
  by_cases hgood : InjD D₀ ∧ (suppDb D₀).card ≤ t
  · rcases hgood with ⟨hInj, hcard⟩
    conv_lhs => rw [Finset.sum_comm]
    conv_rhs => rw [Finset.sum_comm]
    cases hv : effV s
    · exact fiber_coupling_false hχ s hv D₀ hDz hInj hcard
    · exact fiber_coupling_true hχ s hv D₀ hDz hInj hcard
  · have hχ0 : ∀ (a : Option (ZMod m)) (Db : Fin L → Bool),
        χ.ofLp (s, Function.update D₀ z a, Db) = 0 := fun a Db ↦ by
      by_contra hne
      have ⟨hcf, hcard⟩ := hχ s (Function.update D₀ z a) Db hne
      apply hgood
      refine ⟨fun i j y hi hj ↦ ?_, ?_⟩
      · have hiz : i ≠ z := fun heq ↦ by rw [heq, hDz] at hi; simp at hi
        have hjz : j ≠ z := fun heq ↦ by rw [heq, hDz] at hj; simp at hj
        exact hcf.2 i j y (by simpa [Function.update_of_ne hiz] using hi)
          (by simpa [Function.update_of_ne hjz] using hj)
      · have hsub : suppDb D₀ ⊆ suppDb (Function.update D₀ z a) := by
          intro i hi
          rw [mem_suppDb_iff] at hi ⊢
          have hiz : i ≠ z := fun heq ↦ by rw [heq, hDz] at hi; simp at hi
          simpa [Function.update_of_ne hiz] using hi
        exact (Finset.card_le_card hsub).trans hcard
    have hJ0 : ∀ (a : Option (ZMod m)) (Dx : ZMod m → Bool),
        (embedCF χ).ofLp (s, Function.update D₀ z a, Dx) = 0 := fun a Dx ↦ by
      rw [embedCF_apply]; simp [hχ0]
    have hN0 : ∀ (c : Option (ZMod m)) (Dx : ZMod m → Bool),
        (oracleN (embedCF χ)).ofLp (s, Function.update D₀ z c, Dx) = 0 := fun c Dx ↦ by
      rw [oracleN_apply]
      refine Finset.sum_eq_zero fun a _ ↦ ?_
      have hupd : Function.update (Function.update D₀ z c) z a = Function.update D₀ z a := by
        funext i; by_cases hi : i = z <;> simp [hi]
      rw [hupd, hJ0 a Dx]
      have hz2 : ∑ y : ZMod m, (stdDecomp m (ket (some y))).ofLp (Function.update D₀ z c z) *
          zmodChar m (effU s) y * (stdDecomp m (ket a)).ofLp (some y) *
          (embedCF χ).ofLp (s, Function.update D₀ z a,
            if effV s then Function.update Dx y (!Dx y) else Dx) = 0 :=
        Finset.sum_eq_zero fun y _ ↦ by rw [hJ0]; simp
      rw [hz2]; simp
    have hY0 : ∀ (c : Option (ZMod m)) (Db : Fin L → Bool),
        (oracleY χ).ofLp (s, Function.update D₀ z c, Db) = 0 := fun c Db ↦ by
      rw [oracleY_apply]
      refine Finset.sum_eq_zero fun a _ ↦ ?_
      have hupd : Function.update (Function.update D₀ z c) z a = Function.update D₀ z a := by
        funext i; by_cases hi : i = z <;> simp [hi]
      rw [hupd, hχ0 a Db, hχ0 a _]; simp
    have hLHS0 : ∑ c : Option (ZMod m), ∑ Dx : ZMod m → Bool,
        ‖(oracleN (embedCF χ) - embedCF (projCF (oracleY χ))).ofLp
          (s, Function.update D₀ z c, Dx)‖ ^ 2 = 0 :=
      Finset.sum_eq_zero fun c _ ↦ Finset.sum_eq_zero fun Dx _ ↦ by
        rw [PiLp.sub_apply, hN0 c Dx, embedCF_apply]
        split_ifs
        · rw [projCF_apply]; split_ifs <;> simp [hY0]
        · simp
    rw [hLHS0]
    exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦
      Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

end Papers.arxiv_2608_00741
