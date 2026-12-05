module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Risto Korhonen, Chengliang Tan, "n-th Tropical Nevanlinna Theory", arXiv:2602.03500,
https://arxiv.org/abs/2602.03500. Original paper copyright (c) 2026 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2602_03500.Telescoping

import Mathlib.Algebra.Polynomial.Eval.SMul
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Data.Finset.Sort
import Mathlib.Topology.Algebra.Polynomial

/-!
# Prescribed-Root Entire Construction and Factorization

Formalization of the prescribed-root `n`-th tropical entire function construction
(`exists_tropEntire_with_jumps`) and the coprime entire quotient factorization (,
`tropMeromorphic_div_tropEntire`) from *n-th Tropical Nevanlinna Theory* (`arXiv:2602.03500`).
Re-exported by `Papers.arxiv_2602_03500.Basic`.

## Main declarations

* `Papers.arxiv_2602_03500.exists_tropEntire_with_jumps`: prescribed-root `n`-th tropical entire
  function construction with arbitrary initial right polynomial at `0`.
* `Papers.arxiv_2602_03500.tropMeromorphic_div_tropEntire`: representation of any `n`-th
  tropical meromorphic function as a tropical quotient `h ⊘ g` of coprime entire functions with
  `max n₁ n₂ = n`.

## Source correspondence

* Section 2, Proposition  of `tropical_tan.tex` (`arXiv:2602.03500`).

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open scoped Polynomial

namespace Papers.arxiv_2602_03500

private lemma eval_iterate_derivative_div_factorial (P : ℝ[X]) (j : ℕ) (x : ℝ) :
    (Polynomial.derivative^[j] P).eval x / (j.factorial : ℝ) = (Polynomial.taylor x P).coeff j := by
  have hfact : (j.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
  have hs := congr_arg (fun q : ℝ[X] ↦ q.eval x)
    (congr_fun (Polynomial.factorial_smul_hasseDeriv (R := ℝ) (k := j)) P)
  rw [Polynomial.taylor_coeff]
  apply (eq_div_of_mul_eq hfact _).symm
  simpa [Polynomial.eval_smul, nsmul_eq_mul, mul_comm] using hs

private lemma continuousOn_Icc_of_partition {f : ℝ → ℝ} :
    ∀ (k : ℕ) (pts : Fin (k + 1) → ℝ) (polys : Fin k → ℝ[X]), Monotone pts →
      (∀ i : Fin k, ∀ t ∈ Set.Icc (pts i.castSucc) (pts i.succ), f t = (polys i).eval t) →
      ContinuousOn f (Set.Icc (pts 0) (pts ⟨k, Nat.lt_succ_self k⟩)) := by
  intro k
  induction k with
  | zero =>
    intro pts _ _ _
    rw [show (⟨0, Nat.lt_succ_self 0⟩ : Fin 1) = 0 from rfl, Set.Icc_self (pts 0)]
    exact continuousOn_singleton _ _
  | succ k ih =>
    intro pts polys hmono hpolys
    have hpre := ih (fun i ↦ pts i.castSucc) (fun i ↦ polys i.castSucc)
      (fun _ _ hij ↦ hmono (Fin.castSucc_le_castSucc_iff.mpr hij))
      fun i t ht ↦ hpolys i.castSucc t ht
    have hlast : ContinuousOn f (Set.Icc (pts ⟨k, Nat.lt_succ_of_lt (Nat.lt_succ_self k)⟩)
        (pts ⟨k + 1, Nat.lt_succ_self (k + 1)⟩)) :=
      (polys ⟨k, Nat.lt_succ_self k⟩).continuous.continuousOn.congr
        fun t ht ↦ hpolys ⟨k, Nat.lt_succ_self k⟩ t ht
    have h1 : pts 0 ≤ pts ⟨k, Nat.lt_succ_of_lt (Nat.lt_succ_self k)⟩ := hmono (Fin.zero_le _)
    have h2 : pts ⟨k, Nat.lt_succ_of_lt (Nat.lt_succ_self k)⟩ ≤
        pts ⟨k + 1, Nat.lt_succ_self (k + 1)⟩ :=
      hmono (show (⟨k, Nat.lt_succ_of_lt (Nat.lt_succ_self k)⟩ : Fin (k + 2)) ≤
        ⟨k + 1, Nat.lt_succ_self (k + 1)⟩ by simp [Fin.le_def])
    rw [← Set.Icc_union_Icc_eq_Icc h1 h2]
    exact ContinuousOn.union_of_isClosed hpre hlast isClosed_Icc isClosed_Icc

private lemma natDegree_sum_jumps_le {n : ℕ} (T : Finset ℝ) (w : ℕ → ℝ → ℝ) (q : ℝ → ℝ[X])
    (hq : ∀ y, (q y).natDegree ≤ 1) :
    (∑ y ∈ T, ∑ j ∈ Finset.Icc 1 n, Polynomial.C (w j y) * (q y) ^ j).natDegree ≤ n := by
  refine (Polynomial.natDegree_sum_le _ _).trans (Finset.sup_le fun y _ ↦ ?_)
  refine (Polynomial.natDegree_sum_le _ _).trans (Finset.sup_le fun j hj ↦ ?_)
  refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
  calc ((q y) ^ j).natDegree ≤ j * (q y).natDegree := Polynomial.natDegree_pow_le
    _ ≤ j * 1 := Nat.mul_le_mul_left j (hq y)
    _ ≤ n := by simpa using (Finset.mem_Icc.mp hj).2

private lemma exists_gap_right (S : Set ℝ) (hS : ∀ a b : ℝ, a ≤ b → (S ∩ Set.Icc a b).Finite)
    (x : ℝ) : ∃ δ > 0, ∀ y ∈ Set.Ioo x (x + δ), y ∉ S := by
  classical
  let F := (hS x (x + 1) (by linarith)).toFinset.filter (fun y ↦ x < y)
  let δ : ℝ := if hF : F.Nonempty then min 1 (F.min' hF - x) else 1
  have hδ : 0 < δ := by
    dsimp only [δ]; split_ifs with hF
    · exact lt_min zero_lt_one (sub_pos.mpr (Finset.mem_filter.mp (Finset.min'_mem F hF)).2)
    · exact zero_lt_one
  refine ⟨δ, hδ, fun y hy hyS ↦ ?_⟩
  have hle1 : δ ≤ 1 := by
    dsimp only [δ]; split_ifs with hF
    · exact min_le_left _ _
    · exact le_rfl
  have hyF : y ∈ F := Finset.mem_filter.mpr
    ⟨(Set.Finite.mem_toFinset _).mpr ⟨hyS, hy.1.le, by linarith [hy.2, hle1]⟩, hy.1⟩
  dsimp only [δ] at hy
  split_ifs at hy with hF
  · linarith [hy.2, min_le_right 1 (F.min' hF - x), Finset.min'_le F y hyF]
  · exact hF ⟨y, hyF⟩

private lemma exists_gap_left (S : Set ℝ) (hS : ∀ a b : ℝ, a ≤ b → (S ∩ Set.Icc a b).Finite)
    (x : ℝ) : ∃ δ > 0, ∀ y ∈ Set.Ioo (x - δ) x, y ∉ S := by
  obtain ⟨δ, hδ, hno⟩ := exists_gap_right (Neg.neg ⁻¹' S) (fun a b hab ↦
    ((hS (-b) (-a) (neg_le_neg hab)).preimage neg_injective.injOn).subset
      fun y ⟨hyS, hy⟩ ↦ ⟨hyS, neg_le_neg hy.2, neg_le_neg hy.1⟩) (-x)
  exact ⟨δ, hδ, fun y hy hyS ↦ hno (-y) ⟨by linarith [hy.2], by linarith [hy.1]⟩ (by simpa)⟩

/-- Existence of an `n`-th tropical entire function with prescribed jump weights `w j x ≥ 0` on
a locally finite set `S` and arbitrary initial right polynomial `g₁` at `0`. -/
theorem exists_tropEntire_with_jumps (n : ℕ) (w : ℕ → ℝ → ℝ) (S : Set ℝ)
    (hS : ∀ a b : ℝ, a ≤ b → (S ∩ Set.Icc a b).Finite)
    (hw_supp : ∀ x ∉ S, ∀ j ∈ Set.Icc 1 n, w j x = 0)
    (hw_nonneg : ∀ j ∈ Set.Icc 1 n, ∀ x : ℝ, 0 ≤ w j x)
    (g₁ : ℝ[X]) (hg₁ : g₁.natDegree ≤ n) :
    ∃ g : ℝ → ℝ, IsTropicalEntire n g ∧ rightPoly g 0 = g₁ ∧
      ∀ x : ℝ, ∀ j ∈ Set.Icc 1 n, tropJump g j x = w j x := by
  classical
  let posSet : ℝ → Finset ℝ := fun x ↦
    if hx : 0 < x then (hS 0 x hx.le).toFinset.filter (fun y ↦ 0 < y ∧ y < x) else ∅
  let negSet : ℝ → Finset ℝ := fun x ↦
    if hx : x < 0 then (hS x 0 hx.le).toFinset.filter (fun y ↦ x < y ∧ y < 0) else ∅
  let g₀ : ℝ[X] := Polynomial.C (g₁.coeff 0) +
    ∑ j ∈ Finset.Icc 1 n, Polynomial.C ((-1 : ℝ) ^ (j + 1) * (g₁.coeff j - w j 0)) *
      Polynomial.X ^ j
  let g : ℝ → ℝ := fun x ↦
    if 0 ≤ x then
      g₁.eval x + ∑ y ∈ posSet x, ∑ j ∈ Finset.Icc 1 n, w j y * (x - y) ^ j
    else
      g₀.eval x + ∑ y ∈ negSet x, ∑ j ∈ Finset.Icc 1 n, w j y * (y - x) ^ j
  have hg₀_deg : g₀.natDegree ≤ n := by
    refine (Polynomial.natDegree_add_le _ _).trans (max_le (by simp) ?_)
    refine (Polynomial.natDegree_sum_le _ _).trans (Finset.sup_le fun j hj ↦ ?_)
    exact (Polynomial.natDegree_C_mul_le _ _).trans (by simp [(Finset.mem_Icc.mp hj).2])
  let posLe : ∀ u : ℝ, 0 ≤ u → Finset ℝ := fun u hu0 ↦
    (hS 0 u hu0).toFinset.filter (fun y ↦ 0 < y ∧ y ≤ u)
  let negGe : ∀ v : ℝ, v ≤ 0 → Finset ℝ := fun v hv0 ↦
    (hS v 0 hv0).toFinset.filter (fun y ↦ v ≤ y ∧ y < 0)
  let posPoly : ∀ u : ℝ, 0 ≤ u → ℝ[X] := fun u hu0 ↦
    g₁ + ∑ y ∈ posLe u hu0, ∑ j ∈ Finset.Icc 1 n,
      Polynomial.C (w j y) * (Polynomial.X - Polynomial.C y) ^ j
  let negPoly : ∀ v : ℝ, v ≤ 0 → ℝ[X] := fun v hv0 ↦
    g₀ + ∑ y ∈ negGe v hv0, ∑ j ∈ Finset.Icc 1 n,
      Polynomial.C (w j y) * (Polynomial.C y - Polynomial.X) ^ j
  have hpos_deg : ∀ u (hu0 : 0 ≤ u), (posPoly u hu0).natDegree ≤ n := fun u hu0 ↦
    (Polynomial.natDegree_add_le _ _).trans (max_le hg₁ (natDegree_sum_jumps_le (posLe u hu0) w _
      fun _ ↦ (Polynomial.natDegree_sub_le _ _).trans (by simp)))
  have hneg_deg : ∀ v (hv0 : v ≤ 0), (negPoly v hv0).natDegree ≤ n := fun v hv0 ↦
    (Polynomial.natDegree_add_le _ _).trans (max_le hg₀_deg (natDegree_sum_jumps_le
      (negGe v hv0) w _ fun _ ↦ (Polynomial.natDegree_sub_le _ _).trans (by simp)))
  have hpos_seg : ∀ {u v : ℝ} (hu0 : 0 ≤ u), u < v → (∀ y ∈ Set.Ioo u v, y ∉ S) →
      Set.EqOn g (posPoly u hu0).eval (Set.Icc u v) := by
    intro u v hu0 _ hno t ht
    have ht0 : 0 ≤ t := le_trans hu0 ht.1
    change (if 0 ≤ t then _ else _) = _
    rw [ite_eq_left ht0]
    simp only [posPoly, Polynomial.eval_add, Polynomial.eval_finsetSum, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X]
    congr 1
    rcases eq_or_lt_of_le ht0 with rfl | htpos
    · have hu0' : u = 0 := le_antisymm ht.1 hu0
      subst hu0'
      have hpe : posLe 0 le_rfl = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun y hy ↦ by
        have := (Finset.mem_filter.mp hy).2; linarith
      have hps : posSet 0 = ∅ := by simp [posSet]
      simp [hpe, hps]
    · have hsub : posSet t ⊆ posLe u hu0 := fun y hy ↦ by
        rw [show posSet t = (hS 0 t htpos.le).toFinset.filter (fun y ↦ 0 < y ∧ y < t) from
          dite_eq_left htpos] at hy
        rcases Finset.mem_filter.mp hy with ⟨hyS, hy0, hyt⟩
        have hyS' : y ∈ S := ((Set.Finite.mem_toFinset _).mp hyS).1
        have hyu : y ≤ u := by
          by_contra hgt; exact hno y ⟨not_le.mp hgt, lt_of_lt_of_le hyt ht.2⟩ hyS'
        exact Finset.mem_filter.mpr ⟨(Set.Finite.mem_toFinset _).mpr ⟨hyS', hy0.le, hyu⟩, hy0, hyu⟩
      refine Finset.sum_subset hsub fun y hyLe hySet ↦ ?_
      have hy1 := (Finset.mem_filter.mp hyLe).2
      have hyt : t ≤ y := by
        by_contra hlt
        have hyS := ((Set.Finite.mem_toFinset _).mp (Finset.mem_filter.mp hyLe).1).1
        refine hySet ?_
        rw [show posSet t = (hS 0 t htpos.le).toFinset.filter (fun y ↦ 0 < y ∧ y < t) from
          dite_eq_left htpos]
        exact Finset.mem_filter.mpr ⟨(Set.Finite.mem_toFinset _).mpr
          ⟨hyS, hy1.1.le, (not_le.mp hlt).le⟩, hy1.1, not_le.mp hlt⟩
      have hyeq : t = y := le_antisymm hyt (le_trans hy1.2 ht.1)
      subst hyeq
      exact Finset.sum_eq_zero fun j hj ↦ by
        simp [zero_pow (by have := (Finset.mem_Icc.mp hj).1; omega : j ≠ 0)]
  have hneg_seg : ∀ {u v : ℝ} (hv0 : v ≤ 0), u < v → (∀ y ∈ Set.Ioo u v, y ∉ S) →
      Set.EqOn g (negPoly v hv0).eval (Set.Icc u v) := by
    intro u v hv0 _ hno t ht
    have ht0 : t ≤ 0 := le_trans ht.2 hv0
    simp only [negPoly, Polynomial.eval_add, Polynomial.eval_finsetSum, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X]
    rcases eq_or_lt_of_le ht0 with rfl | htneg
    · have hv0' : v = 0 := le_antisymm hv0 ht.2
      subst hv0'
      have hne : negGe 0 le_rfl = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun y hy ↦ by
        have := (Finset.mem_filter.mp hy).2; linarith
      have hps : posSet 0 = ∅ := by simp [posSet]
      have hg0_eval : g₀.eval 0 = g₁.eval 0 := by
        simp only [g₀, Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_finsetSum,
          Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X]
        rw [Finset.sum_eq_zero (fun j hj ↦ by
          simp [zero_pow (by have := (Finset.mem_Icc.mp hj).1; omega : j ≠ 0)]),
          add_zero, ← Polynomial.coeff_zero_eq_eval_zero g₁]
      change (if (0 : ℝ) ≤ 0 then _ else _) = _
      rw [ite_eq_left le_rfl, hne, hps, Finset.sum_empty, Finset.sum_empty, add_zero, add_zero,
        hg0_eval]
    · change (if 0 ≤ t then _ else _) = _
      rw [ite_eq_right (not_le.mpr htneg)]
      congr 1
      have hsub : negSet t ⊆ negGe v hv0 := fun y hy ↦ by
        rw [show negSet t = (hS t 0 htneg.le).toFinset.filter (fun y ↦ t < y ∧ y < 0) from
          dite_eq_left htneg] at hy
        rcases Finset.mem_filter.mp hy with ⟨hyS, hty, hy0⟩
        have hyS' : y ∈ S := ((Set.Finite.mem_toFinset _).mp hyS).1
        have hyv : v ≤ y := by
          by_contra hlt; exact hno y ⟨lt_of_le_of_lt ht.1 hty, not_le.mp hlt⟩ hyS'
        exact Finset.mem_filter.mpr ⟨(Set.Finite.mem_toFinset _).mpr ⟨hyS', hyv, hy0.le⟩, hyv, hy0⟩
      refine Finset.sum_subset hsub fun y hyGe hySet ↦ ?_
      have hy1 := (Finset.mem_filter.mp hyGe).2
      have hyt : y ≤ t := by
        by_contra hlt
        have hyS := ((Set.Finite.mem_toFinset _).mp (Finset.mem_filter.mp hyGe).1).1
        refine hySet ?_
        rw [show negSet t = (hS t 0 htneg.le).toFinset.filter (fun y ↦ t < y ∧ y < 0) from
          dite_eq_left htneg]
        exact Finset.mem_filter.mpr ⟨(Set.Finite.mem_toFinset _).mpr
          ⟨hyS, (not_le.mp hlt).le, hy1.2.le⟩, not_le.mp hlt, hy1.2⟩
      have hyeq : y = t := le_antisymm hyt (le_trans ht.2 hy1.1)
      subst hyeq
      exact Finset.sum_eq_zero fun j hj ↦ by
        simp [zero_pow (by have := (Finset.mem_Icc.mp hj).1; omega : j ≠ 0)]
  have hpart : ∀ a b : ℝ, a < b → ∃ (k : ℕ) (pts : Fin (k + 1) → ℝ) (polys : Fin k → ℝ[X]),
      pts 0 = a ∧ pts ⟨k, Nat.lt_succ_self k⟩ = b ∧ StrictMono pts ∧
        ∀ i : Fin k, (polys i).natDegree ≤ n ∧
          ∀ t ∈ Set.Icc (pts i.castSucc) (pts i.succ), g t = (polys i).eval t := by
    intro a b hab
    let B : Finset ℝ :=
      {a, b} ∪ ((insert 0 (hS a b hab.le).toFinset).filter (fun z ↦ a ≤ z ∧ z ≤ b))
    have haB : a ∈ B := Finset.mem_union_left _ (Finset.mem_insert_self _ _)
    have hbB : b ∈ B :=
      Finset.mem_union_left _ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
    have hBIcc : ∀ z ∈ B, z ∈ Set.Icc a b := fun z hz ↦ by
      rcases Finset.mem_union.mp hz with h1 | h2
      · rcases Finset.mem_insert.mp h1 with rfl | h1'
        · exact ⟨le_rfl, hab.le⟩
        · rw [Finset.mem_singleton] at h1'; subst h1'; exact ⟨hab.le, le_rfl⟩
      · exact (Finset.mem_filter.mp h2).2
    have h2 : 2 ≤ B.card := Finset.one_lt_card.mpr ⟨a, haB, b, hbB, hab.ne⟩
    let k := B.card - 1
    have hk_eq : B.card = k + 1 := (Nat.sub_add_cancel (by omega)).symm
    let pts : Fin (k + 1) → ℝ := B.orderEmbOfFin hk_eq
    have hpts0 : pts 0 = a := by
      change B.orderEmbOfFin hk_eq ⟨0, Nat.succ_pos k⟩ = a; rw [Finset.orderEmbOfFin_zero]
      exact le_antisymm (Finset.min'_le B a haB) (Finset.le_min' B _ _ fun s hs ↦ (hBIcc s hs).1)
    have hptsk : pts ⟨k, Nat.lt_succ_self k⟩ = b := by
      have hidx : (⟨k, Nat.lt_succ_self k⟩ : Fin (k + 1)) =
          ⟨(k + 1) - 1, Nat.sub_lt (Nat.succ_pos k) Nat.one_pos⟩ := Fin.ext (by simp)
      change B.orderEmbOfFin hk_eq ⟨k, Nat.lt_succ_self k⟩ = b
      rw [hidx, Finset.orderEmbOfFin_last hk_eq (Nat.succ_pos k)]
      exact le_antisymm (Finset.max'_le B _ _ fun s hs ↦ (hBIcc s hs).2) (Finset.le_max' B b hbB)
    have hmono : StrictMono pts := (B.orderEmbOfFin hk_eq).strictMono
    have hpoly_i : ∀ i : Fin k, ∃ P : ℝ[X], P.natDegree ≤ n ∧
        Set.EqOn g P.eval (Set.Icc (pts i.castSucc) (pts i.succ)) := fun i ↦ by
      have huv : pts i.castSucc < pts i.succ := hmono (Nat.lt_succ_self i.1)
      have hnoB : ∀ z ∈ Set.Ioo (pts i.castSucc) (pts i.succ), z ∉ B := fun z ⟨h1, h2⟩ hzB ↦ by
        rcases ((B.range_orderEmbOfFin hk_eq).symm ▸ hzB : z ∈ Set.range pts) with ⟨j, rfl⟩
        have hij := hmono.lt_iff_lt.mp h1; have hji := hmono.lt_iff_lt.mp h2
        simp only [Fin.lt_def, Fin.val_castSucc, Fin.val_succ] at hij hji; omega
      have hIoo_sub : Set.Ioo (pts i.castSucc) (pts i.succ) ⊆ Set.Ioo a b := fun z hz ↦
        ⟨lt_of_le_of_lt (hBIcc _ (B.orderEmbOfFin_mem hk_eq _)).1 hz.1,
          lt_of_lt_of_le hz.2 (hBIcc _ (B.orderEmbOfFin_mem hk_eq _)).2⟩
      have hnoS : ∀ y ∈ Set.Ioo (pts i.castSucc) (pts i.succ), y ∉ S := fun y hy hyS ↦
        hnoB y hy (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_insert_of_mem
          ((Set.Finite.mem_toFinset _).mpr ⟨hyS, (hIoo_sub hy).1.le, (hIoo_sub hy).2.le⟩),
          (hIoo_sub hy).1.le, (hIoo_sub hy).2.le⟩))
      have h0_not : (0 : ℝ) ∉ Set.Ioo (pts i.castSucc) (pts i.succ) := fun h0mem ↦
        hnoB 0 h0mem (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_insert_self _ _,
          (hIoo_sub h0mem).1.le, (hIoo_sub h0mem).2.le⟩))
      rcases le_or_gt 0 (pts i.castSucc) with hu0 | hu0
      · exact ⟨posPoly _ hu0, hpos_deg _ hu0, hpos_seg hu0 huv hnoS⟩
      · have hv0 : pts i.succ ≤ 0 := by by_contra hgt; exact h0_not ⟨hu0, not_le.mp hgt⟩
        exact ⟨negPoly _ hv0, hneg_deg _ hv0, hneg_seg hv0 huv hnoS⟩
    exact ⟨k, pts, fun i ↦ (hpoly_i i).choose, hpts0, hptsk, hmono, fun i ↦ (hpoly_i i).choose_spec⟩
  have hcont_Icc : ∀ a b : ℝ, a ≤ b → ContinuousOn g (Set.Icc a b) := fun a b hab ↦ by
    rcases eq_or_lt_of_le hab with rfl | hlt
    · rw [Set.Icc_self a]; exact continuousOn_singleton _ _
    · obtain ⟨k, pts, polys, h0, hk, hmono, hpolys⟩ := hpart a b hlt
      rw [← h0, ← hk]
      exact continuousOn_Icc_of_partition k pts polys hmono.monotone fun i t ht ↦ (hpolys i).2 t ht
  have hcont : Continuous g := continuous_iff_continuousAt.mpr fun x ↦
    (hcont_Icc (x - 1) (x + 1) (by linarith)).continuousAt
      (Icc_mem_nhds (by linarith) (by linarith))
  have hm : IsTropicalMeromorphic n g :=
    ⟨hcont, fun a b hab ↦ ⟨hcont_Icc a b hab, fun hlt ↦ hpart a b hlt⟩⟩
  have hr0_poly : posPoly 0 le_rfl = g₁ := by
    have hpe : posLe 0 le_rfl = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun y hy ↦ by
      have := (Finset.mem_filter.mp hy).2; linarith
    simp [posPoly, hpe]
  have hl0_poly : negPoly 0 le_rfl = g₀ := by
    have hne : negGe 0 le_rfl = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun y hy ↦ by
      have := (Finset.mem_filter.mp hy).2; linarith
    simp [negPoly, hne]
  have hr0 : rightPoly g 0 = g₁ := by
    obtain ⟨δ, hδ, hno⟩ := exists_gap_right S hS 0
    rw [← hr0_poly]
    exact rightPoly_eq_of_eqOn hδ
      (hpos_seg le_rfl (by linarith : (0 : ℝ) < 0 + δ) fun y hy ↦ hno y hy)
  have hl0 : leftPoly g 0 = g₀ := by
    obtain ⟨δ, hδ, hno⟩ := exists_gap_left S hS 0
    rw [← hl0_poly]
    exact leftPoly_eq_of_eqOn hδ
      (by simpa using hneg_seg le_rfl (neg_lt_zero.mpr hδ) fun y hy ↦ hno y (by simpa using hy))
  have hjumps : ∀ x : ℝ, ∀ j ∈ Set.Icc 1 n, tropJump g j x = w j x := by
    intro x j hj
    rcases lt_trichotomy x 0 with hx | rfl | hx
    · obtain ⟨δ₁, hδ₁, hno₁⟩ := exists_gap_right S hS x
      obtain ⟨δ₂, hδ₂, hno₂⟩ := exists_gap_left S hS x
      let δR := min δ₁ (-x / 2)
      have hδR : 0 < δR := lt_min hδ₁ (by linarith)
      have hR_le : x + δR ≤ 0 := by dsimp [δR]; linarith [min_le_right δ₁ (-x / 2)]
      have hR : rightPoly g x = negPoly (x + δR) hR_le :=
        rightPoly_eq_of_eqOn hδR (hneg_seg hR_le (by linarith) fun y hy ↦
          hno₁ y ⟨hy.1, lt_of_lt_of_le hy.2 (add_le_add_right (min_le_left _ _) x)⟩)
      have hL : leftPoly g x = negPoly x hx.le :=
        leftPoly_eq_of_eqOn hδ₂ (hneg_seg hx.le (by linarith) hno₂)
      have hx_not_mem : x ∉ negGe (x + δR) hR_le := fun hmem ↦ by
        have := (Finset.mem_filter.mp hmem).2.1; linarith
      have hdiff : rightPoly g x - leftPoly g x =
          - ∑ m ∈ Finset.Icc 1 n, Polynomial.C (w m x) * (Polynomial.C x - Polynomial.X) ^ m := by
        rw [hR, hL]; dsimp only [negPoly]
        by_cases hxS : x ∈ S
        · have hins : negGe x hx.le = insert x (negGe (x + δR) hR_le) := by
            ext y; simp only [negGe, Finset.mem_filter, Set.Finite.mem_toFinset, Set.mem_inter_iff,
              Set.mem_Icc, Finset.mem_insert]
            constructor
            · rintro ⟨⟨hyS, _⟩, hyx, hy0⟩
              rcases eq_or_lt_of_le hyx with rfl | hxy
              · exact Or.inl rfl
              · have hle : x + δR ≤ y := by
                  by_contra hlt; exact hno₁ y ⟨hxy, lt_of_lt_of_le (not_le.mp hlt)
                    (add_le_add_right (min_le_left _ _) x)⟩ hyS
                exact Or.inr ⟨⟨hyS, hle, by linarith⟩, hle, hy0⟩
            · rintro (rfl | ⟨⟨hyS, _⟩, hle, hy0⟩)
              · exact ⟨⟨hxS, le_rfl, hx.le⟩, le_rfl, hx⟩
              · exact ⟨⟨hyS, by linarith, by linarith⟩, by linarith, hy0⟩
          rw [hins, Finset.sum_insert hx_not_mem]; ring
        · have heq_set : negGe x hx.le = negGe (x + δR) hR_le := by
            ext y; simp only [negGe, Finset.mem_filter, Set.Finite.mem_toFinset, Set.mem_inter_iff,
              Set.mem_Icc]
            constructor
            · rintro ⟨⟨hyS, _⟩, hyx, hy0⟩
              have hxy : x < y := lt_of_le_of_ne hyx fun hxy_eq ↦ hxS (hxy_eq ▸ hyS)
              have hle : x + δR ≤ y := by
                by_contra hlt; exact hno₁ y ⟨hxy, lt_of_lt_of_le (not_le.mp hlt)
                  (add_le_add_right (min_le_left _ _) x)⟩ hyS
              exact ⟨⟨hyS, hle, by linarith⟩, hle, hy0⟩
            · rintro ⟨⟨hyS, _⟩, hle, hy0⟩
              exact ⟨⟨hyS, by linarith, by linarith⟩, by linarith, hy0⟩
          rw [heq_set]; simp only [sub_self]
          symm; rw [neg_eq_zero]
          exact Finset.sum_eq_zero fun m hm ↦ by
            rw [hw_supp x hxS m (Finset.mem_Icc.mp hm), Polynomial.C_0, zero_mul]
      rw [tropJump_def, sgnRight_neg hx, sgnLeft_neg hx]
      have hdiv : ((-1 : ℝ) ^ (j + 1) * (Polynomial.derivative^[j] (rightPoly g x)).eval x -
          (-1 : ℝ) ^ (j + 1) * (Polynomial.derivative^[j] (leftPoly g x)).eval x) /
            (j.factorial : ℝ) = (-1 : ℝ) ^ (j + 1) *
              ((Polynomial.derivative^[j] (rightPoly g x - leftPoly g x)).eval x /
                (j.factorial : ℝ)) := by
        simp only [iterate_map_sub Polynomial.derivative, Polynomial.eval_sub]; ring
      rw [hdiv, eval_iterate_derivative_div_factorial, hdiff, map_neg, Polynomial.coeff_neg]
      have htay : (Polynomial.taylor x (∑ m ∈ Finset.Icc 1 n,
          Polynomial.C (w m x) * (Polynomial.C x - Polynomial.X) ^ m)).coeff j =
          (-1 : ℝ) ^ j * w j x := by
        have hmap : Polynomial.taylor x (∑ m ∈ Finset.Icc 1 n,
            Polynomial.C (w m x) * (Polynomial.C x - Polynomial.X) ^ m) =
            ∑ m ∈ Finset.Icc 1 n, Polynomial.C (w m x * (-1 : ℝ) ^ m) * Polynomial.X ^ m := by
          rw [map_sum]
          refine Finset.sum_congr rfl fun m _ ↦ ?_
          rw [Polynomial.taylor_apply, Polynomial.mul_comp, Polynomial.C_comp, Polynomial.pow_comp,
            Polynomial.sub_comp, Polynomial.C_comp, Polynomial.X_comp]
          have hsub : Polynomial.C x - (Polynomial.X + Polynomial.C x) = -Polynomial.X := by ring
          have hnegX : -Polynomial.X = Polynomial.C (-1 : ℝ) * Polynomial.X := by
            rw [Polynomial.C_neg, Polynomial.C_1, neg_one_mul]
          rw [hsub, hnegX, mul_pow, ← Polynomial.C_pow, ← mul_assoc, ← Polynomial.C_mul]
        rw [hmap, Polynomial.finsetSum_coeff]
        simp only [Polynomial.coeff_C_mul_X_pow]
        have hsum_eq : (∑ x_1 ∈ Finset.Icc 1 n, if j = x_1 then w x_1 x * (-1) ^ x_1 else 0) =
            w j x * (-1) ^ j := by
          rw [Finset.sum_eq_single j (fun m _ hm ↦ ite_eq_right (Ne.symm hm))
            (fun hnot ↦ absurd (Finset.mem_Icc.mpr hj) hnot), ite_eq_left rfl]
        rw [hsum_eq, mul_comm]
      rw [htay]
      have hpow : (-1 : ℝ) ^ (j + 1) * (-1 : ℝ) ^ j = -1 := by
        rw [← pow_add, show j + 1 + j = 2 * j + 1 by omega, pow_add, pow_mul]; norm_num
      calc (-1 : ℝ) ^ (j + 1) * -((-1 : ℝ) ^ j * w j x)
          = -(((-1 : ℝ) ^ (j + 1) * (-1 : ℝ) ^ j) * w j x) := by ring
        _ = w j x := by rw [hpow]; ring
    · rw [tropJump_def, hr0, hl0, sgnRight_zero, sgnLeft_zero, one_pow, one_mul,
        sub_div, eval_iterate_derivative_div_factorial, mul_div_assoc,
        eval_iterate_derivative_div_factorial, Polynomial.taylor_zero, Polynomial.taylor_zero]
      have hg0_c : g₀.coeff j = (-1 : ℝ) ^ (j + 1) * (g₁.coeff j - w j 0) := by
        simp only [g₀, Polynomial.coeff_add, Polynomial.coeff_C, Polynomial.finsetSum_coeff,
          Polynomial.coeff_C_mul_X_pow]
        have hj0 : j ≠ 0 := by have := hj.1; omega
        rw [ite_eq_right hj0, zero_add,
          Finset.sum_eq_single j (fun m _ hm ↦ ite_eq_right (Ne.symm hm))
            (fun hnot ↦ absurd (Finset.mem_Icc.mpr hj) hnot), ite_eq_left rfl]
      rw [hg0_c, ← mul_assoc, ← pow_add, show j + 1 + (j + 1) = 2 * (j + 1) by omega,
        pow_mul, neg_one_sq, one_pow, one_mul]
      ring
    · obtain ⟨δ₁, hδ₁, hno₁⟩ := exists_gap_right S hS x
      obtain ⟨δ₂, hδ₂, hno₂⟩ := exists_gap_left S hS x
      let δL := min δ₂ (x / 2)
      have hδL : 0 < δL := lt_min hδ₂ (by linarith)
      have hL_ge : 0 ≤ x - δL := by dsimp [δL]; linarith [min_le_right δ₂ (x / 2)]
      have hR : rightPoly g x = posPoly x hx.le :=
        rightPoly_eq_of_eqOn hδ₁ (hpos_seg hx.le (by linarith) hno₁)
      have hL : leftPoly g x = posPoly (x - δL) hL_ge :=
        leftPoly_eq_of_eqOn hδL (hpos_seg hL_ge (by linarith) fun y hy ↦
          hno₂ y ⟨lt_of_le_of_lt (sub_le_sub_left (min_le_left _ _) x) hy.1, hy.2⟩)
      have hx_not_mem : x ∉ posLe (x - δL) hL_ge := fun hmem ↦ by
        have := (Finset.mem_filter.mp hmem).2.2; linarith
      have hdiff : rightPoly g x - leftPoly g x =
          ∑ m ∈ Finset.Icc 1 n, Polynomial.C (w m x) * (Polynomial.X - Polynomial.C x) ^ m := by
        rw [hR, hL]; dsimp only [posPoly]
        by_cases hxS : x ∈ S
        · have hins : posLe x hx.le = insert x (posLe (x - δL) hL_ge) := by
            ext y; simp only [posLe, Finset.mem_filter, Set.Finite.mem_toFinset, Set.mem_inter_iff,
              Set.mem_Icc, Finset.mem_insert]
            constructor
            · rintro ⟨⟨hyS, _⟩, hy0, hyx⟩
              rcases eq_or_lt_of_le hyx with rfl | hyx'
              · exact Or.inl rfl
              · have hle : y ≤ x - δL := by
                  by_contra hgt; exact hno₂ y ⟨lt_of_le_of_lt (sub_le_sub_left (min_le_left _ _) x)
                    (not_le.mp hgt), hyx'⟩ hyS
                exact Or.inr ⟨⟨hyS, by linarith, hle⟩, hy0, hle⟩
            · rintro (rfl | ⟨⟨hyS, _⟩, hy0, hle⟩)
              · exact ⟨⟨hxS, hx.le, le_rfl⟩, hx, le_rfl⟩
              · exact ⟨⟨hyS, by linarith, by linarith⟩, hy0, by linarith⟩
          rw [hins, Finset.sum_insert hx_not_mem]; ring
        · have heq_set : posLe x hx.le = posLe (x - δL) hL_ge := by
            ext y; simp only [posLe, Finset.mem_filter, Set.Finite.mem_toFinset, Set.mem_inter_iff,
              Set.mem_Icc]
            constructor
            · rintro ⟨⟨hyS, _⟩, hy0, hyx⟩
              have hyx' : y < x := lt_of_le_of_ne hyx fun hxy_eq ↦ hxS (hxy_eq ▸ hyS)
              have hle : y ≤ x - δL := by
                by_contra hgt; exact hno₂ y ⟨lt_of_le_of_lt (sub_le_sub_left (min_le_left _ _) x)
                  (not_le.mp hgt), hyx'⟩ hyS
              exact ⟨⟨hyS, by linarith, hle⟩, hy0, hle⟩
            · rintro ⟨⟨hyS, _⟩, hy0, hle⟩
              exact ⟨⟨hyS, by linarith, by linarith⟩, hy0, by linarith⟩
          rw [heq_set]; simp only [sub_self]
          exact (Finset.sum_eq_zero fun m hm ↦ by
            rw [hw_supp x hxS m (Finset.mem_Icc.mp hm), Polynomial.C_0, zero_mul]).symm
      rw [tropJump_def, sgnRight_pos hx, sgnLeft_pos hx, one_pow, one_mul, one_mul,
        ← Polynomial.eval_sub, ← iterate_map_sub Polynomial.derivative,
        eval_iterate_derivative_div_factorial, hdiff]
      have hmap : Polynomial.taylor x (∑ m ∈ Finset.Icc 1 n,
          Polynomial.C (w m x) * (Polynomial.X - Polynomial.C x) ^ m) =
          ∑ m ∈ Finset.Icc 1 n, Polynomial.C (w m x) * Polynomial.X ^ m := by
        rw [map_sum]
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        rw [Polynomial.taylor_apply, Polynomial.mul_comp, Polynomial.C_comp, Polynomial.pow_comp,
          Polynomial.sub_comp, Polynomial.X_comp, Polynomial.C_comp]
        have hsub : Polynomial.X + Polynomial.C x - Polynomial.C x = Polynomial.X := by ring
        rw [hsub]
      rw [hmap, Polynomial.finsetSum_coeff]
      simp only [Polynomial.coeff_C_mul_X_pow]
      rw [Finset.sum_eq_single j (fun m _ hm ↦ ite_eq_right (Ne.symm hm))
        (fun hnot ↦ absurd (Finset.mem_Icc.mpr hj) hnot), ite_eq_left rfl]
  refine ⟨g, ⟨hm, fun x j hj ↦ ?_⟩, hr0, hjumps⟩
  rw [hjumps x j hj]; exact hw_nonneg j hj x

/-- Every `n`-th tropical meromorphic function `f` factors as a tropical quotient `h ⊘ g` of
`n₁`-th and `n₂`-th tropical entire functions (`max n₁ n₂ = n`) having no common `j`-th roots
for `1 ≤ j ≤ n`. -/
theorem tropMeromorphic_div_tropEntire {n : ℕ} {f : ℝ → ℝ} (hf : IsTropicalMeromorphic n f) :
    ∃ (n₁ n₂ : ℕ) (g h : ℝ → ℝ),
      n₁ ≤ n ∧ n₂ ≤ n ∧ max n₁ n₂ = n ∧
        HasExactTropDegree n₁ g ∧ HasExactTropDegree n₂ h ∧
        IsTropicalEntire n₁ g ∧ IsTropicalEntire n₂ h ∧ f = tropDiv h g ∧
        ∀ x : ℝ, ∀ j ∈ Set.Icc 1 n,
          0 ≤ tropJump g j x ∧ 0 ≤ tropJump h j x ∧
            ¬ (0 < tropJump g j x ∧ 0 < tropJump h j x) := by
  let wg : ℕ → ℝ → ℝ := fun j x ↦ max (-tropJump f j x) 0
  let S : Set ℝ := {x : ℝ | ∃ j ∈ Set.Icc 1 n, tropJump f j x ≠ 0}
  have hS : ∀ a b : ℝ, a ≤ b → (S ∩ Set.Icc a b).Finite := fun a b _ ↦
    (finite_tropJump_ne_zero hf a b).subset fun x ⟨hxS, hxIcc⟩ ↦ ⟨hxIcc, hxS⟩
  let c₀ : ℝ := if (rightPoly f 0).coeff n = -1 then 2 else 1
  have hc₀_ne : c₀ ≠ 0 := by dsimp [c₀]; split_ifs <;> norm_num
  have hsum_ne : (rightPoly f 0).coeff n + c₀ ≠ 0 := by
    dsimp [c₀]; split_ifs with h
    · rw [h]; norm_num
    · intro heq; apply h; linarith
  let g₁ : ℝ[X] := Polynomial.C c₀ * Polynomial.X ^ n
  have hg₁_deg : g₁.natDegree = n := by rw [Polynomial.natDegree_C_mul_X_pow n c₀ hc₀_ne]
  obtain ⟨g, hg_ent, hrg0, hgjumps⟩ := exists_tropEntire_with_jumps n wg S hS
    (fun x hx j hj ↦ by
      have h0 : tropJump f j x = 0 := by by_contra hne; exact hx ⟨j, hj, hne⟩
      simp [wg, h0])
    (fun j _ x ↦ le_max_right _ _) g₁ hg₁_deg.le
  let h : ℝ → ℝ := f + g
  have hh_mer : IsTropicalMeromorphic n h := hf.add hg_ent.isTropicalMeromorphic
  have hh_jumps : ∀ x : ℝ, ∀ j ∈ Set.Icc 1 n, tropJump h j x = max (tropJump f j x) 0 := by
    intro x j hj
    rw [tropJump_add hf hg_ent.isTropicalMeromorphic, hgjumps x j hj]
    dsimp [wg]
    rcases le_total (tropJump f j x) 0 with hle | hge
    · rw [max_eq_left (neg_nonneg.mpr hle), max_eq_right hle]; ring
    · rw [max_eq_right (neg_nonpos.mpr hge), max_eq_left hge, add_zero]
  have hh_ent : IsTropicalEntire n h := ⟨hh_mer, fun x j hj ↦ by
    rw [hh_jumps x j hj]; exact le_max_right _ _⟩
  have hrh0_deg : (rightPoly h 0).natDegree = n := by
    have hr_eq : rightPoly h 0 = rightPoly f 0 + g₁ := by
      rw [rightPoly_add hf hg_ent.isTropicalMeromorphic, hrg0]
    refine Polynomial.natDegree_eq_of_le_of_coeff_ne_zero ?_ ?_
    · rw [hr_eq]; exact (Polynomial.natDegree_add_le _ _).trans
        (max_le (rightPoly_natDegree_le hf 0) hg₁_deg.le)
    · rw [hr_eq, Polynomial.coeff_add]
      simpa [g₁, Polynomial.coeff_C_mul_X_pow] using hsum_ne
  refine ⟨n, n, g, h, le_rfl, le_rfl, max_self n,
    ⟨hg_ent.isTropicalMeromorphic, 0, hrg0 ▸ hg₁_deg⟩, ⟨hh_mer, 0, hrh0_deg⟩,
    hg_ent, hh_ent, ?_, fun x j hj ↦ ?_⟩
  · ext x; simp [tropDiv_apply, h]
  · refine ⟨hg_ent.tropJump_nonneg x hj, hh_ent.tropJump_nonneg x hj, ?_⟩
    rw [hgjumps x j hj, hh_jumps x j hj]
    rintro ⟨h1, h2⟩
    dsimp [wg] at h1
    rcases le_total (tropJump f j x) 0 with hle | hge
    · rw [max_eq_right hle] at h2; linarith
    · rw [max_eq_right (neg_nonpos.mpr hge)] at h1; linarith

end Papers.arxiv_2602_03500
