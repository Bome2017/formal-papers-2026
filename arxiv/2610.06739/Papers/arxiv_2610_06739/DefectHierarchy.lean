module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Masoud Gharahi, Diego Ponterio, "Symmetric
   Grassmann Formulas: Monotone Dimension-Defect Hierarchies", arXiv:2610.06739,
   https://arxiv.org/abs/2610.06739v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.DirectSum.Module
public import Mathlib.Data.List.TFAE
public import Mathlib.Order.SupIndep
public import Papers.arxiv_2610_06739.GrassmannFormulas
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.TFAE

/-!
# Graded Dimension-Defect Hierarchy and Common-Core Rigidity

This module formalizes Section 4 through Common-Core Rigidity of Gharahi and Ponterio
(`arXiv:2610.06739v1`), proving the exact graded defect decomposition, random-ordering expected
overlap identity, monotonicity of the graded defects, endpoint defect bounds, the five-way
direct-sum criterion, local and quotient formulas for successive defect gaps, exact remainder
identities for both endpoint bounds, and the six-way common-core rigidity theorem. All results
hold under standard Lean axioms.

## Source correspondence

- Source: Masoud Gharahi, Diego Ponterio, *Symmetric Grassmann Formulas: Monotone
  Dimension-Defect Hierarchies*, `arXiv:2610.06739v1`
  (`Sym-Grassmann.tex`), Section 4 and
  Subsection 4.1: `\label{cor:defect-decomposition}`,
  and `\label{thm:common-core}`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2610_06739

universe u v

open scoped BigOperators

section Combinatorics

private theorem card_erase_univ {n : ℕ} (i : Fin n) : (Finset.univ.erase i).card = n - 1 := by
  rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]

private theorem Icc_succ_eq_insert {m : ℕ} (hm : 2 ≤ m) :
    Finset.Icc 2 (m + 1) = insert (m + 1) (Finset.Icc 2 m) := by
  ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega

private theorem Icc_eq_insert_pred {m : ℕ} (hm : 2 ≤ m) :
    Finset.Icc 2 m = insert m (Finset.Icc 2 (m - 1)) := by
  ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega

private theorem sum_powersetCard_erase_eq {n k : ℕ} (hk : 1 ≤ k)
    (g : Fin n → Finset (Fin n) → ℝ) :
    (∑ T ∈ (Finset.univ : Finset (Fin n)).powersetCard k, ∑ i ∈ T, g i (T.erase i)) =
      ∑ i : Fin n, ∑ S ∈ (Finset.univ.erase i).powersetCard (k - 1), g i S := by
  rw [Finset.sum_sigma' (s := (Finset.univ : Finset (Fin n)).powersetCard k) (t := fun T ↦ T)
      (f := fun T i ↦ g i (T.erase i)), Finset.sum_sigma' (s := Finset.univ)
      (t := fun i ↦ (Finset.univ.erase i).powersetCard (k - 1)) (f := fun i S ↦ g i S)]
  refine Finset.sum_nbij' (fun p ↦ ⟨p.2, p.1.erase p.2⟩) (fun q ↦ ⟨insert q.1 q.2, q.1⟩)
    (fun p hp ↦ ?_) (fun q hq ↦ ?_) (fun p hp ↦ ?_) (fun q hq ↦ ?_) (fun _ _ ↦ rfl)
  · rcases Finset.mem_sigma.mp hp with ⟨hT, hi⟩
    exact Finset.mem_sigma.mpr ⟨Finset.mem_univ _, Finset.mem_powersetCard.mpr
      ⟨fun x hx ↦ Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hx).1, Finset.mem_univ _⟩,
       by rw [Finset.card_erase_of_mem hi, (Finset.mem_powersetCard.mp hT).2]⟩⟩
  · rcases Finset.mem_powersetCard.mp (Finset.mem_sigma.mp hq).2 with ⟨hSub, hcard⟩
    have hnot : q.1 ∉ q.2 := fun h ↦ (Finset.mem_erase.mp (hSub h)).1 rfl
    exact Finset.mem_sigma.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,
      by rw [Finset.card_insert_of_notMem hnot, hcard]; omega⟩, Finset.mem_insert_self _ _⟩
  · exact Sigma.ext (Finset.insert_erase (Finset.mem_sigma.mp hp).2) (heq_of_eq rfl)
  · have hnot : q.1 ∉ q.2 := fun h ↦
      (Finset.mem_erase.mp ((Finset.mem_powersetCard.mp (Finset.mem_sigma.mp hq).2).1 h)).1 rfl
    exact Sigma.ext rfl (heq_of_eq (Finset.erase_insert hnot))

private theorem sum_powersetCard_sdiff_insert {α : Type*} [DecidableEq α] (U : Finset α) (s : ℕ)
    (f : Finset α → ℝ) : (∑ S ∈ U.powersetCard s, ∑ j ∈ U \ S, f (insert j S)) =
      ((s + 1 : ℕ) : ℝ) * ∑ T ∈ U.powersetCard (s + 1), f T := by
  rw [Finset.mul_sum, show (∑ T ∈ U.powersetCard (s + 1), ((s + 1 : ℕ) : ℝ) * f T) =
      ∑ T ∈ U.powersetCard (s + 1), ∑ _j ∈ T, f T from Finset.sum_congr rfl fun T hT ↦ by
        rw [Finset.sum_const, (Finset.mem_powersetCard.mp hT).2, nsmul_eq_mul],
    Finset.sum_sigma' (f := fun S j ↦ f (insert j S)),
    Finset.sum_sigma' (f := fun T _j ↦ f T)]
  refine Finset.sum_nbij' (fun p ↦ ⟨insert p.2 p.1, p.2⟩) (fun q ↦ ⟨q.1.erase q.2, q.2⟩)
    (fun p hp ↦ ?_) (fun q hq ↦ ?_) (fun p hp ↦ ?_) (fun q hq ↦ ?_) (fun _ _ ↦ rfl)
  · rcases Finset.mem_sigma.mp hp with ⟨hS, hj⟩
    rcases Finset.mem_powersetCard.mp hS with ⟨hSU, hSc⟩
    rcases Finset.mem_sdiff.mp hj with ⟨hjU, hjS⟩
    exact Finset.mem_sigma.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.insert_subset_iff.mpr
      ⟨hjU, hSU⟩, by rw [Finset.card_insert_of_notMem hjS, hSc]⟩, Finset.mem_insert_self _ _⟩
  · rcases Finset.mem_sigma.mp hq with ⟨hT, hj⟩
    rcases Finset.mem_powersetCard.mp hT with ⟨hTU, hTc⟩
    exact Finset.mem_sigma.mpr ⟨Finset.mem_powersetCard.mpr ⟨(Finset.erase_subset _ _).trans hTU,
      by rw [Finset.card_erase_of_mem hj, hTc]; omega⟩,
      Finset.mem_sdiff.mpr ⟨hTU hj, Finset.notMem_erase _ _⟩⟩
  · exact Sigma.ext (Finset.erase_insert (Finset.mem_sdiff.mp (Finset.mem_sigma.mp hp).2).2)
      (heq_of_eq rfl)
  · exact Sigma.ext (Finset.insert_erase (Finset.mem_sigma.mp hq).2) (heq_of_eq rfl)

private theorem sum_powersetCard_sdiff_const {α : Type*} [DecidableEq α] (U : Finset α) (s : ℕ)
    (f : Finset α → ℝ) : (∑ S ∈ U.powersetCard s, ∑ _j ∈ U \ S, f S) =
      ((U.card - s : ℕ) : ℝ) * ∑ S ∈ U.powersetCard s, f S := by
  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun S hS ↦ ?_
  rcases Finset.mem_powersetCard.mp hS with ⟨hSU, hSc⟩
  rw [Finset.sum_const, Finset.card_sdiff_of_subset hSU, hSc, nsmul_eq_mul]

private theorem sum_offDiag_eq_two_mul_lt {α : Type*} [LinearOrder α] [DecidableEq α]
    (A : Finset α) (g : α → α → ℝ) (hcomm : ∀ a b, g a b = g b a) :
    (∑ a ∈ A, ∑ b ∈ A.erase a, g a b) = 2 * ∑ a ∈ A, ∑ b ∈ A.filter (a < ·), g a b := by
  have hsplit (a : α) (_ : a ∈ A) : (∑ b ∈ A.erase a, g a b) =
      (∑ b ∈ A.filter (a < ·), g a b) + ∑ b ∈ A.filter (· < a), g a b := by
    rw [← Finset.sum_union (Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ lt_asymm h1 h2)]
    refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext b; simp only [Finset.mem_erase, Finset.mem_union, Finset.mem_filter]
    exact ⟨fun ⟨hba, hbA⟩ ↦ (lt_or_gt_of_ne hba).elim (fun h ↦ Or.inr ⟨hbA, h⟩)
      (fun h ↦ Or.inl ⟨hbA, h⟩), fun h ↦ h.elim (fun ⟨hbA, hlt⟩ ↦ ⟨ne_of_gt hlt, hbA⟩)
      (fun ⟨hbA, hgt⟩ ↦ ⟨ne_of_lt hgt, hbA⟩)⟩
  rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib, two_mul]; congr 1
  simp_rw [Finset.sum_filter]; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun a _ ↦ by
    split_ifs <;> simp [hcomm]

private theorem choose_succ_mul_real (m s : ℕ) :
    ((m - s : ℕ) : ℝ) * (m.choose s : ℝ) = ((s + 1 : ℕ) : ℝ) * (m.choose (s + 1) : ℝ) := by
  exact_mod_cast (by have h := Nat.choose_succ_right_eq m s; linarith :
    (m - s) * m.choose s = (s + 1) * m.choose (s + 1))

private theorem sum_Icc_two_const {n : ℕ} (hn : 2 ≤ n) (c : ℝ) :
    ∑ _k ∈ Finset.Icc 2 n, c = ((n : ℝ) - 1) * c := by
  rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul, show n + 1 - 2 = n - 1 by omega,
    Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]

private theorem sum_Icc_eq_lower_gap (a : ℕ → ℝ) {n : ℕ} (hn : 2 ≤ n) :
    (∑ k ∈ Finset.Icc 2 n, a k) = ((n : ℝ) - 1) * a 2 +
      ∑ k ∈ Finset.Icc 2 (n - 1), ((n - k : ℕ) : ℝ) * (a (k + 1) - a k) := by
  have htel : ∀ m, 2 ≤ m → a m = a 2 + ∑ k ∈ Finset.Icc 2 (m - 1), (a (k + 1) - a k) := by
    intro m hm; induction m, hm using Nat.le_induction with
    | base => simp
    | succ m hm ih =>
      rw [Nat.add_sub_cancel, Icc_eq_insert_pred hm,
        Finset.sum_insert (by simp only [Finset.mem_Icc]; omega)]; linarith
  induction n, hn using Nat.le_induction with
  | base => simp; ring
  | succ m hm ih =>
    rw [Icc_succ_eq_insert hm, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega), ih,
      htel (m + 1) (by omega), Nat.add_sub_cancel, Icc_eq_insert_pred hm,
      Finset.sum_insert (by simp only [Finset.mem_Icc]; omega),
      Finset.sum_insert (by simp only [Finset.mem_Icc]; omega)]
    have hadd : (∑ k ∈ Finset.Icc 2 (m - 1), ((m - k : ℕ) : ℝ) * (a (k + 1) - a k)) +
        (∑ k ∈ Finset.Icc 2 (m - 1), (a (k + 1) - a k)) =
        ∑ k ∈ Finset.Icc 2 (m - 1), ((m + 1 - k : ℕ) : ℝ) * (a (k + 1) - a k) := by
      rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hc : ((m + 1 - k : ℕ) : ℝ) = ((m - k : ℕ) : ℝ) + 1 := by
        exact_mod_cast (by have := (Finset.mem_Icc.mp hk).2; omega : m + 1 - k = (m - k) + 1)
      rw [hc]; ring
    rw [show ((m + 1 - m : ℕ) : ℝ) = 1 by norm_num, Nat.cast_add, Nat.cast_one]; linarith

private theorem sum_Icc_eq_upper_gap (a : ℕ → ℝ) {n : ℕ} (hn : 2 ≤ n) :
    (∑ k ∈ Finset.Icc 2 n, a k) = ((n : ℝ) - 1) * a n -
      ∑ k ∈ Finset.Icc 2 (n - 1), ((k - 1 : ℕ) : ℝ) * (a (k + 1) - a k) := by
  induction n, hn using Nat.le_induction with
  | base => simp; ring
  | succ m hm ih =>
    rw [Icc_succ_eq_insert hm, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega), ih,
      Nat.add_sub_cancel, Icc_eq_insert_pred hm,
      Finset.sum_insert (by simp only [Finset.mem_Icc]; omega),
      Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one, Nat.cast_add, Nat.cast_one]; ring

end Combinatorics

section DefectHierarchy

variable {𝔽 : Type u} {V : Type v} [Field 𝔽] [AddCommGroup V] [Module 𝔽 V]

private theorem map_mkQ_inf_eq_bot_iff {U A B : Submodule 𝔽 V} (hUA : U ≤ A) (hUB : U ≤ B) :
    A.map U.mkQ ⊓ B.map U.mkQ = ⊥ ↔ A ⊓ B = U := by
  refine ⟨fun h ↦ le_antisymm (fun x hx ↦ ?_) (le_inf hUA hUB), fun h ↦ eq_bot_iff.mpr ?_⟩
  · have hmem : U.mkQ x ∈ A.map U.mkQ ⊓ B.map U.mkQ :=
      ⟨Submodule.mem_map_of_mem hx.1, Submodule.mem_map_of_mem hx.2⟩
    rwa [h, Submodule.mem_bot, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at hmem
  · rintro y ⟨⟨a, ha, rfl⟩, ⟨b, hb, hba⟩⟩
    have hsub : a - b ∈ U := by
      rw [← Submodule.Quotient.mk_eq_zero, ← Submodule.mkQ_apply, map_sub]
      exact sub_eq_zero.mpr hba.symm
    have haB : a ∈ B := by simpa [add_sub_cancel] using Submodule.add_mem B hb (hUB hsub)
    have haU : a ∈ U := h ▸ (⟨ha, haB⟩ : a ∈ A ⊓ B)
    rw [Submodule.mem_bot, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]; exact haU

private theorem mem_biSup_exists_sum {n : ℕ} (U : Fin n → Submodule 𝔽 V) (S : Finset (Fin n))
    {x : V} (hx : x ∈ ⨆ i ∈ S, U i) :
    ∃ u : Fin n → V, (∀ i, u i ∈ U i) ∧ ∑ i ∈ S, u i = x := by
  classical
  induction S using Finset.induction_on generalizing x with
  | empty =>
    simp only [Finset.notMem_empty, iSup_false, iSup_bot, Submodule.mem_bot] at hx
    exact ⟨0, fun _ ↦ Submodule.zero_mem _, by simp [hx]⟩
  | insert a T haT ih =>
    rw [Finset.iSup_insert, Submodule.mem_sup] at hx; rcases hx with ⟨y, hy, z, hz, rfl⟩
    obtain ⟨u, hu, hsum⟩ := ih hz
    refine ⟨Function.update u a y, fun i ↦ by by_cases hia : i = a <;> simp_all, ?_⟩
    rw [Finset.sum_insert haT, Function.update_self, ← hsum]
    exact congrArg (y + ·) (Finset.sum_congr rfl fun i hi ↦
      Function.update_of_ne (fun h : i = a ↦ haT (h ▸ hi)) _ _)

private theorem commonCore_le_properSum {n : ℕ} (hn : 2 ≤ n) (Vfam : Fin n → Submodule 𝔽 V)
    (i : Fin n) : commonCore Vfam ≤ properSum Vfam i := by
  have hne : (Finset.univ.erase i).Nonempty := Finset.card_pos.mp (by rw [card_erase_univ]; omega)
  rcases hne with ⟨j, hj⟩; rw [commonCore_eq, properSum_eq]
  exact (iInf_le Vfam j).trans (le_subspaceSum_of_mem Vfam hj)

private noncomputable def avgOverlap {n : ℕ} (Vfam : Fin n → Submodule 𝔽 V)
    (i : Fin n) (s : ℕ) : ℝ :=
  (((n - 1).choose s : ℝ))⁻¹ *
    ∑ S ∈ (Finset.univ.erase i).powersetCard s,
      (Module.finrank 𝔽 ↥(Vfam i ⊓ subspaceSum Vfam S) : ℝ)

private theorem gradedDefect_eq_avg_avgOverlap {n k : ℕ} (hk1 : 1 ≤ k)
    (Vfam : Fin n → Submodule 𝔽 V) :
    gradedDefect Vfam k = (n : ℝ)⁻¹ * ∑ i : Fin n, avgOverlap Vfam i (k - 1) := by
  rw [gradedDefect_eq, sum_powersetCard_erase_eq hk1
    (g := fun i S ↦ (Module.finrank 𝔽 ↥(Vfam i ⊓ subspaceSum Vfam S) : ℝ)),
    grassmannCoeff_eq_inv_mul_choose_pred hk1, mul_inv, mul_assoc, Finset.mul_sum]; rfl

private theorem avgOverlap_one {n : ℕ} (Vfam : Fin n → Submodule 𝔽 V) (i : Fin n) :
    avgOverlap Vfam i 1 = (((n - 1 : ℕ) : ℝ))⁻¹ *
      ∑ j ∈ Finset.univ.erase i, (Module.finrank 𝔽 ↥(Vfam i ⊓ Vfam j) : ℝ) := by
  dsimp only [avgOverlap]; rw [Nat.choose_one_right, Finset.powersetCard_one, Finset.sum_map]
  exact congrArg _ (Finset.sum_congr rfl fun j _ ↦ by
    change (Module.finrank 𝔽 ↥(Vfam i ⊓ subspaceSum Vfam {j}) : ℝ) = _
    rw [subspaceSum_singleton])

private theorem avgOverlap_pred {n : ℕ} (Vfam : Fin n → Submodule 𝔽 V) (i : Fin n) :
    avgOverlap Vfam i (n - 1) = (Module.finrank 𝔽 ↥(Vfam i ⊓ properSum Vfam i) : ℝ) := by
  dsimp only [avgOverlap]; have hc := card_erase_univ i
  rw [← hc, Finset.powersetCard_self, Finset.sum_singleton, hc, Nat.choose_self, Nat.cast_one,
    inv_one, one_mul, properSum_eq]

private theorem avgOverlap_sub_double_count {n : ℕ} (Vfam : Fin n → Submodule 𝔽 V)
    (i : Fin n) {s : ℕ} (hs : s + 1 ≤ n - 1) :
    (∑ S ∈ (Finset.univ.erase i).powersetCard s, ∑ j ∈ (Finset.univ.erase i) \ S,
        ((Module.finrank 𝔽 ↥(Vfam i ⊓ (Vfam j ⊔ subspaceSum Vfam S)) : ℝ) -
          (Module.finrank 𝔽 ↥(Vfam i ⊓ subspaceSum Vfam S) : ℝ))) =
      ((n - 1 - s : ℕ) : ℝ) * ((n - 1).choose s : ℝ) *
        (avgOverlap Vfam i (s + 1) - avgOverlap Vfam i s) := by
  classical
  let f : Finset (Fin n) → ℝ := fun S ↦ (Module.finrank 𝔽 ↥(Vfam i ⊓ subspaceSum Vfam S) : ℝ)
  have hsplit : (∑ S ∈ (Finset.univ.erase i).powersetCard s, ∑ j ∈ (Finset.univ.erase i) \ S,
        ((Module.finrank 𝔽 ↥(Vfam i ⊓ (Vfam j ⊔ subspaceSum Vfam S)) : ℝ) -
          (Module.finrank 𝔽 ↥(Vfam i ⊓ subspaceSum Vfam S) : ℝ))) =
      (∑ S ∈ (Finset.univ.erase i).powersetCard s, ∑ j ∈ (Finset.univ.erase i) \ S,
          f (insert j S)) -
        (∑ S ∈ (Finset.univ.erase i).powersetCard s, ∑ _j ∈ (Finset.univ.erase i) \ S, f S) := by
    simp_rw [Finset.sum_sub_distrib]; congr 1
    exact Finset.sum_congr rfl fun S _ ↦ Finset.sum_congr rfl fun j _ ↦ by
      dsimp only [f]; rw [subspaceSum_insert]
  have hsum1 : ∑ S ∈ (Finset.univ.erase i).powersetCard s, f S =
      ((n - 1).choose s : ℝ) * avgOverlap Vfam i s := by
    dsimp only [avgOverlap, f]
    field_simp [Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega : s ≤ n - 1)).ne']
  have hsum2 : ∑ T ∈ (Finset.univ.erase i).powersetCard (s + 1), f T =
      ((n - 1).choose (s + 1) : ℝ) * avgOverlap Vfam i (s + 1) := by
    dsimp only [avgOverlap, f]; field_simp [Nat.cast_ne_zero.mpr (Nat.choose_pos hs).ne']
  rw [hsplit, sum_powersetCard_sdiff_insert, sum_powersetCard_sdiff_const, card_erase_univ, hsum1,
    hsum2, ← mul_assoc, ← choose_succ_mul_real (n - 1) s]; ring

/-- Each graded interaction defect `gradedDefect Vfam k` is nonnegative. -/
theorem gradedDefect_nonneg {n : ℕ} (Vfam : Fin n → Submodule 𝔽 V) (k : ℕ) :
    0 ≤ gradedDefect Vfam k := by
  rw [gradedDefect_eq]
  exact mul_nonneg (grassmannCoeff_nonneg n k)
    (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _)

/-- Every family of subspaces satisfies `iSupIndep Vfam` iff the pulled-back family in
`⨆ j, Vfam j` is an internal direct sum. -/
theorem iSupIndep_iff_isInternal_comap {n : ℕ} (Vfam : Fin n → Submodule 𝔽 V) :
    iSupIndep Vfam ↔ DirectSum.IsInternal (fun i ↦ (Vfam i).comap (⨆ j, Vfam j).subtype) := by
  let W := ⨆ j, Vfam j
  let Wfam : Fin n → Submodule 𝔽 W := fun i ↦ (Vfam i).comap W.subtype
  have hmap (i : Fin n) : (Wfam i).map W.subtype = Vfam i :=
    Submodule.map_comap_eq_of_le (by simpa [W] using le_iSup Vfam i)
  have hmap_sup (i : Fin n) :
      (⨆ (j : Fin n) (_ : j ≠ i), Wfam j).map W.subtype = ⨆ (j : Fin n) (_ : j ≠ i), Vfam j := by
    simp only [Submodule.map_iSup, hmap]
  have htop : (⨆ i, Wfam i) = ⊤ := by
    apply Submodule.map_injective_of_injective W.injective_subtype
    rw [Submodule.map_iSup, Submodule.map_top, Submodule.range_subtype]; simp_rw [hmap]; rfl
  rw [DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top]
  refine ⟨fun h ↦ ⟨fun i ↦ Submodule.disjoint_def.mpr fun x hx1 hx2 ↦
      Subtype.ext (Submodule.disjoint_def.mp (h i) x hx1
        (hmap_sup i ▸ Submodule.mem_map_of_mem hx2)), htop⟩,
    fun h i ↦ Submodule.disjoint_def.mpr fun x hx1 hx2 ↦ ?_⟩
  let x' : W := ⟨x, le_iSup Vfam i hx1⟩
  rcases (hmap_sup i).symm ▸ hx2 with ⟨y, hy, hyx⟩
  exact congrArg Subtype.val
    (Submodule.disjoint_def.mp (h.1 i) x' hx1 ((Subtype.ext hyx : y = x') ▸ hy))

/-- Vanishing of every `Vfam i ⊓ properSum Vfam i` is equivalent to `iSupIndep Vfam`. -/
theorem inf_properSum_eq_bot_iff_iSupIndep {n : ℕ} (Vfam : Fin n → Submodule 𝔽 V) :
    (∀ i : Fin n, Vfam i ⊓ properSum Vfam i = ⊥) ↔ iSupIndep Vfam := by
  have hprop (i : Fin n) : properSum Vfam i = ⨆ (j : Fin n) (_ : j ≠ i), Vfam j := by
    rw [properSum_eq, subspaceSum_eq_biSup]; simp [Finset.mem_erase]
  simp_rw [hprop, ← disjoint_iff]; rfl

/-- The second graded defect $A_2$ equals the average pairwise intersection dimension $p$. -/
theorem gradedDefect_two_eq_avgPairwiseInter {n : ℕ} (hn : 2 ≤ n)
    (Vfam : Fin n → Submodule 𝔽 V) : gradedDefect Vfam 2 = avgPairwiseInter Vfam := by
  classical
  rw [gradedDefect_eq_avg_avgOverlap (by decide), avgPairwiseInter_eq]
  simp_rw [show 2 - 1 = 1 from rfl, avgOverlap_one, ← Finset.mul_sum]
  rw [← mul_assoc, sum_offDiag_eq_two_mul_lt Finset.univ
    (fun i j ↦ (Module.finrank 𝔽 ↥(Vfam i ⊓ Vfam j) : ℝ)) (fun i j ↦ by rw [inf_comm])]
  have hfilt (i : Fin n) : (Finset.univ : Finset (Fin n)).filter (i < ·) = Finset.Ioi i := by
    ext j; simp
  simp_rw [hfilt, ← mul_assoc]; congr 1
  have hchoose : ((n : ℝ) * ((n - 1 : ℕ) : ℝ)) = 2 * (n.choose 2 : ℝ) := by
    exact_mod_cast (by
      have h := Nat.choose_two_right n
      have h2 := Nat.mul_div_cancel' (Nat.even_mul_pred_self n).two_dvd
      omega : n * (n - 1) = 2 * n.choose 2)
  rw [← mul_inv, mul_comm _ (2 : ℝ), ← div_eq_mul_inv,
    div_eq_iff (mul_ne_zero (Nat.cast_ne_zero.mpr (by omega)) (Nat.cast_ne_zero.mpr (by omega))),
    eq_inv_mul_iff_mul_eq₀ (Nat.cast_ne_zero.mpr (Nat.choose_pos hn).ne'), mul_comm]
  exact hchoose.symm

/-- The top graded defect $A_n$ equals the average one-versus-all-others overlap $q$. -/
theorem gradedDefect_last_eq_avgAllOthersInter {n : ℕ} (hn : 2 ≤ n)
    (Vfam : Fin n → Submodule 𝔽 V) : gradedDefect Vfam n = avgAllOthersInter Vfam := by
  rw [gradedDefect_eq_avg_avgOverlap (by omega), avgAllOthersInter_eq]; simp_rw [avgOverlap_pred]

/-- Local increment representation of the successive defect gap $B_k$ for $2 \le k \le n - 1$. -/
theorem defectGap_eq_local_sum {n k : ℕ} (hk2 : 2 ≤ k) (hkn : k + 1 ≤ n)
    (Vfam : Fin n → Submodule 𝔽 V) :
    defectGap Vfam k = (grassmannCoeff n k / ((n - k : ℕ) : ℝ)) *
      ∑ i : Fin n, ∑ S ∈ (Finset.univ.erase i).powersetCard (k - 1),
        ∑ j ∈ Finset.univ \ insert i S,
          ((Module.finrank 𝔽 ↥(Vfam i ⊓ (Vfam j ⊔ subspaceSum Vfam S)) : ℝ) -
            (Module.finrank 𝔽 ↥(Vfam i ⊓ subspaceSum Vfam S) : ℝ)) := by
  have hsdiff (i : Fin n) (S : Finset (Fin n)) :
      Finset.univ \ insert i S = (Finset.univ.erase i) \ S := by
    ext j; simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert, Finset.mem_erase,
      true_and, and_true, not_or]
  have hinner (i : Fin n) :
      (∑ S ∈ (Finset.univ.erase i).powersetCard (k - 1), ∑ j ∈ (Finset.univ.erase i) \ S,
          ((Module.finrank 𝔽 ↥(Vfam i ⊓ (Vfam j ⊔ subspaceSum Vfam S)) : ℝ) -
            (Module.finrank 𝔽 ↥(Vfam i ⊓ subspaceSum Vfam S) : ℝ))) =
        ((n - k : ℕ) : ℝ) * ((n - 1).choose (k - 1) : ℝ) *
          (avgOverlap Vfam i k - avgOverlap Vfam i (k - 1)) := by
    have h := avgOverlap_sub_double_count Vfam i (s := k - 1) (by omega)
    rwa [show n - 1 - (k - 1) = n - k by omega, show k - 1 + 1 = k by omega] at h
  simp_rw [hsdiff, hinner, ← Finset.mul_sum]
  rw [defectGap_eq, gradedDefect_eq_avg_avgOverlap (by omega),
    gradedDefect_eq_avg_avgOverlap (by omega), Nat.add_sub_cancel, ← mul_sub,
    ← Finset.sum_sub_distrib, grassmannCoeff_eq_inv_mul_choose_pred (by omega), ← mul_assoc]
  congr 1
  field_simp [Nat.cast_ne_zero.mpr (by omega : n ≠ 0),
    Nat.cast_ne_zero.mpr (by omega : n - k ≠ 0),
    Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega : k - 1 ≤ n - 1)).ne']

/-- Under the common-core condition, every graded defect $A_k$ ($2 \le k \le n$) equals
$\dim(\bigcap_i V_i)$. -/
theorem gradedDefect_eq_finrank_commonCore {n k : ℕ} (hn : 2 ≤ n) (hk2 : 2 ≤ k) (hkn : k ≤ n)
    {Vfam : Fin n → Submodule 𝔽 V} (h : ∀ i, Vfam i ⊓ properSum Vfam i = commonCore Vfam) :
    gradedDefect Vfam k = (Module.finrank 𝔽 ↥(commonCore Vfam) : ℝ) := by
  rw [gradedDefect_eq_avg_avgOverlap (by omega)]
  have havg (i : Fin n) :
      avgOverlap Vfam i (k - 1) = (Module.finrank 𝔽 ↥(commonCore Vfam) : ℝ) := by
    dsimp only [avgOverlap]
    have hterm (S : Finset (Fin n)) (hS : S ∈ (Finset.univ.erase i).powersetCard (k - 1)) :
        Vfam i ⊓ subspaceSum Vfam S = commonCore Vfam := by
      rcases Finset.mem_powersetCard.mp hS with ⟨hsub, hcard⟩
      rcases Finset.card_pos.mp (by omega : 0 < S.card) with ⟨j, hj⟩
      refine le_antisymm ?_ (commonCore_eq Vfam ▸ le_inf (iInf_le Vfam i)
        ((iInf_le Vfam j).trans (le_subspaceSum_of_mem Vfam hj)))
      rw [← h i, properSum_eq]; exact inf_le_inf_left _ (subspaceSum_mono Vfam hsub)
    rw [Finset.sum_congr rfl fun S hS ↦ by rw [hterm S hS], Finset.sum_const,
      Finset.card_powersetCard, card_erase_univ, nsmul_eq_mul, ← mul_assoc,
      inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne'), one_mul]
  simp_rw [havg, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [← mul_assoc, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.zero_lt_two.trans_le hn).ne'),
    one_mul]

variable [FiniteDimensional 𝔽 V]

/-- Exact graded decomposition $\mathrm{def}(V_1,\ldots,V_n) = \sum_{k=2}^n A_k(V_1,\ldots,V_n)$
of the total dimension defect. -/
theorem dimDefect_eq_sum_gradedDefect {n : ℕ} (Vfam : Fin n → Submodule 𝔽 V) :
    dimDefect Vfam = ∑ k ∈ Finset.Icc 2 n, gradedDefect Vfam k := by
  classical
  have hsym := finrank_iSup_eq_symmetric_grassmann Vfam; rw [Finset.sum_sub_distrib] at hsym
  have hdef : dimDefect Vfam =
      ∑ i : Fin n, ∑ S ∈ (Finset.univ.erase i).powerset.filter Finset.Nonempty,
        grassmannCoeff n (S.card + 1) *
          (Module.finrank 𝔽 ↥(Vfam i ⊓ subspaceSum Vfam S) : ℝ) := by rw [dimDefect_eq]; linarith
  have hrhs : (∑ k ∈ Finset.Icc 2 n, gradedDefect Vfam k) =
      ∑ i : Fin n, ∑ k ∈ Finset.Icc 2 n, ∑ S ∈ (Finset.univ.erase i).powersetCard (k - 1),
        grassmannCoeff n k * (Module.finrank 𝔽 ↥(Vfam i ⊓ subspaceSum Vfam S) : ℝ) := by
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [gradedDefect_eq, sum_powersetCard_erase_eq (Nat.le_of_succ_le (Finset.mem_Icc.mp hk).1)
      (g := fun i S ↦ (Module.finrank 𝔽 ↥(Vfam i ⊓ subspaceSum Vfam S) : ℝ)), Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.mul_sum _ _ _
  rw [hdef, hrhs]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun S ↦ S.card + 1) (t := Finset.Icc 2 n)]
  · refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk2 : 2 ≤ k := (Finset.mem_Icc.mp hk).1
    rw [show ((Finset.univ.erase i).powerset.filter Finset.Nonempty).filter
        (fun S ↦ S.card + 1 = k) = (Finset.univ.erase i).powersetCard (k - 1) by
      ext S; simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_powersetCard]
      exact ⟨fun ⟨⟨hsub, _⟩, hc⟩ ↦ ⟨hsub, by omega⟩,
        fun ⟨hsub, hc⟩ ↦ ⟨⟨hsub, Finset.card_pos.mp (by omega)⟩, by omega⟩⟩]
    exact Finset.sum_congr rfl fun S hS ↦ by
      rw [show S.card + 1 = k by have := (Finset.mem_powersetCard.mp hS).2; omega]
  · intro S hS; rcases Finset.mem_filter.mp hS with ⟨hSpow, hSpos⟩
    have h1 : 1 ≤ S.card := hSpos.card_pos
    have h2 : S.card ≤ n - 1 := by
      have := Finset.card_le_card (Finset.mem_powerset.mp hSpow); rwa [card_erase_univ] at this
    have hn1 : 1 ≤ n := Fin.pos i
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩

/-- The total dimension defect equals the expected total overlap over uniformly random
orderings. -/
theorem dimDefect_eq_perm_avg_overlap {n : ℕ} (Vfam : Fin n → Submodule 𝔽 V) :
    dimDefect Vfam = (n.factorial : ℝ)⁻¹ * ∑ π : Equiv.Perm (Fin n),
      ∑ i : Fin n, (Module.finrank 𝔽 ↥(Vfam i ⊓ subspaceSum Vfam (predSet π i)) : ℝ) := by
  have hpi (π : Equiv.Perm (Fin n)) :
      ∑ i : Fin n, (Module.finrank 𝔽 ↥(Vfam i ⊓ subspaceSum Vfam (predSet π i)) : ℝ) =
        dimDefect Vfam := by
    have h := finrank_iSup_eq_sum_predSet_real Vfam π; rw [dimDefect_eq]; linarith
  simp_rw [hpi, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
    nsmul_eq_mul]
  field_simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)]

private theorem avgOverlap_le_succ {n : ℕ} (Vfam : Fin n → Submodule 𝔽 V)
    (i : Fin n) {s : ℕ} (hs : s + 1 ≤ n - 1) :
    avgOverlap Vfam i s ≤ avgOverlap Vfam i (s + 1) := by
  have hnn : 0 ≤ ((n - 1 - s : ℕ) : ℝ) * ((n - 1).choose s : ℝ) *
      (avgOverlap Vfam i (s + 1) - avgOverlap Vfam i s) := by
    rw [← avgOverlap_sub_double_count Vfam i hs]
    exact Finset.sum_nonneg fun S _ ↦ Finset.sum_nonneg fun j _ ↦ sub_nonneg.mpr
      (Nat.cast_le.mpr (Submodule.finrank_mono (inf_le_inf_left _ le_sup_right)))
  have hpos : 0 < ((n - 1 - s : ℕ) : ℝ) * ((n - 1).choose s : ℝ) :=
    mul_pos (Nat.cast_pos.mpr (by omega)) (Nat.cast_pos.mpr (Nat.choose_pos (by omega)))
  linarith [nonneg_of_mul_nonneg_right hnn hpos]

private theorem avgOverlap_mono {n : ℕ} (Vfam : Fin n → Submodule 𝔽 V) (i : Fin n)
    {s t : ℕ} (hst : s ≤ t) (ht : t ≤ n - 1) : avgOverlap Vfam i s ≤ avgOverlap Vfam i t := by
  induction t, hst using Nat.le_induction with
  | base => exact le_rfl
  | succ m _ ih => exact (ih (by omega)).trans (avgOverlap_le_succ Vfam i ht)

/-- Adjacent monotonicity $A_k \le A_{k+1}$ of the graded dimension defects for $2 \le k < n$. -/
theorem gradedDefect_le_succ {n k : ℕ} (Vfam : Fin n → Submodule 𝔽 V)
    (hk2 : 2 ≤ k) (hkn : k + 1 ≤ n) : gradedDefect Vfam k ≤ gradedDefect Vfam (k + 1) := by
  rw [gradedDefect_eq_avg_avgOverlap (by omega), gradedDefect_eq_avg_avgOverlap (by omega),
    Nat.add_sub_cancel]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ ?_) (by positivity)
  have h := avgOverlap_le_succ Vfam i (s := k - 1) (by omega)
  rwa [show k - 1 + 1 = k by omega] at h

/-- Monotonicity $A_j \le A_k$ of the graded dimension defects for $2 \le j \le k \le n$. -/
theorem gradedDefect_mono {n : ℕ} (Vfam : Fin n → Submodule 𝔽 V) {j k : ℕ}
    (hj : 2 ≤ j) (hjk : j ≤ k) (hkn : k ≤ n) : gradedDefect Vfam j ≤ gradedDefect Vfam k := by
  induction k, hjk using Nat.le_induction with
  | base => exact le_rfl
  | succ m hjm ih => exact (ih (by omega)).trans (gradedDefect_le_succ Vfam (by omega) hkn)

/-- Nonnegativity of the successive defect gap $B_k = A_{k+1} - A_k$ for $2 \le k < n$. -/
theorem defectGap_nonneg {n k : ℕ} (Vfam : Fin n → Submodule 𝔽 V)
    (hk2 : 2 ≤ k) (hkn : k + 1 ≤ n) : 0 ≤ defectGap Vfam k := by
  rw [defectGap_eq, sub_nonneg]; exact gradedDefect_le_succ Vfam hk2 hkn

/-- Lower endpoint bound $(n - 1) p \le \mathrm{def}(V_1,\ldots,V_n)$. -/
theorem mul_avgPairwiseInter_le_dimDefect {n : ℕ} (hn : 2 ≤ n)
    (Vfam : Fin n → Submodule 𝔽 V) : ((n : ℝ) - 1) * avgPairwiseInter Vfam ≤ dimDefect Vfam := by
  rw [dimDefect_eq_sum_gradedDefect, ← gradedDefect_two_eq_avgPairwiseInter hn,
    ← sum_Icc_two_const hn]
  exact Finset.sum_le_sum fun k hk ↦
    gradedDefect_mono Vfam le_rfl (Finset.mem_Icc.mp hk).1 (Finset.mem_Icc.mp hk).2

/-- Upper endpoint bound $\mathrm{def}(V_1,\ldots,V_n) \le (n - 1) q$. -/
theorem dimDefect_le_mul_avgAllOthersInter {n : ℕ} (hn : 2 ≤ n)
    (Vfam : Fin n → Submodule 𝔽 V) : dimDefect Vfam ≤ ((n : ℝ) - 1) * avgAllOthersInter Vfam := by
  rw [dimDefect_eq_sum_gradedDefect, ← gradedDefect_last_eq_avgAllOthersInter hn,
    ← sum_Icc_two_const hn]
  exact Finset.sum_le_sum fun k hk ↦
    gradedDefect_mono Vfam (Finset.mem_Icc.mp hk).1 (Finset.mem_Icc.mp hk).2 le_rfl

/-- Five-way direct-sum criterion characterizing internal direct sums via dimension additivity,
vanishing graded defects, vanishing top graded defect, and disjointness from proper sums. -/
theorem direct_sum_tfae {n : ℕ} (hn : 2 ≤ n) (Vfam : Fin n → Submodule 𝔽 V) :
    List.TFAE
      [ Module.finrank 𝔽 ↥(⨆ i, Vfam i) = ∑ i : Fin n, Module.finrank 𝔽 ↥(Vfam i),
        ∀ k, 2 ≤ k → k ≤ n → gradedDefect Vfam k = 0,
        gradedDefect Vfam n = 0,
        ∀ i : Fin n, Vfam i ⊓ properSum Vfam i = ⊥,
        iSupIndep Vfam ] := by
  tfae_have 1 → 2 := fun h k hk2 hkn ↦
    (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ gradedDefect_nonneg Vfam j).mp
      (by rw [← dimDefect_eq_sum_gradedDefect, dimDefect_eq, h, Nat.cast_sum, sub_self]) k
      (Finset.mem_Icc.mpr ⟨hk2, hkn⟩)
  tfae_have 2 → 3 := fun h ↦ h n hn le_rfl
  tfae_have 3 → 2 := fun h k hk2 hkn ↦
    le_antisymm ((gradedDefect_mono Vfam hk2 hkn le_rfl).trans_eq h) (gradedDefect_nonneg Vfam k)
  tfae_have 2 → 1 := fun h ↦ by
    have hdef : dimDefect Vfam = 0 := by
      rw [dimDefect_eq_sum_gradedDefect]
      exact Finset.sum_eq_zero fun k hk ↦ h k (Finset.mem_Icc.mp hk).1 (Finset.mem_Icc.mp hk).2
    rw [dimDefect_eq, sub_eq_zero] at hdef
    exact (Nat.cast_inj (R := ℝ)).mp (by rw [Nat.cast_sum]; exact hdef.symm)
  tfae_have 3 ↔ 4 := by
    rw [gradedDefect_last_eq_avgAllOthersInter hn, avgAllOthersInter_eq, mul_eq_zero,
      inv_eq_zero, Nat.cast_eq_zero]
    simp only [show n ≠ 0 by omega, false_or]
    rw [Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ Nat.cast_nonneg _]
    simp only [Finset.mem_univ, forall_const, Nat.cast_eq_zero, Submodule.finrank_eq_zero]
  tfae_have 4 ↔ 5 := inf_properSum_eq_bot_iff_iSupIndep Vfam
  tfae_finish

/-- Dimension additivity holds iff the subspace family is independent (`iSupIndep`). -/
theorem finrank_iSup_eq_sum_iff_iSupIndep {n : ℕ} (hn : 2 ≤ n) (Vfam : Fin n → Submodule 𝔽 V) :
    Module.finrank 𝔽 ↥(⨆ i, Vfam i) = ∑ i : Fin n, Module.finrank 𝔽 ↥(Vfam i) ↔
      iSupIndep Vfam := (direct_sum_tfae hn Vfam).out 1 5

/-- Dimension additivity holds iff all graded defects $A_k$ ($2 \le k \le n$) vanish. -/
theorem finrank_iSup_eq_sum_iff_gradedDefect_eq_zero {n : ℕ} (hn : 2 ≤ n)
    (Vfam : Fin n → Submodule 𝔽 V) :
    Module.finrank 𝔽 ↥(⨆ i, Vfam i) = ∑ i : Fin n, Module.finrank 𝔽 ↥(Vfam i) ↔
      ∀ k, 2 ≤ k → k ≤ n → gradedDefect Vfam k = 0 := (direct_sum_tfae hn Vfam).out 1 2

/-- Vanishing of the top graded defect $A_n$ is equivalent to `iSupIndep Vfam`. -/
theorem gradedDefect_last_eq_zero_iff_iSupIndep {n : ℕ} (hn : 2 ≤ n)
    (Vfam : Fin n → Submodule 𝔽 V) : gradedDefect Vfam n = 0 ↔ iSupIndep Vfam :=
  (direct_sum_tfae hn Vfam).out 3 5

/-- For four subspaces, $\mathrm{def}(V_0,V_1,V_2,V_3) = A_2 + A_3 + A_4$. -/
theorem dimDefect_four (Vfam : Fin 4 → Submodule 𝔽 V) :
    dimDefect Vfam = gradedDefect Vfam 2 + gradedDefect Vfam 3 + gradedDefect Vfam 4 := by
  rw [dimDefect_eq_sum_gradedDefect, show Finset.Icc 2 4 = {2, 3, 4} by decide,
    Finset.sum_insert (by decide), Finset.sum_pair (by decide)]; ring

/-- Dimension of the intersection of two quotient-contracted subspaces
$\overline{V}_j^S \cap \overline{V}_l^S$. -/
theorem finrank_quotientSubspace_inf {n : ℕ} (Vfam : Fin n → Submodule 𝔽 V)
    (S : Finset (Fin n)) (j l : Fin n) :
    (Module.finrank 𝔽 ↥(quotientSubspace Vfam S j ⊓ quotientSubspace Vfam S l) : ℝ) =
      (Module.finrank 𝔽 ↥(Vfam j ⊓ (Vfam l ⊔ subspaceSum Vfam S)) : ℝ) -
        (Module.finrank 𝔽 ↥(Vfam j ⊓ subspaceSum Vfam S) : ℝ) := by
  let U := subspaceSum Vfam S; let A := Vfam j ⊓ (Vfam l ⊔ U)
  let f : A →ₗ[𝔽] V ⧸ U := U.mkQ.domRestrict A
  have hrange : LinearMap.range f = quotientSubspace Vfam S j ⊓ quotientSubspace Vfam S l := by
    ext y; simp only [f, LinearMap.mem_range, LinearMap.domRestrict_apply, Subtype.exists,
      Submodule.mem_inf, quotientSubspace_eq_map_mkQ, Submodule.mem_map, A, U]
    constructor
    · rintro ⟨x, ⟨hxj, hxlU⟩, rfl⟩
      rcases Submodule.mem_sup.mp hxlU with ⟨z, hzl, u, hu, rfl⟩
      exact ⟨⟨z + u, hxj, rfl⟩, ⟨z, hzl, by
        rw [map_add, show (subspaceSum Vfam S).mkQ u = 0 from
          (Submodule.Quotient.mk_eq_zero _).mpr hu, add_zero]⟩⟩
    · rintro ⟨⟨x, hxj, rfl⟩, ⟨z, hzl, hzx⟩⟩
      have hsub : x - z ∈ U := by
        rw [← Submodule.Quotient.mk_eq_zero, ← Submodule.mkQ_apply, map_sub]
        exact sub_eq_zero.mpr hzx.symm
      exact ⟨x, ⟨hxj, (add_sub_cancel z x) ▸ Submodule.add_mem_sup hzl hsub⟩, rfl⟩
  have hker : LinearMap.ker f = (Vfam j ⊓ U).comap A.subtype := by
    ext ⟨x, hx⟩
    simp only [f, LinearMap.mem_ker, LinearMap.domRestrict_apply, Submodule.mkQ_apply,
      Submodule.Quotient.mk_eq_zero, Submodule.mem_comap, Submodule.coe_subtype,
      Submodule.mem_inf, U]; exact ⟨fun hxU ↦ ⟨hx.1, hxU⟩, fun h ↦ h.2⟩
  have hrk := LinearMap.finrank_range_add_finrank_ker f
  rw [hrange, hker, (Submodule.comapSubtypeEquivOfLe
    (inf_le_inf_left _ le_sup_right : Vfam j ⊓ U ≤ A)).finrank_eq] at hrk
  have hrkR : (Module.finrank 𝔽 ↥(quotientSubspace Vfam S j ⊓ quotientSubspace Vfam S l) : ℝ) +
      (Module.finrank 𝔽 ↥(Vfam j ⊓ U) : ℝ) = (Module.finrank 𝔽 ↥A : ℝ) := by exact_mod_cast hrk
  linarith

/-- Quotient-intersection representation of the successive defect gap $B_k$ for
$2 \le k \le n - 1$. -/
theorem defectGap_eq_quotient_sum {n k : ℕ} (hk2 : 2 ≤ k) (hkn : k + 1 ≤ n)
    (Vfam : Fin n → Submodule 𝔽 V) :
    defectGap Vfam k = (((n.choose (k - 1) : ℝ) * ((n - k + 1).choose 2 : ℝ))⁻¹) *
      ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard (k - 1),
        ∑ j ∈ Finset.univ \ S, ∑ l ∈ (Finset.univ \ S).filter (j < ·),
          (Module.finrank 𝔽 ↥(quotientSubspace Vfam S j ⊓ quotientSubspace Vfam S l) : ℝ) := by
  classical
  rw [defectGap_eq_local_sum hk2 hkn Vfam]; simp_rw [← finrank_quotientSubspace_inf]
  have hswap : (∑ i : Fin n, ∑ S ∈ (Finset.univ.erase i).powersetCard (k - 1),
        ∑ j ∈ Finset.univ \ insert i S,
          (Module.finrank 𝔽 ↥(quotientSubspace Vfam S i ⊓ quotientSubspace Vfam S j) : ℝ)) =
      ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard (k - 1),
        ∑ i ∈ Finset.univ \ S, ∑ j ∈ (Finset.univ \ S).erase i,
          (Module.finrank 𝔽 ↥(quotientSubspace Vfam S i ⊓ quotientSubspace Vfam S j) : ℝ) := by
    rw [Finset.sum_sigma' (f := fun i S ↦ ∑ j ∈ Finset.univ \ insert i S,
          (Module.finrank 𝔽 ↥(quotientSubspace Vfam S i ⊓ quotientSubspace Vfam S j) : ℝ)),
      Finset.sum_sigma' (f := fun S i ↦ ∑ j ∈ (Finset.univ \ S).erase i,
          (Module.finrank 𝔽 ↥(quotientSubspace Vfam S i ⊓ quotientSubspace Vfam S j) : ℝ))]
    refine Finset.sum_nbij' (fun p ↦ ⟨p.2, p.1⟩) (fun q ↦ ⟨q.2, q.1⟩)
      (fun p hp ↦ ?_) (fun q hq ↦ ?_) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun p _ ↦ ?_)
    · rcases Finset.mem_powersetCard.mp (Finset.mem_sigma.mp hp).2 with ⟨hsub, hcard⟩
      exact Finset.mem_sigma.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hcard⟩,
        Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun h ↦ (Finset.mem_erase.mp (hsub h)).1 rfl⟩⟩
    · rcases Finset.mem_sigma.mp hq with ⟨hS, hi⟩
      refine Finset.mem_sigma.mpr ⟨Finset.mem_univ _, Finset.mem_powersetCard.mpr ⟨fun x hx ↦
        Finset.mem_erase.mpr ⟨fun h ↦ (Finset.mem_sdiff.mp hi).2 (by simpa [h] using hx),
          Finset.mem_univ _⟩, (Finset.mem_powersetCard.mp hS).2⟩⟩
    · refine Finset.sum_congr ?_ fun _ _ ↦ rfl
      ext j; simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase, Finset.mem_univ,
        true_and, not_or]
  have htwo (S : Finset (Fin n)) :
      (∑ i ∈ Finset.univ \ S, ∑ j ∈ (Finset.univ \ S).erase i,
          (Module.finrank 𝔽 ↥(quotientSubspace Vfam S i ⊓ quotientSubspace Vfam S j) : ℝ)) =
        2 * ∑ j ∈ Finset.univ \ S, ∑ l ∈ (Finset.univ \ S).filter (j < ·),
          (Module.finrank 𝔽 ↥(quotientSubspace Vfam S j ⊓ quotientSubspace Vfam S l) : ℝ) :=
    sum_offDiag_eq_two_mul_lt (Finset.univ \ S)
      (fun i j ↦ (Module.finrank 𝔽 ↥(quotientSubspace Vfam S i ⊓ quotientSubspace Vfam S j) : ℝ))
      (fun i j ↦ by rw [inf_comm])
  rw [hswap]; simp_rw [htwo, ← Finset.mul_sum, ← mul_assoc]; congr 1
  rw [grassmannCoeff_eq_inv_mul_choose_pred (by omega)]
  have hnat : n * (n - 1).choose (k - 1) * (n - k) =
      2 * n.choose (k - 1) * (n - k + 1).choose 2 := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ n by omega)
    have h1 : (m + 1 - k + 1) * (m + 1).choose (k - 1) = (m + 1) * m.choose (k - 1) := by
      have hs1 := Nat.choose_symm (show k - 1 ≤ m + 1 by omega)
      have hs2 := Nat.choose_symm (show k - 1 ≤ m by omega)
      have hst := Nat.add_one_mul_choose_eq m (m + 1 - k)
      rw [show m + 1 - (k - 1) = m + 1 - k + 1 by omega] at hs1
      rw [show m - (k - 1) = m + 1 - k by omega] at hs2
      rw [← hs1, ← hs2]; linarith
    have h2 : 2 * (m + 1 - k + 1).choose 2 = (m + 1 - k + 1) * (m + 1 - k) := by
      have hdiv : 2 ∣ (m + 1 - k + 1) * (m + 1 - k) := by
        simpa [Nat.add_sub_cancel] using (Nat.even_mul_pred_self (m + 1 - k + 1)).two_dvd
      rw [Nat.choose_two_right, Nat.add_sub_cancel, Nat.mul_div_cancel' hdiv]
    rw [Nat.add_sub_cancel]
    calc (m + 1) * m.choose (k - 1) * (m + 1 - k)
        = (m + 1 - k + 1) * (m + 1 - k) * (m + 1).choose (k - 1) := by rw [← h1]; ring
      _ = 2 * (m + 1).choose (k - 1) * (m + 1 - k + 1).choose 2 := by rw [← h2]; ring
  have hreal : (n : ℝ) * ((n - 1).choose (k - 1) : ℝ) * ((n - k : ℕ) : ℝ) =
      2 * (n.choose (k - 1) : ℝ) * ((n - k + 1).choose 2 : ℝ) := by exact_mod_cast hnat
  rw [div_eq_mul_inv, ← mul_inv, hreal, mul_inv, mul_inv, mul_inv]; ring

/-- Vanishing of the successive defect gap $B_k$ is equivalent to pairwise trivial intersection
modulo every $(k - 1)$-subspace sum $U_S$. -/
theorem defectGap_eq_zero_iff_sup_inf_eq {n k : ℕ} (hk2 : 2 ≤ k) (hkn : k + 1 ≤ n)
    (Vfam : Fin n → Submodule 𝔽 V) :
    defectGap Vfam k = 0 ↔
      ∀ S : Finset (Fin n), S.card = k - 1 →
        ∀ j ∈ Finset.univ \ S, ∀ l ∈ Finset.univ \ S, j ≠ l →
          (Vfam j ⊔ subspaceSum Vfam S) ⊓ (Vfam l ⊔ subspaceSum Vfam S) =
            subspaceSum Vfam S := by
  rw [defectGap_eq_quotient_sum hk2 hkn Vfam, mul_eq_zero, inv_eq_zero]
  have hpos : (n.choose (k - 1) : ℝ) * ((n - k + 1).choose 2 : ℝ) ≠ 0 :=
    mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne')
      (Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne')
  simp only [hpos, false_or]
  rw [Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
    Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _]
  have hiff (S : Finset (Fin n)) (j l : Fin n) :
      (Module.finrank 𝔽 ↥(quotientSubspace Vfam S j ⊓ quotientSubspace Vfam S l) : ℝ) = 0 ↔
        (Vfam j ⊔ subspaceSum Vfam S) ⊓ (Vfam l ⊔ subspaceSum Vfam S) = subspaceSum Vfam S := by
    rw [Nat.cast_eq_zero, Submodule.finrank_eq_zero, quotientSubspace_eq, quotientSubspace_eq,
      map_mkQ_inf_eq_bot_iff le_sup_right le_sup_right]
  refine ⟨fun h S hScard j hj l hl hjl ↦ ?_, fun h S hS ↦
    Finset.sum_eq_zero fun j hj ↦ Finset.sum_eq_zero fun l hl ↦ ?_⟩
  · have hS0 := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦
      Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _).mp
      (h S (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hScard⟩))
    rcases lt_or_gt_of_ne hjl with hlt | hgt
    · exact (hiff S j l).mp ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ Nat.cast_nonneg _).mp
        (hS0 j hj) l (Finset.mem_filter.mpr ⟨hl, hlt⟩))
    · rw [inf_comm]
      exact (hiff S l j).mp ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ Nat.cast_nonneg _).mp
        (hS0 l hl) j (Finset.mem_filter.mpr ⟨hj, hgt⟩))
  · rcases Finset.mem_filter.mp hl with ⟨hlS, hlt⟩
    exact (hiff S j l).mpr (h S (Finset.mem_powersetCard.mp hS).2 j hj l hlS (ne_of_lt hlt))

/-- Exact lower-endpoint gap formula
$\mathrm{def}(V_1,\ldots,V_n) = (n - 1) A_2 + \sum_{k=2}^{n-1} (n - k) B_k$. -/
theorem dimDefect_eq_lower_gap_sum {n : ℕ} (hn : 2 ≤ n) (Vfam : Fin n → Submodule 𝔽 V) :
    dimDefect Vfam = ((n : ℝ) - 1) * gradedDefect Vfam 2 +
      ∑ k ∈ Finset.Icc 2 (n - 1), ((n - k : ℕ) : ℝ) * defectGap Vfam k := by
  rw [dimDefect_eq_sum_gradedDefect]
  simpa only [defectGap_eq] using sum_Icc_eq_lower_gap (gradedDefect Vfam) hn

/-- Exact upper-endpoint gap formula
$\mathrm{def}(V_1,\ldots,V_n) = (n - 1) A_n - \sum_{k=2}^{n-1} (k - 1) B_k$. -/
theorem dimDefect_eq_upper_gap_sum {n : ℕ} (hn : 2 ≤ n) (Vfam : Fin n → Submodule 𝔽 V) :
    dimDefect Vfam = ((n : ℝ) - 1) * gradedDefect Vfam n -
      ∑ k ∈ Finset.Icc 2 (n - 1), ((k - 1 : ℕ) : ℝ) * defectGap Vfam k := by
  rw [dimDefect_eq_sum_gradedDefect]
  simpa only [defectGap_eq] using sum_Icc_eq_upper_gap (gradedDefect Vfam) hn

/-- Under the common-core condition, $\mathrm{def}(V_1,\ldots,V_n)$ equals
$(n - 1)\dim(\bigcap_i V_i)$. -/
theorem dimDefect_eq_mul_finrank_commonCore {n : ℕ} (hn : 2 ≤ n)
    {Vfam : Fin n → Submodule 𝔽 V} (h : ∀ i, Vfam i ⊓ properSum Vfam i = commonCore Vfam) :
    dimDefect Vfam = ((n : ℝ) - 1) * (Module.finrank 𝔽 ↥(commonCore Vfam) : ℝ) := by
  rw [dimDefect_eq_sum_gradedDefect, ← sum_Icc_two_const hn]
  exact Finset.sum_congr rfl fun k hk ↦
    gradedDefect_eq_finrank_commonCore hn (Finset.mem_Icc.mp hk).1 (Finset.mem_Icc.mp hk).2 h

/-- Six-way common-core rigidity theorem characterizing equality in either endpoint defect bound
via flatness of the graded profile, common-core intersections, direct-sum independence modulo the
common core, and simultaneous direct-sum complements of the common core. -/
theorem common_core_rigidity_tfae {n : ℕ} (hn : 2 ≤ n) (Vfam : Fin n → Submodule 𝔽 V) :
    List.TFAE
      [ dimDefect Vfam = ((n : ℝ) - 1) * gradedDefect Vfam 2,
        dimDefect Vfam = ((n : ℝ) - 1) * gradedDefect Vfam n,
        ∀ k, 2 ≤ k → k ≤ n → gradedDefect Vfam k = gradedDefect Vfam 2,
        ∀ i : Fin n, Vfam i ⊓ properSum Vfam i = commonCore Vfam,
        iSupIndep (fun i : Fin n ↦ (Vfam i).map (commonCore Vfam).mkQ),
        ∃ U : Fin n → Submodule 𝔽 V,
          (∀ i, U i ≤ Vfam i ∧ Disjoint (commonCore Vfam) (U i) ∧
            commonCore Vfam ⊔ U i = Vfam i) ∧
          iSupIndep (Option.elim · (commonCore Vfam) U) ] := by
  have hgap_const : (∀ k, 2 ≤ k → k ≤ n - 1 → defectGap Vfam k = 0) ↔
      ∀ k, 2 ≤ k → k ≤ n → gradedDefect Vfam k = gradedDefect Vfam 2 := by
    refine ⟨fun h k hk2 hkn ↦ ?_, fun h k hk2 hkn ↦ by
      rw [defectGap_eq, h (k + 1) (by omega) (by omega), h k hk2 (by omega), sub_self]⟩
    induction k, hk2 using Nat.le_induction with
    | base => rfl
    | succ m hm ih =>
      have hbm := h m hm (by omega); rw [defectGap_eq, sub_eq_zero] at hbm
      exact hbm.trans (ih (by omega))
  have hwsum (w : ℕ → ℕ) (hw : ∀ k, 2 ≤ k → k ≤ n - 1 → 0 < w k) :
      (∑ k ∈ Finset.Icc 2 (n - 1), (w k : ℝ) * defectGap Vfam k = 0) ↔
        ∀ k, 2 ≤ k → k ≤ n - 1 → defectGap Vfam k = 0 := by
    rw [Finset.sum_eq_zero_iff_of_nonneg fun k hk ↦ mul_nonneg (Nat.cast_nonneg _)
      (defectGap_nonneg Vfam (Finset.mem_Icc.mp hk).1
        (by have := (Finset.mem_Icc.mp hk).2; omega))]
    exact ⟨fun h k hk2 hkn ↦ (mul_eq_zero.mp (h k (Finset.mem_Icc.mpr ⟨hk2, hkn⟩))).resolve_left
      (Nat.cast_ne_zero.mpr (hw k hk2 hkn).ne'),
      fun h k hk ↦ by rw [h k (Finset.mem_Icc.mp hk).1 (Finset.mem_Icc.mp hk).2, mul_zero]⟩
  tfae_have 1 ↔ 3 := by
    rw [dimDefect_eq_lower_gap_sum hn Vfam, add_eq_left, ← hgap_const]
    exact hwsum (fun k ↦ n - k) (fun k _ hkn ↦ by omega)
  tfae_have 2 ↔ 3 := by
    rw [dimDefect_eq_upper_gap_sum hn Vfam, sub_eq_self, ← hgap_const]
    exact hwsum (fun k ↦ k - 1) (fun k hk2 _ ↦ by omega)
  tfae_have 3 → 4 := by
    classical
    intro h i; have heq := h n hn le_rfl
    rw [gradedDefect_eq_avg_avgOverlap (by omega),
      gradedDefect_eq_avg_avgOverlap (by decide), show 2 - 1 = 1 from rfl] at heq
    have hsum0 : ∑ a : Fin n, (avgOverlap Vfam a (n - 1) - avgOverlap Vfam a 1) = 0 := by
      rw [Finset.sum_sub_distrib]
      exact sub_eq_zero.mpr (mul_left_cancel₀ (inv_ne_zero (Nat.cast_ne_zero.mpr (by omega))) heq)
    have hi_eq : avgOverlap Vfam i (n - 1) = avgOverlap Vfam i 1 := sub_eq_zero.mp
      ((Finset.sum_eq_zero_iff_of_nonneg fun a _ ↦ sub_nonneg.mpr
        (avgOverlap_mono Vfam a (by omega) le_rfl)).mp hsum0 i (Finset.mem_univ i))
    rw [avgOverlap_pred, avgOverlap_one] at hi_eq
    have hdiff0 : ∑ j ∈ Finset.univ.erase i,
        ((Module.finrank 𝔽 ↥(Vfam i ⊓ properSum Vfam i) : ℝ) -
          (Module.finrank 𝔽 ↥(Vfam i ⊓ Vfam j) : ℝ)) = 0 := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, card_erase_univ, nsmul_eq_mul]
      have hmul := congrArg (((n - 1 : ℕ) : ℝ) * ·) hi_eq
      rw [← mul_assoc, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (by omega)), one_mul] at hmul
      linarith
    have hpair (j : Fin n) (hji : j ≠ i) : Vfam i ⊓ Vfam j = Vfam i ⊓ properSum Vfam i := by
      have hjmem : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩
      have hle : Vfam i ⊓ Vfam j ≤ Vfam i ⊓ properSum Vfam i :=
        inf_le_inf_left _ (properSum_eq Vfam i ▸ le_subspaceSum_of_mem Vfam hjmem)
      have h0 := (Finset.sum_eq_zero_iff_of_nonneg fun b hb ↦ sub_nonneg.mpr
        (Nat.cast_le.mpr (Submodule.finrank_mono (inf_le_inf_left _
          (properSum_eq Vfam i ▸ le_subspaceSum_of_mem Vfam hb))))).mp hdiff0 j hjmem
      exact Submodule.eq_of_le_of_finrank_eq hle
        ((Nat.cast_inj (R := ℝ)).mp (sub_eq_zero.mp h0).symm)
    refine le_antisymm ?_ (le_inf (commonCore_eq Vfam ▸ iInf_le Vfam i)
      (commonCore_le_properSum hn Vfam i))
    rw [commonCore_eq]; refine le_iInf fun j ↦ ?_
    by_cases hji : j = i
    · subst hji; exact inf_le_left
    · rw [← hpair j hji]; exact inf_le_right
  tfae_have 4 → 3 := fun h k hk2 hkn ↦ by
    rw [gradedDefect_eq_finrank_commonCore hn hk2 hkn h,
      gradedDefect_eq_finrank_commonCore hn le_rfl hn h]
  tfae_have 4 ↔ 5 := by
    let D := commonCore Vfam
    have hprop (i : Fin n) :
        (⨆ (j : Fin n) (_ : j ≠ i), (Vfam j).map D.mkQ) = (properSum Vfam i).map D.mkQ := by
      rw [properSum_eq, subspaceSum_eq_biSup, Submodule.map_iSup]
      refine iSup_congr fun j ↦ ?_; rw [Submodule.map_iSup]; simp [Finset.mem_erase]
    have hleD (i : Fin n) : D ≤ Vfam i := by
      change commonCore Vfam ≤ Vfam i; rw [commonCore_eq]; exact iInf_le Vfam i
    refine ⟨fun h i ↦ ?_, fun h i ↦ ?_⟩
    · rw [disjoint_iff, hprop i]
      exact (map_mkQ_inf_eq_bot_iff (hleD i) (commonCore_le_properSum hn Vfam i)).mpr (h i)
    · have hi := disjoint_iff.mp (h i); rw [hprop i] at hi
      exact (map_mkQ_inf_eq_bot_iff (hleD i) (commonCore_le_properSum hn Vfam i)).mp hi
  tfae_have 5 → 6 := by
    intro hQ; let D := commonCore Vfam
    have hcompl (i : Fin n) :
        ∃ U : Submodule 𝔽 V, U ≤ Vfam i ∧ Disjoint D U ∧ D ⊔ U = Vfam i := by
      have hDle : D ≤ Vfam i := by
        change commonCore Vfam ≤ Vfam i; rw [commonCore_eq]; exact iInf_le Vfam i
      obtain ⟨U', hU'⟩ := Submodule.exists_isCompl (D.comap (Vfam i).subtype)
      refine ⟨U'.map (Vfam i).subtype, Submodule.map_subtype_le _ _,
        Submodule.disjoint_def.mpr ?_, ?_⟩
      · rintro x hxD ⟨y, hyU', rfl⟩
        exact congrArg Subtype.val (Submodule.disjoint_def.mp hU'.disjoint y hxD hyU')
      · have hmapD : (D.comap (Vfam i).subtype).map (Vfam i).subtype = D :=
          Submodule.map_comap_eq_of_le (by simpa using hDle)
        rw [← hmapD, ← Submodule.map_sup, hU'.sup_eq_top, Submodule.map_top,
          Submodule.range_subtype]
    choose U hU using hcompl
    refine ⟨U, hU, fun o ↦ Submodule.disjoint_def.mpr ?_⟩
    cases o with
    | none =>
      intro x hxD hxsup
      have hleU : (⨆ (o' : Option (Fin n)) (_ : o' ≠ none), Option.elim o' D U) ≤
          ⨆ i ∈ (Finset.univ : Finset (Fin n)), U i :=
        iSup_le fun o' ↦ iSup_le fun ho' ↦ by
          cases o' with
          | none => exact absurd rfl ho'
          | some j => exact le_biSup U (Finset.mem_univ j)
      obtain ⟨u, hu, hsum⟩ := mem_biSup_exists_sum U Finset.univ (hleU hxsup)
      have hmkQ_sum : ∑ i : Fin n, D.mkQ (u i) = 0 := by
        rw [← map_sum, hsum, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]; exact hxD
      have hu0 (i : Fin n) : u i = 0 := by
        have hneg : D.mkQ (u i) = -∑ j ∈ Finset.univ.erase i, D.mkQ (u j) := by
          have := Finset.add_sum_erase Finset.univ (fun j ↦ D.mkQ (u j)) (Finset.mem_univ i)
          rw [hmkQ_sum] at this; exact eq_neg_of_add_eq_zero_left this
        have hmem2 : D.mkQ (u i) ∈ ⨆ (j : Fin n) (_ : j ≠ i), (Vfam j).map D.mkQ := by
          rw [hneg]; refine Submodule.neg_mem _ (Submodule.sum_mem _ fun j hj ↦ ?_)
          exact Submodule.mem_iSup_of_mem j (Submodule.mem_iSup_of_mem (Finset.mem_erase.mp hj).1
            (Submodule.mem_map_of_mem ((hU j).1 (hu j))))
        have h0 : D.mkQ (u i) = 0 := Submodule.disjoint_def.mp (hQ i) _
          (Submodule.mem_map_of_mem ((hU i).1 (hu i))) hmem2
        exact Submodule.disjoint_def.mp (hU i).2.1 _ ((Submodule.Quotient.mk_eq_zero D).mp h0)
          (hu i)
      rw [← hsum]; exact Finset.sum_eq_zero fun i _ ↦ hu0 i
    | some i =>
      intro x hxU hxsup
      have hle : (⨆ (o' : Option (Fin n)) (_ : o' ≠ some i),
          Option.elim o' D U).map D.mkQ ≤ ⨆ (j : Fin n) (_ : j ≠ i), (Vfam j).map D.mkQ := by
        rw [Submodule.map_iSup]; refine iSup_le fun o' ↦ ?_; rw [Submodule.map_iSup]
        refine iSup_le fun ho' ↦ ?_
        cases o' with
        | none => simp [D]
        | some j =>
          exact le_iSup₂_of_le j (fun h ↦ ho' (congrArg some h)) (Submodule.map_mono (hU j).1)
      have h0 : D.mkQ x = 0 := Submodule.disjoint_def.mp (hQ i) _
        (Submodule.mem_map_of_mem ((hU i).1 hxU)) (hle (Submodule.mem_map_of_mem hxsup))
      exact Submodule.disjoint_def.mp (hU i).2.1 _ ((Submodule.Quotient.mk_eq_zero D).mp h0) hxU
  tfae_have 6 → 4 := by
    rintro ⟨U, hU, hInd⟩ i; let D := commonCore Vfam
    refine le_antisymm (fun x hx ↦ ?_)
      (le_inf (commonCore_eq Vfam ▸ iInf_le Vfam i) (commonCore_le_properSum hn Vfam i))
    rcases Submodule.mem_sup.mp ((hU i).2.2.symm ▸ hx.1 : x ∈ D ⊔ U i) with ⟨d, hd, u, hu, rfl⟩
    have huP : u ∈ properSum Vfam i := by
      simpa using Submodule.sub_mem _ hx.2 (commonCore_le_properSum hn Vfam i hd)
    have hPle : properSum Vfam i ≤
        ⨆ (o' : Option (Fin n)) (_ : o' ≠ some i), Option.elim o' D U := by
      rw [properSum_eq, subspaceSum_eq_biSup]
      refine iSup₂_le fun j hj ↦ ?_; rw [← (hU j).2.2]
      exact sup_le (le_iSup₂_of_le none (by simp) le_rfl)
        (le_iSup₂_of_le (some j) (fun h ↦ (Finset.mem_erase.mp hj).1 (Option.some.inj h)) le_rfl)
    have hu0 : u = 0 := Submodule.disjoint_def.mp (hInd (some i)) u hu (hPle huP)
    simpa [hu0] using hd
  tfae_finish

/-- Equality in the lower defect bound holds iff every `Vfam i ⊓ properSum Vfam i` equals
`commonCore Vfam`. -/
theorem dimDefect_eq_lower_bound_iff_commonCore {n : ℕ} (hn : 2 ≤ n)
    (Vfam : Fin n → Submodule 𝔽 V) :
    dimDefect Vfam = ((n : ℝ) - 1) * gradedDefect Vfam 2 ↔
      ∀ i : Fin n, Vfam i ⊓ properSum Vfam i = commonCore Vfam :=
  (common_core_rigidity_tfae hn Vfam).out 1 4

/-- Equality in the upper defect bound holds iff every `Vfam i ⊓ properSum Vfam i` equals
`commonCore Vfam`. -/
theorem dimDefect_eq_upper_bound_iff_commonCore {n : ℕ} (hn : 2 ≤ n)
    (Vfam : Fin n → Submodule 𝔽 V) :
    dimDefect Vfam = ((n : ℝ) - 1) * gradedDefect Vfam n ↔
      ∀ i : Fin n, Vfam i ⊓ properSum Vfam i = commonCore Vfam :=
  (common_core_rigidity_tfae hn Vfam).out 2 4

/-- Constancy of the graded defect profile is equivalent to the common-core intersection
condition. -/
theorem gradedDefect_const_iff_commonCore {n : ℕ} (hn : 2 ≤ n) (Vfam : Fin n → Submodule 𝔽 V) :
    (∀ k, 2 ≤ k → k ≤ n → gradedDefect Vfam k = gradedDefect Vfam 2) ↔
      ∀ i : Fin n, Vfam i ⊓ properSum Vfam i = commonCore Vfam :=
  (common_core_rigidity_tfae hn Vfam).out 3 4

/-- The common-core intersection condition is equivalent to direct-sum independence of the
quotient subspaces modulo `commonCore Vfam`. -/
theorem commonCore_iff_quotient_iSupIndep {n : ℕ} (hn : 2 ≤ n) (Vfam : Fin n → Submodule 𝔽 V) :
    (∀ i : Fin n, Vfam i ⊓ properSum Vfam i = commonCore Vfam) ↔
      iSupIndep (fun i : Fin n ↦ (Vfam i).map (commonCore Vfam).mkQ) :=
  (common_core_rigidity_tfae hn Vfam).out 4 5

/-- The common-core intersection condition is equivalent to the existence of simultaneous
direct-sum complements of `commonCore Vfam` inside each `Vfam i`. -/
theorem commonCore_iff_exists_complements {n : ℕ} (hn : 2 ≤ n) (Vfam : Fin n → Submodule 𝔽 V) :
    (∀ i : Fin n, Vfam i ⊓ properSum Vfam i = commonCore Vfam) ↔
      ∃ U : Fin n → Submodule 𝔽 V,
        (∀ i, U i ≤ Vfam i ∧ Disjoint (commonCore Vfam) (U i) ∧
          commonCore Vfam ⊔ U i = Vfam i) ∧
        iSupIndep (Option.elim · (commonCore Vfam) U) :=
  (common_core_rigidity_tfae hn Vfam).out 4 6

end DefectHierarchy

/-- The pairwise graded defect of `threeLines 𝔽` vanishes. -/
theorem gradedDefect_threeLines_two {𝔽 : Type u} [Field 𝔽] :
    gradedDefect (threeLines 𝔽) 2 = 0 := by
  rw [gradedDefect_eq, sum_powersetCard_erase_eq (by decide : 1 ≤ 2)
    (g := fun i S ↦ (Module.finrank 𝔽 ↥(threeLines 𝔽 i ⊓ subspaceSum (threeLines 𝔽) S) : ℝ))]
  rw [Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun S hS ↦ ?_, mul_zero]
  rcases Finset.mem_powersetCard.mp hS with ⟨hsub, hcard⟩
  rcases Finset.card_eq_one.mp hcard with ⟨j, rfl⟩
  have hji : j ≠ i := (Finset.mem_erase.mp (hsub (Finset.mem_singleton_self j))).1
  rw [subspaceSum_singleton, threeLines_inf_eq_bot hji.symm, finrank_bot, Nat.cast_zero]

/-- The total dimension defect of `threeLines 𝔽` equals `1`. -/
theorem dimDefect_threeLines {𝔽 : Type u} [Field 𝔽] : dimDefect (threeLines 𝔽) = 1 := by
  rw [dimDefect_eq, Fin.sum_univ_three, finrank_threeLines, finrank_threeLines,
    finrank_threeLines, finrank_iSup_threeLines]; norm_num

/-- The third graded defect of `threeLines 𝔽` equals `1`. -/
theorem gradedDefect_threeLines_three {𝔽 : Type u} [Field 𝔽] :
    gradedDefect (threeLines 𝔽) 3 = 1 := by
  have h := dimDefect_eq_sum_gradedDefect (threeLines 𝔽)
  rw [dimDefect_threeLines, show Finset.Icc 2 3 = {2, 3} by decide,
    Finset.sum_pair (by decide), gradedDefect_threeLines_two, zero_add] at h
  exact h.symm

/-- Evaluation $c_{4,2} = 1/12$. -/
theorem grassmannCoeff_four_two : grassmannCoeff 4 2 = 1 / 12 := by
  rw [grassmannCoeff_eq, show (4 : ℕ).choose 2 = 6 by decide]; norm_num

/-- Evaluation $c_{4,3} = 1/12$. -/
theorem grassmannCoeff_four_three : grassmannCoeff 4 3 = 1 / 12 := by
  rw [grassmannCoeff_eq, show (4 : ℕ).choose 3 = 4 by decide]; norm_num

/-- Evaluation $c_{4,4} = 1/4$. -/
theorem grassmannCoeff_four_four : grassmannCoeff 4 4 = 1 / 4 := by
  rw [grassmannCoeff_eq]; norm_num

end Papers.arxiv_2610_06739
