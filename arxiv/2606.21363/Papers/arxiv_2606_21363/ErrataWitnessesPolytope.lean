module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vicent Ribas, "Zombie Compositions in
   Assembly Algebras and an Upper Bound on the Size of Chemical Space", arXiv:2606.21363,
   https://arxiv.org/abs/2606.21363. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Matroid.BasisExchange
public import PaperLib.Combinatorics.Matroid.Rank
public import PaperLib.Combinatorics.Matroid.Representable
public import PaperLib.Combinatorics.MatroidColoring.ListColoring
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.Order.LiminfLimsup
public import Papers.arxiv_2606_21363.PolytopeAsymptotics
public import Papers.arxiv_2606_21363.ZombiePolytope

import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Combinatorics.Pigeonhole
import Mathlib.Tactic

/-!
# Errata Witnesses: Composition Polytope, Ehrhart, and Matroid Compatibility (Witnesses 5–6)

Stand-alone compiling counterexamples on canonical Mathlib, PaperLib, and paper carriers
demonstrating the polytope/Ehrhart/zombie and matroid-compatibility edge cases in
`arXiv:2606.21363v3` (`zombie_compositions_arxiv.tex`: Definition 11, Proposition 11, Theorem 12,
and Proposition 14).

## Main declarations

* **Composition polytope, Ehrhart quasi-polynomial, and zombie theorem (Definition 11,
  Proposition 11, Theorem 12)**: `zombieFractionLin`, `periodConfig`,
  `witness5_slice_mismatch`, `witness5_ehrhart_period_fails`, `witness5_ehrhart_degree_fails`,
  `witness5_zombie_iff_nonpos_fails`, `witness5_zombie_nonmonotone`, and
  `witness5_volume_formula_fails`.
* **Compatibility clique complex vs. general partition matroids (Proposition 14)**:
  `witness6_partition_not_unit`.

## Source correspondence

Counterexamples target Definition 11, Proposition 11, Theorem 12, and Proposition 14 in
`zombie_compositions_arxiv.tex` (`arXiv:2606.21363v3`).
-/

@[expose] public section

namespace Papers.arxiv_2606_21363

open Set Function Filter
open scoped Matroid

/-! ### 5. Composition Polytope, Ehrhart Quasi-Polynomial, and Zombie Theorem -/

section Witness5

/-- Linear polytope zombie fraction `1 - linearFeasibleCount V S / (compSlice m S).card`. -/
noncomputable def zombieFractionLin {p m : ℕ} (V : ValenceSchema p m) (S : ℕ) : ℝ :=
  1 - (linearFeasibleCount V S : ℝ) / ((compSlice m S).card : ℝ)

private lemma two_block_linearFeasibleCount {p : ℕ} (V : ValenceSchema p 2) (S : ℕ) :
    linearFeasibleCount V S =
      (@Finset.filter ℕ
        (fun b ↦ (fun i : Fin 2 ↦ ((![S - b, b] i : ℕ) : ℝ)) ∈ compositionPolytope V)
        (Classical.decPred _) (Finset.range (S + 1))).card := by
  classical
  rw [linearFeasibleCount_def]
  refine Finset.card_bij (fun α _ ↦ α 1) (fun α hα ↦ ?_) (fun α₁ h₁ α₂ h₂ heq ↦ ?_)
    (fun b hb ↦ ?_)
  · rw [mem_linearFeasibleSlice] at hα
    have hsum : α 0 + α 1 = S := by simpa [Fin.sum_univ_two] using hα.1
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ?_⟩
    have hαeq : α = ![S - α 1, α 1] := by
      ext i; fin_cases i
      · simp; omega
      · simp
    rw [← hαeq]; exact hα.2
  · rw [mem_linearFeasibleSlice] at h₁ h₂
    have hs₁ : α₁ 0 + α₁ 1 = S := by simpa [Fin.sum_univ_two] using h₁.1
    have hs₂ : α₂ 0 + α₂ 1 = S := by simpa [Fin.sum_univ_two] using h₂.1
    ext i; fin_cases i
    · simp; omega
    · exact heq
  · simp only [Finset.mem_filter, Finset.mem_range] at hb
    refine ⟨![S - b, b], (mem_linearFeasibleSlice V).mpr ⟨?_, hb.2⟩, rfl⟩
    rw [Fin.sum_univ_two]; simp; omega

private lemma two_block_feasibleCount {p : ℕ} (V : ValenceSchema p 2) (S : ℕ) :
    feasibleCount V S = ((Finset.range (S + 1)).filter
      fun b ↦ IsValenceFeasible V ![S - b, b]).card := by
  rw [feasibleCount_def]
  refine Finset.card_bij (fun α _ ↦ α 1) (fun α hα ↦ ?_) (fun α₁ h₁ α₂ h₂ heq ↦ ?_)
    (fun b hb ↦ ?_)
  · rw [mem_feasibleSlice] at hα
    have hsum : α 0 + α 1 = S := by simpa [Fin.sum_univ_two] using hα.1
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ?_⟩
    have hαeq : α = ![S - α 1, α 1] := by
      ext i; fin_cases i
      · simp; omega
      · simp
    rw [← hαeq]; exact hα.2
  · rw [mem_feasibleSlice] at h₁ h₂
    have hs₁ : α₁ 0 + α₁ 1 = S := by simpa [Fin.sum_univ_two] using h₁.1
    have hs₂ : α₂ 0 + α₂ 1 = S := by simpa [Fin.sum_univ_two] using h₂.1
    ext i; fin_cases i
    · simp; omega
    · exact heq
  · simp only [Finset.mem_filter, Finset.mem_range] at hb
    refine ⟨![S - b, b], (mem_feasibleSlice V).mpr ⟨?_, hb.2⟩, rfl⟩
    rw [Fin.sum_univ_two]; simp; omega

/-- In the `{C, N, O, S}` schema with bonds `C-N` (`c₀ = -5/12`) and `O=S` (`c₁ = +1`),
`(1, 1)` belongs to `P_val` yet fails exact ceiling valence feasibility. -/
theorem witness5_slice_mismatch :
    let cfg : ValenceSchema 4 2 :=
      ⟨![4, 3, 2, 2], fun t ↦ by fin_cases t <;> decide, !![1, 0; 1, 0; 0, 2; 0, 2]⟩
    let α : Fin 2 → ℕ := ![1, 1]
    (fun i ↦ (α i : ℝ)) ∈ compositionPolytope cfg ∧ ¬ IsValenceFeasible cfg α := by
  intro cfg α
  refine ⟨(mem_compositionPolytope cfg).mpr ⟨fun i ↦ Nat.cast_nonneg _, ?_⟩, by decide⟩
  simp only [cfg, α, Fin.sum_univ_four, Fin.sum_univ_two, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Nat.cast_one, Nat.cast_ofNat]
  norm_num

/-- Period-counterexample configuration: `m = 2`, `v = [2, 3]` (`lcm = 6`), `D = [[1,0],[0,5]]`. -/
def periodConfig : ValenceSchema 2 2 where
  valence := ![2, 3]
  valence_pos t := by fin_cases t <;> decide
  demandMat := !![1, 0; 0, 5]

private lemma periodConfig_lin_mem (S b : ℕ) (hb : b ≤ S) :
    (fun i : Fin 2 ↦ ((![S - b, b] i : ℕ) : ℝ)) ∈ compositionPolytope periodConfig ↔
      7 * b ≤ 3 * S + 6 := by
  simp only [mem_compositionPolytope, periodConfig,
    Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  refine ⟨fun ⟨_, h⟩ ↦ ?_, fun h ↦ ⟨fun i ↦ Nat.cast_nonneg _, ?_⟩⟩
  · have hS : ((S - b : ℕ) : ℝ) = (S : ℝ) - (b : ℝ) := Nat.cast_sub hb
    simp only [Nat.cast_one, one_mul, Nat.cast_zero, zero_mul, add_zero, zero_add,
      Nat.cast_ofNat] at h
    rw [hS] at h
    have : (7 * b : ℝ) ≤ 3 * S + 6 := by linarith
    exact_mod_cast this
  · have hS : ((S - b : ℕ) : ℝ) = (S : ℝ) - (b : ℝ) := Nat.cast_sub hb
    have hR : (7 * b : ℝ) ≤ 3 * S + 6 := by exact_mod_cast h
    simp only [Nat.cast_one, one_mul, Nat.cast_zero, zero_mul, add_zero, zero_add,
      Nat.cast_ofNat]
    rw [hS]; linarith

private lemma periodConfig_lin_range (k : ℕ) (_hk : 1 ≤ k) :
    (18 * k + 6) / 7 + 1 = linearFeasibleCount periodConfig (6 * k) := by
  rw [two_block_linearFeasibleCount]
  have hset : (@Finset.filter ℕ
      (fun b ↦ (fun i : Fin 2 ↦ ((![6 * k - b, b] i : ℕ) : ℝ)) ∈
        compositionPolytope periodConfig)
      (Classical.decPred _) (Finset.range (6 * k + 1))) =
      Finset.range ((18 * k + 6) / 7 + 1) := by
    ext b; simp only [Finset.mem_filter, Finset.mem_range]
    constructor
    · rintro ⟨hb_lt, hmem⟩
      rw [periodConfig_lin_mem (6 * k) b (by omega)] at hmem
      have hle : b ≤ (18 * k + 6) / 7 :=
        (Nat.le_div_iff_mul_le (by decide : 0 < 7)).mpr (by omega)
      omega
    · intro hb_lt
      have hle : b ≤ (18 * k + 6) / 7 := Nat.lt_succ_iff.mp hb_lt
      rw [Nat.le_div_iff_mul_le (by decide : 0 < 7)] at hle
      have hb_le : b ≤ 6 * k := by omega
      exact ⟨by omega, (periodConfig_lin_mem (6 * k) b hb_le).mpr (by omega)⟩
  rw [hset, Finset.card_range]

private lemma periodConfig_ceil_bounds (k : ℕ) (_hk : 1 ≤ k) :
    (18 * k - 1) / 7 + 1 ≤ feasibleCount periodConfig (6 * k) ∧
      feasibleCount periodConfig (6 * k) ≤ (18 * k + 6) / 7 + 1 := by
  rw [two_block_feasibleCount]
  have hsub : ((Finset.range (6 * k + 1)).filter fun b ↦
      IsValenceFeasible periodConfig ![6 * k - b, b]) ⊆
      Finset.range ((18 * k + 6) / 7 + 1) := by
    intro b hb
    simp only [Finset.mem_filter, Finset.mem_range, isValenceFeasible_def, degreeDemand_apply,
      ceilDiv_def, periodConfig, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one] at hb ⊢
    have h7 : b * 7 ≤ 18 * k + 6 := by omega
    exact Nat.lt_succ_of_le ((Nat.le_div_iff_mul_le (by decide : 0 < 7)).mpr h7)
  have hsup : Finset.range ((18 * k - 1) / 7 + 1) ⊆
      ((Finset.range (6 * k + 1)).filter fun b ↦
        IsValenceFeasible periodConfig ![6 * k - b, b]) := by
    intro b hb
    simp only [Finset.mem_range, Finset.mem_filter, isValenceFeasible_def, degreeDemand_apply,
      ceilDiv_def, periodConfig, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one] at hb ⊢
    have hle : b ≤ (18 * k - 1) / 7 := Nat.lt_succ_iff.mp hb
    rw [Nat.le_div_iff_mul_le (by decide : 0 < 7)] at hle
    refine ⟨by omega, by omega⟩
  exact ⟨by simpa using Finset.card_le_card hsup,
    by simpa using Finset.card_le_card hsub⟩

private lemma no_poly_bounded_diff (f : ℕ → ℕ)
    (hbdd : ∀ k : ℕ, 1 ≤ k → 0 ≤ (18 * (k : ℤ) + 13) - 7 * (f (6 * k) : ℤ) ∧
      (18 * (k : ℤ) + 13) - 7 * (f (6 * k) : ℤ) ≤ 14)
    (hdiff : 7 * (f 6 : ℤ) - 31 ≠ 7 * (f 12 : ℤ) - 49) :
    ¬ ∃ P : Polynomial ℚ, ∀ k : ℕ, 1 ≤ k → P.eval ((6 * k : ℕ) : ℚ) = (f (6 * k) : ℚ) := by
  rintro ⟨P, hP⟩
  let Q : Polynomial ℚ := 7 * P.comp (6 * Polynomial.X) - (18 * Polynomial.X + 13)
  have hQ_deg : Q.natDegree = 0 := by
    by_contra hpos
    let N := 15 * (Q.natDegree + 1)
    have hcard_lt : (Finset.Icc (0 : ℤ) 14).card * Q.natDegree < (Finset.Icc 1 N).card := by
      rw [Int.card_Icc, Nat.card_Icc]; norm_num [N]
    let g : ℕ → ℤ := fun k ↦ (18 * (k : ℤ) + 13) - 7 * (f (6 * k) : ℤ)
    obtain ⟨r, _, hfib⟩ := Finset.exists_lt_card_fiber_of_mul_lt_card_of_maps_to
      (f := g) (s := Finset.Icc 1 N) (t := Finset.Icc (0 : ℤ) 14)
      (fun k hk ↦ Finset.mem_Icc.mpr (hbdd k (Finset.mem_Icc.mp hk).1)) hcard_lt
    let S := (Finset.Icc 1 N).filter (fun k ↦ g k = r)
    have hdeg_pos : 0 < (Q + Polynomial.C (r : ℚ)).degree := by
      have : (Q + Polynomial.C (r : ℚ)).natDegree = Q.natDegree :=
        Polynomial.natDegree_add_C
      exact Polynomial.natDegree_pos_iff_degree_pos.mp (this ▸ Nat.pos_of_ne_zero hpos)
    have hroots : S.image (Nat.cast : ℕ → ℚ) ⊆ (Q + Polynomial.C (r : ℚ)).roots.toFinset := by
      intro q hq; rw [Finset.mem_image] at hq; obtain ⟨k, hk, rfl⟩ := hq
      rw [Multiset.mem_toFinset, Polynomial.mem_roots (Polynomial.ne_zero_of_degree_gt hdeg_pos),
        Polynomial.IsRoot]
      have hSk := Finset.mem_filter.mp hk
      have hPk := hP k (Finset.mem_Icc.mp hSk.1).1
      simp only [Q, Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul,
        Polynomial.eval_comp, Polynomial.eval_ofNat, Polynomial.eval_X, Polynomial.eval_C,
        Nat.cast_mul, Nat.cast_ofNat] at hPk ⊢
      rw [hPk, ← hSk.2]; push_cast [g]; ring
    have hle := Finset.card_le_card hroots
    rw [Finset.card_image_of_injective _ Nat.cast_injective] at hle
    have hle_roots : (Q + Polynomial.C (r : ℚ)).roots.toFinset.card ≤ Q.natDegree := by
      refine (Multiset.toFinset_card_le _).trans ?_
      simpa [Polynomial.natDegree_add_C] using
        Polynomial.card_roots_sub_C' (p := Q) (a := -(r : ℚ))
          (Polynomial.natDegree_pos_iff_degree_pos.mp (Nat.pos_of_ne_zero hpos))
    exact absurd (hle.trans hle_roots) (not_le_of_gt hfib)
  have hQ_const := Polynomial.eq_C_of_natDegree_eq_zero hQ_deg
  have h12 : Q.eval 1 = Q.eval 2 := by rw [hQ_const]; simp
  have hP1 : P.eval (6 : ℚ) = (f 6 : ℚ) := by simpa using hP 1 (by decide)
  have hP2 : P.eval (12 : ℚ) = (f 12 : ℚ) := by
    simpa [show ((6 * 2 : ℕ) : ℚ) = 12 by norm_num] using hP 2 (by decide)
  simp only [Q, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_comp,
    Polynomial.eval_ofNat, Polynomial.eval_X, Polynomial.eval_add, mul_one] at h12
  norm_num at h12
  rw [hP1, hP2] at h12
  have h12' : 7 * (f 6 : ℤ) - 31 = 7 * (f 12 : ℤ) - 49 := by
    exact_mod_cast (by linarith : 7 * (f 6 : ℚ) - 31 = 7 * (f 12 : ℚ) - 49)
  exact hdiff h12'

/-- `periodConfig` has `lcm(2, 3) = 6`, yet neither `linearFeasibleCount` nor `feasibleCount`
agrees with any polynomial of *any* degree on `S ≡ 0 (mod 6)`. -/
theorem witness5_ehrhart_period_fails :
    Nat.lcm (periodConfig.valence 0) (periodConfig.valence 1) = 6 ∧
      (¬ ∃ P : Polynomial ℚ, ∀ k : ℕ, 1 ≤ k →
        P.eval ((6 * k : ℕ) : ℚ) = (linearFeasibleCount periodConfig (6 * k) : ℚ)) ∧
      (¬ ∃ P : Polynomial ℚ, ∀ k : ℕ, 1 ≤ k →
        P.eval ((6 * k : ℕ) : ℚ) = (feasibleCount periodConfig (6 * k) : ℚ)) := by
  refine ⟨by decide, ?_, ?_⟩
  · have h6 : linearFeasibleCount periodConfig 6 = 4 := by
      simpa using (periodConfig_lin_range 1 le_rfl).symm
    have h12 : linearFeasibleCount periodConfig 12 = 7 := by
      simpa using (periodConfig_lin_range 2 (by decide)).symm
    refine no_poly_bounded_diff (linearFeasibleCount periodConfig) (fun k hk ↦ ?_) ?_
    · rw [← periodConfig_lin_range k hk]
      have hd1 : (18 * k + 6) / 7 * 7 ≤ 18 * k + 6 := Nat.div_mul_le_self _ 7
      have hd2 : 18 * k + 6 < 7 * ((18 * k + 6) / 7 + 1) :=
        Nat.lt_mul_div_succ (18 * k + 6) (by decide : 0 < 7)
      omega
    · rw [h6, h12]; decide
  · have h6 : feasibleCount periodConfig 6 = 4 := by
      have hb := periodConfig_ceil_bounds 1 le_rfl
      have hle4 : feasibleCount periodConfig 6 ≤ 4 := by simpa using hb.2
      rw [two_block_feasibleCount] at hle4 ⊢
      have hsub : ({0, 1, 2, 3} : Finset ℕ) ⊆ (Finset.range (6 + 1)).filter
          fun b ↦ IsValenceFeasible periodConfig ![6 - b, b] := by
        intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl | rfl <;>
          simp [isValenceFeasible_def, degreeDemand_apply, ceilDiv_def, periodConfig,
            Fin.sum_univ_two]
      have hcard := Finset.card_le_card hsub
      rw [show ({0, 1, 2, 3} : Finset ℕ).card = 4 by decide] at hcard
      omega
    have h12 : feasibleCount periodConfig 12 = 7 := by
      have hb := periodConfig_ceil_bounds 2 (by decide)
      have hle7 : feasibleCount periodConfig 12 ≤ 7 := by simpa using hb.2
      have h6_mem : 6 ∈ (Finset.range (12 + 1)).filter
          fun b ↦ IsValenceFeasible periodConfig ![12 - b, b] := by
        simp [isValenceFeasible_def, degreeDemand_apply, ceilDiv_def, periodConfig,
          Fin.sum_univ_two]
      rw [two_block_feasibleCount] at hle7 ⊢
      have hsub : (Finset.range 6 ∪ {6}) ⊆ (Finset.range (12 + 1)).filter
          fun b ↦ IsValenceFeasible periodConfig ![12 - b, b] := by
        intro b hb_m; simp only [Finset.mem_union, Finset.mem_range, Finset.mem_singleton] at hb_m
        rcases hb_m with hb_lt | rfl
        · simp only [Finset.mem_filter, Finset.mem_range, isValenceFeasible_def,
            degreeDemand_apply, ceilDiv_def, periodConfig, Fin.sum_univ_two, Matrix.of_apply,
            Matrix.cons_val_zero, Matrix.cons_val_one]; omega
        · exact h6_mem
      have hcard := Finset.card_le_card hsub
      rw [Finset.card_union_of_disjoint (by simp), Finset.card_range,
        Finset.card_singleton] at hcard
      omega
    refine no_poly_bounded_diff (feasibleCount periodConfig) (fun k hk ↦ ?_) ?_
    · have hb := periodConfig_ceil_bounds k hk
      have hd1 : (18 * k + 6) / 7 * 7 ≤ 18 * k + 6 := Nat.div_mul_le_self _ 7
      have hd2 : 18 * k - 1 < 7 * ((18 * k - 1) / 7 + 1) :=
        Nat.lt_mul_div_succ (18 * k - 1) (by decide : 0 < 7)
      omega
    · rw [h6, h12]; decide

/-- Empty-recession-cone counterexample (`m = 2`, `D = [[4, 4]]`, `v = [2]`): for all `S ≥ 2`,
both `linearFeasibleCount` and `feasibleCount` vanish identically (`natDegree = 0 < 1`). -/
theorem witness5_ehrhart_degree_fails :
    let cfg : ValenceSchema 1 2 := ⟨![2], fun t ↦ by fin_cases t; decide, !![4, 4]⟩
    (∀ S : ℕ, 2 ≤ S → linearFeasibleCount cfg S = 0 ∧ feasibleCount cfg S = 0) ∧
      (∀ P : Polynomial ℚ, (∀ k : ℕ, 1 ≤ k → P.eval ((2 * k : ℕ) : ℚ) = 0) →
        P.natDegree < 2 - 1) := by
  intro cfg
  refine ⟨fun S hS ↦ ⟨?_, ?_⟩, fun P hP ↦ ?_⟩
  · rw [two_block_linearFeasibleCount, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro b hb
    simp only [Finset.mem_filter, Finset.mem_range] at hb
    have hb_le : b ≤ S := Nat.lt_succ_iff.mp hb.1
    have hmem := hb.2
    rw [mem_compositionPolytope] at hmem
    have h2 := hmem.2
    simp only [Fin.sum_univ_one, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Nat.cast_ofNat, cfg] at h2
    have hS' : ((S - b : ℕ) : ℝ) = (S : ℝ) - (b : ℝ) := Nat.cast_sub hb_le
    rw [hS'] at h2
    have : (S : ℝ) ≤ 1 := by linarith
    exact absurd this (not_le_of_gt (by exact_mod_cast (by omega : 1 < S)))
  · rw [two_block_feasibleCount, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro b hb
    simp only [Finset.mem_filter, Finset.mem_range] at hb
    have hb_le : b ≤ S := Nat.lt_succ_iff.mp hb.1
    have hfeas := hb.2
    simp only [isValenceFeasible_def, degreeDemand_apply, ceilDiv_def,
      Fin.sum_univ_one, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, cfg] at hfeas
    omega
  · have hP0 : P = 0 := by
      by_contra hnz
      have hsub : ((Finset.Icc 1 (P.natDegree + 1)).image fun k : ℕ ↦ ((2 * k : ℕ) : ℚ)) ⊆
          P.roots.toFinset := by
        intro q hq; rw [Finset.mem_image] at hq; obtain ⟨k, hk, rfl⟩ := hq
        rw [Multiset.mem_toFinset, Polynomial.mem_roots hnz]
        exact hP k (Finset.mem_Icc.mp hk).1
      have hcard := Finset.card_le_card hsub
      rw [Finset.card_image_of_injective _ (fun a b h ↦ by norm_num at h; omega)] at hcard
      have hle := hcard.trans ((Multiset.toFinset_card_le _).trans (Polynomial.card_roots' P))
      simp only [Nat.card_Icc, Nat.add_sub_cancel] at hle; omega
    subst hP0; simp

/-- Non-positive linear coefficients (`c_0 = c_1 = 0 ≤ 0`) fail to prevent ceiling-infeasible
zombie compositions: `E_ceil(2) = 2 < 3 = C(3, 1)`. -/
theorem witness5_zombie_iff_nonpos_fails :
    let cfg : ValenceSchema 4 2 :=
      ⟨![2, 2, 2, 2], fun t ↦ by fin_cases t <;> decide, !![1, 0; 1, 0; 0, 1; 0, 1]⟩
    (∀ i, linearCoeff cfg i ≤ 0) ∧
      feasibleCount cfg 2 < Nat.choose (2 + 2 - 1) (2 - 1) := by
  have hw := neutralZeroSharpnessSchema_witness
  exact ⟨fun i ↦ (hw.1 i).le, hw.2.2.2⟩

/-- `zombieFractionLin` and `zombieFraction` are not non-decreasing in `S`: for `periodConfig`,
`z_lin(3) = 1/4 < 1/3 = z_lin(2)` and `z_ceil(4) = 2/5 < 1/2 = z_ceil(3)`. -/
theorem witness5_zombie_nonmonotone :
    zombieFractionLin periodConfig 3 < zombieFractionLin periodConfig 2 ∧
      zombieFraction periodConfig 4 < zombieFraction periodConfig 3 := by
  have hl2 : linearFeasibleCount periodConfig 2 = 2 := by
    rw [two_block_linearFeasibleCount]
    have h : (@Finset.filter ℕ
        (fun b ↦ (fun i : Fin 2 ↦ ((![2 - b, b] i : ℕ) : ℝ)) ∈
          compositionPolytope periodConfig)
        (Classical.decPred _) (Finset.range 3)) = {0, 1} := by
      ext b
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨hb, hmem⟩
        have h7 := (periodConfig_lin_mem 2 b (by omega)).mp hmem; omega
      · rintro (rfl | rfl) <;>
          exact ⟨by decide, (periodConfig_lin_mem 2 _ (by decide)).mpr (by decide)⟩
    rw [h]; decide
  have hl3 : linearFeasibleCount periodConfig 3 = 3 := by
    rw [two_block_linearFeasibleCount]
    have h : (@Finset.filter ℕ
        (fun b ↦ (fun i : Fin 2 ↦ ((![3 - b, b] i : ℕ) : ℝ)) ∈
          compositionPolytope periodConfig)
        (Classical.decPred _) (Finset.range 4)) = {0, 1, 2} := by
      ext b
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨hb, hmem⟩
        have h7 := (periodConfig_lin_mem 3 b (by omega)).mp hmem; omega
      · rintro (rfl | rfl | rfl) <;>
          exact ⟨by decide, (periodConfig_lin_mem 3 _ (by decide)).mpr (by decide)⟩
    rw [h]; decide
  have hc3 : feasibleCount periodConfig 3 = 2 := by
    rw [two_block_feasibleCount]
    have h : ((Finset.range 4).filter fun b ↦
        IsValenceFeasible periodConfig ![3 - b, b]) = {0, 1} := by
      ext b
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨hb, hfeas⟩
        interval_cases b
        · exact Or.inl rfl
        · exact Or.inr rfl
        · exact absurd hfeas (by decide)
        · exact absurd hfeas (by decide)
      · rintro (rfl | rfl) <;> exact ⟨by decide, by decide⟩
    rw [h]; decide
  have hc4 : feasibleCount periodConfig 4 = 3 := by
    rw [two_block_feasibleCount]
    have h : ((Finset.range 5).filter fun b ↦
        IsValenceFeasible periodConfig ![4 - b, b]) = {0, 1, 2} := by
      ext b
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨hb, hfeas⟩
        interval_cases b
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr rfl)
        · exact absurd hfeas (by decide)
        · exact absurd hfeas (by decide)
      · rintro (rfl | rfl | rfl) <;> exact ⟨by decide, by decide⟩
    rw [h]; decide
  have hs2 : (compSlice 2 2).card = 3 := by
    rw [card_compSlice_eq_choose (by decide : 0 < 2) 2]; decide
  have hs3 : (compSlice 2 3).card = 4 := by
    rw [card_compSlice_eq_choose (by decide : 0 < 2) 3]; decide
  have hs4 : (compSlice 2 4).card = 5 := by
    rw [card_compSlice_eq_choose (by decide : 0 < 2) 4]; decide
  constructor
  · simp only [zombieFractionLin, hl3, hl2, hs3, hs2]; norm_num
  · simp only [zombieFraction_def, hc4, hc3, hs4, hs3]; norm_num

/-- Unscaled polytope volume formula fails (`m = 2`, `D = [[2, 4]]`, `v = [2]`, `c = (0, 1)`):
`Δ₁ ⊆ P_val` gives volume ratio `1` and predicted asymptotic zombie fraction `0`, whereas
`E_lin(S) = E_ceil(S) = 2` for all `S ≥ 1`, so `z_lin(S), z_ceil(S) → 1`. -/
theorem witness5_volume_formula_fails :
    let cfg : ValenceSchema 1 2 := ⟨![2], fun t ↦ by fin_cases t; decide, !![2, 4]⟩
    let Δ₁ : Set (Fin 2 → ℝ) := { x | 0 ≤ x 0 ∧ 0 ≤ x 1 ∧ x 0 + x 1 = 1 }
    let μ : MeasureTheory.Measure (Fin 2 → ℝ) :=
      MeasureTheory.Measure.map (fun t : ℝ ↦ ![1 - t, t])
        (MeasureTheory.volume.restrict (Set.Icc 0 1))
    Δ₁ ⊆ compositionPolytope cfg ∧
      0 < μ.real Δ₁ ∧
      1 - μ.real (compositionPolytope cfg ∩ Δ₁) / μ.real Δ₁ = 0 ∧
      Filter.Tendsto (zombieFractionLin cfg) Filter.atTop (nhds 1) ∧
      Filter.Tendsto (zombieFraction cfg) Filter.atTop (nhds 1) := by
  intro cfg Δ₁ μ
  have hsub : Δ₁ ⊆ compositionPolytope cfg := by
    rintro x ⟨hx0, hx1, hsum⟩
    refine (mem_compositionPolytope cfg).mpr ⟨fun i ↦ by fin_cases i <;> assumption, ?_⟩
    simp only [cfg, Fin.sum_univ_one, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Nat.cast_ofNat]
    linarith
  have hinter : compositionPolytope cfg ∩ Δ₁ = Δ₁ := Set.inter_eq_right.mpr hsub
  have hmeas_Δ : MeasurableSet Δ₁ := by
    have h0 : MeasurableSet { x : Fin 2 → ℝ | 0 ≤ x 0 } :=
      measurableSet_le measurable_const (measurable_pi_apply 0)
    have h1 : MeasurableSet { x : Fin 2 → ℝ | 0 ≤ x 1 } :=
      measurableSet_le measurable_const (measurable_pi_apply 1)
    have h2 : MeasurableSet { x : Fin 2 → ℝ | x 0 + x 1 = 1 } :=
      measurableSet_eq_fun ((measurable_pi_apply 0).add (measurable_pi_apply 1)) measurable_const
    rw [show Δ₁ = { x : Fin 2 → ℝ | 0 ≤ x 0 } ∩ { x : Fin 2 → ℝ | 0 ≤ x 1 } ∩
        { x : Fin 2 → ℝ | x 0 + x 1 = 1 } by ext x; simp [Δ₁, and_assoc]]
    exact (h0.inter h1).inter h2
  have hpre : (fun t : ℝ ↦ (![1 - t, t] : Fin 2 → ℝ)) ⁻¹' Δ₁ = Set.Icc (0 : ℝ) 1 := by
    ext t
    simp only [Set.mem_preimage, Set.mem_Icc, Set.mem_ofPred_eq, Matrix.cons_val_zero,
      Matrix.cons_val_one, Δ₁]
    exact ⟨fun ⟨h1, h2, _⟩ ↦ ⟨h2, by linarith⟩,
      fun ⟨h1, h2⟩ ↦ ⟨by linarith, h1, by ring⟩⟩
  have hμΔ : μ Δ₁ = 1 := by
    have hφ : Measurable (fun t : ℝ ↦ (![1 - t, t] : Fin 2 → ℝ)) := by
      refine measurable_pi_iff.mpr fun i ↦ ?_
      fin_cases i
      · exact measurable_const.sub measurable_id
      · exact measurable_id
    rw [MeasureTheory.Measure.map_apply hφ hmeas_Δ, hpre,
      MeasureTheory.Measure.restrict_apply_self, Real.volume_Icc]
    norm_num
  have hμ_real : μ.real Δ₁ = 1 := by
    rw [MeasureTheory.Measure.real_def, hμΔ, ENNReal.toReal_one]
  have hlin_cnt : ∀ S : ℕ, 1 ≤ S → linearFeasibleCount cfg S = 2 := fun S hS ↦ by
    rw [two_block_linearFeasibleCount]
    have hfilt : (@Finset.filter ℕ
        (fun b ↦ (fun i : Fin 2 ↦ ((![S - b, b] i : ℕ) : ℝ)) ∈ compositionPolytope cfg)
        (Classical.decPred _) (Finset.range (S + 1))) = {0, 1} := by
      ext b
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨hb_lt, hmem⟩
        rw [mem_compositionPolytope] at hmem
        have h2 := hmem.2
        simp only [cfg, Fin.sum_univ_one, Fin.sum_univ_two, Matrix.of_apply,
          Matrix.cons_val_zero, Matrix.cons_val_one, Nat.cast_ofNat] at h2
        have hsubR : ((S - b : ℕ) : ℝ) = (S : ℝ) - (b : ℝ) := Nat.cast_sub (by omega)
        rw [hsubR] at h2
        have hb_le1 : b ≤ 1 := by exact_mod_cast (by linarith : (b : ℝ) ≤ 1)
        omega
      · rintro (rfl | rfl)
        · refine ⟨by omega, (mem_compositionPolytope cfg).mpr ⟨fun _ ↦ Nat.cast_nonneg _, ?_⟩⟩
          simp only [cfg, Fin.sum_univ_one, Fin.sum_univ_two, Matrix.of_apply,
            Matrix.cons_val_zero, Matrix.cons_val_one, Nat.cast_ofNat, Nat.sub_zero,
            Nat.cast_zero, mul_zero, add_zero]
          linarith
        · refine ⟨by omega, (mem_compositionPolytope cfg).mpr ⟨fun _ ↦ Nat.cast_nonneg _, ?_⟩⟩
          simp only [cfg, Fin.sum_univ_one, Fin.sum_univ_two, Matrix.of_apply,
            Matrix.cons_val_zero, Matrix.cons_val_one, Nat.cast_ofNat, Nat.cast_one, mul_one]
          rw [Nat.cast_sub hS, Nat.cast_one]
          linarith
    rw [hfilt]; decide
  have hceil_cnt : ∀ S : ℕ, 1 ≤ S → feasibleCount cfg S = 2 := fun S hS ↦ by
    rw [two_block_feasibleCount]
    have hfilt : ((Finset.range (S + 1)).filter fun b ↦
        IsValenceFeasible cfg ![S - b, b]) = {0, 1} := by
      ext b
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_insert, Finset.mem_singleton,
        isValenceFeasible_def, degreeDemand_apply, ceilDiv_def, cfg, Fin.sum_univ_one,
        Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
      omega
    rw [hfilt]; decide
  have htend_inv : Filter.Tendsto (fun S : ℕ ↦ 1 - (2 : ℝ) / ((S : ℝ) + 1)) Filter.atTop
      (nhds 1) := by
    have h0 := (tendsto_const_nhds (x := (2 : ℝ))).div_atTop
      (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (1 : ℝ))))
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub h0
  have hcard_slice : ∀ S : ℕ, ((compSlice 2 S).card : ℝ) = (S : ℝ) + 1 := fun S ↦ by
    rw [card_compSlice_eq_choose (by decide : 0 < 2) S]
    rw [show S + 2 - 1 = S + 1 by omega, show 2 - 1 = 1 by rfl, Nat.choose_one_right,
      Nat.cast_add, Nat.cast_one]
  refine ⟨hsub, hμ_real ▸ zero_lt_one, by rw [hinter, hμ_real]; norm_num, ?_, ?_⟩
  · refine htend_inv.congr' ((Filter.eventually_ge_atTop 1).mono fun S hS ↦ ?_)
    rw [zombieFractionLin, hlin_cnt S hS, hcard_slice S]; norm_num
  · refine htend_inv.congr' ((Filter.eventually_ge_atTop 1).mono fun S hS ↦ ?_)
    rw [zombieFraction_def, hceil_cnt S hS, hcard_slice S]; norm_num

end Witness5

/-! ### 6. Compatibility Clique Complex vs. General Partition Matroids -/

section Witness6

/-- `U_{2,3}` realized by compositions `α = [(1,0), (0,1), (1,1)]` in `ℕ²` is a rational
vector matroid and a partition matroid (`d = 2`) where every pair of distinct elements is
non-proportional and independent, yet the matroid is not a unit-capacity partition matroid and
`Set.univ` is dependent (`𝒞 ≠ M`). -/
theorem witness6_partition_not_unit :
    let α : Fin 3 → Fin 2 → ℕ := ![ ![1, 0], ![0, 1], ![1, 1] ]
    let M : Matroid (Fin 3) := Matroid.vectorMatroid ℚ (fun j i ↦ (α j i : ℚ)) Set.univ
    M = Matroid.unif 2 3 ∧
      M.IsPartitionMatroid ∧
      ¬ M.IsUnitPartitionMatroid ∧
      (∀ i j : Fin 3, i ≠ j → ¬ ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ a • α i = b • α j) ∧
      (∀ i j : Fin 3, i ≠ j → M.Indep {i, j}) ∧
      ¬ M.Indep Set.univ := by
  intro α M
  have hM_eq : M = Matroid.unif 2 3 := by
    refine Matroid.ext_indep rfl fun I (hIE : I ⊆ Set.univ) ↦ ?_
    rw [Matroid.vectorMatroid_indep_iff, Matroid.unif_indep_iff, and_iff_right hIE]
    by_cases hI : I = Set.univ
    · subst hI
      constructor
      · intro hli
        rw [Fintype.linearIndependent_iff] at hli
        let c : ↥(Set.univ : Set (Fin 3)) → ℚ := fun x ↦ if x.1 = 2 then -1 else 1
        have hc : ∑ x : ↥(Set.univ : Set (Fin 3)),
            c x • (fun i ↦ (α x.1 i : ℚ)) = 0 := by
          ext i
          have heq : (∑ x : ↥(Set.univ : Set (Fin 3)), c x • (fun i ↦ (α x.1 i : ℚ))) =
              ∑ j : Fin 3, (if j = 2 then (-1 : ℚ) else 1) • (fun i ↦ (α j i : ℚ)) :=
            Fintype.sum_equiv (Equiv.Set.univ (Fin 3)) _ _ fun _ ↦ rfl
          rw [heq, Fin.sum_univ_three]
          fin_cases i <;> simp [α]
        have h0 := hli c hc ⟨0, mem_univ 0⟩
        norm_num [c] at h0
      · intro hle
        have h3 : (Set.univ : Set (Fin 3)).encard = 3 := by
          rw [encard_univ, ENat.card_eq_coe_fintype_card, Fintype.card_fin]
          rfl
        rw [h3] at hle
        exact absurd hle (by decide)
    · have hex : ∃ j₀ : Fin 3, j₀ ∉ I := by
        by_contra h
        push Not at h
        exact hI (Set.eq_univ_iff_forall.mpr h)
      obtain ⟨j₀, hj₀⟩ := hex
      have hcard : I.encard ≤ 2 := by
        have hsub : I ⊆ (Set.univ \ {j₀}) := fun x hx ↦
          ⟨mem_univ _, fun hxj ↦ hj₀ (mem_singleton_iff.mp hxj ▸ hx)⟩
        have hfin : (Set.univ \ {j₀} : Set (Fin 3)).encard = 2 := by
          fin_cases j₀ <;> dsimp at *
          · rw [show (Set.univ \ {0} : Set (Fin 3)) = {1, 2} by ext x; fin_cases x <;> simp]
            exact encard_pair (by decide)
          · rw [show (Set.univ \ {1} : Set (Fin 3)) = {0, 2} by ext x; fin_cases x <;> simp]
            exact encard_pair (by decide)
          · rw [show (Set.univ \ {2} : Set (Fin 3)) = {0, 1} by ext x; fin_cases x <;> simp]
            exact encard_pair (by decide)
        exact (encard_le_encard hsub).trans_eq hfin
      refine iff_of_true ?_ hcard
      classical
      rw [Fintype.linearIndependent_iff]
      intro c hc x
      let c' : Fin 3 → ℚ := fun j ↦ if hj : j ∈ I then c ⟨j, hj⟩ else 0
      have hsum' : (∑ j : Fin 3, c' j • (fun i ↦ (α j i : ℚ))) = 0 := by
        have heq : (∑ j : Fin 3, c' j • (fun i ↦ (α j i : ℚ))) =
            ∑ y : I, c y • (fun i ↦ (α y.1 i : ℚ)) := by
          rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ I)
            (fun j ↦ c' j • (fun i ↦ (α j i : ℚ)))]
          have h0 : ∑ j ∈ Finset.univ.filter (· ∉ I),
              c' j • (fun i ↦ (α j i : ℚ)) = 0 :=
            Finset.sum_eq_zero fun j hj ↦ by simp [c', (Finset.mem_filter.mp hj).2]
          rw [h0, add_zero]
          exact Finset.sum_bij (fun j hj ↦ ⟨j, (Finset.mem_filter.mp hj).2⟩)
            (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ congrArg Subtype.val h)
            (fun y _ ↦ ⟨y.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, y.2⟩, rfl⟩)
            (fun j hj ↦ by simp [c', (Finset.mem_filter.mp hj).2])
        rw [heq, hc]
      have h0 : c' 0 + c' 2 = 0 := by
        simpa [Fin.sum_univ_three, α] using congrFun hsum' 0
      have h1 : c' 1 + c' 2 = 0 := by
        simpa [Fin.sum_univ_three, α] using congrFun hsum' 1
      have hj0 : c' j₀ = 0 := dite_eq_right_iff.mpr (fun h ↦ absurd h hj₀)
      have hall : ∀ j : Fin 3, c' j = 0 := fun j ↦ by
        fin_cases j₀ <;> fin_cases j <;> dsimp at * <;> linarith
      simpa [c', x.2] using hall x.1
  have hpart : (Matroid.unif 2 3).IsPartitionMatroid := by
    let P : Unit → Set (Fin 3) := fun _ ↦ Set.univ
    have hP : Pairwise (Disjoint on P) := fun _ _ h ↦ (h rfl).elim
    have hcov : (Set.univ : Set (Fin 3)) ⊆ ⋃ i, P i := fun _ _ ↦ mem_iUnion.mpr ⟨(), mem_univ _⟩
    have hunif_eq : Matroid.unif 2 3 = Matroid.partitionMatroid Set.univ P (fun _ ↦ 2) hP := by
      refine Matroid.ext_indep rfl fun I (hIE : I ⊆ Set.univ) ↦ ?_
      rw [Matroid.unif_indep_iff, Matroid.partitionMatroid_indep_iff_of_subset hcov,
        and_iff_right hIE]
      exact ⟨fun h _ ↦ by simpa [P] using h, fun h ↦ by simpa [P] using h ()⟩
    exact hunif_eq ▸ Matroid.isPartitionMatroid_partitionMatroid Set.univ P (fun _ ↦ 2) hP hcov
  have hnot_unit : ¬ (Matroid.unif 2 3).IsUnitPartitionMatroid := by
    rintro ⟨S, hS, hsub, hcov, hMeq⟩
    have hcov' : (Matroid.unif 2 3).E ⊆ ⋃ B : S, B.1 := by rw [← sUnion_eq_iUnion, hcov]
    have hle1 : ∀ B : S, B.1.encard ≤ 1 := fun B ↦ by
      by_contra hlt
      rw [not_le, Set.one_lt_encard_iff_nontrivial] at hlt
      obtain ⟨x, hx, y, hy, hxy⟩ := hlt
      have hind : (Matroid.unif 2 3).Indep {x, y} :=
        Matroid.unif_indep_iff.mpr (by rw [encard_pair hxy]; norm_num)
      rw [hMeq, Matroid.partitionMatroid_indep_iff_of_subset hcov'] at hind
      have hcap := hind.2 B
      have hsub_pair : ({x, y} : Set (Fin 3)) ⊆ ({x, y} : Set (Fin 3)) ∩ B.1 := fun z hz ↦
        ⟨hz, hz.elim (fun h ↦ h ▸ hx) (fun h ↦ h ▸ hy)⟩
      have h2le1 := (encard_le_encard hsub_pair).trans hcap
      rw [encard_pair hxy] at h2le1
      exact absurd h2le1 (by decide)
    have huniv_ind : (Matroid.unif 2 3).Indep Set.univ := by
      rw [hMeq, Matroid.partitionMatroid_indep_iff_of_subset hcov']
      exact ⟨Set.Subset.refl _, fun B ↦ (encard_le_encard inter_subset_right).trans (hle1 B)⟩
    rw [Matroid.unif_indep_iff, encard_univ, ENat.card_eq_coe_fintype_card,
      Fintype.card_fin] at huniv_ind
    exact absurd huniv_ind (by decide)
  have hnonprop :
      ∀ i j : Fin 3, i ≠ j → ¬ ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ a • α i = b • α j := by
    intro i j hij ⟨a, b, ha, hb, heq⟩
    have h0 := congrFun heq 0
    have h1 := congrFun heq 1
    clear heq
    fin_cases i <;> fin_cases j <;> simp [α] at h0 h1 <;> omega
  have hpair_ind : ∀ i j : Fin 3, i ≠ j → M.Indep {i, j} := fun i j hij ↦ by
    rw [hM_eq, Matroid.unif_indep_iff, encard_pair hij]
    norm_num
  have huniv_dep : ¬ M.Indep Set.univ := by
    rw [hM_eq, Matroid.unif_indep_iff, encard_univ, ENat.card_eq_coe_fintype_card, Fintype.card_fin]
    decide
  exact ⟨hM_eq, hM_eq ▸ hpart, hM_eq ▸ hnot_unit, hnonprop, hpair_ind, huniv_dep⟩

end Witness6


end Papers.arxiv_2606_21363
