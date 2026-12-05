module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nathan Claudet, "The 27-qubit
   Counterexample to the LU-LC Conjecture is Minimal", arXiv:2603.25219,
   https://arxiv.org/abs/2603.25219. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_25219.Defs
public import Papers.arxiv_2603_25219.TriorthogonalBijection

import Papers.arxiv_2603_25219.PivotOps
import Papers.arxiv_2603_25219.QuantumOps
import Papers.arxiv_2603_25219.TwoLCOps
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Set.Card
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Appendix Lemmas 7–8: Pivoting Preserves Reduction Properties

This module proves:

* `localCompSet_adj_of_mem_indep` and `twoLocalComp_adj_of_mem_indep`: 1- and 2-local
  complementations on subsets of an independent set `I` do not alter edges incident to `I`.
* `pivoting_preserves_properties_odd` and `pivoting_preserves_properties_even`
  (**Appendix Lemma 7**, `lemma:pivoting_preserves_properties`, `main.tex:903-938`): pivoting a
  bipartite graph `(G, S)` on an edge `a ~ b` (`a ∈ S, b ∈ Sᶜ`) preserves bipartiteness,
  2-incidence (Property 4), and Property 5 (deleting `b` when `b` has even degree).
* `prop5_of_pivotPermRel`: `Prop5` is invariant under `PivotPermRel` on `BipartiteTriGraph V`.
* `all_odd_after_pivoting` (**Appendix Lemma 8**, `lemma:all_odd_after_pivoting`,
  `main.tex:941-955`): if `b ∈ Sᶜ` is the unique even-degree vertex of a bipartite graph `(G, S)`,
  then every vertex of `G ∧ ab - b` has odd degree.
-/

public section

noncomputable section

open Complex Matrix Finset
open scoped BigOperators

namespace Papers.arxiv_2603_25219

private lemma z2_cases (a : ZMod 2) : a = 0 ∨ a = 1 := by revert a; decide
private lemma z2_add_self (a : ZMod 2) : a + a = 0 := by revert a; decide

private lemma natCast_z2_eq_one_iff (n : ℕ) : (n : ZMod 2) = 1 ↔ Odd n := by
  rw [← Nat.not_even_iff_odd, ← ZMod.natCast_eq_zero_iff_even]
  rcases z2_cases (n : ZMod 2) with h | h <;> simp [h]

/-! ### 1. Single-qubit and graph-state unitary helpers -/

private lemma zRot_add_two_pi_mul_int (α : ℝ) (k : ℤ) :
    zRot (α + 2 * Real.pi * k) = zRot α := by
  induction k using Int.induction_on generalizing α with
  | zero => simp
  | succ n ih =>
    have h : α + 2 * Real.pi * ((n : ℤ) + 1 : ℤ) = (α + 2 * Real.pi * (n : ℤ)) + 2 * Real.pi := by
      push_cast; ring
    rw [h, zRot_add_two_pi, ih]
  | pred n ih =>
    have h : α + 2 * Real.pi * (-(n : ℤ) - 1 : ℤ) =
        (α + 2 * Real.pi * (-(n : ℤ) : ℤ)) + -(2 * Real.pi) := by push_cast; ring
    rw [h]
    have hsub : ∀ β : ℝ, zRot (β + -(2 * Real.pi)) = zRot β := fun β ↦ by
      have := zRot_add_two_pi (β + -(2 * Real.pi))
      simpa using this.symm
    rw [hsub, ih]

private lemma xRot_add_two_pi_mul_int (α : ℝ) (k : ℤ) :
    xRot (α + 2 * Real.pi * k) = xRot α := by
  rw [xRot_eq, xRot_eq, zRot_add_two_pi_mul_int]

private lemma hadamard_mul_zRot_mul_hadamard (α : ℝ) :
    hadamard * zRot α * hadamard = xRot α := (xRot_eq α).symm

private lemma hadamard_mul_xRot_mul_hadamard (α : ℝ) :
    hadamard * xRot α * hadamard = zRot α := by
  rw [xRot_eq]
  simp only [mul_assoc]
  rw [hadamard_mul_self, mul_one, ← mul_assoc hadamard hadamard, hadamard_mul_self, one_mul]

private lemma zRot_pi_mul_self : zRot Real.pi * zRot Real.pi = 1 := by
  rw [← zRot_add]
  have h : Real.pi + Real.pi = 0 + 2 * Real.pi * (1 : ℤ) := by push_cast; ring
  rw [h, zRot_add_two_pi_mul_int, zRot_zero]

private lemma xRot_pi_graphState {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (w : V) :
    let : DecidableRel G.Adj := Classical.decRel G.Adj
    tensorLin (fun v ↦ if v = w then xRot Real.pi else 1) (graphState G) =
      tensorLin (fun v ↦ if G.Adj w v then zRot Real.pi else 1) (graphState G) := by
  classical
  have hInd : G.IsIndepSet (({w} : Finset V) : Set V) := by
    intro x hx y hy hxy
    simp only [Finset.coe_singleton, Set.mem_singleton_iff] at hx hy
    exact (hxy (hx.trans hy.symm)).elim
  have hL : (fun v : V ↦ if v = w then xRot Real.pi else 1) =
      (fun v : V ↦ if v ∈ ({w} : Finset V) then xRot Real.pi else zRot 0) := by
    ext v; by_cases hv : v = w <;> simp [hv]
  have hR : (fun v : V ↦ if G.Adj w v then zRot Real.pi else 1) =
      (fun v : V ↦ zRot (if G.Adj w v then Real.pi else 0)) := by
    ext v; by_cases hv : G.Adj w v <;> simp [hv]
  dsimp only
  rw [hL, hR]
  ext y
  rw [tensorLin_xRot_zRot_graphState G {w} hInd, tensorLin_zRot_ofLp]
  rw [graphState_ofLp_eq_graphPhase]
  have hZ1 : (∏ v ∈ ({w} : Finset V)ᶜ,
      if y v = 0 then (1 : ℂ) else Complex.exp (Complex.I * (0 : ℝ))) = 1 :=
    Finset.prod_eq_one fun v _ ↦ by split_ifs <;> simp
  rw [hZ1, one_mul, Finset.prod_singleton]
  have hcard : (({w} : Finset V)ᶜ.filter fun v ↦ G.Adj w v ∧ y v = 1) =
      Finset.univ.filter fun v : V ↦ G.Adj w v ∧ y v = 1 := by
    ext v; simp only [Finset.mem_filter, Finset.mem_compl, Finset.mem_singleton, Finset.mem_univ,
      true_and]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨(G.ne_of_adj h.1).symm, h⟩⟩
  rw [hcard]
  have hRprod : (∏ v : V, if y v = 0 then (1 : ℂ) else
        Complex.exp (Complex.I * ((if G.Adj w v then Real.pi else 0 : ℝ) : ℂ))) =
      (-1 : ℂ) ^ (Finset.univ.filter fun v : V ↦ G.Adj w v ∧ y v = 1).card := by
    have hterm : ∀ v : V,
        (if y v = 0 then (1 : ℂ) else
          Complex.exp (Complex.I * ((if G.Adj w v then Real.pi else 0 : ℝ) : ℂ))) =
        if G.Adj w v ∧ y v = 1 then (-1 : ℂ) else 1 := fun v ↦ by
      by_cases h1 : G.Adj w v <;> rcases z2_cases (y v) with h2 | h2
      · simp [h1, h2]
      · simp [h1, h2, show (1 : ZMod 2) ≠ 0 by decide, mul_comm Complex.I, Complex.exp_pi_mul_I]
      · simp [h1, h2]
      · simp [h1, h2, show (1 : ZMod 2) ≠ 0 by decide]
    rw [Finset.prod_congr rfl fun v _ ↦ hterm v, ← Finset.prod_filter, Finset.prod_const]
  have hLval : (if Odd (Finset.univ.filter fun v : V ↦ G.Adj w v ∧ y v = 1).card then
        Complex.exp (Complex.I * (Real.pi : ℝ)) else (1 : ℂ)) =
      (-1 : ℂ) ^ (Finset.univ.filter fun v : V ↦ G.Adj w v ∧ y v = 1).card := by
    rw [mul_comm Complex.I, Complex.exp_pi_mul_I]
    rcases Nat.even_or_odd (Finset.univ.filter fun v : V ↦ G.Adj w v ∧ y v = 1).card with he | ho
    · rw [he.neg_one_pow, ite_eq_right (Nat.not_odd_iff_even.mpr he)]
    · rw [ho.neg_one_pow, ite_eq_left ho]
  rw [hLval, hRprod]

/-! ### 2. Commutation of `localCompSet` and `twoLocalComp` on subsets of an independent set -/

/-- A 1-local complementation on `B ⊆ I` leaves all edges incident to an independent set `I`
unchanged. -/
theorem localCompSet_adj_of_mem_indep {V : Type*} (G : SimpleGraph V) (I B : Set V)
    (hI : G.IsIndepSet I) (hBI : B ⊆ I) {u : V} (hu : u ∈ I) (v : V) :
    (localCompSet G B).Adj u v ↔ G.Adj u v := by
  rw [localCompSet_adj]
  have hemp : {x ∈ B | G.Adj x u ∧ G.Adj x v} = ∅ := by
    ext x; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    rintro ⟨hx, hxu, _⟩; exact hI (hBI hx) hu (G.ne_of_adj hxu) hxu
  rw [hemp, Set.ncard_empty, show Odd (0 : ℕ) ↔ False by decide]
  simp only [iff_false, not_not]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨G.ne_of_adj h, h⟩⟩

/-- A 2-local complementation on `S ⊆ I` leaves all edges incident to an independent set `I`
unchanged. -/
theorem twoLocalComp_adj_of_mem_indep {V : Type*} (G : SimpleGraph V) (I S : Set V)
    (hI : G.IsIndepSet I) (hSI : S ⊆ I) {u : V} (hu : u ∈ I) (v : V) :
    (twoLocalComp G S).Adj u v ↔ G.Adj u v := by
  rw [twoLocalComp_adj]
  have hemp : {x ∈ S | G.Adj x u ∧ G.Adj x v} = ∅ := by
    ext x; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    rintro ⟨hx, hxu, _⟩; exact hI (hSI hx) hu (G.ne_of_adj hxu) hxu
  rw [hemp, Set.ncard_empty]
  simp only [Nat.zero_mod, OfNat.zero_ne_ofNat, iff_false, not_not]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨G.ne_of_adj h, h⟩⟩

private lemma twoLocalComp_localCompSet_comm {V : Type*} (G : SimpleGraph V) (I S B : Set V)
    (hI : G.IsIndepSet I) (hSI : S ⊆ I) (hBI : B ⊆ I) :
    twoLocalComp (localCompSet G B) S = localCompSet (twoLocalComp G S) B := by
  ext u v
  rw [twoLocalComp_adj, localCompSet_adj, localCompSet_adj, twoLocalComp_adj]
  by_cases huv : u = v
  · subst huv; simp
  · have hsetS : {x ∈ S | (localCompSet G B).Adj x u ∧ (localCompSet G B).Adj x v} =
        {x ∈ S | G.Adj x u ∧ G.Adj x v} := by
      ext x; simp only [Set.mem_ofPred_eq]
      exact and_congr_right fun hx ↦ and_congr
        (localCompSet_adj_of_mem_indep G I B hI hBI (hSI hx) u)
        (localCompSet_adj_of_mem_indep G I B hI hBI (hSI hx) v)
    have hsetB : {x ∈ B | (twoLocalComp G S).Adj x u ∧ (twoLocalComp G S).Adj x v} =
        {x ∈ B | G.Adj x u ∧ G.Adj x v} := by
      ext x; simp only [Set.mem_ofPred_eq]
      exact and_congr_right fun hx ↦ and_congr
        (twoLocalComp_adj_of_mem_indep G I S hI hSI (hBI hx) u)
        (twoLocalComp_adj_of_mem_indep G I S hI hSI (hBI hx) v)
    rw [hsetS, hsetB]
    simp only [huv, ne_eq, not_false_eq_true, true_and]
    tauto

private lemma localCompSet_localCompSet_symmDiff {V : Type*} [Finite V]
    (G : SimpleGraph V) (I A B : Set V)
    (hI : G.IsIndepSet I) (hAI : A ⊆ I) (hBI : B ⊆ I) :
    localCompSet (localCompSet G A) B = localCompSet G (symmDiff A B) := by
  classical
  let : Fintype V := Fintype.ofFinite V
  ext u v
  rw [localCompSet_adj, localCompSet_adj, localCompSet_adj]
  by_cases huv : u = v
  · subst huv; simp
  · have hsetB : {x ∈ B | (localCompSet G A).Adj x u ∧ (localCompSet G A).Adj x v} =
        {x ∈ B | G.Adj x u ∧ G.Adj x v} := by
      ext x; simp only [Set.mem_ofPred_eq]
      exact and_congr_right fun hx ↦ and_congr
        (localCompSet_adj_of_mem_indep G I A hI hAI (hBI hx) u)
        (localCompSet_adj_of_mem_indep G I A hI hAI (hBI hx) v)
    rw [hsetB]
    have hodd_symm :
        Odd (Set.ncard {x ∈ symmDiff A B | G.Adj x u ∧ G.Adj x v}) ↔
        ¬ (Odd (Set.ncard {x ∈ A | G.Adj x u ∧ G.Adj x v}) ↔
          Odd (Set.ncard {x ∈ B | G.Adj x u ∧ G.Adj x v})) := by
      have hcard_z2 : ∀ T : Set V,
          ((Set.ncard {x ∈ T | G.Adj x u ∧ G.Adj x v} : ℕ) : ZMod 2) =
            ∑ x : V, if x ∈ T ∧ G.Adj x u ∧ G.Adj x v then (1 : ZMod 2) else 0 := fun T ↦ by
        have hEq : ({x ∈ T | G.Adj x u ∧ G.Adj x v} : Set V) =
            ((Finset.univ.filter fun x : V ↦ x ∈ T ∧ G.Adj x u ∧ G.Adj x v) : Set V) := by
          ext x; simp
        rw [hEq, Set.ncard_coe_finset, Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_filter]
        simp
      have hsum_sd :
          (∑ x : V, if x ∈ symmDiff A B ∧ G.Adj x u ∧ G.Adj x v then (1 : ZMod 2) else 0) =
          (∑ x : V, if x ∈ A ∧ G.Adj x u ∧ G.Adj x v then (1 : ZMod 2) else 0) +
          (∑ x : V, if x ∈ B ∧ G.Adj x u ∧ G.Adj x v then (1 : ZMod 2) else 0) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        by_cases hA : x ∈ A <;> by_cases hB : x ∈ B <;> by_cases hC : G.Adj x u ∧ G.Adj x v <;>
          simp [Set.mem_symmDiff, hA, hB, hC, z2_add_self]
      rw [← natCast_z2_eq_one_iff, ← natCast_z2_eq_one_iff, ← natCast_z2_eq_one_iff,
        hcard_z2, hcard_z2, hcard_z2, hsum_sd]
      rcases z2_cases (∑ x : V, if x ∈ A ∧ G.Adj x u ∧ G.Adj x v then (1 : ZMod 2) else 0) with
        h1 | h1 <;>
      rcases z2_cases (∑ x : V, if x ∈ B ∧ G.Adj x u ∧ G.Adj x v then (1 : ZMod 2) else 0) with
        h2 | h2 <;>
      simp [h1, h2, z2_add_self]
    rw [hodd_symm]
    simp only [huv, ne_eq, not_false_eq_true, true_and]
    tauto

/-! ### 3. Appendix Lemma 7 (`lemma:pivoting_preserves_properties`) -/

private lemma xRot_neg_pi_div_four_mul_decomp (d : ℕ) :
    xRot (-(Real.pi / 4) * (d : ℝ)) =
      (if Odd d then xRot (Real.pi / 4) else 1) *
      (if d % 4 = 1 ∨ d % 4 = 2 then xRot (Real.pi / 2) else 1) *
      (if 1 ≤ d % 8 ∧ d % 8 ≤ 4 then xRot Real.pi else 1) := by
  set m : ℕ := d / 8
  have hmod8 : d = 8 * m + d % 8 := (Nat.div_add_mod d 8).symm
  let q : ℤ := -(m : ℤ)
  have hshift : -(Real.pi / 4) * (d : ℝ) =
      -(Real.pi / 4) * ((d % 8 : ℕ) : ℝ) + 2 * Real.pi * (q : ℝ) := by
    have hd_cast : (d : ℝ) = 8 * (m : ℝ) + ((d % 8 : ℕ) : ℝ) := by exact_mod_cast hmod8
    have hq_cast : (q : ℝ) = -(m : ℝ) := by simp [q]
    rw [hd_cast, hq_cast]; ring
  rw [hshift, xRot_add_two_pi_mul_int]
  have hodd_iff : Odd d ↔ d % 8 = 1 ∨ d % 8 = 3 ∨ d % 8 = 5 ∨ d % 8 = 7 := by
    rw [Nat.odd_iff]; omega
  have h4_iff : (d % 4 = 1 ∨ d % 4 = 2) ↔ d % 8 = 1 ∨ d % 8 = 2 ∨ d % 8 = 5 ∨ d % 8 = 6 := by
    omega
  rw [ite_congr (propext hodd_iff) (fun _ ↦ rfl) (fun _ ↦ rfl),
    ite_congr (propext h4_iff) (fun _ ↦ rfl) (fun _ ↦ rfl)]
  have hr_cases : d % 8 = 0 ∨ d % 8 = 1 ∨ d % 8 = 2 ∨ d % 8 = 3 ∨
      d % 8 = 4 ∨ d % 8 = 5 ∨ d % 8 = 6 ∨ d % 8 = 7 := by omega
  rcases hr_cases with h | h | h | h | h | h | h | h
  · simp [h]
  · have h1 : xRot (-(Real.pi / 4) * ((1 : ℕ) : ℝ)) =
        xRot (Real.pi / 4 + Real.pi / 2 + Real.pi) := by
      rw [← xRot_add_two_pi_mul_int _ 1]; apply congrArg xRot; push_cast; ring
    simpa [h, ← xRot_add] using h1
  · have h1 : xRot (-(Real.pi / 4) * ((2 : ℕ) : ℝ)) = xRot (Real.pi / 2 + Real.pi) := by
      rw [← xRot_add_two_pi_mul_int _ 1]; apply congrArg xRot; push_cast; ring
    simpa [h, ← xRot_add] using h1
  · have h1 : xRot (-(Real.pi / 4) * ((3 : ℕ) : ℝ)) = xRot (Real.pi / 4 + Real.pi) := by
      rw [← xRot_add_two_pi_mul_int _ 1]; apply congrArg xRot; push_cast; ring
    simpa [h, ← xRot_add] using h1
  · have h1 : xRot (-(Real.pi / 4) * ((4 : ℕ) : ℝ)) = xRot Real.pi := by
      rw [← xRot_add_two_pi_mul_int _ 1]; apply congrArg xRot; push_cast; ring
    simpa [h] using h1
  · have h1 : xRot (-(Real.pi / 4) * ((5 : ℕ) : ℝ)) = xRot (Real.pi / 4 + Real.pi / 2) := by
      rw [← xRot_add_two_pi_mul_int _ 1]; apply congrArg xRot; push_cast; ring
    simpa [h, ← xRot_add] using h1
  · have h1 : xRot (-(Real.pi / 4) * ((6 : ℕ) : ℝ)) = xRot (Real.pi / 2) := by
      rw [← xRot_add_two_pi_mul_int _ 1]; apply congrArg xRot; push_cast; ring
    simpa [h] using h1
  · have h1 : xRot (-(Real.pi / 4) * ((7 : ℕ) : ℝ)) = xRot (Real.pi / 4) := by
      rw [← xRot_add_two_pi_mul_int _ 1]; apply congrArg xRot; push_cast; ring
    simpa [h] using h1

private lemma xRot_neg_pi_div_two_mul_decomp (k : ℕ) :
    xRot (-(Real.pi / 2) * (k : ℝ)) =
      (if Odd k then xRot (Real.pi / 2) else 1) *
      (if k % 4 = 1 ∨ k % 4 = 2 then xRot Real.pi else 1) := by
  set m : ℕ := k / 4
  have hmod4 : k = 4 * m + k % 4 := (Nat.div_add_mod k 4).symm
  let q : ℤ := -(m : ℤ)
  have hshift : -(Real.pi / 2) * (k : ℝ) =
      -(Real.pi / 2) * ((k % 4 : ℕ) : ℝ) + 2 * Real.pi * (q : ℝ) := by
    have hk_cast : (k : ℝ) = 4 * (m : ℝ) + ((k % 4 : ℕ) : ℝ) := by exact_mod_cast hmod4
    have hq_cast : (q : ℝ) = -(m : ℝ) := by simp [q]
    rw [hk_cast, hq_cast]; ring
  rw [hshift, xRot_add_two_pi_mul_int]
  have hodd_iff : Odd k ↔ k % 4 = 1 ∨ k % 4 = 3 := by rw [Nat.odd_iff]; omega
  rw [ite_congr (propext hodd_iff) (fun _ ↦ rfl) (fun _ ↦ rfl)]
  have hr_cases : k % 4 = 0 ∨ k % 4 = 1 ∨ k % 4 = 2 ∨ k % 4 = 3 := by omega
  rcases hr_cases with h | h | h | h
  · simp [h]
  · have h1 : xRot (-(Real.pi / 2) * ((1 : ℕ) : ℝ)) = xRot (Real.pi / 2 + Real.pi) := by
      rw [← xRot_add_two_pi_mul_int _ 1]; apply congrArg xRot; push_cast; ring
    simpa [h, ← xRot_add] using h1
  · have h1 : xRot (-(Real.pi / 2) * ((2 : ℕ) : ℝ)) = xRot Real.pi := by
      rw [← xRot_add_two_pi_mul_int _ 1]; apply congrArg xRot; push_cast; ring
    simpa [h] using h1
  · have h1 : xRot (-(Real.pi / 2) * ((3 : ℕ) : ℝ)) = xRot (Real.pi / 2) := by
      rw [← xRot_add_two_pi_mul_int _ 1]; apply congrArg xRot; push_cast; ring
    simpa [h] using h1

private lemma pivoting_preserves_core {V : Type*} [Finite V]
    (G : SimpleGraph V) (S : Set V) (hBip : IsBipartiteOn G S)
    (h2inc : IsTwoIncident G S) (hP5 : Prop5 G S)
    {a b : V} (ha : a ∈ S) (hb : b ∈ Sᶜ) (hab : G.Adj a b) :
    let Gp := pivot G a b
    let Sall := symmDiff S {a, b}
    let S' : Set V := if Odd (Set.ncard (G.neighborSet b)) then Sall else S \ {a}
    IsTwoIncident Gp S' ∧ Prop5 Gp S' := by
  classical
  let : Fintype V := Fintype.ofFinite V
  have hBip' := (isBipartiteOn_iff G S).mp hBip
  have hne : a ≠ b := G.ne_of_adj hab
  have hbnotS : b ∉ S := hb
  set Gp : SimpleGraph V := pivot G a b
  set Sall : Set V := symmDiff S {a, b}
  have hBip_p : IsBipartiteOn Gp Sall := isBipartiteOn_pivot G S hBip ha hb hab
  have hBip_p' := (isBipartiteOn_iff Gp Sall).mp hBip_p
  have hmem_Sall : ∀ u : V, u ∈ Sall ↔ (u ∈ S ∧ u ≠ a) ∨ u = b := fun u ↦ by
    simp only [Sall, Set.mem_symmDiff, Set.mem_insert_iff, Set.mem_singleton_iff]
    by_cases hua : u = a
    · rw [hua]; simp [ha, hne]
    · by_cases hub : u = b
      · rw [hub]; simp [hbnotS, hne.symm]
      · simp [hua, hub]
  have haC_p : a ∉ Sall := fun h ↦ by
    rcases (hmem_Sall a).mp h with ⟨_, hne'⟩ | hne'
    · exact hne' rfl
    · exact hne hne'
  have hbS_p : b ∈ Sall := (hmem_Sall b).mpr (Or.inr rfl)
  let Sf : Finset V := S.toFinset
  have hSf_coe : (Sf : Set V) = S := Set.coe_toFinset S
  set d : ℕ := (Sf.filter (G.Adj b)).card
  have hd_eq : Set.ncard (G.neighborSet b) = d := by
    dsimp only [d]; rw [← Set.ncard_coe_finset]; congr 1; ext u
    simp only [SimpleGraph.mem_neighborSet, Finset.mem_coe, Finset.mem_filter, Sf,
      Set.mem_toFinset]
    refine ⟨fun hbu ↦ ⟨?_, hbu⟩, fun h ↦ h.2⟩
    by_contra huS; exact hBip'.2 hb huS (G.ne_of_adj hbu) hbu
  let S'f : Finset V := if Odd d then Sall.toFinset else Sf.erase a
  let B : Finset V := if d % 4 = 1 ∨ d % 4 = 2 then {b} else ∅
  have hS'f_sub : (S'f : Set V) ⊆ Sall := by
    intro u hu
    by_cases hodd : Odd d
    · simp only [S'f, hodd, ↓reduceIte, Set.coe_toFinset] at hu; exact hu
    · simp only [S'f, hodd, ↓reduceIte, Finset.coe_erase, Set.mem_sdiff, hSf_coe,
        Set.mem_singleton_iff] at hu
      exact (hmem_Sall u).mpr (Or.inl hu)
  have hB_sub : (B : Set V) ⊆ Sall := by
    intro u hu
    by_cases h4 : d % 4 = 1 ∨ d % 4 = 2
    · simp only [B, h4, ↓reduceIte, Finset.coe_singleton, Set.mem_singleton_iff] at hu
      exact hu ▸ hbS_p
    · simp [B, h4] at hu
  have hS'f_coe : (S'f : Set V) = if Odd (Set.ncard (G.neighborSet b)) then Sall else S \ {a} := by
    rw [hd_eq]; by_cases hodd : Odd d <;> simp [S'f, hodd, hSf_coe]
  have hS'f_mem : ∀ v : V, v ∈ S'f ↔ (v ∈ S ∧ v ≠ a) ∨ (Odd d ∧ v = b) := fun v ↦ by
    by_cases hodd : Odd d
    · simp only [S'f, hodd, ↓reduceIte, Set.mem_toFinset, true_and]; exact hmem_Sall v
    · simp only [S'f, hodd, ↓reduceIte, Finset.mem_erase, Sf, Set.mem_toFinset, false_and,
        or_false, and_comm]
  have hB_mem : ∀ v : V, v ∈ B ↔ (d % 4 = 1 ∨ d % 4 = 2) ∧ v = b := fun v ↦ by
    by_cases h4 : d % 4 = 1 ∨ d % 4 = 2 <;> simp [B, h4]
  have hab2 : (twoLocalComp G S).Adj a b :=
    (twoLocalComp_adj_of_mem_indep G S S hBip'.1 subset_rfl ha b).mpr hab
  let piFlag : Prop := 1 ≤ d % 8 ∧ d % 8 ≤ 4
  let θ₁ : V → ℝ := fun v ↦
    if v = b then 0 else
    (if (twoLocalComp G S).Adj a v ∧ (twoLocalComp G S).Adj b v then Real.pi else 0) +
    (if v = a then Real.pi / 4 else -(Real.pi / 4) * ((Sf.filter (G.Adj v)).card : ℝ)) +
    (if piFlag ∧ Gp.Adj b v then Real.pi else 0) +
    (Real.pi / 2) * ((B.filter (Gp.Adj v)).card : ℝ)
  have hstate1 :
      tensorLin (fun v ↦ if v ∈ S'f then xRot (Real.pi / 4) else zRot (θ₁ v))
        (graphState (localCompSet Gp (B : Set V))) =
      graphState (pivot (twoLocalComp G S) a b) := by
    have hGp_eq : graphState Gp =
        tensorLin (fun v ↦ if v = a ∨ v = b then hadamard else 1) (graphState G) :=
      (pivot_unitary_bipartite G S hBip hab).symm
    have hB_unit := localCompSet_unitary Gp B (hBip_p'.1.mono hB_sub)
    rw [← hB_unit]
    have hcomp1 := LinearMap.congr_fun
      (tensorLin_comp (fun v ↦ if v ∈ S'f then xRot (Real.pi / 4) else zRot (θ₁ v))
        (fun v ↦ if v ∈ B then xRot (Real.pi / 2)
          else zRot (-(Real.pi / 2) * ((B.filter (Gp.Adj v)).card : ℝ))))
      (graphState Gp)
    rw [LinearMap.comp_apply] at hcomp1
    rw [hcomp1]
    have hXpi : tensorLin (fun v ↦ if piFlag ∧ Gp.Adj b v then zRot Real.pi else 1)
          (graphState Gp) =
        tensorLin (fun v ↦ if piFlag ∧ v = b then xRot Real.pi else 1) (graphState Gp) := by
      by_cases hp : piFlag
      · simpa [hp] using (xRot_pi_graphState Gp b).symm
      · simp [hp]
    let Umid : V → Matrix.unitaryGroup (ZMod 2) ℂ := fun v ↦
      if v = b then
        (if Odd d then xRot (Real.pi / 4) else 1) *
          (if d % 4 = 1 ∨ d % 4 = 2 then xRot (Real.pi / 2) else 1)
      else if v ∈ S'f then xRot (Real.pi / 4)
      else zRot ((if (twoLocalComp G S).Adj a v ∧ (twoLocalComp G S).Adj b v then Real.pi else 0) +
        (if v = a then Real.pi / 4 else -(Real.pi / 4) * ((Sf.filter (G.Adj v)).card : ℝ)))
    have hfac1 : (fun v ↦
        (if v ∈ S'f then xRot (Real.pi / 4) else zRot (θ₁ v)) *
        (if v ∈ B then xRot (Real.pi / 2)
          else zRot (-(Real.pi / 2) * ((B.filter (Gp.Adj v)).card : ℝ)))) =
        fun v ↦ Umid v * (if piFlag ∧ Gp.Adj b v then zRot Real.pi else 1) := by
      funext v
      have hB_card0 : ∀ w ∈ Sall, (B.filter (Gp.Adj w)).card = 0 := fun w hw ↦ by
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro x hx hadj
        exact hBip_p'.1 hw (hB_sub hx) (Gp.ne_of_adj hadj) hadj
      have hGp_b0 : ∀ w ∈ Sall, ¬ Gp.Adj b w := fun w hw hadj ↦
        hBip_p'.1 hbS_p hw (Gp.ne_of_adj hadj) hadj
      by_cases hvb : v = b
      · rw [hvb]
        have hnb := hGp_b0 b hbS_p
        have hc0 := hB_card0 b hbS_p
        simp only [Umid, hS'f_mem, hB_mem, hbnotS, false_and, false_or, and_true, ↓reduceIte,
          hnb, and_false, mul_one, θ₁, zRot_zero, hc0, Nat.cast_zero, mul_zero]
      · have hvB : v ∉ B := fun h ↦ hvb ((hB_mem v).mp h).2
        by_cases hvS' : v ∈ S'f
        · have hvAll : v ∈ Sall := hS'f_sub hvS'
          simp only [Umid, hvb, hvS', hvB, ↓reduceIte, hGp_b0 v hvAll, hB_card0 v hvAll, and_false,
            Nat.cast_zero, mul_zero, zRot_zero, mul_one]
        · simp only [Umid, θ₁, hvb, hvS', hvB, ↓reduceIte, ← zRot_add]
          by_cases hp : piFlag ∧ Gp.Adj b v
          · rw [ite_eq_left hp, ite_eq_left hp, ← zRot_add]
            apply congrArg zRot; ring
          · rw [ite_eq_right hp, ite_eq_right hp, mul_one]
            apply congrArg zRot; ring
    have hstepA := LinearMap.congr_fun
      (tensorLin_comp Umid (fun v ↦ if piFlag ∧ Gp.Adj b v then zRot Real.pi else 1))
      (graphState Gp)
    have hstepB := LinearMap.congr_fun
      (tensorLin_comp Umid (fun v ↦ if piFlag ∧ v = b then xRot Real.pi else 1))
      (graphState Gp)
    rw [LinearMap.comp_apply] at hstepA hstepB
    rw [hfac1, ← hstepA, hXpi, hstepB, hGp_eq]
    have hstepC := LinearMap.congr_fun
      (tensorLin_comp (fun v ↦ Umid v * (if piFlag ∧ v = b then xRot Real.pi else 1))
        (fun v ↦ if v = a ∨ v = b then hadamard else 1))
      (graphState G)
    rw [LinearMap.comp_apply] at hstepC
    rw [hstepC]
    have h2lc := twoLocalComp_unitary G Sf (hSf_coe.symm ▸ h2inc)
    rw [hSf_coe] at h2lc
    have hpiv2 := pivot_unitary_general (twoLocalComp G S) hab2
    have hZcancel : tensorLin
        (fun v ↦ if (twoLocalComp G S).Adj a v ∧ (twoLocalComp G S).Adj b v then zRot Real.pi
          else 1)
        (tensorLin (fun v ↦ if v = a ∨ v = b then hadamard else 1)
          (graphState (twoLocalComp G S))) =
        graphState (pivot (twoLocalComp G S) a b) := by
      rw [hpiv2]
      have hcompZ := LinearMap.congr_fun
        (tensorLin_comp
          (fun v ↦ if (twoLocalComp G S).Adj a v ∧ (twoLocalComp G S).Adj b v then zRot Real.pi
            else 1)
          (fun v ↦ if (twoLocalComp G S).Adj a v ∧ (twoLocalComp G S).Adj b v then zRot Real.pi
            else 1))
        (graphState (pivot (twoLocalComp G S) a b))
      rw [LinearMap.comp_apply] at hcompZ
      rw [hcompZ]
      have h1 : (fun v ↦
          (if (twoLocalComp G S).Adj a v ∧ (twoLocalComp G S).Adj b v then zRot Real.pi else 1) *
          (if (twoLocalComp G S).Adj a v ∧ (twoLocalComp G S).Adj b v then zRot Real.pi else 1)) =
          fun _ ↦ 1 := by
        ext v; by_cases h : (twoLocalComp G S).Adj a v ∧ (twoLocalComp G S).Adj b v
        · simp [h, zRot_pi_mul_self]
        · simp [h]
      rw [h1, tensorLin_one, LinearMap.id_apply]
    rw [← hZcancel, ← h2lc]
    have hR1 := LinearMap.congr_fun
      (tensorLin_comp
        (fun v ↦ if (twoLocalComp G S).Adj a v ∧ (twoLocalComp G S).Adj b v then zRot Real.pi
          else 1)
        (fun v ↦ if v = a ∨ v = b then hadamard else 1))
      (tensorLin (fun v ↦ if v ∈ Sf then xRot (Real.pi / 4)
        else zRot (-(Real.pi / 4) * ((Sf.filter (G.Adj v)).card : ℝ))) (graphState G))
    rw [LinearMap.comp_apply] at hR1
    rw [hR1]
    have hR2 := LinearMap.congr_fun
      (tensorLin_comp
        (fun v ↦
          (if (twoLocalComp G S).Adj a v ∧ (twoLocalComp G S).Adj b v then zRot Real.pi else 1) *
          (if v = a ∨ v = b then hadamard else 1))
        (fun v ↦ if v ∈ Sf then xRot (Real.pi / 4)
          else zRot (-(Real.pi / 4) * ((Sf.filter (G.Adj v)).card : ℝ))))
      (graphState G)
    rw [LinearMap.comp_apply] at hR2
    rw [hR2]
    congr 2
    funext v
    by_cases hva : v = a
    · rw [hva]
      have hna_S' : a ∉ S'f := fun h ↦ haC_p (hS'f_sub h)
      have hna_C : ¬ ((twoLocalComp G S).Adj a a ∧ (twoLocalComp G S).Adj b a) := fun h ↦
        (twoLocalComp G S).loopless.irrefl a h.1
      have ha_Sf : a ∈ Sf := Set.mem_toFinset.mpr ha
      simp only [Umid, hne, hna_S', hna_C, ha_Sf, ↓reduceIte, and_false, mul_one, true_or,
        one_mul, zero_add]
      rw [← hadamard_mul_xRot_mul_hadamard, mul_assoc, hadamard_mul_self, mul_one]
    · by_cases hvb : v = b
      · rw [hvb]
        have hnb_C : ¬ ((twoLocalComp G S).Adj a b ∧ (twoLocalComp G S).Adj b b) := fun h ↦
          (twoLocalComp G S).loopless.irrefl b h.2
        have hb_Sf : b ∉ Sf := by simp [Sf, hbnotS]
        simp only [Umid, hnb_C, hb_Sf, ↓reduceIte, and_true, or_true, one_mul]
        rw [← xRot_neg_pi_div_four_mul_decomp d, ← hadamard_mul_zRot_mul_hadamard]
        have hcard_eq : (Sf.filter (G.Adj b)).card = d := rfl
        rw [hcard_eq, mul_assoc, hadamard_mul_self, mul_one]
      · have hmem_iff : v ∈ S'f ↔ v ∈ Sf := by simp [hS'f_mem, hva, hvb, Sf]
        by_cases hvS : v ∈ Sf
        · have hvS' : v ∈ S'f := hmem_iff.mpr hvS
          have hnoC : ¬ ((twoLocalComp G S).Adj a v ∧ (twoLocalComp G S).Adj b v) := fun ⟨hav, _⟩ ↦
            hBip'.1 ha (Set.mem_toFinset.mp hvS) (Ne.symm hva)
              ((twoLocalComp_adj_of_mem_indep G S S hBip'.1 subset_rfl ha v).mp hav)
          simp [Umid, hva, hvb, hvS, hvS', hnoC]
        · have hvS' : v ∉ S'f := fun h ↦ hvS (hmem_iff.mp h)
          simp only [Umid, hva, hvb, hvS, hvS', ↓reduceIte, and_false, mul_one, or_self]
          by_cases hC : (twoLocalComp G S).Adj a v ∧ (twoLocalComp G S).Adj b v
          · simp [hC, zRot_add]
          · simp [hC]
  have hInd_B_S' : (localCompSet Gp (B : Set V)).IsIndepSet (S'f : Set V) := by
    intro u hu v hv hne' hadj
    rw [localCompSet_adj_of_mem_indep Gp Sall (B : Set V) hBip_p'.1 hB_sub (hS'f_sub hu) v] at hadj
    exact hBip_p'.1 (hS'f_sub hu) (hS'f_sub hv) hne' hadj
  obtain ⟨h2inc_B, _, hgraph_eq⟩ :=
    twoLC_xRotation_unique (localCompSet Gp (B : Set V)) (pivot (twoLocalComp G S) a b)
      S'f hInd_B_S' θ₁ hstate1
  have h2inc_p : IsTwoIncident Gp (S'f : Set V) := by
    rw [isTwoIncident_iff] at h2inc_B ⊢
    refine ⟨hBip_p'.1.mono hS'f_sub, ?_, ?_⟩
    · intro u hu v hv huv
      have hset : {x ∈ (S'f : Set V) | Gp.Adj x u ∧ Gp.Adj x v} =
          {x ∈ (S'f : Set V) | (localCompSet Gp (B : Set V)).Adj x u ∧
            (localCompSet Gp (B : Set V)).Adj x v} := by
        ext x; simp only [Set.mem_ofPred_eq]
        exact and_congr_right fun hx ↦ and_congr
          (localCompSet_adj_of_mem_indep Gp Sall (B : Set V) hBip_p'.1 hB_sub (hS'f_sub hx) u).symm
          (localCompSet_adj_of_mem_indep Gp Sall (B : Set V) hBip_p'.1 hB_sub (hS'f_sub hx) v).symm
      rw [hset]; exact h2inc_B.2.1 u hu v hv huv
    · intro u hu v hv w hw huv huw hvw
      have hset : {x ∈ (S'f : Set V) | Gp.Adj x u ∧ Gp.Adj x v ∧ Gp.Adj x w} =
          {x ∈ (S'f : Set V) | (localCompSet Gp (B : Set V)).Adj x u ∧
            (localCompSet Gp (B : Set V)).Adj x v ∧ (localCompSet Gp (B : Set V)).Adj x w} := by
        ext x; simp only [Set.mem_ofPred_eq]
        have hloc : ∀ z : V, x ∈ (S'f : Set V) →
            (Gp.Adj x z ↔ (localCompSet Gp (B : Set V)).Adj x z) := fun z hx ↦
          (localCompSet_adj_of_mem_indep Gp Sall (B : Set V) hBip_p'.1 hB_sub (hS'f_sub hx) z).symm
        exact and_congr_right fun hx ↦
          and_congr (hloc u hx) (and_congr (hloc v hx) (hloc w hx))
      rw [hset]; exact h2inc_B.2.2 u hu v hv w hw huv huw hvw
  -- Part 2: Prove `Prop5 Gp (S'f : Set V)` via `oneLC_xRotation`!
  have hP5_p : Prop5 Gp (S'f : Set V) := by
    rw [prop5_iff]
    rintro ⟨A', hA'_sub, hA'_eq⟩
    have hK_eq : pivot (twoLocalComp G S) a b = localCompSet Gp (symmDiff A' (B : Set V)) := by
      rw [hgraph_eq, twoLocalComp_localCompSet_comm Gp Sall (S'f : Set V) (B : Set V)
          hBip_p'.1 hS'f_sub hB_sub,
        hA'_eq, localCompSet_localCompSet_symmDiff Gp Sall A' (B : Set V)
          hBip_p'.1 (hA'_sub.trans hS'f_sub) hB_sub]
    let Df : Finset V := (symmDiff A' (B : Set V)).toFinset
    have hDf_coe : (Df : Set V) = symmDiff A' (B : Set V) := Set.coe_toFinset _
    have hDf_sub : (Df : Set V) ⊆ Sall := by
      rw [hDf_coe]
      intro u hu
      rcases Set.mem_symmDiff.mp hu with ⟨h1, _⟩ | ⟨h2, _⟩
      · exact hS'f_sub (hA'_sub h1)
      · exact hB_sub h2
    set K : SimpleGraph V := localCompSet Gp (Df : Set V)
    have hK_piv : pivot K a b = twoLocalComp G S := by
      have hKe : K = pivot (twoLocalComp G S) a b := by rw [hK_eq, ← hDf_coe]
      rw [hKe, pivot_pivot _ hab2]
    have habK : K.Adj a b := by
      rw [K.adj_comm, localCompSet_adj_of_mem_indep Gp Sall (Df : Set V) hBip_p'.1 hDf_sub hbS_p a,
        Gp.adj_comm]
      exact (pivot_adj G hab a b).mpr ⟨hne, by simp⟩
    set ka : ℕ := (Df.filter (Gp.Adj a)).card
    let Af : Finset V := (Df.erase b) ∪ (if Odd ka then {a} else ∅)
    have hAf_sub : (Af : Set V) ⊆ S := by
      intro u hu
      simp only [Af, Finset.coe_union, Set.mem_union, Finset.coe_erase, Set.mem_sdiff,
        Set.mem_singleton_iff] at hu
      rcases hu with ⟨huD, hub⟩ | hua
      · rcases (hmem_Sall u).mp (hDf_sub huD) with ⟨huS, _⟩ | rfl
        · exact huS
        · exact (hub rfl).elim
      · by_cases ho : Odd ka
        · simp only [ho, ↓reduceIte, Finset.coe_singleton, Set.mem_singleton_iff] at hua
          exact hua ▸ ha
        · simp [ho] at hua
    let piFlag2 : Prop := ka % 4 = 1 ∨ ka % 4 = 2
    let θ₂ : V → ℝ := fun v ↦
      if v = a then 0 else
      (if K.Adj a v ∧ K.Adj b v then Real.pi else 0) +
      (if v = b then (if b ∈ Df then Real.pi / 2 else 0)
        else -(Real.pi / 2) * ((Df.filter (Gp.Adj v)).card : ℝ)) +
      (if piFlag2 ∧ G.Adj a v then Real.pi else 0)
    have hstate2 :
        tensorLin (fun v ↦ if v ∈ Af then xRot (Real.pi / 2) else zRot (θ₂ v)) (graphState G) =
        graphState (twoLocalComp G S) := by
      have hXpi2 : tensorLin (fun v ↦ if piFlag2 ∧ G.Adj a v then zRot Real.pi else 1)
            (graphState G) =
          tensorLin (fun v ↦ if piFlag2 ∧ v = a then xRot Real.pi else 1) (graphState G) := by
        by_cases hp : piFlag2
        · simpa [hp] using (xRot_pi_graphState G a).symm
        · simp [hp]
      let U2 : V → Matrix.unitaryGroup (ZMod 2) ℂ := fun v ↦
        if v = a then (if Odd ka then xRot (Real.pi / 2) else 1)
        else if v ∈ Af then xRot (Real.pi / 2)
        else zRot ((if K.Adj a v ∧ K.Adj b v then Real.pi else 0) +
          (if v = b then (if b ∈ Df then Real.pi / 2 else 0)
            else -(Real.pi / 2) * ((Df.filter (Gp.Adj v)).card : ℝ)))
      have hfac2 : (fun v ↦ if v ∈ Af then xRot (Real.pi / 2) else zRot (θ₂ v)) =
          fun v ↦ U2 v * (if piFlag2 ∧ G.Adj a v then zRot Real.pi else 1) := by
        ext v
        by_cases hva : v = a
        · rw [hva]
          have ha_notD : a ∉ Df := fun h ↦ haC_p (hDf_sub h)
          have ha_mem_Af : a ∈ Af ↔ Odd ka := by by_cases ho : Odd ka <;> simp [Af, ho, ha_notD]
          by_cases ho : Odd ka
          · simp [U2, ha_mem_Af.mpr ho, ho]
          · simp [U2, mt ha_mem_Af.mp ho, ho, θ₂]
        · by_cases hvA : v ∈ Af
          · have hvS : v ∈ S := hAf_sub hvA
            have hna : ¬ G.Adj a v := fun hadj ↦ hBip'.1 ha hvS (G.ne_of_adj hadj) hadj
            simp [U2, hva, hvA, hna]
          · simp only [U2, θ₂, hva, hvA, ↓reduceIte]
            by_cases hp : piFlag2 ∧ G.Adj a v
            · simp [hp, zRot_add]
            · simp [hp]
      have hstepA2 := LinearMap.congr_fun
        (tensorLin_comp U2 (fun v ↦ if piFlag2 ∧ G.Adj a v then zRot Real.pi else 1))
        (graphState G)
      have hstepB2 := LinearMap.congr_fun
        (tensorLin_comp U2 (fun v ↦ if piFlag2 ∧ v = a then xRot Real.pi else 1))
        (graphState G)
      rw [LinearMap.comp_apply] at hstepA2 hstepB2
      rw [hfac2, ← hstepA2, hXpi2, hstepB2]
      have hpivK := pivot_unitary_general K habK
      rw [hK_piv] at hpivK
      have hZK : tensorLin (fun v ↦ if K.Adj a v ∧ K.Adj b v then zRot Real.pi else 1)
            (tensorLin (fun v ↦ if v = a ∨ v = b then hadamard else 1) (graphState K)) =
          graphState (twoLocalComp G S) := by
        rw [hpivK]
        have hcompZ := LinearMap.congr_fun
          (tensorLin_comp
            (fun v ↦ if K.Adj a v ∧ K.Adj b v then zRot Real.pi else 1)
            (fun v ↦ if K.Adj a v ∧ K.Adj b v then zRot Real.pi else 1))
          (graphState (twoLocalComp G S))
        rw [LinearMap.comp_apply] at hcompZ
        rw [hcompZ]
        have h1 : (fun v ↦ (if K.Adj a v ∧ K.Adj b v then zRot Real.pi else 1) *
            (if K.Adj a v ∧ K.Adj b v then zRot Real.pi else 1)) = fun _ ↦ 1 := by
          ext v; by_cases h : K.Adj a v ∧ K.Adj b v
          · simp [h, zRot_pi_mul_self]
          · simp [h]
        rw [h1, tensorLin_one, LinearMap.id_apply]
      rw [← hZK, ← localCompSet_unitary Gp Df (hBip_p'.1.mono hDf_sub),
        ← pivot_unitary_bipartite G S hBip hab]
      have hC1 := LinearMap.congr_fun
        (tensorLin_comp (fun v ↦ if K.Adj a v ∧ K.Adj b v then zRot Real.pi else 1)
          (fun v ↦ if v = a ∨ v = b then hadamard else 1))
        (tensorLin (fun v ↦ if v ∈ Df then xRot (Real.pi / 2)
            else zRot (-(Real.pi / 2) * ((Df.filter (Gp.Adj v)).card : ℝ)))
          (tensorLin (fun v ↦ if v = a ∨ v = b then hadamard else 1) (graphState G)))
      rw [LinearMap.comp_apply] at hC1; rw [hC1]
      have hC2 := LinearMap.congr_fun
        (tensorLin_comp
          (fun v ↦ (if K.Adj a v ∧ K.Adj b v then zRot Real.pi else 1) *
            (if v = a ∨ v = b then hadamard else 1))
          (fun v ↦ if v ∈ Df then xRot (Real.pi / 2)
            else zRot (-(Real.pi / 2) * ((Df.filter (Gp.Adj v)).card : ℝ))))
        (tensorLin (fun v ↦ if v = a ∨ v = b then hadamard else 1) (graphState G))
      rw [LinearMap.comp_apply] at hC2; rw [hC2]
      have hC3 := LinearMap.congr_fun
        (tensorLin_comp
          (fun v ↦ ((if K.Adj a v ∧ K.Adj b v then zRot Real.pi else 1) *
            (if v = a ∨ v = b then hadamard else 1)) *
            (if v ∈ Df then xRot (Real.pi / 2)
              else zRot (-(Real.pi / 2) * ((Df.filter (Gp.Adj v)).card : ℝ))))
          (fun v ↦ if v = a ∨ v = b then hadamard else 1))
        (graphState G)
      rw [LinearMap.comp_apply] at hC3; rw [hC3]
      congr 2
      funext v
      have hCK_notSall : ∀ w : V, K.Adj a w ∧ K.Adj b w → w ∉ Sall := fun w ⟨_, hbw⟩ hw ↦ by
        have hbw' : Gp.Adj b w :=
          (localCompSet_adj_of_mem_indep Gp Sall (Df : Set V) hBip_p'.1 hDf_sub hbS_p w).mp hbw
        exact hBip_p'.1 hbS_p hw (Gp.ne_of_adj hbw') hbw'
      have hDf_card0 : ∀ w ∈ Sall, (Df.filter (Gp.Adj w)).card = 0 := fun w hw ↦ by
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro x hx hadj
        exact hBip_p'.1 hw (hDf_sub hx) (Gp.ne_of_adj hadj) hadj
      by_cases hva : v = a
      · rw [hva]
        have ha_notD : a ∉ Df := fun h ↦ haC_p (hDf_sub h)
        have ha_notCK : ¬ (K.Adj a a ∧ K.Adj b a) := fun h ↦ K.loopless.irrefl a h.1
        simp only [U2, ha_notCK, ha_notD, ↓reduceIte, true_or, one_mul, and_true]
        rw [hadamard_mul_zRot_mul_hadamard]
        have hcard_ka : (Df.filter (Gp.Adj a)).card = ka := rfl
        rw [hcard_ka, xRot_neg_pi_div_two_mul_decomp ka]
      · by_cases hvb : v = b
        · rw [hvb]
          have hb_notA : b ∉ Af := by by_cases ho : Odd ka <;> simp [Af, ho, hne.symm]
          have hb_notCK : ¬ (K.Adj a b ∧ K.Adj b b) := fun h ↦ K.loopless.irrefl b h.2
          simp only [U2, hne.symm, hb_notA, hb_notCK, ↓reduceIte, or_true, one_mul, and_false,
            mul_one, zero_add]
          by_cases hbD : b ∈ Df
          · simp [hbD, hadamard_mul_xRot_mul_hadamard]
          · simp [hbD, hDf_card0 b hbS_p]
        · have hv_mem_Af : v ∈ Af ↔ v ∈ Df := by
            by_cases ho : Odd ka <;> simp [Af, ho, hva, hvb]
          by_cases hvD : v ∈ Df
          · have hvA : v ∈ Af := hv_mem_Af.mpr hvD
            have hv_notCK : ¬ (K.Adj a v ∧ K.Adj b v) := fun h ↦ hCK_notSall v h (hDf_sub hvD)
            simp [U2, hva, hvA, hvD, hvb, hv_notCK]
          · have hvA : v ∉ Af := fun h ↦ hvD (hv_mem_Af.mp h)
            simp only [U2, hva, hvA, hvD, hvb, ↓reduceIte, or_self, and_false, mul_one]
            by_cases hC : K.Adj a v ∧ K.Adj b v
            · simp [hC, zRot_add]
            · simp [hC]
    obtain ⟨_, hEqA⟩ := oneLC_xRotation G (twoLocalComp G S) Af (hBip'.1.mono hAf_sub) θ₂ hstate2
    exact (prop5_iff G S).mp hP5 ⟨(Af : Set V), hAf_sub, hEqA⟩
  dsimp only
  rw [← hS'f_coe]
  exact ⟨h2inc_p, hP5_p⟩

/-- **Appendix Lemma 7 (odd case, `lemma:pivoting_preserves_properties`, `main.tex:903-910`)**:
pivoting a bipartite graph `(G, S)` on an edge `a ~ b` (`a ∈ S`, `b ∈ Sᶜ`) where `b` has odd
degree preserves bipartiteness, 2-incidence, and Property 5. -/
theorem pivoting_preserves_properties_odd {V : Type*} [Finite V]
    (G : SimpleGraph V) (S : Set V) (hBip : IsBipartiteOn G S)
    (h2inc : IsTwoIncident G S) (hP5 : Prop5 G S)
    {a b : V} (ha : a ∈ S) (hb : b ∈ Sᶜ) (hab : G.Adj a b)
    (hodd : Odd (Set.ncard (G.neighborSet b))) :
    IsBipartiteOn (pivot G a b) (symmDiff S {a, b}) ∧
    IsTwoIncident (pivot G a b) (symmDiff S {a, b}) ∧
    Prop5 (pivot G a b) (symmDiff S {a, b}) := by
  have hcore := pivoting_preserves_core G S hBip h2inc hP5 ha hb hab
  dsimp only at hcore
  simp only [hodd, ↓reduceIte] at hcore
  exact ⟨isBipartiteOn_pivot G S hBip ha hb hab, hcore.1, hcore.2⟩

/-- **Appendix Lemma 7 (even case, `lemma:pivoting_preserves_properties`, `main.tex:903-910`)**:
pivoting a bipartite graph `(G, S)` on an edge `a ~ b` (`a ∈ S`, `b ∈ Sᶜ`) where `b` has even
degree and deleting `b` preserves bipartiteness, 2-incidence, and Property 5. -/
theorem pivoting_preserves_properties_even {V : Type*} [Finite V]
    (G : SimpleGraph V) (S : Set V) (hBip : IsBipartiteOn G S)
    (h2inc : IsTwoIncident G S) (hP5 : Prop5 G S)
    {a b : V} (ha : a ∈ S) (hb : b ∈ Sᶜ) (hab : G.Adj a b)
    (heven : Even (Set.ncard (G.neighborSet b))) :
    let G' : SimpleGraph {v : V // v ≠ b} := (pivot G a b).induce {v : V | v ≠ b}
    let S' : Set {v : V // v ≠ b} := {v | v.1 ∈ S \ {a}}
    IsBipartiteOn G' S' ∧ IsTwoIncident G' S' ∧ Prop5 G' S' := by
  classical
  have hcore := pivoting_preserves_core G S hBip h2inc hP5 ha hb hab
  dsimp only at hcore
  have hnot_odd : ¬ Odd (Set.ncard (G.neighborSet b)) := Nat.not_odd_iff_even.mpr heven
  simp only [hnot_odd, ↓reduceIte] at hcore
  set Gp := pivot G a b
  set Sall := symmDiff S {a, b}
  have hBip_p := (isBipartiteOn_iff Gp Sall).mp (isBipartiteOn_pivot G S hBip ha hb hab)
  have hS_sub : S \ {a} ⊆ Sall := fun u ⟨huS, hua⟩ ↦
    Set.mem_symmDiff.mpr (Or.inl ⟨huS, fun h ↦ by
      rcases h with rfl | rfl
      · exact hua rfl
      · exact hb huS⟩)
  have hbSall : b ∈ Sall := Set.mem_symmDiff.mpr (Or.inr ⟨Or.inr rfl, hb⟩)
  have hcompl_Sall : ∀ u : {v : V // v ≠ b}, u ∉ ({v : {v : V // v ≠ b} | v.1 ∈ S \ {a}}) →
      u.1 ∈ Sallᶜ := fun u hu huAll ↦ by
    rcases Set.mem_symmDiff.mp huAll with ⟨huS, hnot⟩ | ⟨hor, hnotS⟩
    · exact hu ⟨huS, fun hua ↦ hnot (Or.inl hua)⟩
    · rcases hor with h_a | h_b
      · exact hnotS (h_a ▸ ha)
      · exact u.2 h_b
  have hBip_sub : IsBipartiteOn (Gp.induce {v : V | v ≠ b}) {v | v.1 ∈ S \ {a}} := by
    rw [isBipartiteOn_iff]
    refine ⟨fun u hu v hv huv hadj ↦
        hBip_p.1 (hS_sub hu) (hS_sub hv) (Subtype.coe_ne_coe.mpr huv) hadj,
      fun u hu v hv huv hadj ↦
        hBip_p.2 (hcompl_Sall u hu) (hcompl_Sall v hv) (Subtype.coe_ne_coe.mpr huv) hadj⟩
  have hncard_eq : ∀ (P : V → Prop),
      Set.ncard {x : ↥({v : V | v ≠ b} : Set V) |
          x ∈ ({v : ↥({v : V | v ≠ b} : Set V) | v.1 ∈ S \ {a}} : Set _) ∧ P x.1} =
      Set.ncard {x ∈ S \ {a} | P x} := fun P ↦ by
    have hEq : (Subtype.val '' {x : ↥({v : V | v ≠ b} : Set V) |
        x ∈ ({v : ↥({v : V | v ≠ b} : Set V) | v.1 ∈ S \ {a}} : Set _) ∧ P x.1}) =
        {x ∈ S \ {a} | P x} := by
      ext y; simp only [Set.mem_image, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨x, hx, rfl⟩; exact hx
      · rintro ⟨hy, hPy⟩
        have hyb : y ≠ b := fun h ↦ hb (h ▸ hy.1)
        exact ⟨⟨y, hyb⟩, ⟨hy, hPy⟩, rfl⟩
    rw [← hEq, Set.ncard_image_of_injective _ Subtype.val_injective]
  have h2inc_sub : IsTwoIncident (Gp.induce {v : V | v ≠ b}) {v | v.1 ∈ S \ {a}} := by
    have h2p := (isTwoIncident_iff _ _).mp hcore.1
    rw [isTwoIncident_iff]
    refine ⟨(isBipartiteOn_iff _ _).mp hBip_sub |>.1, ?_, ?_⟩
    · intro u hu v hv huv
      simp only [SimpleGraph.induce_adj]
      rw [hncard_eq (fun x ↦ Gp.Adj x u.1 ∧ Gp.Adj x v.1)]
      exact h2p.2.1 u.1 hu v.1 hv (Subtype.coe_ne_coe.mpr huv)
    · intro u hu v hv w hw huv huw hvw
      simp only [SimpleGraph.induce_adj]
      rw [hncard_eq (fun x ↦ Gp.Adj x u.1 ∧ Gp.Adj x v.1 ∧ Gp.Adj x w.1)]
      exact h2p.2.2 u.1 hu v.1 hv w.1 hw (Subtype.coe_ne_coe.mpr huv) (Subtype.coe_ne_coe.mpr huw)
        (Subtype.coe_ne_coe.mpr hvw)
  have hP5_sub : Prop5 (Gp.induce {v : V | v ≠ b}) {v | v.1 ∈ S \ {a}} := by
    rw [prop5_iff]
    rintro ⟨A', hA'_sub, hA'_eq⟩
    let A : Set V := Subtype.val '' A'
    have hA_sub : A ⊆ S \ {a} := by rintro _ ⟨x, hx, rfl⟩; exact hA'_sub hx
    apply (prop5_iff Gp (S \ {a})).mp hcore.2
    refine ⟨A, hA_sub, ?_⟩
    ext u v
    by_cases hub : u = b
    · rw [hub, twoLocalComp_adj_of_mem_indep Gp Sall (S \ {a}) hBip_p.1 hS_sub hbSall v,
        localCompSet_adj_of_mem_indep Gp Sall A hBip_p.1 (hA_sub.trans hS_sub) hbSall v]
    · by_cases hvb : v = b
      · rw [hvb, SimpleGraph.adj_comm, SimpleGraph.adj_comm (localCompSet Gp A),
          twoLocalComp_adj_of_mem_indep Gp Sall (S \ {a}) hBip_p.1 hS_sub hbSall u,
          localCompSet_adj_of_mem_indep Gp Sall A hBip_p.1 (hA_sub.trans hS_sub) hbSall u]
      · have hpt := congrFun (congrFun (congrArg SimpleGraph.Adj hA'_eq) ⟨u, hub⟩) ⟨v, hvb⟩
        simp only [twoLocalComp_adj, localCompSet_adj, SimpleGraph.induce_adj] at hpt ⊢
        have hncS := hncard_eq (fun x ↦ Gp.Adj x u ∧ Gp.Adj x v)
        have hncA : Set.ncard {x ∈ A' | Gp.Adj x.1 u ∧ Gp.Adj x.1 v} =
            Set.ncard {x ∈ A | Gp.Adj x u ∧ Gp.Adj x v} := by
          have hEq : (Subtype.val ''
              {x ∈ A' | Gp.Adj x.1 u ∧ Gp.Adj x.1 v}) =
              {x ∈ A | Gp.Adj x u ∧ Gp.Adj x v} := by
            ext y; simp only [Set.mem_image, Set.mem_ofPred_eq, A]
            constructor
            · rintro ⟨x, ⟨hxA, h1, h2⟩, rfl⟩; exact ⟨⟨x, hxA, rfl⟩, h1, h2⟩
            · rintro ⟨⟨x, hxA, rfl⟩, h1, h2⟩; exact ⟨x, ⟨hxA, h1, h2⟩, rfl⟩
          rw [← hEq, Set.ncard_image_of_injective _ Subtype.val_injective]
        rw [hncS, hncA] at hpt
        have hne_iff : (⟨u, hub⟩ : {v : V // v ≠ b}) ≠ ⟨v, hvb⟩ ↔ u ≠ v := by simp [Subtype.ext_iff]
        simpa [hne_iff] using hpt
  exact ⟨hBip_sub, h2inc_sub, hP5_sub⟩

/-- Property 5 is invariant under graph isomorphisms. -/
theorem prop5_congr {V W : Type*} (e : V ≃ W)
    (G : SimpleGraph V) (S : Set V) (H : SimpleGraph W) (T : Set W)
    (hAdj : ∀ u v : V, H.Adj (e u) (e v) ↔ G.Adj u v)
    (hPart : T = e '' S) :
    Prop5 G S ↔ Prop5 H T := by
  have hncard : ∀ (A : Set V) (u v : V),
      Set.ncard {x ∈ e '' A | H.Adj x (e u) ∧ H.Adj x (e v)} =
      Set.ncard {x ∈ A | G.Adj x u ∧ G.Adj x v} := fun A u v ↦ by
    have hEq : (e '' {x ∈ A | G.Adj x u ∧ G.Adj x v}) =
        {x ∈ e '' A | H.Adj x (e u) ∧ H.Adj x (e v)} := by
      ext y; simp only [Set.mem_image, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨x, ⟨hx, h1, h2⟩, rfl⟩
        exact ⟨⟨x, hx, rfl⟩, (hAdj x u).mpr h1, (hAdj x v).mpr h2⟩
      · rintro ⟨⟨x, hx, rfl⟩, h1, h2⟩
        exact ⟨x, ⟨hx, (hAdj x u).mp h1, (hAdj x v).mp h2⟩, rfl⟩
    rw [← hEq, Set.ncard_image_of_injective _ e.injective]
  rw [prop5_iff, prop5_iff]
  refine not_congr ⟨?_, ?_⟩
  · rintro ⟨A, hAS, hEq⟩
    refine ⟨e '' A, hPart ▸ Set.image_mono hAS, ?_⟩
    ext x y
    obtain ⟨u, rfl⟩ := e.surjective x
    obtain ⟨v, rfl⟩ := e.surjective y
    have hpt := congrFun (congrFun (congrArg SimpleGraph.Adj hEq) u) v
    simp only [twoLocalComp_adj, localCompSet_adj] at hpt ⊢
    rw [hPart, hncard S u v, hncard A u v, hAdj u v]
    simpa [e.injective.ne_iff] using hpt
  · rintro ⟨B, hBT, hEq⟩
    let A : Set V := e ⁻¹' B
    have hAS : A ⊆ S := fun u hu ↦ by
      have := hBT hu; rw [hPart] at this
      rcases this with ⟨u', hu', heq⟩
      exact e.injective heq ▸ hu'
    have heA : e '' A = B := Set.image_preimage_eq B e.surjective
    refine ⟨A, hAS, ?_⟩
    ext u v
    have hpt := congrFun (congrFun (congrArg SimpleGraph.Adj hEq) (e u)) (e v)
    simp only [twoLocalComp_adj, localCompSet_adj] at hpt ⊢
    rw [hPart, ← heA, hncard S u v, hncard A u v, hAdj u v] at hpt
    simpa [e.injective.ne_iff] using hpt

/-- `Prop5` is invariant under `PivotPermRel` on `BipartiteTriGraph V`. -/
theorem prop5_of_pivotPermRel {V : Type*} [Finite V]
    {X Y : BipartiteTriGraph V} (h : PivotPermRel X Y) :
    Prop5 X.graph X.part ↔ Prop5 Y.graph Y.part := by
  classical
  rw [pivotPermRel_iff] at h
  induction h with
  | rel X Y hstep =>
    rcases (pivotPermStep_iff X Y).mp hstep with ⟨a, ha, b, hb, hab, hG, hS⟩ | ⟨σ, hAdj, hPart⟩
    · constructor
      · intro hPX
        have hodd : Odd (Set.ncard (X.graph.neighborSet b)) :=
          ((props2to4_iff _ _).mp X.props2to4).1 b |>.1
        have h2inc : IsTwoIncident X.graph X.part := ((props2to4_iff _ _).mp X.props2to4).2.2
        have hres := pivoting_preserves_properties_odd X.graph X.part X.isBipartite h2inc hPX
          ha hb hab hodd
        rw [hG, hS]; exact hres.2.2
      · intro hPY
        have hne : a ≠ b := X.graph.ne_of_adj hab
        have hbaY : Y.graph.Adj b a := by
          rw [hG, pivot_adj X.graph hab]; simp [hne.symm]
        have hbY : b ∈ Y.part := by
          rw [hS]; exact Set.mem_symmDiff.mpr (Or.inr ⟨Or.inr rfl, hb⟩)
        have haY : a ∈ Y.partᶜ := by
          rw [hS]; intro hmem
          rcases Set.mem_symmDiff.mp hmem with ⟨_, hnot⟩ | ⟨_, hnot⟩
          · exact hnot (Or.inl rfl)
          · exact hnot ha
        have hodd_a : Odd (Set.ncard (Y.graph.neighborSet a)) :=
          ((props2to4_iff _ _).mp Y.props2to4).1 a |>.1
        have h2incY : IsTwoIncident Y.graph Y.part := ((props2to4_iff _ _).mp Y.props2to4).2.2
        have hres := pivoting_preserves_properties_odd Y.graph Y.part Y.isBipartite h2incY hPY
          hbY haY hbaY hodd_a
        have hGback : pivot Y.graph b a = X.graph := by
          have habp : (pivot X.graph a b).Adj a b := (pivot_adj X.graph hab a b).mpr ⟨hne, by simp⟩
          rw [hG, ← pivot_comm (pivot X.graph a b) habp, pivot_pivot X.graph hab]
        have hSback : symmDiff Y.part {b, a} = X.part := by
          rw [hS, Set.pair_comm b a, symmDiff_symmDiff_cancel_right]
        rw [hGback, hSback] at hres
        exact hres.2.2
    · exact prop5_congr σ X.graph X.part Y.graph Y.part hAdj hPart
  | refl _ => exact Iff.rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-! ### 4. Appendix Lemma 8 (`lemma:all_odd_after_pivoting`) -/

/-- **Appendix Lemma 8 (`lemma:all_odd_after_pivoting`, `main.tex:941-955`)**:
Let `G` be bipartite with respect to `(S, Sᶜ)`, let `a ∈ S`, `b ∈ Sᶜ` with `a ~ b`, and suppose
`b` is the unique vertex of even degree in `G`. Then every vertex of `G ∧ ab - b` has odd degree. -/
theorem all_odd_after_pivoting {V : Type*} [Finite V]
    (G : SimpleGraph V) (S : Set V) (hBip : IsBipartiteOn G S)
    {a b : V} (ha : a ∈ S) (hb : b ∈ Sᶜ) (hab : G.Adj a b)
    (hb_even : Even (Set.ncard (G.neighborSet b)))
    (hother_odd : ∀ v : V, v ≠ b → Odd (Set.ncard (G.neighborSet v))) :
    ∀ v : {v : V // v ≠ b},
      Odd (Set.ncard (((pivot G a b).induce {x : V | x ≠ b}).neighborSet v)) := by
  classical
  let : Fintype V := Fintype.ofFinite V
  have hBip' := (isBipartiteOn_iff G S).mp hBip
  have hne : a ≠ b := G.ne_of_adj hab
  set Gp := pivot G a b
  have hdeg_z2 : ∀ (H : SimpleGraph V) (w : V),
      ((Set.ncard (H.neighborSet w) : ℕ) : ZMod 2) =
        ∑ x : V, if H.Adj w x then (1 : ZMod 2) else 0 := fun H w ↦ by
    have hEq : H.neighborSet w = ((Finset.univ.filter fun x : V ↦ H.Adj w x) : Set V) := by
      ext x; simp
    rw [hEq, Set.ncard_coe_finset, Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_filter]
    simp
  have hdeg_ind_z2 : ∀ v : ↥({x : V | x ≠ b} : Set V),
      ((Set.ncard ((Gp.induce {x : V | x ≠ b}).neighborSet v) : ℕ) : ZMod 2) =
        (∑ x : V, if Gp.Adj v.1 x then (1 : ZMod 2) else 0) +
          (if Gp.Adj v.1 b then (1 : ZMod 2) else 0) := fun v ↦ by
    have hEq : (Gp.induce {x : V | x ≠ b}).neighborSet v =
        ((Finset.univ.filter fun x : ↥({x : V | x ≠ b} : Set V) ↦ Gp.Adj v.1 x.1) :
          Set ↥({x : V | x ≠ b} : Set V)) := by ext x; simp
    rw [hEq, Set.ncard_coe_finset, Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_filter]
    simp only [Nat.cast_one]
    have hsum_all : (∑ x : V, if Gp.Adj v.1 x then (1 : ZMod 2) else 0) =
        (if Gp.Adj v.1 b then (1 : ZMod 2) else 0) +
        ∑ x : ↥({x : V | x ≠ b} : Set V), if Gp.Adj v.1 x.1 then (1 : ZMod 2) else 0 := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ b)]
      congr 1
      refine Finset.sum_bij (fun x hx ↦ ⟨x, (Finset.mem_erase.mp hx).1⟩) ?_ ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro _ _ _ _ h; exact congrArg Subtype.val h
      · intro x _; exact ⟨x.1, Finset.mem_erase.mpr ⟨x.2, Finset.mem_univ _⟩, rfl⟩
      · intro _ _; rfl
    rw [hsum_all, add_comm (if Gp.Adj v.1 b then (1 : ZMod 2) else 0), add_assoc, z2_add_self,
      add_zero]
  have hb_z2 : (∑ x : V, if G.Adj b x then (1 : ZMod 2) else 0) = 0 := by
    rw [← hdeg_z2 G b]; exact ZMod.natCast_eq_zero_iff_even.mpr hb_even
  have hother_z2 : ∀ w : V, w ≠ b → (∑ x : V, if G.Adj w x then (1 : ZMod 2) else 0) = 1 :=
    fun w hw ↦ by rw [← hdeg_z2 G w]; exact (natCast_z2_eq_one_iff _).mpr (hother_odd w hw)
  intro ⟨u, hub⟩
  rw [← natCast_z2_eq_one_iff, hdeg_ind_z2 ⟨u, hub⟩]
  dsimp only
  by_cases hua : u = a
  · simp only [hua]
    have hp_ab : Gp.Adj a b := (pivot_adj G hab a b).mpr ⟨hne, by simp⟩
    have hsum_a : (∑ x : V, if Gp.Adj a x then (1 : ZMod 2) else 0) =
        ∑ x : V, if G.Adj b x then (1 : ZMod 2) else 0 := by
      have h1 := Finset.add_sum_erase (Finset.univ : Finset V)
        (fun x ↦ if Gp.Adj a x then (1 : ZMod 2) else 0) (Finset.mem_univ b)
      have h2 := Finset.add_sum_erase (Finset.univ : Finset V)
        (fun x ↦ if G.Adj b x then (1 : ZMod 2) else 0) (Finset.mem_univ a)
      rw [← h1, ← h2]
      have h1' := Finset.add_sum_erase (Finset.univ.erase b)
        (fun x ↦ if Gp.Adj a x then (1 : ZMod 2) else 0)
        (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ a⟩)
      have h2' := Finset.add_sum_erase (Finset.univ.erase a)
        (fun x ↦ if G.Adj b x then (1 : ZMod 2) else 0)
        (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ b⟩)
      rw [← h1', ← h2']
      have herase_eq : (Finset.univ.erase b).erase a = (Finset.univ.erase a).erase b := by
        ext x; simp [and_comm]
      rw [herase_eq]
      have hrest : ∑ x ∈ (Finset.univ.erase a).erase b,
            (if Gp.Adj a x then (1 : ZMod 2) else 0) =
          ∑ x ∈ (Finset.univ.erase a).erase b, (if G.Adj b x then (1 : ZMod 2) else 0) :=
        Finset.sum_congr rfl fun x hx ↦ by
          have hxb : x ≠ b := (Finset.mem_erase.mp hx).1
          have hxa : x ≠ a := (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).1
          have hadj : Gp.Adj a x ↔ G.Adj b x := by
            rw [pivot_adj G hab]; simp [Ne.symm hxa, hxb, hne]
          simp [hadj]
      rw [hrest]
      simp [hp_ab, hab.symm]
    rw [hsum_a, hb_z2, ite_eq_left hp_ab, zero_add]
  · have hpb : Gp.Adj u b ↔ G.Adj a u := by
      rw [pivot_adj G hab]; simp [hub, hua, hne.symm]
    by_cases huS : u ∈ S
    · have hau : ¬ G.Adj a u := fun h ↦ hBip'.1 ha huS (Ne.symm hua) h
      have hsum_u : (∑ x : V, if Gp.Adj u x then (1 : ZMod 2) else 0) =
          (∑ x : V, if G.Adj u x then (1 : ZMod 2) else 0) +
          (if G.Adj b u then (1 : ZMod 2) else 0) *
            ((∑ x : V, if G.Adj a x then (1 : ZMod 2) else 0) + 1) := by
        have hterm : ∀ x : V,
            (if Gp.Adj u x then (1 : ZMod 2) else 0) =
            (if G.Adj u x then (1 : ZMod 2) else 0) +
            (if G.Adj b u then (1 : ZMod 2) else 0) *
              (if G.Adj a x then (1 : ZMod 2) else 0) +
            (if G.Adj b u ∧ x = a then (1 : ZMod 2) else 0) := fun x ↦ by
          by_cases hxa : x = a
          · rw [hxa]
            have hpa : Gp.Adj u a ↔ G.Adj b u := by
              rw [pivot_adj G hab]; simp [hua, hub]
            simp [hpa, G.adj_comm u a, hau]
          · by_cases hxb : x = b
            · rw [hxb]
              simp only [hpb, hau, hab, ↓reduceIte, mul_one, Ne.symm hne, and_false, add_zero]
              by_cases hbu : G.Adj b u
              · simp [hbu, G.adj_comm u b, z2_add_self]
              · simp [hbu, G.adj_comm u b]
            · by_cases hux : u = x
              · rw [← hux]; simp [hau, hua]
              · have hbx : ¬ G.Adj b x ∨ ¬ G.Adj a x := by
                  by_cases hxS : x ∈ S
                  · right; exact fun h ↦ hBip'.1 ha hxS (Ne.symm hxa) h
                  · left; exact fun h ↦ hBip'.2 hb hxS (Ne.symm hxb) h
                have hpx : Gp.Adj u x ↔ ¬ (G.Adj u x ↔ G.Adj b u ∧ G.Adj a x) := by
                  rw [pivot_adj G hab]
                  simp only [hux, hua, hxa, hub, hxb, false_and, or_self, ↓reduceIte, ne_eq,
                    not_false_eq_true, true_and, hau, false_or]
                  rcases hbx with h | h <;> simp [h]
                by_cases h1 : G.Adj u x <;> by_cases h2 : G.Adj b u <;>
                  by_cases h3 : G.Adj a x <;> simp [hpx, h1, h2, h3, hxa, z2_add_self]
        simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]
        have hlast : (∑ x : V, if G.Adj b u ∧ x = a then (1 : ZMod 2) else 0) =
            if G.Adj b u then (1 : ZMod 2) else 0 := by
          rw [Finset.sum_eq_single a]
          · simp
          · intro x _ hxa; simp [hxa]
          · intro h; exact (h (Finset.mem_univ a)).elim
        rw [hlast]; ring
      rw [hsum_u, hother_z2 u hub, hother_z2 a hne, z2_add_self, mul_zero, add_zero, hpb]
      simp [hau]
    · have hbu : ¬ G.Adj b u := fun h ↦ hBip'.2 hb huS (Ne.symm hub) h
      have hsum_u : (∑ x : V, if Gp.Adj u x then (1 : ZMod 2) else 0) =
          (∑ x : V, if G.Adj u x then (1 : ZMod 2) else 0) +
          (if G.Adj a u then (1 : ZMod 2) else 0) *
            ((∑ x : V, if G.Adj b x then (1 : ZMod 2) else 0) + 1) := by
        have hterm : ∀ x : V,
            (if Gp.Adj u x then (1 : ZMod 2) else 0) =
            (if G.Adj u x then (1 : ZMod 2) else 0) +
            (if G.Adj a u then (1 : ZMod 2) else 0) *
              (if G.Adj b x then (1 : ZMod 2) else 0) +
            (if G.Adj a u ∧ x = b then (1 : ZMod 2) else 0) := fun x ↦ by
          by_cases hxa : x = a
          · rw [hxa]
            have hpa : Gp.Adj u a ↔ G.Adj b u := by
              rw [pivot_adj G hab]; simp [hua, hub]
            by_cases hau : G.Adj a u
            · simp [hpa, hbu, hau, G.adj_comm u a, hab.symm, hne, z2_add_self]
            · simp [hpa, hbu, hau, G.adj_comm u a, hne]
          · by_cases hxb : x = b
            · rw [hxb]
              simp [hpb, hbu, G.adj_comm u b]
            · by_cases hux : u = x
              · rw [← hux]; simp [hbu, hub]
              · have hbx : ¬ G.Adj b x ∨ ¬ G.Adj a x := by
                  by_cases hxS : x ∈ S
                  · right; exact fun h ↦ hBip'.1 ha hxS (Ne.symm hxa) h
                  · left; exact fun h ↦ hBip'.2 hb hxS (Ne.symm hxb) h
                have hpx : Gp.Adj u x ↔ ¬ (G.Adj u x ↔ G.Adj a u ∧ G.Adj b x) := by
                  rw [pivot_adj G hab]
                  simp only [hux, hua, hxa, hub, hxb, false_and, or_self, ↓reduceIte, ne_eq,
                    not_false_eq_true, true_and, hbu, or_false]
                  rcases hbx with h | h <;> simp [h]
                by_cases h1 : G.Adj u x <;> by_cases h2 : G.Adj a u <;>
                  by_cases h3 : G.Adj b x <;> simp [hpx, h1, h2, h3, hxb, z2_add_self]
        simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]
        have hlast : (∑ x : V, if G.Adj a u ∧ x = b then (1 : ZMod 2) else 0) =
            if G.Adj a u then (1 : ZMod 2) else 0 := by
          rw [Finset.sum_eq_single b]
          · simp
          · intro x _ hxb; simp [hxb]
          · intro h; exact (h (Finset.mem_univ b)).elim
        rw [hlast]; ring
      rw [hsum_u, hother_z2 u hub, hb_z2, zero_add, mul_one, hpb]
      by_cases hau : G.Adj a u <;> simp [hau, z2_add_self]

end Papers.arxiv_2603_25219

end
