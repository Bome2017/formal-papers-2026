module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Enkai Zhang, "Exact diameter compression
   for four-point sumset cardinalities", arXiv:2610.02216, https://arxiv.org/abs/2610.02216.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_02216.LatticeTools

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.LinearAlgebra.LinearIndependent.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring

/-!
# Restrictions on Large Representatives and Principal Rank-One Sets

Classifies active relation geometry and sumset defects for normalized four-point sets `{0, a, b, D}`
of active rank two with diameter exceeding a threshold `D₀`, specializes to `D₀ = rigidityDiam h`
for `h ≥ 17`, and constructs the principal rank-one family `principalSet h r`, under standard Lean
axioms.

## Main declarations

* `large_ranktwo_general`, `large_defects_general`: general-threshold rank-two direction bound
  (`≤ 3`), unit-index basis property, and two- and three-direction defect classification.
* `lemma_large_ranktwo`, `prop_large_defects`: `\label{sec:large}` specialization (`h ≥ 17`,
  `D > rigidityDiam h`), proving `relDeg ≥ h - 3`, full `ℤ`-basis property, and defect
  classification into sums of at most three elements of `{1, 4, 10, 20}` or `{17, 23, 26, 29}`.
* `principalSet`, `principalSet_def`, `principalSet_spec`, `lemma_principal_representative`:
  principal rank-one representatives `C_{h,r}` and their exact invariants for `2 ≤ r ≤ h` and
  diameter bound `< rigidityDiam h` for `h ≥ 17` and `2 ≤ r ≤ h - 4`.

## Source correspondence

* `large_representatives.tex`: `\label{sec:large}`, `\label{lem:principal_representative}`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped Pointwise

namespace Papers.arxiv_2610_02216

/-! ### General-Threshold Rank-Two Geometry and Defect Classification -/

section GeneralLarge

private lemma neg_mem_activeRelFinset {h : ℕ} {v z : Fin 4 → ℤ} (hz : z ∈ activeRelFinset h v) :
    -z ∈ activeRelFinset h v :=
  have ⟨hzL, hz0, hdeg⟩ := mem_activeRelFinset.mp hz
  mem_activeRelFinset.mpr ⟨(relLattice v).neg_mem hzL, neg_ne_zero.mpr hz0,
    (relDeg_neg (mem_relLattice_iff.mp hzL).1).symm ▸ hdeg⟩

private lemma unsignedDir_eq_iff {u w : Fin 4 → ℤ} :
    unsignedDir u = unsignedDir w ↔ u = w ∨ u = -w := by
  rw [unsignedDir_def, unsignedDir_def]
  exact ⟨fun heq ↦ by simpa only [Finset.mem_insert, Finset.mem_singleton] using
    (heq ▸ Finset.mem_insert_self u {-u} : u ∈ ({w, -w} : Finset (Fin 4 → ℤ))),
    fun h ↦ h.elim (fun h1 ↦ h1 ▸ rfl) (fun h2 ↦ by rw [h2, neg_neg, Finset.pair_comm])⟩

private lemma unsignedDir_neg (z : Fin 4 → ℤ) : unsignedDir (-z) = unsignedDir z :=
  unsignedDir_eq_iff.mpr (Or.inr rfl)

private lemma linIndep_int_of_real {u w : Fin 4 → ℤ}
    (hliR : LinearIndependent ℝ ![fun i ↦ (u i : ℝ), fun i ↦ (w i : ℝ)]) :
    LinearIndependent ℤ ![u, w] :=
  Fintype.linearIndependent_iff.mpr fun f hf i ↦ by
    rw [Fintype.linearIndependent_iff] at hliR
    have hreal : ∑ j : Fin 2, (f j : ℝ) • ![fun k ↦ (u k : ℝ), fun k ↦ (w k : ℝ)] j = 0 := by
      rw [Fin.sum_univ_two] at hf ⊢; ext k; have hk := congrFun hf k
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one] at hk ⊢; exact_mod_cast hk
    exact Int.cast_injective ((hliR (fun j ↦ (f j : ℝ)) hreal i).trans Int.cast_zero.symm)

private lemma exists_linIndep_int_of_linIndep_real {z u w : Fin 4 → ℤ} (hz : z ≠ 0)
    (hli : LinearIndependent ℝ ![fun i ↦ (u i : ℝ), fun i ↦ (w i : ℝ)]) :
    LinearIndependent ℤ ![z, u] ∨ LinearIndependent ℤ ![z, w] := by
  have hdep_col : ∀ x : Fin 4 → ℤ, ¬ LinearIndependent ℤ ![z, x] →
      ∃ c : ℝ, (fun i ↦ (x i : ℝ)) = c • (fun i ↦ (z i : ℝ)) := fun x hdep ↦ by
    rw [Fintype.not_linearIndependent_iff] at hdep
    obtain ⟨f, hsum, k, hfk⟩ := hdep; rw [Fin.sum_univ_two] at hsum
    have hf1 : f 1 ≠ 0 := fun h1 ↦ by
      fin_cases k
      · rw [h1, zero_smul, add_zero] at hsum
        exact hz (funext fun i ↦ (mul_eq_zero.mp (congrFun hsum i)).resolve_left hfk)
      · exact hfk h1
    refine ⟨-(f 0 : ℝ) / (f 1 : ℝ), funext fun i ↦ ?_⟩
    have hi : (f 0 : ℝ) * (z i : ℝ) + (f 1 : ℝ) * (x i : ℝ) = 0 := by exact_mod_cast congrFun hsum i
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [div_mul_eq_mul_div, eq_div_iff (Int.cast_ne_zero.mpr hf1)]; linarith
  by_contra hnot; push Not at hnot
  obtain ⟨c₁, hc₁⟩ := hdep_col u hnot.1; obtain ⟨c₂, hc₂⟩ := hdep_col w hnot.2
  rw [Fintype.linearIndependent_iff] at hli
  by_cases h1 : c₁ = 0
  · exact one_ne_zero (hli ![1, 0] (by rw [Fin.sum_univ_two]; ext i; simp [hc₁, h1]) 0)
  · exact h1 (neg_eq_zero.mp (hli ![c₂, -c₁] (by
      rw [Fin.sum_univ_two]; ext i; have hi1 := congrFun hc₁ i; have hi2 := congrFun hc₂ i
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Pi.add_apply, Pi.smul_apply,
        smul_eq_mul, Pi.zero_apply] at hi1 hi2 ⊢; rw [hi1, hi2]; ring) 1))

private lemma linIndep_left_comb {u v : Fin 4 → ℤ} (hli : LinearIndependent ℤ ![u, v])
    (p : ℤ) {q : ℤ} (hq : q ≠ 0) : LinearIndependent ℤ ![u, p • u + q • v] := by
  rw [Fintype.linearIndependent_iff] at hli ⊢; intro f hf; rw [Fin.sum_univ_two] at hf
  have hc : ∑ j : Fin 2, ![f 0 + f 1 * p, f 1 * q] j • ![u, v] j = 0 := by
    rw [Fin.sum_univ_two]; ext i; have hi := congrFun hf i
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul, Pi.zero_apply] at hi ⊢; linarith
  have h0 : f 0 + f 1 * p = 0 := hli _ hc 0; have h1 : f 1 * q = 0 := hli _ hc 1
  have hf1 : f 1 = 0 := (mul_eq_zero.mp h1).resolve_right hq
  intro i; fin_cases i <;> [exact (by rw [hf1, zero_mul, add_zero] at h0; exact h0); exact hf1]

private lemma linIndep_right_comb {u v : Fin 4 → ℤ} (hli : LinearIndependent ℤ ![u, v])
    {p : ℤ} (hp : p ≠ 0) (q : ℤ) : LinearIndependent ℤ ![v, p • u + q • v] := by
  have hswap : LinearIndependent ℤ ![v, u] := Fintype.linearIndependent_iff.mpr fun f hf i ↦ by
    rw [Fintype.linearIndependent_iff] at hli
    have hc : ∑ j : Fin 2, ![f 1, f 0] j • ![u, v] j = 0 := by
      rw [Fin.sum_univ_two] at hf ⊢; simpa [add_comm] using hf
    fin_cases i <;> [exact hli _ hc 1; exact hli _ hc 0]
  simpa [add_comm] using linIndep_left_comb hswap q hp

private lemma inf'_triple (a b c : Fin 4 → ℤ) (i : Fin 4) :
    ({a, b, c} : Finset (Fin 4 → ℤ)).inf' ⟨a, by simp⟩ (fun s ↦ s i) =
      min (a i) (min (b i) (c i)) :=
  le_antisymm (le_min (Finset.inf'_le _ (by simp))
      (le_min (Finset.inf'_le _ (by simp)) (Finset.inf'_le _ (by simp))))
    (Finset.le_inf' ⟨a, by simp⟩ _ fun s hs ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hs
      rcases hs with rfl | rfl | rfl <;> first | exact min_le_left _ _ |
        exact min_le_of_right_le (min_le_left _ _) | exact min_le_of_right_le (min_le_right _ _))

private lemma relDeg_le_transHeight_triple {u v : Fin 4 → ℤ}
    (hu : ∑ i, u i = 0) (hv : ∑ i, v i = 0) :
    (relDeg u : ℤ) ≤ transHeight {0, u, v} ∧ (relDeg v : ℤ) ≤ transHeight {0, u, v} ∧
    (relDeg (u - v) : ℤ) ≤ transHeight {0, u, v} := by
  rw [transHeight_of_nonempty ⟨0, by simp⟩]; simp_rw [inf'_triple, Pi.zero_apply]
  refine ⟨?_, ?_, ?_⟩
  · rw [← sum_negPart_eq_relDeg hu, Nat.cast_sum, ← Finset.sum_neg_distrib]
    exact Finset.sum_le_sum fun i _ ↦ by rw [negPart_def]; omega
  · rw [← sum_negPart_eq_relDeg hv, Nat.cast_sum, ← Finset.sum_neg_distrib]
    exact Finset.sum_le_sum fun i _ ↦ by rw [negPart_def]; omega
  · rw [show -∑ i : Fin 4, min 0 (min (u i) (v i)) =
        ∑ i : Fin 4, (u i - min 0 (min (u i) (v i))) by rw [Finset.sum_sub_distrib, hu, zero_sub],
      relDeg_def, Nat.cast_sum]
    exact Finset.sum_le_sum fun i _ ↦ by rw [posPart_def, Pi.sub_apply]; omega

private lemma sortDeficits {h D₀ r₁ r₂ r₃ x y z : ℕ}
    (hxy : x ≤ y) (hyz : y ≤ z) (hxh : x ≤ h) (hyh : y ≤ h) (hlt : D₀ < x * y)
    (hsum : multisetCount (h - x) + multisetCount (h - y) + multisetCount (h - z) =
      multisetCount (h - r₁) + multisetCount (h - r₂) + multisetCount (h - r₃))
    (hmin : ∀ k, k ≤ h - r₁ → k ≤ h - r₂ → k ≤ h - r₃ → k ≤ h - z) :
    ∃ j₁ j₂ j₃ : ℕ, j₃ ≤ j₂ ∧ j₂ ≤ j₁ ∧ j₁ ≤ h ∧ D₀ < (h - j₁) * (h - j₂) ∧
      multisetCount j₁ + multisetCount j₂ + multisetCount j₃ =
        multisetCount (h - r₁) + multisetCount (h - r₂) + multisetCount (h - r₃) ∧
      ∀ k : ℕ, k ≤ h - r₁ → k ≤ h - r₂ → k ≤ h - r₃ → k ≤ j₃ :=
  ⟨h - x, h - y, h - z, by omega, by omega, Nat.sub_le _ _,
    by rwa [Nat.sub_sub_self hxh, Nat.sub_sub_self hyh], hsum, hmin⟩

private lemma exists_sorted_deficits {h D₀ r₁ r₂ r₃ : ℕ}
    (hr₁ : r₁ ≤ h) (hr₂ : r₂ ≤ h) (hr₃ : r₃ ≤ h)
    (h12 : D₀ < r₁ * r₂) (h13 : D₀ < r₁ * r₃) (h23 : D₀ < r₂ * r₃) :
    ∃ j₁ j₂ j₃ : ℕ, j₃ ≤ j₂ ∧ j₂ ≤ j₁ ∧ j₁ ≤ h ∧ D₀ < (h - j₁) * (h - j₂) ∧
      multisetCount j₁ + multisetCount j₂ + multisetCount j₃ =
        multisetCount (h - r₁) + multisetCount (h - r₂) + multisetCount (h - r₃) ∧
      ∀ k : ℕ, k ≤ h - r₁ → k ≤ h - r₂ → k ≤ h - r₃ → k ≤ j₃ := by
  rcases le_total r₁ r₂ with h | h <;> rcases le_total r₂ r₃ with h' | h'
  · exact sortDeficits h h' hr₁ hr₂ h12 rfl (fun _ _ _ h3 ↦ h3)
  · rcases le_total r₁ r₃ with h'' | h''
    · exact sortDeficits h'' h' hr₁ hr₃ h13 (by omega) (fun _ _ h2 _ ↦ h2)
    · exact sortDeficits h'' h hr₃ hr₁ (mul_comm r₁ r₃ ▸ h13) (by omega) (fun _ _ h2 _ ↦ h2)
  · rcases le_total r₁ r₃ with h'' | h''
    · exact sortDeficits h h'' hr₂ hr₁ (mul_comm r₁ r₂ ▸ h12) (by omega) (fun _ _ _ h3 ↦ h3)
    · exact sortDeficits h' h'' hr₂ hr₃ h23 (by omega) (fun _ h1 _ _ ↦ h1)
  · exact sortDeficits h' h hr₃ hr₂ (mul_comm r₂ r₃ ▸ h23) (by omega) (fun _ h1 _ _ ↦ h1)

/-- General-threshold classification of rank-two large representatives: if `D > D₀`,
`h ^ 2 < 2 * D₀`, and `D₀ < r * h → 2 * h < 3 * r`, then every nonzero lattice relation satisfies
`D₀ < relDeg z * h` and `h < 2 * relDeg z`, there are at most `3` unsigned active directions, and
every pair of linearly independent active relations generates `relLattice (fourVec a b D)` with
index `1` and product of degrees exceeding `D₀`. -/
theorem large_ranktwo_general {a b D h D₀ : ℕ} (ha : 0 < a) (hab : a < b) (hbD : b < D)
    (hgcd : Nat.gcd (Nat.gcd a b) D = 1) (hrank : activeRank h (fourVec a b D) = 2)
    (hD : D₀ < D) (hsq : h ^ 2 < 2 * D₀) (h3 : ∀ r : ℕ, D₀ < r * h → 2 * h < 3 * r) :
    (∀ z ∈ relLattice (fourVec a b D), z ≠ 0 → D₀ < relDeg z * h) ∧
    (∀ z ∈ relLattice (fourVec a b D), z ≠ 0 → h < 2 * relDeg z) ∧
    (unsignedActiveDirs h (fourVec a b D)).card ≤ 3 ∧
    (∀ u ∈ activeRelFinset h (fourVec a b D), ∀ v ∈ activeRelFinset h (fourVec a b D),
      LinearIndependent ℤ ![u, v] →
      (Submodule.span ℤ {u, v}).toAddSubgroup.relIndex
          (relLattice (fourVec a b D)).toAddSubgroup = 1 ∧
        D₀ < relDeg u * relDeg v) := by
  obtain ⟨u₀, hu₀, w₀, hw₀, hliR⟩ :=
    (activeRank_eq_two_iff ⟨1, 2, by rw [fourVec_one, fourVec_two]; omega⟩).mp hrank
  have hminD : ∀ z ∈ relLattice (fourVec a b D), z ≠ 0 → D₀ < relDeg z * h := fun z hzL hz0 ↦ by
    have hstep : ∀ x ∈ activeRelFinset h (fourVec a b D),
        LinearIndependent ℤ ![z, x] → D₀ < relDeg z * h := fun x hx hliZ ↦ by
      obtain ⟨hxL, _, hxdeg⟩ := mem_activeRelFinset.mp hx
      have := one_le_relIndex_span_relLattice ha hab hgcd hzL hxL hliZ
      have := product_diameter_bound ha hab hgcd hzL hxL hliZ
      have := Nat.mul_le_mul_left (relDeg z) hxdeg; nlinarith
    exact (exists_linIndep_int_of_linIndep_real hz0 hliR).elim (hstep u₀ hu₀) (hstep w₀ hw₀)
  have hmin2 : ∀ z ∈ relLattice (fourVec a b D), z ≠ 0 → h < 2 * relDeg z := fun z hzL hz0 ↦ by
    have := hminD z hzL hz0; have : h * h < (2 * relDeg z) * h := by nlinarith
    by_contra hle; push Not at hle; have := Nat.mul_le_mul_right h hle; omega
  have hcard4 := card_unsignedActiveDirs_le_four_of_min_deg ha hab hgcd
    (fun z hzL hz0 ↦ h3 (relDeg z) (hminD z hzL hz0))
  have hcard3 : (unsignedActiveDirs h (fourVec a b D)).card ≤ 3 := by
    by_contra hgt
    obtain ⟨p, hp, q, hq, hli, heven⟩ :=
      exists_even_index_pair_of_four_dirs ha hab hbD hgcd hmin2 (by omega)
    obtain ⟨hpL, _, hpdeg⟩ := mem_activeRelFinset.mp hp
    obtain ⟨hqL, _, hqdeg⟩ := mem_activeRelFinset.mp hq
    have := Nat.le_of_dvd (one_le_relIndex_span_relLattice ha hab hgcd hpL hqL hli) heven
    have := product_diameter_bound ha hab hgcd hpL hqL hli
    nlinarith [show relDeg p * relDeg q ≤ h ^ 2 by rw [sq]; exact Nat.mul_le_mul hpdeg hqdeg]
  refine ⟨hminD, hmin2, hcard3, fun u hu v hv hli ↦ ?_⟩
  obtain ⟨huL, _, hudeg⟩ := mem_activeRelFinset.mp hu
  obtain ⟨hvL, _, hvdeg⟩ := mem_activeRelFinset.mp hv
  have hpos := one_le_relIndex_span_relLattice ha hab hgcd huL hvL hli
  have hprod := product_diameter_bound ha hab hgcd huL hvL hli
  have hsq_uv : relDeg u * relDeg v ≤ h ^ 2 := by rw [sq]; exact Nat.mul_le_mul hudeg hvdeg
  have hidx1 : (Submodule.span ℤ {u, v}).toAddSubgroup.relIndex
      (relLattice (fourVec a b D)).toAddSubgroup = 1 := by
    by_contra hne
    nlinarith [show 2 ≤ (Submodule.span ℤ {u, v}).toAddSubgroup.relIndex
      (relLattice (fourVec a b D)).toAddSubgroup by omega]
  exact ⟨hidx1, by rw [hidx1, one_mul] at hprod; omega⟩

private lemma three_dir_basis_form {a b D h D₀ : ℕ} (ha : 0 < a) (hab : a < b) (hbD : b < D)
    (hgcd : Nat.gcd (Nat.gcd a b) D = 1)
    (hmin2 : ∀ z ∈ relLattice (fourVec a b D), z ≠ 0 → h < 2 * relDeg z)
    (hidx : ∀ u ∈ activeRelFinset h (fourVec a b D), ∀ v ∈ activeRelFinset h (fourVec a b D),
      LinearIndependent ℤ ![u, v] →
      (Submodule.span ℤ {u, v}).toAddSubgroup.relIndex
          (relLattice (fourVec a b D)).toAddSubgroup = 1 ∧ D₀ < relDeg u * relDeg v)
    {u₀ v₀ : Fin 4 → ℤ} (hu₀ : u₀ ∈ activeRelFinset h (fourVec a b D))
    (hv₀ : v₀ ∈ activeRelFinset h (fourVec a b D)) (hli₀ : LinearIndependent ℤ ![u₀, v₀])
    (hne_dir0 : unsignedDir u₀ ≠ unsignedDir v₀)
    (hcard : (unsignedActiveDirs h (fourVec a b D)).card = 3) :
    ∃ u ∈ activeRelFinset h (fourVec a b D), ∃ v ∈ activeRelFinset h (fourVec a b D),
      LinearIndependent ℤ ![u, v] ∧
      activeRelFinset h (fourVec a b D) = {u, -u, v, -v, u - v, -(u - v)} := by
  have hprim := (fibers_with_few_active_directions hmin2 (by omega)).1
  have hcard2 := Finset.card_pair hne_dir0
  obtain ⟨d₃, hd₃, hnot⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (by omega : ({unsignedDir u₀, unsignedDir v₀} : Finset _).card <
      (unsignedActiveDirs h (fourVec a b D)).card)
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
  obtain ⟨hd₃u, hd₃v⟩ := hnot; obtain ⟨z₃, hz₃, hz₃d⟩ := mem_unsignedActiveDirs.mp hd₃
  have hu₀L := (mem_activeRelFinset.mp hu₀).1; have hv₀L := (mem_activeRelFinset.mp hv₀).1
  have hz₃L := (mem_activeRelFinset.mp hz₃).1
  obtain ⟨hminor0, hbasis0⟩ := span_eq_relLattice_of_relIndex_eq_one ha hab hbD hgcd hu₀L hv₀L hli₀
    (hidx u₀ hu₀ v₀ hv₀ hli₀).1
  obtain ⟨⟨p, q⟩, hz₃_eq, _⟩ := hbasis0 z₃ hz₃L
  have hq0 : q ≠ 0 := fun hq ↦ by
    have hz_pu : z₃ = p • u₀ := by simp [hz₃_eq, hq]
    rcases Int.natAbs_eq_iff.mp ((hprim z₃ hz₃).1 p u₀ hu₀L hz_pu) with rfl | rfl <;>
      exact hd₃u (hz₃d.symm.trans (by simp [hz_pu, unsignedDir_neg]))
  have hp0 : p ≠ 0 := fun hp ↦ by
    have hz_qv : z₃ = q • v₀ := by simp [hz₃_eq, hp]
    rcases Int.natAbs_eq_iff.mp ((hprim z₃ hz₃).1 q v₀ hv₀L hz_qv) with rfl | rfl <;>
      exact hd₃v (hz₃d.symm.trans (by simp [hz_qv, unsignedDir_neg]))
  have hli_uz := hz₃_eq ▸ linIndep_left_comb hli₀ p hq0
  have hli_vz := hz₃_eq ▸ linIndep_right_comb hli₀ hp0 q
  have hq1 : q.natAbs = 1 := by
    have h1 := relIndex_mul_D_eq_natAbs_minor ha hab hgcd hu₀L hz₃L hli_uz
    rw [(hidx u₀ hu₀ z₃ hz₃ hli_uz).1, one_mul, show u₀ 1 * z₃ 2 - u₀ 2 * z₃ 1 =
      q * (u₀ 1 * v₀ 2 - u₀ 2 * v₀ 1) by rw [hz₃_eq]; simp [Pi.add_apply]; ring,
      Int.natAbs_mul, hminor0] at h1
    exact Nat.eq_of_mul_eq_mul_right (by omega : 0 < D) (by simpa using h1.symm)
  have hp1 : p.natAbs = 1 := by
    have h1 := relIndex_mul_D_eq_natAbs_minor ha hab hgcd hv₀L hz₃L hli_vz
    rw [(hidx v₀ hv₀ z₃ hz₃ hli_vz).1, one_mul, show v₀ 1 * z₃ 2 - v₀ 2 * z₃ 1 =
      (-p) * (u₀ 1 * v₀ 2 - u₀ 2 * v₀ 1) by rw [hz₃_eq]; simp [Pi.add_apply]; ring,
      Int.natAbs_mul, Int.natAbs_neg, hminor0] at h1
    exact Nat.eq_of_mul_eq_mul_right (by omega : 0 < D) (by simpa using h1.symm)
  have hneg_li : LinearIndependent ℤ ![u₀, -v₀] := by
    simpa using linIndep_left_comb hli₀ 0 (show (-1 : ℤ) ≠ 0 by decide)
  obtain ⟨v, hv, hli_uv, hdv, hduv⟩ : ∃ v ∈ activeRelFinset h (fourVec a b D),
      LinearIndependent ℤ ![u₀, v] ∧ unsignedDir v = unsignedDir v₀ ∧
      unsignedDir (u₀ - v) = d₃ := by
    rcases Int.natAbs_eq_iff.mp hp1 with rfl | rfl <;>
      rcases Int.natAbs_eq_iff.mp hq1 with rfl | rfl
    · exact ⟨-v₀, neg_mem_activeRelFinset hv₀, hneg_li, unsignedDir_neg v₀,
        (unsignedDir_eq_iff.mpr (Or.inl (by ext i; simp [hz₃_eq]))).trans hz₃d⟩
    · exact ⟨v₀, hv₀, hli₀, rfl,
        (unsignedDir_eq_iff.mpr (Or.inl (by ext i; simp [hz₃_eq]; ring))).trans hz₃d⟩
    · exact ⟨v₀, hv₀, hli₀, rfl,
        (unsignedDir_eq_iff.mpr (Or.inr (by ext i; simp [hz₃_eq]; ring))).trans hz₃d⟩
    · exact ⟨-v₀, neg_mem_activeRelFinset hv₀, hneg_li, unsignedDir_neg v₀,
        (unsignedDir_eq_iff.mpr (Or.inr (by ext i; simp [hz₃_eq]; ring))).trans hz₃d⟩
  have hsub3 : ({unsignedDir u₀, unsignedDir v, unsignedDir (u₀ - v)} : Finset _) ⊆
      unsignedActiveDirs h (fourVec a b D) := by
    simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff]
    exact ⟨mem_unsignedActiveDirs.mpr ⟨u₀, hu₀, rfl⟩,
      mem_unsignedActiveDirs.mpr ⟨v, hv, rfl⟩, hduv ▸ hd₃⟩
  have hcard_tri : ({unsignedDir u₀, unsignedDir v, unsignedDir (u₀ - v)} : Finset _).card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [hdv, hduv, hne_dir0, Ne.symm hd₃u]),
      Finset.card_insert_of_notMem (by simp [hdv, hduv, Ne.symm hd₃v]), Finset.card_singleton]
  have hdirs_eq : unsignedActiveDirs h (fourVec a b D) =
      {unsignedDir u₀, unsignedDir v, unsignedDir (u₀ - v)} :=
    (Finset.eq_of_subset_of_card_le hsub3 (by omega)).symm
  have huv_act : u₀ - v ∈ activeRelFinset h (fourVec a b D) :=
    (unsignedDir_eq_iff.mp (hduv.trans hz₃d.symm)).elim (fun h1 ↦ h1.symm ▸ hz₃)
      (fun h2 ↦ h2.symm ▸ neg_mem_activeRelFinset hz₃)
  refine ⟨u₀, hu₀, v, hv, hli_uv, Finset.ext fun z ↦ ?_⟩
  simp only [Finset.mem_insert, Finset.mem_singleton]; constructor
  · intro hz; have hzd := hdirs_eq ▸ mem_unsignedActiveDirs.mpr ⟨z, hz, rfl⟩
    simp only [Finset.mem_insert, Finset.mem_singleton, unsignedDir_eq_iff] at hzd
    rcases hzd with (rfl | rfl) | (rfl | rfl) | (rfl | rfl) <;> simp
  · rintro (rfl | rfl | rfl | rfl | rfl | rfl) <;>
      first | exact hu₀ | exact hv | exact huv_act | exact neg_mem_activeRelFinset hu₀ |
        exact neg_mem_activeRelFinset hv | exact neg_mem_activeRelFinset huv_act

/-- General-threshold defect classification for rank-two large representatives: under the
hypotheses of `large_ranktwo_general`, either there are `2` unsigned active directions and
`defect = M_{j₁} + M_{j₂}` with `D₀ < (h - j₁) * (h - j₂)`, or there are `3` unsigned active
directions and `defect + T = M_{j₁} + M_{j₂} + M_{j₃}` with `D₀ < (h - j₁) * (h - j₂)` and
`T ∈ {0} ∪ {M_k | k ≤ j₃}`. -/
theorem large_defects_general {a b D h D₀ : ℕ} (ha : 0 < a) (hab : a < b) (hbD : b < D)
    (hgcd : Nat.gcd (Nat.gcd a b) D = 1) (hrank : activeRank h (fourVec a b D) = 2)
    (hD : D₀ < D) (hsq : h ^ 2 < 2 * D₀) (h3 : ∀ r : ℕ, D₀ < r * h → 2 * h < 3 * r) :
    ((unsignedActiveDirs h (fourVec a b D)).card = 2 ∧
      ∃ j₁ j₂ : ℕ, j₂ ≤ j₁ ∧ j₁ ≤ h ∧ D₀ < (h - j₁) * (h - j₂) ∧
        defect h (fourSet a b D) = multisetCount j₁ + multisetCount j₂) ∨
    ((unsignedActiveDirs h (fourVec a b D)).card = 3 ∧
      ∃ j₁ j₂ j₃ : ℕ, j₃ ≤ j₂ ∧ j₂ ≤ j₁ ∧ j₁ ≤ h ∧ D₀ < (h - j₁) * (h - j₂) ∧
        ∃ T : ℕ, (T = 0 ∨ ∃ k ≤ j₃, T = multisetCount k) ∧
          defect h (fourSet a b D) + T =
            multisetCount j₁ + multisetCount j₂ + multisetCount j₃) := by
  obtain ⟨hminD, hmin2, hcard3, hidx⟩ := large_ranktwo_general ha hab hbD hgcd hrank hD hsq h3
  obtain ⟨u₀, hu₀, v₀, hv₀, hliR⟩ :=
    (activeRank_eq_two_iff ⟨1, 2, by rw [fourVec_one, fourVec_two]; omega⟩).mp hrank
  have hli₀ : LinearIndependent ℤ ![u₀, v₀] := linIndep_int_of_real hliR
  have hne_dir0 : unsignedDir u₀ ≠ unsignedDir v₀ := by
    rw [ne_eq, unsignedDir_eq_iff]; push Not; rw [Fintype.linearIndependent_iff] at hli₀
    exact ⟨fun heq ↦ one_ne_zero (hli₀ ![1, -1] (by simp [Fin.sum_univ_two, heq]) 0),
      fun heq ↦ one_ne_zero (hli₀ ![1, 1] (by simp [Fin.sum_univ_two, heq]) 0)⟩
  have hsub2 : ({unsignedDir u₀, unsignedDir v₀} : Finset _) ⊆
      unsignedActiveDirs h (fourVec a b D) := by
    simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff]
    exact ⟨mem_unsignedActiveDirs.mpr ⟨u₀, hu₀, rfl⟩, mem_unsignedActiveDirs.mpr ⟨v₀, hv₀, rfl⟩⟩
  have hge2 : 2 ≤ (unsignedActiveDirs h (fourVec a b D)).card :=
    (Finset.card_pair hne_dir0).symm.trans_le (Finset.card_le_card hsub2)
  rcases (by omega : (unsignedActiveDirs h (fourVec a b D)).card = 2 ∨
      (unsignedActiveDirs h (fourVec a b D)).card = 3) with hcard2 | hcard3'
  · left; refine ⟨hcard2, ?_⟩
    have hdirs_eq : unsignedActiveDirs h (fourVec a b D) = {unsignedDir u₀, unsignedDir v₀} :=
      (Finset.eq_of_subset_of_card_le hsub2 (by rw [Finset.card_pair hne_dir0]; omega)).symm
    have hdef := defect_of_card_dirs_le_two hmin2 (by omega)
    rw [hdirs_eq, Finset.sum_pair hne_dir0, dirDeg_unsignedDir (mem_activeRelFinset.mp hu₀).1,
      dirDeg_unsignedDir (mem_activeRelFinset.mp hv₀).1] at hdef
    have hprod := (hidx u₀ hu₀ v₀ hv₀ hli₀).2
    have hudeg := (mem_activeRelFinset.mp hu₀).2.2; have hvdeg := (mem_activeRelFinset.mp hv₀).2.2
    rcases le_total (h - relDeg u₀) (h - relDeg v₀) with hle | hle
    · exact ⟨h - relDeg v₀, h - relDeg u₀, hle, Nat.sub_le _ _,
        by rwa [Nat.sub_sub_self hvdeg, Nat.sub_sub_self hudeg, mul_comm], by omega⟩
    · exact ⟨h - relDeg u₀, h - relDeg v₀, hle, Nat.sub_le _ _,
        by rwa [Nat.sub_sub_self hudeg, Nat.sub_sub_self hvdeg], hdef⟩
  · right; refine ⟨hcard3', ?_⟩
    obtain ⟨u, hu, v, hv, hli, hact⟩ :=
      three_dir_basis_form ha hab hbD hgcd hmin2 hidx hu₀ hv₀ hli₀ hne_dir0 hcard3'
    have huv : u - v ∈ activeRelFinset h (fourVec a b D) := by rw [hact]; simp
    obtain ⟨huL, hu0, hudeg⟩ := mem_activeRelFinset.mp hu
    obtain ⟨hvL, hv0, hvdeg⟩ := mem_activeRelFinset.mp hv
    obtain ⟨huvL, huv0, huvdeg⟩ := mem_activeRelFinset.mp huv
    have hu_sum := (mem_relLattice_iff.mp huL).1; have hv_sum := (mem_relLattice_iff.mp hvL).1
    have hsum_ht : 2 * (h : ℤ) < transHeight {0, u, v} + transHeight {0, -u, -v} := by
      have := h3 (relDeg u) (hminD u huL hu0); have := h3 (relDeg v) (hminD v hvL hv0)
      have := h3 (relDeg (u - v)) (hminD (u - v) huvL huv0)
      rw [triangle_height_sum hu_sum hv_sum]; omega
    have hdef := defect_of_three_dirs_eq hli hmin2 hact hsum_ht
    obtain ⟨j₁, j₂, j₃, h32, h21, hj1_le, hprod12, hsum_M, hj3_le⟩ := exists_sorted_deficits
      hudeg hvdeg huvdeg (hidx u hu v hv hli).2
      (hidx u hu (u - v) huv (by
        simpa [sub_eq_add_neg] using linIndep_left_comb hli 1 (show (-1 : ℤ) ≠ 0 by decide))).2
      (hidx v hv (u - v) huv (by
        simpa [sub_eq_add_neg] using linIndep_right_comb hli (show (1 : ℤ) ≠ 0 by decide) (-1))).2
    let T := (if transHeight {0, u, v} ≤ (h : ℤ) then
        multisetCount (h - (transHeight {0, u, v}).toNat) else 0) +
      (if transHeight {0, -u, -v} ≤ (h : ℤ) then
        multisetCount (h - (transHeight {0, -u, -v}).toNat) else 0)
    have hT_spec : T = 0 ∨ ∃ k ≤ j₃, T = multisetCount k := by
      have hpos_ht := relDeg_le_transHeight_triple hu_sum hv_sum
      have hneg_ht := relDeg_le_transHeight_triple
        (by simp [hu_sum] : ∑ i, (-u) i = 0) (by simp [hv_sum] : ∑ i, (-v) i = 0)
      rw [relDeg_neg hu_sum, relDeg_neg hv_sum, show -u - -v = -(u - v) by ext i; simp; ring,
        relDeg_neg (by simp [hu_sum, hv_sum])] at hneg_ht
      by_cases h1 : transHeight {0, u, v} ≤ (h : ℤ)
      · have h2 : ¬ transHeight {0, -u, -v} ≤ (h : ℤ) := by omega
        exact Or.inr ⟨h - (transHeight {0, u, v}).toNat,
          hj3_le _ (by omega) (by omega) (by omega), by simp only [T, h1, h2, ↓reduceIte, add_zero]⟩
      · by_cases h2 : transHeight {0, -u, -v} ≤ (h : ℤ)
        · exact Or.inr ⟨h - (transHeight {0, -u, -v}).toNat,
            hj3_le _ (by omega) (by omega) (by omega),
            by simp only [T, h1, h2, ↓reduceIte, zero_add]⟩
        · exact Or.inl (by simp only [T, h1, h2, ↓reduceIte, add_zero])
    exact ⟨j₁, j₂, j₃, h32, h21, hj1_le, hprod12, T, hT_spec, hsum_M ▸ hdef⟩

end GeneralLarge

/-! ### Large-Representative Classification for `h ≥ 17` and `D > rigidityDiam h` -/

section SectionFiveLarge

private lemma rigidityDiam_arith {h : ℕ} (hh : 17 ≤ h) :
    h ^ 2 < 2 * rigidityDiam h ∧ (∀ r : ℕ, rigidityDiam h < r * h → h - 3 ≤ r) ∧
    (∀ r : ℕ, rigidityDiam h < r * h → 2 * h < 3 * r) := by
  obtain ⟨k, rfl⟩ : ∃ k, h = k + 17 := ⟨h - 17, by omega⟩
  have hmin : ∀ r : ℕ, rigidityDiam (k + 17) < r * (k + 17) → k + 17 - 3 ≤ r := fun r hr ↦ by
    rw [rigidityDiam_def, show k + 17 - 3 = k + 14 by omega,
      show k + 17 - 1 = k + 16 by omega] at hr
    by_contra hlt; nlinarith [Nat.mul_le_mul_right (k + 17) (by omega : r ≤ k + 13)]
  exact ⟨by rw [rigidityDiam_def, show k + 17 - 3 = k + 14 by omega,
      show k + 17 - 1 = k + 16 by omega]; nlinarith, hmin, fun r hr ↦ by have := hmin r hr; omega⟩

/-- Lemma `lem:large_ranktwo`: if `A = fourSet a b D` is normalized with `h ≥ 17`,
`D > rigidityDiam h`, and `activeRank h (fourVec a b D) = 2`, then every nonzero lattice relation
has degree at least `h - 3`, there are at most `3` unsigned active directions, and every pair of
linearly independent active relations forms a `ℤ`-basis of `relLattice (fourVec a b D)`. -/
theorem lemma_large_ranktwo {a b D h : ℕ} (ha : 0 < a) (hab : a < b) (hbD : b < D)
    (hgcd : Nat.gcd (Nat.gcd a b) D = 1) (hh : 17 ≤ h) (hD : rigidityDiam h < D)
    (hrank : activeRank h (fourVec a b D) = 2) :
    (∀ z ∈ relLattice (fourVec a b D), z ≠ 0 → h - 3 ≤ relDeg z) ∧
    (unsignedActiveDirs h (fourVec a b D)).card ≤ 3 ∧
    (∀ u ∈ activeRelFinset h (fourVec a b D), ∀ v ∈ activeRelFinset h (fourVec a b D),
      LinearIndependent ℤ ![u, v] →
      ∀ z ∈ relLattice (fourVec a b D), ∃! p : ℤ × ℤ, z = p.1 • u + p.2 • v) := by
  obtain ⟨hsq, hdeg_min, h3⟩ := rigidityDiam_arith hh
  obtain ⟨hminD, _, hcard3, hidx⟩ := large_ranktwo_general ha hab hbD hgcd hrank hD hsq h3
  exact ⟨fun z hzL hz0 ↦ hdeg_min (relDeg z) (hminD z hzL hz0), hcard3, fun u hu v hv hli ↦
    (span_eq_relLattice_of_relIndex_eq_one ha hab hbD hgcd
      (mem_activeRelFinset.mp hu).1 (mem_activeRelFinset.mp hv).1 hli (hidx u hu v hv hli).1).2⟩

private lemma degree_pair_bound {h j₁ j₂ : ℕ} (hh : 17 ≤ h)
    (hprod : rigidityDiam h < (h - j₁) * (h - j₂)) : j₁ ≤ 3 ∧ ¬ (j₁ = 3 ∧ 1 ≤ j₂) := by
  obtain ⟨_, hdeg_min, _⟩ := rigidityDiam_arith hh
  refine ⟨by
    have := hdeg_min (h - j₁) (lt_of_lt_of_le hprod (Nat.mul_le_mul_left _ (Nat.sub_le h j₂)))
    omega, fun ⟨hj1, hj2⟩ ↦ ?_⟩
  subst hj1; have := Nat.mul_le_mul_left (h - 3) (by omega : h - j₂ ≤ h - 1)
  rw [rigidityDiam_def] at hprod; omega

private lemma large_defect_cases {d j₁ j₂ j₃ k : ℕ}
    (h32 : j₃ ≤ j₂) (h21 : j₂ ≤ j₁) (h1 : j₁ ≤ 3) (h31 : ¬ (j₁ = 3 ∧ 1 ≤ j₂)) (hk : k ≤ j₃)
    (hd : d + multisetCount k = multisetCount j₁ + multisetCount j₂ + multisetCount j₃) :
    (∃ a b c : ℤ, -1 ≤ a ∧ a ≤ 3 ∧ -1 ≤ b ∧ b ≤ 3 ∧ -1 ≤ c ∧ c ≤ 3 ∧
      d = multisetCountInt a + multisetCountInt b + multisetCountInt c) ∨
    d ∈ ({17, 23, 26, 29} : Finset ℕ) := by
  have hval : d = 2 ∨ d = 5 ∨ d = 8 ∨ d = 11 ∨ d = 14 ∨ d = 20 ∨ d = 21 ∨
      d = 17 ∨ d = 23 ∨ d = 26 ∨ d = 29 := by
    interval_cases j₁ <;> interval_cases j₂ <;> (try omega) <;>
      interval_cases j₃ <;> interval_cases k <;>
      simp only [multisetCount_zero, multisetCount_one, multisetCount_two,
        multisetCount_three] at hd <;> omega
  rcases hval with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    first | exact Or.inl ⟨0, 0, -1, by decide⟩ | exact Or.inl ⟨1, 0, -1, by decide⟩ |
      exact Or.inl ⟨1, 1, -1, by decide⟩ | exact Or.inl ⟨2, 0, -1, by decide⟩ |
      exact Or.inl ⟨2, 1, -1, by decide⟩ | exact Or.inl ⟨3, -1, -1, by decide⟩ |
      exact Or.inl ⟨3, 0, -1, by decide⟩ | exact Or.inr (by decide)

/-- Proposition `prop:large_defects`: if `A = fourSet a b D` is normalized with `h ≥ 17`,
`D > rigidityDiam h`, and `activeRank h (fourVec a b D) = 2`, then `defect h (fourSet a b D)` is
either a sum of at most three members of `{1, 4, 10, 20}` (encoded via `multisetCountInt` on
`[-1, 3]`) or one of `17, 23, 26, 29`. -/
theorem prop_large_defects {a b D h : ℕ} (ha : 0 < a) (hab : a < b) (hbD : b < D)
    (hgcd : Nat.gcd (Nat.gcd a b) D = 1) (hh : 17 ≤ h) (hD : rigidityDiam h < D)
    (hrank : activeRank h (fourVec a b D) = 2) :
    (∃ j₁ j₂ j₃ : ℤ, -1 ≤ j₁ ∧ j₁ ≤ 3 ∧ -1 ≤ j₂ ∧ j₂ ≤ 3 ∧ -1 ≤ j₃ ∧ j₃ ≤ 3 ∧
      defect h (fourSet a b D) =
        multisetCountInt j₁ + multisetCountInt j₂ + multisetCountInt j₃) ∨
    defect h (fourSet a b D) ∈ ({17, 23, 26, 29} : Finset ℕ) := by
  obtain ⟨hsq, _, h3⟩ := rigidityDiam_arith hh
  rcases large_defects_general ha hab hbD hgcd hrank hD hsq h3 with
    ⟨_, j₁, j₂, h21, _, hprod, hdef⟩ | ⟨_, j₁, j₂, j₃, h32, h21, _, hprod, T, hT, hdef⟩
  · obtain ⟨hj1, _⟩ := degree_pair_bound hh hprod
    exact Or.inl ⟨(j₁ : ℤ), (j₂ : ℤ), -1, by omega, by omega, by omega, by omega, by omega,
      by omega, by simpa only [multisetCountInt_ofNat, multisetCountInt_neg_one, add_zero]⟩
  · obtain ⟨hj1, h31⟩ := degree_pair_bound hh hprod
    rcases hT with rfl | ⟨k, hk, rfl⟩
    · exact Or.inl ⟨(j₁ : ℤ), (j₂ : ℤ), (j₃ : ℤ), by omega, by omega, by omega, by omega,
        by omega, by omega, by simpa only [multisetCountInt_ofNat, add_zero] using hdef⟩
    · exact large_defect_cases h32 h21 hj1 h31 hk hdef

end SectionFiveLarge

/-! ### Principal Rank-One Representative -/
section PrincipalRepresentative

/-- Principal rank-one representative `C_{h,r} = {0, 1, (r - 1) * h + 1, (r - 1) * h + r}`. -/
def principalSet (h r : ℕ) : Finset ℤ := fourSet 1 ((r - 1) * h + 1) ((r - 1) * h + r)

/-- Definitional unfolding of `principalSet`. -/
theorem principalSet_def (h r : ℕ) :
    principalSet h r = fourSet 1 ((r - 1) * h + 1) ((r - 1) * h + r) := rfl

private lemma card_nsmul_eq_of_rank_one_gen {a b D h : ℕ} {g : Fin 4 → ℤ}
    (ha : 0 < a) (hab : a < b) (hbD : b < D)
    (hg : g ∈ activeRelFinset h (fourVec a b D))
    (hgen : ∀ z ∈ activeRelFinset h (fourVec a b D), ∃ k : ℤ, z = k • g) :
    (h • fourSet a b D).card = multisetCount h - multisetCount (h - relDeg g) := by
  have hdef_lb := multisetCount_sub_relDeg_le_defect hg
  have hdef_add := defect_add_card (fourSet_card ha hab hbD) h
  have hdeg : relDeg g ≤ h := (mem_activeRelFinset.mp hg).2.2
  let Ugood := (repSimplex h).filter (fun t ↦ ∀ i, posPart g i ≤ t i)
  let Uhead := (repSimplex h).filter (fun t ↦ ¬ ∀ i, posPart g i ≤ t i)
  have hgood_card : multisetCount (h - relDeg g) = Ugood.card := by
    rw [← card_repSimplex]; refine Finset.card_bij (fun γ _ i ↦ γ i + posPart g i)
      (fun γ hγ ↦ Finset.mem_filter.mpr ⟨mem_repSimplex.mpr (by
        rw [Finset.sum_add_distrib, mem_repSimplex.mp hγ, (relDeg_def g).symm,
          Nat.sub_add_cancel hdeg]), fun i ↦ Nat.le_add_left _ _⟩)
      (fun _ _ _ _ heq ↦ funext fun i ↦ by have := congrFun heq i; omega) (fun t ht ↦ by
        rw [Finset.mem_filter, mem_repSimplex] at ht
        have hsum := Finset.sum_congr rfl fun i (_ : i ∈ Finset.univ) ↦ Nat.sub_add_cancel (ht.2 i)
        rw [Finset.sum_add_distrib, ht.1, (relDeg_def g).symm] at hsum
        exact ⟨fun i ↦ t i - posPart g i, mem_repSimplex.mpr (by omega),
          funext fun i ↦ Nat.sub_add_cancel (ht.2 i)⟩)
  have hhead_card : Uhead.card = multisetCount h - multisetCount (h - relDeg g) := by
    have hpart := (repSimplex h).card_filter_add_card_filter_not (fun t ↦ ∀ i, posPart g i ≤ t i)
    change Ugood.card + Uhead.card = (repSimplex h).card at hpart
    rw [card_repSimplex h] at hpart; omega
  have hinj : Set.InjOn (repEval (fourVec a b D)) (Uhead : Set (Fin 4 → ℕ)) := by
    intro t₁ ht₁ t₂ ht₂ heval; rw [Finset.mem_coe, Finset.mem_filter] at ht₁ ht₂; by_contra hne
    let z : Fin 4 → ℤ := fun i ↦ (t₂ i : ℤ) - (t₁ i : ℤ)
    obtain ⟨k, hk⟩ := hgen z (mem_activeRelFinset.mpr ⟨mem_relLattice_iff.mpr ⟨by
      simp only [z, Finset.sum_sub_distrib, ← Nat.cast_sum,
        mem_repSimplex.mp ht₁.1, mem_repSimplex.mp ht₂.1, sub_self], by
      have hs := sub_eq_zero.mpr heval.symm
      rw [repEval_def, repEval_def, ← Finset.sum_sub_distrib] at hs
      simpa only [z, sub_mul] using hs⟩,
      fun h0 ↦ hne (funext fun i ↦ by have : (t₂ i : ℤ) - (t₁ i : ℤ) = 0 := congrFun h0 i; omega),
      (relDeg_def z).trans_le ((Finset.sum_le_sum fun i _ ↦ by
        rw [posPart_def]; dsimp only [z]; omega).trans_eq (mem_repSimplex.mp ht₂.1))⟩)
    have hk0 : k ≠ 0 := fun h0 ↦ hne (funext fun i ↦ by
      have : (t₂ i : ℤ) - (t₁ i : ℤ) = 0 := (by simpa [z, h0] using congrFun hk i); omega)
    have hpos_le : ∀ (x y : ℕ) (m c : ℤ), 1 ≤ m → (y : ℤ) - (x : ℤ) = m * c → c.toNat ≤ y :=
      fun x y m c hm hdiff ↦ by
        by_cases hc : 0 ≤ c <;> [nlinarith [show (c.toNat : ℤ) = c by omega]; omega]
    rcases lt_or_gt_of_ne hk0 with hk_neg | hk_pos
    · exact ht₁.2 fun i ↦ hpos_le (t₂ i) (t₁ i) (-k) (g i) (by omega)
        (by have hi := congrFun hk i; simp only [z, Pi.smul_apply, smul_eq_mul] at hi; linarith)
    · exact ht₂.2 fun i ↦ hpos_le (t₁ i) (t₂ i) k (g i) (by omega) (congrFun hk i)
  have hcard_lb : Uhead.card ≤ (h • fourSet a b D).card := by
    rw [card_nsmul_fourSet_eq_card_image a b D h, ← Finset.card_image_of_injOn hinj]
    exact Finset.card_le_card (Finset.image_subset_image (Finset.filter_subset _ _))
  omega

/-- Complete specification of the principal rank-one set `principalSet h r` for all `2 ≤ r ≤ h`:
it is primitive, normalized, of cardinality `4`, diameter `(r - 1) * h + r`, active rank `1`,
sumset cardinality `multisetCount h - multisetCount (h - r)`, and defect
`multisetCount (h - r)`. -/
theorem principalSet_spec {h r : ℕ} (hh : 2 ≤ h) (hr : 2 ≤ r) (hrh : r ≤ h) :
    IsPrimitive (principalSet h r) ∧ (principalSet h r).card = 4 ∧
    (principalSet h r).IsNormalized ∧ diam (principalSet h r) = (r - 1) * h + r ∧
    activeRank h (fourVec 1 ((r - 1) * h + 1) ((r - 1) * h + r)) = 1 ∧
    (h • principalSet h r).card = multisetCount h - multisetCount (h - r) ∧
    defect h (principalSet h r) = multisetCount (h - r) := by
  set b : ℕ := (r - 1) * h + 1; set D : ℕ := (r - 1) * h + r; set v : Fin 4 → ℤ := fourVec 1 b D
  have ha : 0 < 1 := by omega
  have hab : 1 < b := by have := Nat.mul_le_mul (by omega : 1 ≤ r - 1) hh; omega
  have hbD : b < D := by omega
  have hnorm : (principalSet h r).IsNormalized := fourSet_isNormalized (by simp)
  have hb_cast : (b : ℤ) = ((r : ℤ) - 1) * (h : ℤ) + 1 := by
    dsimp only [b]; push_cast; rw [Int.ofNat_sub (by omega), Nat.cast_one]
  have hD_cast : (D : ℤ) = (b : ℤ) + ((r : ℤ) - 1) := by dsimp only [b, D]; omega
  let g : Fin 4 → ℤ := ![(r : ℤ) - 1, -((r : ℤ) - 1), -1, 1]
  have hg_deg : relDeg g = r := by
    rw [relDeg_def, Fin.sum_univ_four]
    simp only [posPart_def, g, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; omega
  have hg_act : g ∈ activeRelFinset h v :=
    mem_activeRelFinset.mpr ⟨mem_relLattice_iff.mpr ⟨by simp [Fin.sum_univ_four, g],
      by simp [Fin.sum_univ_four, v, g, hD_cast]⟩,
      fun h0 ↦ by have h3 : (1 : ℤ) = 0 := congrFun h0 3; omega, hg_deg.le.trans hrh⟩
  have hgen : ∀ z ∈ activeRelFinset h v, ∃ k : ℤ, z = k • g := by
    intro z hz; obtain ⟨hzL, _, hzdeg⟩ := mem_activeRelFinset.mp hz
    obtain ⟨hzsum, hzdot⟩ := mem_relLattice_iff.mp hzL; rw [Fin.sum_univ_four] at hzsum hzdot
    simp only [v, fourVec_zero, fourVec_one, fourVec_two, fourVec_three, Nat.cast_one] at hzdot
    have heq : (b : ℤ) * (z 2 + z 3) + (z 1 + ((r : ℤ) - 1) * z 3) = 0 := by
      rw [hD_cast] at hzdot; linarith
    have h13 : |z 1 + z 3| ≤ (relDeg z : ℤ) := by
      simpa [Finset.sum_pair (by decide : (1 : Fin 4) ≠ 3)] using
        abs_sum_subset_le_relDeg hzL {1, 3}
    have h3 : |z 3| ≤ (relDeg z : ℤ) := by simpa using abs_sum_subset_le_relDeg hzL {3}
    have hrem : |z 1 + ((r : ℤ) - 1) * z 3| < (b : ℤ) := by
      have htri : |(z 1 + z 3) + ((r : ℤ) - 2) * z 3| ≤ |z 1 + z 3| + ((r : ℤ) - 2) * |z 3| :=
        (abs_add_le _ _).trans_eq (by
          rw [abs_mul, abs_of_nonneg (by omega : (0 : ℤ) ≤ (r : ℤ) - 2)])
      rw [show z 1 + ((r : ℤ) - 1) * z 3 = (z 1 + z 3) + ((r : ℤ) - 2) * z 3 by ring, hb_cast]
      nlinarith [Int.ofNat_le.mpr hzdeg]
    have hz23 : z 2 + z 3 = 0 := by
      by_contra hne; have : 1 ≤ |z 2 + z 3| := by have := abs_pos.mpr hne; omega
      have : (b : ℤ) * |z 2 + z 3| = |z 1 + ((r : ℤ) - 1) * z 3| := by
        rw [← abs_of_nonneg (by omega : (0 : ℤ) ≤ (b : ℤ)), ← abs_mul,
          show (b : ℤ) * (z 2 + z 3) = -(z 1 + ((r : ℤ) - 1) * z 3) by linarith, abs_neg]
      nlinarith
    have hz1 : z 1 = -((r : ℤ) - 1) * z 3 := by rw [hz23, mul_zero, zero_add] at heq; linarith
    refine ⟨z 3, funext fun i ↦ ?_⟩
    fin_cases i <;> simp only [g, Pi.smul_apply, smul_eq_mul, Fin.zero_eta, Fin.mk_one,
      Fin.reduceFinMk, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] <;> linarith
  have hnsmul : (h • principalSet h r).card = multisetCount h - multisetCount (h - r) := by
    simpa [principalSet_def, b, D, hg_deg] using
      card_nsmul_eq_of_rank_one_gen ha hab hbD hg_act hgen
  exact ⟨isPrimitive_of_isNormalized hnorm, fourSet_card ha hab hbD, hnorm,
    fourSet_diam (by omega) (by omega), (activeRank_eq_one_iff h v).mpr ⟨g, hg_act, hgen⟩,
    hnsmul, by have := multisetCount_mono (Nat.sub_le h r); rw [defect_def, hnsmul]; omega⟩

/-- Lemma `lem:principal_representative`: for `h ≥ 17` and `2 ≤ r ≤ h - 4`, the principal
rank-one set `principalSet h r` realizes sumset cardinality
`multisetCount h - multisetCount (h - r)` inside `[0, rigidityDiam h]` with diameter strictly
smaller than `rigidityDiam h`. -/
theorem lemma_principal_representative {h r : ℕ} (hh : 17 ≤ h) (hr : 2 ≤ r) (hrh : r ≤ h - 4) :
    ∃ A : Finset ℤ, A ⊆ Finset.Icc 0 (rigidityDiam h : ℤ) ∧ A.card = 4 ∧
      diam A < rigidityDiam h ∧ (h • A).card = multisetCount h - multisetCount (h - r) := by
  obtain ⟨_, hcard, _, hdiam, _, hnsmul, _⟩ :=
    principalSet_spec (h := h) (r := r) (by omega) hr (by omega)
  have hlt : (r - 1) * h + r < rigidityDiam h := by
    have h1 : (r - 1) * h ≤ (h - 5) * h := Nat.mul_le_mul_right h (by omega)
    obtain ⟨k, rfl⟩ : ∃ k, h = k + 17 := ⟨h - 17, by omega⟩
    rw [show k + 17 - 5 = k + 12 by omega] at h1
    rw [rigidityDiam_def, show k + 17 - 3 = k + 14 by omega, show k + 17 - 1 = k + 16 by omega]
    nlinarith [show r ≤ k + 13 by omega]
  refine ⟨principalSet h r, fun x hx ↦ ?_, hcard, hdiam.trans_lt hlt, hnsmul⟩
  rw [principalSet_def, mem_fourSet] at hx; rw [Finset.mem_Icc]
  rcases hx with rfl | rfl | rfl | rfl <;> omega

end PrincipalRepresentative
end Papers.arxiv_2610_02216
end
