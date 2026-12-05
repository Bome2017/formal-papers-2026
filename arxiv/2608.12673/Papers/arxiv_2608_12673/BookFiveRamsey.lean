module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mark Budden, Adam Gregory, "Weakened
   Gallai-Ramsey Numbers for Books", arXiv:2608.12673, https://arxiv.org/abs/2608.12673.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Ramsey.BookRamsey

import PaperLib.Combinatorics.ExtremalGraphTheory.TriangleStability
import PaperLib.Combinatorics.Ramsey.StahlMatching
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Exact Diagonal Book Ramsey Number `r(B_5, B_5) = 21`

This module formalizes the exact `2`-color diagonal book Ramsey number `r(B_5, B_5) = 21`
(`\cite{RS}`, Rousseau–Sheehan 1978), which is used as a base case in the Gallai–Ramsey formula
(`\cite{ZMMWY}`) cited in Section 1 of *Weakened Gallai-Ramsey Numbers for Books*
(`arXiv:2608.12673`).

## Main declarations

Inside `namespace Papers.arxiv_2608_12673`:
- `edgeRamseyNumber₂_bookGraph_five_five`: `edgeRamseyNumber₂ (bookGraph 5) (bookGraph 5) = 21`.

## Proof summary

The lower bound `21 ≤ r(B_5, B_5)` uses the `20`-vertex Paley-type block graph
`SimpleGraph.bookFiveCritical`. For the upper bound, any `21`-vertex graph `G` with both `G` and
`Gᶜ` `B_5`-free forces a `10`-regular strongly regular graph `srg(21, 10, 4, 5)` via Goodman's
triangle identity, whose bordered Seidel matrix has Gram matrix `21 • I_22` over `ℚ`; Witt
cancellation aligns the first `20` basis vectors with five `4 × 4` blocks of norm-squared `21`,
forcing a solution to `p^2 + q^2 = 21 * d^2` in nonzero integers, impossible modulo `3`.

## Source correspondence

Corresponds to Section 1 (`\label{intro}`, lines 127–141, `\cite{RS}` / `\cite{ZMMWY}`) of
`arXiv:2608.12673` (`Weakened_Gallai-Ramsey_Numbers_for_Books_-_arXiv.tex`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2608_12673

open SimpleGraph

private lemma srg_params_of_bookFive_free {G : SimpleGraph (Fin 21)} [DecidableRel G.Adj]
    (hG : (bookGraph 5).Free G) (hGc : (bookGraph 5).Free Gᶜ) :
    (∀ v : Fin 21, G.degree v = 10) ∧
    (∀ v : Fin 21, Gᶜ.degree v = 10) ∧
    (∀ u v : Fin 21, G.Adj u v → (G.neighborFinset u ∩ G.neighborFinset v).card = 4) ∧
    (∀ u v : Fin 21, Gᶜ.Adj u v → (Gᶜ.neighborFinset u ∩ Gᶜ.neighborFinset v).card = 4) ∧
    (∀ u v : Fin 21, Gᶜ.Adj u v → (G.neighborFinset u ∩ G.neighborFinset v).card = 5) ∧
    (∀ u v : Fin 21, G.Adj u v → (Gᶜ.neighborFinset u ∩ Gᶜ.neighborFinset v).card = 5) := by
  have hcnG : ∀ u v : Fin 21, G.Adj u v →
      (G.neighborFinset u ∩ G.neighborFinset v).card ≤ 4 := fun u v huv ↦
    Nat.lt_succ_iff.mp (bookFree_iff_forall_commonNeighbors_lt.mp hG huv)
  have hcnGc : ∀ u v : Fin 21, Gᶜ.Adj u v →
      (Gᶜ.neighborFinset u ∩ Gᶜ.neighborFinset v).card ≤ 4 := fun u v huv ↦
    Nat.lt_succ_iff.mp (bookFree_iff_forall_commonNeighbors_lt.mp hGc huv)
  have htri_le : ∀ (H : SimpleGraph (Fin 21)) [DecidableRel H.Adj],
      (∀ u v : Fin 21, H.Adj u v → (H.neighborFinset u ∩ H.neighborFinset v).card ≤ 4) →
      6 * (H.cliqueFinset 3).card ≤ 4 * ∑ u : Fin 21, H.degree u := by
    intro H _ hcn
    rw [← sum_card_inter_neighborFinset_eq_six_mul_card_cliqueFinset_three H, Finset.mul_sum]
    refine Finset.sum_le_sum fun u _ ↦ ?_
    calc ∑ v ∈ H.neighborFinset u, (H.neighborFinset u ∩ H.neighborFinset v).card
        ≤ ∑ _v ∈ H.neighborFinset u, 4 :=
          Finset.sum_le_sum fun v hv ↦ hcn u v ((H.mem_neighborFinset u v).mp hv)
      _ = 4 * H.degree u := by
          rw [Finset.sum_const, H.card_neighborFinset_eq_degree, smul_eq_mul, mul_comm]
  have h6G := htri_le G hcnG
  have h6Gc := htri_le Gᶜ hcnGc
  have hdeg_sum : ∀ u : Fin 21, G.degree u + Gᶜ.degree u = 20 := fun u ↦ by
    have hle : G.degree u ≤ 20 := by
      have := G.degree_lt_card_verts u; rw [Fintype.card_fin] at this; omega
    rw [G.degree_compl, Fintype.card_fin]; omega
  have hsum_tot : ∑ u : Fin 21, (G.degree u + Gᶜ.degree u) = 420 := by
    simp_rw [hdeg_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin]; decide
  have h1680_nat : 6 * ((G.cliqueFinset 3).card + (Gᶜ.cliqueFinset 3).card) ≤ 1680 := by
    rw [Finset.sum_add_distrib] at hsum_tot; omega
  have hgood := goodman_triangle_identity G
  rw [Fintype.card_fin] at hgood
  norm_num at hgood
  have hsq_id : ∑ v : Fin 21, (3 * (G.degree v : ℝ) ^ 2 - 60 * (G.degree v : ℝ) + 380) =
      1680 + 3 * ∑ v : Fin 21, ((G.degree v : ℝ) - 10) ^ 2 := by
    have hpt : ∀ v : Fin 21, (3 * (G.degree v : ℝ) ^ 2 - 60 * (G.degree v : ℝ) + 380) =
        3 * ((G.degree v : ℝ) - 10) ^ 2 + 80 := fun _ ↦ by ring
    simp_rw [hpt, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    ring
  have h1680_real : 6 * (((G.cliqueFinset 3).card : ℝ) + ((Gᶜ.cliqueFinset 3).card : ℝ)) ≤
      1680 := by exact_mod_cast h1680_nat
  have hsum_sq_nonneg : 0 ≤ ∑ v : Fin 21, ((G.degree v : ℝ) - 10) ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hsum_sq_zero : ∑ v : Fin 21, ((G.degree v : ℝ) - 10) ^ 2 = 0 := by linarith
  have hdegG : ∀ v : Fin 21, G.degree v = 10 := fun v ↦ by
    have hv := (Finset.sum_eq_zero_iff_of_nonneg
      (fun x _ ↦ sq_nonneg ((G.degree x : ℝ) - 10))).mp hsum_sq_zero v (Finset.mem_univ v)
    rw [sq_eq_zero_iff, sub_eq_zero] at hv
    exact_mod_cast hv
  have hdegGc : ∀ v : Fin 21, Gᶜ.degree v = 10 := fun v ↦ by
    have := hdeg_sum v; have := hdegG v; omega
  have h6eq : 6 * ((G.cliqueFinset 3).card + (Gᶜ.cliqueFinset 3).card) = 1680 := by
    have : 6 * (((G.cliqueFinset 3).card : ℝ) + ((Gᶜ.cliqueFinset 3).card : ℝ)) = 1680 := by
      linarith
    exact_mod_cast this
  have hsum_dG : ∑ u : Fin 21, G.degree u = 210 := by
    simp_rw [hdegG, Finset.sum_const, Finset.card_univ, Fintype.card_fin]; decide
  have hsum_dGc : ∑ u : Fin 21, Gᶜ.degree u = 210 := by
    simp_rw [hdegGc, Finset.sum_const, Finset.card_univ, Fintype.card_fin]; decide
  have hcn_eq : ∀ (H : SimpleGraph (Fin 21)) [DecidableRel H.Adj],
      (∀ u v : Fin 21, H.Adj u v → (H.neighborFinset u ∩ H.neighborFinset v).card ≤ 4) →
      6 * (H.cliqueFinset 3).card = 4 * ∑ u : Fin 21, H.degree u →
      ∀ u v : Fin 21, H.Adj u v → (H.neighborFinset u ∩ H.neighborFinset v).card = 4 := by
    intro H _ hcn h6eq' u v huv
    have houter :
        ∑ x : Fin 21, ∑ y ∈ H.neighborFinset x, (H.neighborFinset x ∩ H.neighborFinset y).card =
          ∑ x : Fin 21, ∑ _y ∈ H.neighborFinset x, 4 := by
      rw [sum_card_inter_neighborFinset_eq_six_mul_card_cliqueFinset_three H, h6eq',
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [Finset.sum_const, H.card_neighborFinset_eq_degree, smul_eq_mul, mul_comm]
    have hle_out : ∀ x ∈ (Finset.univ : Finset (Fin 21)),
        ∑ y ∈ H.neighborFinset x, (H.neighborFinset x ∩ H.neighborFinset y).card ≤
          ∑ _y ∈ H.neighborFinset x, 4 := fun x _ ↦
      Finset.sum_le_sum fun y hy ↦ hcn x y ((H.mem_neighborFinset x y).mp hy)
    have hinner := (Finset.sum_eq_sum_iff_of_le hle_out).mp houter u (Finset.mem_univ u)
    have hle_in : ∀ y ∈ H.neighborFinset u,
        (H.neighborFinset u ∩ H.neighborFinset y).card ≤ 4 := fun y hy ↦
      hcn u y ((H.mem_neighborFinset u y).mp hy)
    exact (Finset.sum_eq_sum_iff_of_le hle_in).mp hinner v ((H.mem_neighborFinset u v).mpr huv)
  have h4G := hcn_eq G hcnG (by omega)
  have h4Gc := hcn_eq Gᶜ hcnGc (by omega)
  have h5_of : ∀ (H : SimpleGraph (Fin 21)) [DecidableRel H.Adj],
      (∀ v : Fin 21, H.degree v = 10) →
      (∀ u v : Fin 21, Hᶜ.Adj u v → (Hᶜ.neighborFinset u ∩ Hᶜ.neighborFinset v).card = 4) →
      ∀ u v : Fin 21, Hᶜ.Adj u v → (H.neighborFinset u ∩ H.neighborFinset v).card = 5 := by
    intro H _ hdegH hc4 u v huv
    have hne : u ≠ v := Hᶜ.ne_of_adj huv
    have hdisj : Disjoint (H.neighborFinset u ∪ H.neighborFinset v)
        (Hᶜ.neighborFinset u ∩ Hᶜ.neighborFinset v) := by
      rw [Finset.disjoint_left]
      intro w hw1 hw2
      rw [Finset.mem_inter, Hᶜ.mem_neighborFinset, Hᶜ.mem_neighborFinset,
        compl_adj, compl_adj] at hw2
      rcases Finset.mem_union.mp hw1 with h | h
      · exact hw2.1.2 ((H.mem_neighborFinset u w).mp h)
      · exact hw2.2.2 ((H.mem_neighborFinset v w).mp h)
    have hunion : (H.neighborFinset u ∪ H.neighborFinset v) ∪
        (Hᶜ.neighborFinset u ∩ Hᶜ.neighborFinset v) = (Finset.univ.erase u).erase v := by
      ext w
      simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_erase, Finset.mem_univ, and_true,
        H.mem_neighborFinset, Hᶜ.mem_neighborFinset, compl_adj]
      constructor
      · rintro (h | h)
        · rcases h with huw | hvw
          · refine ⟨fun h ↦ ((compl_adj H u v).mp huv).2 (h ▸ huw), huw.ne.symm⟩
          · exact ⟨hvw.ne.symm, fun h ↦ ((compl_adj H u v).mp huv).2 (h ▸ hvw.symm)⟩
        · exact ⟨h.2.1.symm, h.1.1.symm⟩
      · rintro ⟨hwv, hwu⟩
        by_cases huw : H.Adj u w
        · exact Or.inl (Or.inl huw)
        · by_cases hvw : H.Adj v w
          · exact Or.inl (Or.inr hvw)
          · exact Or.inr ⟨⟨hwu.symm, huw⟩, ⟨hwv.symm, hvw⟩⟩
    have hcard_er : ((Finset.univ.erase u).erase v).card = 19 := by
      rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ v⟩),
        Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_fin]
    have hcard_u : (H.neighborFinset u ∪ H.neighborFinset v).card + 4 = 19 := by
      rw [← hc4 u v huv, ← Finset.card_union_of_disjoint hdisj, hunion, hcard_er]
    have hie := Finset.card_union_add_card_inter (H.neighborFinset u) (H.neighborFinset v)
    rw [H.card_neighborFinset_eq_degree, H.card_neighborFinset_eq_degree, hdegH u, hdegH v] at hie
    omega
  refine ⟨hdegG, hdegGc, h4G, h4Gc, h5_of G hdegG h4Gc, ?_⟩
  intro u v huv
  have hnb : ∀ x : Fin 21, Gᶜᶜ.neighborFinset x = G.neighborFinset x := fun x ↦ by
    ext y; simp [G.mem_neighborFinset, Gᶜᶜ.mem_neighborFinset]
  have h4G' : ∀ a b : Fin 21, Gᶜᶜ.Adj a b →
      (Gᶜᶜ.neighborFinset a ∩ Gᶜᶜ.neighborFinset b).card = 4 := by
    intro a b hab
    rw [hnb a, hnb b]
    exact h4G a b ((compl_compl G) ▸ hab)
  exact h5_of Gᶜ hdegGc h4G' u v ((compl_compl G).symm ▸ huv)

private def vecDot {m : ℕ} (x y : Fin m → ℚ) : ℚ := ∑ i : Fin m, x i * y i

private def seidelVec (G : SimpleGraph (Fin 21)) [DecidableRel G.Adj] :
    Fin 22 → Fin 22 → ℚ :=
  Fin.cases (Fin.cases 0 (fun _ ↦ 1)) fun i ↦
    Fin.cases 1 fun j ↦ if i = j then 0 else if G.Adj i j then 1 else -1

private lemma seidelVec_dot {G : SimpleGraph (Fin 21)} [DecidableRel G.Adj]
    (hG : (bookGraph 5).Free G) (hGc : (bookGraph 5).Free Gᶜ) (a b : Fin 22) :
    vecDot (seidelVec G a) (seidelVec G b) = if a = b then 21 else 0 := by
  classical
  obtain ⟨hdegG, hdegGc, h4G, h4Gc, h5G, h5Gc⟩ := srg_params_of_bookFive_free hG hGc
  have hrow : ∀ i : Fin 21,
      ∑ k : Fin 21, (if i = k then (0 : ℚ) else if G.Adj i k then 1 else -1) = 0 := by
    intro i
    have hpt : ∀ k : Fin 21, (if i = k then (0 : ℚ) else if G.Adj i k then 1 else -1) =
        (if G.Adj i k then 1 else 0) - (if Gᶜ.Adj i k then 1 else 0) := fun k ↦ by
      by_cases hik : i = k
      · subst hik; simp
      · by_cases hadj : G.Adj i k
        · simp [hik, hadj, compl_adj]
        · simp [hik, hadj, compl_adj]
    simp_rw [hpt, Finset.sum_sub_distrib]
    have hs1 : ∑ k : Fin 21, (if G.Adj i k then (1 : ℚ) else 0) = (G.degree i : ℚ) := by
      rw [← Finset.sum_filter, show Finset.univ.filter (fun k ↦ G.Adj i k) =
        G.neighborFinset i from by ext k; simp [G.mem_neighborFinset], Finset.sum_const,
        G.card_neighborFinset_eq_degree, nsmul_eq_mul, mul_one]
    have hs2 : ∑ k : Fin 21, (if Gᶜ.Adj i k then (1 : ℚ) else 0) = (Gᶜ.degree i : ℚ) := by
      rw [← Finset.sum_filter, show Finset.univ.filter (fun k ↦ Gᶜ.Adj i k) =
        Gᶜ.neighborFinset i from by ext k; simp [Gᶜ.mem_neighborFinset], Finset.sum_const,
        Gᶜ.card_neighborFinset_eq_degree, nsmul_eq_mul, mul_one]
    rw [hs1, hs2, hdegG i, hdegGc i]; norm_num
  induction a using Fin.cases with
  | zero =>
    induction b using Fin.cases with
    | zero =>
      rw [vecDot, Fin.sum_univ_succ]
      simp [seidelVec]
    | succ j =>
      rw [vecDot, Fin.sum_univ_succ]
      simp only [seidelVec, Fin.cases_zero, Fin.cases_succ, zero_mul, one_mul, zero_add]
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h.symm (Fin.succ_ne_zero j))]
      exact hrow j
  | succ i =>
    induction b using Fin.cases with
    | zero =>
      rw [vecDot, Fin.sum_univ_succ]
      simp only [seidelVec, Fin.cases_zero, Fin.cases_succ, mul_zero, mul_one, zero_add]
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (Fin.succ_ne_zero i))]
      exact hrow i
    | succ j =>
      by_cases hij : i = j
      · subst hij
        rw [vecDot, Fin.sum_univ_succ]
        simp only [seidelVec, Fin.cases_zero, Fin.cases_succ, mul_one, ↓reduceIte]
        have hsq : ∀ k : Fin 21,
            (if i = k then (0 : ℚ) else if G.Adj i k then 1 else -1) *
            (if i = k then (0 : ℚ) else if G.Adj i k then 1 else -1) =
            if i = k then 0 else 1 := fun k ↦ by
          by_cases hik : i = k <;> by_cases hadj : G.Adj i k <;> simp [hik, hadj]
        simp_rw [hsq]
        rw [Finset.sum_ite, Finset.sum_const_zero, zero_add, Finset.sum_const, nsmul_eq_mul,
          mul_one, show (Finset.univ.filter (fun k : Fin 21 ↦ ¬ i = k)) =
            Finset.univ.erase i from by ext k; simp [Finset.mem_erase, ne_comm],
          Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_fin]
        norm_num
      · rw [vecDot, Fin.sum_univ_succ]
        simp only [seidelVec, Fin.cases_zero, Fin.cases_succ, mul_one, Fin.succ_inj, hij,
          ↓reduceIte]
        have hpt : ∀ k : Fin 21,
            (if i = k then (0 : ℚ) else if G.Adj i k then 1 else -1) *
            (if j = k then (0 : ℚ) else if G.Adj j k then 1 else -1) =
            2 * ((if G.Adj i k ∧ G.Adj j k then 1 else 0) +
              (if Gᶜ.Adj i k ∧ Gᶜ.Adj j k then 1 else 0)) -
            (if k = i ∨ k = j then 0 else 1) := fun k ↦ by
          by_cases hki : i = k <;> by_cases hkj : j = k
          · subst hki; subst hkj; exact False.elim (hij rfl)
          · subst hki; simp [compl_adj, hkj, Ne.symm]
          · subst hkj; simp [compl_adj, hki, Ne.symm]
          · by_cases ha1 : G.Adj i k <;> by_cases ha2 : G.Adj j k <;>
              simp [hki, hkj, ha1, ha2, compl_adj, Ne.symm] <;> norm_num
        simp_rw [hpt, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_add_distrib]
        have hc1 : ∑ k : Fin 21, (if G.Adj i k ∧ G.Adj j k then (1 : ℚ) else 0) =
            ((G.neighborFinset i ∩ G.neighborFinset j).card : ℚ) := by
          rw [← Finset.sum_filter, show Finset.univ.filter (fun k ↦ G.Adj i k ∧ G.Adj j k) =
            G.neighborFinset i ∩ G.neighborFinset j from by
              ext k; simp [G.mem_neighborFinset],
            Finset.sum_const, nsmul_eq_mul, mul_one]
        have hc2 : ∑ k : Fin 21, (if Gᶜ.Adj i k ∧ Gᶜ.Adj j k then (1 : ℚ) else 0) =
            ((Gᶜ.neighborFinset i ∩ Gᶜ.neighborFinset j).card : ℚ) := by
          rw [← Finset.sum_filter, show Finset.univ.filter (fun k ↦ Gᶜ.Adj i k ∧ Gᶜ.Adj j k) =
            Gᶜ.neighborFinset i ∩ Gᶜ.neighborFinset j from by
              ext k; simp [Gᶜ.mem_neighborFinset],
            Finset.sum_const, nsmul_eq_mul, mul_one]
        have hrest : ∑ k : Fin 21, (if k = i ∨ k = j then (0 : ℚ) else 1) = 19 := by
          rw [Finset.sum_ite, Finset.sum_const_zero, zero_add, Finset.sum_const, nsmul_eq_mul,
            mul_one, show (Finset.univ.filter (fun k : Fin 21 ↦ ¬ (k = i ∨ k = j))) =
              (Finset.univ.erase i).erase j from by
                ext k
                simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, not_or]
                tauto,
            Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨Ne.symm hij, Finset.mem_univ j⟩),
            Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_fin]
          norm_num
        rw [hc1, hc2, hrest]
        by_cases hadj : G.Adj i j
        · rw [h4G i j hadj, h5Gc i j hadj]; norm_num
        · have hadjc : Gᶜ.Adj i j := (compl_adj G i j).mpr ⟨hij, hadj⟩
          rw [h5G i j hadjc, h4Gc i j hadjc]; norm_num

private def q4Block (a b : Fin 4) : ℚ :=
  match a, b with
  | 0, 0 => 4  | 0, 1 => -2 | 0, 2 => -1 | 0, 3 => 0
  | 1, 0 => 2  | 1, 1 => 4  | 1, 2 => 0  | 1, 3 => -1
  | 2, 0 => 1  | 2, 1 => 0  | 2, 2 => 4  | 2, 3 => 2
  | 3, 0 => 0  | 3, 1 => 1  | 3, 2 => -2 | 3, 3 => 4

private lemma q4Block_dot (a b : Fin 4) :
    ∑ c : Fin 4, q4Block a c * q4Block b c = if a = b then 21 else 0 := by
  fin_cases a <;> fin_cases b <;> norm_num [Fin.sum_univ_four, q4Block]

private def targetBlockVec (i : Fin 20) (j : Fin 22) : ℚ :=
  if h : j.1 < 20 ∧ i.1 / 4 = j.1 / 4 then
    q4Block ⟨i.1 % 4, Nat.mod_lt _ (by decide)⟩ ⟨j.1 % 4, Nat.mod_lt _ (by decide)⟩
  else 0

private lemma sum_fin22_blocks (f : Fin 22 → ℚ) :
    ∑ j : Fin 22, f j =
      (∑ q : Fin 5, ∑ c : Fin 4, f ⟨4 * q.1 + c.1, by omega⟩) +
        f ⟨20, by decide⟩ + f ⟨21, by decide⟩ := by
  let g : Fin 20 → ℚ := fun j ↦ f ⟨j.1, by omega⟩
  have h20 : ∑ j : Fin 22, f j = (∑ j : Fin 20, g j) + f ⟨20, by decide⟩ + f ⟨21, by decide⟩ := by
    rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]; rfl
  let e : Fin 5 × Fin 4 ≃ Fin 20 :=
    { toFun := fun p ↦ ⟨4 * p.1.1 + p.2.1, by omega⟩
      invFun := fun j ↦ (⟨j.1 / 4, by omega⟩, ⟨j.1 % 4, Nat.mod_lt _ (by decide)⟩)
      left_inv := fun ⟨q, r⟩ ↦ Prod.ext (Fin.ext (by dsimp; omega)) (Fin.ext (by dsimp; omega))
      right_inv := fun j ↦ Fin.ext (by dsimp; omega) }
  rw [h20, ← Equiv.sum_comp e g, Fintype.sum_prod_type]
  rfl

private lemma targetBlockVec_block (q b : Fin 5) (r c : Fin 4) :
    targetBlockVec ⟨4 * q.1 + r.1, by omega⟩ ⟨4 * b.1 + c.1, by omega⟩ =
      if q = b then q4Block r c else 0 := by
  have hlt : 4 * b.1 + c.1 < 20 := by omega
  have hd1 : (4 * q.1 + r.1) / 4 = q.1 := by omega
  have hd2 : (4 * b.1 + c.1) / 4 = b.1 := by omega
  have hmod1 : (4 * q.1 + r.1) % 4 = r.1 := by omega
  have hmod2 : (4 * b.1 + c.1) % 4 = c.1 := by omega
  by_cases hqb : q = b
  · subst hqb
    simp only [targetBlockVec, hlt, hd1, hd2, and_self, ↓reduceDIte, hmod1, hmod2]
    rfl
  · have hne : q.1 ≠ b.1 := fun h ↦ hqb (Fin.ext h)
    simp [targetBlockVec, hlt, hd1, hd2, hqb, hne]

private lemma targetBlockVec_dot_aux (qa qb : Fin 5) (ra rb : Fin 4) :
    vecDot (targetBlockVec ⟨4 * qa.1 + ra.1, by omega⟩)
      (targetBlockVec ⟨4 * qb.1 + rb.1, by omega⟩) = if qa = qb ∧ ra = rb then 21 else 0 := by
  rw [vecDot, sum_fin22_blocks]
  have h20 : targetBlockVec ⟨4 * qa.1 + ra.1, by omega⟩ ⟨20, by decide⟩ = 0 := by
    simp [targetBlockVec]
  have h21 : targetBlockVec ⟨4 * qa.1 + ra.1, by omega⟩ ⟨21, by decide⟩ = 0 := by
    simp [targetBlockVec]
  simp_rw [h20, h21, zero_mul, add_zero, targetBlockVec_block]
  by_cases hq : qa = qb
  · subst hq
    rw [Finset.sum_eq_single qa]
    · simp only [↓reduceIte, true_and, q4Block_dot]
    · intro q _ hq'
      refine Finset.sum_eq_zero fun c _ ↦ ?_
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hq'.symm), zero_mul]
    · intro h; exact absurd (Finset.mem_univ _) h
  · have hzero : ∀ q : Fin 5,
        (∑ c : Fin 4, (if qa = q then q4Block ra c else 0) *
          (if qb = q then q4Block rb c else 0)) = 0 := fun q ↦ by
      by_cases hqa : qa = q
      · subst hqa; simp [Ne.symm hq]
      · simp [hqa]
    rw [Finset.sum_eq_zero (fun q _ ↦ hzero q),
      ite_eq_right_iff.mpr (fun ⟨h, _⟩ ↦ absurd h hq)]

private lemma targetBlockVec_dot (a b : Fin 20) :
    vecDot (targetBlockVec a) (targetBlockVec b) = if a = b then 21 else 0 := by
  let qa : Fin 5 := ⟨a.1 / 4, by omega⟩
  let ra : Fin 4 := ⟨a.1 % 4, Nat.mod_lt _ (by decide)⟩
  let qb : Fin 5 := ⟨b.1 / 4, by omega⟩
  let rb : Fin 4 := ⟨b.1 % 4, Nat.mod_lt _ (by decide)⟩
  have ha : a = ⟨4 * qa.1 + ra.1, by omega⟩ := Fin.ext (by dsimp [qa, ra]; omega)
  have hb : b = ⟨4 * qb.1 + rb.1, by omega⟩ := Fin.ext (by dsimp [qb, rb]; omega)
  have hab_iff : (qa = qb ∧ ra = rb) ↔ a = b := by
    constructor
    · rintro ⟨h1, h2⟩
      have h1v := congrArg Fin.val h1; have h2v := congrArg Fin.val h2
      exact Fin.ext (by dsimp [qa, ra, qb, rb] at h1v h2v; omega)
    · rintro rfl; exact ⟨rfl, rfl⟩
  conv_lhs => rw [ha, hb, targetBlockVec_dot_aux]
  simp only [hab_iff]

private lemma vecDot_targetBlockVec (q : Fin 5) (r : Fin 4) (z : Fin 22 → ℚ) :
    vecDot (targetBlockVec ⟨4 * q.1 + r.1, by omega⟩) z =
      ∑ c : Fin 4, q4Block r c * z ⟨4 * q.1 + c.1, by omega⟩ := by
  rw [vecDot, sum_fin22_blocks]
  have h20 : targetBlockVec ⟨4 * q.1 + r.1, by omega⟩ ⟨20, by decide⟩ = 0 := by
    simp [targetBlockVec]
  have h21 : targetBlockVec ⟨4 * q.1 + r.1, by omega⟩ ⟨21, by decide⟩ = 0 := by
    simp [targetBlockVec]
  rw [h20, h21, zero_mul, zero_mul, add_zero, add_zero]
  rw [Finset.sum_eq_single q]
  · refine Finset.sum_congr rfl fun c _ ↦ ?_
    simp [targetBlockVec_block]
  · intro b _ hbq
    refine Finset.sum_eq_zero fun c _ ↦ ?_
    rw [targetBlockVec_block, ite_eq_right_iff.mpr (fun h ↦ absurd h.symm hbq), zero_mul]
  · intro h; exact absurd (Finset.mem_univ _) h

private lemma q4_solve (x0 x1 x2 x3 : ℚ)
    (h0 : 4 * x0 + -2 * x1 + -1 * x2 + 0 * x3 = 0)
    (h1 : 2 * x0 + 4 * x1 + 0 * x2 + -1 * x3 = 0)
    (h2 : 1 * x0 + 0 * x1 + 4 * x2 + 2 * x3 = 0)
    (h3 : 0 * x0 + 1 * x1 + -2 * x2 + 4 * x3 = 0) :
    x0 = 0 ∧ x1 = 0 ∧ x2 = 0 ∧ x3 = 0 :=
  ⟨by linarith, by linarith, by linarith, by linarith⟩

private def reflectVec {m : ℕ} (z x : Fin m → ℚ) : Fin m → ℚ :=
  fun i ↦ x i - (2 * vecDot z x / vecDot z z) * z i

private lemma vecDot_reflect {m : ℕ} {z : Fin m → ℚ} (hz : vecDot z z ≠ 0) (x y : Fin m → ℚ) :
    vecDot (reflectVec z x) (reflectVec z y) = vecDot x y := by
  let c₁ : ℚ := 2 * vecDot z x / vecDot z z
  let c₂ : ℚ := 2 * vecDot z y / vecDot z z
  have hexp : ∀ i : Fin m, (x i - c₁ * z i) * (y i - c₂ * z i) =
      x i * y i - c₂ * (z i * x i) - c₁ * (z i * y i) + (c₁ * c₂) * (z i * z i) :=
    fun i ↦ by ring
  change ∑ i : Fin m, (x i - c₁ * z i) * (y i - c₂ * z i) = vecDot x y
  simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  change vecDot x y - c₂ * vecDot z x - c₁ * vecDot z y + c₁ * c₂ * vecDot z z = vecDot x y
  dsimp [c₁, c₂]
  field_simp [hz]
  ring

private lemma reflectVec_sub_self {m : ℕ} {u v : Fin m → ℚ}
    (hu : vecDot u u = 21) (hv : vecDot v v = 21) (hne : u ≠ v) :
    vecDot (u - v) (u - v) ≠ 0 ∧ reflectVec (u - v) u = v := by
  have hsum : vecDot (u - v) (u - v) = ∑ i : Fin m, (u i - v i) ^ 2 := by
    simp only [vecDot, Pi.sub_apply, sq]
  have hne0 : vecDot (u - v) (u - v) ≠ 0 := by
    intro hz
    rw [hsum] at hz
    have hpt := Finset.sum_eq_zero_iff_of_nonneg (fun i _ ↦ sq_nonneg (u i - v i)) |>.mp hz
    exact hne (funext fun i ↦ sub_eq_zero.mp (sq_eq_zero_iff.mp (hpt i (Finset.mem_univ i))))
  have hdz : vecDot (u - v) (u - v) = 2 * (21 - vecDot u v) := by
    have hpt : ∀ i : Fin m, (u i - v i) * (u i - v i) =
        u i * u i - 2 * (u i * v i) + v i * v i := fun _ ↦ by ring
    simp only [vecDot, Pi.sub_apply]
    simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    change vecDot u u - 2 * vecDot u v + vecDot v v = 2 * (21 - vecDot u v)
    rw [hu, hv]; ring
  have hdu : vecDot (u - v) u = 21 - vecDot u v := by
    have hpt : ∀ i : Fin m, (u i - v i) * u i = u i * u i - v i * u i := fun _ ↦ by ring
    simp only [vecDot, Pi.sub_apply]
    simp_rw [hpt, Finset.sum_sub_distrib]
    change vecDot u u - vecDot v u = 21 - vecDot u v
    have hcomm : vecDot v u = vecDot u v := by
      simp only [vecDot]; exact Finset.sum_congr rfl fun i _ ↦ mul_comm (v i) (u i)
    rw [hu, hcomm]
  have hcoeff : 2 * vecDot (u - v) u / vecDot (u - v) (u - v) = 1 := by
    rw [hdz, hdu]
    have hnz : (21 - vecDot u v : ℚ) ≠ 0 := fun h ↦ hne0 (by rw [hdz, h]; norm_num)
    field_simp [hnz]
  refine ⟨hne0, funext fun i ↦ ?_⟩
  simp only [reflectVec, hcoeff, one_mul, Pi.sub_apply]
  ring

private lemma reflectVec_of_orth {m : ℕ} {u v y : Fin m → ℚ}
    (huy : vecDot u y = 0) (hvy : vecDot v y = 0) : reflectVec (u - v) y = y := by
  have hd : vecDot (u - v) y = 0 := by
    have hpt : ∀ i : Fin m, (u i - v i) * y i = u i * y i - v i * y i := fun _ ↦ by ring
    simp only [vecDot, Pi.sub_apply]
    simp_rw [hpt, Finset.sum_sub_distrib]
    change vecDot u y - vecDot v y = 0
    rw [huy, hvy, sub_zero]
  funext i
  simp [reflectVec, hd]

private lemma witt_align_basis (w₀ : Fin 22 → (Fin 22 → ℚ))
    (hw₀ : ∀ a b : Fin 22, vecDot (w₀ a) (w₀ b) = if a = b then 21 else 0) :
    ∀ k : ℕ, k ≤ 20 → ∃ w : Fin 22 → (Fin 22 → ℚ),
      (∀ a b : Fin 22, vecDot (w a) (w b) = if a = b then 21 else 0) ∧
      (∀ i : Fin 20, i.1 < k → w ⟨i.1, by omega⟩ = targetBlockVec i)
  | 0, _ => ⟨w₀, hw₀, fun i hi ↦ False.elim (Nat.not_lt_zero _ hi)⟩
  | k + 1, hk => by
    obtain ⟨w, hw_dot, hw_eq⟩ := witt_align_basis w₀ hw₀ k (by omega)
    let k₂₂ : Fin 22 := ⟨k, by omega⟩
    let k₂₀ : Fin 20 := ⟨k, by omega⟩
    let u := w k₂₂
    let v := targetBlockVec k₂₀
    by_cases huv : u = v
    · refine ⟨w, hw_dot, fun i hi ↦ ?_⟩
      rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hi) with hlt | heq
      · exact hw_eq i hlt
      · have hik : i = k₂₀ := Fin.ext heq
        subst hik; exact huv
    · obtain ⟨hz, hTu⟩ := reflectVec_sub_self (hw_dot k₂₂ k₂₂ |>.trans (by simp))
        (targetBlockVec_dot k₂₀ k₂₀ |>.trans (by simp)) huv
      refine ⟨fun a ↦ reflectVec (u - v) (w a), fun a b ↦ ?_, fun i hi ↦ ?_⟩
      · rw [vecDot_reflect hz, hw_dot a b]
      · rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hi) with hlt | heq
        · have hik₂₂ : (⟨i.1, by omega⟩ : Fin 22) ≠ k₂₂ := fun h ↦
            hlt.ne (congrArg Fin.val h)
          have hik₂₀ : i ≠ k₂₀ := fun h ↦ hlt.ne (congrArg Fin.val h)
          have huy : vecDot u (w ⟨i.1, by omega⟩) = 0 := by
            rw [hw_dot k₂₂ ⟨i.1, by omega⟩]; simp [hik₂₂.symm]
          have hvy : vecDot v (w ⟨i.1, by omega⟩) = 0 := by
            rw [hw_eq i hlt]; dsimp [v]; rw [targetBlockVec_dot]; simp [hik₂₀.symm]
          dsimp only
          rw [reflectVec_of_orth huy hvy, hw_eq i hlt]
        · have hik : i = k₂₀ := Fin.ext heq
          subst hik; exact hTu

private lemma no_int_sq_sum_eq_21_mul_sq :
    ∀ n : ℕ, ∀ p q d : ℤ, d.natAbs = n → d ≠ 0 → p ^ 2 + q ^ 2 = 21 * d ^ 2 → False := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro p q d hn hd hEq
    have hmod : (p : ZMod 3) ^ 2 + (q : ZMod 3) ^ 2 = 0 := by
      have hc := congrArg (Int.cast (R := ZMod 3)) hEq
      push_cast at hc
      have h21 : (21 : ZMod 3) = 0 := by decide
      rw [h21, zero_mul] at hc
      exact hc
    have hzmod_sq : ∀ x y : ZMod 3, x ^ 2 + y ^ 2 = 0 → x = 0 ∧ y = 0 := by decide
    obtain ⟨hp0, hq0⟩ := hzmod_sq p q hmod
    obtain ⟨p', rfl⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd p 3).mp hp0
    obtain ⟨q', rfl⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd q 3).mp hq0
    norm_cast at hEq
    have h3d : 3 * (p' ^ 2 + q' ^ 2) = 7 * d ^ 2 := by linarith
    have hd_mod : (7 : ZMod 3) * (d : ZMod 3) ^ 2 = 0 := by
      have hc := congrArg (Int.cast (R := ZMod 3)) h3d.symm
      push_cast at hc
      have h3 : (3 : ZMod 3) = 0 := by decide
      rw [h3, zero_mul] at hc
      exact hc
    have hzmod_d : ∀ x : ZMod 3, (7 : ZMod 3) * x ^ 2 = 0 → x = 0 := by decide
    obtain ⟨d', rfl⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd d 3).mp (hzmod_d d hd_mod)
    norm_cast at hd h3d hn
    have hd'_ne : d' ≠ 0 := fun h ↦ hd (by simp [h])
    have hlt : d'.natAbs < n := by
      rw [← hn, Int.natAbs_mul]
      have hpos : 0 < d'.natAbs := Int.natAbs_pos.mpr hd'_ne
      norm_num
      omega
    exact ih d'.natAbs hlt p' q' d' rfl hd'_ne (by linarith)

/-- Exact diagonal book Ramsey number $r(B_5, B_5) = 21$. -/
theorem edgeRamseyNumber₂_bookGraph_five_five :
    edgeRamseyNumber₂ (bookGraph 5) (bookGraph 5) = 21 := by
  apply le_antisymm
  · rw [edgeRamseyNumber₂_le_iff_forall_isContained_or_compl]
    intro G
    classical
    by_contra hnot
    rw [not_or] at hnot
    obtain ⟨w, hw_dot, hw_eq⟩ := witt_align_basis (seidelVec G)
      (seidelVec_dot hnot.1 hnot.2) 20 le_rfl
    let z : Fin 22 → ℚ := w ⟨20, by decide⟩
    have hz_norm : vecDot z z = 21 := by simpa [z] using hw_dot ⟨20, by decide⟩ ⟨20, by decide⟩
    have hz_orth : ∀ i : Fin 20, vecDot (targetBlockVec i) z = 0 := fun i ↦ by
      rw [← hw_eq i i.2]
      have hne : (⟨i.1, by omega⟩ : Fin 22) ≠ ⟨20, by decide⟩ := fun h ↦
        i.2.ne (congrArg Fin.val h)
      have h0 := hw_dot ⟨i.1, by omega⟩ ⟨20, by decide⟩
      rwa [ite_eq_right_iff.mpr (fun h ↦ absurd h hne)] at h0
    have hz_zero : ∀ j : Fin 22, j.1 < 20 → z j = 0 := fun j hj ↦ by
      let q : Fin 5 := ⟨j.1 / 4, by omega⟩
      let r : Fin 4 := ⟨j.1 % 4, Nat.mod_lt _ (by decide)⟩
      have hdot : ∀ s : Fin 4,
          ∑ c : Fin 4, q4Block s c * z ⟨4 * q.1 + c.1, by omega⟩ = 0 := fun s ↦ by
        have h := hz_orth ⟨4 * q.1 + s.1, by omega⟩
        rwa [vecDot_targetBlockVec q s z] at h
      have h0 := hdot 0; have h1 := hdot 1; have h2 := hdot 2; have h3 := hdot 3
      simp only [Fin.sum_univ_four, q4Block] at h0 h1 h2 h3
      obtain ⟨hx0, hx1, hx2, hx3⟩ := q4_solve _ _ _ _ h0 h1 h2 h3
      have hx : ∀ c : Fin 4, z ⟨4 * q.1 + c.1, by omega⟩ = 0 := fun c ↦ by
        fin_cases c; exacts [hx0, hx1, hx2, hx3]
      have hj_eq : j = ⟨4 * q.1 + r.1, by omega⟩ := Fin.ext (by dsimp [q, r]; omega)
      rw [hj_eq]
      exact hx r
    have h21_rat : z ⟨20, by decide⟩ ^ 2 + z ⟨21, by decide⟩ ^ 2 = 21 := by
      rw [← hz_norm, vecDot]
      have hsplit : ∑ j : Fin 22, z j * z j =
          (∑ j : Fin 20, z ⟨j.1, by omega⟩ * z ⟨j.1, by omega⟩) +
            z ⟨20, by decide⟩ * z ⟨20, by decide⟩ + z ⟨21, by decide⟩ * z ⟨21, by decide⟩ := by
        rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]; rfl
      rw [hsplit]
      have hz20 : ∑ j : Fin 20, z ⟨j.1, by omega⟩ * z ⟨j.1, by omega⟩ = 0 :=
        Finset.sum_eq_zero fun j _ ↦ by rw [hz_zero ⟨j.1, by omega⟩ j.2, zero_mul]
      rw [hz20, zero_add, sq, sq]
    let x := z ⟨20, by decide⟩
    let y := z ⟨21, by decide⟩
    let d : ℤ := (x.den * y.den : ℕ)
    have hd_pos : (0 : ℚ) < (d : ℚ) := by
      dsimp [d]; exact_mod_cast Nat.mul_pos x.pos y.pos
    have hd_ne : d ≠ 0 := by dsimp [d]; exact_mod_cast (Nat.mul_pos x.pos y.pos).ne'
    let p : ℤ := x.num * (y.den : ℤ)
    let q : ℤ := y.num * (x.den : ℤ)
    have hx_eq : (p : ℚ) / (d : ℚ) = x := by
      dsimp [p, d]; push_cast
      have hyd : (y.den : ℚ) ≠ 0 := by exact_mod_cast y.pos.ne'
      rw [mul_div_mul_right _ _ hyd, Rat.num_div_den x]
    have hy_eq : (q : ℚ) / (d : ℚ) = y := by
      dsimp [q, d]; push_cast
      have hxd : (x.den : ℚ) ≠ 0 := by exact_mod_cast x.pos.ne'
      rw [mul_comm (x.den : ℚ), mul_div_mul_right _ _ hxd, Rat.num_div_den y]
    have hint_eq : ((p ^ 2 + q ^ 2 : ℤ) : ℚ) = ((21 * d ^ 2 : ℤ) : ℚ) := by
      push_cast
      have hrat : ((p : ℚ) / (d : ℚ)) ^ 2 + ((q : ℚ) / (d : ℚ)) ^ 2 = 21 := by
        rw [hx_eq, hy_eq]; exact h21_rat
      field_simp [hd_pos.ne'] at hrat ⊢
      exact hrat
    exact no_int_sq_sum_eq_21_mul_sq d.natAbs p q d rfl hd_ne (Int.cast_inj.mp hint_eq)
  · simpa using four_mul_add_one_le_edgeRamseyNumber₂_bookGraph (by decide : 2 ≤ 5) le_rfl

end Papers.arxiv_2608_12673
