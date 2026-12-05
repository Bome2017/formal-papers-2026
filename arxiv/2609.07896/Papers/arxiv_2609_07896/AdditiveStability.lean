module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. Koshelev, "Modularity in planted
   partition model", arXiv:2609.07896, https://arxiv.org/abs/2609.07896, DOI:
   https://doi.org/10.1007/s10287-023-00466-y. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2609_07896.PartitionCoarsening
public import Papers.arxiv_2609_07896.SimpleGraphModularity

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Papers.arxiv_2609_07896.RelativeStability

/-!
# Unconditional Additive-Concentration Modularity Stability

This module establishes the spectral-gap-free additive-concentration modularity stability
inequality needed alongside Mikhail Koshelev, *Modularity in planted partition model*
(`arXiv:2609.07896`), Section 3:

- On any `d`-regular nonnegative symmetric weighted graph `(V, w)` with `|V| = n > 0` and `d > 0`
  (without assuming any spectral gap `λ < d`), if a simple graph `G : SimpleGraph V` satisfies
  `|#(G.interedges A B) - e_w(A, B)| ≤ η * d * n` uniformly over all `A, B ⊆ V` with
  `0 ≤ η ≤ 1 / 4`, then for every integer `k ≥ 2`,
  `|q*(w) - q*(G)| ≤ 5 / k + 26 * k * η`.

This unconditional estimate closes the degenerate `p = q` / `λ ≈ d` regime where the
relative-error cut concentration denominator `(d_n - λ_n) / d_n` vanishes while `q*(H_n) = 0` and
`q*(G_n) → 0` almost surely.

## Main declarations

- `abs_modularity_sub_graphModularity_le_of_interWeight_approx`.

## Source correspondence

Companion stability theorem supporting Theorem 1.1 (`\label{main}`,
`main.tex:129-142`) in the zero-gap / `λ_n ≈ d_n` regime.
-/

public section

namespace Papers.arxiv_2609_07896

open Finset WeightedGraph SimpleGraph
open scoped BigOperators SimpleGraph

section AdditiveStability

variable {V : Type*} [Fintype V]

private lemma ite_of_not {α : Type*} {p : Prop} [Decidable p] (hp : ¬ p) (a b : α) :
    (if p then a else b) = b :=
  ite_eq_right_iff.mpr fun h ↦ absurd h hp

private lemma frac_sub_bound {a b c d η M : ℝ} (ha0 : 0 ≤ a) (hac : a ≤ c) (hc : 0 < c)
    (hd : 0 < d) (hcd : |c - d| ≤ η * d) (hab : |a - b| ≤ M * (η * d)) :
    |a / c - b / d| ≤ (M + 1) * η := by
  have hid : a / c - b / d = (a / c) * ((d - c) / d) + (a - b) / d := by
    field_simp [hc.ne', hd.ne']; ring
  have h1 : |(a / c) * ((d - c) / d)| ≤ η := by
    have hac1 : a / c ≤ 1 := (div_le_one hc).mpr hac
    have hac0 : 0 ≤ a / c := div_nonneg ha0 hc.le
    have hfrac : |d - c| / d ≤ η := by
      rw [div_le_iff₀ hd, abs_sub_comm]; linarith
    rw [abs_mul, abs_of_nonneg hac0, abs_div, abs_of_pos hd]
    calc
      (a / c) * (|d - c| / d) ≤ 1 * η := mul_le_mul hac1 hfrac (by positivity) zero_le_one
      _ = η := one_mul η
  have h2 : |(a - b) / d| ≤ M * η := by
    rw [abs_div, abs_of_pos hd, div_le_iff₀ hd]
    linarith [show M * η * d = M * (η * d) by ring]
  rw [hid]
  exact (abs_add_le _ _).trans (by linarith)

private lemma two_mul_edges_lb_pos {w : V → V → ℝ}
    (G : SimpleGraph V) [DecidableRel G.Adj] {n : ℕ} {d η : ℝ}
    (hreg : IsRegularWeight w d) (hcard : Fintype.card V = n) (hn : 0 < n) (hd : 0 < d)
    (hη4 : η ≤ 1 / 4)
    (happrox : ∀ A B : Finset V,
      |(#(G.interedges A B) : ℝ) - interWeight w A B| ≤ η * (d * (n : ℝ))) :
    0 < G.edgeSet.ncard ∧
      |2 * (G.edgeSet.ncard : ℝ) - d * (n : ℝ)| ≤ η * (d * (n : ℝ)) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hdn_pos : 0 < d * (n : ℝ) := mul_pos hd hn_pos
  have h2tot_w : 2 * totalWeight w = d * (n : ℝ) := by
    rw [two_mul_totalWeight_of_isRegularWeight hreg, hcard]
  have htot_approx := happrox Finset.univ Finset.univ
  have hG_edges_two : 2 * (G.edgeSet.ncard : ℝ) = #(G.interedges Finset.univ Finset.univ) := by
    have h1 := interWeight_simpleGraphWeight G Finset.univ Finset.univ
    have h2 : interWeight (simpleGraphWeight G) Finset.univ Finset.univ =
        2 * (G.edgeSet.ncard : ℝ) := by
      rw [← two_mul_subsetWeight, ← totalWeight_def, totalWeight_simpleGraphWeight G]
    linarith
  have hw_univ : interWeight w Finset.univ Finset.univ = d * (n : ℝ) := by
    rw [← two_mul_subsetWeight, ← totalWeight_def, h2tot_w]
  rw [← hG_edges_two, hw_univ] at htot_approx
  have hG_edges_lb : (1 - η) * (d * (n : ℝ)) ≤ 2 * (G.edgeSet.ncard : ℝ) := by
    linarith [(abs_le.mp htot_approx).1]
  have hpos_prod : 0 < (1 - η) * (d * (n : ℝ)) := mul_pos (by linarith) hdn_pos
  have hG_pos : 0 < G.edgeSet.ncard :=
    Nat.cast_pos (α := ℝ).mp (show (0 : ℝ) < G.edgeSet.ncard by linarith)
  exact ⟨hG_pos, htot_approx⟩

/-- Uniform bound on `|graphEdgeContribution G Q - edgeContribution w Q|` under additive inter-set
concentration. -/
private lemma abs_edgeContribution_sub_le_of_interWeight_approx [DecidableEq V] {w : V → V → ℝ}
    (G : SimpleGraph V) [DecidableRel G.Adj] {n M : ℕ} {d η : ℝ}
    (hreg : IsRegularWeight w d) (hcard : Fintype.card V = n) (hn : 0 < n) (hd : 0 < d)
    (hη0 : 0 ≤ η) (hη4 : η ≤ 1 / 4)
    (happrox : ∀ A B : Finset V,
      |(#(G.interedges A B) : ℝ) - interWeight w A B| ≤ η * (d * (n : ℝ)))
    (Q : Finpartition (Finset.univ : Finset V)) (hQM : Q.parts.card ≤ M) :
    |graphEdgeContribution G Q - edgeContribution w Q| ≤ (2 * (M : ℝ) + 1) * η := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hdn_pos : 0 < d * (n : ℝ) := mul_pos hd hn_pos
  have h2tot_w : 2 * totalWeight w = d * (n : ℝ) := by
    rw [two_mul_totalWeight_of_isRegularWeight hreg, hcard]
  have htot_w : totalWeight w = d * (n : ℝ) / 2 := by linarith
  have htot_w_pos : 0 < totalWeight w := by rw [htot_w]; positivity
  obtain ⟨hG_edges_pos, htot_approx⟩ :=
    two_mul_edges_lb_pos G hreg hcard hn hd hη4 happrox
  have hG_edges_pos_real : (0 : ℝ) < G.edgeSet.ncard := Nat.cast_pos.mpr hG_edges_pos
  have hM_real : (Q.parts.card : ℝ) ≤ M := by exact_mod_cast hQM
  have hG_eq : graphEdgeContribution G Q =
      (∑ A ∈ Q.parts, (#(G.interedges A A) : ℝ)) / (2 * (G.edgeSet.ncard : ℝ)) := by
    rw [graphEdgeContribution_def, ite_of_not (Nat.ne_of_gt hG_edges_pos),
      ← Finset.sum_div, div_eq_div_iff (hG_edges_pos_real.ne') (by positivity)]
    have hsum2 : ∑ A ∈ Q.parts, (#(G.interedges A A) : ℝ) =
        2 * ∑ A ∈ Q.parts, (subsetEdges G A : ℝ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun A _ ↦ ?_
      exact_mod_cast (two_mul_subsetEdges_eq_card_interedges G A).symm
    rw [hsum2]; ring
  have hw_eq : edgeContribution w Q =
      (∑ A ∈ Q.parts, interWeight w A A) / (d * (n : ℝ)) := by
    rw [edgeContribution_def, ite_of_not htot_w_pos.ne', ← Finset.sum_div]
    simp_rw [subsetWeight_def]
    rw [← Finset.sum_div, htot_w]
    field_simp [hdn_pos.ne']
  set SG : ℝ := ∑ A ∈ Q.parts, (#(G.interedges A A) : ℝ)
  set Sw : ℝ := ∑ A ∈ Q.parts, interWeight w A A
  have hSG_le_tot : SG ≤ 2 * (G.edgeSet.ncard : ℝ) := by
    have h2 : SG = 2 * ∑ A ∈ Q.parts, (subsetEdges G A : ℝ) := by
      dsimp only [SG]; rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun A _ ↦ ?_
      exact_mod_cast (two_mul_subsetEdges_eq_card_interedges G A).symm
    have hr : ∑ A ∈ Q.parts, (subsetEdges G A : ℝ) ≤ G.edgeSet.ncard := by
      simp_rw [← subsetWeight_simpleGraphWeight G]
      rw [← totalWeight_simpleGraphWeight G]
      exact sum_parts_subsetWeight_le_totalWeight (isGraphWeight_simpleGraphWeight G).nonneg Q
    linarith
  have hSG_nn : 0 ≤ SG := Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _
  have hS_diff : |SG - Sw| ≤ (M : ℝ) * (η * (d * (n : ℝ))) := by
    calc
      |SG - Sw| = |∑ A ∈ Q.parts, ((#(G.interedges A A) : ℝ) - interWeight w A A)| := by
            rw [Finset.sum_sub_distrib]
      _ ≤ ∑ A ∈ Q.parts, |(#(G.interedges A A) : ℝ) - interWeight w A A| :=
            Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _A ∈ Q.parts, η * (d * (n : ℝ)) :=
            Finset.sum_le_sum fun A _ ↦ happrox A A
      _ = (Q.parts.card : ℝ) * (η * (d * (n : ℝ))) := by simp
      _ ≤ (M : ℝ) * (η * (d * (n : ℝ))) :=
            mul_le_mul_of_nonneg_right hM_real (by positivity)
  have hbound := frac_sub_bound hSG_nn hSG_le_tot (by positivity) hdn_pos htot_approx hS_diff
  rw [hG_eq, hw_eq]
  have hM1 : ((M : ℝ) + 1) * η ≤ (2 * (M : ℝ) + 1) * η :=
    mul_le_mul_of_nonneg_right (by linarith [show (0 : ℝ) ≤ M by positivity]) hη0
  exact hbound.trans hM1

/-- Uniform degree-tax difference bound on an arbitrary sub-family `S ⊆ P.parts` with
`S.card ≤ M`. -/
private lemma abs_sum_degreeTax_sub_le_of_interWeight_approx [DecidableEq V] {w : V → V → ℝ}
    (G : SimpleGraph V) [DecidableRel G.Adj] {n M : ℕ} {d η : ℝ}
    (hreg : IsRegularWeight w d) (hcard : Fintype.card V = n) (hn : 0 < n) (hd : 0 < d)
    (hη0 : 0 ≤ η) (hη4 : η ≤ 1 / 4)
    (happrox : ∀ A B : Finset V,
      |(#(G.interedges A B) : ℝ) - interWeight w A B| ≤ η * (d * (n : ℝ)))
    (P : Finpartition (Finset.univ : Finset V)) {S : Finset (Finset V)}
    (hSP : S ⊆ P.parts) (hSM : S.card ≤ M) :
    |∑ B ∈ S, (∑ v ∈ B, (G.degree v : ℝ)) ^ 2 / (2 * (G.edgeSet.ncard : ℝ)) ^ 2 -
        ∑ B ∈ S, (B.card : ℝ) ^ 2 / (n : ℝ) ^ 2| ≤
      (4 * (M : ℝ) + 3) * η := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hdn_pos : 0 < d * (n : ℝ) := mul_pos hd hn_pos
  obtain ⟨hG_edges_pos, htot_approx⟩ :=
    two_mul_edges_lb_pos G hreg hcard hn hd hη4 happrox
  have hG_edges_pos_real : (0 : ℝ) < G.edgeSet.ncard := Nat.cast_pos.mpr hG_edges_pos
  have hsum_deg_G : ∀ A : Finset V,
      |(∑ v ∈ A, (G.degree v : ℝ)) - d * (A.card : ℝ)| ≤ η * (d * (n : ℝ)) := by
    intro A
    have h1 : ∑ v ∈ A, (G.degree v : ℝ) = #(G.interedges A Finset.univ) := by
      have h := interWeight_simpleGraphWeight G A Finset.univ
      rw [interWeight_univ_right] at h
      simp_rw [weightedDegree_simpleGraphWeight G] at h
      exact h
    have h2 : d * (A.card : ℝ) = interWeight w A Finset.univ := by
      rw [interWeight_univ_right]
      simp [hreg.2, mul_comm]
    rw [h1, h2]
    exact happrox A Finset.univ
  set DG : ℝ := ∑ B ∈ S, (∑ v ∈ B, (G.degree v : ℝ)) ^ 2
  set Dw : ℝ := ∑ B ∈ S, (d * (B.card : ℝ)) ^ 2
  have hDG_le : DG ≤ (2 * (G.edgeSet.ncard : ℝ)) ^ 2 := by
    have h1 : DG ≤ ∑ A ∈ P.parts, (∑ v ∈ A, (G.degree v : ℝ)) ^ 2 :=
      Finset.sum_le_sum_of_subset_of_nonneg hSP fun _ _ _ ↦ sq_nonneg _
    have hsum_deg : ∑ A ∈ P.parts, ∑ v ∈ A, (G.degree v : ℝ) =
        2 * (G.edgeSet.ncard : ℝ) := by
      have h1' : ∑ A ∈ P.parts, ∑ v ∈ A, G.degree v = ∑ v : V, G.degree v := by
        change ∑ A ∈ P.parts, ∑ v ∈ id A, G.degree v = _
        rw [← Finset.sum_biUnion P.supIndep.pairwiseDisjoint, P.biUnion_parts]
      have h2' : ∑ v : V, G.degree v = 2 * G.edgeFinset.card :=
        G.sum_degrees_eq_twice_card_edges
      have h3' : G.edgeFinset.card = G.edgeSet.ncard := by
        rw [← Set.ncard_coe_finset, G.coe_edgeFinset]
      exact_mod_cast h1'.trans (h2'.trans (by rw [h3']))
    exact h1.trans (hsum_deg ▸ Finset.sum_sq_le_sq_sum_of_nonneg fun _ _ ↦
      Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _)
  have hD_diff : |DG - Dw| ≤ (4 * (M : ℝ)) * η * (d * (n : ℝ)) ^ 2 := by
    have hterm : ∀ B ∈ S,
        |(∑ v ∈ B, (G.degree v : ℝ)) ^ 2 - (d * (B.card : ℝ)) ^ 2| ≤
          4 * η * (d * (n : ℝ)) ^ 2 := by
      intro B _
      have h1 := hsum_deg_G B
      have hB_le_n : (B.card : ℝ) ≤ n := by
        rw [← hcard]; exact_mod_cast Finset.card_le_univ B
      have hdB_le : d * (B.card : ℝ) ≤ d * (n : ℝ) :=
        mul_le_mul_of_nonneg_left hB_le_n hd.le
      have hsum_le : ∑ v ∈ B, (G.degree v : ℝ) ≤ d * (n : ℝ) + η * (d * (n : ℝ)) := by
        linarith [(abs_le.mp h1).2]
      have hη_dn : η * (d * (n : ℝ)) ≤ (1 / 4 : ℝ) * (d * (n : ℝ)) :=
        mul_le_mul_of_nonneg_right hη4 hdn_pos.le
      have hadd_le : ∑ v ∈ B, (G.degree v : ℝ) + d * (B.card : ℝ) ≤ 4 * (d * (n : ℝ)) := by
        linarith
      have hnn : 0 ≤ ∑ v ∈ B, (G.degree v : ℝ) + d * (B.card : ℝ) := by
        have : 0 ≤ ∑ v ∈ B, (G.degree v : ℝ) :=
          Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _
        positivity
      rw [sq_sub_sq, abs_mul, abs_of_nonneg hnn, mul_comm (∑ v ∈ B, (G.degree v : ℝ) + _)]
      calc
        |∑ v ∈ B, (G.degree v : ℝ) - d * (B.card : ℝ)| *
            (∑ v ∈ B, (G.degree v : ℝ) + d * (B.card : ℝ))
            ≤ (η * (d * (n : ℝ))) * (4 * (d * (n : ℝ))) :=
              mul_le_mul h1 hadd_le hnn (by positivity)
        _ = 4 * η * (d * (n : ℝ)) ^ 2 := by ring
    have hSM_real : (S.card : ℝ) ≤ M := by exact_mod_cast hSM
    calc
      |DG - Dw| = |∑ B ∈ S, ((∑ v ∈ B, (G.degree v : ℝ)) ^ 2 - (d * (B.card : ℝ)) ^ 2)| := by
            rw [Finset.sum_sub_distrib]
      _ ≤ ∑ B ∈ S, |(∑ v ∈ B, (G.degree v : ℝ)) ^ 2 - (d * (B.card : ℝ)) ^ 2| :=
            Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _B ∈ S, 4 * η * (d * (n : ℝ)) ^ 2 := Finset.sum_le_sum hterm
      _ = (S.card : ℝ) * (4 * η * (d * (n : ℝ)) ^ 2) := by simp
      _ ≤ (M : ℝ) * (4 * η * (d * (n : ℝ)) ^ 2) :=
            mul_le_mul_of_nonneg_right hSM_real (by positivity)
      _ = (4 * (M : ℝ)) * η * (d * (n : ℝ)) ^ 2 := by ring
  have hden_diff : |(2 * (G.edgeSet.ncard : ℝ)) ^ 2 - (d * (n : ℝ)) ^ 2| ≤
      3 * η * (d * (n : ℝ)) ^ 2 := by
    have hη_dn : η * (d * (n : ℝ)) ≤ (1 / 4 : ℝ) * (d * (n : ℝ)) :=
      mul_le_mul_of_nonneg_right hη4 hdn_pos.le
    have h2_le : 2 * (G.edgeSet.ncard : ℝ) ≤ d * (n : ℝ) + η * (d * (n : ℝ)) := by
      linarith [(abs_le.mp htot_approx).2]
    have hadd : 2 * (G.edgeSet.ncard : ℝ) + d * (n : ℝ) ≤ 3 * (d * (n : ℝ)) := by linarith
    have hnn : 0 ≤ 2 * (G.edgeSet.ncard : ℝ) + d * (n : ℝ) := by positivity
    rw [sq_sub_sq, abs_mul, abs_of_nonneg hnn,
      mul_comm (2 * (G.edgeSet.ncard : ℝ) + d * (n : ℝ))]
    calc
      |2 * (G.edgeSet.ncard : ℝ) - d * (n : ℝ)| * (2 * (G.edgeSet.ncard : ℝ) + d * (n : ℝ))
          ≤ (η * (d * (n : ℝ))) * (3 * (d * (n : ℝ))) :=
            mul_le_mul htot_approx hadd hnn (by positivity)
      _ = 3 * η * (d * (n : ℝ)) ^ 2 := by ring
  have hG_eq : ∑ B ∈ S, (∑ v ∈ B, (G.degree v : ℝ)) ^ 2 / (2 * (G.edgeSet.ncard : ℝ)) ^ 2 =
      DG / (2 * (G.edgeSet.ncard : ℝ)) ^ 2 := by rw [← Finset.sum_div]
  have hw_eq : ∑ B ∈ S, (B.card : ℝ) ^ 2 / (n : ℝ) ^ 2 = Dw / (d * (n : ℝ)) ^ 2 := by
    rw [← Finset.sum_div]
    have hsum_rew : Dw = d ^ 2 * ∑ B ∈ S, (B.card : ℝ) ^ 2 := by
      dsimp only [Dw]; rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun B _ ↦ by ring
    have hd_ne : d ≠ 0 := hd.ne'
    have hn_ne : (n : ℝ) ≠ 0 := hn_pos.ne'
    rw [hsum_rew, div_eq_div_iff (sq_pos_of_ne_zero hn_ne).ne'
      (sq_pos_of_ne_zero (mul_ne_zero hd_ne hn_ne)).ne']
    ring
  have hDG_nn : 0 ≤ DG := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hden_diff' : |(2 * (G.edgeSet.ncard : ℝ)) ^ 2 - (d * (n : ℝ)) ^ 2| ≤
      (3 * η) * (d * (n : ℝ)) ^ 2 := by linarith
  have hD_diff' : |DG - Dw| ≤ (4 * (M : ℝ) / 3) * ((3 * η) * (d * (n : ℝ)) ^ 2) := by
    have : (4 * (M : ℝ) / 3) * ((3 * η) * (d * (n : ℝ)) ^ 2) =
        (4 * (M : ℝ)) * η * (d * (n : ℝ)) ^ 2 := by ring
    linarith
  have hbd := frac_sub_bound hDG_nn hDG_le (by positivity) (pow_pos hdn_pos 2)
    hden_diff' hD_diff'
  rw [hG_eq, hw_eq]
  refine hbd.trans_eq ?_
  ring

/-- **Additive-Concentration Modularity Stability**: on any `d`-regular nonnegative symmetric
weighted graph `(V, w)` with `|V| = n > 0` and `d > 0` (without requiring any spectral gap
`λ < d`), if a simple graph `G : SimpleGraph V` satisfies
`|#(G.interedges A B) - e_w(A, B)| ≤ η * d * n` uniformly over all `A, B ⊆ V` for some
`0 ≤ η ≤ 1 / 4`, then for every integer `k ≥ 2`,
`|modularity w - graphModularity G| ≤ 5 / k + 26 * k * η`. -/
theorem abs_modularity_sub_graphModularity_le_of_interWeight_approx {w : V → V → ℝ}
    (G : SimpleGraph V) [DecidableRel G.Adj] {n k : ℕ} {d η : ℝ}
    (hreg : IsRegularWeight w d) (hcard : Fintype.card V = n) (hn : 0 < n) (hk : 2 ≤ k)
    (hd : 0 < d) (hη0 : 0 ≤ η) (hη4 : η ≤ 1 / 4)
    (happrox : ∀ A B : Finset V,
      |(#(G.interedges A B) : ℝ) - interWeight w A B| ≤ η * (d * (n : ℝ))) :
    |modularity w - graphModularity G| ≤ 5 / (k : ℝ) + 26 * (k : ℝ) * η := by
  classical
  have : Nonempty V := Fintype.card_pos_iff.mp (hcard ▸ hn)
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hk_pos : (0 : ℝ) < k := by positivity
  have hk2_real : (2 : ℝ) ≤ k := by exact_mod_cast hk
  obtain ⟨hG_edges_pos, _⟩ := two_mul_edges_lb_pos G hreg hcard hn hd hη4 happrox
  have hG_edges_pos_real : (0 : ℝ) < G.edgeSet.ncard := Nat.cast_pos.mpr hG_edges_pos
  have hlower : modularity w ≤ graphModularity G + 5 / (k : ℝ) + 26 * (k : ℝ) * η := by
    by_cases hk4 : 4 ≤ k
    · obtain ⟨P, hP_opt⟩ := exists_partitionModularity_eq_modularity w
      rw [← hP_opt]
      obtain ⟨L, hnodup, hL_eq, hne_L, hdisj_L⟩ := exists_list_of_parts P
      obtain ⟨V₀, hV₀⟩ := coarsenParts_nonempty hn (k := k) (by omega) hcard hL_eq hne_L hdisj_L
      let P'' := coarsenAbsorbPartition hn (k := k) hL_eq hne_L hdisj_L hV₀
      have hdrop : partitionModularity w P - 4 / (k : ℝ) - 1 / (k : ℝ) ^ 2 ≤
          partitionModularity w P'' :=
        partitionModularity_coarsenAbsorbPartition_ge hreg hcard hn (k := k) (by omega)
          hd hnodup hL_eq hne_L hdisj_L hV₀
      have hcard_P'' : P''.parts.card ≤ k :=
        card_parts_coarsenAbsorbPartition_le hn hcard hL_eq hne_L hdisj_L hV₀
      have hedge_err := (abs_le.mp (abs_edgeContribution_sub_le_of_interWeight_approx G hreg hcard
        hn hd hη0 hη4 happrox P'' hcard_P'')).1
      have htax_err : graphDegreeTax G P'' - degreeTax w P'' ≤ (4 * (k : ℝ) + 3) * η := by
        have hrew_G : graphDegreeTax G P'' =
            ∑ B ∈ P''.parts, (∑ v ∈ B, (G.degree v : ℝ)) ^ 2 /
              (2 * (G.edgeSet.ncard : ℝ)) ^ 2 := by
          rw [graphDegreeTax_def, ite_of_not (Nat.ne_of_gt hG_edges_pos)]
          refine Finset.sum_congr rfl fun B _ ↦ ?_; ring
        have hrew_w : degreeTax w P'' = ∑ B ∈ P''.parts, (B.card : ℝ) ^ 2 / (n : ℝ) ^ 2 := by
          rw [degreeTax_of_isRegularWeight hreg hd, hcard]
        rw [hrew_G, hrew_w]
        exact (abs_le.mp (abs_sum_degreeTax_sub_le_of_interWeight_approx G hreg hcard hn hd hη0 hη4
          happrox P'' Finset.Subset.rfl hcard_P'')).2
      have hG_opt := graphPartitionModularity_le_graphModularity G P''
      have h5 : 4 / (k : ℝ) + 1 / (k : ℝ) ^ 2 ≤ 5 / (k : ℝ) := by
        have h1 : 1 / (k : ℝ) ^ 2 ≤ 1 / (k : ℝ) :=
          div_le_div_of_nonneg_left zero_le_one hk_pos (by nlinarith)
        have h41 : 4 / (k : ℝ) + 1 / (k : ℝ) = 5 / (k : ℝ) := by ring
        linarith
      have hcoeff : (6 * (k : ℝ) + 4) * η ≤ 26 * (k : ℝ) * η := by nlinarith
      have hlin : (2 * (k : ℝ) + 1) * η + (4 * (k : ℝ) + 3) * η = (6 * (k : ℝ) + 4) * η := by ring
      simp_rw [graphPartitionModularity_def, partitionModularity_def] at *
      linarith
    · have hk3 : (k : ℝ) ≤ 3 := by exact_mod_cast (by omega : k ≤ 3)
      have h5k : (1 : ℝ) ≤ 5 / (k : ℝ) := by rw [le_div_iff₀ hk_pos]; linarith
      have hw1 : modularity w ≤ 1 := modularity_le_one hreg.1.nonneg
      have hG0 : 0 ≤ graphModularity G := graphModularity_nonneg G
      have h26nn : 0 ≤ 26 * (k : ℝ) * η := by positivity
      linarith
  have hupper : graphModularity G ≤ modularity w + 5 / (k : ℝ) + 26 * (k : ℝ) * η := by
    by_cases hk4 : 4 ≤ k
    · obtain ⟨P, hP_opt⟩ := exists_graphPartitionModularity_eq_graphModularity G
      rw [← hP_opt]
      obtain ⟨L, hnodup, hL_eq, hne_L, hdisj_L⟩ := exists_list_of_parts P
      obtain ⟨V₀, hV₀⟩ := coarsenParts_nonempty hn (k := k) (by omega) hcard hL_eq hne_L hdisj_L
      let P'' := coarsenAbsorbPartition hn (k := k) hL_eq hne_L hdisj_L hV₀
      let C := coarsenParts n k L
      let Bbig := coarsenBigParts n k L
      let U := coarsenRemainder n k L
      have hcov := biUnion_coarsenParts_union_remainder hn (k := k) hne_L hdisj_L
      have hVU_notMem := notMem_erase_coarsenParts_union_remainder hn (k := k) hne_L hdisj_L hV₀
      have hGe_le : graphEdgeContribution G P ≤ graphEdgeContribution G P'' := by
        rw [graphEdgeContribution_eq_weighted G, graphEdgeContribution_eq_weighted G,
          edgeContribution_def, edgeContribution_def]
        have htot_G_pos : 0 < totalWeight (simpleGraphWeight G) := by
          rw [totalWeight_simpleGraphWeight G]; exact hG_edges_pos_real
        rw [ite_of_not htot_G_pos.ne', ite_of_not htot_G_pos.ne',
          ← Finset.sum_div, ← Finset.sum_div]
        refine div_le_div_of_nonneg_right ?_ htot_G_pos.le
        have hsw_super := subsetWeight_superadd (isGraphWeight_simpleGraphWeight G).nonneg
        have h1 : ∑ A ∈ P.parts, subsetWeight (simpleGraphWeight G) A ≤
            (∑ B ∈ C, subsetWeight (simpleGraphWeight G) B) +
              subsetWeight (simpleGraphWeight G) U := by
          rw [← hL_eq]
          exact sum_le_sum_coarsenParts_add_remainder hn hnodup hne_L hdisj_L
            (subsetWeight (simpleGraphWeight G)) hsw_super (subsetWeight_empty _)
        have h2 : (∑ B ∈ C, subsetWeight (simpleGraphWeight G) B) +
              subsetWeight (simpleGraphWeight G) U ≤
            ∑ B ∈ P''.parts, subsetWeight (simpleGraphWeight G) B := by
          rw [parts_coarsenAbsorbPartition, Finset.sum_insert hVU_notMem,
            ← Finset.add_sum_erase C (subsetWeight (simpleGraphWeight G)) hV₀]
          linarith [hsw_super V₀ U (hcov.2.1 V₀ hV₀)]
        exact h1.trans h2
      have hcard_P'' : P''.parts.card ≤ k :=
        card_parts_coarsenAbsorbPartition_le hn hcard hL_eq hne_L hdisj_L hV₀
      have hedge_err := (abs_le.mp (abs_edgeContribution_sub_le_of_interWeight_approx G hreg hcard
        hn hd hη0 hη4 happrox P'' hcard_P'')).2
      have hBbig_card : Bbig.card ≤ k :=
        (Finset.card_le_card fun B hB ↦ ((mem_coarsenBigParts_iff n k L B).mp hB).1).trans
          (card_coarsenParts_le hn hcard hne_L hdisj_L)
      have hbig_sub_P : Bbig ⊆ P.parts := fun B hB ↦
        hL_eq ▸ mem_coarsenBigParts_mem_of_mem hn hne_L hdisj_L hB
      have htax_w_P''_le : degreeTax w P'' ≤
          (∑ B ∈ Bbig, (B.card : ℝ) ^ 2 / (n : ℝ) ^ 2) + 4 / (k : ℝ) + 1 / (k : ℝ) ^ 2 := by
        rw [degreeTax_of_isRegularWeight hreg hd, hcard, ← Finset.sum_div, ← Finset.sum_div]
        have htot_sq := sum_sq_coarsenAbsorbPartition_le hn (k := k) (by omega) hcard hL_eq hne_L
          hdisj_L hV₀
        have hdiv := div_le_div_of_nonneg_right htot_sq (sq_nonneg (n : ℝ))
        have hrew : ((∑ B ∈ Bbig, (B.card : ℝ) ^ 2) + 4 * (n : ℝ) ^ 2 / (k : ℝ) +
            (n : ℝ) ^ 2 / (k : ℝ) ^ 2) / (n : ℝ) ^ 2 =
            (∑ B ∈ Bbig, (B.card : ℝ) ^ 2) / (n : ℝ) ^ 2 + 4 / (k : ℝ) + 1 / (k : ℝ) ^ 2 := by
          field_simp [hn_pos.ne', hk_pos.ne']
        linarith
      have htax_err : (∑ B ∈ Bbig, (B.card : ℝ) ^ 2 / (n : ℝ) ^ 2) - graphDegreeTax G P ≤
          (4 * (k : ℝ) + 3) * η := by
        have hG_ge_big : ∑ B ∈ Bbig,
            (∑ v ∈ B, (G.degree v : ℝ)) ^ 2 / (2 * (G.edgeSet.ncard : ℝ)) ^ 2 ≤
            graphDegreeTax G P := by
          rw [graphDegreeTax_def, ite_of_not (Nat.ne_of_gt hG_edges_pos)]
          refine le_trans (le_of_eq (Finset.sum_congr rfl fun B _ ↦ by ring))
            (Finset.sum_le_sum_of_subset_of_nonneg hbig_sub_P
              fun _ _ _ ↦ div_nonneg (sq_nonneg _) (by positivity))
        have hdiff_sub := (abs_le.mp (abs_sum_degreeTax_sub_le_of_interWeight_approx G hreg hcard
          hn hd hη0 hη4 happrox P hbig_sub_P hBbig_card)).1
        linarith
      have hw_opt := partitionModularity_le_modularity w P''
      have h5 : 4 / (k : ℝ) + 1 / (k : ℝ) ^ 2 ≤ 5 / (k : ℝ) := by
        have h1 : 1 / (k : ℝ) ^ 2 ≤ 1 / (k : ℝ) :=
          div_le_div_of_nonneg_left zero_le_one hk_pos (by nlinarith)
        have h41 : 4 / (k : ℝ) + 1 / (k : ℝ) = 5 / (k : ℝ) := by ring
        linarith
      have hcoeff : (6 * (k : ℝ) + 4) * η ≤ 26 * (k : ℝ) * η := by nlinarith
      have hlin : (2 * (k : ℝ) + 1) * η + (4 * (k : ℝ) + 3) * η = (6 * (k : ℝ) + 4) * η := by ring
      rw [graphPartitionModularity_def, partitionModularity_def] at *
      linarith
    · have hk3 : (k : ℝ) ≤ 3 := by exact_mod_cast (by omega : k ≤ 3)
      have h5k : (1 : ℝ) ≤ 5 / (k : ℝ) := by rw [le_div_iff₀ hk_pos]; linarith
      have hG1 : graphModularity G ≤ 1 := graphModularity_le_one G
      have hw0 : 0 ≤ modularity w := modularity_nonneg w
      have h26nn : 0 ≤ 26 * (k : ℝ) * η := by positivity
      linarith
  exact abs_le.mpr ⟨by linarith, by linarith⟩

end AdditiveStability

end Papers.arxiv_2609_07896
