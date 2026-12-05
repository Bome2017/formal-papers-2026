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

/-!
# Relative-Concentration Deterministic Modularity Stability

This module formalizes the modularity drop bound for coarsened partitions and the two-sided
relative-concentration deterministic modularity stability inequalities from Section 3.3 of Mikhail
Koshelev, *Modularity in planted partition model* (`arXiv:2609.07896`):

1. **Coarsened Partition Modularity Drop (`partitionModularity_coarsenAbsorbPartition_ge`)**:
   absorbing `coarsenRemainder n k L` into a coarse part `V₀ ∈ coarsenParts n k L` decreases
   weighted partition modularity by at most `4 / k + 1 / k ^ 2` on any `d`-regular weighted graph.
2. **Lower Modularity Stability (`modularity_le_graphModularity_add`)**: under total-edge,
   balanced-cut, and degree-sum concentration at relative scale `δ < 1`, for all `k ≥ 2`,
   `q*(w) ≤ q*(G) + 4 / k + 1 / k ^ 2 + 6 * δ / (1 - δ) ^ 2`.
3. **Upper Modularity Stability (`graphModularity_le_modularity_add`)**: on any `d`-regular
   weighted graph (`n, d > 0`) under the same concentration hypotheses, for all `k ≥ 2`,
   `q*(G) ≤ q*(w) + 3 / k + 6 * δ / (1 - δ) ^ 2`.

## Main declarations

- `partitionModularity_coarsenAbsorbPartition_ge`.
- `modularity_le_graphModularity_add`.
- `graphModularity_le_modularity_add`.

## Source correspondence

`main.tex` (Section 3.3, `\label{mproof}`, lines 397–436):
- Coarsened partition modularity drop (`main.tex:404-406`):
  `partitionModularity_coarsenAbsorbPartition_ge`.
- Lower deterministic stability bound (`main.tex:401-421`): `modularity_le_graphModularity_add`.
- Upper deterministic stability bound (`main.tex:423-436`): `graphModularity_le_modularity_add`.
-/

public section

namespace Papers.arxiv_2609_07896

open Finset WeightedGraph SimpleGraph
open scoped BigOperators SimpleGraph

section RelativeStability

variable {V : Type*} [Fintype V] [DecidableEq V]

private lemma ite_of_not {α : Type*} {p : Prop} [Decidable p] (hp : ¬ p) (a b : α) :
    (if p then a else b) = b :=
  ite_eq_right_iff.mpr fun h ↦ absurd h hp

/-- On any `d`-regular nonnegative symmetric weighted graph `(V, w)` with `|V| = n > 0`, `d > 0`,
and `k ≥ 1`, absorbing `coarsenRemainder n k L` into `V₀ ∈ coarsenParts n k L` decreases partition
modularity by at most `4 / k + 1 / k ^ 2`. -/
theorem partitionModularity_coarsenAbsorbPartition_ge {w : V → V → ℝ} {n k : ℕ} {d : ℝ}
    (hreg : IsRegularWeight w d) (hcard : Fintype.card V = n) (hn : 0 < n) (hk : 1 ≤ k)
    (hd : 0 < d) {P : Finpartition (Finset.univ : Finset V)} {L : List (Finset V)}
    (hnodup : L.Nodup) (hL_eq : L.toFinset = P.parts)
    (hne : ∀ A ∈ L, A.Nonempty) (hdisj : L.Pairwise Disjoint)
    {V₀ : Finset V} (hV₀ : V₀ ∈ coarsenParts n k L) :
    partitionModularity w P - 4 / (k : ℝ) - 1 / (k : ℝ) ^ 2 ≤
      partitionModularity w (coarsenAbsorbPartition hn hL_eq hne hdisj hV₀) := by
  have : Nonempty V := Fintype.card_pos_iff.mp (hcard ▸ hn)
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have htot_pos : 0 < totalWeight w := by
    rw [totalWeight_of_isRegularWeight hreg, hcard]; positivity
  let P'' := coarsenAbsorbPartition hn hL_eq hne hdisj hV₀
  let C := coarsenParts n k L
  let Bbig := coarsenBigParts n k L
  let U := coarsenRemainder n k L
  have hcov := biUnion_coarsenParts_union_remainder hn (k := k) hne hdisj
  have hVU_notMem := notMem_erase_coarsenParts_union_remainder hn (k := k) hne hdisj hV₀
  have hedge_ge : edgeContribution w P ≤ edgeContribution w P'' := by
    rw [edgeContribution_def, edgeContribution_def,
      ite_of_not htot_pos.ne', ite_of_not htot_pos.ne', ← Finset.sum_div, ← Finset.sum_div]
    refine div_le_div_of_nonneg_right ?_ htot_pos.le
    have hstep1 : ∑ A ∈ P.parts, subsetWeight w A ≤
        (∑ B ∈ C, subsetWeight w B) + subsetWeight w U := by
      rw [← hL_eq]
      exact sum_le_sum_coarsenParts_add_remainder hn hnodup hne hdisj (subsetWeight w)
        (subsetWeight_superadd hreg.1.nonneg) (subsetWeight_empty w)
    have hstep2 : (∑ B ∈ C, subsetWeight w B) + subsetWeight w U ≤
        ∑ B ∈ P''.parts, subsetWeight w B := by
      rw [parts_coarsenAbsorbPartition, Finset.sum_insert hVU_notMem,
        ← Finset.add_sum_erase C (subsetWeight w) hV₀]
      linarith [subsetWeight_superadd hreg.1.nonneg V₀ U (hcov.2.1 V₀ hV₀)]
    exact hstep1.trans hstep2
  have htax_le : degreeTax w P'' ≤ degreeTax w P + 4 / (k : ℝ) + 1 / (k : ℝ) ^ 2 := by
    rw [degreeTax_of_isRegularWeight hreg hd, degreeTax_of_isRegularWeight hreg hd, hcard,
      ← Finset.sum_div, ← Finset.sum_div]
    have hbig_sub_P : Bbig ⊆ P.parts := fun B hB ↦
      hL_eq ▸ mem_coarsenBigParts_mem_of_mem hn hne hdisj hB
    have hP_ge_big : ∑ B ∈ Bbig, (B.card : ℝ) ^ 2 ≤ ∑ A ∈ P.parts, (A.card : ℝ) ^ 2 :=
      Finset.sum_le_sum_of_subset_of_nonneg hbig_sub_P fun _ _ _ ↦ sq_nonneg _
    have hP''_le := sum_sq_coarsenAbsorbPartition_le hn hk hcard hL_eq hne hdisj hV₀
    have htotal_sq : ∑ B ∈ P''.parts, (B.card : ℝ) ^ 2 ≤
        (∑ A ∈ P.parts, (A.card : ℝ) ^ 2) + 4 * (n : ℝ) ^ 2 / (k : ℝ) +
          (n : ℝ) ^ 2 / (k : ℝ) ^ 2 := by linarith
    have hdiv := div_le_div_of_nonneg_right htotal_sq (sq_nonneg (n : ℝ))
    have hrew : ((∑ A ∈ P.parts, (A.card : ℝ) ^ 2) + 4 * (n : ℝ) ^ 2 / (k : ℝ) +
        (n : ℝ) ^ 2 / (k : ℝ) ^ 2) / (n : ℝ) ^ 2 =
        (∑ A ∈ P.parts, (A.card : ℝ) ^ 2) / (n : ℝ) ^ 2 + 4 / (k : ℝ) + 1 / (k : ℝ) ^ 2 := by
      field_simp [hn_pos.ne', hk_pos.ne']
    linarith
  rw [partitionModularity_def, partitionModularity_def]
  linarith

private lemma partitionModularity_le_of_giant_part {w : V → V → ℝ} {n k : ℕ} {d : ℝ}
    (hreg : IsRegularWeight w d) (hcard : Fintype.card V = n) (hn : 0 < n) (hk : 2 ≤ k)
    (hd : 0 < d) {P : Finpartition (Finset.univ : Finset V)} {A₀ : Finset V}
    (hA₀ : A₀ ∈ P.parts) (hgiant : (k - 2) * n ≤ k * A₀.card) :
    partitionModularity w P ≤ 4 / (k : ℝ) := by
  have : Nonempty V := Fintype.card_pos_iff.mp (hcard ▸ hn)
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hk_pos : (0 : ℝ) < k := by positivity
  have hedge_le : edgeContribution w P ≤ 1 := by
    rw [edgeContribution_def]
    split_ifs with h0
    · norm_num
    · have hpos : 0 < totalWeight w :=
        lt_of_le_of_ne (totalWeight_nonneg hreg.1.nonneg) (Ne.symm h0)
      rw [← Finset.sum_div, div_le_one hpos]
      exact sum_parts_subsetWeight_le_totalWeight hreg.1.nonneg P
  have htax_ge : ((k : ℝ) - 2) ^ 2 / (k : ℝ) ^ 2 ≤ degreeTax w P := by
    rw [degreeTax_of_isRegularWeight hreg hd, hcard]
    have hsingle : (A₀.card : ℝ) ^ 2 / (n : ℝ) ^ 2 ≤
        ∑ A ∈ P.parts, (A.card : ℝ) ^ 2 / (n : ℝ) ^ 2 :=
      Finset.single_le_sum (f := fun A : Finset V ↦ (A.card : ℝ) ^ 2 / (n : ℝ) ^ 2)
        (fun A _ ↦ div_nonneg (sq_nonneg _) (sq_nonneg _)) hA₀
    refine le_trans ?_ hsingle
    have hk2_nn : 0 ≤ (k : ℝ) - 2 := by
      have : (2 : ℝ) ≤ k := by exact_mod_cast hk
      linarith
    have hcast : ((k : ℝ) - 2) * (n : ℝ) ≤ (k : ℝ) * (A₀.card : ℝ) := by
      have h1 : (((k - 2) * n : ℕ) : ℝ) ≤ ((k * A₀.card : ℕ) : ℝ) := by exact_mod_cast hgiant
      rwa [Nat.cast_mul, Nat.cast_sub hk, Nat.cast_ofNat, Nat.cast_mul] at h1
    have hdiv_le : ((k : ℝ) - 2) / (k : ℝ) ≤ (A₀.card : ℝ) / (n : ℝ) := by
      rw [div_le_div_iff₀ hk_pos hn_pos]; linarith
    have hsq := pow_le_pow_left₀ (div_nonneg hk2_nn hk_pos.le) hdiv_le 2
    simpa [div_pow] using hsq
  have h1 : 1 - ((k : ℝ) - 2) ^ 2 / (k : ℝ) ^ 2 ≤ 4 / (k : ℝ) := by
    have hid : 4 / (k : ℝ) - (1 - ((k : ℝ) - 2) ^ 2 / (k : ℝ) ^ 2) = 4 / (k : ℝ) ^ 2 := by
      field_simp [hk_pos.ne']; ring
    have hnn : 0 ≤ 4 / (k : ℝ) ^ 2 := by positivity
    linarith
  rw [partitionModularity_def]
  linarith

private lemma cut_ratio_le_of_approx {a b c t δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ < 1)
    (hc : 0 < c) (ha : 0 ≤ a) (hnum : a ≤ (1 + δ) * b) (hden : (1 - δ) * c ≤ t) :
    a / t ≤ ((1 + δ) / (1 - δ)) * (b / c) := by
  have h1sub : 0 < 1 - δ := sub_pos.mpr hδ1
  have hb_nn : 0 ≤ b := by
    have : 0 ≤ (1 + δ) * b := ha.trans hnum
    exact nonneg_of_mul_nonneg_right this (by linarith)
  calc
    a / t ≤ ((1 + δ) * b) / ((1 - δ) * c) :=
      div_le_div₀ (mul_nonneg (by linarith) hb_nn) hnum (by positivity) hden
    _ = ((1 + δ) / (1 - δ)) * (b / c) := by field_simp [h1sub.ne', hc.ne']

private lemma cut_ratio_ge_of_approx {a b c t δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ < 1)
    (hc : 0 < c) (ht : 0 < t) (hb : 0 ≤ b) (hnum : (1 - δ) * b ≤ a) (hden : t ≤ (1 + δ) * c) :
    ((1 - δ) / (1 + δ)) * (b / c) ≤ a / t := by
  have h1sub : 0 ≤ 1 - δ := sub_nonneg.mpr hδ1.le
  have h1add : 0 < 1 + δ := by linarith
  have ha_nn : 0 ≤ a := (mul_nonneg h1sub hb).trans hnum
  calc
    ((1 - δ) / (1 + δ)) * (b / c) = ((1 - δ) * b) / ((1 + δ) * c) := by
      field_simp [h1add.ne', hc.ne']
    _ ≤ a / t := div_le_div₀ ha_nn hnum ht hden

private lemma tax_term_le_of_approx {dB n d δ SG eG : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ < 1)
    (hd : 0 < d) (hn : 0 < n) (hB : 0 ≤ SG)
    (hdeg : SG ≤ (1 + δ) * (d * dB)) (hden : (1 - δ) * (d * n) ≤ 2 * eG) :
    SG ^ 2 / (4 * eG ^ 2) ≤ ((1 + δ) / (1 - δ)) ^ 2 * (dB ^ 2 / n ^ 2) := by
  have h1sub : 0 < 1 - δ := sub_pos.mpr hδ1
  have hnum_sq : SG ^ 2 ≤ (1 + δ) ^ 2 * (d ^ 2 * dB ^ 2) := by
    have hsq := pow_le_pow_left₀ hB hdeg 2
    linarith [show ((1 + δ) * (d * dB)) ^ 2 = (1 + δ) ^ 2 * (d ^ 2 * dB ^ 2) by ring]
  have hden_sq : (1 - δ) ^ 2 * (d ^ 2 * n ^ 2) ≤ 4 * eG ^ 2 := by
    have hsq := pow_le_pow_left₀ (by positivity) hden 2
    linarith [show ((1 - δ) * (d * n)) ^ 2 = (1 - δ) ^ 2 * (d ^ 2 * n ^ 2) by ring,
      show (2 * eG) ^ 2 = 4 * eG ^ 2 by ring]
  calc
    SG ^ 2 / (4 * eG ^ 2) ≤ ((1 + δ) ^ 2 * (d ^ 2 * dB ^ 2)) / ((1 - δ) ^ 2 * (d ^ 2 * n ^ 2)) :=
      div_le_div₀ (by positivity) hnum_sq (by positivity) hden_sq
    _ = ((1 + δ) / (1 - δ)) ^ 2 * (dB ^ 2 / n ^ 2) := by
      field_simp [h1sub.ne', hd.ne', hn.ne']

private lemma tax_term_ge_of_approx {dB n d δ SG eG : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ < 1)
    (hd : 0 < d) (hn : 0 < n) (heG : 0 < eG) (hdB : 0 ≤ dB)
    (hdeg : (1 - δ) * (d * dB) ≤ SG) (hden : 2 * eG ≤ (1 + δ) * (d * n)) :
    ((1 - δ) / (1 + δ)) ^ 2 * (dB ^ 2 / n ^ 2) ≤ SG ^ 2 / (4 * eG ^ 2) := by
  have h1add : 0 < 1 + δ := by linarith
  have hnum_sq : (1 - δ) ^ 2 * (d ^ 2 * dB ^ 2) ≤ SG ^ 2 := by
    have hsq := pow_le_pow_left₀ (by positivity) hdeg 2
    linarith [show ((1 - δ) * (d * dB)) ^ 2 = (1 - δ) ^ 2 * (d ^ 2 * dB ^ 2) by ring]
  have hden_sq : 4 * eG ^ 2 ≤ (1 + δ) ^ 2 * (d ^ 2 * n ^ 2) := by
    have hsq := pow_le_pow_left₀ (by positivity) hden 2
    linarith [show ((1 + δ) * (d * n)) ^ 2 = (1 + δ) ^ 2 * (d ^ 2 * n ^ 2) by ring,
      show (2 * eG) ^ 2 = 4 * eG ^ 2 by ring]
  calc
    ((1 - δ) / (1 + δ)) ^ 2 * (dB ^ 2 / n ^ 2)
        = ((1 - δ) ^ 2 * (d ^ 2 * dB ^ 2)) / ((1 + δ) ^ 2 * (d ^ 2 * n ^ 2)) := by
          field_simp [h1add.ne', hd.ne', hn.ne']
    _ ≤ SG ^ 2 / (4 * eG ^ 2) :=
          div_le_div₀ (by positivity) hnum_sq (by positivity) hden_sq

private lemma rel_err_mul_upper {δ S T : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ < 1)
    (hS1 : S ≤ 1) (hT1 : T ≤ 1) :
    ((1 + δ) / (1 - δ) - 1) * S + (((1 + δ) / (1 - δ)) ^ 2 - 1) * T ≤ 6 * δ / (1 - δ) ^ 2 := by
  have h1sub : 0 < 1 - δ := sub_pos.mpr hδ1
  have hid1 : (1 + δ) / (1 - δ) - 1 = 2 * δ / (1 - δ) := by field_simp [h1sub.ne']; ring
  have hid2 : ((1 + δ) / (1 - δ)) ^ 2 - 1 = 4 * δ / (1 - δ) ^ 2 := by
    field_simp [h1sub.ne']; ring
  have h1 : ((1 + δ) / (1 - δ) - 1) * S ≤ 2 * δ / (1 - δ) ^ 2 := by
    rw [hid1]
    calc
      (2 * δ / (1 - δ)) * S ≤ (2 * δ / (1 - δ)) * 1 :=
        mul_le_mul_of_nonneg_left hS1 (by positivity)
      _ ≤ 2 * δ / (1 - δ) ^ 2 := by
        rw [mul_one]
        have hsq : (1 - δ) ^ 2 ≤ 1 - δ := by nlinarith
        exact div_le_div_of_nonneg_left (by positivity) (by positivity) hsq
  have h2 : (((1 + δ) / (1 - δ)) ^ 2 - 1) * T ≤ 4 * δ / (1 - δ) ^ 2 := by
    rw [hid2]
    calc
      (4 * δ / (1 - δ) ^ 2) * T ≤ (4 * δ / (1 - δ) ^ 2) * 1 :=
        mul_le_mul_of_nonneg_left hT1 (by positivity)
      _ = 4 * δ / (1 - δ) ^ 2 := mul_one _
  have hsum_eq : 2 * δ / (1 - δ) ^ 2 + 4 * δ / (1 - δ) ^ 2 = 6 * δ / (1 - δ) ^ 2 := by ring
  linarith

private lemma rel_err_mul_lower {δ S T : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ < 1)
    (hS1 : S ≤ 1) (hT1 : T ≤ 1) :
    (1 - (1 - δ) / (1 + δ)) * S + (1 - ((1 - δ) / (1 + δ)) ^ 2) * T ≤
      6 * δ / (1 - δ) ^ 2 := by
  have h1add : 0 < 1 + δ := by linarith
  have h1sub : 0 < 1 - δ := sub_pos.mpr hδ1
  have hid1 : 1 - (1 - δ) / (1 + δ) = 2 * δ / (1 + δ) := by field_simp [h1add.ne']; ring
  have hid2 : 1 - ((1 - δ) / (1 + δ)) ^ 2 = 4 * δ / (1 + δ) ^ 2 := by
    field_simp [h1add.ne']; ring
  have h1 : (1 - (1 - δ) / (1 + δ)) * S ≤ 2 * δ / (1 - δ) ^ 2 := by
    rw [hid1]
    calc
      (2 * δ / (1 + δ)) * S ≤ (2 * δ / (1 + δ)) * 1 :=
        mul_le_mul_of_nonneg_left hS1 (by positivity)
      _ ≤ 2 * δ / (1 - δ) ^ 2 := by
        rw [mul_one]
        have hsq : (1 - δ) ^ 2 ≤ 1 + δ := by nlinarith
        exact div_le_div_of_nonneg_left (by positivity) (by positivity) hsq
  have h2 : (1 - ((1 - δ) / (1 + δ)) ^ 2) * T ≤ 4 * δ / (1 - δ) ^ 2 := by
    rw [hid2]
    calc
      (4 * δ / (1 + δ) ^ 2) * T ≤ (4 * δ / (1 + δ) ^ 2) * 1 :=
        mul_le_mul_of_nonneg_left hT1 (by positivity)
      _ ≤ 4 * δ / (1 - δ) ^ 2 := by
        rw [mul_one]
        have hsq : (1 - δ) ^ 2 ≤ (1 + δ) ^ 2 := by nlinarith
        exact div_le_div_of_nonneg_left (by positivity) (by positivity) hsq
  have hsum_eq : 2 * δ / (1 - δ) ^ 2 + 4 * δ / (1 - δ) ^ 2 = 6 * δ / (1 - δ) ^ 2 := by ring
  linarith

/-- **Deterministic Lower Modularity Stability Bound**: let `(V, w)` be a `d`-regular nonnegative
symmetric weighted graph on `n > 0` vertices with `d > 0`, let `G : SimpleGraph V` be a simple
graph on `V`, and let `k ≥ 2` and `0 ≤ δ < 1`. Suppose total edges, balanced cuts, and degree sums
concentrate within relative error `δ`. Then
`modularity w ≤ graphModularity G + 4 / k + 1 / k ^ 2 + 6 * δ / (1 - δ) ^ 2`. -/
theorem modularity_le_graphModularity_add {w : V → V → ℝ}
    (G : SimpleGraph V) [DecidableRel G.Adj] {n k : ℕ} {d δ : ℝ}
    (hreg : IsRegularWeight w d) (hcard : Fintype.card V = n) (hn : 0 < n) (hk : 2 ≤ k)
    (hd : 0 < d) (hδ0 : 0 ≤ δ) (hδ1 : δ < 1)
    (htot : |(G.edgeSet.ncard : ℝ) - d * (n : ℝ) / 2| ≤ δ * (d * (n : ℝ) / 2))
    (hcut : ∀ A : Finset V, n ≤ k * A.card → k * A.card ≤ (k - 1) * n →
      |(#(G.interedges A Aᶜ) : ℝ) - interWeight w A Aᶜ| ≤ δ * interWeight w A Aᶜ)
    (hdeg : ∀ A : Finset V, n ≤ k * A.card →
      |(∑ v ∈ A, (G.degree v : ℝ)) - d * (A.card : ℝ)| ≤ δ * (d * (A.card : ℝ))) :
    modularity w ≤
      graphModularity G + 4 / (k : ℝ) + 1 / (k : ℝ) ^ 2 + 6 * δ / (1 - δ) ^ 2 := by
  have h1sub : 0 < 1 - δ := sub_pos.mpr hδ1
  have herr_nn : 0 ≤ 6 * δ / (1 - δ) ^ 2 := by positivity
  by_cases hk4 : 4 ≤ k
  · have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    obtain ⟨P, hP_opt⟩ := exists_partitionModularity_eq_modularity w
    rw [← hP_opt]
    by_cases hhas_giant : ∃ A₀ ∈ P.parts, (k - 2) * n ≤ k * A₀.card
    · obtain ⟨A₀, hA₀, hgiant⟩ := hhas_giant
      have hle4 := partitionModularity_le_of_giant_part hreg hcard hn hk hd hA₀ hgiant
      have hG_nn := graphModularity_nonneg G
      have h1k2_nn : 0 ≤ 1 / (k : ℝ) ^ 2 := by positivity
      linarith
    · push Not at hhas_giant
      have hP_upper : ∀ A ∈ P.parts, k * A.card ≤ (k - 2) * n :=
        fun A hA ↦ (hhas_giant A hA).le
      obtain ⟨L, hnodup, hL_eq, hne_L, hdisj_L⟩ := exists_list_of_parts P
      obtain ⟨V₀, hV₀⟩ := coarsenParts_nonempty hn (k := k) (by omega) hcard hL_eq
        hne_L hdisj_L
      let P'' := coarsenAbsorbPartition hn (k := k) hL_eq hne_L hdisj_L hV₀
      have hdrop := partitionModularity_coarsenAbsorbPartition_ge hreg hcard hn (k := k)
        (by omega) hd hnodup hL_eq hne_L hdisj_L hV₀
      have hG_edges_ge : (1 - δ) * (d * (n : ℝ) / 2) ≤ (G.edgeSet.ncard : ℝ) := by
        linarith [(abs_le.mp htot).1]
      have hG_edges_pos : 0 < G.edgeSet.ncard :=
        Nat.cast_pos.mp (lt_of_lt_of_le (by positivity) hG_edges_ge)
      have h2tot_w : 2 * totalWeight w = d * (n : ℝ) := by
        rw [two_mul_totalWeight_of_isRegularWeight hreg, hcard]
      have htot_w_pos : 0 < totalWeight w := by linarith [mul_pos hd hn_pos]
      have htot_w_ne : totalWeight w ≠ 0 := htot_w_pos.ne'
      have hcut_P'' : ∑ B ∈ P''.parts, (#(G.interedges B Bᶜ) : ℝ) / (2 * (G.edgeSet.ncard : ℝ)) ≤
          ((1 + δ) / (1 - δ)) * ∑ B ∈ P''.parts, interWeight w B Bᶜ / (2 * totalWeight w) := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun B hB ↦ ?_
        obtain ⟨hB_lo, hB_hi⟩ := card_mem_coarsenAbsorbPartition_bounds hn hk4 hL_eq hne_L hdisj_L
          hP_upper hV₀ hB
        have hc := (abs_le.mp (hcut B hB_lo hB_hi)).2
        exact cut_ratio_le_of_approx hδ0 hδ1 (by positivity) (Nat.cast_nonneg _)
          (by linarith) (by rw [h2tot_w]; linarith)
      have hcut_sum_w_le : ∑ B ∈ P''.parts, interWeight w B Bᶜ / (2 * totalWeight w) ≤ 1 := by
        have h1 := edgeContribution_eq_one_sub htot_w_ne P''
        have h0 : 0 ≤ edgeContribution w P'' := by
          rw [edgeContribution_def, ite_of_not htot_w_ne]
          exact Finset.sum_nonneg fun B _ ↦
            div_nonneg (subsetWeight_nonneg hreg.1.nonneg B) htot_w_pos.le
        linarith
      have : Nonempty V := Fintype.card_pos_iff.mp (hcard ▸ hn)
      have htax_P'' : graphDegreeTax G P'' ≤ ((1 + δ) / (1 - δ)) ^ 2 * degreeTax w P'' := by
        rw [graphDegreeTax_def, ite_of_not (Nat.ne_of_gt hG_edges_pos),
          degreeTax_of_isRegularWeight hreg hd, hcard, Finset.mul_sum]
        refine Finset.sum_le_sum fun B hB ↦ ?_
        obtain ⟨hB_lo, _⟩ := card_mem_coarsenAbsorbPartition_bounds hn hk4 hL_eq hne_L hdisj_L
          hP_upper hV₀ hB
        have hdB := (abs_le.mp (hdeg B hB_lo)).2
        have hdeg_le : ∑ v ∈ B, (G.degree v : ℝ) ≤ (1 + δ) * (d * (B.card : ℝ)) := by linarith
        have hdeg_nn : 0 ≤ ∑ v ∈ B, (G.degree v : ℝ) :=
          Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _
        simpa [show (2 * (G.edgeSet.ncard : ℝ)) ^ 2 = 4 * (G.edgeSet.ncard : ℝ) ^ 2 by ring] using
          tax_term_le_of_approx hδ0 hδ1 hd hn_pos hdeg_nn hdeg_le (by linarith)
      have htax_w_le : degreeTax w P'' ≤ 1 := by
        rw [degreeTax_of_isRegularWeight hreg hd, hcard, ← Finset.sum_div,
          div_le_one (by positivity)]
        have hsum_P'' : ∑ B ∈ P''.parts, (B.card : ℝ) = (n : ℝ) := by
          have hc := P''.sum_card_parts; rw [Finset.card_univ, hcard] at hc; exact_mod_cast hc
        rw [← hsum_P'']
        exact Finset.sum_sq_le_sq_sum_of_nonneg fun _ _ ↦ Nat.cast_nonneg _
      have hrel := rel_err_mul_upper hδ0 hδ1 hcut_sum_w_le htax_w_le
      have hq_G_ge : partitionModularity w P'' - 6 * δ / (1 - δ) ^ 2 ≤
          graphPartitionModularity G P'' := by
        rw [graphPartitionModularity_def, graphEdgeContribution_eq_one_sub G hG_edges_pos,
          partitionModularity_def, edgeContribution_eq_one_sub htot_w_ne]
        linarith [hcut_P'', htax_P'']
      have hle_modG := graphPartitionModularity_le_graphModularity G P''
      linarith
  · have hk_le3 : (k : ℝ) ≤ 3 := by exact_mod_cast (by omega : k ≤ 3)
    have hk_pos : (0 : ℝ) < k := by positivity
    have h4k : (1 : ℝ) ≤ 4 / (k : ℝ) := by rw [le_div_iff₀ hk_pos]; linarith
    have hw1 : modularity w ≤ 1 := modularity_le_one hreg.1.nonneg
    have hG0 : 0 ≤ graphModularity G := graphModularity_nonneg G
    have h1k2 : 0 ≤ 1 / (k : ℝ) ^ 2 := by positivity
    linarith

private lemma sum_sq_small_and_remainder_le {n k : ℕ} (hn : 0 < n) (hk : 1 ≤ k)
    (hcard : Fintype.card V = n) {L : List (Finset V)}
    (hne : ∀ A ∈ L, A.Nonempty) (hdisj : L.Pairwise Disjoint) :
    ∑ B ∈ coarsenParts n k L \ coarsenBigParts n k L, (B.card : ℝ) ^ 2 / (n : ℝ) ^ 2 +
        ((coarsenRemainder n k L).card : ℝ) ^ 2 / (n : ℝ) ^ 2 ≤
      2 / (k : ℝ) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  let C := coarsenParts n k L
  let Bbig := coarsenBigParts n k L
  let U := coarsenRemainder n k L
  have hcov := biUnion_coarsenParts_union_remainder hn (k := k) hne hdisj
  have hdisj_CU : Disjoint (C.biUnion id) U := by
    rw [Finset.disjoint_left]
    intro x hxC hxU
    obtain ⟨B, hBC, hxB⟩ := Finset.mem_biUnion.mp hxC
    exact Finset.disjoint_left.mp (hcov.2.1 B hBC) hxB hxU
  have h1 : ∑ B ∈ C \ Bbig, B.card ≤ ∑ B ∈ C, B.card :=
    Finset.sum_le_sum_of_subset Finset.sdiff_subset
  have hcu : (C.biUnion id).card = ∑ B ∈ C, B.card := by
    simpa using Finset.card_biUnion hcov.1
  have h2 : (∑ B ∈ C, B.card) + U.card ≤ n := by
    rw [← hcu, ← Finset.card_union_of_disjoint hdisj_CU, ← hcard]
    exact Finset.card_le_univ _
  have hsum_CU : (∑ B ∈ C \ Bbig, (B.card : ℝ)) + (U.card : ℝ) ≤ n := by
    exact_mod_cast (Nat.add_le_add_right h1 U.card).trans h2
  have hsmall_lin : ∑ B ∈ C \ Bbig, (B.card : ℝ) ^ 2 ≤
      (2 * (n : ℝ) / (k : ℝ)) * ∑ B ∈ C \ Bbig, (B.card : ℝ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun B hB ↦ ?_
    have hnotbig : ¬ (2 * n < k * B.card) := by
      have hm := Finset.mem_sdiff.mp hB
      exact fun hgt ↦ hm.2 ((mem_coarsenBigParts_iff n k L B).mpr ⟨hm.1, hgt⟩)
    have hle_nat : (k : ℝ) * B.card ≤ 2 * n := by exact_mod_cast Nat.not_lt.mp hnotbig
    have hBk : (B.card : ℝ) ≤ 2 * (n : ℝ) / (k : ℝ) := (le_div_iff₀' hk_pos).mpr hle_nat
    have hBc : (0 : ℝ) ≤ (B.card : ℝ) := Nat.cast_nonneg B.card
    nlinarith
  have hU_le : (U.card : ℝ) ≤ (n : ℝ) / (k : ℝ) := by
    rw [le_div_iff₀' hk_pos]
    exact_mod_cast (card_coarsenRemainder_lt hn (k := k) hne hdisj).le
  have hU_sq : (U.card : ℝ) ^ 2 ≤ (2 * (n : ℝ) / (k : ℝ)) * (U.card : ℝ) := by
    have h2n_eq : 2 * (n : ℝ) / (k : ℝ) = 2 * ((n : ℝ) / (k : ℝ)) := by ring
    have hnn : (0 : ℝ) ≤ (n : ℝ) / (k : ℝ) := by positivity
    have h1' : (U.card : ℝ) ≤ 2 * (n : ℝ) / (k : ℝ) := by linarith
    have hUc : (0 : ℝ) ≤ (U.card : ℝ) := Nat.cast_nonneg U.card
    nlinarith
  have htot_sq : ∑ B ∈ C \ Bbig, (B.card : ℝ) ^ 2 + (U.card : ℝ) ^ 2 ≤
      2 * (n : ℝ) ^ 2 / (k : ℝ) := by
    calc
      ∑ B ∈ C \ Bbig, (B.card : ℝ) ^ 2 + (U.card : ℝ) ^ 2
          ≤ (2 * (n : ℝ) / (k : ℝ)) * (∑ B ∈ C \ Bbig, (B.card : ℝ) + (U.card : ℝ)) := by
            linarith
      _ ≤ (2 * (n : ℝ) / (k : ℝ)) * (n : ℝ) :=
            mul_le_mul_of_nonneg_left hsum_CU (by positivity)
      _ = 2 * (n : ℝ) ^ 2 / (k : ℝ) := by ring
  rw [← Finset.sum_div, ← add_div]
  calc
    (∑ B ∈ C \ Bbig, (B.card : ℝ) ^ 2 + (U.card : ℝ) ^ 2) / (n : ℝ) ^ 2
        ≤ (2 * (n : ℝ) ^ 2 / (k : ℝ)) / (n : ℝ) ^ 2 :=
          div_le_div_of_nonneg_right htot_sq (sq_nonneg _)
    _ = 2 / (k : ℝ) := by field_simp [hn_pos.ne']

private lemma graphPartitionModularity_le_of_giant_part {w : V → V → ℝ}
    (G : SimpleGraph V) [DecidableRel G.Adj] {n k : ℕ} {d δ : ℝ}
    (hn : 0 < n) (hk : 2 ≤ k)
    (hd : 0 < d) (hδ0 : 0 ≤ δ) (hδ1 : δ < 1)
    (hG_edges_pos : 0 < G.edgeSet.ncard)
    (hG_edges_le : 2 * (G.edgeSet.ncard : ℝ) ≤ (1 + δ) * (d * (n : ℝ)))
    (hdeg : ∀ A : Finset V, n ≤ k * A.card →
      |(∑ v ∈ A, (G.degree v : ℝ)) - d * (A.card : ℝ)| ≤ δ * (d * (A.card : ℝ)))
    {P : Finpartition (Finset.univ : Finset V)} {A₀ : Finset V} (hA₀ : A₀ ∈ P.parts)
    (hA₀_gt : (k - 1) * n < k * A₀.card) :
    graphPartitionModularity G P ≤ modularity w + 3 / (k : ℝ) + 6 * δ / (1 - δ) ^ 2 := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hk_pos : (0 : ℝ) < k := by positivity
  have h1add_pos : 0 < 1 + δ := by linarith
  have hG_pos_r : (0 : ℝ) < G.edgeSet.ncard := Nat.cast_pos.mpr hG_edges_pos
  have hA₀_lo : n ≤ k * A₀.card := by
    have : n ≤ (k - 1) * n := Nat.le_mul_of_pos_left n (by omega)
    omega
  have hdeg_A₀ : (1 - δ) * (d * (A₀.card : ℝ)) ≤ ∑ v ∈ A₀, (G.degree v : ℝ) := by
    linarith [(abs_le.mp (hdeg A₀ hA₀_lo)).1]
  have hedge_le1 : graphEdgeContribution G P ≤ 1 := by
    rw [graphEdgeContribution_eq_weighted, edgeContribution_def]
    split_ifs with h0
    · norm_num
    · have hpos : 0 < totalWeight (simpleGraphWeight G) :=
        lt_of_le_of_ne (totalWeight_nonneg (isGraphWeight_simpleGraphWeight G).nonneg) (Ne.symm h0)
      rw [← Finset.sum_div, div_le_one hpos]
      exact sum_parts_subsetWeight_le_totalWeight (isGraphWeight_simpleGraphWeight G).nonneg P
  have htax_ge :
      ((1 - δ) / (1 + δ)) ^ 2 * (((k : ℝ) - 1) ^ 2 / (k : ℝ) ^ 2) ≤ graphDegreeTax G P := by
    rw [graphDegreeTax_def, ite_of_not (Nat.ne_of_gt hG_edges_pos)]
    refine le_trans ?_
      (Finset.single_le_sum
        (f := fun A : Finset V ↦ (∑ v ∈ A, (G.degree v : ℝ)) ^ 2 /
          (4 * (G.edgeSet.ncard : ℝ) ^ 2))
        (fun A _ ↦ div_nonneg (sq_nonneg _) (by positivity)) hA₀)
    have hfrac1 := tax_term_ge_of_approx hδ0 hδ1 hd hn_pos hG_pos_r (Nat.cast_nonneg _)
      hdeg_A₀ hG_edges_le
    refine le_trans (mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)) hfrac1
    have hk1_nn : 0 ≤ (k : ℝ) - 1 := by
      have : (2 : ℝ) ≤ k := by exact_mod_cast hk
      linarith
    have hcast : ((k : ℝ) - 1) * (n : ℝ) ≤ (k : ℝ) * (A₀.card : ℝ) := by
      have h1 : (((k - 1) * n : ℕ) : ℝ) ≤ ((k * A₀.card : ℕ) : ℝ) := by
        exact_mod_cast hA₀_gt.le
      rwa [Nat.cast_mul, Nat.cast_sub (by omega), Nat.cast_one, Nat.cast_mul] at h1
    have hdiv_le : ((k : ℝ) - 1) / (k : ℝ) ≤ (A₀.card : ℝ) / (n : ℝ) := by
      rw [div_le_div_iff₀ hk_pos hn_pos]; linarith
    simpa [div_pow] using pow_le_pow_left₀ (div_nonneg hk1_nn hk_pos.le) hdiv_le 2
  have hmod_bound : 1 - ((1 - δ) / (1 + δ)) ^ 2 * (((k : ℝ) - 1) ^ 2 / (k : ℝ) ^ 2) ≤
      2 / (k : ℝ) + 4 * δ / (1 - δ) ^ 2 := by
    have h1 : 1 - ((1 - δ) / (1 + δ)) ^ 2 ≤ 4 * δ / (1 - δ) ^ 2 := by
      have hid : 1 - ((1 - δ) / (1 + δ)) ^ 2 = 4 * δ / (1 + δ) ^ 2 := by
        field_simp [h1add_pos.ne']; ring
      rw [hid]
      have hle_sq : (1 - δ) ^ 2 ≤ (1 + δ) ^ 2 := by nlinarith
      exact div_le_div_of_nonneg_left (by positivity) (by positivity) hle_sq
    have h2 : 1 - ((k : ℝ) - 1) ^ 2 / (k : ℝ) ^ 2 ≤ 2 / (k : ℝ) := by
      have hid : 2 / (k : ℝ) - (1 - ((k : ℝ) - 1) ^ 2 / (k : ℝ) ^ 2) = 1 / (k : ℝ) ^ 2 := by
        field_simp [hk_pos.ne']; ring
      have hnn : 0 ≤ 1 / (k : ℝ) ^ 2 := by positivity
      linarith
    have hr_le1 : ((1 - δ) / (1 + δ)) ^ 2 ≤ 1 := by
      have hle1 : (1 - δ) / (1 + δ) ≤ 1 := (div_le_one h1add_pos).mpr (by linarith)
      simpa using pow_le_pow_left₀ (by positivity) hle1 2
    have hk_frac_nn : 0 ≤ 1 - ((k : ℝ) - 1) ^ 2 / (k : ℝ) ^ 2 := by
      have hk1_ge : (1 : ℝ) ≤ k := by exact_mod_cast (by omega : 1 ≤ k)
      have hle : ((k : ℝ) - 1) ^ 2 ≤ (k : ℝ) ^ 2 := by nlinarith
      exact sub_nonneg.mpr ((div_le_one (by positivity)).mpr hle)
    have hmul_le : ((1 - δ) / (1 + δ)) ^ 2 * (1 - ((k : ℝ) - 1) ^ 2 / (k : ℝ) ^ 2) ≤
        2 / (k : ℝ) := by
      calc
        ((1 - δ) / (1 + δ)) ^ 2 * (1 - ((k : ℝ) - 1) ^ 2 / (k : ℝ) ^ 2)
            ≤ 1 * (1 - ((k : ℝ) - 1) ^ 2 / (k : ℝ) ^ 2) :=
              mul_le_mul_of_nonneg_right hr_le1 hk_frac_nn
        _ ≤ 2 / (k : ℝ) := by linarith
    linarith [show 1 - ((1 - δ) / (1 + δ)) ^ 2 * (((k : ℝ) - 1) ^ 2 / (k : ℝ) ^ 2) =
      (1 - ((1 - δ) / (1 + δ)) ^ 2) +
        ((1 - δ) / (1 + δ)) ^ 2 * (1 - ((k : ℝ) - 1) ^ 2 / (k : ℝ) ^ 2) by ring]
  rw [graphPartitionModularity_def]
  have hw_nn := modularity_nonneg w
  have h23k : 2 / (k : ℝ) ≤ 3 / (k : ℝ) :=
    div_le_div_of_nonneg_right (by norm_num) hk_pos.le
  have h46 : 4 * δ / (1 - δ) ^ 2 ≤ 6 * δ / (1 - δ) ^ 2 :=
    div_le_div_of_nonneg_right (by linarith) (sq_nonneg _)
  linarith

/-- **Deterministic Upper Modularity Stability Bound**: let `(V, w)` be a `d`-regular nonnegative
symmetric weighted graph on `n > 0` vertices with `d > 0`, let `G : SimpleGraph V`, and let
`k ≥ 2` and `0 ≤ δ < 1`. Under total-edge, balanced-cut, and degree-sum concentration within
relative error `δ`, `graphModularity G ≤ modularity w + 3 / k + 6 * δ / (1 - δ) ^ 2`. -/
theorem graphModularity_le_modularity_add {w : V → V → ℝ}
    (G : SimpleGraph V) [DecidableRel G.Adj] {n k : ℕ} {d δ : ℝ}
    (hreg : IsRegularWeight w d) (hcard : Fintype.card V = n) (hn : 0 < n) (hk : 2 ≤ k)
    (hd : 0 < d) (hδ0 : 0 ≤ δ) (hδ1 : δ < 1)
    (htot : |(G.edgeSet.ncard : ℝ) - d * (n : ℝ) / 2| ≤ δ * (d * (n : ℝ) / 2))
    (hcut : ∀ A : Finset V, n ≤ k * A.card → k * A.card ≤ (k - 1) * n →
      |(#(G.interedges A Aᶜ) : ℝ) - interWeight w A Aᶜ| ≤ δ * interWeight w A Aᶜ)
    (hdeg : ∀ A : Finset V, n ≤ k * A.card →
      |(∑ v ∈ A, (G.degree v : ℝ)) - d * (A.card : ℝ)| ≤ δ * (d * (A.card : ℝ))) :
    graphModularity G ≤
      modularity w + 3 / (k : ℝ) + 6 * δ / (1 - δ) ^ 2 := by
  have h1sub : 0 < 1 - δ := sub_pos.mpr hδ1
  have herr_nn : 0 ≤ 6 * δ / (1 - δ) ^ 2 := by positivity
  by_cases hk3 : 3 ≤ k
  · have : Nonempty V := Fintype.card_pos_iff.mp (hcard ▸ hn)
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hk_pos : (0 : ℝ) < k := by positivity
    have hG_edges_ge : (1 - δ) * (d * (n : ℝ) / 2) ≤ (G.edgeSet.ncard : ℝ) := by
      linarith [(abs_le.mp htot).1]
    have hG_edges_le : (G.edgeSet.ncard : ℝ) ≤ (1 + δ) * (d * (n : ℝ) / 2) := by
      linarith [(abs_le.mp htot).2]
    have hG_edges_pos : 0 < G.edgeSet.ncard :=
      Nat.cast_pos.mp (lt_of_lt_of_le (by positivity) hG_edges_ge)
    have hG_pos_r : (0 : ℝ) < G.edgeSet.ncard := Nat.cast_pos.mpr hG_edges_pos
    have h2tot_w : 2 * totalWeight w = d * (n : ℝ) := by
      rw [two_mul_totalWeight_of_isRegularWeight hreg, hcard]
    have htot_w_ne : totalWeight w ≠ 0 := by linarith [mul_pos hd hn_pos]
    obtain ⟨P, hP_opt⟩ := exists_graphPartitionModularity_eq_graphModularity G
    rw [← hP_opt]
    by_cases hgiant : ∃ A₀ ∈ P.parts, (k - 1) * n < k * A₀.card
    · obtain ⟨A₀, hA₀, hA₀_gt⟩ := hgiant
      exact graphPartitionModularity_le_of_giant_part G hn hk hd hδ0 hδ1
        hG_edges_pos (by linarith) hdeg hA₀ hA₀_gt
    · push Not at hgiant
      obtain ⟨L, hnodup, hL_eq, hne_L, hdisj_L⟩ := exists_list_of_parts P
      let C := coarsenParts n k L
      let Bbig := coarsenBigParts n k L
      let U := coarsenRemainder n k L
      have hcov := biUnion_coarsenParts_union_remainder hn (k := k) hne_L hdisj_L
      have hbig_sub_C : Bbig ⊆ C := fun B hB ↦ ((mem_coarsenBigParts_iff n k L B).mp hB).1
      have hC_bounds : ∀ B ∈ C, n ≤ k * B.card ∧ k * B.card ≤ (k - 1) * n := by
        intro B hB
        refine ⟨(card_mem_coarsenParts_ge hn hne_L hdisj_L hB).2, ?_⟩
        by_cases hbig : 2 * n < k * B.card
        · exact hgiant B (hL_eq ▸ mem_coarsenBigParts_mem_of_mem hn hne_L hdisj_L
            ((mem_coarsenBigParts_iff n k L B).mpr ⟨hB, hbig⟩))
        · exact (Nat.not_lt.mp hbig).trans (Nat.mul_le_mul_right n (by omega))
      have hcut_G_ge : ∑ B ∈ C, (#(G.interedges B Bᶜ) : ℝ) ≤
          ∑ A ∈ P.parts, (#(G.interedges A Aᶜ) : ℝ) := by
        have h1 : (∑ B ∈ C, interWeight (simpleGraphWeight G) B Bᶜ) +
            interWeight (simpleGraphWeight G) U Uᶜ ≤
            ∑ A ∈ P.parts, interWeight (simpleGraphWeight G) A Aᶜ := by
          rw [← hL_eq]
          exact sum_coarsenParts_add_remainder_le_sum hn hnodup hne_L hdisj_L
            (fun X ↦ interWeight (simpleGraphWeight G) X Xᶜ)
            (interWeight_compl_subadd (isGraphWeight_simpleGraphWeight G).nonneg)
            (interWeight_empty_left _ _)
        have hU_nn : 0 ≤ interWeight (simpleGraphWeight G) U Uᶜ :=
          interWeight_nonneg (isGraphWeight_simpleGraphWeight G).nonneg U Uᶜ
        simp_rw [← interWeight_simpleGraphWeight G]
        linarith
      have hcut_G_ratio : ((1 - δ) / (1 + δ)) *
            ∑ B ∈ C, interWeight w B Bᶜ / (2 * totalWeight w) ≤
          ∑ A ∈ P.parts, (#(G.interedges A Aᶜ) : ℝ) / (2 * (G.edgeSet.ncard : ℝ)) := by
        have hdiv : ∑ B ∈ C, (#(G.interedges B Bᶜ) : ℝ) / (2 * (G.edgeSet.ncard : ℝ)) ≤
            ∑ A ∈ P.parts, (#(G.interedges A Aᶜ) : ℝ) / (2 * (G.edgeSet.ncard : ℝ)) := by
          rw [← Finset.sum_div, ← Finset.sum_div]
          exact div_le_div_of_nonneg_right hcut_G_ge (by positivity)
        refine le_trans ?_ hdiv
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun B hB ↦ ?_
        obtain ⟨hB_lo, hB_hi⟩ := hC_bounds B hB
        have hc := (abs_le.mp (hcut B hB_lo hB_hi)).1
        exact cut_ratio_ge_of_approx hδ0 hδ1 (by linarith [mul_pos hd hn_pos]) (by positivity)
          (interWeight_nonneg hreg.1.nonneg B Bᶜ) (by linarith) (by rw [h2tot_w]; linarith)
      have hbig_sub_P : Bbig ⊆ P.parts := fun B hB ↦
        hL_eq ▸ mem_coarsenBigParts_mem_of_mem hn hne_L hdisj_L hB
      have htax_G_ge : ((1 - δ) / (1 + δ)) ^ 2 *
            (∑ B ∈ Bbig, (B.card : ℝ) ^ 2 / (n : ℝ) ^ 2) ≤
          graphDegreeTax G P := by
        rw [graphDegreeTax_def, ite_of_not (Nat.ne_of_gt hG_edges_pos)]
        refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg hbig_sub_P
          fun _ _ _ ↦ div_nonneg (sq_nonneg _) (by positivity))
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun B hB ↦ ?_
        have hB_lo : n ≤ k * B.card := (hC_bounds B (hbig_sub_C hB)).1
        have hdB := (abs_le.mp (hdeg B hB_lo)).1
        exact tax_term_ge_of_approx hδ0 hδ1 hd hn_pos hG_pos_r (Nat.cast_nonneg _)
          (by linarith) (by linarith)
      let P_U := coarsenWithRemainderPartition hn (k := k) hL_eq hne_L hdisj_L
      have hPU_mod : partitionModularity w P_U ≤ modularity w :=
        partitionModularity_le_modularity w P_U
      have hU_cut : interWeight w U Uᶜ / (2 * totalWeight w) ≤ 1 / (k : ℝ) := by
        have hle_deg : interWeight w U Uᶜ ≤ ∑ u ∈ U, weightedDegree w u := by
          rw [← interWeight_univ_right]
          exact interWeight_mono hreg.1.nonneg Finset.Subset.rfl (Finset.subset_univ _)
        have hsum_deg : ∑ u ∈ U, weightedDegree w u = d * (U.card : ℝ) := by
          simp [hreg.2, mul_comm]
        have hU_le : (U.card : ℝ) ≤ (n : ℝ) / (k : ℝ) := by
          rw [le_div_iff₀' hk_pos]
          exact_mod_cast (card_coarsenRemainder_lt hn (k := k) hne_L hdisj_L).le
        have hle_dnk : interWeight w U Uᶜ ≤ d * ((n : ℝ) / (k : ℝ)) :=
          hle_deg.trans (hsum_deg ▸ mul_le_mul_of_nonneg_left hU_le hd.le)
        rw [h2tot_w]
        calc
          interWeight w U Uᶜ / (d * (n : ℝ))
              ≤ (d * ((n : ℝ) / (k : ℝ))) / (d * (n : ℝ)) :=
                div_le_div_of_nonneg_right hle_dnk (by positivity)
          _ = 1 / (k : ℝ) := by field_simp [hd.ne', hn_pos.ne']
      have hsmall_tax := sum_sq_small_and_remainder_le hn (k := k) (by omega) hcard hne_L hdisj_L
      have hPU_expand : 1 - (∑ B ∈ C, interWeight w B Bᶜ / (2 * totalWeight w)) -
            (∑ B ∈ Bbig, (B.card : ℝ) ^ 2 / (n : ℝ) ^ 2) ≤
          partitionModularity w P_U + 3 / (k : ℝ) := by
        have hC_tax_split : ∑ B ∈ C, (B.card : ℝ) ^ 2 / (n : ℝ) ^ 2 =
            (∑ B ∈ Bbig, (B.card : ℝ) ^ 2 / (n : ℝ) ^ 2) +
              ∑ B ∈ C \ Bbig, (B.card : ℝ) ^ 2 / (n : ℝ) ^ 2 := by
          rw [← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset hbig_sub_C]
        rw [partitionModularity_def, edgeContribution_eq_one_sub htot_w_ne,
          degreeTax_of_isRegularWeight hreg hd, hcard]
        by_cases hUne : U.Nonempty
        · have hU_notMem : U ∉ C := fun hmem ↦ by
            obtain ⟨x, hx⟩ := hUne
            exact Finset.disjoint_left.mp (hcov.2.1 U hmem) hx hx
          have hP_U_parts : P_U.parts = insert U C :=
            parts_coarsenWithRemainderPartition_of_nonempty hn hL_eq hne_L hdisj_L hUne
          rw [hP_U_parts, Finset.sum_insert hU_notMem, Finset.sum_insert hU_notMem]
          have hadd_3k : interWeight w U Uᶜ / (2 * totalWeight w) +
              (U.card : ℝ) ^ 2 / (n : ℝ) ^ 2 +
              ∑ B ∈ C \ Bbig, (B.card : ℝ) ^ 2 / (n : ℝ) ^ 2 ≤ 3 / (k : ℝ) := by
            have h12 : (1 : ℝ) / (k : ℝ) + 2 / (k : ℝ) = 3 / (k : ℝ) := by ring
            linarith [hU_cut, hsmall_tax, h12]
          have hid : 1 - (∑ B ∈ C, interWeight w B Bᶜ / (2 * totalWeight w)) -
              (∑ B ∈ Bbig, (B.card : ℝ) ^ 2 / (n : ℝ) ^ 2) =
              1 - (interWeight w U Uᶜ / (2 * totalWeight w) +
                  ∑ B ∈ C, interWeight w B Bᶜ / (2 * totalWeight w)) -
                ((U.card : ℝ) ^ 2 / (n : ℝ) ^ 2 +
                  ∑ B ∈ C, (B.card : ℝ) ^ 2 / (n : ℝ) ^ 2) +
              (interWeight w U Uᶜ / (2 * totalWeight w) + (U.card : ℝ) ^ 2 / (n : ℝ) ^ 2 +
                ∑ B ∈ C \ Bbig, (B.card : ℝ) ^ 2 / (n : ℝ) ^ 2) := by
            rw [hC_tax_split]; ring
          change 1 - (∑ B ∈ C, interWeight w B Bᶜ / (2 * totalWeight w)) -
              (∑ B ∈ Bbig, (B.card : ℝ) ^ 2 / (n : ℝ) ^ 2) ≤
            1 - (interWeight w U Uᶜ / (2 * totalWeight w) +
                ∑ x ∈ C, interWeight w x xᶜ / (2 * totalWeight w)) -
              ((U.card : ℝ) ^ 2 / (n : ℝ) ^ 2 + ∑ x ∈ C, (x.card : ℝ) ^ 2 / (n : ℝ) ^ 2) +
              3 / (k : ℝ)
          exact hid ▸ add_le_add_right hadd_3k _
        · have hU0 : U = ∅ := Finset.not_nonempty_iff_eq_empty.mp hUne
          have hP_U_parts : P_U.parts = C :=
            parts_coarsenWithRemainderPartition_of_empty hn hL_eq hne_L hdisj_L hUne
          have hU_sq0 : (U.card : ℝ) ^ 2 / (n : ℝ) ^ 2 = 0 := by simp [hU0]
          rw [hP_U_parts]
          have hsmall_C : ∑ B ∈ C \ Bbig, (B.card : ℝ) ^ 2 / (n : ℝ) ^ 2 ≤ 3 / (k : ℝ) := by
            have h23 : 2 / (k : ℝ) ≤ 3 / (k : ℝ) :=
              div_le_div_of_nonneg_right (by norm_num) hk_pos.le
            linarith [hsmall_tax, hU_sq0, h23]
          have hid : 1 - (∑ B ∈ C, interWeight w B Bᶜ / (2 * totalWeight w)) -
              (∑ B ∈ Bbig, (B.card : ℝ) ^ 2 / (n : ℝ) ^ 2) =
              1 - (∑ B ∈ C, interWeight w B Bᶜ / (2 * totalWeight w)) -
                (∑ B ∈ C, (B.card : ℝ) ^ 2 / (n : ℝ) ^ 2) +
                ∑ B ∈ C \ Bbig, (B.card : ℝ) ^ 2 / (n : ℝ) ^ 2 := by
            rw [hC_tax_split]; ring
          change 1 - (∑ B ∈ C, interWeight w B Bᶜ / (2 * totalWeight w)) -
              (∑ B ∈ Bbig, (B.card : ℝ) ^ 2 / (n : ℝ) ^ 2) ≤
            1 - (∑ x ∈ C, interWeight w x xᶜ / (2 * totalWeight w)) -
              (∑ x ∈ C, (x.card : ℝ) ^ 2 / (n : ℝ) ^ 2) + 3 / (k : ℝ)
          exact hid ▸ add_le_add_right hsmall_C _
      have hcut_w_le1 : ∑ B ∈ C, interWeight w B Bᶜ / (2 * totalWeight w) ≤ 1 := by
        have h1 : (∑ B ∈ C, interWeight w B Bᶜ) ≤ 2 * totalWeight w := by
          calc
            ∑ B ∈ C, interWeight w B Bᶜ
                ≤ ∑ B ∈ C, ∑ u ∈ B, weightedDegree w u := by
                  refine Finset.sum_le_sum fun B _ ↦ ?_
                  rw [← interWeight_univ_right]
                  exact interWeight_mono hreg.1.nonneg Finset.Subset.rfl (Finset.subset_univ _)
            _ = ∑ u ∈ C.biUnion id, weightedDegree w u := by
                  rw [Finset.sum_biUnion hcov.1]; rfl
            _ ≤ ∑ u : V, weightedDegree w u :=
                  Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun u _ _ ↦ by
                    rw [weightedDegree_eq_sum]
                    exact Finset.sum_nonneg fun v _ ↦ hreg.1.nonneg u v
            _ = 2 * totalWeight w := (two_mul_totalWeight w).symm
        rw [← Finset.sum_div, div_le_one (by linarith [mul_pos hd hn_pos])]
        exact h1
      have htax_Bbig_le1 : ∑ B ∈ Bbig, (B.card : ℝ) ^ 2 / (n : ℝ) ^ 2 ≤ 1 := by
        rw [← Finset.sum_div, div_le_one (pow_pos hn_pos 2)]
        have hsum_le_n : ∑ B ∈ Bbig, (B.card : ℝ) ≤ n := by
          have h1 : ∑ B ∈ Bbig, B.card ≤ ∑ B ∈ P.parts, B.card :=
            Finset.sum_le_sum_of_subset hbig_sub_P
          have hc : ∑ B ∈ P.parts, B.card = n := by simpa [hcard] using P.sum_card_parts
          exact_mod_cast hc ▸ h1
        refine (Finset.sum_sq_le_sq_sum_of_nonneg fun _ _ ↦ Nat.cast_nonneg _).trans ?_
        exact pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _) hsum_le_n 2
      have hrel := rel_err_mul_lower hδ0 hδ1 hcut_w_le1 htax_Bbig_le1
      rw [graphPartitionModularity_def, graphEdgeContribution_eq_one_sub G hG_edges_pos]
      linarith [hcut_G_ratio, htax_G_ge, hPU_mod, hPU_expand, hrel]
  · have hk2 : k = 2 := by omega
    subst hk2
    have hG1 : graphModularity G ≤ 1 := graphModularity_le_one G
    have hw0 : 0 ≤ modularity w := modularity_nonneg w
    have h32 : (1 : ℝ) ≤ 3 / (2 : ℝ) := by norm_num
    linarith

end RelativeStability

end Papers.arxiv_2609_07896
