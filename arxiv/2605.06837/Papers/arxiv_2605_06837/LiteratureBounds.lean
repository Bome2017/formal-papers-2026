module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jozef Kratica, Mirjana Čangalović, Vera
   Kovačević-Vujčić, "The strong and doubly metric dimensions of Johnson and Kneser graphs",
   arXiv:2605.06837 (v1), https://arxiv.org/abs/2605.06837v1. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2605_06837.Basic
public import Papers.arxiv_2605_06837.JohnsonKneserPrelim

import Mathlib.Algebra.Order.Floor.Semifield

/-!
# Metric, Equidistant, Edge-Metric, and Mixed-Metric Literature Bounds on Johnson and Kneser Graphs

This module formalizes the remaining Subsection 1.2 theorems of Kratica, Čangalović, and
Kovačević-Vujčić (*The strong and doubly metric dimensions of Johnson and Kneser graphs*,
`arXiv:2605.06837v1`), proved unconditionally under standard Lean axioms on canonical
`SimpleGraph.johnsonGraph` and `SimpleGraph.kneserGraph` carriers (both on `Fin n` and on general
`[Fintype V]` vertex types):

1. **Complement identity at `k = 2`**:
   `(SimpleGraph.johnsonGraph V 2)ᶜ = SimpleGraph.kneserGraph V 2`.
2. **Metric dimension upper bound for `J_{n,k}` (`k ≥ 3`, `2 * k ≤ n`)**: constructive
   block-minus-one and remainder resolving set proving
   `(SimpleGraph.johnsonGraph V k).metricDim ≤ ⌊(k * (Fintype.card V + 1) : ℚ) / (k + 1)⌋₊`.
3. **Exact equidistant dimension of `J_{n,2}` and `K_{n,2}` (`n ≥ 6`)**:
   `equidistantDim (SimpleGraph.johnsonGraph V 2) = 3` and
   `equidistantDim (SimpleGraph.kneserGraph V 2) = 3`.
4. **Exact equidistant dimension of `J_{2k,k}` for odd `k ≥ 3`**: antipodal-complement lower bound
   and star-filter construction proving
   `2 * equidistantDim (SimpleGraph.johnsonGraph V k) = (2 * k).choose k` and
   `equidistantDim (SimpleGraph.johnsonGraph V k) = (2 * k).choose k / 2`.
5. **Equidistant dimension upper bound for `J_{n,3}` (`n ≥ 9`)**:
   `equidistantDim (SimpleGraph.johnsonGraph V 3) ≤ Fintype.card V - 2`.
6. **Exact edge and mixed metric dimensions of `J_{n,2}` (`n ≥ 5`)**: pairwise-disjoint complement
   lower bound for `edgeMetricDim` and maximum-matching complement upper bound for `mixedMetricDim`,
   yielding `(SimpleGraph.johnsonGraph V 2).edgeMetricDim =
   (SimpleGraph.johnsonGraph V 2).mixedMetricDim = (Fintype.card V).choose 2 - Fintype.card V / 2`.

## Main declarations

* `Papers.arxiv_2605_06837.compl_johnsonGraph_two_eq_kneserGraph_two`,
  `Papers.arxiv_2605_06837.compl_johnsonGraph_two_eq_kneserGraph_two_fin`.
* `Papers.arxiv_2605_06837.metricDim_johnsonGraph_le_floor_fin`,
  `Papers.arxiv_2605_06837.metricDim_johnsonGraph_le_floor`.
* `Papers.arxiv_2605_06837.equidistantDim_johnsonGraph_two_fin`,
  `Papers.arxiv_2605_06837.equidistantDim_kneserGraph_two_fin`,
  `Papers.arxiv_2605_06837.equidistantDim_johnsonGraph_two`,
  `Papers.arxiv_2605_06837.equidistantDim_kneserGraph_two`.
* `Papers.arxiv_2605_06837.two_mul_equidistantDim_johnsonGraph_two_mul_fin`,
  `Papers.arxiv_2605_06837.equidistantDim_johnsonGraph_two_mul_fin`,
  `Papers.arxiv_2605_06837.two_mul_equidistantDim_johnsonGraph_two_mul`,
  `Papers.arxiv_2605_06837.equidistantDim_johnsonGraph_two_mul`.
* `Papers.arxiv_2605_06837.equidistantDim_johnsonGraph_three_le_fin`,
  `Papers.arxiv_2605_06837.equidistantDim_johnsonGraph_three_le`.
* `Papers.arxiv_2605_06837.edgeMetricDim_johnsonGraph_two_fin`,
  `Papers.arxiv_2605_06837.mixedMetricDim_johnsonGraph_two_fin`,
  `Papers.arxiv_2605_06837.edgeMetricDim_johnsonGraph_two`,
  `Papers.arxiv_2605_06837.mixedMetricDim_johnsonGraph_two`,
  `Papers.arxiv_2605_06837.edgeMetricDim_and_mixedMetricDim_johnsonGraph_two`.

## Source correspondence

* `paper.tex` (`arXiv:2605.06837v1`), Subsection 1.2:
  * Complement identity for $k = 2$ (`paper.tex` line 306):
    `compl_johnsonGraph_two_eq_kneserGraph_two`, `compl_johnsonGraph_two_eq_kneserGraph_two_fin`.
  * Theorem `\ref{mjk1}` (`paper.tex` line 357 — Bailey et al. 2013):
    `metricDim_johnsonGraph_le_floor_fin`, `metricDim_johnsonGraph_le_floor`.
  * Proposition on $\mathrm{eqdim}(J_{n,2}) = \mathrm{eqdim}(K_{n,2}) = 3$ (`paper.tex` line 365 —
    Kratica et al. 2024): `equidistantDim_johnsonGraph_two_fin`,
    `equidistantDim_kneserGraph_two_fin`, `equidistantDim_johnsonGraph_two`,
    `equidistantDim_kneserGraph_two`.
  * Proposition on $\mathrm{eqdim}(J_{2k,k}) = \frac{1}{2}\binom{2k}{k}$ for odd $k \ge 3$
    (`paper.tex` line 367 — Kratica et al. 2024):
    `two_mul_equidistantDim_johnsonGraph_two_mul_fin`,
    `equidistantDim_johnsonGraph_two_mul_fin`,
    `two_mul_equidistantDim_johnsonGraph_two_mul`,
    `equidistantDim_johnsonGraph_two_mul`.
  * Proposition on $\mathrm{eqdim}(J_{n,3}) \le n - 2$ for $n \ge 9$ (`paper.tex` line 370 —
    Kratica et al. 2024): `equidistantDim_johnsonGraph_three_le_fin`,
    `equidistantDim_johnsonGraph_three_le`.
  * Theorem `\ref{edj}` (`paper.tex` line 376 — Kratica et al. 2024):
    `edgeMetricDim_johnsonGraph_two_fin`, `mixedMetricDim_johnsonGraph_two_fin`,
    `edgeMetricDim_johnsonGraph_two`, `mixedMetricDim_johnsonGraph_two`,
    `edgeMetricDim_and_mixedMetricDim_johnsonGraph_two`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2605_06837

open Finset

/-! ### 1. Complement Identity for `J_{n,2}` and `K_{n,2}` -/

section ComplementTwo

/-- The complement of the Johnson graph `SimpleGraph.johnsonGraph V 2` on `2`-subsets of `V` is the
Kneser graph `SimpleGraph.kneserGraph V 2`. -/
theorem compl_johnsonGraph_two_eq_kneserGraph_two {V : Type*} [DecidableEq V] :
    (SimpleGraph.johnsonGraph V 2)ᶜ = SimpleGraph.kneserGraph V 2 :=
  SimpleGraph.compl_johnsonGraph_two V

/-- Specialization of the `k = 2` Johnson--Kneser complement identity to `Fin n`. -/
theorem compl_johnsonGraph_two_eq_kneserGraph_two_fin (n : ℕ) :
    (SimpleGraph.johnsonGraph (Fin n) 2)ᶜ = SimpleGraph.kneserGraph (Fin n) 2 :=
  SimpleGraph.compl_johnsonGraph_two (Fin n)

end ComplementTwo

/-! ### 2. Metric Dimension Upper Bound for `J_{n,k}` (`k ≥ 3`, `2 * k ≤ n`) -/

section MetricDimJohnsonUpperBound

private lemma card_inter_erase_add_ite {α : Type*} [DecidableEq α] (U B : Finset α) {x : α}
    (hx : x ∈ B) :
    (U ∩ B.erase x).card + (if x ∈ U then 1 else 0) = (U ∩ B).card := by
  have heq : U ∩ B.erase x = (U ∩ B).erase x := by
    ext z
    simp only [Finset.mem_inter, Finset.mem_erase]
    tauto
  rw [heq]
  split_ifs with hxU
  · exact Finset.card_erase_add_one (Finset.mem_inter.mpr ⟨hxU, hx⟩)
  · rw [add_zero, Finset.erase_eq_of_notMem (fun h ↦ hxU (Finset.mem_inter.mp h).1)]

private lemma card_inter_insert_eq {α : Type*} [DecidableEq α] (U P : Finset α) {x : α}
    (hx : x ∉ P) :
    (U ∩ insert x P).card = (U ∩ P).card + (if x ∈ U then 1 else 0) := by
  split_ifs with hxU
  · have heq : U ∩ insert x P = insert x (U ∩ P) := by
      ext z
      simp only [Finset.mem_inter, Finset.mem_insert]
      exact ⟨fun ⟨hzU, h⟩ ↦ h.elim Or.inl (fun hzP ↦ Or.inr ⟨hzU, hzP⟩),
        fun h ↦ h.elim (fun hEq ↦ ⟨hEq.symm ▸ hxU, Or.inl hEq⟩)
          (fun ⟨hzU, hzP⟩ ↦ ⟨hzU, Or.inr hzP⟩)⟩
    rw [heq, Finset.card_insert_of_notMem (fun h ↦ hx (Finset.mem_inter.mp h).2)]
  · have heq : U ∩ insert x P = U ∩ P := by
      ext z
      simp only [Finset.mem_inter, Finset.mem_insert]
      exact ⟨fun ⟨hzU, h⟩ ↦ ⟨hzU, h.resolve_left (fun hEq ↦ hxU (hEq ▸ hzU))⟩,
        fun ⟨hzU, hzP⟩ ↦ ⟨hzU, Or.inr hzP⟩⟩
    rw [heq, add_zero]

private lemma floor_mul_succ_div_succ {n k : ℕ} :
    ⌊(k * (n + 1) : ℚ) / (k + 1)⌋₊ = (n / (k + 1)) * k + n % (k + 1) := by
  have hfl : ⌊(k * (n + 1) : ℚ) / (k + 1)⌋₊ = k * (n + 1) / (k + 1) := by
    have h := Nat.floor_div_eq_div (K := ℚ) (k * (n + 1)) (k + 1)
    simpa [Nat.cast_mul, Nat.cast_add] using h
  rw [hfl]
  set q := n / (k + 1)
  set r := n % (k + 1)
  have hdiv : (k + 1) * q + r = n := Nat.div_add_mod n (k + 1)
  have hr : r < k + 1 := Nat.mod_lt n (by omega)
  have hdecomp : k * (n + 1) = (k - r) + (q * k + r) * (k + 1) := by
    have hkr : r * (k + 1) + (k - r) = k * (r + 1) := by
      have h1 : r * (k + 1) = k * r + r := by ring
      have h2 : k * (r + 1) = k * r + k := by ring
      omega
    calc k * (n + 1)
        = k * ((k + 1) * q + (r + 1)) := by congr 1; omega
      _ = k * ((k + 1) * q) + k * (r + 1) := Nat.mul_add _ _ _
      _ = (q * k) * (k + 1) + (r * (k + 1) + (k - r)) := by
          rw [← hkr]; congr 1; ring
      _ = (k - r) + (q * k + r) * (k + 1) := by ring
  rw [hdecomp, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt (by omega), zero_add]

private lemma block_not_lt_of_erase_eq {α : Type*} [DecidableEq α] {k : ℕ} (hk : 3 ≤ k)
    {X Y : Finset α} (emb : Fin (k + 1) ↪ α)
    (heq : ∀ t : Fin k,
      (X ∩ (Finset.univ.map emb).erase (emb ⟨t.1 + 1, by omega⟩)).card =
        (Y ∩ (Finset.univ.map emb).erase (emb ⟨t.1 + 1, by omega⟩)).card) :
    ¬ (Y ∩ Finset.univ.map emb).card < (X ∩ Finset.univ.map emb).card := by
  set B := Finset.univ.map emb
  intro hlt
  have ht : ∀ t : Fin k, emb ⟨t.1 + 1, by omega⟩ ∈ X ∧ emb ⟨t.1 + 1, by omega⟩ ∉ Y := by
    intro t
    have hX := card_inter_erase_add_ite X B (x := emb ⟨t.1 + 1, by omega⟩) (by simp [B])
    have hY := card_inter_erase_add_ite Y B (x := emb ⟨t.1 + 1, by omega⟩) (by simp [B])
    have heqt := heq t
    split_ifs at hX hY with hxX hxY
    · omega
    · exact ⟨hxX, hxY⟩
    · omega
    · omega
  let tailEmb : Fin k ↪ α :=
    ⟨fun t ↦ emb ⟨t.1 + 1, by omega⟩, fun t₁ t₂ h ↦ by
      have h' := emb.injective h
      ext; simpa [Fin.ext_iff] using h'⟩
  have hsubX : Finset.univ.map tailEmb ⊆ X ∩ B := by
    intro z hz
    obtain ⟨t, -, rfl⟩ := Finset.mem_map.mp hz
    exact Finset.mem_inter.mpr ⟨(ht t).1, Finset.mem_map.mpr ⟨⟨t.1 + 1, by omega⟩,
      Finset.mem_univ _, rfl⟩⟩
  have hk_le_X : k ≤ (X ∩ B).card := by
    have h := Finset.card_le_card hsubX
    simpa using h
  have hsubY : Y ∩ B ⊆ {emb ⟨0, by omega⟩} := by
    intro z hz
    obtain ⟨hzY, hzB⟩ := Finset.mem_inter.mp hz
    obtain ⟨i, -, rfl⟩ := Finset.mem_map.mp hzB
    rcases Nat.eq_zero_or_pos i.1 with hi0 | hipos
    · have hi : i = ⟨0, by omega⟩ := Fin.ext hi0
      simp [hi]
    · exfalso
      let t : Fin k := ⟨i.1 - 1, by omega⟩
      have hi : i = ⟨t.1 + 1, by omega⟩ := by ext; dsimp [t]; omega
      exact (ht t).2 (hi ▸ hzY)
  have hY_le_one : (Y ∩ B).card ≤ 1 :=
    (Finset.card_le_card hsubY).trans (by simp)
  let t0 : Fin k := ⟨0, by omega⟩
  have hX0 := card_inter_erase_add_ite X B (x := emb ⟨t0.1 + 1, by omega⟩) (by simp [B])
  have hY0 := card_inter_erase_add_ite Y B (x := emb ⟨t0.1 + 1, by omega⟩) (by simp [B])
  have heq0 := heq t0
  have h0X : emb ⟨t0.1 + 1, by omega⟩ ∈ X := (ht t0).1
  have h0Y : emb ⟨t0.1 + 1, by omega⟩ ∉ Y := (ht t0).2
  simp only [h0X, h0Y, ↓reduceIte, add_zero] at hX0 hY0
  omega

/-- For `3 ≤ k` and `2 * k ≤ n`, the metric dimension of `SimpleGraph.johnsonGraph (Fin n) k` is at
most `⌊k(n + 1) / (k + 1)⌋₊`. -/
theorem metricDim_johnsonGraph_le_floor_fin {n k : ℕ} (hk : 3 ≤ k) (hn : 2 * k ≤ n) :
    (SimpleGraph.johnsonGraph (Fin n) k).metricDim ≤ ⌊(k * (n + 1) : ℚ) / (k + 1)⌋₊ := by
  rw [floor_mul_succ_div_succ]
  set q := n / (k + 1)
  set r := n % (k + 1)
  have hdiv : (k + 1) * q + r = n := Nat.div_add_mod n (k + 1)
  have hr_lt : r < k + 1 := Nat.mod_lt n (by omega)
  have hq_pos : 1 ≤ q := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
  let blockEmb (j : Fin q) : Fin (k + 1) ↪ Fin n :=
    ⟨fun i ↦ ⟨j.1 * (k + 1) + i.1, by
      have hj := j.isLt
      have hi := i.isLt
      have hmul : (j.1 + 1) * (k + 1) ≤ (k + 1) * q := by
        rw [Nat.mul_comm (k + 1) q]
        exact Nat.mul_le_mul_right (k + 1) hj
      rw [Nat.add_one_mul] at hmul
      omega⟩,
     fun i₁ i₂ h ↦ by
       have h' := Fin.ext_iff.mp h
       ext; dsimp only at h'; omega⟩
  let blockVert (p : Fin q × Fin k) : {s : Finset (Fin n) // s.card = k} :=
    ⟨(Finset.univ.map (blockEmb p.1)).erase (blockEmb p.1 ⟨p.2.1 + 1, by omega⟩), by
      rw [Finset.card_erase_of_mem (by simp), Finset.card_map, Finset.card_univ, Fintype.card_fin]
      omega⟩
  let prefEmb : Fin (k - 1) ↪ Fin n :=
    ⟨fun i ↦ ⟨i.1, by have := i.isLt; omega⟩,
     fun i₁ i₂ h ↦ Fin.ext (by simpa [Fin.ext_iff] using h)⟩
  let prefixSet : Finset (Fin n) := Finset.univ.map prefEmb
  let remElem (l : Fin r) : Fin n :=
    ⟨(k + 1) * q + l.1, by have := l.isLt; omega⟩
  have hrem_not_pref : ∀ l : Fin r, remElem l ∉ prefixSet := by
    intro l hmem
    obtain ⟨i, -, hEq⟩ := Finset.mem_map.mp hmem
    have hval : i.1 = (k + 1) * q + l.1 := congrArg Fin.val hEq
    have hi := i.isLt
    have hkq : k + 1 ≤ (k + 1) * q := Nat.le_mul_of_pos_right _ hq_pos
    omega
  let remVert (l : Fin r) : {s : Finset (Fin n) // s.card = k} :=
    ⟨insert (remElem l) prefixSet, by
      rw [Finset.card_insert_of_notMem (hrem_not_pref l), Finset.card_map, Finset.card_univ,
        Fintype.card_fin]
      omega⟩
  let S₁ : Finset {s : Finset (Fin n) // s.card = k} := Finset.univ.image blockVert
  let S₂ : Finset {s : Finset (Fin n) // s.card = k} := Finset.univ.image remVert
  let S : Finset {s : Finset (Fin n) // s.card = k} := S₁ ∪ S₂
  have hcard : S.card ≤ q * k + r := by
    calc S.card
        ≤ S₁.card + S₂.card := Finset.card_union_le _ _
      _ ≤ (Finset.univ : Finset (Fin q × Fin k)).card + (Finset.univ : Finset (Fin r)).card :=
          Nat.add_le_add Finset.card_image_le Finset.card_image_le
      _ = q * k + r := by simp
  have hconn := SimpleGraph.connected_johnsonGraph (V := Fin n) (r := k) (by simpa using by omega)
  have hgen : (SimpleGraph.johnsonGraph (Fin n) k).IsMetricGenerator (S : Set _) := by
    rw [hconn.isMetricGenerator_iff_dist]
    intro X Y hXY
    by_contra hnot
    push Not at hnot
    have hinter_eq : ∀ W ∈ S, (X.1 ∩ W.1).card = (Y.1 ∩ W.1).card := by
      intro W hW
      have hd := hnot W hW
      rw [SimpleGraph.dist_johnsonGraph, SimpleGraph.dist_johnsonGraph,
        Finset.inter_comm W.1 X.1, Finset.inter_comm W.1 Y.1] at hd
      have hXle : (X.1 ∩ W.1).card ≤ k :=
        (Finset.card_le_card Finset.inter_subset_left).trans_eq X.2
      have hYle : (Y.1 ∩ W.1).card ≤ k :=
        (Finset.card_le_card Finset.inter_subset_left).trans_eq Y.2
      omega
    have hblock_mem : ∀ (j : Fin q) (i : Fin (k + 1)),
        blockEmb j i ∈ X.1 ↔ blockEmb j i ∈ Y.1 := by
      intro j
      set B := Finset.univ.map (blockEmb j)
      have heq_t : ∀ t : Fin k,
          (X.1 ∩ B.erase (blockEmb j ⟨t.1 + 1, by omega⟩)).card =
            (Y.1 ∩ B.erase (blockEmb j ⟨t.1 + 1, by omega⟩)).card := fun t ↦
        hinter_eq (blockVert (j, t))
          (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ _)))
      have hcard_B : (X.1 ∩ B).card = (Y.1 ∩ B).card := by
        have h1 : ¬ (Y.1 ∩ B).card < (X.1 ∩ B).card :=
          block_not_lt_of_erase_eq hk (blockEmb j) heq_t
        have h2 : ¬ (X.1 ∩ B).card < (Y.1 ∩ B).card :=
          block_not_lt_of_erase_eq hk (blockEmb j) (fun t ↦ (heq_t t).symm)
        exact le_antisymm (not_lt.mp h1) (not_lt.mp h2)
      have ht_iff : ∀ t : Fin k,
          blockEmb j ⟨t.1 + 1, by omega⟩ ∈ X.1 ↔ blockEmb j ⟨t.1 + 1, by omega⟩ ∈ Y.1 := by
        intro t
        have hX := card_inter_erase_add_ite X.1 B
          (x := blockEmb j ⟨t.1 + 1, by omega⟩) (by simp [B])
        have hY := card_inter_erase_add_ite Y.1 B
          (x := blockEmb j ⟨t.1 + 1, by omega⟩) (by simp [B])
        have heqt := heq_t t
        split_ifs at hX hY <;> simp_all
      intro i
      rcases Nat.eq_zero_or_pos i.1 with hi0 | hipos
      · have hi : i = ⟨0, by omega⟩ := Fin.ext hi0
        rw [hi]
        let b0 := blockEmb j ⟨0, by omega⟩
        have herase_eq : X.1 ∩ B.erase b0 = Y.1 ∩ B.erase b0 := by
          ext z
          simp only [Finset.mem_inter, Finset.mem_erase]
          refine and_congr_left fun hzb ↦ ?_
          obtain ⟨m, -, rfl⟩ := Finset.mem_map.mp hzb.2
          have hm_pos : 0 < m.1 := by
            by_contra hm0
            exact hzb.1 (congrArg (blockEmb j) (Fin.ext (by omega)))
          let t : Fin k := ⟨m.1 - 1, by omega⟩
          have hm : m = ⟨t.1 + 1, by omega⟩ := by ext; dsimp [t]; omega
          rw [hm]
          exact ht_iff t
        have hX0 := card_inter_erase_add_ite X.1 B (x := b0) (by simp [B, b0])
        have hY0 := card_inter_erase_add_ite Y.1 B (x := b0) (by simp [B, b0])
        rw [herase_eq] at hX0
        change b0 ∈ X.1 ↔ b0 ∈ Y.1
        split_ifs at hX0 hY0 <;> simp_all
      · let t : Fin k := ⟨i.1 - 1, by omega⟩
        have hi : i = ⟨t.1 + 1, by omega⟩ := by ext; dsimp [t]; omega
        rw [hi]
        exact ht_iff t
    have hlt_iff : ∀ x : Fin n, x.1 < (k + 1) * q → (x ∈ X.1 ↔ x ∈ Y.1) := by
      intro x hx
      let j : Fin q := ⟨x.1 / (k + 1), (Nat.div_lt_iff_lt_mul (by omega)).mpr
        (by rw [Nat.mul_comm]; exact hx)⟩
      let i : Fin (k + 1) := ⟨x.1 % (k + 1), Nat.mod_lt _ (by omega)⟩
      have hx_eq : blockEmb j i = x := by
        apply Fin.ext
        change j.1 * (k + 1) + i.1 = x.1
        dsimp only [j, i]
        rw [Nat.mul_comm _ (k + 1)]
        exact Nat.div_add_mod x.1 (k + 1)
      simpa [hx_eq] using hblock_mem j i
    have hpref_eq : X.1 ∩ prefixSet = Y.1 ∩ prefixSet := by
      ext z
      simp only [Finset.mem_inter]
      refine and_congr_left fun hzP ↦ hlt_iff z ?_
      obtain ⟨i, -, rfl⟩ := Finset.mem_map.mp hzP
      have hi := i.isLt
      have hkq : k + 1 ≤ (k + 1) * q := Nat.le_mul_of_pos_right _ hq_pos
      change i.1 < (k + 1) * q
      omega
    have hall : ∀ x : Fin n, x ∈ X.1 ↔ x ∈ Y.1 := by
      intro x
      by_cases hx : x.1 < (k + 1) * q
      · exact hlt_iff x hx
      · let l : Fin r := ⟨x.1 - (k + 1) * q, by omega⟩
        have hxl : remElem l = x := by ext; dsimp only [remElem, l]; omega
        have heq_l := hinter_eq (remVert l)
          (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ _)))
        dsimp only [remVert] at heq_l
        rw [card_inter_insert_eq X.1 prefixSet (hrem_not_pref l),
          card_inter_insert_eq Y.1 prefixSet (hrem_not_pref l), hpref_eq] at heq_l
        rw [← hxl]
        split_ifs at heq_l <;> simp_all
    exact hXY (Subtype.ext (Finset.ext hall))
  exact (SimpleGraph.metricDim_le_of_isMetricGenerator hgen).trans hcard

/-- For `3 ≤ k` and `2 * k ≤ Fintype.card V`, the metric dimension of `SimpleGraph.johnsonGraph V k`
is at most `⌊k(|V| + 1) / (k + 1)⌋₊`. -/
theorem metricDim_johnsonGraph_le_floor {V : Type*} [Fintype V] [DecidableEq V] {k : ℕ}
    (hk : 3 ≤ k) (hn : 2 * k ≤ Fintype.card V) :
    (SimpleGraph.johnsonGraph V k).metricDim ≤ ⌊(k * (Fintype.card V + 1) : ℚ) / (k + 1)⌋₊ := by
  rw [(SimpleGraph.johnsonGraphIso (Fintype.equivFin V) k).metricDim_eq]
  exact metricDim_johnsonGraph_le_floor_fin hk hn

end MetricDimJohnsonUpperBound

/-! ### 3. Exact Equidistant Dimension of `J_{n,2}` and `K_{n,2}` (`n ≥ 6`) -/

section EquidistantDimTwo

private lemma eq_pair_of_mem_of_mem {α : Type*} [DecidableEq α] {s : Finset α} (hs : s.card = 2)
    {x y : α} (hxy : x ≠ y) (hx : x ∈ s) (hy : y ∈ s) : s = {x, y} :=
  (Finset.eq_of_subset_of_card_le
    (Finset.insert_subset hx (Finset.singleton_subset_iff.mpr hy))
    (by rw [hs, Finset.card_pair hxy])).symm

private lemma card_inter_pair {α : Type*} [DecidableEq α] (s : Finset α) {x y : α} (hxy : x ≠ y) :
    (s ∩ ({x, y} : Finset α)).card =
      (if x ∈ s then 1 else 0) + (if y ∈ s then 1 else 0) := by
  by_cases hx : x ∈ s <;> by_cases hy : y ∈ s
  · have heq : s ∩ ({x, y} : Finset α) = {x, y} := by
      ext z; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
      exact ⟨fun h ↦ h.2, fun h ↦ ⟨by rcases h with rfl | rfl <;> assumption, h⟩⟩
    rw [heq, Finset.card_pair hxy]; simp [hx, hy]
  · have heq : s ∩ ({x, y} : Finset α) = {x} := by
      ext z; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
      exact ⟨fun ⟨hzs, h⟩ ↦ h.elim id fun h' ↦ (hy (h' ▸ hzs)).elim, fun h ↦ ⟨h ▸ hx, Or.inl h⟩⟩
    rw [heq, Finset.card_singleton]; simp [hx, hy]
  · have heq : s ∩ ({x, y} : Finset α) = {y} := by
      ext z; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
      exact ⟨fun ⟨hzs, h⟩ ↦ h.elim (fun h' ↦ (hx (h' ▸ hzs)).elim) id,
        fun h ↦ ⟨h ▸ hy, Or.inr h⟩⟩
    rw [heq, Finset.card_singleton]; simp [hx, hy]
  · have heq : s ∩ ({x, y} : Finset α) = ∅ := by
      ext z; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton,
        Finset.notMem_empty, iff_false, not_and]
      rintro hzs (rfl | rfl) <;> contradiction
    rw [heq, Finset.card_empty]; simp [hx, hy]

private lemma card_inter_eq_one_of_ne_of_not_disjoint {α : Type*} [DecidableEq α]
    {A B : {s : Finset α // s.card = 2}} (hne : A ≠ B) (hndisj : ¬ Disjoint A.1 B.1) :
    (A.1 ∩ B.1).card = 1 := by
  have hpos : 0 < (A.1 ∩ B.1).card :=
    Finset.card_pos.mpr (Finset.not_disjoint_iff_nonempty_inter.mp hndisj)
  have hle : (A.1 ∩ B.1).card ≤ 2 :=
    (Finset.card_le_card Finset.inter_subset_left).trans_eq A.2
  by_contra hne1
  have heq2 : (A.1 ∩ B.1).card = 2 := by omega
  have hA := Finset.eq_of_subset_of_card_le (s := A.1 ∩ B.1) (t := A.1)
    Finset.inter_subset_left (by rw [heq2, A.2])
  have hB := Finset.eq_of_subset_of_card_le (s := A.1 ∩ B.1) (t := B.1)
    Finset.inter_subset_right (by rw [heq2, B.2])
  exact hne (Subtype.ext (hA.symm.trans hB))

private lemma decomp_inter_eq_one {α : Type*} [DecidableEq α] {A B : {s : Finset α // s.card = 2}}
    (h : (A.1 ∩ B.1).card = 1) :
    ∃ a b c : α, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ A.1 = {a, b} ∧ B.1 = {a, c} := by
  obtain ⟨a, ha⟩ := Finset.card_eq_one.mp h
  have ha_mem : a ∈ A.1 ∩ B.1 := ha ▸ Finset.mem_singleton_self a
  have haA : a ∈ A.1 := (Finset.mem_inter.mp ha_mem).1
  have haB : a ∈ B.1 := (Finset.mem_inter.mp ha_mem).2
  obtain ⟨b, hb⟩ := Finset.card_eq_one.mp
    (by rw [Finset.card_erase_of_mem haA, A.2] : (A.1.erase a).card = 1)
  obtain ⟨c, hc⟩ := Finset.card_eq_one.mp
    (by rw [Finset.card_erase_of_mem haB, B.2] : (B.1.erase a).card = 1)
  have hb_mem : b ∈ A.1.erase a := hb ▸ Finset.mem_singleton_self b
  have hc_mem : c ∈ B.1.erase a := hc ▸ Finset.mem_singleton_self c
  have hab : a ≠ b := (Finset.mem_erase.mp hb_mem).1.symm
  have hac : a ≠ c := (Finset.mem_erase.mp hc_mem).1.symm
  have hA : A.1 = {a, b} := eq_pair_of_mem_of_mem A.2 hab haA (Finset.mem_erase.mp hb_mem).2
  have hB : B.1 = {a, c} := eq_pair_of_mem_of_mem B.2 hac haB (Finset.mem_erase.mp hc_mem).2
  have hbc : b ≠ c := by
    intro hEq
    subst hEq
    rw [hA, hB, Finset.inter_self, Finset.card_pair hab] at h
    omega
  exact ⟨a, b, c, hab, hac, hbc, hA, hB⟩

private lemma isEquidistantSet_kneserGraph_two_iff {V : Type*} [Fintype V] [DecidableEq V]
    (hn : 5 ≤ Fintype.card V) (S : Set {s : Finset V // s.card = 2}) :
    IsEquidistantSet (SimpleGraph.kneserGraph V 2) S ↔
      IsEquidistantSet (SimpleGraph.johnsonGraph V 2) S := by
  have hconnK := connected_kneserGraph (V := V) (k := 2) (by omega) (by omega)
  have hconnJ := SimpleGraph.connected_johnsonGraph (V := V) (r := 2) (by omega)
  rw [isEquidistantSet_iff_dist hconnK, isEquidistantSet_iff_dist hconnJ]
  refine forall₂_congr fun A B ↦ imp_congr_right fun hA ↦ imp_congr_right fun hB ↦
    imp_congr_right fun _ ↦ exists_congr fun W ↦ and_congr_right fun hW ↦ ?_
  have hAW : A ≠ W := fun h ↦ hA (h ▸ hW)
  have hBW : B ≠ W := fun h ↦ hB (h ▸ hW)
  rw [dist_kneserGraph_two_add_dist_johnsonGraph_two hn hAW,
    dist_kneserGraph_two_add_dist_johnsonGraph_two hn hBW]
  have hleA : (SimpleGraph.johnsonGraph V 2).dist A W ≤ 2 := by
    rw [SimpleGraph.dist_johnsonGraph]; omega
  have hleB : (SimpleGraph.johnsonGraph V 2).dist B W ≤ 2 := by
    rw [SimpleGraph.dist_johnsonGraph]; omega
  omega

/-- For `6 ≤ n`, the equidistant dimension of `SimpleGraph.johnsonGraph (Fin n) 2` equals `3`. -/
theorem equidistantDim_johnsonGraph_two_fin {n : ℕ} (hn : 6 ≤ n) :
    equidistantDim (SimpleGraph.johnsonGraph (Fin n) 2) = 3 := by
  have hconn := SimpleGraph.connected_johnsonGraph (V := Fin n) (r := 2) (by simpa using by omega)
  let e0 : Fin n := ⟨0, by omega⟩
  let e1 : Fin n := ⟨1, by omega⟩
  let e2 : Fin n := ⟨2, by omega⟩
  have h01 : e0 ≠ e1 := fun h ↦ by simp [e0, e1] at h
  have h12 : e1 ≠ e2 := fun h ↦ by simp [e1, e2] at h
  have h02 : e0 ≠ e2 := fun h ↦ by simp [e0, e2] at h
  let W01 : {s : Finset (Fin n) // s.card = 2} := ⟨{e0, e1}, Finset.card_pair h01⟩
  let W12 : {s : Finset (Fin n) // s.card = 2} := ⟨{e1, e2}, Finset.card_pair h12⟩
  let W02 : {s : Finset (Fin n) // s.card = 2} := ⟨{e0, e2}, Finset.card_pair h02⟩
  refine le_antisymm ?_ ?_
  · let S : Finset {s : Finset (Fin n) // s.card = 2} := {W01, W12, W02}
    have hcard : S.card ≤ 3 :=
      (Finset.card_insert_le _ _).trans
        (Nat.add_le_add_right ((Finset.card_insert_le _ _).trans (by simp)) _)
    have hS : IsEquidistantSet (SimpleGraph.johnsonGraph (Fin n) 2) (S : Set _) := by
      rw [isEquidistantSet_iff_dist hconn]
      intro A B hA hB _
      have hnot_pair : ∀ {U : {s : Finset (Fin n) // s.card = 2}}, U ∉ S →
          ¬ (e0 ∈ U.1 ∧ e1 ∈ U.1) ∧ ¬ (e1 ∈ U.1 ∧ e2 ∈ U.1) ∧ ¬ (e0 ∈ U.1 ∧ e2 ∈ U.1) := by
        intro U hU
        refine ⟨fun ⟨h0, h1⟩ ↦ hU ?_, fun ⟨h1, h2⟩ ↦ hU ?_, fun ⟨h0, h2⟩ ↦ hU ?_⟩
        · have hEq : U = W01 := Subtype.ext (eq_pair_of_mem_of_mem U.2 h01 h0 h1)
          simp [S, hEq]
        · have hEq : U = W12 := Subtype.ext (eq_pair_of_mem_of_mem U.2 h12 h1 h2)
          simp [S, hEq]
        · have hEq : U = W02 := Subtype.ext (eq_pair_of_mem_of_mem U.2 h02 h0 h2)
          simp [S, hEq]
      obtain ⟨hA01, hA12, hA02⟩ := hnot_pair hA
      obtain ⟨hB01, hB12, hB02⟩ := hnot_pair hB
      have hdist_eq : ∀ {x y : Fin n} (hxy : x ≠ y),
          (if x ∈ A.1 then 1 else 0) + (if y ∈ A.1 then 1 else 0) =
            (if x ∈ B.1 then 1 else 0) + (if y ∈ B.1 then 1 else 0) →
          (SimpleGraph.johnsonGraph (Fin n) 2).dist A ⟨{x, y}, Finset.card_pair hxy⟩ =
            (SimpleGraph.johnsonGraph (Fin n) 2).dist B ⟨{x, y}, Finset.card_pair hxy⟩ := by
        intro x y hxy hsum
        rw [SimpleGraph.dist_johnsonGraph, SimpleGraph.dist_johnsonGraph]
        dsimp only
        rw [card_inter_pair A.1 hxy, card_inter_pair B.1 hxy, hsum]
      by_cases ha0 : e0 ∈ A.1 <;> by_cases ha1 : e1 ∈ A.1 <;> by_cases ha2 : e2 ∈ A.1
      · exact (hA01 ⟨ha0, ha1⟩).elim
      · exact (hA01 ⟨ha0, ha1⟩).elim
      · exact (hA02 ⟨ha0, ha2⟩).elim
      · by_cases hb0 : e0 ∈ B.1
        · exact ⟨W01, by simp [S], hdist_eq h01 (by
            have hb1 : e1 ∉ B.1 := fun h ↦ hB01 ⟨hb0, h⟩
            simp [ha0, ha1, hb0, hb1])⟩
        · by_cases hb1 : e1 ∈ B.1
          · exact ⟨W01, by simp [S], hdist_eq h01 (by simp [ha0, ha1, hb0, hb1])⟩
          · by_cases hb2 : e2 ∈ B.1
            · exact ⟨W02, by simp [S], hdist_eq h02 (by simp [ha0, ha2, hb0, hb2])⟩
            · exact ⟨W12, by simp [S], hdist_eq h12 (by simp [ha1, ha2, hb1, hb2])⟩
      · exact (hA12 ⟨ha1, ha2⟩).elim
      · by_cases hb1 : e1 ∈ B.1
        · exact ⟨W01, by simp [S], hdist_eq h01 (by
            have hb0 : e0 ∉ B.1 := fun h ↦ hB01 ⟨h, hb1⟩
            simp [ha0, ha1, hb0, hb1])⟩
        · by_cases hb0 : e0 ∈ B.1
          · exact ⟨W01, by simp [S], hdist_eq h01 (by simp [ha0, ha1, hb0, hb1])⟩
          · by_cases hb2 : e2 ∈ B.1
            · exact ⟨W12, by simp [S], hdist_eq h12 (by simp [ha1, ha2, hb1, hb2])⟩
            · exact ⟨W02, by simp [S], hdist_eq h02 (by simp [ha0, ha2, hb0, hb2])⟩
      · by_cases hb2 : e2 ∈ B.1
        · exact ⟨W02, by simp [S], hdist_eq h02 (by
            have hb0 : e0 ∉ B.1 := fun h ↦ hB02 ⟨h, hb2⟩
            simp [ha0, ha2, hb0, hb2])⟩
        · by_cases hb0 : e0 ∈ B.1
          · exact ⟨W02, by simp [S], hdist_eq h02 (by simp [ha0, ha2, hb0, hb2])⟩
          · by_cases hb1 : e1 ∈ B.1
            · exact ⟨W12, by simp [S], hdist_eq h12 (by simp [ha1, ha2, hb1, hb2])⟩
            · exact ⟨W01, by simp [S], hdist_eq h01 (by simp [ha0, ha1, hb0, hb1])⟩
      · by_cases hb0 : e0 ∈ B.1
        · exact ⟨W12, by simp [S], hdist_eq h12 (by
            have hb1 : e1 ∉ B.1 := fun h ↦ hB01 ⟨hb0, h⟩
            have hb2 : e2 ∉ B.1 := fun h ↦ hB02 ⟨hb0, h⟩
            simp [ha1, ha2, hb1, hb2])⟩
        · by_cases hb1 : e1 ∈ B.1
          · exact ⟨W02, by simp [S], hdist_eq h02 (by
              have hb2 : e2 ∉ B.1 := fun h ↦ hB12 ⟨hb1, h⟩
              simp [ha0, ha2, hb0, hb2])⟩
          · exact ⟨W01, by simp [S], hdist_eq h01 (by simp [ha0, ha1, hb0, hb1])⟩
    exact (equidistantDim_le_of_isEquidistantSet hS).trans hcard
  · refine le_equidistantDim_of_forall fun S hS ↦ ?_
    rw [isEquidistantSet_iff_dist hconn] at hS
    by_contra hlt
    rcases (show S.card = 0 ∨ S.card = 1 ∨ S.card = 2 by omega) with hc0 | hc1 | hc2
    · rw [Finset.card_eq_zero] at hc0
      subst hc0
      have hne01_02 : W01 ≠ W02 := by
        intro hEq
        have h : e1 ∈ W02.1 := by rw [← congrArg Subtype.val hEq]; simp [W01]
        simp only [W02, Finset.mem_insert, Finset.mem_singleton] at h
        exact h.elim h01.symm h12
      obtain ⟨_, hw, -⟩ := hS (by simp) (by simp) hne01_02
      simp at hw
    · obtain ⟨X, rfl⟩ := Finset.card_eq_one.mp hc1
      obtain ⟨a, b, hab, hX⟩ := Finset.card_eq_two.mp X.2
      have hrem : 1 < (Finset.univ \ X.1).card := by
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
          X.2]
        omega
      obtain ⟨c, hc, d, hd, hcd⟩ := Finset.one_lt_card.mp hrem
      have hcX : c ∉ X.1 := (Finset.mem_sdiff.mp hc).2
      have hdX : d ∉ X.1 := (Finset.mem_sdiff.mp hd).2
      have haX : a ∈ X.1 := by simp [hX]
      have hac : a ≠ c := fun h ↦ hcX (h ▸ haX)
      have had : a ≠ d := fun h ↦ hdX (h ▸ haX)
      let A : {s : Finset (Fin n) // s.card = 2} := ⟨{a, c}, Finset.card_pair hac⟩
      let B : {s : Finset (Fin n) // s.card = 2} := ⟨{c, d}, Finset.card_pair hcd⟩
      have hAX : A ≠ X := fun h ↦ hcX (by rw [← congrArg Subtype.val h]; simp [A])
      have hBX : B ≠ X := fun h ↦ hcX (by rw [← congrArg Subtype.val h]; simp [B])
      have hAB : A ≠ B := fun h ↦ by
        have hmem : a ∈ B.1 := by rw [← congrArg Subtype.val h]; simp [A]
        simp only [B, Finset.mem_insert, Finset.mem_singleton] at hmem
        exact hmem.elim hac had
      obtain ⟨W, hW, hdEq⟩ := hS (by simpa using hAX) (by simpa using hBX) hAB
      obtain rfl : W = X := Finset.mem_singleton.mp hW
      rw [SimpleGraph.dist_johnsonGraph, SimpleGraph.dist_johnsonGraph, hX] at hdEq
      dsimp only [A, B] at hdEq
      rw [card_inter_pair _ hab, card_inter_pair _ hab] at hdEq
      have hbA : b ∉ ({a, c} : Finset (Fin n)) := by
        simp [hab.symm, show b ≠ c from fun h ↦ hcX (by simp [hX, ← h])]
      have haB : a ∉ ({c, d} : Finset (Fin n)) := by simp [hac, had]
      have hbB : b ∉ ({c, d} : Finset (Fin n)) := by
        simp [show b ≠ c from fun h ↦ hcX (by simp [hX, ← h]),
          show b ≠ d from fun h ↦ hdX (by simp [hX, ← h])]
      simp [hbA, haB, hbB] at hdEq
    · obtain ⟨X, Y, hXY, rfl⟩ := Finset.card_eq_two.mp hc2
      by_cases hdisj : Disjoint X.1 Y.1
      · obtain ⟨a, b, hab, hX⟩ := Finset.card_eq_two.mp X.2
        obtain ⟨c, d, hcd, hY⟩ := Finset.card_eq_two.mp Y.2
        have hrem : 1 < (Finset.univ \ (X.1 ∪ Y.1)).card := by
          rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
            Fintype.card_fin, Finset.card_union_of_disjoint hdisj, X.2, Y.2]
          omega
        obtain ⟨e, he, f, hf, hef⟩ := Finset.one_lt_card.mp hrem
        have heU : e ∉ X.1 ∪ Y.1 := (Finset.mem_sdiff.mp he).2
        have hfU : f ∉ X.1 ∪ Y.1 := (Finset.mem_sdiff.mp hf).2
        have haX : a ∈ X.1 := by simp [hX]
        have hbX : b ∈ X.1 := by simp [hX]
        have hcY : c ∈ Y.1 := by simp [hY]
        have hdY : d ∈ Y.1 := by simp [hY]
        have hcX : c ∉ X.1 := Finset.disjoint_right.mp hdisj hcY
        have haY : a ∉ Y.1 := Finset.disjoint_left.mp hdisj haX
        have hac : a ≠ c := fun h ↦ hcX (h ▸ haX)
        let A : {s : Finset (Fin n) // s.card = 2} := ⟨{a, c}, Finset.card_pair hac⟩
        let B : {s : Finset (Fin n) // s.card = 2} := ⟨{e, f}, Finset.card_pair hef⟩
        have hA_not : A ∉ ({X, Y} : Finset _) := by
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
          exact ⟨fun h ↦ hcX (by rw [← congrArg Subtype.val h]; simp [A]),
            fun h ↦ haY (by rw [← congrArg Subtype.val h]; simp [A])⟩
        have hB_not : B ∉ ({X, Y} : Finset _) := by
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
          exact ⟨fun h ↦ heU (Finset.mem_union_left _ (by rw [← congrArg Subtype.val h]; simp [B])),
            fun h ↦ heU (Finset.mem_union_right _ (by rw [← congrArg Subtype.val h]; simp [B]))⟩
        have hAB : A ≠ B := fun h ↦ by
          have haB : a ∈ B.1 := by rw [← congrArg Subtype.val h]; simp [A]
          simp only [B, Finset.mem_insert, Finset.mem_singleton] at haB
          rcases haB with rfl | rfl
          · exact heU (Finset.mem_union_left _ haX)
          · exact hfU (Finset.mem_union_left _ haX)
        obtain ⟨W, hW, hdEq⟩ := hS hA_not hB_not hAB
        rw [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hW
        rcases hW with rfl | rfl
        · rw [SimpleGraph.dist_johnsonGraph, SimpleGraph.dist_johnsonGraph, hX] at hdEq
          dsimp only [A, B] at hdEq
          rw [card_inter_pair _ hab, card_inter_pair _ hab] at hdEq
          have hbA : b ∉ ({a, c} : Finset (Fin n)) := by
            simp [hab.symm, show b ≠ c from fun h ↦ hcX (h ▸ hbX)]
          have haB : a ∉ ({e, f} : Finset (Fin n)) := by
            simp [show a ≠ e from fun h ↦ heU (Finset.mem_union_left _ (h ▸ haX)),
              show a ≠ f from fun h ↦ hfU (Finset.mem_union_left _ (h ▸ haX))]
          have hbB : b ∉ ({e, f} : Finset (Fin n)) := by
            simp [show b ≠ e from fun h ↦ heU (Finset.mem_union_left _ (h ▸ hbX)),
              show b ≠ f from fun h ↦ hfU (Finset.mem_union_left _ (h ▸ hbX))]
          simp [hbA, haB, hbB] at hdEq
        · rw [SimpleGraph.dist_johnsonGraph, SimpleGraph.dist_johnsonGraph, hY] at hdEq
          dsimp only [A, B] at hdEq
          rw [card_inter_pair _ hcd, card_inter_pair _ hcd] at hdEq
          have hdA : d ∉ ({a, c} : Finset (Fin n)) := by
            simp [show d ≠ a from fun h ↦ haY (h ▸ hdY), hcd.symm]
          have hcB : c ∉ ({e, f} : Finset (Fin n)) := by
            simp [show c ≠ e from fun h ↦ heU (Finset.mem_union_right _ (h ▸ hcY)),
              show c ≠ f from fun h ↦ hfU (Finset.mem_union_right _ (h ▸ hcY))]
          have hdB : d ∉ ({e, f} : Finset (Fin n)) := by
            simp [show d ≠ e from fun h ↦ heU (Finset.mem_union_right _ (h ▸ hdY)),
              show d ≠ f from fun h ↦ hfU (Finset.mem_union_right _ (h ▸ hdY))]
          simp [hdA, hcB, hdB] at hdEq
      · obtain ⟨a, b, c, hab, hac, hbc, hX, hY⟩ :=
          decomp_inter_eq_one (card_inter_eq_one_of_ne_of_not_disjoint hXY hdisj)
        have hlt_univ : ({a, b, c} : Finset (Fin n)).card < (Finset.univ : Finset (Fin n)).card :=
          calc ({a, b, c} : Finset (Fin n)).card
              ≤ ({b, c} : Finset (Fin n)).card + 1 := Finset.card_insert_le _ _
            _ ≤ 2 + 1 := Nat.add_le_add_right Finset.card_le_two 1
            _ < (Finset.univ : Finset (Fin n)).card := by
                rw [Finset.card_univ, Fintype.card_fin]; omega
        obtain ⟨d, -, hd_not⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt_univ
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hd_not
        obtain ⟨hda, hdb, hdc⟩ : d ≠ a ∧ d ≠ b ∧ d ≠ c := hd_not
        let A : {s : Finset (Fin n) // s.card = 2} := ⟨{b, d}, Finset.card_pair hdb.symm⟩
        let B : {s : Finset (Fin n) // s.card = 2} := ⟨{c, d}, Finset.card_pair hdc.symm⟩
        have hA_not : A ∉ ({X, Y} : Finset _) := by
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
          exact ⟨fun h ↦ by
              have hm : d ∈ X.1 := by rw [← congrArg Subtype.val h]; simp [A]
              simp [hX, hda, hdb] at hm,
            fun h ↦ by
              have hm : d ∈ Y.1 := by rw [← congrArg Subtype.val h]; simp [A]
              simp [hY, hda, hdc] at hm⟩
        have hB_not : B ∉ ({X, Y} : Finset _) := by
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
          exact ⟨fun h ↦ by
              have hm : d ∈ X.1 := by rw [← congrArg Subtype.val h]; simp [B]
              simp [hX, hda, hdb] at hm,
            fun h ↦ by
              have hm : d ∈ Y.1 := by rw [← congrArg Subtype.val h]; simp [B]
              simp [hY, hda, hdc] at hm⟩
        have hAB : A ≠ B := fun h ↦ by
          have hm : b ∈ B.1 := by rw [← congrArg Subtype.val h]; simp [A]
          simp [B, hbc, hdb.symm] at hm
        have haA : a ∉ A.1 := by simp [A, hab, hda.symm]
        have hbA : b ∈ A.1 := by simp [A]
        have hcA : c ∉ A.1 := by simp [A, hbc.symm, hdc.symm]
        have haB : a ∉ B.1 := by simp [B, hac, hda.symm]
        have hbB : b ∉ B.1 := by simp [B, hbc, hdb.symm]
        have hcB : c ∈ B.1 := by simp [B]
        obtain ⟨W, hW, hdEq⟩ := hS hA_not hB_not hAB
        rw [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hW
        rcases hW with rfl | rfl
        · rw [SimpleGraph.dist_johnsonGraph, SimpleGraph.dist_johnsonGraph, hX,
            card_inter_pair A.1 hab, card_inter_pair B.1 hab] at hdEq
          simp [haA, hbA, haB, hbB] at hdEq
        · rw [SimpleGraph.dist_johnsonGraph, SimpleGraph.dist_johnsonGraph, hY,
            card_inter_pair A.1 hac, card_inter_pair B.1 hac] at hdEq
          simp [haA, hcA, haB, hcB] at hdEq

/-- For `6 ≤ n`, the equidistant dimension of `SimpleGraph.kneserGraph (Fin n) 2` equals `3`. -/
theorem equidistantDim_kneserGraph_two_fin {n : ℕ} (hn : 6 ≤ n) :
    equidistantDim (SimpleGraph.kneserGraph (Fin n) 2) = 3 := by
  have heq : equidistantDim (SimpleGraph.kneserGraph (Fin n) 2) =
      equidistantDim (SimpleGraph.johnsonGraph (Fin n) 2) := by
    refine le_antisymm ?_ ?_
    · obtain ⟨S, hcard, hS⟩ :=
        exists_finset_card_eq_equidistantDim (SimpleGraph.johnsonGraph (Fin n) 2)
      exact (equidistantDim_le_of_isEquidistantSet
        ((isEquidistantSet_kneserGraph_two_iff (by simpa using by omega) _).mpr hS)).trans_eq hcard
    · obtain ⟨S, hcard, hS⟩ :=
        exists_finset_card_eq_equidistantDim (SimpleGraph.kneserGraph (Fin n) 2)
      exact (equidistantDim_le_of_isEquidistantSet
        ((isEquidistantSet_kneserGraph_two_iff (by simpa using by omega) _).mp hS)).trans_eq hcard
  exact heq.trans (equidistantDim_johnsonGraph_two_fin hn)

/-- For `6 ≤ Fintype.card V`, the equidistant dimension of `SimpleGraph.johnsonGraph V 2`
equals `3`. -/
theorem equidistantDim_johnsonGraph_two {V : Type*} [Fintype V] [DecidableEq V]
    (hn : 6 ≤ Fintype.card V) :
    equidistantDim (SimpleGraph.johnsonGraph V 2) = 3 := by
  rw [iso_equidistantDim_eq (SimpleGraph.johnsonGraphIso (Fintype.equivFin V) 2)]
  exact equidistantDim_johnsonGraph_two_fin hn

/-- For `6 ≤ Fintype.card V`, the equidistant dimension of `SimpleGraph.kneserGraph V 2`
equals `3`. -/
theorem equidistantDim_kneserGraph_two {V : Type*} [Fintype V] (hn : 6 ≤ Fintype.card V) :
    equidistantDim (SimpleGraph.kneserGraph V 2) = 3 := by
  rw [iso_equidistantDim_eq (SimpleGraph.kneserGraphIso (Fintype.equivFin V) 2)]
  exact equidistantDim_kneserGraph_two_fin hn

end EquidistantDimTwo

/-! ### 4. Exact Equidistant Dimension of `J_{2k,k}` for Odd `k ≥ 3` -/

section EquidistantDimJohnsonTwoMul

/-- For odd `k ≥ 3`, twice the equidistant dimension of
`SimpleGraph.johnsonGraph (Fin (2 * k)) k` equals `(2 * k).choose k`. -/
theorem two_mul_equidistantDim_johnsonGraph_two_mul_fin {k : ℕ} (hk : 3 ≤ k) (hodd : Odd k) :
    2 * equidistantDim (SimpleGraph.johnsonGraph (Fin (2 * k)) k) = (2 * k).choose k := by
  have hconn := SimpleGraph.connected_johnsonGraph (V := Fin (2 * k)) (r := k)
    (by simpa using by omega)
  let complVert (A : {s : Finset (Fin (2 * k)) // s.card = k}) :
      {s : Finset (Fin (2 * k)) // s.card = k} :=
    ⟨A.1ᶜ, by rw [Finset.card_compl, Fintype.card_fin, A.2]; omega⟩
  have hcompl_inv : ∀ A, complVert (complVert A) = A := fun A ↦ Subtype.ext (compl_compl A.1)
  have hcompl_inj : Function.Injective complVert := fun A B h ↦ by
    rw [← hcompl_inv A, ← hcompl_inv B, h]
  have hcompl_ne : ∀ A, complVert A ≠ A := by
    intro A hEq
    obtain ⟨x, hx⟩ := Finset.card_pos.mp (by rw [A.2]; omega)
    have hval : A.1ᶜ = A.1 := congrArg Subtype.val hEq
    exact Finset.mem_compl.mp (hval.symm ▸ hx) hx
  refine le_antisymm ?_ ?_
  · let z0 : Fin (2 * k) := ⟨0, by omega⟩
    let S : Finset {s : Finset (Fin (2 * k)) // s.card = k} :=
      Finset.univ.filter fun W ↦ z0 ∈ W.1
    let S' : Finset {s : Finset (Fin (2 * k)) // s.card = k} :=
      Finset.univ.filter fun W ↦ z0 ∉ W.1
    have himg : S.image complVert = S' := by
      ext W
      simp only [S, S', Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨?_, fun hz ↦ ⟨complVert W, ?_, hcompl_inv W⟩⟩
      · rintro ⟨U, hzU, rfl⟩
        exact fun h ↦ Finset.mem_compl.mp h hzU
      · dsimp only [complVert]
        exact Finset.mem_compl.mpr hz
    have hcard_S' : S'.card = S.card := by
      rw [← himg, Finset.card_image_of_injective _ hcompl_inj]
    have hcard_sum : S.card + S'.card = (2 * k).choose k := by
      have hdisj_SS' : Disjoint S S' := Finset.disjoint_left.mpr fun W h1 h2 ↦
        (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
      have hunion_SS' : S ∪ S' = Finset.univ := by
        ext W
        simp only [S, S', Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
        exact em (z0 ∈ W.1)
      rw [← Finset.card_union_of_disjoint hdisj_SS', hunion_SS', Finset.card_univ,
        SimpleGraph.card_finset_card_eq, Fintype.card_fin]
    have htwo_card : 2 * S.card = (2 * k).choose k := by omega
    have hS : IsEquidistantSet (SimpleGraph.johnsonGraph (Fin (2 * k)) k) (S : Set _) := by
      rw [isEquidistantSet_iff_dist hconn]
      intro A B hA hB hAB
      have hzA : z0 ∉ A.1 := fun hz ↦ hA (by simp [S, hz])
      have hzB : z0 ∉ B.1 := fun hz ↦ hB (by simp [S, hz])
      obtain ⟨q, hq⟩ := hodd
      set s := (A.1 ∩ B.1).card
      have hs_lt : s < k := by
        by_contra hge
        have hs_le : s ≤ k := (Finset.card_le_card Finset.inter_subset_left).trans_eq A.2
        have hs_eq : (A.1 ∩ B.1).card = k := by omega
        have hAeq := Finset.eq_of_subset_of_card_le (s := A.1 ∩ B.1) (t := A.1)
          Finset.inter_subset_left (by rw [hs_eq, A.2])
        have hBeq := Finset.eq_of_subset_of_card_le (s := A.1 ∩ B.1) (t := B.1)
          Finset.inter_subset_right (by rw [hs_eq, B.2])
        exact hAB (Subtype.ext (hAeq.symm.trans hBeq))
      set d := k - s
      have hAB_card : (A.1 \ B.1).card = d := by
        have h := Finset.card_sdiff_add_card_inter A.1 B.1
        rw [A.2] at h; omega
      have hBA_card : (B.1 \ A.1).card = d := by
        have h := Finset.card_sdiff_add_card_inter B.1 A.1
        rw [B.2, Finset.inter_comm B.1 A.1] at h; omega
      rcases le_or_gt q d with hqd | hdq
      · obtain ⟨RA, hRA_sub, hRA_card⟩ :=
          (A.1 \ B.1).exists_subset_card_eq (n := q) (by omega)
        obtain ⟨RB, hRB_sub, hRB_card⟩ :=
          (B.1 \ A.1).exists_subset_card_eq (n := q) (by omega)
        have hdisj_R : Disjoint RA RB := Finset.disjoint_left.mpr fun x hxA hxB ↦
          (Finset.mem_sdiff.mp (hRB_sub hxB)).2 (Finset.mem_sdiff.mp (hRA_sub hxA)).1
        have hz_not : z0 ∉ RA ∪ RB := by
          rw [Finset.mem_union, not_or]
          exact ⟨fun h ↦ hzA (Finset.mem_sdiff.mp (hRA_sub h)).1,
            fun h ↦ hzB (Finset.mem_sdiff.mp (hRB_sub h)).1⟩
        let W : {s : Finset (Fin (2 * k)) // s.card = k} :=
          ⟨insert z0 (RA ∪ RB), by
            rw [Finset.card_insert_of_notMem hz_not, Finset.card_union_of_disjoint hdisj_R,
              hRA_card, hRB_card]; omega⟩
        have hW_mem : W ∈ S := by simp [S, W]
        have hinterA : A.1 ∩ W.1 = RA := by
          ext x
          simp only [W, Finset.mem_inter, Finset.mem_insert, Finset.mem_union]
          constructor
          · rintro ⟨hxA, rfl | hxRA | hxRB⟩
            · exact (hzA hxA).elim
            · exact hxRA
            · exact ((Finset.mem_sdiff.mp (hRB_sub hxRB)).2 hxA).elim
          · intro hxRA
            exact ⟨(Finset.mem_sdiff.mp (hRA_sub hxRA)).1, Or.inr (Or.inl hxRA)⟩
        have hinterB : B.1 ∩ W.1 = RB := by
          ext x
          simp only [W, Finset.mem_inter, Finset.mem_insert, Finset.mem_union]
          constructor
          · rintro ⟨hxB, rfl | hxRA | hxRB⟩
            · exact (hzB hxB).elim
            · exact ((Finset.mem_sdiff.mp (hRA_sub hxRA)).2 hxB).elim
            · exact hxRB
          · intro hxRB
            exact ⟨(Finset.mem_sdiff.mp (hRB_sub hxRB)).1, Or.inr (Or.inr hxRB)⟩
        refine ⟨W, hW_mem, ?_⟩
        rw [SimpleGraph.dist_johnsonGraph, SimpleGraph.dist_johnsonGraph, hinterA, hinterB,
          hRA_card, hRB_card]
      · obtain ⟨M, hM_sub, hM_card⟩ :=
          (A.1 ∩ B.1).exists_subset_card_eq (n := 2 * (q - d)) (by change _ ≤ s; omega)
        have hdisj_diff : Disjoint (A.1 \ B.1) (B.1 \ A.1) :=
          Finset.disjoint_left.mpr fun x hxA hxB ↦
            (Finset.mem_sdiff.mp hxB).2 (Finset.mem_sdiff.mp hxA).1
        have hdisj_M : Disjoint ((A.1 \ B.1) ∪ (B.1 \ A.1)) M :=
          Finset.disjoint_left.mpr fun x hxU hxM ↦ by
            obtain ⟨hxA, hxB⟩ := Finset.mem_inter.mp (hM_sub hxM)
            rcases Finset.mem_union.mp hxU with hx1 | hx2
            · exact (Finset.mem_sdiff.mp hx1).2 hxB
            · exact (Finset.mem_sdiff.mp hx2).2 hxA
        have hz_not : z0 ∉ (A.1 \ B.1) ∪ (B.1 \ A.1) ∪ M := by
          simp only [Finset.mem_union, not_or]
          exact ⟨⟨fun h ↦ hzA (Finset.mem_sdiff.mp h).1,
            fun h ↦ hzB (Finset.mem_sdiff.mp h).1⟩,
            fun h ↦ hzA (Finset.mem_inter.mp (hM_sub h)).1⟩
        let W : {s : Finset (Fin (2 * k)) // s.card = k} :=
          ⟨insert z0 ((A.1 \ B.1) ∪ (B.1 \ A.1) ∪ M), by
            rw [Finset.card_insert_of_notMem hz_not, Finset.card_union_of_disjoint hdisj_M,
              Finset.card_union_of_disjoint hdisj_diff, hAB_card, hBA_card, hM_card]
            omega⟩
        have hW_mem : W ∈ S := by simp [S, W]
        have hinterA : A.1 ∩ W.1 = (A.1 \ B.1) ∪ M := by
          ext x
          simp only [W, Finset.mem_inter, Finset.mem_insert, Finset.mem_union, Finset.mem_sdiff]
          refine ⟨?_, fun h ↦ h.elim (fun hx ↦ ⟨hx.1, Or.inr (Or.inl (Or.inl hx))⟩)
            fun hxM ↦ ⟨(Finset.mem_inter.mp (hM_sub hxM)).1, Or.inr (Or.inr hxM)⟩⟩
          rintro ⟨hxA, rfl | ((hx | ⟨_, hxnotA⟩) | hxM)⟩
          · exact (hzA hxA).elim
          · exact Or.inl hx
          · exact (hxnotA hxA).elim
          · exact Or.inr hxM
        have hinterB : B.1 ∩ W.1 = (B.1 \ A.1) ∪ M := by
          ext x
          simp only [W, Finset.mem_inter, Finset.mem_insert, Finset.mem_union, Finset.mem_sdiff]
          refine ⟨?_, fun h ↦ h.elim (fun hx ↦ ⟨hx.1, Or.inr (Or.inl (Or.inr hx))⟩)
            fun hxM ↦ ⟨(Finset.mem_inter.mp (hM_sub hxM)).2, Or.inr (Or.inr hxM)⟩⟩
          rintro ⟨hxB, rfl | ((⟨_, hxnotB⟩ | hx) | hxM)⟩
          · exact (hzB hxB).elim
          · exact (hxnotB hxB).elim
          · exact Or.inl hx
          · exact Or.inr hxM
        have hdisj_AM : Disjoint (A.1 \ B.1) M :=
          Finset.disjoint_left.mpr fun x hx1 hxM ↦
            (Finset.mem_sdiff.mp hx1).2 (Finset.mem_inter.mp (hM_sub hxM)).2
        have hdisj_BM : Disjoint (B.1 \ A.1) M :=
          Finset.disjoint_left.mpr fun x hx2 hxM ↦
            (Finset.mem_sdiff.mp hx2).2 (Finset.mem_inter.mp (hM_sub hxM)).1
        refine ⟨W, hW_mem, ?_⟩
        rw [SimpleGraph.dist_johnsonGraph, SimpleGraph.dist_johnsonGraph, hinterA, hinterB,
          Finset.card_union_of_disjoint hdisj_AM, Finset.card_union_of_disjoint hdisj_BM,
          hAB_card, hBA_card]
    have hle := Nat.mul_le_mul_left 2 (equidistantDim_le_of_isEquidistantSet hS)
    exact hle.trans_eq htwo_card
  · obtain ⟨S, hcard, hS⟩ :=
      exists_finset_card_eq_equidistantDim (SimpleGraph.johnsonGraph (Fin (2 * k)) k)
    rw [isEquidistantSet_iff_dist hconn] at hS
    have hcov : (Finset.univ : Finset _) ⊆ S ∪ S.image complVert := by
      intro A _
      by_cases hA : A ∈ S
      · exact Finset.mem_union_left _ hA
      · refine Finset.mem_union_right _ ?_
        by_contra hAc_not
        have hAc : complVert A ∉ S := fun h ↦
          hAc_not (by rw [← hcompl_inv A]; exact Finset.mem_image_of_mem _ h)
        obtain ⟨W, _, hdEq⟩ := hS hA hAc (hcompl_ne A).symm
        have hcomp := (dist_johnsonGraph_compl_eq (V := Fin (2 * k)) (Fintype.card_fin _) A W).1
        change (SimpleGraph.johnsonGraph (Fin (2 * k)) k).dist (complVert A) W =
          k - (SimpleGraph.johnsonGraph (Fin (2 * k)) k).dist A W at hcomp
        have hle_k : (SimpleGraph.johnsonGraph (Fin (2 * k)) k).dist A W ≤ k := by
          rw [SimpleGraph.dist_johnsonGraph]; omega
        obtain ⟨q, hq⟩ := hodd
        omega
    have hcard_le := Finset.card_le_card hcov
    rw [Finset.card_univ, SimpleGraph.card_finset_card_eq, Fintype.card_fin] at hcard_le
    have hunion_le : (S ∪ S.image complVert).card ≤ 2 * S.card := by
      calc (S ∪ S.image complVert).card
          ≤ S.card + (S.image complVert).card := Finset.card_union_le _ _
        _ = S.card + S.card := by rw [Finset.card_image_of_injective _ hcompl_inj]
        _ = 2 * S.card := by omega
    rw [← hcard]
    exact hcard_le.trans hunion_le

/-- For odd `k ≥ 3`, the equidistant dimension of `SimpleGraph.johnsonGraph (Fin (2 * k)) k`
equals `(2 * k).choose k / 2`. -/
theorem equidistantDim_johnsonGraph_two_mul_fin {k : ℕ} (hk : 3 ≤ k) (hodd : Odd k) :
    equidistantDim (SimpleGraph.johnsonGraph (Fin (2 * k)) k) = (2 * k).choose k / 2 := by
  have h := two_mul_equidistantDim_johnsonGraph_two_mul_fin hk hodd
  omega

/-- For odd `k ≥ 3` and `Fintype.card V = 2 * k`, twice the equidistant dimension of
`SimpleGraph.johnsonGraph V k` equals `(2 * k).choose k`. -/
theorem two_mul_equidistantDim_johnsonGraph_two_mul {V : Type*} [Fintype V] [DecidableEq V]
    {k : ℕ} (hk : 3 ≤ k) (hodd : Odd k) (hcard : Fintype.card V = 2 * k) :
    2 * equidistantDim (SimpleGraph.johnsonGraph V k) = (2 * k).choose k := by
  rw [iso_equidistantDim_eq (SimpleGraph.johnsonGraphIso (Fintype.equivFinOfCardEq hcard) k)]
  exact two_mul_equidistantDim_johnsonGraph_two_mul_fin hk hodd

/-- For odd `k ≥ 3` and `Fintype.card V = 2 * k`, the equidistant dimension of
`SimpleGraph.johnsonGraph V k` equals `(2 * k).choose k / 2`. -/
theorem equidistantDim_johnsonGraph_two_mul {V : Type*} [Fintype V] [DecidableEq V]
    {k : ℕ} (hk : 3 ≤ k) (hodd : Odd k) (hcard : Fintype.card V = 2 * k) :
    equidistantDim (SimpleGraph.johnsonGraph V k) = (2 * k).choose k / 2 := by
  have h := two_mul_equidistantDim_johnsonGraph_two_mul hk hodd hcard
  omega

end EquidistantDimJohnsonTwoMul

/-! ### 5. Equidistant Dimension Upper Bound for `J_{n,3}` (`n ≥ 9`) -/

section EquidistantDimJohnsonThree

private lemma exists_sdiff_not_mem_of_card_one_zero {n : ℕ} {P : Finset (Fin n)}
    {A B : {s : Finset (Fin n) // s.card = 3}}
    (hA : (A.1 ∩ P).card = 1) (hB : (B.1 ∩ P).card = 0) :
    ∃ z : Fin n, z ∉ P ∧ z ∉ A.1 ∧ z ∈ B.1 := by
  have hAP : (A.1 \ P).card = 2 := by
    have h := Finset.card_sdiff_add_card_inter A.1 P
    rw [A.2, hA] at h; omega
  have hBP : (B.1 \ P).card = 3 := by
    have h := Finset.card_sdiff_add_card_inter B.1 P
    rw [B.2, hB] at h; omega
  have hnsub : ¬ B.1 \ P ⊆ A.1 \ P := fun hsub ↦ by
    have hle := Finset.card_le_card hsub
    omega
  obtain ⟨z, hzBP, hzAP⟩ := Finset.not_subset.mp hnsub
  obtain ⟨hzB, hzP⟩ := Finset.mem_sdiff.mp hzBP
  exact ⟨z, hzP, fun hzA ↦ hzAP (Finset.mem_sdiff.mpr ⟨hzA, hzP⟩), hzB⟩

/-- For `9 ≤ n`, the equidistant dimension of `SimpleGraph.johnsonGraph (Fin n) 3` is at most
`n - 2`. -/
theorem equidistantDim_johnsonGraph_three_le_fin {n : ℕ} (hn : 9 ≤ n) :
    equidistantDim (SimpleGraph.johnsonGraph (Fin n) 3) ≤ n - 2 := by
  have hconn := SimpleGraph.connected_johnsonGraph (V := Fin n) (r := 3) (by simpa using by omega)
  let e0 : Fin n := ⟨0, by omega⟩
  let e1 : Fin n := ⟨1, by omega⟩
  have h01 : e0 ≠ e1 := fun h ↦ by simp [e0, e1] at h
  let P : Finset (Fin n) := {e0, e1}
  have hP_card : P.card = 2 := Finset.card_pair h01
  let xi (i : Fin (n - 2)) : Fin n := ⟨i.1 + 2, by have := i.isLt; omega⟩
  have hxi_not_P : ∀ i : Fin (n - 2), xi i ∉ P := by
    intro i hmem
    simp only [P, xi, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff] at hmem
    dsimp only [e0, e1] at hmem
    omega
  let tripleVert (i : Fin (n - 2)) : {s : Finset (Fin n) // s.card = 3} :=
    ⟨insert (xi i) P, by rw [Finset.card_insert_of_notMem (hxi_not_P i), hP_card]⟩
  let S : Finset {s : Finset (Fin n) // s.card = 3} := Finset.univ.image tripleVert
  have hcard : S.card ≤ n - 2 :=
    Finset.card_image_le.trans (by simp)
  have hS : IsEquidistantSet (SimpleGraph.johnsonGraph (Fin n) 3) (S : Set _) := by
    rw [isEquidistantSet_iff_dist hconn]
    intro A B hA hB _
    have hle_one : ∀ {U : {s : Finset (Fin n) // s.card = 3}}, U ∉ S → (U.1 ∩ P).card ≤ 1 := by
      intro U hU
      by_contra hgt
      have hle2 : (U.1 ∩ P).card ≤ 2 :=
        (Finset.card_le_card Finset.inter_subset_right).trans_eq hP_card
      have heq2 : (U.1 ∩ P).card = 2 := by omega
      have hP_sub : P ⊆ U.1 := by
        have hEq := Finset.eq_of_subset_of_card_le (s := U.1 ∩ P) (t := P)
          Finset.inter_subset_right (by rw [heq2, hP_card])
        exact hEq ▸ Finset.inter_subset_left
      have hdiff1 : (U.1 \ P).card = 1 := by
        rw [Finset.card_sdiff_of_subset hP_sub, U.2, hP_card]
      obtain ⟨z, hz⟩ := Finset.card_eq_one.mp hdiff1
      have hz_mem : z ∈ U.1 \ P := hz ▸ Finset.mem_singleton_self z
      have hzP : z ∉ P := (Finset.mem_sdiff.mp hz_mem).2
      have hz2 : 2 ≤ z.1 := by
        by_contra hlt2
        have h01z : z = e0 ∨ z = e1 := by
          rcases (show z.1 = 0 ∨ z.1 = 1 by omega) with h0 | h1
          · exact Or.inl (Fin.ext h0)
          · exact Or.inr (Fin.ext h1)
        rcases h01z with rfl | rfl <;> exact hzP (by simp [P])
      let i : Fin (n - 2) := ⟨z.1 - 2, by have := z.isLt; omega⟩
      have hxi_eq : xi i = z := by ext; dsimp only [xi, i]; omega
      have hU_eq : U = tripleVert i := by
        apply Subtype.ext
        dsimp only [tripleVert]
        rw [hxi_eq]
        ext w
        simp only [Finset.mem_insert]
        constructor
        · intro hwU
          by_cases hwP : w ∈ P
          · exact Or.inr hwP
          · have hw_diff : w ∈ U.1 \ P := Finset.mem_sdiff.mpr ⟨hwU, hwP⟩
            rw [hz, Finset.mem_singleton] at hw_diff
            exact Or.inl hw_diff
        · rintro (rfl | hwP)
          · exact (Finset.mem_sdiff.mp hz_mem).1
          · exact hP_sub hwP
      exact hU (hU_eq ▸ Finset.mem_image_of_mem _ (Finset.mem_univ i))
    have hcA := hle_one hA
    have hcB := hle_one hB
    have hmkW : ∀ (z : Fin n) (hzP : z ∉ P),
        (A.1 ∩ P).card + (if z ∈ A.1 then 1 else 0) =
          (B.1 ∩ P).card + (if z ∈ B.1 then 1 else 0) →
        ∃ W ∈ S, (SimpleGraph.johnsonGraph (Fin n) 3).dist A W =
          (SimpleGraph.johnsonGraph (Fin n) 3).dist B W := by
      intro z hzP hsum
      have hz2 : 2 ≤ z.1 := by
        by_contra hlt2
        rcases (show z.1 = 0 ∨ z.1 = 1 by omega) with h0 | h1
        · exact hzP (by simp [P, show z = e0 from Fin.ext h0])
        · exact hzP (by simp [P, show z = e1 from Fin.ext h1])
      let i : Fin (n - 2) := ⟨z.1 - 2, by have := z.isLt; omega⟩
      have hxi_eq : xi i = z := by ext; dsimp only [xi, i]; omega
      refine ⟨tripleVert i, Finset.mem_image_of_mem _ (Finset.mem_univ i), ?_⟩
      rw [SimpleGraph.dist_johnsonGraph, SimpleGraph.dist_johnsonGraph]
      dsimp only [tripleVert]
      rw [hxi_eq, card_inter_insert_eq A.1 P hzP, card_inter_insert_eq B.1 P hzP, hsum]
    rcases (show (A.1 ∩ P).card = (B.1 ∩ P).card ∨
        ((A.1 ∩ P).card = 1 ∧ (B.1 ∩ P).card = 0) ∨
        ((A.1 ∩ P).card = 0 ∧ (B.1 ∩ P).card = 1) by omega) with heqP | ⟨hA1, hB0⟩ | ⟨hA0, hB1⟩
    · have hlt_univ : (P ∪ A.1 ∪ B.1).card < (Finset.univ : Finset (Fin n)).card := by
        have hle8 : (P ∪ A.1 ∪ B.1).card ≤ 8 := by
          calc (P ∪ A.1 ∪ B.1).card
              ≤ (P ∪ A.1).card + B.1.card := Finset.card_union_le _ _
            _ ≤ P.card + A.1.card + B.1.card :=
                Nat.add_le_add_right (Finset.card_union_le _ _) _
            _ = 8 := by rw [hP_card, A.2, B.2]
        rw [Finset.card_univ, Fintype.card_fin]
        omega
      obtain ⟨z, -, hz_not⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt_univ
      simp only [Finset.mem_union, not_or] at hz_not
      obtain ⟨⟨hzP, hzA⟩, hzB⟩ := hz_not
      exact hmkW z hzP (by simp [heqP, hzA, hzB])
    · obtain ⟨z, hzP, hzA, hzB⟩ := exists_sdiff_not_mem_of_card_one_zero hA1 hB0
      exact hmkW z hzP (by simp [hA1, hB0, hzA, hzB])
    · obtain ⟨z, hzP, hzB, hzA⟩ := exists_sdiff_not_mem_of_card_one_zero hB1 hA0
      exact hmkW z hzP (by simp [hA0, hB1, hzA, hzB])
  exact (equidistantDim_le_of_isEquidistantSet hS).trans hcard

/-- For `9 ≤ Fintype.card V`, the equidistant dimension of `SimpleGraph.johnsonGraph V 3` is at
most `Fintype.card V - 2`. -/
theorem equidistantDim_johnsonGraph_three_le {V : Type*} [Fintype V] [DecidableEq V]
    (hn : 9 ≤ Fintype.card V) :
    equidistantDim (SimpleGraph.johnsonGraph V 3) ≤ Fintype.card V - 2 := by
  rw [iso_equidistantDim_eq (SimpleGraph.johnsonGraphIso (Fintype.equivFin V) 3)]
  exact equidistantDim_johnsonGraph_three_le_fin hn

end EquidistantDimJohnsonThree

/-! ### 6. Exact Edge and Mixed Metric Dimensions of `J_{n,2}` (`n ≥ 5`) -/

section EdgeAndMixedMetricDimTwo

private lemma choose_two_sub_half_le_edgeMetricDim_johnsonGraph_two_fin {n : ℕ} (hn : 5 ≤ n) :
    n.choose 2 - n / 2 ≤ (SimpleGraph.johnsonGraph (Fin n) 2).edgeMetricDim := by
  have hconn : (SimpleGraph.johnsonGraph (Fin n) 2).Connected :=
    SimpleGraph.connected_johnsonGraph (V := Fin n) (r := 2) (by simpa using by omega)
  obtain ⟨S, hS_card, hS_gen⟩ :=
    (SimpleGraph.johnsonGraph (Fin n) 2).exists_finset_card_eq_edgeMetricDim
  rw [hconn.isEdgeMetricGenerator_iff_dist] at hS_gen
  let M : Finset {s : Finset (Fin n) // s.card = 2} := Finset.univ \ S
  have hM_disj : (M : Set {s : Finset (Fin n) // s.card = 2}).PairwiseDisjoint Subtype.val := by
    intro A hA B hB hAB
    by_contra hndisj
    obtain ⟨a, b, c, hab, hac, hbc, hAeq, hBeq⟩ :=
      decomp_inter_eq_one (card_inter_eq_one_of_ne_of_not_disjoint hAB hndisj)
    let C : {s : Finset (Fin n) // s.card = 2} := ⟨{b, c}, Finset.card_pair hbc⟩
    have hAC : (SimpleGraph.johnsonGraph (Fin n) 2).Adj A C := by
      rw [SimpleGraph.johnsonGraph_adj, hAeq]
      dsimp only [C]
      rw [card_inter_pair _ hbc]
      simp [hab.symm, show c ∉ ({a, b} : Finset (Fin n)) by simp [hac.symm, hbc.symm]]
    have hBC : (SimpleGraph.johnsonGraph (Fin n) 2).Adj B C := by
      rw [SimpleGraph.johnsonGraph_adj, hBeq]
      dsimp only [C]
      rw [card_inter_pair _ hbc]
      simp [hac.symm, show b ∉ ({a, c} : Finset (Fin n)) by simp [hab.symm, hbc]]
    let e₁ : (SimpleGraph.johnsonGraph (Fin n) 2).edgeSet := ⟨s(A, C), hAC⟩
    let e₂ : (SimpleGraph.johnsonGraph (Fin n) 2).edgeSet := ⟨s(B, C), hBC⟩
    have he_ne : e₁ ≠ e₂ := by
      intro hEq
      have hs : s(A, C) = s(B, C) := congrArg Subtype.val hEq
      rcases Sym2.eq_iff.mp hs with ⟨rfl, -⟩ | ⟨rfl, -⟩
      · exact hAB rfl
      · exact (SimpleGraph.johnsonGraph (Fin n) 2).ne_of_adj hAC rfl
    obtain ⟨W, hW_S, hdiff⟩ := hS_gen he_ne
    apply hdiff
    dsimp only [e₁, e₂]
    rw [SimpleGraph.edgeDist_mk, SimpleGraph.edgeDist_mk]
    by_cases hWC : W = C
    · subst hWC; simp
    · have hWA : W ≠ A := fun h ↦ (Finset.mem_sdiff.mp hA).2 (h ▸ hW_S)
      have hWB : W ≠ B := fun h ↦ (Finset.mem_sdiff.mp hB).2 (h ▸ hW_S)
      have hnot_ab : ¬ (a ∈ W.1 ∧ b ∈ W.1) := fun ⟨ha, hb⟩ ↦
        hWA (Subtype.ext ((eq_pair_of_mem_of_mem W.2 hab ha hb).trans hAeq.symm))
      have hnot_ac : ¬ (a ∈ W.1 ∧ c ∈ W.1) := fun ⟨ha, hc⟩ ↦
        hWB (Subtype.ext ((eq_pair_of_mem_of_mem W.2 hac ha hc).trans hBeq.symm))
      have hnot_bc : ¬ (b ∈ W.1 ∧ c ∈ W.1) := fun ⟨hb, hc⟩ ↦
        hWC (Subtype.ext (eq_pair_of_mem_of_mem W.2 hbc hb hc))
      rw [SimpleGraph.dist_johnsonGraph, SimpleGraph.dist_johnsonGraph,
        SimpleGraph.dist_johnsonGraph, hAeq, hBeq]
      dsimp only [C]
      rw [card_inter_pair W.1 hab, card_inter_pair W.1 hac, card_inter_pair W.1 hbc]
      by_cases haW : a ∈ W.1 <;> by_cases hbW : b ∈ W.1 <;> by_cases hcW : c ∈ W.1
      · exact (hnot_ab ⟨haW, hbW⟩).elim
      · exact (hnot_ab ⟨haW, hbW⟩).elim
      · exact (hnot_ac ⟨haW, hcW⟩).elim
      · simp [haW, hbW, hcW]
      · exact (hnot_bc ⟨hbW, hcW⟩).elim
      · simp [haW, hbW, hcW]
      · simp [haW, hbW, hcW]
      · simp [haW, hbW, hcW]
  have hM_le : M.card ≤ n / 2 := by
    have hcard_eq : (M.biUnion Subtype.val).card = M.card * 2 := by
      rw [Finset.card_biUnion hM_disj, Finset.sum_const_nat (fun A _ ↦ A.2)]
    have hle_univ : (M.biUnion Subtype.val).card ≤ n :=
      (Finset.card_le_univ _).trans_eq (Fintype.card_fin n)
    omega
  have hM_card : M.card = n.choose 2 - S.card := by
    dsimp only [M]
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ S), Finset.card_univ,
      SimpleGraph.card_finset_card_eq, Fintype.card_fin]
  have hS_le : S.card ≤ n.choose 2 := by
    have h := Finset.card_le_univ S
    rwa [SimpleGraph.card_finset_card_eq, Fintype.card_fin] at h
  rw [hM_card, hS_card] at hM_le
  rw [hS_card] at hS_le
  set c2 := n.choose 2
  omega

private lemma mixedMetricDim_johnsonGraph_two_le_choose_two_sub_half_fin {n : ℕ} (hn : 5 ≤ n) :
    (SimpleGraph.johnsonGraph (Fin n) 2).mixedMetricDim ≤ n.choose 2 - n / 2 := by
  have hconn : (SimpleGraph.johnsonGraph (Fin n) 2).Connected :=
    SimpleGraph.connected_johnsonGraph (V := Fin n) (r := 2) (by simpa using by omega)
  let matchPair (i : Fin (n / 2)) : {s : Finset (Fin n) // s.card = 2} :=
    ⟨{⟨2 * i.1, by have := i.isLt; omega⟩, ⟨2 * i.1 + 1, by have := i.isLt; omega⟩},
     Finset.card_pair (by intro h; have h' := Fin.ext_iff.mp h; dsimp only at h'; omega)⟩
  have hmatch_inj : Function.Injective matchPair := by
    intro i j h
    have hmem : (⟨2 * i.1, by have := i.isLt; omega⟩ : Fin n) ∈ (matchPair j).1 := by
      rw [← congrArg Subtype.val h]; simp [matchPair]
    simp only [matchPair, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff] at hmem
    ext; omega
  let M₀ : Finset {s : Finset (Fin n) // s.card = 2} :=
    Finset.univ.map ⟨matchPair, hmatch_inj⟩
  have hM₀_card : M₀.card = n / 2 := by simp [M₀]
  have hM₀_disj : ∀ ⦃A B⦄, A ∈ M₀ → B ∈ M₀ → A ≠ B → Disjoint A.1 B.1 := by
    intro A B hA hB hAB
    obtain ⟨i, -, rfl⟩ := Finset.mem_map.mp hA
    obtain ⟨j, -, rfl⟩ := Finset.mem_map.mp hB
    have hij : i ≠ j := fun h ↦ hAB (congrArg matchPair h)
    refine Finset.disjoint_left.mpr fun x hx1 hx2 ↦ hij ?_
    simp only [Function.Embedding.coeFn_mk, matchPair, Finset.mem_insert, Finset.mem_singleton,
      Fin.ext_iff] at hx1 hx2
    ext; omega
  let S : Finset {s : Finset (Fin n) // s.card = 2} := Finset.univ \ M₀
  have hmem_S : ∀ W, W ∈ S ↔ W ∉ M₀ := fun W ↦ by simp [S]
  have hS_card : S.card = n.choose 2 - n / 2 := by
    dsimp only [S]
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ M₀), Finset.card_univ,
      SimpleGraph.card_finset_card_eq, Fintype.card_fin, hM₀_card]
  have hnot_both_M₀ : ∀ {U V}, (SimpleGraph.johnsonGraph (Fin n) 2).Adj U V → U ∈ S ∨ V ∈ S := by
    intro U V hadj
    by_contra hnot
    push Not at hnot
    rw [hmem_S, hmem_S, not_not, not_not] at hnot
    have hdisj := hM₀_disj hnot.1 hnot.2 ((SimpleGraph.johnsonGraph (Fin n) 2).ne_of_adj hadj)
    have hinter : (U.1 ∩ V.1).card + 1 = 2 := (SimpleGraph.johnsonGraph_adj 2 U V).mp hadj
    rw [Finset.disjoint_iff_inter_eq_empty.mp hdisj, Finset.card_empty] at hinter
    omega
  have hsep_endpoint : ∀ {A V}, (SimpleGraph.johnsonGraph (Fin n) 2).Adj A V →
      ∃ W ∈ S, (SimpleGraph.johnsonGraph (Fin n) 2).dist W A ≠
        (SimpleGraph.johnsonGraph (Fin n) 2).edgeDist W s(A, V) := by
    intro A V hadj
    have hinter1 : (A.1 ∩ V.1).card = 1 := by
      have h := (SimpleGraph.johnsonGraph_adj 2 A V).mp hadj; omega
    obtain ⟨a, b, c, hab, hac, hbc, hAeq, hVeq⟩ := decomp_inter_eq_one hinter1
    have hrem : 1 < (Finset.univ \ ({a, b, c} : Finset (Fin n))).card := by
      have hle3 : ({a, b, c} : Finset (Fin n)).card ≤ 3 :=
        (Finset.card_insert_le _ _).trans
          (Nat.add_le_add_right ((Finset.card_insert_le _ _).trans (by simp)) _)
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]
      omega
    obtain ⟨d₁, hd₁, d₂, hd₂, hd12⟩ := Finset.one_lt_card.mp hrem
    have hd₁_not : d₁ ≠ a ∧ d₁ ≠ b ∧ d₁ ≠ c := by
      have h := (Finset.mem_sdiff.mp hd₁).2
      simpa only [Finset.mem_insert, Finset.mem_singleton, not_or] using h
    have hd₂_not : d₂ ≠ a ∧ d₂ ≠ b ∧ d₂ ≠ c := by
      have h := (Finset.mem_sdiff.mp hd₂).2
      simpa only [Finset.mem_insert, Finset.mem_singleton, not_or] using h
    let W₁ : {s : Finset (Fin n) // s.card = 2} := ⟨{c, d₁}, Finset.card_pair hd₁_not.2.2.symm⟩
    let W₂ : {s : Finset (Fin n) // s.card = 2} := ⟨{c, d₂}, Finset.card_pair hd₂_not.2.2.symm⟩
    have hW12_ne : W₁ ≠ W₂ := fun h ↦ by
      have hm : d₁ ∈ W₂.1 := by rw [← congrArg Subtype.val h]; simp [W₁]
      simp [W₂, hd₁_not.2.2, hd12] at hm
    have hW_in_S : W₁ ∈ S ∨ W₂ ∈ S := by
      by_contra hnot
      push Not at hnot
      rw [hmem_S, hmem_S, not_not, not_not] at hnot
      have hdisj := hM₀_disj hnot.1 hnot.2 hW12_ne
      exact Finset.disjoint_left.mp hdisj (by simp [W₁] : c ∈ W₁.1) (by simp [W₂] : c ∈ W₂.1)
    have hcalc : ∀ (d : Fin n) (hd : d ≠ a ∧ d ≠ b ∧ d ≠ c),
        let W : {s : Finset (Fin n) // s.card = 2} := ⟨{c, d}, Finset.card_pair hd.2.2.symm⟩
        (SimpleGraph.johnsonGraph (Fin n) 2).dist W A ≠
          (SimpleGraph.johnsonGraph (Fin n) 2).edgeDist W s(A, V) := by
      intro d hd W
      rw [SimpleGraph.edgeDist_mk, SimpleGraph.dist_johnsonGraph, SimpleGraph.dist_johnsonGraph,
        hAeq, hVeq]
      dsimp only [W]
      rw [card_inter_pair _ hab, card_inter_pair _ hac]
      simp [hac, hbc, hd.1.symm, hd.2.1.symm]
    rcases hW_in_S with hW1 | hW2
    · exact ⟨W₁, hW1, hcalc d₁ hd₁_not⟩
    · exact ⟨W₂, hW2, hcalc d₂ hd₂_not⟩
  have hsep_ve : ∀ (A : {s : Finset (Fin n) // s.card = 2})
      (e : (SimpleGraph.johnsonGraph (Fin n) 2).edgeSet),
      ∃ W ∈ S, (SimpleGraph.johnsonGraph (Fin n) 2).dist W A ≠
        (SimpleGraph.johnsonGraph (Fin n) 2).edgeDist W e.1 := by
    intro A ⟨s, hs⟩
    induction s using Sym2.ind with
    | _ U V =>
      dsimp only
      by_cases hAmem : A ∈ s(U, V)
      · rcases Sym2.mem_iff.mp hAmem with rfl | rfl
        · exact hsep_endpoint hs
        · rw [Sym2.eq_swap]
          exact hsep_endpoint hs.symm
      · have hAne : A ≠ U ∧ A ≠ V := by simpa only [Sym2.mem_iff, not_or] using hAmem
        rcases hnot_both_M₀ hs with hU | hV
        · refine ⟨U, hU, ?_⟩
          rw [SimpleGraph.edgeDist_eq_zero_of_mem (by simp)]
          exact (hconn.pos_dist_of_ne hAne.1.symm).ne'
        · refine ⟨V, hV, ?_⟩
          rw [SimpleGraph.edgeDist_eq_zero_of_mem (by simp)]
          exact (hconn.pos_dist_of_ne hAne.2.symm).ne'
  have hgen : (SimpleGraph.johnsonGraph (Fin n) 2).IsMixedMetricGenerator (S : Set _) := by
    rw [hconn.isMixedMetricGenerator_iff_dist]
    rintro (A | e₁) (B | e₂) hxy
    · have hAB : A ≠ B := fun h ↦ hxy (congrArg Sum.inl h)
      by_cases hA : A ∈ S
      · refine ⟨A, hA, ?_⟩
        simp only [SimpleGraph.elemDist_inl, SimpleGraph.dist_self]
        exact (hconn.pos_dist_of_ne hAB).ne
      · by_cases hB : B ∈ S
        · refine ⟨B, hB, ?_⟩
          simp only [SimpleGraph.elemDist_inl, SimpleGraph.dist_self]
          exact (hconn.pos_dist_of_ne hAB.symm).ne'
        · have hAM : A ∈ M₀ := by rwa [hmem_S, not_not] at hA
          have hBM : B ∈ M₀ := by rwa [hmem_S, not_not] at hB
          have hdisj := hM₀_disj hAM hBM hAB
          have hlt_univ : (A.1 ∪ B.1).card < (Finset.univ : Finset (Fin n)).card := by
            rw [Finset.card_union_of_disjoint hdisj, A.2, B.2, Finset.card_univ, Fintype.card_fin]
            omega
          obtain ⟨z, -, hzAB⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt_univ
          rw [Finset.mem_union, not_or] at hzAB
          obtain ⟨a, haA⟩ := Finset.card_pos.mp (by rw [A.2]; omega)
          have haz : a ≠ z := fun h ↦ hzAB.1 (h ▸ haA)
          let W : {s : Finset (Fin n) // s.card = 2} := ⟨{a, z}, Finset.card_pair haz⟩
          have hW_S : W ∈ S := by
            rw [hmem_S]
            intro hWM
            have hWA : W ≠ A := fun h ↦ hzAB.1 (by rw [← congrArg Subtype.val h]; simp [W])
            exact Finset.disjoint_left.mp (hM₀_disj hWM hAM hWA) (by simp [W] : a ∈ W.1) haA
          refine ⟨W, hW_S, ?_⟩
          simp only [SimpleGraph.elemDist_inl, SimpleGraph.dist_johnsonGraph]
          rw [Finset.inter_comm W.1 A.1, Finset.inter_comm W.1 B.1]
          dsimp only [W]
          rw [card_inter_pair A.1 haz, card_inter_pair B.1 haz]
          have haB : a ∉ B.1 := Finset.disjoint_left.mp hdisj haA
          simp [haA, hzAB.1, haB, hzAB.2]
    · obtain ⟨W, hW, hd⟩ := hsep_ve A e₂
      exact ⟨W, hW, by simpa using hd⟩
    · obtain ⟨W, hW, hd⟩ := hsep_ve B e₁
      exact ⟨W, hW, by simpa using hd.symm⟩
    · have he_ne : e₁ ≠ e₂ := fun h ↦ hxy (congrArg Sum.inr h)
      by_cases hex : ∃ W ∈ S, (W ∈ e₁.1 ∧ W ∉ e₂.1) ∨ (W ∈ e₂.1 ∧ W ∉ e₁.1)
      · obtain ⟨W, hW, ⟨h1, h2⟩ | ⟨h2, h1⟩⟩ := hex
        · refine ⟨W, hW, ?_⟩
          simp only [SimpleGraph.elemDist_inr, (hconn.edgeDist_eq_zero_iff).mpr h1]
          exact fun h0 ↦ h2 ((hconn.edgeDist_eq_zero_iff).mp h0.symm)
        · refine ⟨W, hW, ?_⟩
          simp only [SimpleGraph.elemDist_inr, (hconn.edgeDist_eq_zero_iff).mpr h2]
          exact fun h0 ↦ h1 ((hconn.edgeDist_eq_zero_iff).mp h0)
      · have hall : ∀ W ∈ S, (W ∈ e₁.1 ↔ W ∈ e₂.1) := by
          intro W hW
          by_contra hiff
          exact hex ⟨W, hW, by tauto⟩
        have hex_e₁ : ∃ A C, (SimpleGraph.johnsonGraph (Fin n) 2).Adj A C ∧
            C ∈ S ∧ e₁.1 = s(A, C) := by
          rcases e₁ with ⟨s₁, hs₁⟩
          induction s₁ using Sym2.ind with
          | _ U V =>
            rcases hnot_both_M₀ hs₁ with hU | hV
            · exact ⟨V, U, hs₁.symm, hU, Sym2.eq_swap⟩
            · exact ⟨U, V, hs₁, hV, rfl⟩
        obtain ⟨A, C, hAC, hCS, he₁_eq⟩ := hex_e₁
        have hC_e₂ : C ∈ e₂.1 := (hall C hCS).mp (by simp [he₁_eq])
        have hex_e₂ : ∃ B, (SimpleGraph.johnsonGraph (Fin n) 2).Adj B C ∧ e₂.1 = s(B, C) := by
          rcases e₂ with ⟨s₂, hs₂⟩
          induction s₂ using Sym2.ind with
          | _ U V =>
            dsimp only at hC_e₂ ⊢
            rcases Sym2.mem_iff.mp hC_e₂ with rfl | rfl
            · exact ⟨V, hs₂.symm, Sym2.eq_swap⟩
            · exact ⟨U, hs₂, rfl⟩
        obtain ⟨B, hBC, he₂_eq⟩ := hex_e₂
        have hAB : A ≠ B := fun h ↦ he_ne (Subtype.ext (by rw [he₁_eq, he₂_eq, h]))
        have hAM : A ∈ M₀ := by
          by_contra hAn
          have hAS : A ∈ S := (hmem_S A).mpr hAn
          have hA_e₂ : A ∈ e₂.1 := (hall A hAS).mp (by simp [he₁_eq])
          rw [he₂_eq, Sym2.mem_iff] at hA_e₂
          exact hA_e₂.elim hAB ((SimpleGraph.johnsonGraph (Fin n) 2).ne_of_adj hAC)
        have hBM : B ∈ M₀ := by
          by_contra hBn
          have hBS : B ∈ S := (hmem_S B).mpr hBn
          have hB_e₁ : B ∈ e₁.1 := (hall B hBS).mpr (by simp [he₂_eq])
          rw [he₁_eq, Sym2.mem_iff] at hB_e₁
          exact hB_e₁.elim hAB.symm ((SimpleGraph.johnsonGraph (Fin n) 2).ne_of_adj hBC)
        have hdisj_AB := hM₀_disj hAM hBM hAB
        obtain ⟨a, ha⟩ := Finset.card_eq_one.mp
          (by have h := (SimpleGraph.johnsonGraph_adj 2 A C).mp hAC; omega :
            (A.1 ∩ C.1).card = 1)
        obtain ⟨b, hb⟩ := Finset.card_eq_one.mp
          (by have h := (SimpleGraph.johnsonGraph_adj 2 B C).mp hBC; omega :
            (B.1 ∩ C.1).card = 1)
        have haAC : a ∈ A.1 ∩ C.1 := ha ▸ Finset.mem_singleton_self a
        have hbBC : b ∈ B.1 ∩ C.1 := hb ▸ Finset.mem_singleton_self b
        have haA : a ∈ A.1 := (Finset.mem_inter.mp haAC).1
        have haC : a ∈ C.1 := (Finset.mem_inter.mp haAC).2
        have hbB : b ∈ B.1 := (Finset.mem_inter.mp hbBC).1
        have hbC : b ∈ C.1 := (Finset.mem_inter.mp hbBC).2
        have hab : a ≠ b := fun h ↦ Finset.disjoint_left.mp hdisj_AB haA (h ▸ hbB)
        have hC_eq : C.1 = {a, b} := eq_pair_of_mem_of_mem C.2 hab haC hbC
        obtain ⟨a', ha'⟩ := Finset.card_eq_one.mp
          (by rw [Finset.card_erase_of_mem haA, A.2] : (A.1.erase a).card = 1)
        have ha'_mem : a' ∈ A.1.erase a := ha' ▸ Finset.mem_singleton_self a'
        have haa' : a ≠ a' := (Finset.mem_erase.mp ha'_mem).1.symm
        have ha'A : a' ∈ A.1 := (Finset.mem_erase.mp ha'_mem).2
        have ha'B : a' ∉ B.1 := Finset.disjoint_left.mp hdisj_AB ha'A
        have ha'b : a' ≠ b := fun h ↦ ha'B (h ▸ hbB)
        have hlt_univ : (A.1 ∪ B.1).card < (Finset.univ : Finset (Fin n)).card := by
          rw [Finset.card_union_of_disjoint hdisj_AB, A.2, B.2, Finset.card_univ, Fintype.card_fin]
          omega
        obtain ⟨z, -, hzAB⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt_univ
        rw [Finset.mem_union, not_or] at hzAB
        have ha'z : a' ≠ z := fun h ↦ hzAB.1 (h ▸ ha'A)
        let W : {s : Finset (Fin n) // s.card = 2} := ⟨{a', z}, Finset.card_pair ha'z⟩
        have hW_S : W ∈ S := by
          rw [hmem_S]
          intro hWM
          have hWA : W ≠ A := fun h ↦ hzAB.1 (by rw [← congrArg Subtype.val h]; simp [W])
          exact Finset.disjoint_left.mp (hM₀_disj hWM hAM hWA) (by simp [W] : a' ∈ W.1) ha'A
        refine ⟨W, hW_S, ?_⟩
        simp only [SimpleGraph.elemDist_inr, he₁_eq, he₂_eq, SimpleGraph.edgeDist_mk,
          SimpleGraph.dist_johnsonGraph]
        rw [Finset.inter_comm W.1 A.1, Finset.inter_comm W.1 B.1, Finset.inter_comm W.1 C.1]
        dsimp only [W]
        rw [card_inter_pair A.1 ha'z, card_inter_pair B.1 ha'z, card_inter_pair C.1 ha'z]
        have ha'C : a' ∉ C.1 := by simp [hC_eq, haa'.symm, ha'b]
        have hzC : z ∉ C.1 := by
          simp [hC_eq, show z ≠ a from fun h ↦ hzAB.1 (h ▸ haA),
            show z ≠ b from fun h ↦ hzAB.2 (h ▸ hbB)]
        simp [ha'A, hzAB.1, ha'B, hzAB.2, ha'C, hzC]
  exact (SimpleGraph.mixedMetricDim_le_of_isMixedMetricGenerator hgen).trans_eq hS_card

/-- For `5 ≤ n`, the edge metric dimension of `SimpleGraph.johnsonGraph (Fin n) 2` equals
`n.choose 2 - n / 2`. -/
theorem edgeMetricDim_johnsonGraph_two_fin {n : ℕ} (hn : 5 ≤ n) :
    (SimpleGraph.johnsonGraph (Fin n) 2).edgeMetricDim = n.choose 2 - n / 2 :=
  le_antisymm
    ((SimpleGraph.edgeMetricDim_le_mixedMetricDim _).trans
      (mixedMetricDim_johnsonGraph_two_le_choose_two_sub_half_fin hn))
    (choose_two_sub_half_le_edgeMetricDim_johnsonGraph_two_fin hn)

/-- For `5 ≤ n`, the mixed metric dimension of `SimpleGraph.johnsonGraph (Fin n) 2` equals
`n.choose 2 - n / 2`. -/
theorem mixedMetricDim_johnsonGraph_two_fin {n : ℕ} (hn : 5 ≤ n) :
    (SimpleGraph.johnsonGraph (Fin n) 2).mixedMetricDim = n.choose 2 - n / 2 :=
  le_antisymm
    (mixedMetricDim_johnsonGraph_two_le_choose_two_sub_half_fin hn)
    ((choose_two_sub_half_le_edgeMetricDim_johnsonGraph_two_fin hn).trans
      (SimpleGraph.edgeMetricDim_le_mixedMetricDim _))

/-- For `5 ≤ Fintype.card V`, the edge metric dimension of `SimpleGraph.johnsonGraph V 2` equals
`(Fintype.card V).choose 2 - Fintype.card V / 2`. -/
theorem edgeMetricDim_johnsonGraph_two {V : Type*} [Fintype V] [DecidableEq V]
    (hn : 5 ≤ Fintype.card V) :
    (SimpleGraph.johnsonGraph V 2).edgeMetricDim =
      (Fintype.card V).choose 2 - Fintype.card V / 2 := by
  rw [(SimpleGraph.johnsonGraphIso (Fintype.equivFin V) 2).edgeMetricDim_eq]
  exact edgeMetricDim_johnsonGraph_two_fin hn

/-- For `5 ≤ Fintype.card V`, the mixed metric dimension of `SimpleGraph.johnsonGraph V 2` equals
`(Fintype.card V).choose 2 - Fintype.card V / 2`. -/
theorem mixedMetricDim_johnsonGraph_two {V : Type*} [Fintype V] [DecidableEq V]
    (hn : 5 ≤ Fintype.card V) :
    (SimpleGraph.johnsonGraph V 2).mixedMetricDim =
      (Fintype.card V).choose 2 - Fintype.card V / 2 := by
  rw [(SimpleGraph.johnsonGraphIso (Fintype.equivFin V) 2).mixedMetricDim_eq]
  exact mixedMetricDim_johnsonGraph_two_fin hn

/-- Combined exact evaluation of both the edge metric dimension and the mixed metric dimension of
`SimpleGraph.johnsonGraph V 2` for `5 ≤ Fintype.card V`. -/
theorem edgeMetricDim_and_mixedMetricDim_johnsonGraph_two {V : Type*} [Fintype V] [DecidableEq V]
    (hn : 5 ≤ Fintype.card V) :
    (SimpleGraph.johnsonGraph V 2).edgeMetricDim =
        (Fintype.card V).choose 2 - Fintype.card V / 2 ∧
      (SimpleGraph.johnsonGraph V 2).mixedMetricDim =
        (Fintype.card V).choose 2 - Fintype.card V / 2 :=
  ⟨edgeMetricDim_johnsonGraph_two hn, mixedMetricDim_johnsonGraph_two hn⟩

end EdgeAndMixedMetricDimTwo

end Papers.arxiv_2605_06837
