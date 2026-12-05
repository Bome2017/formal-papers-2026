module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aleksa Milojević, Benny Sudakov, "Perfect
   matchings in hypergraphs and Feige's inequality", arXiv:2610.10380,
   https://arxiv.org/abs/2610.10380. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_10380.Defs
public import Mathlib.Data.Nat.Factorial.Basic

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.Positivity

/-!
# Space-Barrier Tightness Construction for `arxiv-2610.10380`

Formalization of the space-barrier construction in Section 1 of Aleksa Milojević and Benny
Sudakov, *Perfect matchings in hypergraphs and Feige's inequality* (`arXiv:2610.10380`), showing
under standard Lean axioms that the asymptotic threshold constant `1 - (1 - 1 / k) ^ (k - d)` for
perfect fractional matchings in `k`-uniform hypergraphs is best possible:

1. **Space-barrier hypergraph**: `spaceBarrierHypergraph k A`, whose hyperedges are all `k`-element
   subsets of `V` intersecting `A`.
2. **Fractional matching upper bound**: every fractional matching of `spaceBarrierHypergraph k A`
   has total weight at most `|A|` (`spaceBarrierHypergraph_fracMatchingWeight_le`), so no perfect
   fractional matching exists when `|A| < |V| / k`
   (`spaceBarrierHypergraph_not_hasPerfectFracMatching`), along with the integral pairwise-disjoint
   analogue (`spaceBarrierHypergraph_card_pairwiseDisjoint_le`).
3. **Exact codegree and minimum `d`-degree**: exact formulas for the codegree of `d`-sets disjoint
   from `A` (`spaceBarrierHypergraph_codegree_of_disjoint`) and intersecting `A`
   (`spaceBarrierHypergraph_codegree_of_not_disjoint`), yielding the minimum `d`-degree
   `(n - d).choose (k - d) - (n - d - |A|).choose (k - d)` when `|A| + d ≤ n`
   (`spaceBarrierHypergraph_minCodegree`).
4. **Asymptotic sharpness**: taking `|A| = m - 1` on `n = k * m` vertices (`spaceBarrierFinSet`),
   the normalized minimum `d`-degree converges to `1 - (1 - 1 / k) ^ (k - d)` as `m → ∞`
   (`spaceBarrierHypergraph_minCodegree_tendsto`), establishing asymptotic tightness of the degree
   threshold (`spaceBarrierHypergraph_asymptotic_sharpness`).

## Main declarations

- `Papers.arxiv_2610_10380.spaceBarrierHypergraph`, `spaceBarrierHypergraph_edges`,
  `mem_spaceBarrierHypergraph_edges_iff`.
- `Papers.arxiv_2610_10380.spaceBarrierHypergraph_fracMatchingWeight_le`,
  `spaceBarrierHypergraph_not_hasPerfectFracMatching`,
  `spaceBarrierHypergraph_card_pairwiseDisjoint_le`.
- `Papers.arxiv_2610_10380.spaceBarrierHypergraph_codegree_of_disjoint`,
  `spaceBarrierHypergraph_codegree_of_not_disjoint`, `spaceBarrierHypergraph_minCodegree`.
- `Papers.arxiv_2610_10380.spaceBarrierFinSet`, `spaceBarrierHypergraph_minCodegree_tendsto`,
  `spaceBarrierHypergraph_asymptotic_sharpness`.

## Source correspondence

- `Feige-short-with-applications.tex` (`arXiv:2610.10380`):
  - Section 1, space-barrier remark and Footnote 1 (L92): `spaceBarrierHypergraph`,
    `spaceBarrierHypergraph_fracMatchingWeight_le`,
    `spaceBarrierHypergraph_not_hasPerfectFracMatching`,
    `spaceBarrierHypergraph_card_pairwiseDisjoint_le`, `spaceBarrierHypergraph_minCodegree`,
    `spaceBarrierHypergraph_minCodegree_tendsto`, `spaceBarrierHypergraph_asymptotic_sharpness`.
-/

public section

namespace Papers.arxiv_2610_10380

open Finset Filter
open scoped Topology

/-! ### Space-barrier uniform hypergraph -/

/-- The **space-barrier `k`-uniform hypergraph** on a finite vertex type `V` associated to a vertex
subset `A ⊆ V`, whose hyperedges are all `k`-element subsets of `V` intersecting `A`. -/
def spaceBarrierHypergraph (k : ℕ) {V : Type*} [Fintype V] [DecidableEq V] (A : Finset V) :
    TauCeti.UniformHypergraph k V where
  edges := (Finset.univ.powersetCard k).filter fun e ↦ (e ∩ A).Nonempty
  edge_card _e he := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp he).1).2

/-- Definitional unfolding of `spaceBarrierHypergraph`. -/
lemma spaceBarrierHypergraph_def (k : ℕ) {V : Type*} [Fintype V] [DecidableEq V] (A : Finset V) :
    spaceBarrierHypergraph k A =
      ⟨(Finset.univ.powersetCard k).filter fun e ↦ (e ∩ A).Nonempty,
        fun _e he ↦ (Finset.mem_powersetCard.mp (Finset.mem_filter.mp he).1).2⟩ := by rfl

/-- The hyperedge finset of `spaceBarrierHypergraph k A`. -/
lemma spaceBarrierHypergraph_edges (k : ℕ) {V : Type*} [Fintype V] [DecidableEq V]
    (A : Finset V) :
    (spaceBarrierHypergraph k A).edges =
      (Finset.univ.powersetCard k).filter fun e ↦ (e ∩ A).Nonempty := by rfl

/-- Membership characterization of hyperedges in `spaceBarrierHypergraph k A`: a finset `e` is a
hyperedge iff `e.card = k` and `(e ∩ A).Nonempty`. -/
@[simp, grind =]
lemma mem_spaceBarrierHypergraph_edges_iff {k : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    {A e : Finset V} :
    e ∈ (spaceBarrierHypergraph k A).edges ↔ e.card = k ∧ (e ∩ A).Nonempty := by
  rw [spaceBarrierHypergraph_edges, Finset.mem_filter, Finset.mem_powersetCard]
  simp [Finset.subset_univ]

/-! ### Fractional matching weight bound and obstruction to perfection -/

/-- Every fractional matching of `spaceBarrierHypergraph k A` has total weight at most `|A|`,
obtained by double-counting edge weights across incidences with vertices in `A`. -/
theorem spaceBarrierHypergraph_fracMatchingWeight_le {k : ℕ} {V : Type*}
    [Fintype V] [DecidableEq V] (A : Finset V) {ν : Finset V → ℝ}
    (hν : IsFracMatching (spaceBarrierHypergraph k A) ν) :
    fracMatchingWeight (spaceBarrierHypergraph k A) ν ≤ (A.card : ℝ) := by
  set H := spaceBarrierHypergraph k A
  have hedge_le : ∀ e ∈ H.edges, ν e ≤ ∑ _v ∈ e ∩ A, ν e := by
    intro e he
    have hne : (e ∩ A).Nonempty := (mem_spaceBarrierHypergraph_edges_iff.mp he).2
    have hcard : (1 : ℝ) ≤ ((e ∩ A).card : ℝ) := by
      exact_mod_cast Finset.one_le_card.mpr hne
    calc ν e = 1 * ν e := (one_mul _).symm
      _ ≤ ((e ∩ A).card : ℝ) * ν e := mul_le_mul_of_nonneg_right hcard (hν.nonneg he)
      _ = ∑ _v ∈ e ∩ A, ν e := by rw [Finset.sum_const, nsmul_eq_mul]
  calc fracMatchingWeight H ν
      = ∑ e ∈ H.edges, ν e := fracMatchingWeight_def H ν
    _ ≤ ∑ e ∈ H.edges, ∑ _v ∈ e ∩ A, ν e := Finset.sum_le_sum hedge_le
    _ = ∑ e ∈ H.edges, ∑ v ∈ A, (if v ∈ e then ν e else 0) := by
        refine Finset.sum_congr rfl fun e _ ↦ ?_
        have hinter : e ∩ A = A.filter (· ∈ e) := by ext v; simp [and_comm]
        rw [hinter, Finset.sum_filter]
    _ = ∑ v ∈ A, ∑ e ∈ H.edges, (if v ∈ e then ν e else 0) := Finset.sum_comm
    _ = ∑ v ∈ A, ∑ e ∈ H.incEdges v, ν e := by
        refine Finset.sum_congr rfl fun v _ ↦ ?_
        rw [TauCeti.UniformHypergraph.incEdges_def, Finset.sum_filter]
    _ ≤ ∑ _v ∈ A, (1 : ℝ) := Finset.sum_le_sum fun v _ ↦ hν.sum_incEdges_le v
    _ = (A.card : ℝ) := by simp

/-- Whenever `|A| < |V| / k`, `spaceBarrierHypergraph k A` admits no perfect fractional matching. -/
theorem spaceBarrierHypergraph_not_hasPerfectFracMatching {k : ℕ} {V : Type*}
    [Fintype V] [DecidableEq V] (A : Finset V)
    (hA : (A.card : ℝ) < (Fintype.card V : ℝ) / (k : ℝ)) :
    ¬ HasPerfectFracMatching (spaceBarrierHypergraph k A) := by
  rw [hasPerfectFracMatching_iff]
  rintro ⟨ν, hperf⟩
  rw [isPerfectFracMatching_iff] at hperf
  have hle := spaceBarrierHypergraph_fracMatchingWeight_le A hperf.1
  linarith [hperf.2]

/-- Integral matching counterpart: any pairwise-disjoint collection of hyperedges in
`spaceBarrierHypergraph k A` has cardinality at most `|A|`. -/
theorem spaceBarrierHypergraph_card_pairwiseDisjoint_le {k : ℕ} {V : Type*}
    [Fintype V] [DecidableEq V] (A : Finset V) {M : Finset (Finset V)}
    (hM_sub : M ⊆ (spaceBarrierHypergraph k A).edges)
    (hM_disj : (M : Set (Finset V)).PairwiseDisjoint id) :
    M.card ≤ A.card := by
  have hne : ∀ e ∈ M, (e ∩ A).Nonempty :=
    fun e he ↦ (mem_spaceBarrierHypergraph_edges_iff.mp (hM_sub he)).2
  let f : {e // e ∈ M} → V := fun x ↦ (hne x.1 x.2).choose
  have hf_inj : Function.Injective f := by
    intro x y hxy
    by_contra hne_xy
    have hval_ne : x.1 ≠ y.1 := fun h ↦ hne_xy (Subtype.ext h)
    have hdisj := hM_disj x.2 y.2 hval_ne
    have hx_mem : f x ∈ x.1 := (Finset.mem_inter.mp (hne x.1 x.2).choose_spec).1
    have hy_mem : f x ∈ y.1 := hxy ▸ (Finset.mem_inter.mp (hne y.1 y.2).choose_spec).1
    exact Finset.disjoint_left.mp hdisj hx_mem hy_mem
  have hf_sub : M.attach.image f ⊆ A := by
    intro v hv
    rcases Finset.mem_image.mp hv with ⟨x, _, rfl⟩
    exact (Finset.mem_inter.mp (hne x.1 x.2).choose_spec).2
  calc M.card = M.attach.card := M.card_attach.symm
    _ = (M.attach.image f).card := (Finset.card_image_of_injective _ hf_inj).symm
    _ ≤ A.card := Finset.card_le_card hf_sub

/-! ### Exact codegree and minimum `d`-degree formulas -/

/-- Bijection count of `k`-element vertex subsets containing `T` (of size `d ≤ k`) and disjoint
from `B` (when `Disjoint T B`). -/
private lemma card_powersetCard_filter_subset_disjoint {k d : ℕ} {V : Type*}
    [Fintype V] [DecidableEq V] (T B : Finset V) (hdk : d ≤ k) (hT : T.card = d)
    (hTB : Disjoint T B) :
    ((Finset.univ.powersetCard k).filter fun e ↦ T ⊆ e ∧ Disjoint e B).card =
      (Fintype.card V - d - B.card).choose (k - d) := by
  have hbij :
      ((Finset.univ.powersetCard k).filter fun e ↦ T ⊆ e ∧ Disjoint e B).card =
        ((Finset.univ \ (T ∪ B)).powersetCard (k - d)).card := by
    refine Finset.card_bij' (fun e _ ↦ e \ T) (fun S _ ↦ T ∪ S) ?_ ?_ ?_ ?_
    · intro e he
      rw [Finset.mem_filter, Finset.mem_powersetCard] at he
      rcases he with ⟨⟨_, he_card⟩, hTe, heB⟩
      rw [Finset.mem_powersetCard]
      refine ⟨fun x hx ↦ ?_, by rw [Finset.card_sdiff_of_subset hTe, he_card, hT]⟩
      rw [Finset.mem_sdiff] at hx
      rw [Finset.mem_sdiff, Finset.mem_union]
      exact ⟨Finset.mem_univ x, fun h ↦ h.elim hx.2 (Finset.disjoint_left.mp heB hx.1)⟩
    · intro S hS
      rw [Finset.mem_powersetCard] at hS
      rcases hS with ⟨hS_sub, hS_card⟩
      have hdisj_TS : Disjoint T S := Finset.disjoint_left.mpr fun x hxT hxS ↦
        (Finset.mem_sdiff.mp (hS_sub hxS)).2 (Finset.mem_union_left B hxT)
      have hdisj_SB : Disjoint S B := Finset.disjoint_left.mpr fun x hxS hxB ↦
        (Finset.mem_sdiff.mp (hS_sub hxS)).2 (Finset.mem_union_right T hxB)
      rw [Finset.mem_filter, Finset.mem_powersetCard]
      refine ⟨⟨Finset.subset_univ _, ?_⟩, Finset.subset_union_left,
        Finset.disjoint_union_left.mpr ⟨hTB, hdisj_SB⟩⟩
      rw [Finset.card_union_of_disjoint hdisj_TS, hT, hS_card]
      omega
    · intro e he
      exact Finset.union_sdiff_of_subset (Finset.mem_filter.mp he).2.1
    · intro S hS
      have hS_sub := (Finset.mem_powersetCard.mp hS).1
      have hdisj_TS : Disjoint T S := Finset.disjoint_left.mpr fun x hxT hxS ↦
        (Finset.mem_sdiff.mp (hS_sub hxS)).2 (Finset.mem_union_left B hxT)
      exact Finset.union_sdiff_cancel_left hdisj_TS
  rw [hbij, Finset.card_powersetCard, Finset.card_sdiff_of_subset (Finset.subset_univ _),
    Finset.card_univ, Finset.card_union_of_disjoint hTB, hT, Nat.sub_add_eq]

/-- Codegree of a `d`-element subset `T` disjoint from `A` in `spaceBarrierHypergraph k A`. -/
theorem spaceBarrierHypergraph_codegree_of_disjoint {k d : ℕ} {V : Type*}
    [Fintype V] [DecidableEq V] (A T : Finset V) (hdk : d ≤ k)
    (hT : T.card = d) (hdisj : Disjoint T A) :
    (spaceBarrierHypergraph k A).codegree T =
      (Fintype.card V - d).choose (k - d) - (Fintype.card V - d - A.card).choose (k - d) := by
  rw [TauCeti.UniformHypergraph.codegree_def, spaceBarrierHypergraph_edges]
  set allT := (Finset.univ.powersetCard k).filter (T ⊆ ·)
  have hcomm :
      ((Finset.univ.powersetCard k).filter (fun e ↦ (e ∩ A).Nonempty)).filter (T ⊆ ·) =
        allT.filter (fun e ↦ (e ∩ A).Nonempty) := by
    ext e
    simp only [allT, Finset.mem_filter]
    tauto
  rw [hcomm]
  have hpart := Finset.card_filter_add_card_filter_not (s := allT) (fun e ↦ (e ∩ A).Nonempty)
  have hall : allT.card = (Fintype.card V - d).choose (k - d) := by
    simpa [allT] using
      card_powersetCard_filter_subset_disjoint (k := k) T ∅ hdk hT (disjoint_empty_right T)
  have hneg :
      (allT.filter (fun e ↦ ¬ (e ∩ A).Nonempty)).card =
        (Fintype.card V - d - A.card).choose (k - d) := by
    have heq :
        allT.filter (fun e ↦ ¬ (e ∩ A).Nonempty) =
          (Finset.univ.powersetCard k).filter (fun e ↦ T ⊆ e ∧ Disjoint e A) := by
      ext e
      simp [allT, Finset.not_nonempty_iff_eq_empty, Finset.disjoint_iff_inter_eq_empty, and_assoc]
    rw [heq]
    exact card_powersetCard_filter_subset_disjoint T A hdk hT hdisj
  omega

/-- Codegree of a `d`-element subset `T` intersecting `A` in `spaceBarrierHypergraph k A`: every
`k`-subset containing `T` automatically intersects `A`. -/
theorem spaceBarrierHypergraph_codegree_of_not_disjoint {k d : ℕ} {V : Type*}
    [Fintype V] [DecidableEq V] (A T : Finset V) (hdk : d ≤ k)
    (hT : T.card = d) (hndisj : (T ∩ A).Nonempty) :
    (spaceBarrierHypergraph k A).codegree T = (Fintype.card V - d).choose (k - d) := by
  rw [TauCeti.UniformHypergraph.codegree_def, spaceBarrierHypergraph_edges]
  have heq :
      ((Finset.univ.powersetCard k).filter (fun e ↦ (e ∩ A).Nonempty)).filter (T ⊆ ·) =
        (Finset.univ.powersetCard k).filter (fun e ↦ T ⊆ e ∧ Disjoint e ∅) := by
    ext e
    simp only [Finset.mem_filter, Finset.disjoint_empty_right, and_true]
    refine ⟨fun h ↦ ⟨h.1.1, h.2⟩, fun h ↦ ⟨⟨h.1, ?_⟩, h.2⟩⟩
    exact hndisj.mono (Finset.inter_subset_inter_right h.2)
  rw [heq]
  simpa using card_powersetCard_filter_subset_disjoint (k := k) T ∅ hdk hT (disjoint_empty_right T)

/-- Exact minimum `d`-degree of `spaceBarrierHypergraph k A` when `|A| + d ≤ |V|`, attained by
`d`-element vertex subsets disjoint from `A`. -/
theorem spaceBarrierHypergraph_minCodegree {k d : ℕ} {V : Type*}
    [Fintype V] [DecidableEq V] (A : Finset V) (hdk : d ≤ k)
    (hAd : A.card + d ≤ Fintype.card V) :
    minCodegree (spaceBarrierHypergraph k A) d =
      (Fintype.card V - d).choose (k - d) - (Fintype.card V - d - A.card).choose (k - d) := by
  set m := (Fintype.card V - d).choose (k - d) - (Fintype.card V - d - A.card).choose (k - d)
  apply le_antisymm
  · have hcard : d ≤ (Finset.univ \ A).card := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ A), Finset.card_univ]
      omega
    obtain ⟨T, hT_sub, hT_card⟩ := Finset.exists_subset_card_eq hcard
    have hdisj : Disjoint T A := Finset.disjoint_left.mpr fun x hxT hxA ↦
      (Finset.mem_sdiff.mp (hT_sub hxT)).2 hxA
    calc minCodegree (spaceBarrierHypergraph k A) d
        ≤ (spaceBarrierHypergraph k A).codegree T :=
          minCodegree_le_codegree (spaceBarrierHypergraph k A) hT_card
      _ = m := spaceBarrierHypergraph_codegree_of_disjoint A T hdk hT_card hdisj
  · refine le_minCodegree_of_forall_le_codegree (by omega) fun T hT_card ↦ ?_
    by_cases hdisj : Disjoint T A
    · rw [spaceBarrierHypergraph_codegree_of_disjoint A T hdk hT_card hdisj]
    · have hndisj : (T ∩ A).Nonempty :=
        Finset.nonempty_iff_ne_empty.mpr (mt Finset.disjoint_iff_inter_eq_empty.mpr hdisj)
      rw [spaceBarrierHypergraph_codegree_of_not_disjoint A T hdk hT_card hndisj]
      exact Nat.sub_le _ _

/-! ### Asymptotic sharpness of `1 - (1 - 1 / k) ^ (k - d)` -/

/-- Lower bound `(n - r) ^ r ≤ n.choose r * r!` via falling factorials. -/
private lemma pow_sub_le_choose_mul_factorial (n r : ℕ) :
    (n - r) ^ r ≤ n.choose r * r.factorial := by
  rw [mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose]
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Nat.descFactorial_succ, pow_succ']
    have hsub : n - (r + 1) ≤ n - r := by omega
    exact Nat.mul_le_mul hsub ((Nat.pow_le_pow_left hsub r).trans ih)

/-- Upper bound `n.choose r * r! ≤ n ^ r` via falling factorials. -/
private lemma choose_mul_factorial_le_pow (n r : ℕ) :
    n.choose r * r.factorial ≤ n ^ r := by
  rw [mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose]
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Nat.descFactorial_succ, pow_succ']
    exact Nat.mul_le_mul (Nat.sub_le n r) ih

/-- Canonical vertex subset of `Fin (k * m)` of cardinality `m - 1` (for `1 ≤ k`), consisting of
the first `m - 1` indices. -/
def spaceBarrierFinSet (k m : ℕ) : Finset (Fin (k * m)) :=
  Finset.univ.filter fun i : Fin (k * m) ↦ (i : ℕ) < m - 1

/-- Definitional unfolding of `spaceBarrierFinSet`. -/
lemma spaceBarrierFinSet_def (k m : ℕ) :
    spaceBarrierFinSet k m = Finset.univ.filter fun i : Fin (k * m) ↦ (i : ℕ) < m - 1 := by rfl

/-- For `1 ≤ k`, `spaceBarrierFinSet k m` has cardinality `m - 1`. -/
@[simp]
lemma card_spaceBarrierFinSet {k : ℕ} (hk : 1 ≤ k) (m : ℕ) :
    (spaceBarrierFinSet k m).card = m - 1 := by
  have hle : m - 1 ≤ k * m := (Nat.sub_le m 1).trans (by simpa using Nat.mul_le_mul_right m hk)
  have heq : spaceBarrierFinSet k m = Finset.univ.map (Fin.castLEEmb hle) := by
    ext i
    simp only [spaceBarrierFinSet_def, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_map, Fin.castLEEmb_apply, Fin.ext_iff, Fin.val_castLE]
    exact ⟨fun hi ↦ ⟨⟨i.1, hi⟩, rfl⟩, fun ⟨j, hj⟩ ↦ hj ▸ j.2⟩
  rw [heq, Finset.card_map, Finset.card_univ, Fintype.card_fin]

/-- Normalized minimum `d`-degree convergence for the space-barrier hypergraph on `k * m`
vertices: as `m → ∞`, `minCodegree H d / ((k * m) ^ (k - d) / (k - d)!)` converges to
`1 - (1 - 1 / k) ^ (k - d)`. -/
theorem spaceBarrierHypergraph_minCodegree_tendsto {d k : ℕ} (hd : 1 ≤ d) (hdk : d ≤ k) :
    Tendsto
      (fun m : ℕ ↦
        (minCodegree (spaceBarrierHypergraph k (spaceBarrierFinSet k m)) d : ℝ) /
          (((k * m : ℕ) : ℝ) ^ (k - d) / ((k - d).factorial : ℝ)))
      atTop
      (nhds (1 - (1 - 1 / (k : ℝ)) ^ (k - d))) := by
  have hk : 1 ≤ k := hd.trans hdk
  rcases eq_or_lt_of_le hdk with rfl | hlt
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop (d + 1)] with m hm
    have hAd : (spaceBarrierFinSet d m).card + d ≤ Fintype.card (Fin (d * m)) := by
      rw [card_spaceBarrierFinSet hd, Fintype.card_fin]
      rcases eq_or_lt_of_le hd with rfl | hd2
      · omega
      · have h2m : 2 * m ≤ d * m := Nat.mul_le_mul_right m hd2
        omega
    have hmin := spaceBarrierHypergraph_minCodegree (d := d) (spaceBarrierFinSet d m) le_rfl hAd
    simp [hmin]
  · have hk2 : 2 ≤ k := by omega
    set r := k - d
    have h1m : Tendsto (fun m : ℕ ↦ 1 / (m : ℝ)) atTop (nhds 0) :=
      tendsto_one_div_atTop_nhds_zero_nat
    have h1km : Tendsto (fun m : ℕ ↦ 1 / ((k : ℝ) * (m : ℝ))) atTop (nhds 0) := by
      have hmul : Tendsto (fun m : ℕ ↦ (1 / (k : ℝ)) * (1 / (m : ℝ))) atTop
          (nhds ((1 / (k : ℝ)) * 0)) := h1m.const_mul _
      rw [mul_zero] at hmul
      exact hmul.congr fun m ↦ one_div_mul_one_div (k : ℝ) (m : ℝ)
    let lb : ℕ → ℝ := fun m ↦
      (1 - 1 / (m : ℝ)) ^ r - (1 - 1 / (k : ℝ) + 1 / ((k : ℝ) * (m : ℝ))) ^ r
    let ub : ℕ → ℝ := fun m ↦
      1 - (1 - 1 / (m : ℝ) - 1 / (k : ℝ) + 1 / ((k : ℝ) * (m : ℝ))) ^ r
    have hlb_lim : Tendsto lb atTop (nhds (1 - (1 - 1 / (k : ℝ)) ^ r)) := by
      have t1 : Tendsto (fun m : ℕ ↦ (1 - 1 / (m : ℝ)) ^ r) atTop (nhds 1) := by
        simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub h1m).pow r
      have t2 : Tendsto (fun m : ℕ ↦ (1 - 1 / (k : ℝ) + 1 / ((k : ℝ) * (m : ℝ))) ^ r) atTop
          (nhds ((1 - 1 / (k : ℝ)) ^ r)) := by
        simpa using ((tendsto_const_nhds (x := 1 - 1 / (k : ℝ))).add h1km).pow r
      exact t1.sub t2
    have hub_lim : Tendsto ub atTop (nhds (1 - (1 - 1 / (k : ℝ)) ^ r)) := by
      have t2 : Tendsto
          (fun m : ℕ ↦ (1 - 1 / (m : ℝ) - 1 / (k : ℝ) + 1 / ((k : ℝ) * (m : ℝ))) ^ r) atTop
          (nhds ((1 - 1 / (k : ℝ)) ^ r)) := by
        have hinner := (((tendsto_const_nhds (x := (1 : ℝ))).sub h1m).sub
          (tendsto_const_nhds (x := 1 / (k : ℝ)))).add h1km
        simpa [sub_zero, add_zero] using hinner.pow r
      exact (tendsto_const_nhds (x := (1 : ℝ))).sub t2
    let ratio : ℕ → ℝ := fun m ↦
      (minCodegree (spaceBarrierHypergraph k (spaceBarrierFinSet k m)) d : ℝ) /
        (((k * m : ℕ) : ℝ) ^ r / (r.factorial : ℝ))
    have hbounds : ∀ m : ℕ, k + 1 ≤ m → lb m ≤ ratio m ∧ ratio m ≤ ub m := by
      intro m hm
      have hm1 : 1 ≤ m := by omega
      have h2m : 2 * m ≤ k * m := Nat.mul_le_mul_right m hk2
      have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
      have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
      set N : ℝ := ((k * m : ℕ) : ℝ)
      have hn_pos : 0 < N := by positivity
      have hAd : (spaceBarrierFinSet k m).card + d ≤ Fintype.card (Fin (k * m)) := by
        rw [card_spaceBarrierFinSet hk, Fintype.card_fin]; omega
      have hmin := spaceBarrierHypergraph_minCodegree (d := d) (spaceBarrierFinSet k m) hdk hAd
      rw [card_spaceBarrierFinSet hk, Fintype.card_fin] at hmin
      set a := (k * m - d).choose r
      set b := (k * m - d - (m - 1)).choose r
      have hba : b ≤ a := Nat.choose_le_choose r (Nat.sub_le _ _)
      have hkn : k ≤ k * m := by omega
      have hmn : m - 1 ≤ k * m := by omega
      have hkmn : k + (m - 1) ≤ k * m := by omega
      set c : ℝ := (minCodegree (spaceBarrierHypergraph k (spaceBarrierFinSet k m)) d : ℝ)
      have hc : c = (a : ℝ) - (b : ℝ) := by dsimp only [c]; rw [hmin, Nat.cast_sub hba]
      have hratio_eq : c * (r.factorial : ℝ) / (N ^ r) = ratio m :=
        (div_div_eq_mul_div _ _ _).symm
      constructor
      · have ha_lb : (N - (k : ℝ)) ^ r ≤ (a : ℝ) * (r.factorial : ℝ) := by
          have hsub_eq : k * m - d - r = k * m - k := by omega
          have hnat : (k * m - k) ^ r ≤ a * r.factorial := by
            simpa [a, hsub_eq] using pow_sub_le_choose_mul_factorial (k * m - d) r
          rw [← Nat.cast_sub hkn]; exact_mod_cast hnat
        have hb_ub : (b : ℝ) * (r.factorial : ℝ) ≤ (N - (m : ℝ) + 1) ^ r := by
          have hnat : b * r.factorial ≤ (k * m - (m - 1)) ^ r :=
            (choose_mul_factorial_le_pow _ r).trans (Nat.pow_le_pow_left (by omega) r)
          have hcast : ((k * m - (m - 1) : ℕ) : ℝ) = N - (m : ℝ) + 1 := by
            rw [Nat.cast_sub hmn, Nat.cast_sub hm1, Nat.cast_one]; ring
          rw [← hcast]; exact_mod_cast hnat
        have hnum : (N - (k : ℝ)) ^ r - (N - (m : ℝ) + 1) ^ r ≤ c * (r.factorial : ℝ) := by
          rw [hc, sub_mul]; linarith
        have hdiv := div_le_div_of_nonneg_right hnum (pow_nonneg hn_pos.le r)
        have hlhs_eq : ((N - (k : ℝ)) ^ r - (N - (m : ℝ) + 1) ^ r) / (N ^ r) = lb m := by
          simp only [lb, N, sub_div, ← div_pow, Nat.cast_mul]
          congr 1 <;> congr 1 <;> field_simp [hk_pos.ne', hm_pos.ne']
        rwa [hlhs_eq, hratio_eq] at hdiv
      · have ha_ub : (a : ℝ) * (r.factorial : ℝ) ≤ N ^ r := by
          dsimp only [N]
          exact_mod_cast
            (choose_mul_factorial_le_pow _ r).trans (Nat.pow_le_pow_left (Nat.sub_le _ _) r)
        have hb_lb : (N - (k : ℝ) - (m : ℝ) + 1) ^ r ≤ (b : ℝ) * (r.factorial : ℝ) := by
          have hsub_eq : k * m - d - (m - 1) - r = k * m - (k + (m - 1)) := by omega
          have hnat : (k * m - (k + (m - 1))) ^ r ≤ b * r.factorial := by
            simpa [b, hsub_eq] using pow_sub_le_choose_mul_factorial (k * m - d - (m - 1)) r
          have hcast : ((k * m - (k + (m - 1)) : ℕ) : ℝ) = N - (k : ℝ) - (m : ℝ) + 1 := by
            rw [Nat.cast_sub hkmn, Nat.cast_add, Nat.cast_sub hm1, Nat.cast_one]; ring
          rw [← hcast]; exact_mod_cast hnat
        have hnum : c * (r.factorial : ℝ) ≤ N ^ r - (N - (k : ℝ) - (m : ℝ) + 1) ^ r := by
          rw [hc, sub_mul]; linarith
        have hdiv := div_le_div_of_nonneg_right hnum (pow_nonneg hn_pos.le r)
        have hrhs_eq : (N ^ r - (N - (k : ℝ) - (m : ℝ) + 1) ^ r) / (N ^ r) = ub m := by
          rw [sub_div, div_self (pow_ne_zero r hn_pos.ne'), ← div_pow]
          simp only [ub, N, Nat.cast_mul]
          congr 1; congr 1
          field_simp [hk_pos.ne', hm_pos.ne']
        rwa [hratio_eq, hrhs_eq] at hdiv
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlb_lim hub_lim ?_ ?_
    · filter_upwards [eventually_ge_atTop (k + 1)] with m hm using (hbounds m hm).1
    · filter_upwards [eventually_ge_atTop (k + 1)] with m hm using (hbounds m hm).2

/-- **Asymptotic sharpness of the fractional matching `d`-degree threshold**: for every
`1 ≤ d ≤ k` and `ε > 0`, for all sufficiently large `m`, there exists a `k`-uniform hypergraph on
`Fin (k * m)` with no perfect fractional matching and minimum `d`-degree at least
`(1 - (1 - 1 / k) ^ (k - d) - ε) * ((k * m) ^ (k - d) / (k - d)!)`. -/
theorem spaceBarrierHypergraph_asymptotic_sharpness {d k : ℕ} (hd : 1 ≤ d) (hdk : d ≤ k)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ m : ℕ, N ≤ m →
      ∃ H : TauCeti.UniformHypergraph k (Fin (k * m)),
        ¬ HasPerfectFracMatching H ∧
        (1 - (1 - 1 / (k : ℝ)) ^ (k - d) - ε) *
            (((k * m : ℕ) : ℝ) ^ (k - d) / ((k - d).factorial : ℝ)) ≤
          (minCodegree H d : ℝ) := by
  have hk : 1 ≤ k := hd.trans hdk
  have hlim := spaceBarrierHypergraph_minCodegree_tendsto hd hdk
  have hev : ∀ᶠ m : ℕ in atTop,
      1 - (1 - 1 / (k : ℝ)) ^ (k - d) - ε ≤
        (minCodegree (spaceBarrierHypergraph k (spaceBarrierFinSet k m)) d : ℝ) /
          (((k * m : ℕ) : ℝ) ^ (k - d) / ((k - d).factorial : ℝ)) :=
    hlim.eventually (Ici_mem_nhds (by linarith))
  rw [eventually_atTop] at hev
  obtain ⟨N₀, hN₀⟩ := hev
  refine ⟨max N₀ 1, fun m hm ↦ ?_⟩
  have hm0 : N₀ ≤ m := (le_max_left N₀ 1).trans hm
  have hm1 : 1 ≤ m := (le_max_right N₀ 1).trans hm
  refine ⟨spaceBarrierHypergraph k (spaceBarrierFinSet k m), ?_, ?_⟩
  · refine spaceBarrierHypergraph_not_hasPerfectFracMatching _ ?_
    rw [card_spaceBarrierFinSet hk, Fintype.card_fin, Nat.cast_mul, Nat.cast_sub hm1, Nat.cast_one]
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
    rw [mul_div_cancel_left₀ _ hk_pos.ne']
    linarith
  · have hscale_pos :
        0 < (((k * m : ℕ) : ℝ) ^ (k - d) / ((k - d).factorial : ℝ)) := by
      have hn_pos : (0 : ℝ) < ((k * m : ℕ) : ℝ) :=
        Nat.cast_pos.mpr (Nat.mul_pos (by omega) (by omega))
      have hfac_pos : (0 : ℝ) < ((k - d).factorial : ℝ) :=
        Nat.cast_pos.mpr (Nat.factorial_pos _)
      positivity
    exact (le_div_iff₀ hscale_pos).mp (hN₀ m hm0)

end Papers.arxiv_2610_10380
