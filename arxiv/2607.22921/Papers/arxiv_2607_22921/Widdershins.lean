module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robert Brignall, "Hereditary pattern-free
   classes are not always 2-wqo", arXiv:2607.22921 (v1), https://arxiv.org/abs/2607.22921v1.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_2607_22921.Defs
public import Mathlib.Data.Set.Card
public import Mathlib.Order.Interval.Set.OrdConnected

/-!
# Order-Adjacency, Interval Expansion, and Neighborhood Nesting in $W_\infty$

Formalizes the structural lemmas on $W_\infty$ (`arXiv:2607.22921v1`, Section 2):

1. **Order-adjacency characterization**: alternating characterization of adjacency in
   `widdershinsGraph` relative to the canonical linear order $\prec$ and covering relation
   `· ⋖ ·`.
2. **Interval expansion $I^+$ and $I^{+t}$**: `WiddershinsVertex.intervalExpand`,
   `WiddershinsVertex.intervalExpandIter`, preservation of `Set.OrdConnected` and finiteness,
   closed-interval formulas, cardinality bounds for
   `intervalExpandIter 3 (Set.Icc a b) \ Set.Icc a b` in each part, and extraction of an interior
   non-consecutive witness `exists_mem_Ioo_not_covBy`.
3. **Distinguishing vertices & neighborhood nesting**: `mem_intervalExpand_of_adj_xor` and
   inclusion chains for neighborhoods when $p + 2 \le q$.

## Main declarations

- **Order-adjacency**: `Papers.arxiv_2607_22921.widdershinsGraph_adj_iff_of_lt`,
  `Papers.arxiv_2607_22921.widdershinsGraph_adj_iff_of_covBy`,
  `Papers.arxiv_2607_22921.widdershinsGraph_adj_iff_of_lt_of_not_covBy`.
- **Interval expansion**: `Papers.arxiv_2607_22921.WiddershinsVertex.ImmediatelyPrecedes`,
  `Papers.arxiv_2607_22921.WiddershinsVertex.ImmediatelySucceeds`,
  `Papers.arxiv_2607_22921.WiddershinsVertex.intervalExpand`,
  `Papers.arxiv_2607_22921.WiddershinsVertex.intervalExpandIter`,
  `Papers.arxiv_2607_22921.WiddershinsVertex.mem_intervalExpand_iff_of_ordConnected`,
  `Papers.arxiv_2607_22921.WiddershinsVertex.ordConnected_intervalExpand`,
  `Papers.arxiv_2607_22921.WiddershinsVertex.ordConnected_intervalExpandIter`,
  `Papers.arxiv_2607_22921.WiddershinsVertex.intervalExpand_Icc`,
  `Papers.arxiv_2607_22921.WiddershinsVertex.intervalExpandIter_Icc`,
  `Papers.arxiv_2607_22921.WiddershinsVertex.ncard_uSet_inter_intervalExpandIter_three_sdiff_Icc`,
  `Papers.arxiv_2607_22921.WiddershinsVertex.ncard_vSet_inter_intervalExpandIter_three_sdiff_Icc`,
  `Papers.arxiv_2607_22921.WiddershinsVertex.exists_mem_Ioo_not_covBy`.
- **Distinguishing & nesting**: `Papers.arxiv_2607_22921.mem_intervalExpand_of_adj_xor`,
  `Papers.arxiv_2607_22921.widdershinsGraph_neighborSet_v_inter_uSet_subset`,
  `Papers.arxiv_2607_22921.widdershinsGraph_neighborSet_u_inter_vSet_subset`,
  `Papers.arxiv_2607_22921.widdershinsGraph_neighborSet_inter_uSet_subset_of_lt_lt`,
  `Papers.arxiv_2607_22921.widdershinsGraph_neighborSet_inter_vSet_subset_of_lt_lt`.

## Source correspondence

Corresponds to `2wqo-pattern.tex` (`arXiv:2607.22921v1`):
- Lines 284–292: `widdershinsGraph_adj_iff_of_lt`,
  `widdershinsGraph_adj_iff_of_covBy`, `widdershinsGraph_adj_iff_of_lt_of_not_covBy`.
- Lines 294–297 ($I^+$, $I^{+t}$, distinguishing property): `WiddershinsVertex.intervalExpand`,
  `WiddershinsVertex.intervalExpandIter`, `mem_intervalExpand_of_adj_xor`.
- Lines 315–322 (neighborhood inclusions for $p + 2 \le q$):
  `widdershinsGraph_neighborSet_v_inter_uSet_subset`,
  `widdershinsGraph_neighborSet_u_inter_vSet_subset`,
  `widdershinsGraph_neighborSet_inter_uSet_subset_of_lt_lt`,
  `widdershinsGraph_neighborSet_inter_vSet_subset_of_lt_lt`.
- Lines 349–360 (outside-$I$ bound for $I^{+3}$ and interior non-consecutive witness):
  `WiddershinsVertex.ncard_uSet_inter_intervalExpandIter_three_sdiff_Icc`,
  `WiddershinsVertex.ncard_vSet_inter_intervalExpandIter_three_sdiff_Icc`,
  `WiddershinsVertex.exists_mem_Ioo_not_covBy`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2607_22921

open SimpleGraph

/-! ### 1. Alternating Order-Adjacency Characterization -/

section OrderAdjacency

/-- Alternating order-adjacency characterization of `widdershinsGraph`: for `x < y`, `x` and `y`
are adjacent if and only if `y ∈ uSet` when `x ⋖ y`, and `y ∈ vSet` otherwise. -/
theorem widdershinsGraph_adj_iff_of_lt {x y : WiddershinsVertex} (hxy : x < y) :
    widdershinsGraph.Adj x y ↔
      if x ⋖ y then y ∈ WiddershinsVertex.uSet else y ∈ WiddershinsVertex.vSet := by
  cases x with
  | u i =>
    cases y with
    | u j =>
      have hncov : ¬ WiddershinsVertex.u i ⋖ WiddershinsVertex.u j := by
        intro hcov
        exact absurd ((WiddershinsVertex.not_same_part_of_covBy hcov).1.mp
          (WiddershinsVertex.u_mem_uSet i)) (WiddershinsVertex.u_notMem_vSet j)
      simp [hncov]
    | v j =>
      rw [WiddershinsVertex.u_lt_v_iff] at hxy
      rw [widdershinsGraph_adj_u_v_iff_nat]
      by_cases hcov : WiddershinsVertex.u i ⋖ WiddershinsVertex.v j
      · have hjeq : (j : ℕ) = (i : ℕ) + 1 := by
          rw [WiddershinsVertex.covBy_iff_rank_eq_add_one, WiddershinsVertex.rank_v,
            WiddershinsVertex.rank_u] at hcov
          have hi : 1 ≤ (i : ℕ) := i.pos
          have hj : 1 ≤ (j : ℕ) := j.pos
          omega
        simp only [hcov, ↓reduceIte, WiddershinsVertex.v_notMem_uSet, iff_false]
        rintro (rfl | hle)
        · exact (lt_irrefl i hxy).elim
        · omega
      · have hij : (i : ℕ) < (j : ℕ) := (PNat.coe_lt_coe i j).mpr hxy
        have hjge : (i : ℕ) + 2 ≤ (j : ℕ) := by
          rw [WiddershinsVertex.covBy_iff_rank_eq_add_one, WiddershinsVertex.rank_v,
            WiddershinsVertex.rank_u] at hcov
          have hi : 1 ≤ (i : ℕ) := i.pos
          have hj : 1 ≤ (j : ℕ) := j.pos
          omega
        simp [hcov, hjge]
  | v i =>
    cases y with
    | u j =>
      rw [WiddershinsVertex.v_lt_u_iff] at hxy
      rw [widdershinsGraph_adj_v_u_iff_nat]
      by_cases hcov : WiddershinsVertex.v i ⋖ WiddershinsVertex.u j
      · have hij : j = i := by
          rw [WiddershinsVertex.covBy_iff_rank_eq_add_one, WiddershinsVertex.rank_u,
            WiddershinsVertex.rank_v] at hcov
          have hi : 1 ≤ (i : ℕ) := i.pos
          have hj : 1 ≤ (j : ℕ) := j.pos
          exact PNat.coe_inj.mp (by omega)
        subst hij
        simp [hcov]
      · have hij : (i : ℕ) < (j : ℕ) := by
          rw [WiddershinsVertex.covBy_iff_rank_eq_add_one, WiddershinsVertex.rank_u,
            WiddershinsVertex.rank_v] at hcov
          have hi : 1 ≤ (i : ℕ) := i.pos
          have hj : 1 ≤ (j : ℕ) := j.pos
          have hle : (i : ℕ) ≤ (j : ℕ) := (PNat.coe_le_coe i j).mpr hxy
          omega
        simp only [hcov, ↓reduceIte, WiddershinsVertex.u_notMem_vSet, iff_false]
        rintro (rfl | hle)
        · exact (lt_irrefl _ hij).elim
        · omega
    | v j =>
      rw [WiddershinsVertex.v_lt_v_iff] at hxy
      have hncov : ¬ WiddershinsVertex.v i ⋖ WiddershinsVertex.v j := by
        intro hcov
        exact absurd ((WiddershinsVertex.not_same_part_of_covBy hcov).2.mp
          (WiddershinsVertex.v_mem_vSet i)) (WiddershinsVertex.v_notMem_uSet j)
      simp [hncov, hxy.ne]

/-- For consecutive vertices `x ⋖ y`, `x` and `y` are adjacent in `widdershinsGraph` if and only if
`y ∈ WiddershinsVertex.uSet`. -/
theorem widdershinsGraph_adj_iff_of_covBy {x y : WiddershinsVertex} (hcov : x ⋖ y) :
    widdershinsGraph.Adj x y ↔ y ∈ WiddershinsVertex.uSet := by
  simpa [hcov] using widdershinsGraph_adj_iff_of_lt hcov.lt

/-- For non-consecutive ordered vertices `x < y` (`¬ x ⋖ y`), `x` and `y` are adjacent in
`widdershinsGraph` if and only if `y ∈ WiddershinsVertex.vSet`. -/
theorem widdershinsGraph_adj_iff_of_lt_of_not_covBy {x y : WiddershinsVertex} (hxy : x < y)
    (hncov : ¬ x ⋖ y) :
    widdershinsGraph.Adj x y ↔ y ∈ WiddershinsVertex.vSet := by
  simpa [hncov] using widdershinsGraph_adj_iff_of_lt hxy

end OrderAdjacency

/-! ### 2. Interval Expansion $I^+$, $I^{+t}$, and Interior Witness Extraction -/

namespace WiddershinsVertex

section IntervalExpansion

/-- `w` immediately precedes the set `I` under $\prec$ if `w` is strictly less than every element
of `I` and `w ⋖ x` for some `x ∈ I`. -/
def ImmediatelyPrecedes (I : Set WiddershinsVertex) (w : WiddershinsVertex) : Prop :=
  (∀ x ∈ I, w < x) ∧ ∃ x ∈ I, w ⋖ x

/-- Definitional unfolding of `WiddershinsVertex.ImmediatelyPrecedes`. -/
lemma immediatelyPrecedes_def (I : Set WiddershinsVertex) (w : WiddershinsVertex) :
    ImmediatelyPrecedes I w = ((∀ x ∈ I, w < x) ∧ ∃ x ∈ I, w ⋖ x) := rfl

/-- Logical characterization of `WiddershinsVertex.ImmediatelyPrecedes`. -/
lemma immediatelyPrecedes_iff {I : Set WiddershinsVertex} {w : WiddershinsVertex} :
    ImmediatelyPrecedes I w ↔ (∀ x ∈ I, w < x) ∧ ∃ x ∈ I, w ⋖ x := Iff.rfl

/-- `w` immediately succeeds the set `I` under $\prec$ if every element of `I` is strictly less
than `w` and `x ⋖ w` for some `x ∈ I`. -/
def ImmediatelySucceeds (I : Set WiddershinsVertex) (w : WiddershinsVertex) : Prop :=
  (∀ x ∈ I, x < w) ∧ ∃ x ∈ I, x ⋖ w

/-- Definitional unfolding of `WiddershinsVertex.ImmediatelySucceeds`. -/
lemma immediatelySucceeds_def (I : Set WiddershinsVertex) (w : WiddershinsVertex) :
    ImmediatelySucceeds I w = ((∀ x ∈ I, x < w) ∧ ∃ x ∈ I, x ⋖ w) := rfl

/-- Logical characterization of `WiddershinsVertex.ImmediatelySucceeds`. -/
lemma immediatelySucceeds_iff {I : Set WiddershinsVertex} {w : WiddershinsVertex} :
    ImmediatelySucceeds I w ↔ (∀ x ∈ I, x < w) ∧ ∃ x ∈ I, x ⋖ w := Iff.rfl

/-- Single-step interval expansion $I^+$ obtained by adjoining the vertices (when they exist) that
immediately precede and succeed `I` in $\prec$. -/
def intervalExpand (I : Set WiddershinsVertex) : Set WiddershinsVertex :=
  I ∪ {w | ImmediatelyPrecedes I w} ∪ {w | ImmediatelySucceeds I w}

/-- Definitional unfolding of `WiddershinsVertex.intervalExpand`. -/
lemma intervalExpand_def (I : Set WiddershinsVertex) :
    intervalExpand I = I ∪ {w | ImmediatelyPrecedes I w} ∪ {w | ImmediatelySucceeds I w} := rfl

/-- Membership characterization of `WiddershinsVertex.intervalExpand`. -/
lemma mem_intervalExpand_iff {I : Set WiddershinsVertex} {w : WiddershinsVertex} :
    w ∈ intervalExpand I ↔ w ∈ I ∨ ImmediatelyPrecedes I w ∨ ImmediatelySucceeds I w := by
  simp only [intervalExpand_def, Set.mem_union, Set.mem_ofPred_eq, or_assoc]

/-- Iterated interval expansion $I^{+t}$ obtained by applying `intervalExpand` `t` times. -/
def intervalExpandIter (t : ℕ) (I : Set WiddershinsVertex) : Set WiddershinsVertex :=
  intervalExpand^[t] I

/-- Definitional unfolding of `WiddershinsVertex.intervalExpandIter`. -/
lemma intervalExpandIter_def (t : ℕ) (I : Set WiddershinsVertex) :
    intervalExpandIter t I = intervalExpand^[t] I := rfl

@[simp]
lemma intervalExpandIter_zero (I : Set WiddershinsVertex) : intervalExpandIter 0 I = I := rfl

/-- One-step recurrence for `WiddershinsVertex.intervalExpandIter`. -/
lemma intervalExpandIter_succ_apply (t : ℕ) (I : Set WiddershinsVertex) :
    intervalExpandIter (t + 1) I = intervalExpand (intervalExpandIter t I) :=
  Function.iterate_succ_apply' intervalExpand t I

/-- Every set `I` is contained in `intervalExpand I`. -/
theorem subset_intervalExpand (I : Set WiddershinsVertex) : I ⊆ intervalExpand I :=
  fun _ hw ↦ mem_intervalExpand_iff.mpr (Or.inl hw)

/-- Every set `I` is contained in `intervalExpandIter t I`. -/
theorem subset_intervalExpandIter (t : ℕ) (I : Set WiddershinsVertex) :
    I ⊆ intervalExpandIter t I := by
  induction t with
  | zero => exact Set.Subset.rfl
  | succ t ih =>
    rw [intervalExpandIter_succ_apply]
    exact ih.trans (subset_intervalExpand _)

private lemma subsingleton_immediatelyPrecedes (I : Set WiddershinsVertex) :
    Set.Subsingleton {w | ImmediatelyPrecedes I w} := by
  intro w₁ hw₁ w₂ hw₂
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · obtain ⟨x, hx, hcov⟩ := hw₁.2
    exact hcov.2 hlt (hw₂.1 x hx)
  · obtain ⟨x, hx, hcov⟩ := hw₂.2
    exact hcov.2 hlt (hw₁.1 x hx)

private lemma subsingleton_immediatelySucceeds (I : Set WiddershinsVertex) :
    Set.Subsingleton {w | ImmediatelySucceeds I w} := by
  intro w₁ hw₁ w₂ hw₂
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · obtain ⟨x, hx, hcov⟩ := hw₂.2
    exact hcov.2 (hw₁.1 x hx) hlt
  · obtain ⟨x, hx, hcov⟩ := hw₁.2
    exact hcov.2 (hw₂.1 x hx) hlt

/-- For an order-connected set `I`, `w ∈ intervalExpand I` if and only if `w ∈ I` or `w` is
consecutive to some vertex of `I`. -/
theorem mem_intervalExpand_iff_of_ordConnected {I : Set WiddershinsVertex} (hI : I.OrdConnected)
    {w : WiddershinsVertex} :
    w ∈ intervalExpand I ↔ w ∈ I ∨ ∃ x ∈ I, w ⋖ x ∨ x ⋖ w := by
  rw [mem_intervalExpand_iff]
  constructor
  · rintro (hw | hpre | hsuc)
    · exact Or.inl hw
    · obtain ⟨x, hx, hcov⟩ := hpre.2
      exact Or.inr ⟨x, hx, Or.inl hcov⟩
    · obtain ⟨x, hx, hcov⟩ := hsuc.2
      exact Or.inr ⟨x, hx, Or.inr hcov⟩
  · rintro (hw | ⟨x, hx, hcov | hcov⟩)
    · exact Or.inl hw
    · by_cases hwI : w ∈ I
      · exact Or.inl hwI
      · refine Or.inr (Or.inl ⟨fun y hy ↦ ?_, x, hx, hcov⟩)
        rcases lt_trichotomy w y with hwy | rfl | hyw
        · exact hwy
        · exact absurd hy hwI
        · exact absurd (hI.out hy hx ⟨hyw.le, hcov.le⟩) hwI
    · by_cases hwI : w ∈ I
      · exact Or.inl hwI
      · refine Or.inr (Or.inr ⟨fun y hy ↦ ?_, x, hx, hcov⟩)
        rcases lt_trichotomy y w with hyw | rfl | hwy
        · exact hyw
        · exact absurd hy hwI
        · exact absurd (hI.out hx hy ⟨hcov.le, hwy.le⟩) hwI

/-- `intervalExpand` preserves order-connectedness (`Set.OrdConnected`). -/
theorem ordConnected_intervalExpand {I : Set WiddershinsVertex} (hI : I.OrdConnected) :
    (intervalExpand I).OrdConnected := by
  refine Set.ordConnected_of_Ioo fun a ha b hb hab z ⟨haz, hzb⟩ ↦ ?_
  have hzI : z ∈ I := by
    rw [mem_intervalExpand_iff] at ha hb
    rcases ha with haI | haPre | haSuc
    · rcases hb with hbI | hbPre | hbSuc
      · exact hI.out haI hbI ⟨haz.le, hzb.le⟩
      · exact absurd hab (lt_asymm (hbPre.1 a haI))
      · obtain ⟨x, hx, hcov⟩ := hbSuc.2
        exact hI.out haI hx ⟨haz.le, hcov.le_of_lt hzb⟩
    · obtain ⟨x₁, hx₁, hcov₁⟩ := haPre.2
      have hx₁z : x₁ ≤ z := hcov₁.ge_of_gt haz
      rcases hb with hbI | hbPre | hbSuc
      · exact hI.out hx₁ hbI ⟨hx₁z, hzb.le⟩
      · exact absurd (hbPre.1 x₁ hx₁) (hx₁z.trans_lt hzb).not_gt
      · obtain ⟨x₂, hx₂, hcov₂⟩ := hbSuc.2
        exact hI.out hx₁ hx₂ ⟨hx₁z, hcov₂.le_of_lt hzb⟩
    · rcases hb with hbI | hbPre | hbSuc
      · exact absurd (haSuc.1 b hbI) hab.not_gt
      · obtain ⟨x, hx, _⟩ := hbPre.2
        exact absurd ((haSuc.1 x hx).trans hab) (hbPre.1 x hx).asymm
      · exact absurd (subsingleton_immediatelySucceeds I haSuc hbSuc) hab.ne
  exact subset_intervalExpand I hzI

/-- `intervalExpandIter t` preserves order-connectedness (`Set.OrdConnected`). -/
theorem ordConnected_intervalExpandIter (t : ℕ) {I : Set WiddershinsVertex} (hI : I.OrdConnected) :
    (intervalExpandIter t I).OrdConnected := by
  induction t with
  | zero => exact hI
  | succ t ih =>
    rw [intervalExpandIter_succ_apply]
    exact ordConnected_intervalExpand ih

/-- Exact closed-interval formula for `intervalExpand (Set.Icc a b)` when `a ≤ b`. -/
theorem intervalExpand_Icc {a b : WiddershinsVertex} (hab : a ≤ b) :
    intervalExpand (Set.Icc a b) = Set.Icc (ofRank (a.rank - 1)) (ofRank (b.rank + 1)) := by
  rw [le_iff_rank_le] at hab
  ext w
  rw [mem_intervalExpand_iff_of_ordConnected Set.ordConnected_Icc]
  simp only [Set.mem_Icc, le_iff_rank_le, rank_ofRank, Nat.sub_le_iff_le_add]
  constructor
  · rintro (⟨haw, hwb⟩ | ⟨x, ⟨hax, hxb⟩, hcov | hcov⟩)
    · omega
    · rw [covBy_iff_rank_eq_add_one] at hcov
      omega
    · rw [covBy_iff_rank_eq_add_one] at hcov
      omega
  · rintro ⟨hw_lo, hw_hi⟩
    by_cases hwin : a.rank ≤ w.rank ∧ w.rank ≤ b.rank
    · exact Or.inl hwin
    · rcases lt_or_ge w.rank a.rank with hwa | haw
      · refine Or.inr ⟨a, ⟨le_rfl, hab⟩, Or.inl ?_⟩
        rw [covBy_iff_rank_eq_add_one]
        omega
      · have hbw : b.rank < w.rank := by omega
        refine Or.inr ⟨b, ⟨hab, le_rfl⟩, Or.inr ?_⟩
        rw [covBy_iff_rank_eq_add_one]
        omega

/-- Exact closed-interval formula for `intervalExpandIter t (Set.Icc a b)` when `a ≤ b`. -/
theorem intervalExpandIter_Icc (t : ℕ) {a b : WiddershinsVertex} (hab : a ≤ b) :
    intervalExpandIter t (Set.Icc a b) = Set.Icc (ofRank (a.rank - t)) (ofRank (b.rank + t)) := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [intervalExpandIter_succ_apply, ih]
    have hle : ofRank (a.rank - t) ≤ ofRank (b.rank + t) := by
      rw [le_iff_rank_le, rank_ofRank, rank_ofRank]
      rw [le_iff_rank_le] at hab
      omega
    rw [intervalExpand_Icc hle, rank_ofRank, rank_ofRank]
    have hsub : a.rank - t - 1 = a.rank - (t + 1) := by omega
    have hadd : b.rank + t + 1 = b.rank + (t + 1) := by omega
    rw [hsub, hadd]

/-- Every closed interval `Set.Icc a b` in `WiddershinsVertex` is finite. -/
theorem finite_Icc (a b : WiddershinsVertex) : (Set.Icc a b).Finite := by
  refine ((Finset.range (b.rank + 1)).finite_toSet.preimage rank_injective.injOn).subset ?_
  intro x hx
  simp only [Set.mem_preimage, Finset.mem_coe, Finset.mem_range, Nat.lt_succ_iff]
  exact (le_iff_rank_le).mp hx.2

/-- `intervalExpand` preserves finiteness. -/
theorem finite_intervalExpand {I : Set WiddershinsVertex} (hI : I.Finite) :
    (intervalExpand I).Finite := by
  rw [intervalExpand_def]
  exact (hI.union (subsingleton_immediatelyPrecedes I).finite).union
    (subsingleton_immediatelySucceeds I).finite

/-- `intervalExpandIter t` preserves finiteness. -/
theorem finite_intervalExpandIter (t : ℕ) {I : Set WiddershinsVertex} (hI : I.Finite) :
    (intervalExpandIter t I).Finite := by
  induction t with
  | zero => exact hI
  | succ t ih =>
    rw [intervalExpandIter_succ_apply]
    exact finite_intervalExpand ih

private lemma ncard_nat_interval_three_mod_two_le (lo r : ℕ) (hr : r < 2) :
    ({n : ℕ | lo ≤ n ∧ n ≤ lo + 2 ∧ n % 2 = r}).ncard ≤ 2 := by
  by_cases hpar : lo % 2 = r
  · have hsub : {n : ℕ | lo ≤ n ∧ n ≤ lo + 2 ∧ n % 2 = r} ⊆ ({lo, lo + 2} : Set ℕ) := by
      intro n hn
      simp only [Set.mem_ofPred_eq] at hn
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
      omega
    exact (Set.ncard_le_ncard hsub (by simp)).trans (Set.ncard_insert_le _ _ |>.trans (by simp))
  · have hsub : {n : ℕ | lo ≤ n ∧ n ≤ lo + 2 ∧ n % 2 = r} ⊆ ({lo + 1} : Set ℕ) := by
      intro n hn
      simp only [Set.mem_ofPred_eq] at hn
      simp only [Set.mem_singleton_iff]
      omega
    exact (Set.ncard_le_ncard hsub (by simp)).trans (by simp)

private lemma ncard_part_inter_intervalExpandIter_three_sdiff_Icc_le
    {P : Set WiddershinsVertex} {r : ℕ} (hr : r < 2)
    (hP : ∀ x : WiddershinsVertex, x ∈ P ↔ x.rank % 2 = r)
    {a b : WiddershinsVertex} (hab : a ≤ b) :
    (P ∩ (intervalExpandIter 3 (Set.Icc a b) \ Set.Icc a b)).ncard ≤ 4 := by
  let L : Set ℕ := {n : ℕ | a.rank - 3 ≤ n ∧ n ≤ (a.rank - 3) + 2 ∧ n % 2 = r}
  let R : Set ℕ := {n : ℕ | b.rank + 1 ≤ n ∧ n ≤ (b.rank + 1) + 2 ∧ n % 2 = r}
  have hLfin : L.Finite :=
    ((Finset.range ((a.rank - 3) + 3)).finite_toSet).subset fun n hn ↦ by
      simp only [L, Set.mem_ofPred_eq] at hn
      simp only [Finset.mem_coe, Finset.mem_range]
      omega
  have hRfin : R.Finite :=
    ((Finset.range ((b.rank + 1) + 3)).finite_toSet).subset fun n hn ↦ by
      simp only [R, Set.mem_ofPred_eq] at hn
      simp only [Finset.mem_coe, Finset.mem_range]
      omega
  have hmap : ∀ x ∈ P ∩ (intervalExpandIter 3 (Set.Icc a b) \ Set.Icc a b), x.rank ∈ L ∪ R := by
    intro x ⟨hxP, hx3, hxnot⟩
    rw [intervalExpandIter_Icc 3 hab, Set.mem_Icc, le_iff_rank_le, le_iff_rank_le,
      rank_ofRank, rank_ofRank] at hx3
    rw [Set.mem_Icc, le_iff_rank_le, le_iff_rank_le, not_and_or] at hxnot
    have hxmod : x.rank % 2 = r := (hP x).mp hxP
    rcases hxnot with hlt | hgt
    · exact Or.inl ⟨hx3.1, by omega, hxmod⟩
    · exact Or.inr ⟨by omega, by omega, hxmod⟩
  have hinj : Set.InjOn rank (P ∩ (intervalExpandIter 3 (Set.Icc a b) \ Set.Icc a b)) :=
    rank_injective.injOn
  have hle : (P ∩ (intervalExpandIter 3 (Set.Icc a b) \ Set.Icc a b)).ncard ≤ (L ∪ R).ncard :=
    Set.ncard_le_ncard_of_injOn rank hmap hinj (hLfin.union hRfin)
  have hLcard : L.ncard ≤ 2 := ncard_nat_interval_three_mod_two_le (a.rank - 3) r hr
  have hRcard : R.ncard ≤ 2 := ncard_nat_interval_three_mod_two_le (b.rank + 1) r hr
  exact hle.trans ((Set.ncard_union_le L R).trans (by omega))

/-- At most `4` vertices of `uSet` lie in `intervalExpandIter 3 (Set.Icc a b) \ Set.Icc a b`. -/
theorem ncard_uSet_inter_intervalExpandIter_three_sdiff_Icc {a b : WiddershinsVertex}
    (hab : a ≤ b) :
    (uSet ∩ (intervalExpandIter 3 (Set.Icc a b) \ Set.Icc a b)).ncard ≤ 4 :=
  ncard_part_inter_intervalExpandIter_three_sdiff_Icc_le (by omega)
    (fun _ ↦ mem_uSet_iff_rank_mod_two) hab

/-- At most `4` vertices of `vSet` lie in `intervalExpandIter 3 (Set.Icc a b) \ Set.Icc a b`. -/
theorem ncard_vSet_inter_intervalExpandIter_three_sdiff_Icc {a b : WiddershinsVertex}
    (hab : a ≤ b) :
    (vSet ∩ (intervalExpandIter 3 (Set.Icc a b) \ Set.Icc a b)).ncard ≤ 4 :=
  ncard_part_inter_intervalExpandIter_three_sdiff_Icc_le (by omega)
    (fun _ ↦ mem_vSet_iff_rank_mod_two) hab

/-- If `a ≤ b`, `S` lies in one part `uSet` or `vSet`, `a ∉ S`, `b ∉ S`, and at least `7`
vertices of `S` lie in `intervalExpandIter 3 (Set.Icc a b)`, then `S` contains a vertex `w`
strictly between `a` and `b` that is consecutive to neither `a` nor `b`. -/
theorem exists_mem_Ioo_not_covBy {a b : WiddershinsVertex} (hab : a ≤ b)
    {S : Set WiddershinsVertex} (hpart : S ⊆ uSet ∨ S ⊆ vSet) (ha : a ∉ S) (hb : b ∉ S)
    (hcard : 7 ≤ (S ∩ intervalExpandIter 3 (Set.Icc a b)).ncard) :
    ∃ w ∈ S, a < w ∧ w < b ∧ ¬ (a ⋖ w) ∧ ¬ (w ⋖ b) := by
  let I := Set.Icc a b
  let I3 := intervalExpandIter 3 I
  have hI3fin : I3.Finite := finite_intervalExpandIter 3 (finite_Icc a b)
  have hIfin : I.Finite := finite_Icc a b
  have hout : (S ∩ (I3 \ I)).ncard ≤ 4 := by
    rcases hpart with hu | hv
    · have hsub : S ∩ (I3 \ I) ⊆ uSet ∩ (I3 \ I) :=
        Set.inter_subset_inter_left (I3 \ I) hu
      exact (Set.ncard_le_ncard hsub (hI3fin.sdiff.inter_of_right uSet)).trans
        (ncard_uSet_inter_intervalExpandIter_three_sdiff_Icc hab)
    · have hsub : S ∩ (I3 \ I) ⊆ vSet ∩ (I3 \ I) :=
        Set.inter_subset_inter_left (I3 \ I) hv
      exact (Set.ncard_le_ncard hsub (hI3fin.sdiff.inter_of_right vSet)).trans
        (ncard_vSet_inter_intervalExpandIter_three_sdiff_Icc hab)
  have hsplit : S ∩ I3 ⊆ (S ∩ I) ∪ (S ∩ (I3 \ I)) := by
    intro w ⟨hwS, hw3⟩
    by_cases hwI : w ∈ I
    · exact Or.inl ⟨hwS, hwI⟩
    · exact Or.inr ⟨hwS, hw3, hwI⟩
  have hS3fin : (S ∩ I3).Finite := hI3fin.inter_of_right S
  have hSIfin : (S ∩ I).Finite := hIfin.inter_of_right S
  have hSI3_le : (S ∩ I3).ncard ≤ (S ∩ I).ncard + (S ∩ (I3 \ I)).ncard :=
    (Set.ncard_le_ncard hsplit (hSIfin.union (hI3fin.sdiff.inter_of_right S))).trans
      (Set.ncard_union_le _ _)
  have hcard' : 7 ≤ (S ∩ I3).ncard := hcard
  have hSI_ge : 3 ≤ (S ∩ I).ncard := by omega
  let A : Set WiddershinsVertex := {w | a ⋖ w}
  let B : Set WiddershinsVertex := {w | w ⋖ b}
  have hAsub : A.Subsingleton := by
    intro w₁ hw₁ w₂ hw₂
    rw [Set.mem_ofPred_eq, covBy_iff_rank_eq_add_one] at hw₁ hw₂
    exact rank_injective (hw₁.trans hw₂.symm)
  have hBsub : B.Subsingleton := by
    intro w₁ hw₁ w₂ hw₂
    rw [Set.mem_ofPred_eq, covBy_iff_rank_eq_add_one] at hw₁ hw₂
    exact rank_injective (by omega)
  have hAcard : A.ncard ≤ 1 := (Set.ncard_le_one hAsub.finite).mpr hAsub
  have hBcard : B.ncard ≤ 1 := (Set.ncard_le_one hBsub.finite).mpr hBsub
  have hBadCard : (A ∪ B).ncard ≤ 2 := (Set.ncard_union_le A B).trans (by omega)
  have hGoodPos : 0 < ((S ∩ I) \ (A ∪ B)).ncard := by
    have hle := Set.le_ncard_sdiff (A ∪ B) (S ∩ I) (hAsub.finite.union hBsub.finite)
    omega
  obtain ⟨w, ⟨hwS, hwI⟩, hwBad⟩ := (Set.ncard_pos (hSIfin.sdiff)).mp hGoodPos
  have hna : w ≠ a := fun h ↦ ha (h ▸ hwS)
  have hnb : w ≠ b := fun h ↦ hb (h ▸ hwS)
  have hncovA : ¬ a ⋖ w := fun h ↦ hwBad (Or.inl h)
  have hncovB : ¬ w ⋖ b := fun h ↦ hwBad (Or.inr h)
  exact ⟨w, hwS, lt_of_le_of_ne hwI.1 hna.symm, lt_of_le_of_ne hwI.2 hnb, hncovA, hncovB⟩

/-- Specialization of `WiddershinsVertex.exists_mem_Ioo_not_covBy` when `S ⊆ uSet`. -/
theorem exists_mem_Ioo_not_covBy_of_subset_uSet {a b : WiddershinsVertex} (hab : a ≤ b)
    {S : Set WiddershinsVertex} (hu : S ⊆ uSet) (ha : a ∉ S) (hb : b ∉ S)
    (hcard : 7 ≤ (S ∩ intervalExpandIter 3 (Set.Icc a b)).ncard) :
    ∃ w ∈ S, a < w ∧ w < b ∧ ¬ (a ⋖ w) ∧ ¬ (w ⋖ b) :=
  exists_mem_Ioo_not_covBy hab (Or.inl hu) ha hb hcard

/-- Specialization of `WiddershinsVertex.exists_mem_Ioo_not_covBy` when `S ⊆ vSet`. -/
theorem exists_mem_Ioo_not_covBy_of_subset_vSet {a b : WiddershinsVertex} (hab : a ≤ b)
    {S : Set WiddershinsVertex} (hv : S ⊆ vSet) (ha : a ∉ S) (hb : b ∉ S)
    (hcard : 7 ≤ (S ∩ intervalExpandIter 3 (Set.Icc a b)).ncard) :
    ∃ w ∈ S, a < w ∧ w < b ∧ ¬ (a ⋖ w) ∧ ¬ (w ⋖ b) :=
  exists_mem_Ioo_not_covBy hab (Or.inr hv) ha hb hcard

end IntervalExpansion

end WiddershinsVertex

/-! ### 3. Distinguishing Vertices and Neighborhood Inclusions -/

section DistinguishingAndNeighborhoods

private lemma mem_intervalExpand_of_adj_xor_ordered {I : Set WiddershinsVertex}
    (hI : I.OrdConnected) {x x' w : WiddershinsVertex} (hxx' : x < x')
    (hx : x ∈ I) (hx' : x' ∈ I)
    (hsame : (x ∈ WiddershinsVertex.uSet ∧ x' ∈ WiddershinsVertex.uSet) ∨
      (x ∈ WiddershinsVertex.vSet ∧ x' ∈ WiddershinsVertex.vSet))
    (hxor : Xor (widdershinsGraph.Adj w x) (widdershinsGraph.Adj w x')) :
    w ∈ WiddershinsVertex.intervalExpand I := by
  by_cases hwI : w ∈ I
  · exact WiddershinsVertex.subset_intervalExpand I hwI
  · have hw_out : w < x ∨ x' < w := by
      rcases lt_or_ge w x with hwx | hxw
      · exact Or.inl hwx
      · rcases lt_or_ge x' w with hx'w | hwx'
        · exact Or.inr hx'w
        · exact absurd (hI.out hx hx' ⟨hxw, hwx'⟩) hwI
    rcases hw_out with hwx | hx'w
    · have hwx' : w < x' := hwx.trans hxx'
      have hncov' : ¬ w ⋖ x' := not_covBy_of_lt_of_lt hwx hxx'
      have hadj' : widdershinsGraph.Adj w x' ↔ x' ∈ WiddershinsVertex.vSet :=
        widdershinsGraph_adj_iff_of_lt_of_not_covBy hwx' hncov'
      by_cases hcov : w ⋖ x
      · exact (WiddershinsVertex.mem_intervalExpand_iff_of_ordConnected hI).mpr
          (Or.inr ⟨x, hx, Or.inl hcov⟩)
      · have hadj : widdershinsGraph.Adj w x ↔ x ∈ WiddershinsVertex.vSet :=
          widdershinsGraph_adj_iff_of_lt_of_not_covBy hwx hcov
        exfalso
        rcases hsame with ⟨hxU, hx'U⟩ | ⟨hxV, hx'V⟩
        · have hxnV : x ∉ WiddershinsVertex.vSet :=
            (WiddershinsVertex.mem_uSet_iff_notMem_vSet x).mp hxU
          have hx'nV : x' ∉ WiddershinsVertex.vSet :=
            (WiddershinsVertex.mem_uSet_iff_notMem_vSet x').mp hx'U
          rcases hxor with ⟨h1, _⟩ | ⟨h2, _⟩
          · exact hxnV (hadj.mp h1)
          · exact hx'nV (hadj'.mp h2)
        · rcases hxor with ⟨_, hn2⟩ | ⟨_, hn1⟩
          · exact hn2 (hadj'.mpr hx'V)
          · exact hn1 (hadj.mpr hxV)
    · have hxw : x < w := hxx'.trans hx'w
      have hncov : ¬ x ⋖ w := not_covBy_of_lt_of_lt hxx' hx'w
      have hadj : widdershinsGraph.Adj w x ↔ w ∈ WiddershinsVertex.vSet := by
        rw [adj_comm]
        exact widdershinsGraph_adj_iff_of_lt_of_not_covBy hxw hncov
      by_cases hcov' : x' ⋖ w
      · exact (WiddershinsVertex.mem_intervalExpand_iff_of_ordConnected hI).mpr
          (Or.inr ⟨x', hx', Or.inr hcov'⟩)
      · have hadj' : widdershinsGraph.Adj w x' ↔ w ∈ WiddershinsVertex.vSet := by
          rw [adj_comm]
          exact widdershinsGraph_adj_iff_of_lt_of_not_covBy hx'w hcov'
        exfalso
        rcases hxor with ⟨h1, hn2⟩ | ⟨h2, hn1⟩
        · exact hn2 (hadj'.mpr (hadj.mp h1))
        · exact hn1 (hadj.mpr (hadj'.mp h2))

/-- Distinguishing-vertex property: if distinct vertices `x, x'` lie in an order-connected set `I`
and belong to the same part (`uSet` or `vSet`), then any vertex `w` adjacent to exactly one of
`x, x'` in `widdershinsGraph` belongs to `WiddershinsVertex.intervalExpand I`. -/
theorem mem_intervalExpand_of_adj_xor {I : Set WiddershinsVertex} (hI : I.OrdConnected)
    {x x' w : WiddershinsVertex} (hne : x ≠ x') (hx : x ∈ I) (hx' : x' ∈ I)
    (hsame : (x ∈ WiddershinsVertex.uSet ∧ x' ∈ WiddershinsVertex.uSet) ∨
      (x ∈ WiddershinsVertex.vSet ∧ x' ∈ WiddershinsVertex.vSet))
    (hxor : Xor (widdershinsGraph.Adj w x) (widdershinsGraph.Adj w x')) :
    w ∈ WiddershinsVertex.intervalExpand I := by
  rcases lt_or_gt_of_ne hne with hxx' | hx'x
  · exact mem_intervalExpand_of_adj_xor_ordered hI hxx' hx hx' hsame hxor
  · refine mem_intervalExpand_of_adj_xor_ordered hI hx'x hx' hx ?_ ?_
    · exact hsame.imp And.symm And.symm
    · exact hxor.elim Or.inr Or.inl

/-- Whenever `p + 2 ≤ q`, the `uSet`-neighborhood of `v p` in `widdershinsGraph` is contained in
the `uSet`-neighborhood of `v q`. -/
theorem widdershinsGraph_neighborSet_v_inter_uSet_subset {p q : ℕ+}
    (hpq : (p : ℕ) + 2 ≤ (q : ℕ)) :
    widdershinsGraph.neighborSet (.v p) ∩ WiddershinsVertex.uSet ⊆
      widdershinsGraph.neighborSet (.v q) ∩ WiddershinsVertex.uSet := by
  intro x ⟨hxN, hxU⟩
  obtain ⟨i, rfl⟩ := hxU
  refine ⟨?_, WiddershinsVertex.u_mem_uSet i⟩
  rw [mem_neighborSet, widdershinsGraph_adj_v_u_iff_nat] at hxN ⊢
  rcases hxN with rfl | hle
  · exact Or.inr hpq
  · exact Or.inr (by omega)

/-- Whenever `p + 2 ≤ q`, the `vSet`-neighborhood of `u q` in `widdershinsGraph` is contained in
the `vSet`-neighborhood of `u p`. -/
theorem widdershinsGraph_neighborSet_u_inter_vSet_subset {p q : ℕ+}
    (hpq : (p : ℕ) + 2 ≤ (q : ℕ)) :
    widdershinsGraph.neighborSet (.u q) ∩ WiddershinsVertex.vSet ⊆
      widdershinsGraph.neighborSet (.u p) ∩ WiddershinsVertex.vSet := by
  intro x ⟨hxN, hxV⟩
  obtain ⟨j, rfl⟩ := hxV
  refine ⟨?_, WiddershinsVertex.v_mem_vSet j⟩
  rw [mem_neighborSet, widdershinsGraph_adj_u_v_iff_nat] at hxN ⊢
  rcases hxN with rfl | hle
  · exact Or.inr hpq
  · exact Or.inr (by omega)

/-- Order-form neighborhood inclusion in `uSet`: if `a < b < c` all belong to `vSet`, then
`N(a) ∩ uSet ⊆ N(c) ∩ uSet`. -/
theorem widdershinsGraph_neighborSet_inter_uSet_subset_of_lt_lt {a b c : WiddershinsVertex}
    (hab : a < b) (hbc : b < c) (ha : a ∈ WiddershinsVertex.vSet)
    (hb : b ∈ WiddershinsVertex.vSet) (hc : c ∈ WiddershinsVertex.vSet) :
    widdershinsGraph.neighborSet a ∩ WiddershinsVertex.uSet ⊆
      widdershinsGraph.neighborSet c ∩ WiddershinsVertex.uSet := by
  obtain ⟨p, rfl⟩ := ha
  obtain ⟨m, rfl⟩ := hb
  obtain ⟨q, rfl⟩ := hc
  rw [WiddershinsVertex.v_lt_v_iff] at hab hbc
  have hpq : (p : ℕ) + 2 ≤ (q : ℕ) := by
    have h1 : (p : ℕ) < (m : ℕ) := (PNat.coe_lt_coe p m).mpr hab
    have h2 : (m : ℕ) < (q : ℕ) := (PNat.coe_lt_coe m q).mpr hbc
    omega
  exact widdershinsGraph_neighborSet_v_inter_uSet_subset hpq

/-- Order-form neighborhood inclusion in `vSet`: if `a < b < c` all belong to `uSet`, then
`N(c) ∩ vSet ⊆ N(a) ∩ vSet`. -/
theorem widdershinsGraph_neighborSet_inter_vSet_subset_of_lt_lt {a b c : WiddershinsVertex}
    (hab : a < b) (hbc : b < c) (ha : a ∈ WiddershinsVertex.uSet)
    (hb : b ∈ WiddershinsVertex.uSet) (hc : c ∈ WiddershinsVertex.uSet) :
    widdershinsGraph.neighborSet c ∩ WiddershinsVertex.vSet ⊆
      widdershinsGraph.neighborSet a ∩ WiddershinsVertex.vSet := by
  obtain ⟨p, rfl⟩ := ha
  obtain ⟨m, rfl⟩ := hb
  obtain ⟨q, rfl⟩ := hc
  rw [WiddershinsVertex.u_lt_u_iff] at hab hbc
  have hpq : (p : ℕ) + 2 ≤ (q : ℕ) := by
    have h1 : (p : ℕ) < (m : ℕ) := (PNat.coe_lt_coe p m).mpr hab
    have h2 : (m : ℕ) < (q : ℕ) := (PNat.coe_lt_coe m q).mpr hbc
    omega
  exact widdershinsGraph_neighborSet_u_inter_vSet_subset hpq

end DistinguishingAndNeighborhoods

end Papers.arxiv_2607_22921
