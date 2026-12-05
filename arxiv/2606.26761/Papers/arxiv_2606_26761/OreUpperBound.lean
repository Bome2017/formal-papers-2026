module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Iľkovič, "Maximum Forest Number of
   General Bipartite Graphs: Structural and Complexity Results", arXiv:2606.26761 (v1),
   https://arxiv.org/abs/2606.26761v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_26761.Defs

/-!
# Upper Bound on the Forest Number of Bipartite Graphs under Ore-Type Degree Sums

Proves the complete upper-bound direction of the closed-form maximum forest number formula for
general bipartite graphs satisfying the Ore-type same-side degree-sum condition $\sigma_2(B) \ge d$
(`arXiv:2606.26761v1`) under standard Lean axioms, proceeding through four stages:

1. **Same-side degree-sum lower bounds**: under $d \le \sigma_2(G, X, Y)$, at most one vertex in any
   same-side subset has degree strictly below $p = \lceil d/2 \rceil$, so any finite subset of $X$
   or $Y$ of size $k \ge 2$ has degree sum at least $k p - (d \bmod 2)$.
2. **Induced-forest edge counting and hyperbolic bounds**: partitioning an induced forest $S$ into
   $L = S \cap X$ ($|L| = l$) and $R = S \cap Y$ ($|R| = r$) and comparing cross-edges inside
   $G[S]$ against the forest edge bound $e(G[S]) \le l + r - 1$ yields $r \le r_1(l)$ for $l \ge 2$
   and $r \le r_2(l)$ for $r \ge 2$, hence $r \le R(l)$ whenever $l \ge 2$ and $r \ge 2$.
3. **Boundary case $\beta = 0$**: in the nontrivial regime $4 \le d \vee (d = 3 \wedge m < n)$ with
   $n - \lceil d/2 \rceil = 0$, the bound $r \le r_1(l)$ forces $l + r \le n + 1$.
4. **Elementary secant-convex discrete optimization**: for $\beta = n - \lceil d/2 \rceil > 0$,
   algebraic secant convexity of $x + C + K / (x - x_0)$ and exact quadratic root analysis at
   `Papers.arxiv_2606_26761.oreCritPoint` and `Papers.arxiv_2606_26761.oreTopIntersect` show
   that $l + R(l)$ over $l \in [2, m]$ never exceeds its maximum on the six-point set
   `Papers.arxiv_2606_26761.oreCandidateSet`.

## Main declarations

- **Same-side degree-sum lower bounds**:
  `Papers.arxiv_2606_26761.card_filter_ncard_neighborSet_lt_le_one_left`,
  `Papers.arxiv_2606_26761.card_filter_ncard_neighborSet_lt_le_one_right`,
  `Papers.arxiv_2606_26761.degree_sum_left_ge_of_bipartiteOreSigma2`,
  `Papers.arxiv_2606_26761.degree_sum_right_ge_of_bipartiteOreSigma2`.
- **Induced-forest edge counting & hyperbolic partition bounds**:
  `Papers.arxiv_2606_26761.IsBipartiteWith.sum_ncard_neighborSet_left_le`,
  `Papers.arxiv_2606_26761.IsBipartiteWith.sum_ncard_neighborSet_right_le`,
  `Papers.arxiv_2606_26761.IsBipartiteWith.card_right_le_oreBoundR1`,
  `Papers.arxiv_2606_26761.IsBipartiteWith.coe_card_right_le_oreBoundR2`,
  `Papers.arxiv_2606_26761.IsBipartiteWith.card_right_le_oreRightBound`,
  `Papers.arxiv_2606_26761.IsBipartiteWith.exists_partition_le_oreRightBound`.
- **Boundary case $\beta = 0$**:
  `Papers.arxiv_2606_26761.add_le_succ_of_beta_eq_zero`,
  `Papers.arxiv_2606_26761.forestNum_le_of_beta_eq_zero`.
- **Hyperbolic intersection & discrete optimization over `oreCandidateSet`**:
  `Papers.arxiv_2606_26761.alpha_add_one_le_oreCritPoint`,
  `Papers.arxiv_2606_26761.oreBoundR1_le_of_le_oreCritPoint`,
  `Papers.arxiv_2606_26761.le_oreBoundR1_of_oreCritPoint_le`,
  `Papers.arxiv_2606_26761.le_oreBoundR1_iff_le_oreTopIntersect`,
  `Papers.arxiv_2606_26761.floor_oreCritPoint_eq_of_le_oreTopIntersect`,
  `Papers.arxiv_2606_26761.add_oreRightBound_le_sup_oreCandidateSet`,
  `Papers.arxiv_2606_26761.add_oreRightBound_le_maxForestNumOre_of_mem_Icc`.
- **Main upper-bound theorems**:
  `Papers.arxiv_2606_26761.forestNum_le_maxForestNumOre`,
  `Papers.arxiv_2606_26761.sSup_forestNum_bipartiteOreFamily_le`,
  `Papers.arxiv_2606_26761.IsBipartiteWith.forestNum_le_maxForestNumOre`.

## Source correspondence

Corresponds to `main2.tex` (`arXiv:2606.26761v1`), Section 3
(`\label{thm:main}`, upper-bound proof, lines 78–157):
- Lines 111–113, 126: `Papers.arxiv_2606_26761.card_filter_ncard_neighborSet_lt_le_one_left`,
  `Papers.arxiv_2606_26761.degree_sum_left_ge_of_bipartiteOreSigma2`,
  `Papers.arxiv_2606_26761.degree_sum_right_ge_of_bipartiteOreSigma2`.
- Lines 107–138: `Papers.arxiv_2606_26761.IsBipartiteWith.sum_ncard_neighborSet_left_le`,
  `Papers.arxiv_2606_26761.IsBipartiteWith.card_right_le_oreBoundR1`,
  `Papers.arxiv_2606_26761.IsBipartiteWith.coe_card_right_le_oreBoundR2`,
  `Papers.arxiv_2606_26761.IsBipartiteWith.card_right_le_oreRightBound`,
  `Papers.arxiv_2606_26761.IsBipartiteWith.exists_partition_le_oreRightBound`.
- Line 139: `Papers.arxiv_2606_26761.add_le_succ_of_beta_eq_zero`,
  `Papers.arxiv_2606_26761.forestNum_le_of_beta_eq_zero`.
- Lines 141–157: `Papers.arxiv_2606_26761.alpha_add_one_le_oreCritPoint`,
  `Papers.arxiv_2606_26761.le_oreBoundR1_iff_le_oreTopIntersect`,
  `Papers.arxiv_2606_26761.floor_oreCritPoint_eq_of_le_oreTopIntersect`,
  `Papers.arxiv_2606_26761.add_oreRightBound_le_sup_oreCandidateSet`,
  `Papers.arxiv_2606_26761.add_oreRightBound_le_maxForestNumOre_of_mem_Icc`,
  `Papers.arxiv_2606_26761.forestNum_le_maxForestNumOre`,
  `Papers.arxiv_2606_26761.IsBipartiteWith.forestNum_le_maxForestNumOre`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2606_26761

open SimpleGraph

/-! ### 1. Same-Side Degree-Sum Lower Bounds -/

section DegreeSum

variable {V : Type*} {G : SimpleGraph V}

private lemma mod_two_le_mul_div_of_two_le {l d : ℕ} (hl : 2 ≤ l) :
    d % 2 ≤ l * ((d + 1) / 2) := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simp
  · have hp : 1 ≤ (d + 1) / 2 := by omega
    calc d % 2 ≤ 1 := by omega
      _ ≤ 2 * 1 := by omega
      _ ≤ l * ((d + 1) / 2) := Nat.mul_le_mul hl hp

/-- Under `d ≤ bipartiteOreSigma2 G X Y`, at most one vertex in any finite subset `L` of the left
part `X` has neighbor-set cardinality strictly below `(d + 1) / 2`. -/
theorem card_filter_ncard_neighborSet_lt_le_one_left {X Y : Set V} {d : ℕ}
    (hd : d ≤ bipartiteOreSigma2 G X Y) {L : Finset V} (hLX : (L : Set V) ⊆ X) :
    (L.filter fun x ↦ (G.neighborSet x).ncard < (d + 1) / 2).card ≤ 1 := by
  refine Finset.card_le_one.mpr fun u hu v hv ↦ ?_
  by_contra hne
  rw [Finset.mem_filter] at hu hv
  have hsum := hd.trans (bipartiteOreSigma2_le_of_mem_left (hLX hu.1) (hLX hv.1) hne)
  omega

/-- Under `d ≤ bipartiteOreSigma2 G X Y`, at most one vertex in any finite subset `R` of the right
part `Y` has neighbor-set cardinality strictly below `(d + 1) / 2`. -/
theorem card_filter_ncard_neighborSet_lt_le_one_right {X Y : Set V} {d : ℕ}
    (hd : d ≤ bipartiteOreSigma2 G X Y) {R : Finset V} (hRY : (R : Set V) ⊆ Y) :
    (R.filter fun y ↦ (G.neighborSet y).ncard < (d + 1) / 2).card ≤ 1 :=
  card_filter_ncard_neighborSet_lt_le_one_left (bipartiteOreSigma2_comm G X Y ▸ hd) hRY

/-- Same-side degree-sum lower bound on the left part `X`: if `d ≤ bipartiteOreSigma2 G X Y` and
`L` is a finite subset of `X` with `2 ≤ L.card`, then the sum of `(G.neighborSet x).ncard` over
`x ∈ L` is at least `L.card * ((d + 1) / 2) - d % 2`. -/
theorem degree_sum_left_ge_of_bipartiteOreSigma2 {X Y : Set V} {d : ℕ}
    (hd : d ≤ bipartiteOreSigma2 G X Y) {L : Finset V} (hLX : (L : Set V) ⊆ X)
    (hL : 2 ≤ L.card) :
    L.card * ((d + 1) / 2) - d % 2 ≤ ∑ x ∈ L, (G.neighborSet x).ncard := by
  classical
  set p := (d + 1) / 2
  set δ := d % 2
  have hLne : L.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨v₀, hv₀, hmin⟩ := L.exists_min_image (fun x ↦ (G.neighborSet x).ncard) hLne
  by_cases hp : p ≤ (G.neighborSet v₀).ncard
  · calc L.card * p - δ ≤ L.card * p := Nat.sub_le _ _
      _ = ∑ _x ∈ L, p := by simp
      _ ≤ ∑ x ∈ L, (G.neighborSet x).ncard :=
          Finset.sum_le_sum fun x hx ↦ hp.trans (hmin x hx)
  · have hv₀_lt : (G.neighborSet v₀).ncard < p := Nat.lt_of_not_ge hp
    have hcard_er : 1 ≤ (L.erase v₀).card := by
      have := Finset.card_erase_of_mem hv₀; omega
    obtain ⟨v₁, hv₁_er⟩ := Finset.card_pos.mp hcard_er
    have hv₁ : v₁ ∈ L := Finset.mem_of_mem_erase hv₁_er
    have hv₁_ne : v₁ ≠ v₀ := Finset.ne_of_mem_erase hv₁_er
    have hpair : d ≤ (G.neighborSet v₀).ncard + (G.neighborSet v₁).ncard :=
      hd.trans (bipartiteOreSigma2_le_of_mem_left (hLX hv₀) (hLX hv₁) hv₁_ne.symm)
    let L' := (L.erase v₀).erase v₁
    have hge_p : ∀ x ∈ L', p ≤ (G.neighborSet x).ncard := by
      intro x hx
      have hx_er : x ∈ L.erase v₀ := Finset.mem_of_mem_erase hx
      have hx_ne : v₀ ≠ x := (Finset.ne_of_mem_erase hx_er).symm
      have hxL : x ∈ L := Finset.mem_of_mem_erase hx_er
      have hdx := hd.trans (bipartiteOreSigma2_le_of_mem_left (hLX hv₀) (hLX hxL) hx_ne)
      omega
    have hL'_card : L'.card = L.card - 2 := by
      dsimp [L']; rw [Finset.card_erase_of_mem hv₁_er, Finset.card_erase_of_mem hv₀]; omega
    have hsum_split : ∑ x ∈ L, (G.neighborSet x).ncard =
        (G.neighborSet v₀).ncard + (G.neighborSet v₁).ncard +
          ∑ x ∈ L', (G.neighborSet x).ncard := by
      rw [← Finset.add_sum_erase _ _ hv₀, ← Finset.add_sum_erase _ _ hv₁_er]; dsimp [L']; omega
    have hsum_L' : (L.card - 2) * p ≤ ∑ x ∈ L', (G.neighborSet x).ncard := by
      calc (L.card - 2) * p = ∑ _x ∈ L', p := by simp [hL'_card]
        _ ≤ ∑ x ∈ L', (G.neighborSet x).ncard := Finset.sum_le_sum hge_p
    have hmul : L.card * p - δ ≤ d + (L.card - 2) * p := by
      have h2 : (L.card - 2 + 2) * p = L.card * p := by congr 1; omega
      rw [Nat.add_mul] at h2; omega
    rw [hsum_split]; exact hmul.trans (Nat.add_le_add hpair hsum_L')

/-- Same-side degree-sum lower bound on the right part `Y`: if `d ≤ bipartiteOreSigma2 G X Y` and
`R` is a finite subset of `Y` with `2 ≤ R.card`, then the sum of `(G.neighborSet y).ncard` over
`y ∈ R` is at least `R.card * ((d + 1) / 2) - d % 2`. -/
theorem degree_sum_right_ge_of_bipartiteOreSigma2 {X Y : Set V} {d : ℕ}
    (hd : d ≤ bipartiteOreSigma2 G X Y) {R : Finset V} (hRY : (R : Set V) ⊆ Y)
    (hR : 2 ≤ R.card) :
    R.card * ((d + 1) / 2) - d % 2 ≤ ∑ y ∈ R, (G.neighborSet y).ncard :=
  degree_sum_left_ge_of_bipartiteOreSigma2 (bipartiteOreSigma2_comm G X Y ▸ hd) hRY hR

end DegreeSum

/-! ### 2. Induced-Forest Edge Counting and Hyperbolic Partition Bounds -/

section InducedForestBounds

variable {V : Type*} [Finite V] {G : SimpleGraph V}

/-- In a finite bipartite graph `G.IsBipartiteWith X Y`, for subsets `L ⊆ S` with `(L : Set V) ⊆ X`
and `R ⊆ S` with `(R : Set V) ⊆ Y`, every neighbor of `x ∈ L` lies either in `Y \ R` (contributing
at most `Y.ncard - R.card` edges per vertex) or in `R` (contributing distinct edges of
`G.induce (S : Set V)`). -/
theorem IsBipartiteWith.sum_ncard_neighborSet_left_le {X Y : Set V}
    (hB : G.IsBipartiteWith X Y) {S L R : Finset V}
    (hLX : (L : Set V) ⊆ X) (hRY : (R : Set V) ⊆ Y) (hLS : L ⊆ S) (hRS : R ⊆ S) :
    ∑ x ∈ L, (G.neighborSet x).ncard ≤
      L.card * (Y.ncard - R.card) + (G.induce (S : Set V)).edgeSet.ncard := by
  classical
  have hsplit : ∀ x ∈ L, (G.neighborSet x).ncard =
      (G.neighborSet x \ (R : Set V)).ncard + (G.neighborSet x ∩ (R : Set V)).ncard := by
    intro x _
    rw [add_comm, Set.ncard_inter_add_ncard_sdiff_eq_ncard _ _ (G.neighborSet x).toFinite]
  have hout : ∀ x ∈ L, (G.neighborSet x \ (R : Set V)).ncard ≤ Y.ncard - R.card := by
    intro x hx
    have hsub : G.neighborSet x \ (R : Set V) ⊆ Y \ (R : Set V) :=
      fun _ hy ↦ ⟨hB.mem_of_mem_adj (hLX hx) hy.1, hy.2⟩
    calc (G.neighborSet x \ (R : Set V)).ncard
        ≤ (Y \ (R : Set V)).ncard := Set.ncard_le_ncard hsub (Y \ (R : Set V)).toFinite
      _ = Y.ncard - (R : Set V).ncard := Set.ncard_sdiff hRY
      _ = Y.ncard - R.card := by rw [Set.ncard_coe_finset]
  let P : Finset (V × V) := (L ×ˢ R).filter fun p ↦ G.Adj p.1 p.2
  have hP_card : ∑ x ∈ L, (G.neighborSet x ∩ (R : Set V)).ncard = P.card := by
    have hfib : ∀ x : V, (G.neighborSet x ∩ (R : Set V)).ncard =
        (R.filter fun y ↦ G.Adj x y).card := by
      intro x
      have heq : G.neighborSet x ∩ (R : Set V) = ((R.filter fun y ↦ G.Adj x y) : Set V) := by
        ext y; simp [and_comm]
      rw [heq, Set.ncard_coe_finset]
    simp_rw [hfib, Finset.card_filter]
    rw [← Finset.sum_product', ← Finset.card_filter]
  let φ : {p : V × V // p ∈ P} → Sym2 (S : Set V) := fun p ↦
    have hp := Finset.mem_product.mp (Finset.mem_filter.mp p.2).1
    s(⟨p.1.1, hLS hp.1⟩, ⟨p.1.2, hRS hp.2⟩)
  have hφ_inj : Function.Injective φ := by
    intro p₁ p₂ heq
    have hp₁ := Finset.mem_product.mp (Finset.mem_filter.mp p₁.2).1
    have hp₂ := Finset.mem_product.mp (Finset.mem_filter.mp p₂.2).1
    rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Subtype.ext (Prod.ext (congrArg Subtype.val h1) (congrArg Subtype.val h2))
    · have hxy : p₁.1.1 = p₂.1.2 := congrArg Subtype.val h1
      exact False.elim (Set.disjoint_left.mp hB.disjoint (hLX hp₁.1) (hxy ▸ hRY hp₂.2))
  have hφ_range : Set.range φ ⊆ (G.induce (S : Set V)).edgeSet := by
    rintro _ ⟨p, rfl⟩; exact (Finset.mem_filter.mp p.2).2
  have hin : P.card ≤ (G.induce (S : Set V)).edgeSet.ncard := by
    calc P.card = Nat.card {p : V × V // p ∈ P} := by
          rw [← Fintype.card_eq_nat_card, Fintype.card_coe]
      _ = (Set.range φ).ncard := (Set.ncard_range_of_injective hφ_inj).symm
      _ ≤ (G.induce (S : Set V)).edgeSet.ncard :=
          Set.ncard_le_ncard hφ_range (G.induce (S : Set V)).edgeSet.toFinite
  calc ∑ x ∈ L, (G.neighborSet x).ncard
      = ∑ x ∈ L, ((G.neighborSet x \ (R : Set V)).ncard +
          (G.neighborSet x ∩ (R : Set V)).ncard) := Finset.sum_congr rfl hsplit
    _ = (∑ x ∈ L, (G.neighborSet x \ (R : Set V)).ncard) +
          ∑ x ∈ L, (G.neighborSet x ∩ (R : Set V)).ncard := Finset.sum_add_distrib
    _ ≤ (∑ _x ∈ L, (Y.ncard - R.card)) + P.card :=
          Nat.add_le_add (Finset.sum_le_sum hout) hP_card.le
    _ ≤ L.card * (Y.ncard - R.card) + (G.induce (S : Set V)).edgeSet.ncard := by
          simp only [Finset.sum_const, smul_eq_mul]; exact Nat.add_le_add_left hin _

/-- Symmetric edge-counting bound from the right part `Y`: for `L ⊆ S` with `(L : Set V) ⊆ X` and
`R ⊆ S` with `(R : Set V) ⊆ Y`, the sum of `(G.neighborSet y).ncard` over `y ∈ R` is at most
`R.card * (X.ncard - L.card) + (G.induce (S : Set V)).edgeSet.ncard`. -/
theorem IsBipartiteWith.sum_ncard_neighborSet_right_le {X Y : Set V}
    (hB : G.IsBipartiteWith X Y) {S L R : Finset V}
    (hLX : (L : Set V) ⊆ X) (hRY : (R : Set V) ⊆ Y) (hLS : L ⊆ S) (hRS : R ⊆ S) :
    ∑ y ∈ R, (G.neighborSet y).ncard ≤
      R.card * (X.ncard - L.card) + (G.induce (S : Set V)).edgeSet.ncard :=
  IsBipartiteWith.sum_ncard_neighborSet_left_le hB.symm hRY hLX hRS hLS

private lemma inducedForest_deg_ineq_left {X Y : Set V} {d : ℕ}
    (hB : G.IsBipartiteWith X Y) (hd : d ≤ bipartiteOreSigma2 G X Y)
    {L R : Finset V} (hLX : (L : Set V) ⊆ X) (hRY : (R : Set V) ⊆ Y)
    (hfor : IsInducedForest G (((L : Set V) ∪ (R : Set V)) : Set V)) (hL : 2 ≤ L.card) :
    (L.card * ((d + 1) / 2) - d % 2) + 1 ≤
      L.card * (Y.ncard - R.card) + (L.card + R.card) := by
  classical
  let S : Finset V := L ∪ R
  have hcoe : (S : Set V) = (L : Set V) ∪ (R : Set V) := Finset.coe_union L R
  have hS_for : IsInducedForest G (S : Set V) := hcoe ▸ hfor
  have hdisj : Disjoint L R :=
    Finset.disjoint_coe.mp (hB.disjoint.mono hLX hRY)
  have hS_card : S.card = L.card + R.card := Finset.card_union_of_disjoint hdisj
  have hSne : Nonempty (S : Set V) :=
    (Finset.card_pos.mp (by omega : 0 < S.card)).coe_sort
  have hedge : (G.induce (S : Set V)).edgeSet.ncard + 1 ≤ L.card + R.card := by
    have h1 := (isInducedForest_iff.mp hS_for).ncard_edgeSet_add_one_le_card
    rwa [Nat.card_coe_set_eq, Set.ncard_coe_finset, hS_card] at h1
  have hdeg := degree_sum_left_ge_of_bipartiteOreSigma2 hd hLX hL
  have hsum := IsBipartiteWith.sum_ncard_neighborSet_left_le hB (S := S) hLX hRY
    Finset.subset_union_left Finset.subset_union_right
  omega

/-- First hyperbolic bound $r \le r_1(l)$: if `L ⊆ X` and `R ⊆ Y` form an induced forest `L ∪ R`
in `(G, X, Y)` with `Y.ncard = n`, `d ≤ 2 * n`, `d ≤ bipartiteOreSigma2 G X Y`, and `2 ≤ L.card`,
then `R.card ≤ oreBoundR1 n d L.card`. -/
theorem IsBipartiteWith.card_right_le_oreBoundR1 {X Y : Set V} {n d : ℕ}
    (hB : G.IsBipartiteWith X Y) (hY : Y.ncard = n) (hd2n : d ≤ 2 * n)
    (hd : d ≤ bipartiteOreSigma2 G X Y) {L R : Finset V}
    (hLX : (L : Set V) ⊆ X) (hRY : (R : Set V) ⊆ Y)
    (hfor : IsInducedForest G ((L : Set V) ∪ (R : Set V))) (hL : 2 ≤ L.card) :
    R.card ≤ oreBoundR1 n d L.card := by
  have hineq := inducedForest_deg_ineq_left hB hd hLX hRY hfor hL
  rw [hY] at hineq
  rw [oreBoundR1_def]
  have hrn : R.card ≤ n := by
    rw [← hY, ← Set.ncard_coe_finset]; exact Set.ncard_le_ncard hRY Y.toFinite
  set l := L.card
  set r := R.card
  set p := (d + 1) / 2
  set δ := d % 2
  have hpn : p ≤ n := by omega
  have hδlp : δ ≤ l * p := mod_two_le_mul_div_of_two_le hL
  have hmul : r * (l - 1) ≤ (n - p + 1) * (l - 1) + (n - p + δ) := by
    zify [hpn, hrn, hδlp, (show 1 ≤ l by omega)] at hineq ⊢
    linarith
  by_cases hle : r ≤ n - p + 1
  · exact hle.trans (Nat.le_add_right _ _)
  · have hsub : (r - (n - p + 1)) * (l - 1) ≤ n - p + δ := by
      rw [Nat.sub_mul]; omega
    have hdiv : r - (n - p + 1) ≤ (n - p + δ) / (l - 1) :=
      (Nat.le_div_iff_mul_le (by omega : 0 < l - 1)).mpr hsub
    omega

/-- Second hyperbolic bound $r \le r_2(l)$ in `ℕ∞`: if `L ⊆ X` and `R ⊆ Y` form an induced forest
`L ∪ R` in `(G, X, Y)` with `X.ncard = m`, `d ≤ 2 * m`, `d ≤ bipartiteOreSigma2 G X Y`, and
`2 ≤ R.card`, then `(R.card : ℕ∞) ≤ oreBoundR2 m d L.card`. -/
theorem IsBipartiteWith.coe_card_right_le_oreBoundR2 {X Y : Set V} {m d : ℕ}
    (hB : G.IsBipartiteWith X Y) (hX : X.ncard = m) (hd2m : d ≤ 2 * m)
    (hd : d ≤ bipartiteOreSigma2 G X Y) {L R : Finset V}
    (hLX : (L : Set V) ⊆ X) (hRY : (R : Set V) ⊆ Y)
    (hfor : IsInducedForest G ((L : Set V) ∪ (R : Set V))) (hR : 2 ≤ R.card) :
    (R.card : ℕ∞) ≤ oreBoundR2 m d L.card := by
  by_cases hl : m - (d + 1) / 2 + 2 ≤ L.card
  · rw [oreBoundR2_of_le hl, Nat.cast_le]
    have hfor' : IsInducedForest G ((R : Set V) ∪ (L : Set V)) := by rwa [Set.union_comm]
    have hineq := inducedForest_deg_ineq_left hB.symm (bipartiteOreSigma2_comm G X Y ▸ hd)
      hRY hLX hfor' hR
    rw [hX] at hineq
    have hlm : L.card ≤ m := by
      rw [← hX, ← Set.ncard_coe_finset]; exact Set.ncard_le_ncard hLX X.toFinite
    set l := L.card
    set r := R.card
    set p := (d + 1) / 2
    set δ := d % 2
    have hpm : p ≤ m := by omega
    have hδrp : δ ≤ r * p := mod_two_le_mul_div_of_two_le hR
    have hmul : (r - 1) * (l - (m - p) - 1) ≤ m - p + δ := by
      zify [hpm, hlm, hδrp, (show 1 ≤ r by omega), (show 1 ≤ l - (m - p) by omega),
        (show m - p ≤ l by omega)] at hineq ⊢
      nlinarith
    have hdiv : r - 1 ≤ (m - p + δ) / (l - (m - p) - 1) :=
      (Nat.le_div_iff_mul_le (by omega : 0 < l - (m - p) - 1)).mpr hmul
    omega
  · rw [oreBoundR2_of_lt (Nat.lt_of_not_le hl)]
    exact le_top

/-- Combined hyperbolic bound $r \le R(l)$: when `2 ≤ L.card` and `2 ≤ R.card` for an induced
forest `L ∪ R` with `L ⊆ X` and `R ⊆ Y` in `(G, X, Y)` satisfying `X.ncard = m`, `Y.ncard = n`,
`m ≤ n`, `d ≤ 2 * m`, and `d ≤ bipartiteOreSigma2 G X Y`, we have
`R.card ≤ oreRightBound m n d L.card`. -/
theorem IsBipartiteWith.card_right_le_oreRightBound {X Y : Set V} {m n d : ℕ}
    (hB : G.IsBipartiteWith X Y) (hX : X.ncard = m) (hY : Y.ncard = n)
    (hmn : m ≤ n) (hd2m : d ≤ 2 * m) (hd : d ≤ bipartiteOreSigma2 G X Y)
    {L R : Finset V} (hLX : (L : Set V) ⊆ X) (hRY : (R : Set V) ⊆ Y)
    (hfor : IsInducedForest G ((L : Set V) ∪ (R : Set V)))
    (hL : 2 ≤ L.card) (hR : 2 ≤ R.card) :
    R.card ≤ oreRightBound m n d L.card := by
  have hrn : R.card ≤ n := by
    rw [← hY, ← Set.ncard_coe_finset]
    exact Set.ncard_le_ncard hRY Y.toFinite
  exact le_oreRightBound_iff.mpr
    ⟨hrn, IsBipartiteWith.card_right_le_oreBoundR1 hB hY (by omega) hd hLX hRY hfor hL,
      IsBipartiteWith.coe_card_right_le_oreBoundR2 hB hX hd2m hd hLX hRY hfor hR⟩

/-- Partition extraction for large induced forests: if `G.IsBipartiteWith X Y` covers `V` with
`X.ncard = m`, `Y.ncard = n`, `m ≤ n`, `d ≤ 2 * m`, `d ≤ bipartiteOreSigma2 G X Y`, and `S` is an
induced forest of cardinality `n + 2 ≤ S.card`, then `S` splits into sizes `l = |S ∩ X|` and
`r = |S ∩ Y|` satisfying `2 ≤ l ≤ m`, `2 ≤ r ≤ oreRightBound m n d l`, and `S.card = l + r`. -/
theorem IsBipartiteWith.exists_partition_le_oreRightBound {X Y : Set V} {m n d : ℕ}
    (hB : G.IsBipartiteWith X Y) (hcov : X ∪ Y = Set.univ)
    (hX : X.ncard = m) (hY : Y.ncard = n) (hmn : m ≤ n) (hd2m : d ≤ 2 * m)
    (hd : d ≤ bipartiteOreSigma2 G X Y) {S : Finset V}
    (hS : IsInducedForest G (S : Set V)) (hcard : n + 2 ≤ S.card) :
    ∃ l r : ℕ, 2 ≤ l ∧ l ≤ m ∧ 2 ≤ r ∧ r ≤ oreRightBound m n d l ∧ S.card = l + r := by
  classical
  let L : Finset V := S.filter (· ∈ X)
  let R : Finset V := S.filter (· ∈ Y)
  have hLX : (L : Set V) ⊆ X := fun _ hx ↦ (Finset.mem_filter.mp hx).2
  have hRY : (R : Set V) ⊆ Y := fun _ hy ↦ (Finset.mem_filter.mp hy).2
  have hunion : L ∪ R = S := by
    ext v
    simp only [L, R, Finset.mem_union, Finset.mem_filter]
    refine ⟨fun h ↦ h.elim And.left And.left, fun hv ↦ ?_⟩
    rcases (hcov.symm ▸ Set.mem_univ v : v ∈ X ∪ Y) with hvX | hvY
    · exact Or.inl ⟨hv, hvX⟩
    · exact Or.inr ⟨hv, hvY⟩
  have hdisj : Disjoint L R := Finset.disjoint_coe.mp (hB.disjoint.mono hLX hRY)
  have hScard : S.card = L.card + R.card := by
    rw [← hunion, Finset.card_union_of_disjoint hdisj]
  have hlm : L.card ≤ m := by
    rw [← hX, ← Set.ncard_coe_finset]; exact Set.ncard_le_ncard hLX X.toFinite
  have hrn : R.card ≤ n := by
    rw [← hY, ← Set.ncard_coe_finset]; exact Set.ncard_le_ncard hRY Y.toFinite
  have hl2 : 2 ≤ L.card := by omega
  have hr2 : 2 ≤ R.card := by omega
  have hfor_LR : IsInducedForest G ((L : Set V) ∪ (R : Set V)) := by
    rwa [← Finset.coe_union, hunion]
  exact ⟨L.card, R.card, hl2, hlm, hr2,
    IsBipartiteWith.card_right_le_oreRightBound hB hX hY hmn hd2m hd hLX hRY hfor_LR hl2 hr2,
    hScard⟩

end InducedForestBounds

/-! ### 3. Boundary Case $\beta = 0$ -/

section BetaZero

/-- In the regime `4 ≤ d ∨ (d = 3 ∧ m < n)` with `m ≤ n`, `d ≤ 2 * m`, and
`n - (d + 1) / 2 = 0`, any pair `(l, r)` with `2 ≤ l ≤ m` and `r ≤ oreBoundR1 n d l` satisfies
`l + r ≤ n + 1`. -/
theorem add_le_succ_of_beta_eq_zero {m n d l r : ℕ}
    (hmn : m ≤ n) (hd2m : d ≤ 2 * m) (hrule : 4 ≤ d ∨ (d = 3 ∧ m < n))
    (hβ : n - (d + 1) / 2 = 0) (hl2 : 2 ≤ l) (hlm : l ≤ m) (hr : r ≤ oreBoundR1 n d l) :
    l + r ≤ n + 1 := by
  rw [oreBoundR1_def, hβ, zero_add, zero_add] at hr
  have hdiv_le : (d % 2) / (l - 1) ≤ 1 :=
    (Nat.div_le_self (d % 2) (l - 1)).trans (by omega)
  by_cases hr1 : r ≤ 1
  · omega
  · have hr_eq : r = 2 := by omega
    have hdiv_one : 1 ≤ (d % 2) / (l - 1) := by omega
    have hl_eq : l = 2 := by
      by_contra hne
      have hlt : d % 2 < l - 1 := by omega
      rw [Nat.div_eq_of_lt hlt] at hdiv_one
      omega
    have hmod : d % 2 = 1 := by
      rcases Nat.mod_two_eq_zero_or_one d with h0 | h1
      · rw [h0, Nat.zero_div] at hdiv_one; omega
      · exact h1
    omega

private lemma exists_partition_of_mem_bipartiteOreFamily {m n d : ℕ}
    (hmn : m ≤ n) (hd2m : d ≤ 2 * m) {B : SimpleGraph (Fin m ⊕ Fin n)}
    (hB : B ∈ bipartiteOreFamily m n d) {S : Finset (Fin m ⊕ Fin n)}
    (hS : IsInducedForest B (S : Set (Fin m ⊕ Fin n))) (hcard : n + 2 ≤ S.card) :
    ∃ l r : ℕ, 2 ≤ l ∧ l ≤ m ∧ 2 ≤ r ∧ r ≤ oreRightBound m n d l ∧ S.card = l + r := by
  obtain ⟨hBip, hore⟩ := mem_bipartiteOreFamily_iff.mp hB
  have hcov : (Set.range (Sum.inl : Fin m → Fin m ⊕ Fin n)) ∪ Set.range Sum.inr = Set.univ := by
    ext x; rcases x with a | b <;> simp
  have hX : (Set.range (Sum.inl : Fin m → Fin m ⊕ Fin n)).ncard = m := by
    rw [Set.ncard_range_of_injective Sum.inl_injective, Nat.card_fin]
  have hY : (Set.range (Sum.inr : Fin n → Fin m ⊕ Fin n)).ncard = n := by
    rw [Set.ncard_range_of_injective Sum.inr_injective, Nat.card_fin]
  exact IsBipartiteWith.exists_partition_le_oreRightBound hBip hcov hX hY hmn hd2m hore hS hcard

/-- Boundary case $\beta = 0$ for `bipartiteOreFamily`: when `m ≤ n`, `d ≤ 2 * m`,
`4 ≤ d ∨ (d = 3 ∧ m < n)`, and `n - (d + 1) / 2 = 0`, every `B ∈ bipartiteOreFamily m n d` has
`forestNum B ≤ n + 1`. -/
theorem forestNum_le_of_beta_eq_zero {m n d : ℕ}
    (hmn : m ≤ n) (hd2m : d ≤ 2 * m) (hrule : 4 ≤ d ∨ (d = 3 ∧ m < n))
    (hβ : n - (d + 1) / 2 = 0) {B : SimpleGraph (Fin m ⊕ Fin n)}
    (hB : B ∈ bipartiteOreFamily m n d) :
    forestNum B ≤ n + 1 := by
  refine forestNum_le_iff.mpr fun S hS ↦ ?_
  by_contra! hlt
  obtain ⟨l, r, hl2, hlm, _, hr, hScard⟩ :=
    exists_partition_of_mem_bipartiteOreFamily hmn hd2m hB hS (by omega)
  have hle := add_le_succ_of_beta_eq_zero hmn hd2m hrule hβ hl2 hlm
    (hr.trans (oreRightBound_le_oreBoundR1 m n d l))
  omega

end BetaZero

/-! ### 4. Piecewise-Convex Discrete Optimization over `oreCandidateSet` -/

section DiscreteOptimization

private noncomputable def hypCurve (C K x₀ x : ℝ) : ℝ :=
  x + C + K / (x - x₀)

private lemma hypCurve_le_max_of_mem_Icc {C K x₀ a x b : ℝ}
    (hK : 0 ≤ K) (ha : x₀ < a) (hax : a ≤ x) (hxb : x ≤ b) :
    hypCurve C K x₀ x ≤ max (hypCurve C K x₀ a) (hypCurve C K x₀ b) := by
  rcases eq_or_lt_of_le (hax.trans hxb) with rfl | hab
  · rw [le_antisymm hxb hax]; exact le_max_left _ _
  · have hax₀ : 0 < a - x₀ := sub_pos.mpr ha
    have hxx₀ : 0 < x - x₀ := sub_pos.mpr (lt_of_lt_of_le ha hax)
    have hbx₀ : 0 < b - x₀ := sub_pos.mpr (lt_of_lt_of_le ha (hax.trans hxb))
    have hba : 0 < b - a := sub_pos.mpr hab
    have hxa : 0 ≤ x - a := sub_nonneg.mpr hax
    have hbx : 0 ≤ b - x := sub_nonneg.mpr hxb
    have hsec : (b - x) * hypCurve C K x₀ a + (x - a) * hypCurve C K x₀ b -
        (b - a) * hypCurve C K x₀ x =
        K * (b - a) * (x - a) * (b - x) / ((a - x₀) * (b - x₀) * (x - x₀)) := by
      dsimp [hypCurve]; field_simp; ring
    have hnonneg : 0 ≤ K * (b - a) * (x - a) * (b - x) / ((a - x₀) * (b - x₀) * (x - x₀)) := by
      positivity
    have hcomb_max : (b - a) * hypCurve C K x₀ x ≤
        (b - a) * max (hypCurve C K x₀ a) (hypCurve C K x₀ b) := by
      calc (b - a) * hypCurve C K x₀ x
          ≤ (b - x) * hypCurve C K x₀ a + (x - a) * hypCurve C K x₀ b := by linarith
        _ ≤ (b - x) * max (hypCurve C K x₀ a) (hypCurve C K x₀ b) +
              (x - a) * max (hypCurve C K x₀ a) (hypCurve C K x₀ b) :=
            add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) hbx)
              (mul_le_mul_of_nonneg_left (le_max_right _ _) hxa)
        _ = (b - a) * max (hypCurve C K x₀ a) (hypCurve C K x₀ b) := by ring
    exact le_of_mul_le_mul_left hcomb_max hba

private lemma floor_le_max_floor {x y z : ℝ} (h : x ≤ max y z) :
    ⌊x⌋ ≤ max ⌊y⌋ ⌊z⌋ := by
  rcases le_total y z with hyz | hzy
  · rw [max_eq_right hyz] at h
    exact (Int.floor_mono h).trans (le_max_right _ _)
  · rw [max_eq_left hzy] at h
    exact (Int.floor_mono h).trans (le_max_left _ _)

private lemma floor_nat_add_div {M K D : ℕ} (hD : 0 < D) :
    ⌊(M : ℝ) + (K : ℝ) / (D : ℝ)⌋ = ((M + K / D : ℕ) : ℤ) := by
  have hD_pos : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr hD
  rw [Int.floor_eq_iff]
  simp only [Nat.cast_add, Int.cast_add, Int.cast_natCast]
  refine ⟨?_, ?_⟩
  · have hle : ((K / D : ℕ) : ℝ) ≤ (K : ℝ) / (D : ℝ) := by
      rw [le_div_iff₀ hD_pos, ← Nat.cast_mul]
      exact Nat.cast_le.mpr (Nat.div_mul_le_self K D)
    linarith
  · have hlt : (K : ℝ) / (D : ℝ) < ((K / D : ℕ) : ℝ) + 1 := by
      rw [div_lt_iff₀ hD_pos]
      have hdiv : K < (K / D + 1) * D := by
        have h1 := Nat.div_add_mod K D
        have h2 := Nat.mod_lt K hD
        nlinarith
      exact_mod_cast hdiv
    linarith

private lemma floor_hypCurve_nat {C K k₀ k : ℕ} (hk : k₀ < k) :
    ⌊hypCurve (C : ℝ) (K : ℝ) (k₀ : ℝ) (k : ℝ)⌋ = ((k + C + K / (k - k₀) : ℕ) : ℤ) := by
  have hsub : (k : ℝ) - (k₀ : ℝ) = ((k - k₀ : ℕ) : ℝ) := (Nat.cast_sub hk.le).symm
  have heq : hypCurve (C : ℝ) (K : ℝ) (k₀ : ℝ) (k : ℝ) =
      ((k + C : ℕ) : ℝ) + (K : ℝ) / ((k - k₀ : ℕ) : ℝ) := by
    dsimp [hypCurve]; rw [hsub, Nat.cast_add]
  rw [heq, floor_nat_add_div (Nat.sub_pos_of_lt hk)]

private noncomputable def curveG1 (n d : ℕ) (x : ℝ) : ℝ :=
  hypCurve ((n - (d + 1) / 2 + 1 : ℕ) : ℝ) ((n - (d + 1) / 2 + d % 2 : ℕ) : ℝ) 1 x

private noncomputable def curveG2 (m d : ℕ) (x : ℝ) : ℝ :=
  hypCurve 1 ((m - (d + 1) / 2 + d % 2 : ℕ) : ℝ) ((m - (d + 1) / 2 + 1 : ℕ) : ℝ) x

private lemma floor_curveG1_nat {n d k : ℕ} (hk : 2 ≤ k) :
    ⌊curveG1 n d (k : ℝ)⌋ = ((k + oreBoundR1 n d k : ℕ) : ℤ) := by
  dsimp [curveG1]
  have h1 : (1 : ℝ) = ((1 : ℕ) : ℝ) := Nat.cast_one.symm
  rw [h1, floor_hypCurve_nat (by omega : 1 < k), oreBoundR1_def]
  congr 1; omega

private lemma floor_curveG2_nat {m d k : ℕ} (hk : m - (d + 1) / 2 + 2 ≤ k) :
    ⌊curveG2 m d (k : ℝ)⌋ =
      ((k + (1 + (m - (d + 1) / 2 + d % 2) / (k - (m - (d + 1) / 2) - 1)) : ℕ) : ℤ) := by
  dsimp [curveG2]
  have h1 : (1 : ℝ) = ((1 : ℕ) : ℝ) := Nat.cast_one.symm
  rw [h1, floor_hypCurve_nat (by omega : m - (d + 1) / 2 + 1 < k),
    show k - (m - (d + 1) / 2 + 1) = k - (m - (d + 1) / 2) - 1 by omega]
  congr 1; exact Nat.add_assoc k 1 _

/-- Whenever $\beta = n - \lceil d/2 \rceil > 0$, the hyperbolic intersection point
`oreCritPoint m n d` lies at or above the vertical asymptote
$\alpha + 1 = m - \lceil d/2 \rceil + 1$ of the second hyperbolic curve. -/
theorem alpha_add_one_le_oreCritPoint {m n d : ℕ} (hβ : 0 < n - (d + 1) / 2) :
    ((m - (d + 1) / 2 + 1 : ℕ) : ℝ) ≤ oreCritPoint m n d := by
  rw [oreCritPoint_def]; dsimp only
  set p := (d + 1) / 2
  set α : ℝ := ((m - p : ℕ) : ℝ)
  set β : ℝ := ((n - p : ℕ) : ℝ); set δ : ℝ := ((d % 2 : ℕ) : ℝ)
  set β' : ℝ := ((n - p + d % 2 : ℕ) : ℝ); set c : ℝ := (oreCritConst m n d : ℝ)
  have hβ_pos : 0 < β := Nat.cast_pos.mpr hβ
  have hβ'_eq : β' = β + δ := by dsimp [β', β, δ]; push_cast; ring
  have hc_eq : c = β - α * β - α := by dsimp [c]; rw [oreCritConst_eq_sub]; push_cast; ring
  have hdisc : c ^ 2 + 4 * α * β * β' - (α * β + β - α) ^ 2 = 4 * α * β * (α + δ) := by
    rw [hc_eq, hβ'_eq]; ring
  have hsq_le : (α * β + β - α) ^ 2 ≤ c ^ 2 + 4 * α * β * β' := by
    have : 0 ≤ 4 * α * β * (α + δ) := by positivity
    linarith
  have hsqrt_ge : α * β + β - α ≤ Real.sqrt (c ^ 2 + 4 * α * β * β') :=
    (le_abs_self _).trans ((Real.sqrt_sq_eq_abs _).symm.trans_le (Real.sqrt_le_sqrt hsq_le))
  have hdiv : α ≤ (-c + Real.sqrt (c ^ 2 + 4 * α * β * β')) / (2 * β) := by
    rw [le_div_iff₀ (by positivity : 0 < 2 * β)]; linarith
  have hlhs : ((m - p + 1 : ℕ) : ℝ) = α + 1 := by dsimp [α]; push_cast; ring
  linarith

private lemma curveG1_sub_curveG2_sign {m n d : ℕ} (hβ : 0 < n - (d + 1) / 2) {x : ℝ}
    (hx : ((m - (d + 1) / 2 + 1 : ℕ) : ℝ) < x) :
    ∃ P : ℝ, 0 < P ∧ curveG1 n d x - curveG2 m d x = P * (x - oreCritPoint m n d) := by
  set p := (d + 1) / 2; set α : ℝ := ((m - p : ℕ) : ℝ)
  set β : ℝ := ((n - p : ℕ) : ℝ); set δ : ℝ := ((d % 2 : ℕ) : ℝ)
  set α' : ℝ := ((m - p + d % 2 : ℕ) : ℝ); set β' : ℝ := ((n - p + d % 2 : ℕ) : ℝ)
  set c : ℝ := (oreCritConst m n d : ℝ); set D : ℝ := c ^ 2 + 4 * α * β * β'
  set u : ℝ := x - 1; set u₀ : ℝ := oreCritPoint m n d - 1
  have hβ1 : (1 : ℝ) ≤ β := Nat.one_le_cast.mpr hβ
  have hβ_pos : 0 < β := by linarith
  have hα_nonneg : 0 ≤ α := by positivity
  have hα'_eq : α' = α + δ := by dsimp [α', α, δ]; push_cast; ring
  have hβ'_eq : β' = β + δ := by dsimp [β', β, δ]; push_cast; ring
  have hc_eq : c = β - α * β - α := by dsimp [c]; rw [oreCritConst_eq_sub]; push_cast; ring
  have hmp1 : ((m - p + 1 : ℕ) : ℝ) = α + 1 := by dsimp [α]; push_cast; ring
  have hu_gt : α < u := by linarith
  have hu_pos : 0 < u := lt_of_le_of_lt hα_nonneg hu_gt
  have hua_pos : 0 < u - α := sub_pos.mpr hu_gt
  have hu₀_ge : α ≤ u₀ := by
    have h0 := alpha_add_one_le_oreCritPoint (m := m) hβ
    dsimp [u₀]; linarith
  have hD_nonneg : 0 ≤ D := by dsimp [D]; positivity
  have hu₀_lin : 2 * β * u₀ + c = Real.sqrt D := by
    have hdef : u₀ = (-c + Real.sqrt D) / (2 * β) := by
      dsimp [u₀, D, α, β, β', c]; rw [oreCritPoint_def]; dsimp only; ring
    rw [hdef]; field_simp [show (2 * β : ℝ) ≠ 0 by positivity]; ring
  have hquad0 : β * u₀ ^ 2 + c * u₀ - α * β' = 0 := by
    have hsq : (2 * β * u₀ + c) ^ 2 = c ^ 2 + 4 * α * β * β' := by
      rw [hu₀_lin, Real.sq_sqrt hD_nonneg]
    have hid : (2 * β * u₀ + c) ^ 2 - (c ^ 2 + 4 * α * β * β') =
        4 * β * (β * u₀ ^ 2 + c * u₀ - α * β') := by ring
    nlinarith
  have hlin_pos : 0 < β * (u + u₀) + c := by
    have hbase : 0 < 2 * β * α + c := by
      rw [hc_eq, show 2 * β * α + (β - α * β - α) = α * (β - 1) + β by ring]; nlinarith
    nlinarith
  refine ⟨(β * (u + u₀) + c) / (u * (u - α)), by positivity, ?_⟩
  have hdiff : curveG1 n d x - curveG2 m d x = β + β' / u - α' / (u - α) := by
    dsimp [curveG1, curveG2, hypCurve, u]
    have hnp1 : ((n - p + 1 : ℕ) : ℝ) = β + 1 := by dsimp [β]; push_cast; ring
    rw [hnp1, hmp1]; ring
  rw [hdiff, show x - oreCritPoint m n d = u - u₀ by dsimp [u, u₀]; ring]
  field_simp [ne_of_gt hu_pos, ne_of_gt hua_pos]
  calc (β * u + β') * (u - α) - u * α'
      = β * u ^ 2 + c * u - α * β' := by rw [hc_eq, hα'_eq, hβ'_eq]; ring
    _ = (β * u ^ 2 + c * u - α * β') - (β * u₀ ^ 2 + c * u₀ - α * β') := by rw [hquad0, sub_zero]
    _ = (β * (u + u₀) + c) * (u - u₀) := by ring

/-- For any integer `k ≥ m - (d + 1) / 2 + 2` satisfying `(k : ℝ) ≤ oreCritPoint m n d` (with
`0 < n - (d + 1) / 2`), the first discrete bound `oreBoundR1 n d k` does not exceed the finite
branch `1 + (m - (d + 1) / 2 + d % 2) / (k - (m - (d + 1) / 2) - 1)` of `oreBoundR2`. -/
theorem oreBoundR1_le_of_le_oreCritPoint {m n d k : ℕ}
    (hβ : 0 < n - (d + 1) / 2) (hk : m - (d + 1) / 2 + 2 ≤ k)
    (hle : (k : ℝ) ≤ oreCritPoint m n d) :
    oreBoundR1 n d k ≤ 1 + (m - (d + 1) / 2 + d % 2) / (k - (m - (d + 1) / 2) - 1) := by
  have hk_gt : ((m - (d + 1) / 2 + 1 : ℕ) : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : _ < k)
  obtain ⟨P, hP, hdiff⟩ := curveG1_sub_curveG2_sign hβ hk_gt
  have hfl := Int.floor_mono (show curveG1 n d (k : ℝ) ≤ curveG2 m d (k : ℝ) by nlinarith)
  rw [floor_curveG1_nat (by omega), floor_curveG2_nat hk, Nat.cast_le] at hfl
  omega

/-- For any integer `k ≥ m - (d + 1) / 2 + 2` satisfying `oreCritPoint m n d ≤ (k : ℝ)` (with
`0 < n - (d + 1) / 2`), the finite branch of `oreBoundR2` does not exceed `oreBoundR1 n d k`. -/
theorem le_oreBoundR1_of_oreCritPoint_le {m n d k : ℕ}
    (hβ : 0 < n - (d + 1) / 2) (hk : m - (d + 1) / 2 + 2 ≤ k)
    (hle : oreCritPoint m n d ≤ (k : ℝ)) :
    1 + (m - (d + 1) / 2 + d % 2) / (k - (m - (d + 1) / 2) - 1) ≤ oreBoundR1 n d k := by
  have hk_gt : ((m - (d + 1) / 2 + 1 : ℕ) : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : _ < k)
  obtain ⟨P, hP, hdiff⟩ := curveG1_sub_curveG2_sign hβ hk_gt
  have hfl := Int.floor_mono (show curveG2 m d (k : ℝ) ≤ curveG1 n d (k : ℝ) by nlinarith)
  rw [floor_curveG1_nat (by omega), floor_curveG2_nat hk, Nat.cast_le] at hfl
  omega

/-- When `3 ≤ d`, `d ≤ 2 * n`, and `2 ≤ k`, the top cap `n` is at most `oreBoundR1 n d k` if and
only if `k ≤ oreTopIntersect n d`. -/
theorem le_oreBoundR1_iff_le_oreTopIntersect {n d k : ℕ}
    (hd3 : 3 ≤ d) (hd2n : d ≤ 2 * n) (hk : 2 ≤ k) :
    n ≤ oreBoundR1 n d k ↔ k ≤ oreTopIntersect n d := by
  rw [oreBoundR1_def, oreTopIntersect_def]
  set p := (d + 1) / 2
  set β' := n - p + d % 2
  have h1 : n ≤ n - p + 1 + β' / (k - 1) ↔ p - 1 ≤ β' / (k - 1) := by omega
  have h2 : p - 1 ≤ β' / (k - 1) ↔ (p - 1) * (k - 1) ≤ β' :=
    Nat.le_div_iff_mul_le (by omega : 0 < k - 1)
  have h3 : (p - 1) * (k - 1) ≤ β' ↔ (k - 1) * (p - 1) ≤ β' := by rw [mul_comm]
  have h4 : (k - 1) * (p - 1) ≤ β' ↔ k - 1 ≤ β' / (p - 1) :=
    (Nat.le_div_iff_mul_le (by omega : 0 < p - 1)).symm
  exact h1.trans (h2.trans (h3.trans (h4.trans (by omega))))

private lemma one_add_alpha_prime_lt_right {m n d : ℕ}
    (hmn : m ≤ n) (hd2m : d ≤ 2 * m) (hrule : 4 ≤ d ∨ (d = 3 ∧ m < n)) :
    1 + (m - (d + 1) / 2 + d % 2) < n := by
  omega

/-- Whenever `m - (d + 1) / 2 + 2 ≤ oreTopIntersect n d` in the nontrivial hyperbolic regime
(`m ≤ n`, `d ≤ 2 * m`, `4 ≤ d ∨ (d = 3 ∧ m < n)`, `0 < n - (d + 1) / 2`), the floor of
`oreCritPoint m n d` is pinned to `m - (d + 1) / 2 + 1`. -/
theorem floor_oreCritPoint_eq_of_le_oreTopIntersect {m n d : ℕ}
    (hmn : m ≤ n) (hd2m : d ≤ 2 * m) (hrule : 4 ≤ d ∨ (d = 3 ∧ m < n))
    (hβ : 0 < n - (d + 1) / 2) (hln : m - (d + 1) / 2 + 2 ≤ oreTopIntersect n d) :
    ⌊oreCritPoint m n d⌋ = ((m - (d + 1) / 2 + 1 : ℕ) : ℤ) := by
  have hlow : ((m - (d + 1) / 2 + 1 : ℕ) : ℝ) ≤ oreCritPoint m n d :=
    alpha_add_one_le_oreCritPoint hβ
  have hup : oreCritPoint m n d < ((m - (d + 1) / 2 + 2 : ℕ) : ℝ) := by
    by_contra! hge
    have hr1_le := oreBoundR1_le_of_le_oreCritPoint hβ le_rfl hge
    have hn_le : n ≤ oreBoundR1 n d (m - (d + 1) / 2 + 2) :=
      (le_oreBoundR1_iff_le_oreTopIntersect (by omega) (by omega) (by omega)).mpr hln
    have hdiv := Nat.div_le_self (m - (d + 1) / 2 + d % 2)
      ((m - (d + 1) / 2 + 2) - (m - (d + 1) / 2) - 1)
    have htop := one_add_alpha_prime_lt_right hmn hd2m hrule
    omega
  rw [Int.floor_eq_iff]
  refine ⟨by exact_mod_cast hlow, ?_⟩
  have hcast : (((m - (d + 1) / 2 + 1 : ℕ) : ℤ) : ℝ) + 1 =
      ((m - (d + 1) / 2 + 2 : ℕ) : ℝ) := by push_cast; ring
  linarith

private lemma oreRightBound_eq_right_of_le_top_of_le_alpha {m n d k : ℕ}
    (hd3 : 3 ≤ d) (hd2n : d ≤ 2 * n) (hk2 : 2 ≤ k)
    (hk_ln : k ≤ oreTopIntersect n d) (hk_α : k ≤ m - (d + 1) / 2 + 1) :
    oreRightBound m n d k = n := by
  rw [oreRightBound_eq_ite, ite_eq_right (by omega : ¬ m - (d + 1) / 2 + 2 ≤ k)]
  exact min_eq_left ((le_oreBoundR1_iff_le_oreTopIntersect hd3 hd2n hk2).mpr hk_ln)

private lemma oreRightBound_eq_r1_of_top_lt_of_le_crit {m n d k : ℕ}
    (hd3 : 3 ≤ d) (hd2n : d ≤ 2 * n) (hβ : 0 < n - (d + 1) / 2)
    (hk2 : 2 ≤ k) (hk_ln : oreTopIntersect n d < k) (hk_crit : (k : ℝ) ≤ oreCritPoint m n d) :
    oreRightBound m n d k = oreBoundR1 n d k := by
  have hr1_lt : oreBoundR1 n d k < n := by
    by_contra! hge
    have := (le_oreBoundR1_iff_le_oreTopIntersect hd3 hd2n hk2).mp hge
    omega
  rw [oreRightBound_eq_ite]
  split_ifs with hkα
  · rw [min_eq_left (oreBoundR1_le_of_le_oreCritPoint hβ hkα hk_crit), min_eq_right hr1_lt.le]
  · exact min_eq_right hr1_lt.le

private lemma oreRightBound_eq_r2_of_crit_le {m n d k : ℕ}
    (hmn : m ≤ n) (hd2m : d ≤ 2 * m) (hrule : 4 ≤ d ∨ (d = 3 ∧ m < n))
    (hβ : 0 < n - (d + 1) / 2) (hkα : m - (d + 1) / 2 + 2 ≤ k)
    (hk_crit : oreCritPoint m n d ≤ (k : ℝ)) :
    oreRightBound m n d k =
      1 + (m - (d + 1) / 2 + d % 2) / (k - (m - (d + 1) / 2) - 1) := by
  rw [oreRightBound_eq_ite, ite_eq_left hkα]
  have hr2_le_r1 := le_oreBoundR1_of_oreCritPoint_le hβ hkα hk_crit
  have hr2_lt_n : 1 + (m - (d + 1) / 2 + d % 2) / (k - (m - (d + 1) / 2) - 1) < n := by
    have hdiv := Nat.div_le_self (m - (d + 1) / 2 + d % 2) (k - (m - (d + 1) / 2) - 1)
    have htop := one_add_alpha_prime_lt_right hmn hd2m hrule
    omega
  rw [min_eq_right hr2_le_r1, min_eq_right hr2_lt_n.le]

private lemma add_oreRightBound_le_sup_regime2 {m n d l : ℕ}
    (hmn : m ≤ n) (hd2m : d ≤ 2 * m) (hrule : 4 ≤ d ∨ (d = 3 ∧ m < n))
    (hβ : 0 < n - (d + 1) / 2) (hl2 : 2 ≤ l) (hlm : l ≤ m)
    (hln_lt_l : oreTopIntersect n d < l) (hreg2 : (l : ℝ) ≤ oreCritPoint m n d) :
    l + oreRightBound m n d l ≤
      (oreCandidateSet m n d).sup fun k ↦ k + oreRightBound m n d k := by
  have hd3 : 3 ≤ d := by omega
  have hd2n : d ≤ 2 * n := by omega
  have hm2 : 2 ≤ m := by omega
  let f₀ : ℕ := Int.toNat ⌊oreCritPoint m n d⌋
  have hl_le_fl : (l : ℤ) ≤ ⌊oreCritPoint m n d⌋ := Int.le_floor.mpr hreg2
  have hf₀_coe : (f₀ : ℤ) = ⌊oreCritPoint m n d⌋ := Int.toNat_of_nonneg (by omega)
  have hl_f₀ : l ≤ f₀ := by omega
  let R₂ : ℕ := min m f₀
  have hl_R₂ : l ≤ R₂ := le_min hlm hl_f₀
  have hR₂_2 : 2 ≤ R₂ := hl2.trans hl_R₂
  have hR₂_m : R₂ ≤ m := min_le_left _ _
  have hR₂_ln : oreTopIntersect n d < R₂ := lt_of_lt_of_le hln_lt_l hl_R₂
  have hR₂_crit : (R₂ : ℝ) ≤ oreCritPoint m n d := by
    have h1 : (R₂ : ℝ) ≤ (f₀ : ℝ) := Nat.cast_le.mpr (min_le_right _ _)
    have h2 : (f₀ : ℝ) = (⌊oreCritPoint m n d⌋ : ℝ) := by exact_mod_cast hf₀_coe
    exact (h1.trans_eq h2).trans (Int.floor_le _)
  have hR₂_mem : R₂ ∈ oreCandidateSet m n d := by
    rcases min_choice m f₀ with h | h
    · rw [show R₂ = m from h]; exact self_mem_oreCandidateSet hm2
    · exact mem_oreCandidateSet_of_coe_eq_floor hR₂_2 hR₂_m (by rw [show R₂ = f₀ from h, hf₀_coe])
  have hval_l : ((l + oreRightBound m n d l : ℕ) : ℤ) = ⌊curveG1 n d (l : ℝ)⌋ := by
    rw [floor_curveG1_nat hl2,
      oreRightBound_eq_r1_of_top_lt_of_le_crit hd3 hd2n hβ hl2 hln_lt_l hreg2]
  have hval_R₂ : ((R₂ + oreRightBound m n d R₂ : ℕ) : ℤ) = ⌊curveG1 n d (R₂ : ℝ)⌋ := by
    rw [floor_curveG1_nat hR₂_2,
      oreRightBound_eq_r1_of_top_lt_of_le_crit hd3 hd2n hβ hR₂_2 hR₂_ln hR₂_crit]
  by_cases hln2 : oreTopIntersect n d < 2
  · have h2_crit : ((2 : ℕ) : ℝ) ≤ oreCritPoint m n d := (Nat.cast_le.mpr hl2).trans hreg2
    have hval_2 : ((2 + oreRightBound m n d 2 : ℕ) : ℤ) = ⌊curveG1 n d ((2 : ℕ) : ℝ)⌋ := by
      rw [floor_curveG1_nat (k := 2) le_rfl,
        oreRightBound_eq_r1_of_top_lt_of_le_crit hd3 hd2n hβ (k := 2) le_rfl hln2 h2_crit]
    have hconv : curveG1 n d (l : ℝ) ≤
        max (curveG1 n d ((2 : ℕ) : ℝ)) (curveG1 n d (R₂ : ℝ)) :=
      hypCurve_le_max_of_mem_Icc (by positivity) (by norm_num)
        (Nat.cast_le.mpr hl2) (Nat.cast_le.mpr hl_R₂)
    have hfl_le := floor_le_max_floor hconv
    rw [← hval_l, ← hval_2, ← hval_R₂, ← Nat.cast_max, Nat.cast_le] at hfl_le
    exact hfl_le.trans (max_le
      (Finset.le_sup (f := fun k ↦ k + oreRightBound m n d k) (two_mem_oreCandidateSet hm2))
      (Finset.le_sup (f := fun k ↦ k + oreRightBound m n d k) hR₂_mem))
  · have h2_ln : 2 ≤ oreTopIntersect n d := Nat.le_of_not_lt hln2
    have hln_mem : oreTopIntersect n d ∈ oreCandidateSet m n d :=
      oreTopIntersect_mem_oreCandidateSet h2_ln (hln_lt_l.le.trans hlm)
    have hln_α : oreTopIntersect n d ≤ m - (d + 1) / 2 + 1 := by
      by_contra! hα2
      have hα2' : m - (d + 1) / 2 + 2 ≤ oreTopIntersect n d := hα2
      have hfl := floor_oreCritPoint_eq_of_le_oreTopIntersect hmn hd2m hrule hβ hα2'
      have hup := (Int.floor_eq_iff.mp hfl).2
      have hl_ge : ((m - (d + 1) / 2 + 2 : ℕ) : ℝ) ≤ (l : ℝ) :=
        Nat.cast_le.mpr (hα2'.trans hln_lt_l.le)
      push_cast at hup hl_ge; linarith
    have hR_ln : oreRightBound m n d (oreTopIntersect n d) = n :=
      oreRightBound_eq_right_of_le_top_of_le_alpha hd3 hd2n h2_ln le_rfl hln_α
    let p := (d + 1) / 2
    let β' := n - p + d % 2
    let x_n : ℝ := 1 + (β' : ℝ) / ((p - 1 : ℕ) : ℝ)
    have hp1_pos : 0 < p - 1 := by omega
    have hp1_real : (0 : ℝ) < ((p - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr hp1_pos
    have hβ'_real : (0 : ℝ) < (β' : ℝ) := Nat.cast_pos.mpr (by dsimp [β', p]; omega)
    have h1_lt_xn : 1 < x_n := by dsimp [x_n]; linarith [div_pos hβ'_real hp1_real]
    have hxn_le_l : x_n ≤ (l : ℝ) := by
      have hdiv_lt : (β' : ℝ) / ((p - 1 : ℕ) : ℝ) < ((β' / (p - 1) : ℕ) : ℝ) + 1 := by
        rw [div_lt_iff₀ hp1_real]
        have h1 := Nat.div_add_mod β' (p - 1)
        have h2 := Nat.mod_lt β' hp1_pos
        exact_mod_cast (show β' < (β' / (p - 1) + 1) * (p - 1) by nlinarith)
      have hln_def : ((oreTopIntersect n d : ℕ) : ℝ) = 1 + ((β' / (p - 1) : ℕ) : ℝ) := by
        rw [oreTopIntersect_def]; dsimp [β', p]; push_cast; ring
      have hln_succ : (oreTopIntersect n d : ℝ) + 1 ≤ (l : ℝ) := by exact_mod_cast hln_lt_l
      dsimp [x_n]; linarith
    have hg1_xn : curveG1 n d x_n = ((n + 1 : ℕ) : ℝ) + (β' : ℝ) / ((p - 1 : ℕ) : ℝ) := by
      dsimp [curveG1, hypCurve, x_n, β', p]
      have hsub : 1 + ((n - (d + 1) / 2 + d % 2 : ℕ) : ℝ) / (((d + 1) / 2 - 1 : ℕ) : ℝ) - 1 =
          ((n - (d + 1) / 2 + d % 2 : ℕ) : ℝ) / (((d + 1) / 2 - 1 : ℕ) : ℝ) := by ring
      rw [hsub, div_div_cancel₀ (ne_of_gt hβ'_real)]
      have hcast : ((n - (d + 1) / 2 + 1 : ℕ) : ℝ) + (((d + 1) / 2 - 1 : ℕ) : ℝ) = (n : ℝ) := by
        exact_mod_cast (show (n - (d + 1) / 2 + 1) + ((d + 1) / 2 - 1) = n by omega)
      push_cast at hcast ⊢; linarith
    have hval_xn : ⌊curveG1 n d x_n⌋ =
        ((oreTopIntersect n d + oreRightBound m n d (oreTopIntersect n d) : ℕ) : ℤ) := by
      rw [hg1_xn, floor_nat_add_div hp1_pos, hR_ln, oreTopIntersect_def]
      congr 1; dsimp [β', p]; omega
    have hconv : curveG1 n d (l : ℝ) ≤ max (curveG1 n d x_n) (curveG1 n d (R₂ : ℝ)) :=
      hypCurve_le_max_of_mem_Icc (by positivity) h1_lt_xn hxn_le_l (Nat.cast_le.mpr hl_R₂)
    have hfl_le := floor_le_max_floor hconv
    rw [← hval_l, hval_xn, ← hval_R₂, ← Nat.cast_max, Nat.cast_le] at hfl_le
    exact hfl_le.trans (max_le
      (Finset.le_sup (f := fun k ↦ k + oreRightBound m n d k) hln_mem)
      (Finset.le_sup (f := fun k ↦ k + oreRightBound m n d k) hR₂_mem))

/-- Discrete secant-convex optimization over `oreCandidateSet`: in the nontrivial hyperbolic regime
(`m ≤ n`, `d ≤ 2 * m`, `4 ≤ d ∨ (d = 3 ∧ m < n)`, `0 < n - (d + 1) / 2`), every integer
`l ∈ [2, m]` satisfies
`l + oreRightBound m n d l ≤ (oreCandidateSet m n d).sup fun k ↦ k + oreRightBound m n d k`. -/
theorem add_oreRightBound_le_sup_oreCandidateSet {m n d l : ℕ}
    (hmn : m ≤ n) (hd2m : d ≤ 2 * m) (hrule : 4 ≤ d ∨ (d = 3 ∧ m < n))
    (hβ : 0 < n - (d + 1) / 2) (hl2 : 2 ≤ l) (hlm : l ≤ m) :
    l + oreRightBound m n d l ≤
      (oreCandidateSet m n d).sup fun k ↦ k + oreRightBound m n d k := by
  have hd3 : 3 ≤ d := by omega
  have hd2n : d ≤ 2 * n := by omega
  have hm2 : 2 ≤ m := by omega
  have le_sup_of_mem : ∀ {k : ℕ}, k ∈ oreCandidateSet m n d →
      k + oreRightBound m n d k ≤
        (oreCandidateSet m n d).sup fun k ↦ k + oreRightBound m n d k :=
    fun hk ↦ Finset.le_sup (f := fun k ↦ k + oreRightBound m n d k) hk
  by_cases hreg1 : l ≤ oreTopIntersect n d ∧ l ≤ m - (d + 1) / 2 + 1
  · let M₁ := min m (min (oreTopIntersect n d) (m - (d + 1) / 2 + 1))
    have hl_M₁ : l ≤ M₁ := le_min hlm (le_min hreg1.1 hreg1.2)
    have hM₁_2 : 2 ≤ M₁ := hl2.trans hl_M₁
    have hM₁_m : M₁ ≤ m := min_le_left _ _
    have hM₁_ln : M₁ ≤ oreTopIntersect n d := (min_le_right _ _).trans (min_le_left _ _)
    have hM₁_α : M₁ ≤ m - (d + 1) / 2 + 1 := (min_le_right _ _).trans (min_le_right _ _)
    have hRl := oreRightBound_eq_right_of_le_top_of_le_alpha hd3 hd2n hl2 hreg1.1 hreg1.2
    have hRM₁ := oreRightBound_eq_right_of_le_top_of_le_alpha hd3 hd2n hM₁_2 hM₁_ln hM₁_α
    have hM₁_mem : M₁ ∈ oreCandidateSet m n d := by
      rcases min_choice m (min (oreTopIntersect n d) (m - (d + 1) / 2 + 1)) with h | h
      · rw [show M₁ = m from h]; exact self_mem_oreCandidateSet hm2
      · by_cases hln_eq : M₁ = oreTopIntersect n d
        · rw [hln_eq]; exact oreTopIntersect_mem_oreCandidateSet (by omega) (by omega)
        · have heq : M₁ = m - (d + 1) / 2 + 1 := by
            rcases min_choice (oreTopIntersect n d) (m - (d + 1) / 2 + 1) with h' | h'
            · exact False.elim (hln_eq (h.trans h'))
            · exact h.trans h'
          have hfl := floor_oreCritPoint_eq_of_le_oreTopIntersect hmn hd2m hrule hβ (by omega)
          exact mem_oreCandidateSet_of_coe_eq_floor hM₁_2 hM₁_m (by rw [heq, hfl])
    calc l + oreRightBound m n d l = l + n := by rw [hRl]
      _ ≤ M₁ + n := Nat.add_le_add_right hl_M₁ n
      _ = M₁ + oreRightBound m n d M₁ := by rw [hRM₁]
      _ ≤ _ := le_sup_of_mem hM₁_mem
  · by_cases hreg2 : (l : ℝ) ≤ oreCritPoint m n d
    · have hln_lt_l : oreTopIntersect n d < l := by
        by_contra! hle
        have hα2_l : m - (d + 1) / 2 + 2 ≤ l := by omega
        have hfl := floor_oreCritPoint_eq_of_le_oreTopIntersect hmn hd2m hrule hβ (hα2_l.trans hle)
        have hup := (Int.floor_eq_iff.mp hfl).2
        have hl_ge : ((m - (d + 1) / 2 + 2 : ℕ) : ℝ) ≤ (l : ℝ) := Nat.cast_le.mpr hα2_l
        push_cast at hup hl_ge; linarith
      exact add_oreRightBound_le_sup_regime2 hmn hd2m hrule hβ hl2 hlm hln_lt_l hreg2
    · have hl₀_lt : oreCritPoint m n d < (l : ℝ) := lt_of_not_ge hreg2
      have hα2_l : m - (d + 1) / 2 + 2 ≤ l := by
        have : m - (d + 1) / 2 + 1 < l :=
          Nat.cast_lt.mp (lt_of_le_of_lt (alpha_add_one_le_oreCritPoint hβ) hl₀_lt)
        omega
      let c₀ : ℕ := Int.toNat ⌈oreCritPoint m n d⌉
      have h1_l₀ : (1 : ℝ) ≤ oreCritPoint m n d := one_le_oreCritPoint hβ
      have hc₀_coe : (c₀ : ℤ) = ⌈oreCritPoint m n d⌉ :=
        Int.toNat_of_nonneg (Int.ceil_nonneg (by linarith))
      have hc₀_l : c₀ ≤ l := by
        have hceil_le : ⌈oreCritPoint m n d⌉ ≤ (l : ℤ) := Int.ceil_le.mpr hl₀_lt.le
        omega
      let L₃ : ℕ := max (m - (d + 1) / 2 + 2) c₀
      have hα2_L₃ : m - (d + 1) / 2 + 2 ≤ L₃ := le_max_left _ _
      have hL₃_l : L₃ ≤ l := max_le hα2_l hc₀_l
      have hL₃_m : L₃ ≤ m := hL₃_l.trans hlm
      have hα2_m : m - (d + 1) / 2 + 2 ≤ m := hα2_L₃.trans hL₃_m
      have hl₀_L₃ : oreCritPoint m n d ≤ (L₃ : ℝ) := by
        have h1 : (c₀ : ℝ) ≤ (L₃ : ℝ) := Nat.cast_le.mpr (le_max_right _ _)
        have h2 : (c₀ : ℝ) = (⌈oreCritPoint m n d⌉ : ℝ) := by exact_mod_cast hc₀_coe
        exact (Int.le_ceil _).trans (h2.symm.trans_le h1)
      have hL₃_mem : L₃ ∈ oreCandidateSet m n d := by
        rcases max_choice (m - (d + 1) / 2 + 2) c₀ with h | h
        · rw [show L₃ = m - (d + 1) / 2 + 2 from h]; exact alpha_add_two_mem_oreCandidateSet hα2_m
        · exact mem_oreCandidateSet_of_coe_eq_ceil (by omega) hL₃_m
            (by rw [show L₃ = c₀ from h, hc₀_coe])
      have hval_L₃ : ((L₃ + oreRightBound m n d L₃ : ℕ) : ℤ) = ⌊curveG2 m d (L₃ : ℝ)⌋ := by
        rw [floor_curveG2_nat hα2_L₃,
          oreRightBound_eq_r2_of_crit_le hmn hd2m hrule hβ hα2_L₃ hl₀_L₃]
      have hval_l : ((l + oreRightBound m n d l : ℕ) : ℤ) = ⌊curveG2 m d (l : ℝ)⌋ := by
        rw [floor_curveG2_nat hα2_l,
          oreRightBound_eq_r2_of_crit_le hmn hd2m hrule hβ hα2_l hl₀_lt.le]
      have hval_m : ((m + oreRightBound m n d m : ℕ) : ℤ) = ⌊curveG2 m d (m : ℝ)⌋ := by
        rw [floor_curveG2_nat hα2_m, oreRightBound_eq_r2_of_crit_le hmn hd2m hrule hβ hα2_m
          (hl₀_lt.le.trans (Nat.cast_le.mpr hlm))]
      have hconv : curveG2 m d (l : ℝ) ≤ max (curveG2 m d (L₃ : ℝ)) (curveG2 m d (m : ℝ)) :=
        hypCurve_le_max_of_mem_Icc (by positivity) (Nat.cast_lt.mpr (by omega))
          (Nat.cast_le.mpr hL₃_l) (Nat.cast_le.mpr hlm)
      have hfl_le := floor_le_max_floor hconv
      rw [← hval_l, ← hval_L₃, ← hval_m, ← Nat.cast_max, Nat.cast_le] at hfl_le
      exact hfl_le.trans (max_le (le_sup_of_mem hL₃_mem)
        (le_sup_of_mem (self_mem_oreCandidateSet hm2)))

/-- In the nontrivial hyperbolic regime (`m ≤ n`, `d ≤ 2 * m`, `4 ≤ d ∨ (d = 3 ∧ m < n)`, and
`0 < n - (d + 1) / 2`), every integer `l ∈ [2, m]` satisfies
`l + oreRightBound m n d l ≤ maxForestNumOre m n d`. -/
theorem add_oreRightBound_le_maxForestNumOre_of_mem_Icc {m n d l : ℕ}
    (hmn : m ≤ n) (hd2m : d ≤ 2 * m) (hrule : 4 ≤ d ∨ (d = 3 ∧ m < n))
    (hβ : 0 < n - (d + 1) / 2) (hl2 : 2 ≤ l) (hlm : l ≤ m) :
    l + oreRightBound m n d l ≤ maxForestNumOre m n d := by
  have hnot1 : ¬ (d = 2 ∨ (d = 3 ∧ m = n)) := by omega
  rw [maxForestNumOre_of_beta_pos hnot1 hβ]
  exact (add_oreRightBound_le_sup_oreCandidateSet hmn hd2m hrule hβ hl2 hlm).trans
    (le_max_right _ _)

end DiscreteOptimization

/-! ### 5. Main Upper-Bound Theorems -/

section MainUpperBound

/-- Upper bound on the forest number over the canonical Ore bipartite family: for `2 ≤ m ≤ n`,
`2 ≤ d ≤ 2 * m`, and every `B ∈ bipartiteOreFamily m n d`, `forestNum B ≤ maxForestNumOre m n d`. -/
theorem forestNum_le_maxForestNumOre {m n d : ℕ}
    (hm : 2 ≤ m) (hmn : m ≤ n) (hd2 : 2 ≤ d) (hd2m : d ≤ 2 * m)
    {B : SimpleGraph (Fin m ⊕ Fin n)} (hB : B ∈ bipartiteOreFamily m n d) :
    forestNum B ≤ maxForestNumOre m n d := by
  by_cases h1 : d = 2 ∨ (d = 3 ∧ m = n)
  · rw [maxForestNumOre_of_rule1 h1]
    calc forestNum B ≤ Fintype.card (Fin m ⊕ Fin n) := forestNum_le_card B
      _ = m + n := by simp
  · have hrule : 4 ≤ d ∨ (d = 3 ∧ m < n) := by omega
    rcases Nat.eq_zero_or_pos (n - (d + 1) / 2) with hβ | hβ
    · rw [maxForestNumOre_of_beta_eq_zero h1 hβ]
      exact forestNum_le_of_beta_eq_zero hmn hd2m hrule hβ hB
    · refine forestNum_le_iff.mpr fun S hS ↦ ?_
      by_cases hcard : S.card ≤ n + 1
      · exact hcard.trans (right_add_one_le_maxForestNumOre (Nat.one_le_of_lt hm))
      · obtain ⟨l, r, hl2, hlm, _, hr, hScard⟩ :=
          exists_partition_of_mem_bipartiteOreFamily hmn hd2m hB hS (by omega)
        calc S.card = l + r := hScard
          _ ≤ l + oreRightBound m n d l := Nat.add_le_add_left hr l
          _ ≤ maxForestNumOre m n d :=
              add_oreRightBound_le_maxForestNumOre_of_mem_Icc hmn hd2m hrule hβ hl2 hlm

/-- Family-supremum form of the Ore bipartite forest-number upper bound: for `2 ≤ m ≤ n` and
`2 ≤ d ≤ 2 * m`, `sSup (forestNum '' bipartiteOreFamily m n d) ≤ maxForestNumOre m n d`. -/
theorem sSup_forestNum_bipartiteOreFamily_le {m n d : ℕ}
    (hm : 2 ≤ m) (hmn : m ≤ n) (hd2 : 2 ≤ d) (hd2m : d ≤ 2 * m) :
    sSup (forestNum '' bipartiteOreFamily m n d) ≤ maxForestNumOre m n d := by
  refine csSup_le ((bipartiteOreFamily_nonempty hm hmn hd2m).image forestNum) ?_
  rintro _ ⟨B, hB, rfl⟩
  exact forestNum_le_maxForestNumOre hm hmn hd2 hd2m hB

/-- General finite-graph form of the Ore bipartite forest-number upper bound: if a finite simple
graph `G` admits a vertex-covering bipartition `G.IsBipartiteWith X Y` (`X ∪ Y = Set.univ`) with
`X.ncard = m`, `Y.ncard = n`, `2 ≤ m ≤ n`, `2 ≤ d ≤ 2 * m`, and `d ≤ bipartiteOreSigma2 G X Y`,
then `forestNum G ≤ maxForestNumOre m n d`. -/
theorem IsBipartiteWith.forestNum_le_maxForestNumOre {V : Type*} [Finite V] {G : SimpleGraph V}
    {X Y : Set V} {m n d : ℕ}
    (hB : G.IsBipartiteWith X Y) (hcov : X ∪ Y = Set.univ)
    (hX : X.ncard = m) (hY : Y.ncard = n)
    (hm : 2 ≤ m) (hmn : m ≤ n) (hd2 : 2 ≤ d) (hd2m : d ≤ 2 * m)
    (hd : d ≤ bipartiteOreSigma2 G X Y) :
    forestNum G ≤ maxForestNumOre m n d := by
  obtain ⟨B, hBmem, heq⟩ := exists_mem_bipartiteOreFamily_forestNum_eq hB hcov hX hY hd
  exact heq ▸ Papers.arxiv_2606_26761.forestNum_le_maxForestNumOre hm hmn hd2 hd2m hBmem

end MainUpperBound

end Papers.arxiv_2606_26761
