module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vladislav Taranchuk, "$K_{2, t+1}$-free
   graphs containing an optimal number of $K_{t, t}$'s", arXiv:2606.02855,
   https://arxiv.org/abs/2606.02855v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.ExtremalGraphTheory.CompleteBipartiteCopy
public import PaperLib.Combinatorics.MinDegreeThreshold.NeighborhoodVC
public import Papers.arxiv_2606_02855.Construction

/-!
# Affine Common-Neighborhood Lines, Intersection Dichotomy, and Bad-Pair Recovery

This module formalizes the $F$-affine line common-neighborhood structure in $\Gamma_{t, e}$,
the complete-bipartite vs. complete-tripartite intersection dichotomy, and the recovery of
degenerate configurations from self-algebraically-adjacent vertices in Vladislav Taranchuk,
*"$K_{2, t+1}$-free graphs containing an optimal number of $K_{t, t}$'s"* (`arXiv:2606.02855v1`),
under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2606_02855.affineLine`: the $F$-affine line
  $M(v, w) = \{w + m \cdot (v - w) : m \in F\} \subseteq K \times R_L$, together with symmetry,
  cardinality $|F|$ when $v \neq w$, distinctness of first coordinates when $v_1 \neq w_1$, and
  two-point uniqueness (`affineLine_eq_of_mem`, `card_inter_affineLine_le_one`).
* `Papers.arxiv_2606_02855.commonAlgNeighborFinset`: the finite set $N(v, w)$ of common
  algebraic neighbors of $v$ and $w$, its explicit coordinate description via `neighborAtFst`,
  cardinality $|F|$ for $v_1 \neq w_1$, $F$-affine line structure
  (`exists_affineLine_eq_commonAlgNeighborFinset`), and equality with the graph common
  neighborhood when $v$ and $w$ are non-adjacent.
* `Papers.arxiv_2606_02855.algAdj_of_mem_affineLine_of_mem_commonAlgNeighborFinset`,
  `Papers.arxiv_2606_02855.lemma_ktt`,
  `Papers.arxiv_2606_02855.eq_commonAlgNeighborFinset_of_card_eq`,
  `Papers.arxiv_2606_02855.commonAlgNeighborFinset_eq_affineLine`: complete algebraic adjacency
  between $M(v, w)$ and $N(v, w)$ and mutual uniqueness of $M$ and $N$.
* `Papers.arxiv_2606_02855.card_inter_affineLine_commonAlgNeighborFinset_eq_zero_or_one`,
  `Papers.arxiv_2606_02855.isCompleteBipartiteSubgraphWith_of_card_inter_eq_zero`,
  `Papers.arxiv_2606_02855.completeTripartiteGraph_isContained_of_mem_inter`,
  `Papers.arxiv_2606_02855.completeTripartiteGraph_isContained_of_card_inter_eq_one`:
  intersection dichotomy $|M \cap N| \in \{0, 1\}$ producing either $K_{|F|, |F|}$ or
  `SimpleGraph.completeTripartiteGraph` ($K_{1, |F|-1, |F|-1}$) in `gammaGraph hL`.
* `Papers.arxiv_2606_02855.algAdj_self_of_mem_inter`,
  `Papers.arxiv_2606_02855.gammaGraph_adj_of_mem_symmDiff`,
  `Papers.arxiv_2606_02855.linePair_eq_of_mem_symmDiff`,
  `Papers.arxiv_2606_02855.bad_configuration_recovery`: recovery of any intersecting pair
  $\{M, N\}$ from $z \in M \cap N$ and any $u \in M \triangle N$ (in particular $u = v$).

## Source correspondence

* Section 2, Lemma 2.3 and its proof and uniqueness remarks
  (`Turan__1_.tex`, lines 166–198): `affineLine`, `commonAlgNeighborFinset`,
  `commonAlgNeighborFinset_eq_image_filter`, `exists_affineLine_eq_commonAlgNeighborFinset`,
  `commonAlgNeighborFinset_eq_filter_gammaGraph_adj`,
  `algAdj_of_mem_affineLine_of_mem_commonAlgNeighborFinset`, `lemma_ktt`,
  `eq_commonAlgNeighborFinset_of_card_eq`, `commonAlgNeighborFinset_eq_affineLine`.
* Section 2, Intersection dichotomy following Lemma 2.3 (`Turan__1_.tex`, line 200):
  `affineLine_ne_commonAlgNeighborFinset`,
  `card_inter_affineLine_commonAlgNeighborFinset_eq_zero_or_one`,
  `isCompleteBipartiteSubgraphWith_of_card_inter_eq_zero`,
  `isCompleteBipartitePair_of_card_inter_eq_zero`,
  `completeTripartiteGraph_isContained_of_mem_inter`,
  `completeTripartiteGraph_isContained_of_card_inter_eq_one`.
* Section 2, Proof of Theorem 1.1, line-pair multiplicity and bad-configuration bound
  (`Turan__1_.tex`, lines 203 and 209–215): `mem_affineLine_of_mem_sym2`,
  `card_sym2_sub_parts_le`, `algAdj_self_of_mem_inter`, `gammaGraph_adj_of_mem_symmDiff`,
  `linePair_eq_of_mem_symmDiff`, `bad_configuration_recovery`,
  `card_self_algAdj_and_gammaGraph_adj_le`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2606_02855

open Polynomial SimpleGraph Finset

/-! ### 1. $F$-Affine Lines in $V = K \times R_L$ -/

section AffineLine

variable {F K : Type*} [Field F] [Fintype F] [Field K] [Algebra F K]
variable {L : K[X]}

/-- The $F$-affine line $\{w + m \cdot (v - w) : m \in F\}$ in $V = K \times R_L$ spanned by
vertices $v$ and $w$ (collapsing to $\{v\}$ when $v = w$). -/
noncomputable def affineLine (hL : L.IsQLinearized (Nat.card F))
    (v w : Vertex hL) : Finset (Vertex hL) :=
  let _ := Classical.decEq (Vertex hL)
  Finset.univ.image fun m : F ↦ w + m • (v - w)

/-- Explicit unfolding of `affineLine`. -/
theorem affineLine_def (hL : L.IsQLinearized (Nat.card F)) (v w : Vertex hL) :
    affineLine hL v w =
      (let _ := Classical.decEq (Vertex hL)
       Finset.univ.image fun m : F ↦ w + m • (v - w)) := by
  rfl

/-- Membership characterization for `affineLine hL v w`. -/
@[simp]
theorem mem_affineLine_iff (hL : L.IsQLinearized (Nat.card F)) {u v w : Vertex hL} :
    u ∈ affineLine hL v w ↔ ∃ m : F, w + m • (v - w) = u := by
  rw [affineLine_def]
  let _ := Classical.decEq (Vertex hL)
  simp

/-- Representation of `affineLine hL v w` as a `Finset.image` under any `DecidableEq` instance. -/
theorem affineLine_eq_image (hL : L.IsQLinearized (Nat.card F)) [DecidableEq (Vertex hL)]
    (v w : Vertex hL) :
    affineLine hL v w = Finset.univ.image fun m : F ↦ w + m • (v - w) := by
  ext u
  simp

/-- The first generator $v$ belongs to `affineLine hL v w`. -/
theorem left_mem_affineLine (hL : L.IsQLinearized (Nat.card F)) (v w : Vertex hL) :
    v ∈ affineLine hL v w :=
  (mem_affineLine_iff hL).mpr ⟨1, by simp⟩

/-- The second generator $w$ belongs to `affineLine hL v w`. -/
theorem right_mem_affineLine (hL : L.IsQLinearized (Nat.card F)) (v w : Vertex hL) :
    w ∈ affineLine hL v w :=
  (mem_affineLine_iff hL).mpr ⟨0, by simp⟩

/-- When $v = w$, `affineLine hL v v` is the singleton $\{v\}$. -/
@[simp]
theorem affineLine_self (hL : L.IsQLinearized (Nat.card F)) (v : Vertex hL) :
    affineLine hL v v = {v} := by
  ext u
  simp [eq_comm]

/-- Symmetry of the $F$-affine line in its two spanning vertices. -/
theorem affineLine_comm (hL : L.IsQLinearized (Nat.card F)) (v w : Vertex hL) :
    affineLine hL v w = affineLine hL w v := by
  ext u
  rw [mem_affineLine_iff, mem_affineLine_iff]
  constructor <;> rintro ⟨m, rfl⟩ <;> refine ⟨1 - m, ?_⟩
  · rw [sub_smul, one_smul, smul_sub, smul_sub]
    abel
  · rw [sub_smul, one_smul, smul_sub, smul_sub]
    abel

/-- `affineLine` depends only on the unordered pair `s(v, w)`. -/
theorem affineLine_eq_of_sym2_eq (hL : L.IsQLinearized (Nat.card F))
    {v₁ w₁ v₂ w₂ : Vertex hL} (h : s(v₁, w₁) = s(v₂, w₂)) :
    affineLine hL v₁ w₁ = affineLine hL v₂ w₂ := by
  rcases Sym2.eq_iff.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rfl
  · exact affineLine_comm hL v₁ w₁

/-- Both endpoints of the unordered pair `s(v, w)` lie on `affineLine hL v w`. -/
theorem mem_affineLine_of_mem_sym2 (hL : L.IsQLinearized (Nat.card F)) {v w u : Vertex hL}
    (hu : u ∈ s(v, w)) :
    u ∈ affineLine hL v w := by
  rcases Sym2.mem_iff.mp hu with rfl | rfl
  · exact left_mem_affineLine hL u w
  · exact right_mem_affineLine hL v u

/-- For distinct vertices $v \neq w$, `affineLine hL v w` has cardinality $|F|$. -/
theorem card_affineLine_of_ne (hL : L.IsQLinearized (Nat.card F)) {v w : Vertex hL}
    (hvw : v ≠ w) :
    #(affineLine hL v w) = Fintype.card F := by
  classical
  have hinj : Function.Injective (fun m : F ↦ w + m • (v - w)) :=
    fun _ _ hm ↦ smul_left_injective F (sub_ne_zero.mpr hvw) (add_left_cancel hm)
  rw [affineLine_eq_image, card_image_of_injective _ hinj, card_univ]

/-- When $v_1 \neq w_1$, distinct points on `affineLine hL v w` have distinct first
coordinates. -/
theorem fst_ne_of_mem_affineLine (hL : L.IsQLinearized (Nat.card F)) {v w u₁ u₂ : Vertex hL}
    (hfst : v.1 ≠ w.1) (hu₁ : u₁ ∈ affineLine hL v w) (hu₂ : u₂ ∈ affineLine hL v w)
    (hne : u₁ ≠ u₂) :
    u₁.1 ≠ u₂.1 := by
  rcases (mem_affineLine_iff hL).mp hu₁ with ⟨m₁, rfl⟩
  rcases (mem_affineLine_iff hL).mp hu₂ with ⟨m₂, rfl⟩
  intro heq
  have hm : m₁ = m₂ := smul_left_injective F (sub_ne_zero.mpr hfst) (add_left_cancel heq)
  exact hne (hm ▸ rfl)

/-- Two-point affine-line uniqueness: any two distinct vertices $p \neq q$ lying on
`affineLine hL v w` span the exact same $F$-affine line. -/
theorem affineLine_eq_of_mem (hL : L.IsQLinearized (Nat.card F)) {v w p q : Vertex hL}
    (hp : p ∈ affineLine hL v w) (hq : q ∈ affineLine hL v w) (hpq : p ≠ q) :
    affineLine hL p q = affineLine hL v w := by
  rcases (mem_affineLine_iff hL).mp hp with ⟨a, rfl⟩
  rcases (mem_affineLine_iff hL).mp hq with ⟨b, rfl⟩
  have hab : a - b ≠ 0 := sub_ne_zero.mpr fun h ↦ hpq (h ▸ rfl)
  have hpq_sub : w + a • (v - w) - (w + b • (v - w)) = (a - b) • (v - w) := by
    rw [sub_smul]
    abel
  ext u
  rw [mem_affineLine_iff, mem_affineLine_iff]
  constructor
  · rintro ⟨m, rfl⟩
    refine ⟨b + m * (a - b), ?_⟩
    rw [hpq_sub, add_smul, mul_smul, add_assoc]
  · rintro ⟨c, rfl⟩
    refine ⟨(c - b) * (a - b)⁻¹, ?_⟩
    rw [hpq_sub, ← mul_smul, inv_mul_cancel_right₀ hab, sub_smul]
    abel

/-- Any two distinct $F$-affine lines intersect in at most one vertex. -/
theorem card_inter_affineLine_le_one (hL : L.IsQLinearized (Nat.card F))
    [DecidableEq (Vertex hL)] {v₁ w₁ v₂ w₂ : Vertex hL}
    (hne : affineLine hL v₁ w₁ ≠ affineLine hL v₂ w₂) :
    #(affineLine hL v₁ w₁ ∩ affineLine hL v₂ w₂) ≤ 1 := by
  by_contra hgt
  rw [not_le] at hgt
  obtain ⟨p, hp, q, hq, hpq⟩ := Finset.one_lt_card.mp hgt
  rw [mem_inter] at hp hq
  exact hne ((affineLine_eq_of_mem hL hp.1 hq.1 hpq).symm.trans
    (affineLine_eq_of_mem hL hp.2 hq.2 hpq))

/-- If $z$ is algebraically adjacent to both $p$ and $q$, then $z$ is algebraically adjacent to
every vertex on `affineLine hL p q`. -/
theorem algAdj_of_mem_affineLine (hL : L.IsQLinearized (Nat.card F)) {z p q u : Vertex hL}
    (hp : AlgAdj hL z p) (hq : AlgAdj hL z q) (hu : u ∈ affineLine hL p q) :
    AlgAdj hL z u := by
  rcases (mem_affineLine_iff hL).mp hu with ⟨m, rfl⟩
  have hsub : (p.2 : K) - (q.2 : K) = L.eval (z.1 * (p.1 - q.1)) :=
    algAdj_sub_eq_eval_mul_sub hL hp hq
  rw [algAdj_iff] at hp hq ⊢
  change (z.2 : K) + ((q.2 : K) + m • ((p.2 : K) - (q.2 : K))) =
    L.eval (z.1 * (q.1 + m • (p.1 - q.1)))
  rw [← add_assoc, hq, hsub, ← hL.eval_smul, ← hL.eval_add, ← mul_smul_comm, ← mul_add]

end AffineLine

/-! ### 2. Common Algebraic Neighborhood $N(v, w)$ and Lemma 2.3 -/

section CommonNeighbors

variable {F K : Type*} [Field F] [Fintype F] [Field K] [Fintype K] [Algebra F K]
variable {L : K[X]}

/-- The finite set of vertices algebraically adjacent to both $v$ and $w$. -/
noncomputable def commonAlgNeighborFinset (hL : L.IsQLinearized (Nat.card F))
    (v w : Vertex hL) : Finset (Vertex hL) :=
  let _ := Classical.propDecidable
  Finset.univ.filter fun x : Vertex hL ↦ AlgAdj hL v x ∧ AlgAdj hL w x

/-- Explicit unfolding of `commonAlgNeighborFinset`. -/
theorem commonAlgNeighborFinset_def (hL : L.IsQLinearized (Nat.card F)) (v w : Vertex hL) :
    commonAlgNeighborFinset hL v w =
      (let _ := Classical.propDecidable
       Finset.univ.filter fun x : Vertex hL ↦ AlgAdj hL v x ∧ AlgAdj hL w x) := by
  rfl

/-- Membership characterization for `commonAlgNeighborFinset hL v w`. -/
@[simp]
theorem mem_commonAlgNeighborFinset_iff (hL : L.IsQLinearized (Nat.card F))
    {x v w : Vertex hL} :
    x ∈ commonAlgNeighborFinset hL v w ↔ AlgAdj hL v x ∧ AlgAdj hL w x := by
  rw [commonAlgNeighborFinset_def]
  let _ := Classical.propDecidable
  simp

/-- Symmetry of `commonAlgNeighborFinset` in its two arguments. -/
theorem commonAlgNeighborFinset_comm (hL : L.IsQLinearized (Nat.card F)) (v w : Vertex hL) :
    commonAlgNeighborFinset hL v w = commonAlgNeighborFinset hL w v := by
  ext x
  simp [and_comm]

/-- `commonAlgNeighborFinset` depends only on the unordered pair `s(v, w)`. -/
theorem commonAlgNeighborFinset_eq_of_sym2_eq (hL : L.IsQLinearized (Nat.card F))
    {v₁ w₁ v₂ w₂ : Vertex hL} (h : s(v₁, w₁) = s(v₂, w₂)) :
    commonAlgNeighborFinset hL v₁ w₁ = commonAlgNeighborFinset hL v₂ w₂ := by
  rcases Sym2.eq_iff.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rfl
  · exact commonAlgNeighborFinset_comm hL v₁ w₁

/-- Coordinate characterization of `commonAlgNeighborFinset hL v w` as
$\{(x_1, L(w_1 x_1) - w_2) : L(x_1 (v_1 - w_1)) = v_2 - w_2\}$. -/
theorem mem_commonAlgNeighborFinset_iff_neighborAtFst (hL : L.IsQLinearized (Nat.card F))
    {v w x : Vertex hL} :
    x ∈ commonAlgNeighborFinset hL v w ↔
      x = neighborAtFst hL w x.1 ∧ L.eval (x.1 * (v.1 - w.1)) = (v.2 : K) - (w.2 : K) := by
  rw [mem_commonAlgNeighborFinset_iff, algAdj_and_algAdj_iff, mul_comm]

/-- Explicit `Finset` description of `commonAlgNeighborFinset hL v w` as the image under
`neighborAtFst hL w` of $\{x_1 \in K : L(x_1 (v_1 - w_1)) = v_2 - w_2\}$. -/
theorem commonAlgNeighborFinset_eq_image_filter (hL : L.IsQLinearized (Nat.card F))
    [DecidableEq K] [DecidableEq (Vertex hL)] (v w : Vertex hL) :
    commonAlgNeighborFinset hL v w =
      (Finset.univ.filter fun x₁ : K ↦
        L.eval (x₁ * (v.1 - w.1)) = (v.2 : K) - (w.2 : K)).image (neighborAtFst hL w) := by
  ext x
  rw [mem_commonAlgNeighborFinset_iff_neighborAtFst, mem_image]
  constructor
  · rintro ⟨hx, heval⟩
    exact ⟨x.1, mem_filter.mpr ⟨mem_univ _, heval⟩, hx.symm⟩
  · rintro ⟨x₁, hx₁, rfl⟩
    rw [neighborAtFst_fst]
    exact ⟨rfl, (mem_filter.mp hx₁).2⟩

/-- When $\dim_F(\ker L) = 1$ and $v_1 \neq w_1$, `commonAlgNeighborFinset hL v w` has
cardinality $|F|$. -/
theorem card_commonAlgNeighborFinset (hL : L.IsQLinearized (Nat.card F))
    (hker : Module.finrank F hL.rootSubmodule = 1) {v w : Vertex hL} (hfst : v.1 ≠ w.1) :
    #(commonAlgNeighborFinset hL v w) = Fintype.card F := by
  rw [← Fintype.card_coe, ← Nat.card_eq_fintype_card]
  have e : {x : Vertex hL // x ∈ commonAlgNeighborFinset hL v w} ≃
      {x : Vertex hL // AlgAdj hL v x ∧ AlgAdj hL w x} :=
    Equiv.subtypeEquivRight fun _ ↦ mem_commonAlgNeighborFinset_iff hL
  rw [Nat.card_congr e]
  exact card_common_algAdj_eq hL hker hfst

/-- Distinct vertices in `commonAlgNeighborFinset hL v w` have distinct first coordinates. -/
theorem fst_ne_of_mem_commonAlgNeighborFinset (hL : L.IsQLinearized (Nat.card F))
    {v w x y : Vertex hL} (hx : x ∈ commonAlgNeighborFinset hL v w)
    (hy : y ∈ commonAlgNeighborFinset hL v w) (hxy : x ≠ y) :
    x.1 ≠ y.1 := by
  intro hfst
  apply hxy
  have hx' := (algAdj_iff_eq_neighborAtFst hL).mp ((mem_commonAlgNeighborFinset_iff hL).mp hx).2
  have hy' := (algAdj_iff_eq_neighborAtFst hL).mp ((mem_commonAlgNeighborFinset_iff hL).mp hy).2
  rw [hx', hy', hfst]

/-- Any two distinct vertices in `commonAlgNeighborFinset hL v w` (when $\dim_F(\ker L) = 1$ and
$v_1 \neq w_1$) span `commonAlgNeighborFinset hL v w` as an $F$-affine line. -/
theorem commonAlgNeighborFinset_eq_affineLine_of_mem (hL : L.IsQLinearized (Nat.card F))
    (hker : Module.finrank F hL.rootSubmodule = 1) {v w p q : Vertex hL} (hfst : v.1 ≠ w.1)
    (hp : p ∈ commonAlgNeighborFinset hL v w) (hq : q ∈ commonAlgNeighborFinset hL v w)
    (hpq : p ≠ q) :
    commonAlgNeighborFinset hL v w = affineLine hL p q := by
  rw [mem_commonAlgNeighborFinset_iff] at hp hq
  refine (Finset.eq_of_subset_of_card_le (fun u hu ↦ ?_) ?_).symm
  · rw [mem_commonAlgNeighborFinset_iff]
    exact ⟨algAdj_of_mem_affineLine hL hp.1 hq.1 hu,
      algAdj_of_mem_affineLine hL hp.2 hq.2 hu⟩
  · rw [card_commonAlgNeighborFinset hL hker hfst, card_affineLine_of_ne hL hpq]

/-- When $\dim_F(\ker L) = 1$ and $v_1 \neq w_1$, `commonAlgNeighborFinset hL v w` is an
$F$-affine line spanned by two vertices with distinct first coordinates. -/
theorem exists_affineLine_eq_commonAlgNeighborFinset (hL : L.IsQLinearized (Nat.card F))
    (hker : Module.finrank F hL.rootSubmodule = 1) {v w : Vertex hL} (hfst : v.1 ≠ w.1) :
    ∃ p q : Vertex hL, p.1 ≠ q.1 ∧ commonAlgNeighborFinset hL v w = affineLine hL p q := by
  have h1lt : 1 < #(commonAlgNeighborFinset hL v w) := by
    rw [card_commonAlgNeighborFinset hL hker hfst]
    exact Fintype.one_lt_card
  obtain ⟨p, hp, q, hq, hpq⟩ := Finset.one_lt_card.mp h1lt
  exact ⟨p, q, fst_ne_of_mem_commonAlgNeighborFinset hL hp hq hpq,
    commonAlgNeighborFinset_eq_affineLine_of_mem hL hker hfst hp hq hpq⟩

/-- When $v$ and $w$ are non-adjacent in `gammaGraph hL` and $v_1 \neq w_1$, $v$ does not belong
to `commonAlgNeighborFinset hL v w`. -/
theorem notMem_commonAlgNeighborFinset_left (hL : L.IsQLinearized (Nat.card F))
    {v w : Vertex hL} (hnotadj : ¬ (gammaGraph hL).Adj v w) (hfst : v.1 ≠ w.1) :
    v ∉ commonAlgNeighborFinset hL v w := by
  have hvw : v ≠ w := fun h ↦ hfst (congrArg Prod.fst h)
  intro hv
  exact hnotadj ((gammaGraph_adj hL).mpr ⟨hvw, ((mem_commonAlgNeighborFinset_iff hL).mp hv).2.symm⟩)

/-- When $v$ and $w$ are non-adjacent in `gammaGraph hL` and $v_1 \neq w_1$, $w$ does not belong
to `commonAlgNeighborFinset hL v w`. -/
theorem notMem_commonAlgNeighborFinset_right (hL : L.IsQLinearized (Nat.card F))
    {v w : Vertex hL} (hnotadj : ¬ (gammaGraph hL).Adj v w) (hfst : v.1 ≠ w.1) :
    w ∉ commonAlgNeighborFinset hL v w := by
  have hvw : v ≠ w := fun h ↦ hfst (congrArg Prod.fst h)
  intro hw
  exact hnotadj ((gammaGraph_adj hL).mpr ⟨hvw, ((mem_commonAlgNeighborFinset_iff hL).mp hw).1⟩)

/-- For non-adjacent vertices $v, w$ with $v_1 \neq w_1$, membership in
`commonAlgNeighborFinset hL v w` coincides with common graph adjacency in `gammaGraph hL`. -/
theorem mem_commonAlgNeighborFinset_iff_gammaGraph_adj (hL : L.IsQLinearized (Nat.card F))
    {v w x : Vertex hL} (hnotadj : ¬ (gammaGraph hL).Adj v w) (hfst : v.1 ≠ w.1) :
    x ∈ commonAlgNeighborFinset hL v w ↔
      (gammaGraph hL).Adj v x ∧ (gammaGraph hL).Adj w x := by
  rw [gammaGraph_adj, gammaGraph_adj]
  constructor
  · intro hx
    have hxv : v ≠ x := fun h ↦ notMem_commonAlgNeighborFinset_left hL hnotadj hfst (h ▸ hx)
    have hxw : w ≠ x := fun h ↦ notMem_commonAlgNeighborFinset_right hL hnotadj hfst (h ▸ hx)
    rcases (mem_commonAlgNeighborFinset_iff hL).mp hx with ⟨hv, hw⟩
    exact ⟨⟨hxv, hv⟩, ⟨hxw, hw⟩⟩
  · rintro ⟨⟨_, hv⟩, ⟨_, hw⟩⟩
    exact (mem_commonAlgNeighborFinset_iff hL).mpr ⟨hv, hw⟩

/-- For non-adjacent vertices $v, w$ with $v_1 \neq w_1$, `commonAlgNeighborFinset hL v w`
equals the `Finset` of common neighbors of $v$ and $w$ in `gammaGraph hL`. -/
theorem commonAlgNeighborFinset_eq_filter_gammaGraph_adj
    (hL : L.IsQLinearized (Nat.card F)) [DecidableRel (gammaGraph hL).Adj]
    {v w : Vertex hL} (hnotadj : ¬ (gammaGraph hL).Adj v w) (hfst : v.1 ≠ w.1) :
    commonAlgNeighborFinset hL v w =
      Finset.univ.filter fun x : Vertex hL ↦
        (gammaGraph hL).Adj v x ∧ (gammaGraph hL).Adj w x := by
  ext x
  simp [mem_commonAlgNeighborFinset_iff_gammaGraph_adj hL hnotadj hfst]

/-- Every vertex on `affineLine hL v w` is algebraically adjacent to every vertex in
`commonAlgNeighborFinset hL v w`. -/
theorem algAdj_of_mem_affineLine_of_mem_commonAlgNeighborFinset
    (hL : L.IsQLinearized (Nat.card F)) {v w u x : Vertex hL}
    (hu : u ∈ affineLine hL v w) (hx : x ∈ commonAlgNeighborFinset hL v w) :
    AlgAdj hL u x := by
  rcases (mem_commonAlgNeighborFinset_iff hL).mp hx with ⟨hv, hw⟩
  exact (algAdj_of_mem_affineLine hL hv.symm hw.symm hu).symm

/-- Uniqueness of $N$: when $\dim_F(\ker L) = 1$ and $v_1 \neq w_1$,
`commonAlgNeighborFinset hL v w` is the unique $|F|$-element vertex set whose elements are all
algebraically adjacent to both $v$ and $w$. -/
theorem eq_commonAlgNeighborFinset_of_card_eq (hL : L.IsQLinearized (Nat.card F))
    (hker : Module.finrank F hL.rootSubmodule = 1) {v w : Vertex hL} (hfst : v.1 ≠ w.1)
    {N' : Finset (Vertex hL)} (hcard : #N' = Fintype.card F)
    (hadj : ∀ x ∈ N', AlgAdj hL v x ∧ AlgAdj hL w x) :
    N' = commonAlgNeighborFinset hL v w := by
  refine Finset.eq_of_subset_of_card_le (fun x hx ↦ ?_) ?_
  · exact (mem_commonAlgNeighborFinset_iff hL).mpr (hadj x hx)
  · rw [card_commonAlgNeighborFinset hL hker hfst, hcard]

/-- Graph-adjacency uniqueness of $N$: any $|F|$-element set of common graph neighbors of $v$
and $w$ ($v_1 \neq w_1$, $\dim_F(\ker L) = 1$) equals `commonAlgNeighborFinset hL v w`. -/
theorem eq_commonAlgNeighborFinset_of_gammaGraph_adj (hL : L.IsQLinearized (Nat.card F))
    (hker : Module.finrank F hL.rootSubmodule = 1) {v w : Vertex hL} (hfst : v.1 ≠ w.1)
    {N' : Finset (Vertex hL)} (hcard : #N' = Fintype.card F)
    (hadj : ∀ x ∈ N', (gammaGraph hL).Adj v x ∧ (gammaGraph hL).Adj w x) :
    N' = commonAlgNeighborFinset hL v w :=
  eq_commonAlgNeighborFinset_of_card_eq hL hker hfst hcard fun x hx ↦
    ⟨((gammaGraph_adj hL).mp (hadj x hx).1).2, ((gammaGraph_adj hL).mp (hadj x hx).2).2⟩

/-- Mutual recovery of $M$ from any two distinct vertices of $N$: for $v \neq w$ and any two
distinct vertices $x \neq y$ in `commonAlgNeighborFinset hL v w` (when $\dim_F(\ker L) = 1$),
`commonAlgNeighborFinset hL x y = affineLine hL v w`. -/
theorem commonAlgNeighborFinset_eq_affineLine (hL : L.IsQLinearized (Nat.card F))
    (hker : Module.finrank F hL.rootSubmodule = 1) {v w x y : Vertex hL} (hvw : v ≠ w)
    (hx : x ∈ commonAlgNeighborFinset hL v w) (hy : y ∈ commonAlgNeighborFinset hL v w)
    (hxy : x ≠ y) :
    commonAlgNeighborFinset hL x y = affineLine hL v w := by
  have hxfst : x.1 ≠ y.1 := fst_ne_of_mem_commonAlgNeighborFinset hL hx hy hxy
  refine (Finset.eq_of_subset_of_card_le (fun u hu ↦ ?_) ?_).symm
  · rw [mem_commonAlgNeighborFinset_iff]
    exact ⟨(algAdj_of_mem_affineLine_of_mem_commonAlgNeighborFinset hL hu hx).symm,
      (algAdj_of_mem_affineLine_of_mem_commonAlgNeighborFinset hL hu hy).symm⟩
  · rw [card_commonAlgNeighborFinset hL hker hxfst, card_affineLine_of_ne hL hvw]

end CommonNeighbors

section LemmaKtt

variable {F K : Type*} [Field F] [Fintype F] [Field K] [Finite K] [Algebra F K]
variable {L : K[X]}

/-- For non-adjacent vertices $v, w$ in `gammaGraph hL` with $v_1 \neq w_1$ (when
$\dim_F(\ker L) = 1$), $\{v, w\}$ together with `commonAlgNeighborFinset hL v w` forms a copy of
$K_{2, |F|}$ in `gammaGraph hL`. -/
theorem completeBipartiteGraph_two_isContained_of_not_adj (hL : L.IsQLinearized (Nat.card F))
    (hker : Module.finrank F hL.rootSubmodule = 1) {v w : Vertex hL}
    (hnotadj : ¬ (gammaGraph hL).Adj v w) (hfst : v.1 ≠ w.1) :
    completeBipartiteGraph (Fin 2) (Fin (Fintype.card F)) ⊑ gammaGraph hL := by
  let _ := Fintype.ofFinite K
  have hvw : v ≠ w := fun h ↦ hfst (congrArg Prod.fst h)
  let N := commonAlgNeighborFinset hL v w
  let eN : Fin (Fintype.card F) ≃ N :=
    (N.equivFinOfCardEq (card_commonAlgNeighborFinset hL hker hfst)).symm
  let leftMap : Fin 2 → Vertex hL := fun i ↦ if i = 0 then v else w
  have hleft_adj : ∀ (i : Fin 2) (j : Fin (Fintype.card F)),
      (gammaGraph hL).Adj (leftMap i) (eN j).1 := by
    intro i j
    have hj := (mem_commonAlgNeighborFinset_iff_gammaGraph_adj hL hnotadj hfst).mp (eN j).2
    by_cases hi : i = 0
    · simp only [leftMap, hi, ↓reduceIte]
      exact hj.1
    · simp only [leftMap, hi, ↓reduceIte]
      exact hj.2
  refine ⟨{ toHom :=
              { toFun := Sum.elim leftMap (fun j ↦ (eN j).1)
                map_rel' := by
                  rintro (i | j) (i' | j') hadj
                  · simp at hadj
                  · exact hleft_adj i j'
                  · exact (hleft_adj i' j).symm
                  · simp at hadj }
            injective' := by
              rintro (i₁ | j₁) (i₂ | j₂) h
              · congr 1
                fin_cases i₁ <;> fin_cases i₂ <;> simp_all [leftMap]
              · exact absurd h (hleft_adj i₁ j₂).ne
              · exact absurd h.symm (hleft_adj i₂ j₁).ne
              · exact congrArg Sum.inr (eN.injective (Subtype.ext h)) }⟩

/-- Existence of $|F|$-element vertex sets $M$ and $N$ containing $v, w \in M$ with every vertex
of $M$ algebraically adjacent to every vertex of $N$, for any two non-adjacent vertices $v, w$
in `gammaGraph hL` with $v_1 \neq w_1$ (when $\dim_F(\ker L) = 1$). -/
theorem lemma_ktt (hL : L.IsQLinearized (Nat.card F))
    (hker : Module.finrank F hL.rootSubmodule = 1) {v w : Vertex hL}
    (hnotadj : ¬ (gammaGraph hL).Adj v w) (hfst : v.1 ≠ w.1) :
    ∃ M N : Finset (Vertex hL),
      #M = Fintype.card F ∧ #N = Fintype.card F ∧
        v ∈ M ∧ w ∈ M ∧ ∀ u ∈ M, ∀ x ∈ N, AlgAdj hL u x := by
  classical
  let _ := Fintype.ofFinite K
  have hvw : v ≠ w := fun h ↦ hfst (congrArg Prod.fst h)
  let N : Finset (Vertex hL) :=
    Finset.univ.filter fun x : Vertex hL ↦ (gammaGraph hL).Adj v x ∧ (gammaGraph hL).Adj w x
  have hN : N = commonAlgNeighborFinset hL v w :=
    (commonAlgNeighborFinset_eq_filter_gammaGraph_adj hL hnotadj hfst).symm
  refine ⟨affineLine hL v w, N, card_affineLine_of_ne hL hvw,
    hN ▸ card_commonAlgNeighborFinset hL hker hfst,
    left_mem_affineLine hL v w, right_mem_affineLine hL v w, ?_⟩
  rw [hN]
  exact fun _ hu _ hx ↦ algAdj_of_mem_affineLine_of_mem_commonAlgNeighborFinset hL hu hx

end LemmaKtt

/-! ### 3. Intersection Dichotomy -/

section Dichotomy

variable {F K : Type*} [Field F] [Fintype F] [Field K] [Fintype K] [Algebra F K]
variable {L : K[X]}

/-- When $v$ and $w$ are non-adjacent in `gammaGraph hL` and $v_1 \neq w_1$, the $F$-affine line
`affineLine hL v w` and `commonAlgNeighborFinset hL v w` are distinct sets. -/
theorem affineLine_ne_commonAlgNeighborFinset (hL : L.IsQLinearized (Nat.card F))
    {v w : Vertex hL} (hnotadj : ¬ (gammaGraph hL).Adj v w) (hfst : v.1 ≠ w.1) :
    affineLine hL v w ≠ commonAlgNeighborFinset hL v w := by
  intro heq
  have hv : v ∈ commonAlgNeighborFinset hL v w := heq ▸ left_mem_affineLine hL v w
  exact notMem_commonAlgNeighborFinset_left hL hnotadj hfst hv

/-- Intersection dichotomy: for non-adjacent vertices $v, w$ with $v_1 \neq w_1$ (when
$\dim_F(\ker L) = 1$), `affineLine hL v w` and `commonAlgNeighborFinset hL v w` share at most
one vertex. -/
theorem card_inter_affineLine_commonAlgNeighborFinset_le_one
    (hL : L.IsQLinearized (Nat.card F)) [DecidableEq (Vertex hL)]
    (hker : Module.finrank F hL.rootSubmodule = 1)
    {v w : Vertex hL} (hnotadj : ¬ (gammaGraph hL).Adj v w) (hfst : v.1 ≠ w.1) :
    #(affineLine hL v w ∩ commonAlgNeighborFinset hL v w) ≤ 1 := by
  obtain ⟨p, q, _, hN⟩ := exists_affineLine_eq_commonAlgNeighborFinset hL hker hfst
  have hne : affineLine hL v w ≠ affineLine hL p q := by
    rw [← hN]
    exact affineLine_ne_commonAlgNeighborFinset hL hnotadj hfst
  rw [hN]
  exact card_inter_affineLine_le_one hL hne

/-- Intersection dichotomy: for non-adjacent vertices $v, w$ with $v_1 \neq w_1$ (when
$\dim_F(\ker L) = 1$), `#(M ∩ N)` is either `0` or `1`. -/
theorem card_inter_affineLine_commonAlgNeighborFinset_eq_zero_or_one
    (hL : L.IsQLinearized (Nat.card F)) [DecidableEq (Vertex hL)]
    (hker : Module.finrank F hL.rootSubmodule = 1)
    {v w : Vertex hL} (hnotadj : ¬ (gammaGraph hL).Adj v w) (hfst : v.1 ≠ w.1) :
    #(affineLine hL v w ∩ commonAlgNeighborFinset hL v w) = 0 ∨
      #(affineLine hL v w ∩ commonAlgNeighborFinset hL v w) = 1 := by
  have hle := card_inter_affineLine_commonAlgNeighborFinset_le_one hL hker hnotadj hfst
  omega

/-- Disjointness case (`M ∩ N = ∅`): when `affineLine hL v w` and
`commonAlgNeighborFinset hL v w` are disjoint ($v_1 \neq w_1$, $\dim_F(\ker L) = 1$), they form
a complete bipartite subgraph $K_{|F|, |F|}$ in `gammaGraph hL`. -/
theorem isCompleteBipartiteSubgraphWith_of_disjoint (hL : L.IsQLinearized (Nat.card F))
    (hker : Module.finrank F hL.rootSubmodule = 1) {v w : Vertex hL} (hfst : v.1 ≠ w.1)
    (hdisj : Disjoint (affineLine hL v w) (commonAlgNeighborFinset hL v w)) :
    (gammaGraph hL).IsCompleteBipartiteSubgraphWith (Fintype.card F)
      (affineLine hL v w) (commonAlgNeighborFinset hL v w) := by
  have hvw : v ≠ w := fun h ↦ hfst (congrArg Prod.fst h)
  rw [isCompleteBipartiteSubgraphWith_iff]
  refine ⟨card_affineLine_of_ne hL hvw, card_commonAlgNeighborFinset hL hker hfst, hdisj, ?_⟩
  intro u hu x hx
  rw [mem_coe] at hu hx
  exact (gammaGraph_adj hL).mpr ⟨fun h ↦ Finset.disjoint_left.mp hdisj hu (h ▸ hx),
    algAdj_of_mem_affineLine_of_mem_commonAlgNeighborFinset hL hu hx⟩

/-- Good case (`#(M ∩ N) = 0`): `affineLine hL v w` and `commonAlgNeighborFinset hL v w` form
the two parts of a $K_{|F|, |F|}$ subgraph in `gammaGraph hL`. -/
theorem isCompleteBipartiteSubgraphWith_of_card_inter_eq_zero
    (hL : L.IsQLinearized (Nat.card F)) [DecidableEq (Vertex hL)]
    (hker : Module.finrank F hL.rootSubmodule = 1)
    {v w : Vertex hL} (hfst : v.1 ≠ w.1)
    (h0 : #(affineLine hL v w ∩ commonAlgNeighborFinset hL v w) = 0) :
    (gammaGraph hL).IsCompleteBipartiteSubgraphWith (Fintype.card F)
      (affineLine hL v w) (commonAlgNeighborFinset hL v w) :=
  isCompleteBipartiteSubgraphWith_of_disjoint hL hker hfst
    (Finset.disjoint_iff_inter_eq_empty.mpr (Finset.card_eq_zero.mp h0))

/-- Good case (`#(M ∩ N) = 0`) lifted to unordered part pairs `Sym2 (Finset (Vertex hL))`. -/
theorem isCompleteBipartitePair_of_card_inter_eq_zero
    (hL : L.IsQLinearized (Nat.card F)) [DecidableEq (Vertex hL)]
    (hker : Module.finrank F hL.rootSubmodule = 1)
    {v w : Vertex hL} (hfst : v.1 ≠ w.1)
    (h0 : #(affineLine hL v w ∩ commonAlgNeighborFinset hL v w) = 0) :
    (gammaGraph hL).IsCompleteBipartitePair (Fintype.card F)
      s(affineLine hL v w, commonAlgNeighborFinset hL v w) :=
  (isCompleteBipartitePair_mk_iff _ _ _ _).mpr
    (isCompleteBipartiteSubgraphWith_of_card_inter_eq_zero hL hker hfst h0)

/-- Good case (`#(M ∩ N) = 0`): `gammaGraph hL` contains a copy of $K_{|F|, |F|}$. -/
theorem completeBipartiteGraph_isContained_of_card_inter_eq_zero
    (hL : L.IsQLinearized (Nat.card F)) [DecidableEq (Vertex hL)]
    (hker : Module.finrank F hL.rootSubmodule = 1)
    {v w : Vertex hL} (hfst : v.1 ≠ w.1)
    (h0 : #(affineLine hL v w ∩ commonAlgNeighborFinset hL v w) = 0) :
    completeBipartiteGraph (Fin (Fintype.card F)) (Fin (Fintype.card F)) ⊑ gammaGraph hL := by
  have hsub := isCompleteBipartiteSubgraphWith_of_card_inter_eq_zero hL hker hfst h0
  rw [isCompleteBipartiteSubgraphWith_iff] at hsub
  rcases hsub with ⟨hM, hN, hdisj, hcomp⟩
  let eM : Fin (Fintype.card F) ≃ affineLine hL v w := (Finset.equivFinOfCardEq hM).symm
  let eN : Fin (Fintype.card F) ≃ commonAlgNeighborFinset hL v w :=
    (Finset.equivFinOfCardEq hN).symm
  refine ⟨{ toHom :=
              { toFun := Sum.elim (fun i ↦ (eM i).1) (fun j ↦ (eN j).1)
                map_rel' := by
                  rintro (i | j) (i' | j') hadj
                  · simp at hadj
                  · exact hcomp (eM i).2 (eN j').2
                  · exact (hcomp (eM i').2 (eN j).2).symm
                  · simp at hadj }
            injective' := by
              rintro (i₁ | j₁) (i₂ | j₂) h
              · exact congrArg Sum.inl (eM.injective (Subtype.ext h))
              · exfalso
                have hval : (eM i₁).1 = (eN j₂).1 := h
                exact Finset.disjoint_left.mp hdisj (eM i₁).2 (hval ▸ (eN j₂).2)
              · exfalso
                have hval : (eN j₁).1 = (eM i₂).1 := h
                exact Finset.disjoint_left.mp hdisj (hval ▸ (eM i₂).2) (eN j₁).2
              · exact congrArg Sum.inr (eN.injective (Subtype.ext h)) }⟩

/-! ### 4. Bad-Case Structure ($|M \cap N| = 1$) and Recovery from $\{z, u\}$ -/

/-- When $v$ and $w$ are non-adjacent with $v_1 \neq w_1$ (and $\dim_F(\ker L) = 1$), a vertex
$z$ belongs to both `affineLine hL v w` and `commonAlgNeighborFinset hL v w` iff their
intersection is `{z}`. -/
theorem inter_affineLine_commonAlgNeighborFinset_eq_singleton_iff
    (hL : L.IsQLinearized (Nat.card F)) [DecidableEq (Vertex hL)]
    (hker : Module.finrank F hL.rootSubmodule = 1)
    {v w z : Vertex hL} (hnotadj : ¬ (gammaGraph hL).Adj v w) (hfst : v.1 ≠ w.1) :
    affineLine hL v w ∩ commonAlgNeighborFinset hL v w = {z} ↔
      z ∈ affineLine hL v w ∧ z ∈ commonAlgNeighborFinset hL v w := by
  constructor
  · intro heq
    have hz : z ∈ affineLine hL v w ∩ commonAlgNeighborFinset hL v w := by
      rw [heq]
      exact mem_singleton_self z
    exact mem_inter.mp hz
  · rintro ⟨hzM, hzN⟩
    have hz : z ∈ affineLine hL v w ∩ commonAlgNeighborFinset hL v w :=
      mem_inter.mpr ⟨hzM, hzN⟩
    refine (Finset.eq_of_subset_of_card_le (Finset.singleton_subset_iff.mpr hz) ?_).symm
    rw [card_singleton]
    exact card_inter_affineLine_commonAlgNeighborFinset_le_one hL hker hnotadj hfst

/-- Any vertex $z$ in both `affineLine hL v w` and `commonAlgNeighborFinset hL v w` is
algebraically adjacent to itself ($2 z_2 = L(z_1^2)$). -/
theorem algAdj_self_of_mem_inter (hL : L.IsQLinearized (Nat.card F)) {v w z : Vertex hL}
    (hzM : z ∈ affineLine hL v w) (hzN : z ∈ commonAlgNeighborFinset hL v w) :
    AlgAdj hL z z :=
  algAdj_of_mem_affineLine_of_mem_commonAlgNeighborFinset hL hzM hzN

/-- When $v$ and $w$ are non-adjacent with $v_1 \neq w_1$, any $z \in M \cap N$ is distinct from
both $v$ and $w$. -/
theorem ne_left_and_ne_right_of_mem_inter (hL : L.IsQLinearized (Nat.card F))
    {v w z : Vertex hL} (hnotadj : ¬ (gammaGraph hL).Adj v w) (hfst : v.1 ≠ w.1)
    (hzN : z ∈ commonAlgNeighborFinset hL v w) :
    z ≠ v ∧ z ≠ w :=
  ⟨fun h ↦ notMem_commonAlgNeighborFinset_left hL hnotadj hfst (h ▸ hzN),
   fun h ↦ notMem_commonAlgNeighborFinset_right hL hnotadj hfst (h ▸ hzN)⟩

/-- Whenever `affineLine hL v w` and `commonAlgNeighborFinset hL v w` share a vertex $z$ for
non-adjacent $v, w$ with $v_1 \neq w_1$, the base field automatically satisfies $|F| \ge 3$. -/
theorem three_le_card_of_mem_inter (hL : L.IsQLinearized (Nat.card F))
    {v w z : Vertex hL} (hnotadj : ¬ (gammaGraph hL).Adj v w) (hfst : v.1 ≠ w.1)
    (hzM : z ∈ affineLine hL v w) (hzN : z ∈ commonAlgNeighborFinset hL v w) :
    3 ≤ Fintype.card F := by
  classical
  have hvw : v ≠ w := fun h ↦ hfst (congrArg Prod.fst h)
  obtain ⟨hzv, hzw⟩ := ne_left_and_ne_right_of_mem_inter hL hnotadj hfst hzN
  have hsub : ({z, v, w} : Finset (Vertex hL)) ⊆ affineLine hL v w := by
    intro x hx
    simp only [mem_insert, mem_singleton] at hx
    rcases hx with hx | hx | hx <;> rw [hx]
    · exact hzM
    · exact left_mem_affineLine hL v w
    · exact right_mem_affineLine hL v w
  have hcard3 : #({z, v, w} : Finset (Vertex hL)) = 3 := by
    rw [card_insert_of_notMem, card_insert_of_notMem, card_singleton]
    · simp [hvw]
    · simp [hzv, hzw]
  rw [← card_affineLine_of_ne hL hvw, ← hcard3]
  exact card_le_card hsub

/-- Every vertex $u$ in the symmetric difference `symmDiff M N` of `M = affineLine hL v w` and
`N = commonAlgNeighborFinset hL v w` (when $z \in M \cap N$ and $v_1 \neq w_1$) has $u_1 \neq z_1$
and is adjacent to $z$ in `gammaGraph hL`. -/
theorem gammaGraph_adj_of_mem_symmDiff (hL : L.IsQLinearized (Nat.card F))
    [DecidableEq (Vertex hL)] {v w z u : Vertex hL} (hfst : v.1 ≠ w.1)
    (hzM : z ∈ affineLine hL v w) (hzN : z ∈ commonAlgNeighborFinset hL v w)
    (hu : u ∈ symmDiff (affineLine hL v w) (commonAlgNeighborFinset hL v w)) :
    (gammaGraph hL).Adj z u ∧ u.1 ≠ z.1 := by
  rw [Finset.mem_symmDiff] at hu
  rcases hu with ⟨huM, huN⟩ | ⟨huN, huM⟩
  · have huz : u ≠ z := fun h ↦ huN (h ▸ hzN)
    exact ⟨(gammaGraph_adj hL).mpr ⟨huz.symm,
        (algAdj_of_mem_affineLine_of_mem_commonAlgNeighborFinset hL huM hzN).symm⟩,
      fst_ne_of_mem_affineLine hL hfst huM hzM huz⟩
  · have huz : u ≠ z := fun h ↦ huM (h ▸ hzM)
    exact ⟨(gammaGraph_adj hL).mpr ⟨huz.symm,
        algAdj_of_mem_affineLine_of_mem_commonAlgNeighborFinset hL hzM huN⟩,
      fst_ne_of_mem_commonAlgNeighborFinset hL huN hzN huz⟩

/-- Bad case (`z ∈ M ∩ N`): `{z}`, `M.erase z`, and `N.erase z` form a copy of the complete
tripartite graph $K_{1, |F|-1, |F|-1}$ in `gammaGraph hL`. -/
theorem completeTripartiteGraph_isContained_of_mem_inter (hL : L.IsQLinearized (Nat.card F))
    (hker : Module.finrank F hL.rootSubmodule = 1) {v w z : Vertex hL}
    (hnotadj : ¬ (gammaGraph hL).Adj v w) (hfst : v.1 ≠ w.1)
    (hzM : z ∈ affineLine hL v w) (hzN : z ∈ commonAlgNeighborFinset hL v w) :
    completeTripartiteGraph 1 (Fintype.card F - 1) (Fintype.card F - 1) ⊑ gammaGraph hL := by
  classical
  have hvw : v ≠ w := fun h ↦ hfst (congrArg Prod.fst h)
  let M := affineLine hL v w
  let N := commonAlgNeighborFinset hL v w
  have hBM : #(M.erase z) = Fintype.card F - 1 := by
    rw [card_erase_of_mem hzM, card_affineLine_of_ne hL hvw]
  have hCN : #(N.erase z) = Fintype.card F - 1 := by
    rw [card_erase_of_mem hzN, card_commonAlgNeighborFinset hL hker hfst]
  let eB : Fin (Fintype.card F - 1) ≃ M.erase z := (Finset.equivFinOfCardEq hBM).symm
  let eC : Fin (Fintype.card F - 1) ≃ N.erase z := (Finset.equivFinOfCardEq hCN).symm
  have hnotN : ∀ b : M.erase z, b.1 ∉ N := by
    rintro ⟨b, hb⟩ hbN
    have heq := (inter_affineLine_commonAlgNeighborFinset_eq_singleton_iff
      hL hker hnotadj hfst).mpr ⟨hzM, hzN⟩
    have hb_mem : b ∈ M ∩ N := mem_inter.mpr ⟨mem_of_mem_erase hb, hbN⟩
    rw [heq, mem_singleton] at hb_mem
    exact (ne_of_mem_erase hb) hb_mem
  have hadjZB : ∀ i : Fin (Fintype.card F - 1), (gammaGraph hL).Adj z (eB i).1 := by
    intro i
    have hi := (eB i).2
    exact (gammaGraph_adj hL).mpr ⟨(ne_of_mem_erase hi).symm,
      (algAdj_of_mem_affineLine_of_mem_commonAlgNeighborFinset hL
        (mem_of_mem_erase hi) hzN).symm⟩
  have hadjZC : ∀ j : Fin (Fintype.card F - 1), (gammaGraph hL).Adj z (eC j).1 := by
    intro j
    have hj := (eC j).2
    exact (gammaGraph_adj hL).mpr ⟨(ne_of_mem_erase hj).symm,
      algAdj_of_mem_affineLine_of_mem_commonAlgNeighborFinset hL hzM (mem_of_mem_erase hj)⟩
  have hadjBC : ∀ (i : Fin (Fintype.card F - 1)) (j : Fin (Fintype.card F - 1)),
      (gammaGraph hL).Adj (eB i).1 (eC j).1 := by
    intro i j
    have hne : (eB i).1 ≠ (eC j).1 := fun h ↦
      hnotN (eB i) (h ▸ mem_of_mem_erase (eC j).2)
    exact (gammaGraph_adj hL).mpr ⟨hne,
      algAdj_of_mem_affineLine_of_mem_commonAlgNeighborFinset hL
        (mem_of_mem_erase (eB i).2) (mem_of_mem_erase (eC j).2)⟩
  let toVert : (Σ k : Fin 3,
      Fin (![1, Fintype.card F - 1, Fintype.card F - 1] k)) → Vertex hL
    | ⟨⟨0, _⟩, _⟩ => z
    | ⟨⟨1, _⟩, i⟩ => (eB i).1
    | ⟨⟨2, _⟩, j⟩ => (eC j).1
  refine ⟨{ toHom :=
              { toFun := toVert
                map_rel' := by
                  rintro ⟨⟨k₁, hk₁⟩, x₁⟩ ⟨⟨k₂, hk₂⟩, x₂⟩ hadj
                  have hne_k : k₁ ≠ k₂ := fun h ↦ hadj (Fin.ext h)
                  match k₁, hk₁, x₁, k₂, hk₂, x₂ with
                  | 0, _, _, 0, _, _ => exact absurd rfl hne_k
                  | 0, _, _, 1, _, i => exact hadjZB i
                  | 0, _, _, 2, _, j => exact hadjZC j
                  | 1, _, i, 0, _, _ => exact (hadjZB i).symm
                  | 1, _, _, 1, _, _ => exact absurd rfl hne_k
                  | 1, _, i, 2, _, j => exact hadjBC i j
                  | 2, _, j, 0, _, _ => exact (hadjZC j).symm
                  | 2, _, j, 1, _, i => exact (hadjBC i j).symm
                  | 2, _, _, 2, _, _ => exact absurd rfl hne_k }
            injective' := by
              rintro ⟨⟨k₁, hk₁⟩, x₁⟩ ⟨⟨k₂, hk₂⟩, x₂⟩ h
              match k₁, hk₁, x₁, k₂, hk₂, x₂ with
              | 0, _, x₁, 0, _, x₂ =>
                exact Sigma.ext rfl (heq_of_eq (Fin.ext
                  ((Nat.lt_one_iff.mp x₁.isLt).trans (Nat.lt_one_iff.mp x₂.isLt).symm)))
              | 0, _, _, 1, _, i => exact absurd h (hadjZB i).ne
              | 0, _, _, 2, _, j => exact absurd h (hadjZC j).ne
              | 1, _, i, 0, _, _ => exact absurd h.symm (hadjZB i).ne
              | 1, _, i₁, 1, _, i₂ =>
                exact Sigma.ext rfl (heq_of_eq (eB.injective (Subtype.ext h)))
              | 1, _, i, 2, _, j => exact absurd h (hadjBC i j).ne
              | 2, _, j, 0, _, _ => exact absurd h.symm (hadjZC j).ne
              | 2, _, j, 1, _, i => exact absurd h.symm (hadjBC i j).ne
              | 2, _, j₁, 2, _, j₂ =>
                exact Sigma.ext rfl (heq_of_eq (eC.injective (Subtype.ext h))) }⟩

/-- Bad case (`#(M ∩ N) = 1`): `gammaGraph hL` contains a copy of $K_{1, |F|-1, |F|-1}$. -/
theorem completeTripartiteGraph_isContained_of_card_inter_eq_one
    (hL : L.IsQLinearized (Nat.card F)) [DecidableEq (Vertex hL)]
    (hker : Module.finrank F hL.rootSubmodule = 1)
    {v w : Vertex hL} (hnotadj : ¬ (gammaGraph hL).Adj v w) (hfst : v.1 ≠ w.1)
    (h1 : #(affineLine hL v w ∩ commonAlgNeighborFinset hL v w) = 1) :
    completeTripartiteGraph 1 (Fintype.card F - 1) (Fintype.card F - 1) ⊑ gammaGraph hL := by
  obtain ⟨z, hz⟩ := Finset.card_eq_one.mp h1
  obtain ⟨hzM, hzN⟩ := (inter_affineLine_commonAlgNeighborFinset_eq_singleton_iff
    hL hker hnotadj hfst).mp hz
  exact completeTripartiteGraph_isContained_of_mem_inter hL hker hnotadj hfst hzM hzN

/-- Recovery of the unordered line-pair `s(M, N)` from `z ∈ M ∩ N` and any `u ∈ symmDiff M N`:
`s(M, N) = s(affineLine hL z u, commonAlgNeighborFinset hL z u)`. -/
theorem linePair_eq_of_mem_symmDiff (hL : L.IsQLinearized (Nat.card F))
    [DecidableEq (Vertex hL)] (hker : Module.finrank F hL.rootSubmodule = 1)
    {v w z u : Vertex hL} (hfst : v.1 ≠ w.1)
    (hzM : z ∈ affineLine hL v w) (hzN : z ∈ commonAlgNeighborFinset hL v w)
    (hu : u ∈ symmDiff (affineLine hL v w) (commonAlgNeighborFinset hL v w)) :
    s(affineLine hL v w, commonAlgNeighborFinset hL v w) =
      s(affineLine hL z u, commonAlgNeighborFinset hL z u) := by
  have hvw : v ≠ w := fun h ↦ hfst (congrArg Prod.fst h)
  rw [Finset.mem_symmDiff] at hu
  rcases hu with ⟨huM, huN⟩ | ⟨huN, huM⟩
  · have hzu : z ≠ u := fun h ↦ huN (h ▸ hzN)
    have hzfst : z.1 ≠ u.1 := fst_ne_of_mem_affineLine hL hfst hzM huM hzu
    have hline : affineLine hL z u = affineLine hL v w := affineLine_eq_of_mem hL hzM huM hzu
    have hcomm : commonAlgNeighborFinset hL z u = commonAlgNeighborFinset hL v w := by
      refine (eq_commonAlgNeighborFinset_of_card_eq hL hker hzfst
        (card_commonAlgNeighborFinset hL hker hfst) fun x hx ↦ ?_).symm
      exact ⟨algAdj_of_mem_affineLine_of_mem_commonAlgNeighborFinset hL hzM hx,
        algAdj_of_mem_affineLine_of_mem_commonAlgNeighborFinset hL huM hx⟩
    rw [hline, hcomm]
  · have hzu : z ≠ u := fun h ↦ huM (h ▸ hzM)
    have hline : affineLine hL z u = commonAlgNeighborFinset hL v w :=
      (commonAlgNeighborFinset_eq_affineLine_of_mem hL hker hfst hzN huN hzu).symm
    have hcomm : commonAlgNeighborFinset hL z u = affineLine hL v w :=
      commonAlgNeighborFinset_eq_affineLine hL hker hvw hzN huN hzu
    rw [hline, hcomm, Sym2.eq_swap]

/-- Bad-configuration recovery theorem: when `affineLine hL v w ∩ commonAlgNeighborFinset hL v w`
equals `{z}` for non-adjacent $v, w$ with $v_1 \neq w_1$ (and $\dim_F(\ker L) = 1$), $z$ is
algebraically adjacent to itself, $z$ is adjacent to $v$ in `gammaGraph hL` with $v_1 \neq z_1$,
and `s(M, N)` is uniquely recovered as `s(affineLine hL z v, commonAlgNeighborFinset hL z v)`. -/
theorem bad_configuration_recovery (hL : L.IsQLinearized (Nat.card F))
    [DecidableEq (Vertex hL)] (hker : Module.finrank F hL.rootSubmodule = 1)
    {v w z : Vertex hL} (hnotadj : ¬ (gammaGraph hL).Adj v w) (hfst : v.1 ≠ w.1)
    (hinter : affineLine hL v w ∩ commonAlgNeighborFinset hL v w = {z}) :
    AlgAdj hL z z ∧ (gammaGraph hL).Adj z v ∧ v.1 ≠ z.1 ∧
      s(affineLine hL v w, commonAlgNeighborFinset hL v w) =
        s(affineLine hL z v, commonAlgNeighborFinset hL z v) := by
  obtain ⟨hzM, hzN⟩ := (inter_affineLine_commonAlgNeighborFinset_eq_singleton_iff
    hL hker hnotadj hfst).mp hinter
  have hv_symm : v ∈ symmDiff (affineLine hL v w) (commonAlgNeighborFinset hL v w) :=
    Finset.mem_symmDiff.mpr (Or.inl ⟨left_mem_affineLine hL v w,
      notMem_commonAlgNeighborFinset_left hL hnotadj hfst⟩)
  obtain ⟨hadj, hvfst⟩ := gammaGraph_adj_of_mem_symmDiff hL hfst hzM hzN hv_symm
  exact ⟨algAdj_self_of_mem_inter hL hzM hzN, hadj, hvfst,
    linePair_eq_of_mem_symmDiff hL hker hfst hzM hzN hv_symm⟩

/-- DecidableEq-free bad-configuration existence & recovery for non-disjoint `M` and `N`: if
`¬ Disjoint (affineLine hL v w) (commonAlgNeighborFinset hL v w)`, there exists $z \in V$ with
`AlgAdj hL z z`, `(gammaGraph hL).Adj z v`, and
`s(M, N) = s(affineLine hL z v, commonAlgNeighborFinset hL z v)`. -/
theorem exists_self_algAdj_recovery_of_not_disjoint
    (hL : L.IsQLinearized (Nat.card F)) (hker : Module.finrank F hL.rootSubmodule = 1)
    {v w : Vertex hL} (hnotadj : ¬ (gammaGraph hL).Adj v w) (hfst : v.1 ≠ w.1)
    (hndisj : ¬ Disjoint (affineLine hL v w) (commonAlgNeighborFinset hL v w)) :
    ∃ z : Vertex hL, AlgAdj hL z z ∧ (gammaGraph hL).Adj z v ∧ v.1 ≠ z.1 ∧
      s(affineLine hL v w, commonAlgNeighborFinset hL v w) =
        s(affineLine hL z v, commonAlgNeighborFinset hL z v) := by
  classical
  obtain ⟨z, hzM, hzN⟩ := Finset.not_disjoint_iff.mp hndisj
  have hinter := (inter_affineLine_commonAlgNeighborFinset_eq_singleton_iff
    hL hker hnotadj hfst).mpr ⟨hzM, hzN⟩
  exact ⟨z, bad_configuration_recovery hL hker hnotadj hfst hinter⟩

end Dichotomy

section BadPairCount

variable {F K : Type*} [Field F] [Finite F] [Field K] [Fintype K] [Algebra F K]
variable {L : K[X]}

/-- Upper bound $|K|^2$ on the number of ordered pairs `(z, u)` where `z` is algebraically
adjacent to itself and `u` is a neighbor of `z` in `gammaGraph hL`. -/
theorem card_self_algAdj_and_gammaGraph_adj_le (hL : L.IsQLinearized (Nat.card F)) :
    Nat.card {p : Vertex hL × Vertex hL // AlgAdj hL p.1 p.1 ∧ (gammaGraph hL).Adj p.1 p.2} ≤
      Fintype.card K * Fintype.card K := by
  classical
  let e : {p : Vertex hL × Vertex hL // AlgAdj hL p.1 p.1 ∧ (gammaGraph hL).Adj p.1 p.2} ≃
      Σ z : {v : Vertex hL // AlgAdj hL v v}, (gammaGraph hL).neighborSet z.1 :=
    { toFun := fun ⟨⟨z, u⟩, hz, hu⟩ ↦ ⟨⟨z, hz⟩, ⟨u, hu⟩⟩
      invFun := fun ⟨⟨z, hz⟩, ⟨u, hu⟩⟩ ↦ ⟨(z, u), hz, hu⟩
      left_inv := fun ⟨⟨_, _⟩, _, _⟩ ↦ rfl
      right_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ ↦ rfl }
  rw [Nat.card_congr e, Nat.card_sigma]
  calc
    (∑ z : {v : Vertex hL // AlgAdj hL v v}, Nat.card ((gammaGraph hL).neighborSet z.1)) ≤
        ∑ _ : {v : Vertex hL // AlgAdj hL v v}, Fintype.card K :=
      Finset.sum_le_sum fun z _ ↦ card_neighborSet_gammaGraph_le hL z.1
    _ = Fintype.card {v : Vertex hL // AlgAdj hL v v} * Fintype.card K := by
      rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
    _ = Fintype.card K * Fintype.card K := by
      rw [← Nat.card_eq_fintype_card (α := {v : Vertex hL // AlgAdj hL v v}),
        card_self_algAdj hL]

end BadPairCount

/-- For any unordered pair `B = s(M, N)` of `t`-element subsets of `V`, at most `2 * t.choose 2`
unordered non-diagonal vertex pairs `p : Sym2 V` lie entirely inside one of the two parts of
`B`. -/
theorem card_sym2_sub_parts_le {V : Type*} {t : ℕ} {B : Sym2 (Finset V)}
    (hB : ∀ S ∈ B, #S = t) :
    Nat.card {p : Sym2 V // ¬ p.IsDiag ∧ ∃ S ∈ B, ∀ u ∈ p, u ∈ S} ≤ 2 * t.choose 2 := by
  classical
  induction B using Sym2.ind with
  | _ M N =>
    have hM : #M = t := hB M (Sym2.mem_mk_left M N)
    have hN : #N = t := hB N (Sym2.mem_mk_right M N)
    let U : Finset (Finset V) := M.powersetCard 2 ∪ N.powersetCard 2
    let toSet : {p : Sym2 V // ¬ p.IsDiag ∧ ∃ S ∈ s(M, N), ∀ u ∈ p, u ∈ S} → U :=
      fun ⟨p, hnd, hmem⟩ ↦
        ⟨p.toFinset, by
          rcases hmem with ⟨S, hS, hpS⟩
          have hcard : #p.toFinset = 2 := Sym2.card_toFinset_of_not_isDiag p hnd
          have hsub : p.toFinset ⊆ S := fun u hu ↦ hpS u (Sym2.mem_toFinset.mp hu)
          rcases Sym2.mem_iff.mp hS with rfl | rfl
          · exact mem_union_left _ (mem_powersetCard.mpr ⟨hsub, hcard⟩)
          · exact mem_union_right _ (mem_powersetCard.mpr ⟨hsub, hcard⟩)⟩
    have hinj : Function.Injective toSet := by
      rintro ⟨p₁, hnd₁, _⟩ ⟨p₂, hnd₂, _⟩ h
      have htf : p₁.toFinset = p₂.toFinset := congrArg Subtype.val h
      apply Subtype.ext
      induction p₁ using Sym2.ind with
      | _ a₁ b₁ =>
        induction p₂ using Sym2.ind with
        | _ a₂ b₂ =>
          have hne₁ : a₁ ≠ b₁ := Sym2.mk_isDiag_iff.not.mp hnd₁
          have ha₁ : a₁ ∈ (s(a₂, b₂) : Sym2 V) := by
            rw [← Sym2.mem_toFinset, ← htf, Sym2.mem_toFinset]
            exact Sym2.mem_mk_left a₁ b₁
          have hb₁ : b₁ ∈ (s(a₂, b₂) : Sym2 V) := by
            rw [← Sym2.mem_toFinset, ← htf, Sym2.mem_toFinset]
            exact Sym2.mem_mk_right a₁ b₁
          rcases Sym2.mem_iff.mp ha₁ with rfl | rfl <;>
            rcases Sym2.mem_iff.mp hb₁ with h1 | h2
          · exact absurd h1.symm hne₁
          · subst h2; rfl
          · subst h1; exact Sym2.eq_swap
          · exact absurd h2.symm hne₁
    calc
      Nat.card {p : Sym2 V // ¬ p.IsDiag ∧ ∃ S ∈ s(M, N), ∀ u ∈ p, u ∈ S} ≤ Nat.card U :=
        Nat.card_le_card_of_injective toSet hinj
      _ = #U := by rw [Nat.card_eq_fintype_card, Fintype.card_coe]
      _ ≤ #(M.powersetCard 2) + #(N.powersetCard 2) := card_union_le _ _
      _ = 2 * t.choose 2 := by rw [card_powersetCard, card_powersetCard, hM, hN, two_mul]

end Papers.arxiv_2606_02855
