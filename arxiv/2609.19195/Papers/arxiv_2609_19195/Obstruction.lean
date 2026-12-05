module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cameron Beeley, "Lean-Certified Infinite
   Counterexamples to Written on the Wall II Conjecture 194", arXiv:2609.19195,
   https://arxiv.org/abs/2609.19195. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_19195.Defs

/-!
# End-Block Traceability Obstruction for the Counterexample Families

This module formalizes the single-attachment-vertex end-block obstruction showing that the
four-parameter graph family $F^{(s)}_{m,r,t}$ and its two-parameter equality subfamily $G_{s,t}$
have no Hamiltonian path (and are therefore not Hamiltonian) whenever $s \geq 1$ and
$3 \leq t \leq r$ under standard Lean axioms.

Rather than counting edges along a walk, we prove the endpoint forcing principle directly by a
discrete intermediate-value argument along the vertex-index bijection `IsHamiltonian.getVertEquiv`
of a Hamiltonian path: if a nonempty vertex set $B$ has all outgoing edges incident to a single
outside vertex $h \notin B$, then any Hamiltonian path must have at least one endpoint in $B$ (and
cannot have both endpoints in $B$ when a vertex outside $B \cup \{h\}$ exists). Consequently, any
graph admitting at least three pairwise disjoint end blocks fails to be traceable.

## Main declarations

* `Papers.arxiv_2609_19195.mem_endpoints_of_isHamiltonian_of_unique_outside_neighbor`: a
  Hamiltonian walk must have at least one endpoint in any nonempty set `B` whose only outside
  neighbor is `h ∉ B`.
* `Papers.arxiv_2609_19195.not_both_mem_endpoints_of_isHamiltonian_of_unique_outside_neighbor`: a
  Hamiltonian walk cannot have both endpoints in `B` when a vertex outside `B ∪ {h}` exists.
* `Papers.arxiv_2609_19195.not_isTraceable_of_three_endBlocks`: a graph with at least three
  pairwise disjoint nonempty end blocks is not traceable.
* `Papers.arxiv_2609_19195.mem_endBlockPart_endpoints_of_isHamiltonian`,
  `Papers.arxiv_2609_19195.not_isTraceable_familyGraph`,
  `Papers.arxiv_2609_19195.not_isHamiltonian_familyGraph`: end-block endpoint forcing,
  non-traceability, and non-Hamiltonicity of `familyGraph m r t s` for `1 ≤ s`, `3 ≤ t`, and
  `t ≤ r`.
* `Papers.arxiv_2609_19195.not_isTraceable_equalityGraph`,
  `Papers.arxiv_2609_19195.not_isHamiltonian_equalityGraph`: non-traceability and
  non-Hamiltonicity of `equalityGraph s t` for `1 ≤ s` and `3 ≤ t`.

## Source correspondence

Source file: `wowii194-counterexamples-v1.2.tex`
(`arXiv:2609.19195`, manuscript version 1.2):

* Section 2 (end-block obstruction in the proof of `\label{thm:family}` and `\label{cor:equality}`):
  `mem_endpoints_of_isHamiltonian_of_unique_outside_neighbor`,
  `not_both_mem_endpoints_of_isHamiltonian_of_unique_outside_neighbor`,
  `not_isTraceable_of_three_endBlocks`, `mem_endBlockPart_endpoints_of_isHamiltonian`,
  `not_isTraceable_familyGraph`, `not_isHamiltonian_familyGraph`,
  `not_isTraceable_equalityGraph`, `not_isHamiltonian_equalityGraph`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_19195

/-! ### Single-Attachment-Vertex Endpoint Obstruction -/

section SingleEndBlock

private theorem exists_step_not_mem_and_mem {P : ℕ → Prop} {a b : ℕ}
    (hab : a ≤ b) (ha : ¬ P a) (hb : P b) :
    ∃ k, a ≤ k ∧ k < b ∧ ¬ P k ∧ P (k + 1) := by
  induction b with
  | zero =>
    obtain rfl : a = 0 := Nat.le_zero.mp hab
    exact (ha hb).elim
  | succ b ih =>
    classical
    have hne : a ≠ b + 1 := fun h ↦ ha (h ▸ hb)
    have hab' : a ≤ b := by omega
    by_cases hPb : P b
    · obtain ⟨k, hk1, hk2, hnk, hsk⟩ := ih hab' hPb
      exact ⟨k, hk1, by omega, hnk, hsk⟩
    · exact ⟨b, hab', Nat.lt_succ_self b, hPb, hb⟩

private theorem exists_step_mem_and_not_mem {P : ℕ → Prop} {a b : ℕ}
    (hab : a ≤ b) (ha : P a) (hb : ¬ P b) :
    ∃ k, a ≤ k ∧ k < b ∧ P k ∧ ¬ P (k + 1) := by
  classical
  obtain ⟨k, hk1, hk2, hnk, hsk⟩ :=
    exists_step_not_mem_and_mem (P := fun n ↦ ¬ P n) hab (not_not.mpr ha) hb
  exact ⟨k, hk1, hk2, not_not.mp hnk, hsk⟩

private theorem getVert_injOn_le_length {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {u v : V} {p : G.Walk u v} (hp : p.IsHamiltonian) {i j : ℕ}
    (hi : i ≤ p.length) (hj : j ≤ p.length) (heq : p.getVert i = p.getVert j) :
    i = j := by
  have hi' : i < p.support.length := by rw [p.length_support]; omega
  have hj' : j < p.support.length := by rw [p.length_support]; omega
  have hfi : hp.getVertEquiv ⟨i, hi'⟩ = hp.getVertEquiv ⟨j, hj'⟩ := by
    rw [hp.getVertEquiv_apply, hp.getVertEquiv_apply]
    exact heq
  exact congrArg Fin.val (hp.getVertEquiv.injective hfi)

private theorem idx_le_length {V : Type*} {G : SimpleGraph V}
    {u v : V} {p : G.Walk u v} (i : Fin p.support.length) :
    i.val ≤ p.length := by
  have hi : i.val < p.support.length := i.isLt
  have hlen : p.support.length = p.length + 1 := p.length_support
  omega

private theorem getVert_symm_eq {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {u v : V} {p : G.Walk u v} (hp : p.IsHamiltonian) (w : V) :
    p.getVert (hp.getVertEquiv.symm w).val = w := by
  change (p.getVert ∘ Fin.val) (hp.getVertEquiv.symm w) = w
  rw [← hp.getVertEquiv_apply]
  exact hp.getVertEquiv.apply_symm_apply w

/-- If `B` is a nonempty vertex set in `G` such that every edge from `B` to its complement goes
to a single outside vertex `h ∉ B`, then every Hamiltonian path in `G` has at least one endpoint
in `B`. -/
theorem mem_endpoints_of_isHamiltonian_of_unique_outside_neighbor
    {V : Type*} [DecidableEq V] {G : SimpleGraph V} {B : Set V} {h : V}
    {u v : V} {p : G.Walk u v} (hp : p.IsHamiltonian) (hB : B.Nonempty) (hh : h ∉ B)
    (hcut : ∀ x ∈ B, ∀ y ∉ B, G.Adj x y → y = h) :
    u ∈ B ∨ v ∈ B := by
  classical
  by_contra hnot
  rw [not_or] at hnot
  rcases hnot with ⟨hu, hv⟩
  rcases hB with ⟨b₀, hb₀⟩
  let ib := hp.getVertEquiv.symm b₀
  let ih := hp.getVertEquiv.symm h
  have hib_le : ib.val ≤ p.length := idx_le_length ib
  have hih_le : ih.val ≤ p.length := idx_le_length ih
  have hib_eq : p.getVert ib.val = b₀ := getVert_symm_eq hp b₀
  have hih_eq : p.getVert ih.val = h := getVert_symm_eq hp h
  have hib_mem : p.getVert ib.val ∈ B := hib_eq ▸ hb₀
  have hne : ib.val ≠ ih.val := by
    intro hval
    have hbh : b₀ = h := by rw [← hib_eq, hval, hih_eq]
    exact hh (hbh ▸ hb₀)
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · obtain ⟨k, _, hk_lt, hnk, hsk⟩ :=
      exists_step_not_mem_and_mem (P := fun idx ↦ p.getVert idx ∈ B)
        (Nat.zero_le ib.val) (by simpa using hu) hib_mem
    have hadj : G.Adj (p.getVert (k + 1)) (p.getVert k) :=
      (p.adj_getVert_succ (by omega)).symm
    have hk_eq_h : p.getVert k = h := hcut _ hsk _ hnk hadj
    have hk_eq_ih : k = ih.val :=
      getVert_injOn_le_length hp (by omega) hih_le (hk_eq_h.trans hih_eq.symm)
    omega
  · obtain ⟨k, hk_ge, hk_lt, hk_mem, hnsk⟩ :=
      exists_step_mem_and_not_mem (P := fun idx ↦ p.getVert idx ∈ B)
        hib_le hib_mem (by simpa using hv)
    have hadj : G.Adj (p.getVert k) (p.getVert (k + 1)) := p.adj_getVert_succ hk_lt
    have hk1_eq_h : p.getVert (k + 1) = h := hcut _ hk_mem _ hnsk hadj
    have hk1_eq_ih : k + 1 = ih.val :=
      getVert_injOn_le_length hp (by omega) hih_le (hk1_eq_h.trans hih_eq.symm)
    omega

/-- Finite-set formulation of `mem_endpoints_of_isHamiltonian_of_unique_outside_neighbor`. -/
theorem mem_endpoints_of_isHamiltonian_of_unique_outside_neighbor_finset
    {V : Type*} [DecidableEq V] {G : SimpleGraph V} {B : Finset V} {h : V}
    {u v : V} {p : G.Walk u v} (hp : p.IsHamiltonian) (hB : B.Nonempty) (hh : h ∉ B)
    (hcut : ∀ x ∈ B, ∀ y ∉ B, G.Adj x y → y = h) :
    u ∈ B ∨ v ∈ B :=
  mem_endpoints_of_isHamiltonian_of_unique_outside_neighbor (B := (B : Set V)) hp
    (Finset.coe_nonempty.mpr hB) hh hcut

/-- If every edge from `B` to its complement goes to `h`, and there exists a vertex `w_out ∉ B`
distinct from `h`, then no Hamiltonian path in `G` can have both endpoints in `B`. -/
theorem not_both_mem_endpoints_of_isHamiltonian_of_unique_outside_neighbor
    {V : Type*} [DecidableEq V] {G : SimpleGraph V} {B : Set V} {h : V}
    {u v : V} {p : G.Walk u v} (hp : p.IsHamiltonian) {w_out : V}
    (hw_not : w_out ∉ B) (hw_ne : w_out ≠ h)
    (hcut : ∀ x ∈ B, ∀ y ∉ B, G.Adj x y → y = h) :
    ¬ (u ∈ B ∧ v ∈ B) := by
  classical
  rintro ⟨hu, hv⟩
  let iw := hp.getVertEquiv.symm w_out
  have hiw_le : iw.val ≤ p.length := idx_le_length iw
  have hiw_eq : p.getVert iw.val = w_out := getVert_symm_eq hp w_out
  have hiw_not : p.getVert iw.val ∉ B := hiw_eq ▸ hw_not
  obtain ⟨k₁, _, hk₁_lt, hk₁_mem, hk₁_not⟩ :=
    exists_step_mem_and_not_mem (P := fun idx ↦ p.getVert idx ∈ B)
      (Nat.zero_le iw.val) (by simpa using hu) hiw_not
  have hk₁_h : p.getVert (k₁ + 1) = h :=
    hcut _ hk₁_mem _ hk₁_not (p.adj_getVert_succ (by omega))
  have hk₁_ne_iw : k₁ + 1 ≠ iw.val := by
    intro heq
    exact hw_ne (by rw [← hiw_eq, ← heq, hk₁_h])
  obtain ⟨k₂, hk₂_ge, hk₂_lt, hk₂_not, hk₂_mem⟩ :=
    exists_step_not_mem_and_mem (P := fun idx ↦ p.getVert idx ∈ B)
      hiw_le hiw_not (by simpa using hv)
  have hk₂_h : p.getVert k₂ = h :=
    hcut _ hk₂_mem _ hk₂_not (p.adj_getVert_succ hk₂_lt).symm
  have hk₂_ne_iw : iw.val ≠ k₂ := by
    intro heq
    exact hw_ne (by rw [← hiw_eq, heq, hk₂_h])
  have heq_idx : k₁ + 1 = k₂ :=
    getVert_injOn_le_length hp (by omega) (by omega) (hk₁_h.trans hk₂_h.symm)
  omega

/-- Finite-set formulation of
`not_both_mem_endpoints_of_isHamiltonian_of_unique_outside_neighbor`. -/
theorem not_both_mem_endpoints_of_isHamiltonian_of_unique_outside_neighbor_finset
    {V : Type*} [DecidableEq V] {G : SimpleGraph V} {B : Finset V} {h : V}
    {u v : V} {p : G.Walk u v} (hp : p.IsHamiltonian) {w_out : V}
    (hw_not : w_out ∉ B) (hw_ne : w_out ≠ h)
    (hcut : ∀ x ∈ B, ∀ y ∉ B, G.Adj x y → y = h) :
    ¬ (u ∈ B ∧ v ∈ B) :=
  not_both_mem_endpoints_of_isHamiltonian_of_unique_outside_neighbor (B := (B : Set V)) hp
    hw_not hw_ne hcut

/-- Under the unique-outside-neighbor condition together with a vertex `w_out ∉ B` distinct from
`h`, any Hamiltonian path in `G` has exactly one endpoint in `B`. -/
theorem xor_mem_endpoints_of_isHamiltonian_of_unique_outside_neighbor
    {V : Type*} [DecidableEq V] {G : SimpleGraph V} {B : Set V} {h : V}
    {u v : V} {p : G.Walk u v} (hp : p.IsHamiltonian) (hB : B.Nonempty) (hh : h ∉ B)
    {w_out : V} (hw_not : w_out ∉ B) (hw_ne : w_out ≠ h)
    (hcut : ∀ x ∈ B, ∀ y ∉ B, G.Adj x y → y = h) :
    (u ∈ B ∧ v ∉ B) ∨ (u ∉ B ∧ v ∈ B) := by
  have hor := mem_endpoints_of_isHamiltonian_of_unique_outside_neighbor hp hB hh hcut
  have hnb := not_both_mem_endpoints_of_isHamiltonian_of_unique_outside_neighbor hp
    hw_not hw_ne hcut
  rcases hor with hu | hv
  · exact Or.inl ⟨hu, fun hv ↦ hnb ⟨hu, hv⟩⟩
  · exact Or.inr ⟨fun hu ↦ hnb ⟨hu, hv⟩, hv⟩

end SingleEndBlock

/-! ### Multi-End-Block Non-Traceability Obstruction -/

section MultiEndBlock

private lemma card_filter_mem_le_one {V ι : Type*} [Fintype ι] (B : ι → Set V)
    (hdisj : (Set.univ : Set ι).PairwiseDisjoint B) (w : V)
    [DecidablePred fun i : ι ↦ w ∈ B i] :
    (Finset.univ.filter fun i : ι ↦ w ∈ B i).card ≤ 1 := by
  refine Finset.card_le_one.mpr fun i₁ hi₁ i₂ hi₂ ↦ ?_
  rw [Finset.mem_filter] at hi₁ hi₂
  by_contra hne
  exact Set.disjoint_left.mp (hdisj (Set.mem_univ i₁) (Set.mem_univ i₂) hne) hi₁.2 hi₂.2

/-- A graph admitting a pairwise disjoint family of at least three nonempty vertex sets, each with
a single outside attachment vertex, has no Hamiltonian path. -/
theorem not_isTraceable_of_three_endBlocks {V ι : Type*} [DecidableEq V] [Fintype ι]
    {G : SimpleGraph V} (B : ι → Set V) (h : ι → V) (hcard : 3 ≤ Fintype.card ι)
    (hdisj : (Set.univ : Set ι).PairwiseDisjoint B) (hB : ∀ i : ι, (B i).Nonempty)
    (hh : ∀ i : ι, h i ∉ B i)
    (hcut : ∀ i : ι, ∀ x ∈ B i, ∀ y ∉ B i, G.Adj x y → y = h i) :
    ¬ IsTraceable G := by
  classical
  intro htrace
  obtain ⟨u, v, p, hp⟩ := isTraceable_iff.mp htrace
  let Au : Finset ι := Finset.univ.filter fun i ↦ u ∈ B i
  let Av : Finset ι := Finset.univ.filter fun i ↦ v ∈ B i
  have hAu : Au.card ≤ 1 := card_filter_mem_le_one B hdisj u
  have hAv : Av.card ≤ 1 := card_filter_mem_le_one B hdisj v
  have huniv : (Finset.univ : Finset ι) ⊆ Au ∪ Av := by
    intro i _
    rcases mem_endpoints_of_isHamiltonian_of_unique_outside_neighbor
        hp (hB i) (hh i) (hcut i) with hu | hv
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hu⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hv⟩)
  have hle : Fintype.card ι ≤ 2 := by
    calc
      Fintype.card ι = (Finset.univ : Finset ι).card := Finset.card_univ.symm
      _ ≤ (Au ∪ Av).card := Finset.card_le_card huniv
      _ ≤ Au.card + Av.card := Finset.card_union_le Au Av
      _ ≤ 1 + 1 := Nat.add_le_add hAu hAv
  omega

/-- Finite-set formulation of `not_isTraceable_of_three_endBlocks`. -/
theorem not_isTraceable_of_three_endBlocks_finset {V ι : Type*} [DecidableEq V] [Fintype ι]
    {G : SimpleGraph V} (B : ι → Finset V) (h : ι → V) (hcard : 3 ≤ Fintype.card ι)
    (hdisj : (Set.univ : Set ι).PairwiseDisjoint B) (hB : ∀ i : ι, (B i).Nonempty)
    (hh : ∀ i : ι, h i ∉ B i)
    (hcut : ∀ i : ι, ∀ x ∈ B i, ∀ y ∉ B i, G.Adj x y → y = h i) :
    ¬ IsTraceable G := by
  refine not_isTraceable_of_three_endBlocks (fun i ↦ (B i : Set V)) h hcard ?_ ?_ hh hcut
  · intro i hi j hj hne
    exact Finset.disjoint_coe.mpr (hdisj hi hj hne)
  · intro i
    exact Finset.coe_nonempty.mpr (hB i)

/-- A finite graph admitting a pairwise disjoint family of at least three nonempty vertex sets, each
with a single outside attachment vertex, is not Hamiltonian. -/
theorem not_isHamiltonian_of_three_endBlocks {V ι : Type*} [Fintype V] [DecidableEq V]
    [Fintype ι] {G : SimpleGraph V} (B : ι → Set V) (h : ι → V) (hcard : 3 ≤ Fintype.card ι)
    (hdisj : (Set.univ : Set ι).PairwiseDisjoint B) (hB : ∀ i : ι, (B i).Nonempty)
    (hh : ∀ i : ι, h i ∉ B i)
    (hcut : ∀ i : ι, ∀ x ∈ B i, ∀ y ∉ B i, G.Adj x y → y = h i) :
    ¬ G.IsHamiltonian :=
  fun hG ↦ not_isTraceable_of_three_endBlocks B h hcard hdisj hB hh hcut
    (isTraceable_of_isHamiltonian hG)

/-- Finite-set formulation of `not_isHamiltonian_of_three_endBlocks`. -/
theorem not_isHamiltonian_of_three_endBlocks_finset {V ι : Type*} [Fintype V] [DecidableEq V]
    [Fintype ι] {G : SimpleGraph V} (B : ι → Finset V) (h : ι → V) (hcard : 3 ≤ Fintype.card ι)
    (hdisj : (Set.univ : Set ι).PairwiseDisjoint B) (hB : ∀ i : ι, (B i).Nonempty)
    (hh : ∀ i : ι, h i ∉ B i)
    (hcut : ∀ i : ι, ∀ x ∈ B i, ∀ y ∉ B i, G.Adj x y → y = h i) :
    ¬ G.IsHamiltonian :=
  fun hG ↦ not_isTraceable_of_three_endBlocks_finset B h hcard hdisj hB hh hcut
    (isTraceable_of_isHamiltonian hG)

end MultiEndBlock

/-! ### Non-Traceability of `familyGraph` and `equalityGraph` -/

section FamilyObstruction

/-- For `1 ≤ s` and `t ≤ r`, every Hamiltonian path in `familyGraph m r t s` has at least one
endpoint in each end block `endBlockPart b`. -/
theorem mem_endBlockPart_endpoints_of_isHamiltonian {m r t s : ℕ} (hs : 1 ≤ s) (htr : t ≤ r)
    {u v : FamilyVertex m r t s} {p : (familyGraph m r t s).Walk u v} (hp : p.IsHamiltonian)
    (b : Fin t) :
    u ∈ endBlockPart b ∨ v ∈ endBlockPart b := by
  refine mem_endpoints_of_isHamiltonian_of_unique_outside_neighbor_finset hp
    (h := FamilyVertex.indep (Fin.castLE htr b)) (endBlockPart_nonempty hs b) (by simp)
    fun x hx y hy hadj ↦ ?_
  exact (adj_endBlockPart_outside htr hx hy).mp hadj

/-- For `1 ≤ s`, `2 ≤ t`, and `t ≤ r`, no Hamiltonian path in `familyGraph m r t s` can have both
endpoints in the same end block `endBlockPart b`. -/
theorem not_both_mem_endBlockPart_endpoints_of_isHamiltonian {m r t s : ℕ} (hs : 1 ≤ s)
    (ht : 2 ≤ t) (htr : t ≤ r) {u v : FamilyVertex m r t s}
    {p : (familyGraph m r t s).Walk u v} (hp : p.IsHamiltonian) (b : Fin t) :
    ¬ (u ∈ endBlockPart b ∧ v ∈ endBlockPart b) := by
  obtain ⟨b', hb'⟩ :=
    Fintype.exists_ne_of_one_lt_card (by simp only [Fintype.card_fin]; omega) b
  refine not_both_mem_endpoints_of_isHamiltonian_of_unique_outside_neighbor_finset hp
    (h := FamilyVertex.indep (Fin.castLE htr b)) (w_out := FamilyVertex.block b' ⟨0, hs⟩)
    (by simp [hb']) (by simp) fun x hx y hy hadj ↦ ?_
  exact (adj_endBlockPart_outside htr hx hy).mp hadj

/-- For `1 ≤ s`, `3 ≤ t`, and `t ≤ r`, the graph `familyGraph m r t s` has no Hamiltonian path. -/
theorem not_isTraceable_familyGraph {m r t s : ℕ} (hs : 1 ≤ s) (ht : 3 ≤ t) (htr : t ≤ r) :
    ¬ IsTraceable (familyGraph m r t s) := by
  refine not_isTraceable_of_three_endBlocks_finset
    (endBlockPart (m := m) (r := r) (s := s)) (fun b ↦ .indep (Fin.castLE htr b))
    (by simpa using ht) pairwiseDisjoint_endBlockPart (endBlockPart_nonempty hs)
    (by simp) fun b x hx y hy hadj ↦ ?_
  exact (adj_endBlockPart_outside htr hx hy).mp hadj

/-- For `1 ≤ s`, `3 ≤ t`, and `t ≤ r`, the graph `familyGraph m r t s` is not Hamiltonian. -/
theorem not_isHamiltonian_familyGraph {m r t s : ℕ} (hs : 1 ≤ s) (ht : 3 ≤ t) (htr : t ≤ r) :
    ¬ (familyGraph m r t s).IsHamiltonian :=
  fun h ↦ not_isTraceable_familyGraph hs ht htr (isTraceable_of_isHamiltonian h)

/-- For `1 ≤ s` and `3 ≤ t`, the equality-subfamily graph `equalityGraph s t` has no Hamiltonian
path. -/
theorem not_isTraceable_equalityGraph {s t : ℕ} (hs : 1 ≤ s) (ht : 3 ≤ t) :
    ¬ IsTraceable (equalityGraph s t) := by
  rw [isTraceable_equalityGraph_iff]
  exact not_isTraceable_familyGraph hs ht (Nat.le_succ t)

/-- For `1 ≤ s` and `3 ≤ t`, the equality-subfamily graph `equalityGraph s t` is not Hamiltonian.
-/
theorem not_isHamiltonian_equalityGraph {s t : ℕ} (hs : 1 ≤ s) (ht : 3 ≤ t) :
    ¬ (equalityGraph s t).IsHamiltonian :=
  fun h ↦ not_isTraceable_equalityGraph hs ht (isTraceable_of_isHamiltonian h)

end FamilyObstruction

end Papers.arxiv_2609_19195
