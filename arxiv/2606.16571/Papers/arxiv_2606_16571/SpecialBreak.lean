module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiangdong Ai, Tianyu Huang, Xiangzhou Liu,
   Chaoliang Tang, Zongqun Xu,
   "Quasi-kernels in Hereditary Classes and Applications to Break Digraphs",
   arXiv:2606.16571, https://arxiv.org/abs/2606.16571. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Digraph.Break

/-!
# Special Subclasses of Break Digraphs with Half-Order Quasi-Kernels

This module formalizes Section 5 of Jiangdong Ai, Tianyu Huang, Xiangzhou Liu, Chaoliang Tang, and
Zongqun Xu, *Quasi-kernels in Hereditary Classes and Applications to Break Digraphs*
(`arXiv:2606.16571`, `main-3.tex`) under standard Lean axioms,
together with concrete `6`-vertex intended-domain benchmarks:

1. **One-way break partitions and one-way break digraphs (`Definition 5.1`)**:
   `IsOneWayBreak D S` and `IsOneWayBreakDigraph D`, asserting that `D.induce S` is acyclic,
   `D.induce Sᶜ` is a tournament, and no arc runs from `S` to `Sᶜ` (so all cross-arcs are directed
   from the tournament side `Sᶜ` into the acyclic side `S`). We establish asymmetry (`IsOriented`),
   inclusion into break digraphs (`IsOneWayBreak.isBreak`, `IsOneWayBreakDigraph.isBreakDigraph`),
   stability under induced subdigraphs and digraph isomorphisms, and hereditariness
   (`isHereditaryDigraphClass_isOneWayBreakDigraph`).
2. **Half-order quasi-kernels in source-free one-way break digraphs
   (`Theorem 5.2`)**:
   every finite source-free one-way break digraph `D` admits a `2`-kernel `K` satisfying
   `(K.ncard : ℝ) ≤ (Nat.card V : ℝ) / 2` (`exists_quasiKernel_le_half_of_isOneWayBreak`,
   `exists_quasiKernel_le_half_of_isOneWayBreakDigraph`, and
   `exists_quasiKernel_le_half_of_isOneWayBreakDigraph_fin`), proved unconditionally by strong
   induction on the number of arcs inside `S`, including a self-contained proof of the cited
   one-way split base case (`D.IsStableSet S`) of Ai, Gerke, Gutin, Yeo, and Zhou via the weighted
   half-neighborhood property on the source-free tournament `D.induce Sᶜ`.
3. **Half-order quasi-kernels from small acyclic-side out-kernels
   (`Theorem 5.3`)**:
   for any finite break digraph `D` with break `S` and `1`-kernel `Subtype.val ⁻¹' K` of
   `D.induce S` (`K ⊆ S`), if `(K.ncard : ℝ) + 1 ≤ (Nat.card V : ℝ) / 2` — or if
   `Sᶜ ⊆ D.closedOutImage K` and `(K.ncard : ℝ) ≤ (Nat.card V : ℝ) / 2` — then `D` admits a
   `2`-kernel `Q` satisfying `(Q.ncard : ℝ) ≤ (Nat.card V : ℝ) / 2`
   (`exists_quasiKernel_le_half_of_outKernel_side`, together with specializations to
   `(K.ncard : ℝ) + 1 ≤ (Nat.card V : ℝ) / 2`, the canonical `(D.induce S).acyclicKernel`, and
   `Fin n`). Note that the source-freeness hypothesis is unused in the proof of Theorem 5.3 and is
   therefore omitted to give the natural sharper statement.
4. **Intended-domain benchmarks on `Fin 6`**:
   `oneWayBreakBenchmarkFinSix` and `twoWayOutKernelBenchmarkFinSix`, certifying joint
   satisfiability of all hypotheses of Theorems 5.2 and 5.3 on concrete `6`-vertex source-free
   break digraphs that are neither acyclic, nor tournaments, nor split digraphs.

## Main declarations

- `Papers.arxiv_2606_16571.IsOneWayBreak`,
  `Papers.arxiv_2606_16571.IsOneWayBreakDigraph`,
  `Papers.arxiv_2606_16571.IsOneWayBreak.isBreak`,
  `Papers.arxiv_2606_16571.isHereditaryDigraphClass_isOneWayBreakDigraph`
- `Papers.arxiv_2606_16571.exists_quasiKernel_le_half_of_isOneWayBreak`,
  `Papers.arxiv_2606_16571.exists_quasiKernel_le_half_of_isOneWayBreakDigraph`,
  `Papers.arxiv_2606_16571.exists_quasiKernel_le_half_of_isOneWayBreakDigraph_fin`
- `Papers.arxiv_2606_16571.exists_quasiKernel_le_half_of_outKernel_side`,
  `Papers.arxiv_2606_16571.exists_quasiKernel_le_half_of_outKernel_add_one`,
  `Papers.arxiv_2606_16571.exists_quasiKernel_le_half_of_acyclicKernel_add_one`,
  `Papers.arxiv_2606_16571.exists_quasiKernel_le_half_of_outKernel_side_fin`
- `Papers.arxiv_2606_16571.oneWayBreakBenchmarkFinSix`,
  `Papers.arxiv_2606_16571.oneWayBreakBenchmarkFinSix_properties`,
  `Papers.arxiv_2606_16571.twoWayOutKernelBenchmarkFinSix`,
  `Papers.arxiv_2606_16571.twoWayOutKernelBenchmarkFinSix_properties`

## Source correspondence

- `main-3.tex` (Section 5, lines 702–824):
  - `Definition 5.1` (lines 708–712): `IsOneWayBreak`, `IsOneWayBreakDigraph`, and their
    hereditary closure properties.
  - `Theorem 5.2` (`\label{thm:one-way-break}`, lines 714–773):
    `exists_quasiKernel_le_half_of_isOneWayBreak`,
    `exists_quasiKernel_le_half_of_isOneWayBreakDigraph`,
    `exists_quasiKernel_le_half_of_isOneWayBreakDigraph_fin`.
  - `Theorem 5.3` (`\label{thm:outkernel-side}`, lines 775–823):
    `exists_quasiKernel_le_half_of_outKernel_side`,
    `exists_quasiKernel_le_half_of_outKernel_add_one`,
    `exists_quasiKernel_le_half_of_acyclicKernel_add_one`,
    `exists_quasiKernel_le_half_of_outKernel_side_fin`.

## Formalization Notes

None.
-/

@[expose] public section

open Finset Function Relation Digraph

namespace Papers.arxiv_2606_16571

/-! ### 1. One-Way Break Partitions and One-Way Break Digraphs -/

section OneWayBreak
variable {V W : Type*}

/-- A subset `S : Set V` is a **one-way break** of a digraph `D` if `D.induce S` is acyclic,
`D.induce Sᶜ` is a tournament, and no arc of `D` is directed from `S` to `Sᶜ` (so every cross-arc
between `S` and `Sᶜ` runs from `Sᶜ` to `S`). -/
def IsOneWayBreak (D : Digraph V) (S : Set V) : Prop :=
  (D.induce S).IsAcyclic ∧ (D.induce Sᶜ).IsTournament ∧
    ∀ ⦃s : V⦄, s ∈ S → ∀ ⦃t : V⦄, t ∈ Sᶜ → ¬ D.Adj s t

/-- Definitional unfolding of `IsOneWayBreak`. -/
lemma isOneWayBreak_def (D : Digraph V) (S : Set V) :
    IsOneWayBreak D S = ((D.induce S).IsAcyclic ∧ (D.induce Sᶜ).IsTournament ∧
      ∀ ⦃s : V⦄, s ∈ S → ∀ ⦃t : V⦄, t ∈ Sᶜ → ¬ D.Adj s t) := rfl

/-- Characterization of `IsOneWayBreak`. -/
@[grind =] theorem isOneWayBreak_iff {D : Digraph V} {S : Set V} :
    IsOneWayBreak D S ↔ (D.induce S).IsAcyclic ∧ (D.induce Sᶜ).IsTournament ∧
      ∀ ⦃s : V⦄, s ∈ S → ∀ ⦃t : V⦄, t ∈ Sᶜ → ¬ D.Adj s t := .rfl

/-- If `S` is a one-way break of `D`, then the induced subdigraph `D.induce S` is acyclic. -/
theorem IsOneWayBreak.isAcyclic {D : Digraph V} {S : Set V} (h : IsOneWayBreak D S) :
    (D.induce S).IsAcyclic := h.1

/-- If `S` is a one-way break of `D`, then the complementary induced subdigraph `D.induce Sᶜ` is a
tournament. -/
theorem IsOneWayBreak.isTournament {D : Digraph V} {S : Set V} (h : IsOneWayBreak D S) :
    (D.induce Sᶜ).IsTournament := h.2.1

/-- Across a one-way break `S` of `D`, no arc is directed from `s ∈ S` to `t ∈ Sᶜ`. -/
theorem IsOneWayBreak.not_adj_of_mem {D : Digraph V} {S : Set V} (h : IsOneWayBreak D S)
    {s t : V} (hs : s ∈ S) (ht : t ∈ Sᶜ) : ¬ D.Adj s t :=
  h.2.2 hs ht

/-- Every digraph admitting a one-way break `S` is oriented (asymmetric): `D.induce S` is acyclic,
`D.induce Sᶜ` is a tournament, and arcs from `S` to `Sᶜ` are forbidden. -/
theorem IsOneWayBreak.isOriented {D : Digraph V} {S : Set V} (h : IsOneWayBreak D S) :
    D.IsOriented := by
  intro u v huv hvu
  by_cases hu : u ∈ S <;> by_cases hv : v ∈ S
  · exact h.isAcyclic.isOriented (u := ⟨u, hu⟩) (v := ⟨v, hv⟩)
      (induce_adj.mpr huv) (induce_adj.mpr hvu)
  · exact h.not_adj_of_mem hu hv huv
  · exact h.not_adj_of_mem hv hu hvu
  · exact h.isTournament.isOriented (u := ⟨u, hu⟩) (v := ⟨v, hv⟩)
      (induce_adj.mpr huv) (induce_adj.mpr hvu)

/-- Every one-way break `S` of `D` is a break of `D`. -/
theorem IsOneWayBreak.isBreak {D : Digraph V} {S : Set V} (h : IsOneWayBreak D S) :
    D.IsBreak S :=
  ⟨h.isOriented, h.isAcyclic, h.isTournament⟩

/-- Restricting a one-way break `S` of `D` to a vertex subset `X` yields the one-way break
`Subtype.val ⁻¹' S` of `D.induce X`. -/
theorem IsOneWayBreak.induce {D : Digraph V} {S : Set V} (h : IsOneWayBreak D S) (X : Set V) :
    IsOneWayBreak (D.induce X) (Subtype.val ⁻¹' S) := by
  have hB := h.isBreak.induce X
  refine ⟨hB.isAcyclic, hB.isTournament, fun s hs t ht hst ↦ ?_⟩
  exact h.not_adj_of_mem hs ht (induce_adj.mp hst)

/-- Digraph isomorphisms preserve and reflect one-way breaks under set image. -/
theorem Iso.isOneWayBreak_image_iff {D : Digraph V} {E : Digraph W} (φ : D.Iso E) {S : Set V} :
    IsOneWayBreak E (φ '' S) ↔ IsOneWayBreak D S := by
  have hcompl : φ '' Sᶜ = (φ '' S)ᶜ := Set.image_compl_eq φ.bijective
  rw [isOneWayBreak_iff, isOneWayBreak_iff,
    (φ.induce (rfl : φ '' S = φ '' S)).isAcyclic_iff.symm,
    (φ.induce hcompl).isTournament_iff.symm]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ⟨fun h s hs t ht hst ↦ ?_, ?_⟩
  · exact h ⟨s, hs, rfl⟩ (hcompl ▸ ⟨t, ht, rfl⟩) (φ.map_rel_iff.mpr hst)
  · rintro h _ ⟨s, hs, rfl⟩ y hy hsy
    obtain ⟨t, ht, rfl⟩ := hcompl.symm ▸ hy
    exact h hs ht (φ.map_rel_iff.mp hsy)

/-- A digraph `D` is a **one-way break digraph** if it admits at least one one-way break
`S : Set V`. -/
def IsOneWayBreakDigraph (D : Digraph V) : Prop :=
  ∃ S : Set V, IsOneWayBreak D S

/-- Definitional unfolding of `IsOneWayBreakDigraph`. -/
lemma isOneWayBreakDigraph_def (D : Digraph V) :
    IsOneWayBreakDigraph D = ∃ S : Set V, IsOneWayBreak D S := rfl

/-- Characterization of `IsOneWayBreakDigraph`. -/
@[grind =] theorem isOneWayBreakDigraph_iff {D : Digraph V} :
    IsOneWayBreakDigraph D ↔ ∃ S : Set V, IsOneWayBreak D S := .rfl

/-- Every one-way break digraph is a break digraph. -/
theorem IsOneWayBreakDigraph.isBreakDigraph {D : Digraph V} (h : IsOneWayBreakDigraph D) :
    D.IsBreakDigraph :=
  let ⟨S, hS⟩ := h; ⟨S, hS.isBreak⟩

/-- Every induced subdigraph of a one-way break digraph is a one-way break digraph. -/
theorem IsOneWayBreakDigraph.induce {D : Digraph V} (h : IsOneWayBreakDigraph D) (X : Set V) :
    IsOneWayBreakDigraph (D.induce X) :=
  let ⟨S, hS⟩ := h; ⟨Subtype.val ⁻¹' S, hS.induce X⟩

/-- Digraph isomorphisms preserve and reflect the one-way break digraph property. -/
theorem Iso.isOneWayBreakDigraph_iff {D : Digraph V} {E : Digraph W} (φ : D.Iso E) :
    IsOneWayBreakDigraph D ↔ IsOneWayBreakDigraph E :=
  ⟨fun ⟨S, hS⟩ ↦ ⟨φ '' S, (Iso.isOneWayBreak_image_iff φ).mpr hS⟩,
    fun ⟨T, hT⟩ ↦ ⟨φ.symm '' T, (Iso.isOneWayBreak_image_iff φ.symm).mpr hT⟩⟩

/-- One-way break digraphs form a hereditary digraph class (closed under isomorphism and induced
subdigraphs). -/
theorem isHereditaryDigraphClass_isOneWayBreakDigraph :
    IsHereditaryDigraphClass (fun ⦃_⦄ D ↦ IsOneWayBreakDigraph D) :=
  ⟨fun _ _ _ _ φ hD ↦ (Iso.isOneWayBreakDigraph_iff φ).mp hD, fun _ _ X hD ↦ hD.induce X⟩

end OneWayBreak

/-! ### 2. Half-Order Quasi-Kernels in Source-Free One-Way Break Digraphs -/

section OneWayBreakBound

/-- One-way split base case (Ai–Gerke–Gutin–Yeo–Zhou): if `D` on a finite nonempty vertex type `V`
admits a one-way break `S` that is stable in `D` (`D.IsStableSet S`) and `D` is source-free, then
`D` admits a `2`-kernel `K` of cardinality at most `|V| / 2`. -/
private lemma special_exists_quasiKernel_le_half_of_oneWaySplit
    {V : Type*} [Finite V] [Nonempty V] {D : Digraph V} {S : Set V}
    (hD : IsOneWayBreak D S) (hsrc : D.IsSourceFree) (hst : D.IsStableSet S) :
    ∃ K : Set V, D.IsStepKernel 2 K ∧ (K.ncard : ℝ) ≤ (Nat.card V : ℝ) / 2 := by
  let _ : Fintype V := Fintype.ofFinite V
  classical
  have hsink : ∀ s ∈ S, D.IsSink s := fun s hs y hy ↦
    if hyS : y ∈ S then hst hs hyS hy else hD.not_adj_of_mem hs hyS hy
  have hex_in_T : ∀ v : V, ∃ t : (Sᶜ : Set V), D.Adj t.1 v := fun v ↦ by
    obtain ⟨u, huv⟩ := isSourceFree_iff.mp hsrc v
    exact ⟨⟨u, fun huS ↦ hsink u huS v huv⟩, huv⟩
  obtain ⟨v₀⟩ := ‹Nonempty V›
  obtain ⟨a, -⟩ := hex_in_T v₀
  obtain ⟨b, hba⟩ := hex_in_T a.1
  obtain ⟨c, hcb⟩ := hex_in_T b.1
  have hba_ne : b.1 ≠ a.1 := hD.isBreak.isLoopless.ne_of_adj hba
  have hcb_ne : c.1 ≠ b.1 := hD.isBreak.isLoopless.ne_of_adj hcb
  have hca_ne : c.1 ≠ a.1 := fun hca ↦ hD.isOriented.not_adj_symm hba (hca ▸ hcb)
  have h3_le : 3 ≤ (Sᶜ : Set V).ncard := by
    have hsub : ({c.1, b.1, a.1} : Set V) ⊆ Sᶜ := by
      rintro x (rfl | rfl | rfl)
      exacts [c.2, b.2, a.2]
    have htri : ({c.1, b.1, a.1} : Set V).ncard = 3 := by
      rw [Set.ncard_insert_of_notMem (by simp [hcb_ne, hca_ne]) (Set.toFinite _),
        Set.ncard_pair hba_ne]
    exact htri ▸ Set.ncard_le_ncard hsub (Set.toFinite _)
  choose g hg using fun s : S ↦ hex_in_T s.1
  let f : (Sᶜ : Set V) → ℕ := fun t ↦ #{s : S | g s = t}
  have hf_sum : ∀ A : Finset (Sᶜ : Set V), ∑ t ∈ A, f t = #{s : S | g s ∈ A} := fun A ↦ by
    have hdisj : (A : Set (Sᶜ : Set V)).PairwiseDisjoint
        (fun t ↦ Finset.univ.filter (fun s : S ↦ g s = t)) :=
      fun _ _ _ _ hne ↦ Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ hne (Eq.trans h1.symm h2)
    dsimp only [f]
    rw [← Finset.card_biUnion hdisj]
    congr 1
    ext s
    simp
  let H_T := D.induce Sᶜ
  obtain ⟨K_T, hK_T, hw⟩ := hD.isTournament.isBreakDigraph.hasWeightedHalfNeighborhood f
  have htot : (∑ᶠ t : (Sᶜ : Set V), f t) = S.ncard := by
    rw [finsum_eq_sum_of_fintype, hf_sum Finset.univ]
    simp only [Finset.mem_univ, Finset.filter_true_of_mem, implies_true, Finset.card_univ,
      ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
  let C_sub : Set (Sᶜ : Set V) := H_T.closedOutImage K_T
  have hfinC := Set.toFinite C_sub
  have hcov_sum : (∑ᶠ t ∈ C_sub, f t) = #{s : S | g s ∈ C_sub} := by
    rw [finsum_mem_eq_finite_toFinset_sum _ hfinC, hf_sum hfinC.toFinset]
    congr 1
    ext s
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Set.Finite.mem_toFinset]
  rw [htot, hcov_sum] at hw
  let C_T : Set V := Subtype.val '' C_sub
  let Z_bad : Set V := {s ∈ S | ∀ u ∈ C_T, ¬ D.Adj u s}
  have hZ_le : Z_bad.ncard ≤ #{s : S | g s ∉ C_sub} := by
    have hsubZ : Z_bad ⊆ Subtype.val '' {s : S | g s ∉ C_sub} := fun z ⟨hzS, hzno⟩ ↦
      ⟨⟨z, hzS⟩, fun hmem ↦ hzno (g ⟨z, hzS⟩).1 ⟨g ⟨z, hzS⟩, hmem, rfl⟩ (hg ⟨z, hzS⟩), rfl⟩
    calc
      Z_bad.ncard ≤ (Subtype.val '' {s : S | g s ∉ C_sub}).ncard :=
        Set.ncard_le_ncard hsubZ (Set.toFinite _)
      _ = {s : S | g s ∉ C_sub}.ncard := Set.ncard_image_of_injective _ Subtype.val_injective
      _ = #{s : S | g s ∉ C_sub} := by
        rw [← Set.ncard_coe_finset]
        congr 1
        ext s
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq]
  have hpartS : #{s : S | g s ∈ C_sub} + #{s : S | g s ∉ C_sub} = S.ncard := by
    have hdisj : Disjoint (Finset.univ.filter (fun s : S ↦ g s ∈ C_sub))
        (Finset.univ.filter (fun s : S ↦ g s ∉ C_sub)) :=
      Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ h2 h1
    rw [← Finset.card_union_of_disjoint hdisj]
    have hunion : Finset.univ.filter (fun s : S ↦ g s ∈ C_sub) ∪
        Finset.univ.filter (fun s : S ↦ g s ∉ C_sub) = Finset.univ := by
      ext s
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      exact em _
    rw [hunion, Finset.card_univ, ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
  let K : Set V := (Subtype.val '' K_T) ∪ Z_bad
  obtain ⟨hKT_st, hKT_cov⟩ := hK_T.image_val_of_induce
  have hK_st : D.IsStableSet K := by
    intro u hu v hv huv
    rcases hu with huKT | huZ
    · rcases hv with hvKT | hvZ
      · exact hKT_st huKT hvKT huv
      · obtain ⟨t, htKT, rfl⟩ := huKT
        exact hvZ.2 t.1 ⟨t, H_T.subset_closedOutImage K_T htKT, rfl⟩ huv
    · exact hsink u huZ.1 v huv
  have hK_cov : D.StepCovers 2 K Set.univ := by
    intro y _
    by_cases hyS : y ∈ S
    · by_cases hyZ : y ∈ Z_bad
      · exact ⟨y, .inr hyZ, by simp⟩
      · have hnot : ¬ ∀ u ∈ C_T, ¬ D.Adj u y := fun hall ↦ hyZ ⟨hyS, hall⟩
        push Not at hnot
        obtain ⟨_, ⟨t, htC, rfl⟩, hty⟩ := hnot
        rcases htC with htK | ⟨k, hkK, hkt⟩
        · exact ⟨t.1, .inl ⟨t, htK, rfl⟩, (edist_le_of_adj hty).trans Nat.one_le_ofNat⟩
        · exact ⟨k.1, .inl ⟨k, hkK, rfl⟩, (D.edist_triangle k.1 t.1 y).trans
            ((add_le_add (edist_le_of_adj (induce_adj.mp hkt))
              (edist_le_of_adj hty)).trans le_rfl)⟩
    · exact (hKT_cov.mono_left Set.subset_union_left) hyS
  have hKT_le_one : (Subtype.val '' K_T).ncard ≤ 1 := by
    have hsub_sing : K_T.Subsingleton := fun x hx y hy ↦ by_contra fun hne ↦
      (hD.isTournament.adj_or_adj hne).elim (hK_T.isStableSet hx hy) (hK_T.isStableSet hy hx)
    rw [Set.ncard_image_of_injective _ Subtype.val_injective]
    by_cases hKT_emp : K_T = ∅
    · simp [hKT_emp]
    · obtain ⟨x, hx⟩ := Set.nonempty_iff_ne_empty.mpr hKT_emp
      have hsub_x : K_T ⊆ {x} := fun y hy ↦ hsub_sing hy hx
      exact (Set.ncard_le_ncard hsub_x (Set.toFinite _)).trans_eq (Set.ncard_singleton x)
  have hK_card : K.ncard ≤ 1 + Z_bad.ncard :=
    (Set.ncard_union_le _ _).trans (Nat.add_le_add_right hKT_le_one _)
  have htot_V : S.ncard + (Sᶜ : Set V).ncard = Nat.card V :=
    Set.ncard_add_ncard_compl S
  refine ⟨K, ⟨hK_st, hK_cov⟩, ?_⟩
  have h1 : (Z_bad.ncard : ℝ) ≤ (#{s : S | g s ∉ C_sub} : ℝ) := by exact_mod_cast hZ_le
  have h2 : (#{s : S | g s ∈ C_sub} : ℝ) + (#{s : S | g s ∉ C_sub} : ℝ) = (S.ncard : ℝ) := by
    exact_mod_cast hpartS
  have h3 : (3 : ℝ) ≤ ((Sᶜ : Set V).ncard : ℝ) := by exact_mod_cast h3_le
  have h4 : (K.ncard : ℝ) ≤ 1 + (Z_bad.ncard : ℝ) := by exact_mod_cast hK_card
  have h5 : (S.ncard : ℝ) + ((Sᶜ : Set V).ncard : ℝ) = (Nat.card V : ℝ) := by
    exact_mod_cast htot_V
  linarith

private noncomputable def special_internalArcCount {V : Type*}
    (D : Digraph V) (S : Set V) : ℕ :=
  {p : V × V | p.1 ∈ S ∧ p.2 ∈ S ∧ D.Adj p.1 p.2}.ncard

/-- Every finite source-free digraph `D` admitting a one-way break `S` possesses a `2`-kernel `K`
satisfying `(K.ncard : ℝ) ≤ (Nat.card V : ℝ) / 2`. -/
theorem exists_quasiKernel_le_half_of_isOneWayBreak
    {V : Type*} [Finite V] {D : Digraph V} {S : Set V}
    (hD : IsOneWayBreak D S) (hsrc : D.IsSourceFree) :
    ∃ K : Set V, D.IsStepKernel 2 K ∧ (K.ncard : ℝ) ≤ (Nat.card V : ℝ) / 2 := by
  suffices hmain : ∀ (m : ℕ) {W : Type _} [Finite W] {E : Digraph W} {U : Set W},
      special_internalArcCount E U = m → IsOneWayBreak E U → E.IsSourceFree →
      ∃ K : Set W, E.IsStepKernel 2 K ∧ (K.ncard : ℝ) ≤ (Nat.card W : ℝ) / 2 from
    hmain _ rfl hD hsrc
  intro m
  induction m using Nat.strongRecOn with
  | ind m ih =>
    intro W _ E U hm hEU hEsrc
    by_cases hne : Nonempty W
    · by_cases hst : E.IsStableSet U
      · exact special_exists_quasiKernel_le_half_of_oneWaySplit hEU hEsrc hst
      · have hex_arc : ∃ a ∈ U, ∃ b ∈ U, E.Adj a b := by
          rw [isStableSet_iff] at hst
          push Not at hst
          exact hst
        obtain ⟨a, haU, b, hbU, hab⟩ := hex_arc
        let H_U := E.induce U
        let U_ns : Set U := {x : U | ¬ H_U.IsSink x}
        have hne_ns : Nonempty U_ns :=
          ⟨⟨⟨a, haU⟩, fun hs ↦ hs ⟨b, hbU⟩ (induce_adj.mpr hab)⟩⟩
        obtain ⟨w₀, hw₀_sink⟩ := (hEU.isAcyclic.induce U_ns).exists_isSink
        let w : W := w₀.1.1
        have hwU : w ∈ U := w₀.1.2
        let X : Set W := E.outNeighborSet w
        have hXU : X ⊆ U := fun x hx ↦ by_contra fun hxU ↦ hEU.not_adj_of_mem hwU hxU hx
        have hX_ne : X.Nonempty := by
          have hnot_sink : ¬ H_U.IsSink w₀.1 := w₀.2
          rw [isSink_iff] at hnot_sink
          push Not at hnot_sink
          obtain ⟨y, hwy⟩ := hnot_sink
          exact ⟨y.1, induce_adj.mp hwy⟩
        obtain ⟨x₀, hx₀⟩ := hX_ne
        have h1_le_X : 1 ≤ X.ncard := (Set.ncard_pos (Set.toFinite X)).mpr ⟨x₀, hx₀⟩
        have hX_sink : ∀ x ∈ X, E.IsSink x := fun x hx y hxy ↦ by
          have hxU : x ∈ U := hXU hx
          have hyU : y ∈ U := by_contra fun hyU ↦ hEU.not_adj_of_mem hxU hyU hxy
          have hx_ns : (⟨x, hxU⟩ : U) ∈ U_ns :=
            fun hs ↦ hs ⟨y, hyU⟩ (induce_adj.mpr hxy)
          exact hw₀_sink ⟨⟨x, hxU⟩, hx_ns⟩ (induce_adj.mpr (induce_adj.mpr hx))
        let R : Set W := (insert w X)ᶜ
        let E' := E.induce R
        let U' : Set R := Subtype.val ⁻¹' U
        have hE'_src : E'.IsSourceFree := by
          rw [isSourceFree_iff]
          intro u
          obtain ⟨z, hzu⟩ := isSourceFree_iff.mp hEsrc u.1
          have hzR : z ∈ R := by
            rintro (rfl | hzX)
            · exact u.2 (.inr hzu)
            · exact hX_sink z hzX u.1 hzu
          exact ⟨⟨z, hzR⟩, induce_adj.mpr hzu⟩
        have hlt : special_internalArcCount E' U' < m := by
          rw [← hm]
          let P : Set (W × W) := {p | p.1 ∈ U ∧ p.2 ∈ U ∧ E.Adj p.1 p.2}
          let P' : Set (R × R) := {q | q.1 ∈ U' ∧ q.2 ∈ U' ∧ E'.Adj q.1 q.2}
          let ι : R × R → W × W := Prod.map Subtype.val Subtype.val
          have hinj : Injective ι := fun ⟨a₁, a₂⟩ ⟨b₁, b₂⟩ h ↦
            Prod.ext (Subtype.ext (congrArg Prod.fst h)) (Subtype.ext (congrArg Prod.snd h))
          have hsub : ι '' P' ⊆ P := by
            rintro _ ⟨⟨r₁, r₂⟩, ⟨h₁, h₂, h₁₂⟩, rfl⟩
            exact ⟨h₁, h₂, induce_adj.mp h₁₂⟩
          have hwx_mem : (w, x₀) ∈ P := ⟨hwU, hXU hx₀, hx₀⟩
          have hwx_not : (w, x₀) ∉ ι '' P' := by
            rintro ⟨⟨r₁, _⟩, -, heq⟩
            have hrw : r₁.1 = w := congrArg Prod.fst heq
            exact r₁.2 (.inl hrw)
          have hssub : ι '' P' ⊂ P := ⟨hsub, fun hP ↦ hwx_not (hP hwx_mem)⟩
          calc
            special_internalArcCount E' U' = (ι '' P').ncard :=
              (Set.ncard_image_of_injective P' hinj).symm
            _ < P.ncard := Set.ncard_lt_ncard hssub (Set.toFinite P)
        obtain ⟨K'_sub, hK'_sub, hcard'⟩ := ih _ hlt rfl (hEU.induce R) hE'_src
        let K' : Set W := Subtype.val '' K'_sub
        obtain ⟨hst₀, hcov₀⟩ := hK'_sub.image_val_of_induce
        have hK'_card : K'.ncard = K'_sub.ncard :=
          Set.ncard_image_of_injective K'_sub Subtype.val_injective
        have hw_not_X : w ∉ X := hEU.isBreak.isLoopless w
        have hins_card : (insert w X).ncard = X.ncard + 1 :=
          Set.ncard_insert_of_notMem hw_not_X (Set.toFinite X)
        have hR_add : Nat.card R + (X.ncard + 1) = Nat.card W := by
          rw [Nat.card_coe_set_eq, ← hins_card, Nat.add_comm]
          exact Set.ncard_add_ncard_compl (insert w X)
        by_cases hadj : ∃ u ∈ K', E.Adj u w
        · obtain ⟨u, huK', huw⟩ := hadj
          refine ⟨K', ⟨hst₀, fun y _ ↦ ?_⟩, ?_⟩
          · by_cases hyR : y ∈ R
            · exact hcov₀ hyR
            · rcases (by simpa only [R, Set.mem_compl_iff, not_not] using hyR : y ∈ insert w X)
                with rfl | hyX
              · exact ⟨u, huK', (edist_le_of_adj huw).trans Nat.one_le_ofNat⟩
              · exact ⟨u, huK', (E.edist_triangle u w y).trans
                  ((add_le_add (edist_le_of_adj huw) (edist_le_of_adj hyX)).trans le_rfl)⟩
          · rw [hK'_card]
            have hle_RW : (Nat.card R : ℝ) ≤ (Nat.card W : ℝ) := by
              have : Nat.card R ≤ Nat.card W := by omega
              exact_mod_cast this
            linarith
        · push Not at hadj
          refine ⟨insert w K', ⟨fun a ha b hb hab ↦ ?_, fun y _ ↦ ?_⟩, ?_⟩
          · rcases ha with rfl | ha' <;> rcases hb with rfl | ⟨⟨_, hbR⟩, hy, rfl⟩
            exacts [hEU.isBreak.isLoopless w hab, hbR (.inr hab), hadj a ha' hab,
              hst₀ ha' ⟨_, hy, rfl⟩ hab]
          · by_cases hyR : y ∈ R
            · exact (hcov₀.mono_left (Set.subset_insert w K')) hyR
            · rcases (by simpa only [R, Set.mem_compl_iff, not_not] using hyR : y ∈ insert w X)
                with rfl | hyX
              · exact ⟨w, .inl rfl, by simp⟩
              · exact ⟨w, .inl rfl, (edist_le_of_adj hyX).trans Nat.one_le_ofNat⟩
          · have hins_le : ((insert w K').ncard : ℝ) ≤ (K'_sub.ncard : ℝ) + 1 := by
              rw [← hK'_card]
              exact_mod_cast Set.ncard_insert_le w K'
            have hR_two : (Nat.card R : ℝ) + 2 ≤ (Nat.card W : ℝ) := by
              have : Nat.card R + 2 ≤ Nat.card W := by omega
              exact_mod_cast this
            linarith
    · have : IsEmpty W := not_nonempty_iff.mp hne
      exact ⟨∅, ⟨isStableSet_empty E, fun w ↦ isEmptyElim w⟩, by simp⟩

/-- Every finite source-free one-way break digraph `D` possesses a `2`-kernel `K` satisfying
`(K.ncard : ℝ) ≤ (Nat.card V : ℝ) / 2`. -/
theorem exists_quasiKernel_le_half_of_isOneWayBreakDigraph
    {V : Type*} [Finite V] {D : Digraph V}
    (hD : IsOneWayBreakDigraph D) (hsrc : D.IsSourceFree) :
    ∃ K : Set V, D.IsStepKernel 2 K ∧ (K.ncard : ℝ) ≤ (Nat.card V : ℝ) / 2 :=
  let ⟨_, hS⟩ := hD; exists_quasiKernel_le_half_of_isOneWayBreak hS hsrc

/-- Specialization on `Fin n`: every source-free one-way break digraph `D` on `Fin n` possesses a
`2`-kernel `K` of cardinality at most `n / 2`. -/
theorem exists_quasiKernel_le_half_of_isOneWayBreakDigraph_fin
    {n : ℕ} {D : Digraph (Fin n)}
    (hD : IsOneWayBreakDigraph D) (hsrc : D.IsSourceFree) :
    ∃ K : Set (Fin n), D.IsStepKernel 2 K ∧ (K.ncard : ℝ) ≤ (n : ℝ) / 2 := by
  simpa [Nat.card_fin] using exists_quasiKernel_le_half_of_isOneWayBreakDigraph hD hsrc

end OneWayBreakBound

/-! ### 3. Half-Order Quasi-Kernels from Small Acyclic-Side Out-Kernels -/

section OutKernelSideBound

/-- If a finite digraph `D` admits a break `S` and `K ⊆ S` is an out-kernel (`1`-kernel) of
`D.induce S` satisfying either `(K.ncard : ℝ) + 1 ≤ (Nat.card V : ℝ) / 2` or
`Sᶜ ⊆ D.closedOutImage K ∧ (K.ncard : ℝ) ≤ (Nat.card V : ℝ) / 2`, then `D` admits a `2`-kernel `Q`
satisfying `(Q.ncard : ℝ) ≤ (Nat.card V : ℝ) / 2`. -/
theorem exists_quasiKernel_le_half_of_outKernel_side
    {V : Type*} [Finite V] {D : Digraph V} {S K : Set V}
    (hB : D.IsBreak S) (hKS : K ⊆ S)
    (hK : (D.induce S).IsStepKernel 1 (Subtype.val ⁻¹' K))
    (hbound : (K.ncard : ℝ) + 1 ≤ (Nat.card V : ℝ) / 2 ∨
      Sᶜ ⊆ D.closedOutImage K ∧ (K.ncard : ℝ) ≤ (Nat.card V : ℝ) / 2) :
    ∃ Q : Set V, D.IsStepKernel 2 Q ∧ (Q.ncard : ℝ) ≤ (Nat.card V : ℝ) / 2 := by
  have himg : Subtype.val '' (Subtype.val ⁻¹' K : Set S) = K := by
    ext x
    simp only [Set.mem_image, Set.mem_preimage, Subtype.exists, exists_and_right, exists_eq_right]
    exact ⟨fun ⟨_, hxK⟩ ↦ hxK, fun hxK ↦ ⟨hKS hxK, hxK⟩⟩
  obtain ⟨hK_st, hK_covS⟩ := hK.image_val_of_induce
  rw [himg] at hK_st hK_covS
  have hS_sub : S ⊆ D.closedOutImage K := stepCovers_one_iff.mp hK_covS
  by_cases hsub : Sᶜ ⊆ D.closedOutImage K
  · have huniv : D.closedOutImage K = Set.univ :=
      Set.eq_univ_iff_forall.mpr fun v ↦ by
        by_cases hv : v ∈ S
        exacts [hS_sub hv, hsub hv]
    have hK2 : D.IsStepKernel 2 K :=
      (isStepKernel_one_iff.mpr ⟨hK_st, huniv⟩).mono_deg (by decide)
    refine ⟨K, hK2, ?_⟩
    rcases hbound with h1 | ⟨_, h2⟩
    · linarith
    · exact h2
  · have hcard : (K.ncard : ℝ) + 1 ≤ (Nat.card V : ℝ) / 2 :=
      hbound.resolve_right fun h ↦ hsub h.1
    let V₀ : Set V := Sᶜ \ D.closedOutImage K
    have hne_V₀ : Nonempty V₀ := by
      have hex : ∃ x ∈ Sᶜ, x ∉ D.closedOutImage K := by
        rw [Set.subset_def] at hsub
        push Not at hsub
        exact hsub
      obtain ⟨x, hxS, hxC⟩ := hex
      exact ⟨⟨x, hxS, hxC⟩⟩
    have hV₀_tour : (D.induce V₀).IsTournament := by
      rw [isTournament_iff_isLoopless_and_forall_ne]
      refine ⟨hB.isLoopless.induce V₀, fun a b hab ↦ ?_⟩
      have hab' : (⟨a.1, a.2.1⟩ : (Sᶜ : Set V)) ≠ ⟨b.1, b.2.1⟩ :=
        fun h ↦ hab (Subtype.ext (congrArg (Subtype.val : (Sᶜ : Set V) → V) h))
      simpa only [induce_adj] using hB.isTournament.adj_iff_not_adj hab'
    obtain ⟨v₀, hv₀_king⟩ := hV₀_tour.exists_isKing
    let Q : Set V := insert v₀.1 (K \ D.outNeighborSet v₀.1)
    have hQ_st : D.IsStableSet Q := by
      intro a ha b hb hab
      rcases ha with rfl | ⟨haK, han⟩ <;> rcases hb with rfl | ⟨hbK, hbn⟩
      exacts [hB.isLoopless v₀.1 hab, hbn hab, v₀.2.2 (.inr ⟨a, haK, hab⟩), hK_st haK hbK hab]
    have hQK : D.StepCovers 1 Q K := by
      rw [stepCovers_one_iff]
      intro k hkK
      by_cases hvk : D.Adj v₀.1 k
      · exact .inr ⟨v₀.1, .inl rfl, hvk⟩
      · exact .inl (.inr ⟨hkK, hvk⟩)
    have hQ_cov_C : D.StepCovers 2 Q (D.closedOutImage K) :=
      hQK.trans (stepCovers_one_iff.mpr subset_rfl)
    have hQ_cov : D.StepCovers 2 Q Set.univ := by
      intro y _
      by_cases hyC : y ∈ D.closedOutImage K
      · exact hQ_cov_C hyC
      · have hySc : y ∈ Sᶜ := fun hyS ↦ hyC (hS_sub hyS)
        rcases isKing_iff.mp hv₀_king ⟨y, hySc, hyC⟩ with heq | hadj | ⟨u₀, hvu, huy⟩
        · have hy_eq : y = v₀.1 := congrArg Subtype.val heq
          exact ⟨v₀.1, .inl rfl, by simp [hy_eq]⟩
        · exact ⟨v₀.1, .inl rfl, (edist_le_of_adj (induce_adj.mp hadj)).trans Nat.one_le_ofNat⟩
        · exact ⟨v₀.1, .inl rfl, (D.edist_triangle v₀.1 u₀.1 y).trans
            ((add_le_add (edist_le_of_adj (induce_adj.mp hvu))
              (edist_le_of_adj (induce_adj.mp huy))).trans le_rfl)⟩
    have hQ_card : Q.ncard ≤ K.ncard + 1 :=
      (Set.ncard_insert_le v₀.1 _).trans
        (Nat.add_le_add_right (Set.ncard_le_ncard Set.sdiff_subset (Set.toFinite K)) 1)
    have hQ_real : (Q.ncard : ℝ) ≤ (K.ncard : ℝ) + 1 := by exact_mod_cast hQ_card
    exact ⟨Q, ⟨hQ_st, hQ_cov⟩, hQ_real.trans hcard⟩

/-- If a finite digraph `D` admits a break `S` and an out-kernel `Subtype.val ⁻¹' K` of
`D.induce S` (`K ⊆ S`) satisfying `(K.ncard : ℝ) + 1 ≤ (Nat.card V : ℝ) / 2`, then `D` admits a
`2`-kernel `Q` of cardinality at most `(Nat.card V : ℝ) / 2`. -/
theorem exists_quasiKernel_le_half_of_outKernel_add_one
    {V : Type*} [Finite V] {D : Digraph V} {S K : Set V}
    (hB : D.IsBreak S) (hKS : K ⊆ S)
    (hK : (D.induce S).IsStepKernel 1 (Subtype.val ⁻¹' K))
    (hcard : (K.ncard : ℝ) + 1 ≤ (Nat.card V : ℝ) / 2) :
    ∃ Q : Set V, D.IsStepKernel 2 Q ∧ (Q.ncard : ℝ) ≤ (Nat.card V : ℝ) / 2 :=
  exists_quasiKernel_le_half_of_outKernel_side hB hKS hK (.inl hcard)

/-- Canonical acyclic-kernel form: if `D` on a finite vertex type `V` admits a break `S` whose
unique `1`-kernel `(D.induce S).acyclicKernel` satisfies
`(((D.induce S).acyclicKernel).ncard : ℝ) + 1 ≤ (Nat.card V : ℝ) / 2`, then `D` admits a `2`-kernel
`Q` of cardinality at most `(Nat.card V : ℝ) / 2`. -/
theorem exists_quasiKernel_le_half_of_acyclicKernel_add_one
    {V : Type*} [Finite V] {D : Digraph V} {S : Set V}
    (hB : D.IsBreak S)
    (hcard : (((D.induce S).acyclicKernel).ncard : ℝ) + 1 ≤ (Nat.card V : ℝ) / 2) :
    ∃ Q : Set V, D.IsStepKernel 2 Q ∧ (Q.ncard : ℝ) ≤ (Nat.card V : ℝ) / 2 := by
  let K₀ : Set S := (D.induce S).acyclicKernel
  let K : Set V := Subtype.val '' K₀
  have hpre : Subtype.val ⁻¹' K = K₀ := Set.preimage_image_eq K₀ Subtype.val_injective
  have hK : (D.induce S).IsStepKernel 1 (Subtype.val ⁻¹' K) :=
    hpre ▸ hB.isAcyclic.isStepKernel_one_acyclicKernel
  have hK_card : (K.ncard : ℝ) + 1 ≤ (Nat.card V : ℝ) / 2 := by
    rwa [Set.ncard_image_of_injective K₀ Subtype.val_injective]
  exact exists_quasiKernel_le_half_of_outKernel_add_one hB (Subtype.coe_image_subset S K₀) hK
    hK_card

/-- Specialization on `Fin n`: if a digraph `D` on `Fin n` admits a break `S` and an out-kernel
`Subtype.val ⁻¹' K` of `D.induce S` (`K ⊆ S`) satisfying `(K.ncard : ℝ) + 1 ≤ (n : ℝ) / 2` (or
`Sᶜ ⊆ D.closedOutImage K ∧ (K.ncard : ℝ) ≤ (n : ℝ) / 2`), then `D` admits a `2`-kernel `Q` of
cardinality at most `n / 2`. -/
theorem exists_quasiKernel_le_half_of_outKernel_side_fin
    {n : ℕ} {D : Digraph (Fin n)} {S K : Set (Fin n)}
    (hB : D.IsBreak S) (hKS : K ⊆ S)
    (hK : (D.induce S).IsStepKernel 1 (Subtype.val ⁻¹' K))
    (hbound : (K.ncard : ℝ) + 1 ≤ (n : ℝ) / 2 ∨
      Sᶜ ⊆ D.closedOutImage K ∧ (K.ncard : ℝ) ≤ (n : ℝ) / 2) :
    ∃ Q : Set (Fin n), D.IsStepKernel 2 Q ∧ (Q.ncard : ℝ) ≤ (n : ℝ) / 2 := by
  simpa [Nat.card_fin] using exists_quasiKernel_le_half_of_outKernel_side hB hKS hK
    (by simpa [Nat.card_fin] using hbound)

end OutKernelSideBound

/-! ### 4. Intended-Domain Benchmarks on Six Vertices -/

section Benchmarks

private lemma special_isAcyclic_of_lt {V : Type*} [Preorder V] {D : Digraph V}
    (hlt : ∀ ⦃u v : V⦄, D.Adj u v → u < v) : D.IsAcyclic := by
  have htr : ∀ {u v : V}, TransGen D.Adj u v → u < v := by
    intro u v h
    induction h with
    | single ha => exact hlt ha
    | tail _ ha ih => exact ih.trans (hlt ha)
  exact fun v hvv ↦ lt_irrefl v (htr hvv)

/-- Concrete `6`-vertex source-free one-way break digraph with cyclic `3`-tournament `{0, 1, 2}`
(`0 → 1 → 2 → 0`), directed `3`-path `{3, 4, 5}` (`3 → 4 → 5`), and cross-arc `0 → 3`. -/
def oneWayBreakBenchmarkFinSix : Digraph (Fin 6) where
  Adj u v :=
    (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 0) ∨
      (u = 0 ∧ v = 3) ∨ (u = 3 ∧ v = 4) ∨ (u = 4 ∧ v = 5)

/-- Definitional unfolding of `oneWayBreakBenchmarkFinSix`. -/
lemma oneWayBreakBenchmarkFinSix_def :
    oneWayBreakBenchmarkFinSix =
      ⟨fun u v ↦ (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 0) ∨
        (u = 0 ∧ v = 3) ∨ (u = 3 ∧ v = 4) ∨ (u = 4 ∧ v = 5)⟩ := rfl

/-- Adjacency characterization in `oneWayBreakBenchmarkFinSix`. -/
@[simp, grind =] theorem oneWayBreakBenchmarkFinSix_adj (u v : Fin 6) :
    oneWayBreakBenchmarkFinSix.Adj u v ↔
      (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 0) ∨
        (u = 0 ∧ v = 3) ∨ (u = 3 ∧ v = 4) ∨ (u = 4 ∧ v = 5) := .rfl

/-- `{0, 4}` is an explicit `2`-kernel of `oneWayBreakBenchmarkFinSix` of cardinality `2 ≤ 6 / 2`.
-/
theorem isStepKernel_two_oneWayBreakBenchmarkFinSix :
    oneWayBreakBenchmarkFinSix.IsStepKernel 2 ({0, 4} : Set (Fin 6)) ∧
      ({0, 4} : Set (Fin 6)).ncard = 2 := by
  refine ⟨⟨?_, stepCovers_two_iff.mpr fun y _ ↦ ?_⟩, Set.ncard_pair (by decide)⟩
  · intro u hu v hv huv
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hu hv
    rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;> simp at huv
  · fin_cases y
    exacts [.inl (.inl rfl),
      .inr (.inl ⟨0, .inl rfl, by simp⟩),
      .inr (.inr ⟨0, .inl rfl, 1, by simp, by simp⟩),
      .inr (.inl ⟨0, .inl rfl, by simp⟩),
      .inl (.inr rfl),
      .inr (.inl ⟨4, .inr rfl, by simp⟩)]

/-- Non-degeneracy and joint hypothesis benchmark for `oneWayBreakBenchmarkFinSix`: `{3, 4, 5}` is
a non-stable one-way break of `oneWayBreakBenchmarkFinSix`, the digraph is source-free, neither
acyclic nor a tournament, and admits a `2`-kernel of cardinality at most `3`. -/
theorem oneWayBreakBenchmarkFinSix_properties :
    IsOneWayBreak oneWayBreakBenchmarkFinSix ({3, 4, 5} : Set (Fin 6)) ∧
      oneWayBreakBenchmarkFinSix.IsSourceFree ∧
      ¬ oneWayBreakBenchmarkFinSix.IsAcyclic ∧
      ¬ oneWayBreakBenchmarkFinSix.IsTournament ∧
      ¬ oneWayBreakBenchmarkFinSix.IsStableSet ({3, 4, 5} : Set (Fin 6)) ∧
      ∃ K : Set (Fin 6), oneWayBreakBenchmarkFinSix.IsStepKernel 2 K ∧ (K.ncard : ℝ) ≤ 3 := by
  have hOW : IsOneWayBreak oneWayBreakBenchmarkFinSix ({3, 4, 5} : Set (Fin 6)) := by
    refine ⟨special_isAcyclic_of_lt fun ⟨a, ha⟩ ⟨b, hb⟩ hab ↦ ?_, ?_, fun s hs t ht hst ↦ ?_⟩
    · simp only [induce_adj] at hab
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha hb
      change a < b
      rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;> simp_all
    · rw [isTournament_iff_isLoopless_and_forall_ne]
      refine ⟨fun ⟨a, _⟩ ha ↦ by fin_cases a <;> simp at ha, fun ⟨a, ha⟩ ⟨b, hb⟩ hab ↦ ?_⟩
      have hne : a ≠ b := Subtype.coe_ne_coe.mpr hab
      simp only [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff] at ha hb
      simp only [induce_adj]
      fin_cases a <;> fin_cases b <;> simp_all
    · simp only [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff] at hs ht
      fin_cases s <;> fin_cases t <;> simp_all
  have hsrc : oneWayBreakBenchmarkFinSix.IsSourceFree := by
    rw [isSourceFree_iff]
    intro v
    fin_cases v
    exacts [⟨2, by simp⟩, ⟨0, by simp⟩, ⟨1, by simp⟩, ⟨0, by simp⟩, ⟨3, by simp⟩, ⟨4, by simp⟩]
  refine ⟨hOW, hsrc, ?_, ?_, ?_, ?_⟩
  · intro hacyc
    have h01 : oneWayBreakBenchmarkFinSix.Adj 0 1 := by simp
    have h12 : oneWayBreakBenchmarkFinSix.Adj 1 2 := by simp
    have h20 : oneWayBreakBenchmarkFinSix.Adj 2 0 := by simp
    exact hacyc 0 (((TransGen.single h01).tail h12).tail h20)
  · intro hT
    rcases hT.adj_or_adj (by decide : (1 : Fin 6) ≠ 3) with h | h <;> simp at h
  · intro hst
    exact hst (u := 3) (by simp) (v := 4) (by simp) (by simp)
  · obtain ⟨hK, hc⟩ := isStepKernel_two_oneWayBreakBenchmarkFinSix
    exact ⟨{0, 4}, hK, by norm_num [hc]⟩

/-- Concrete `6`-vertex source-free two-way break digraph with cyclic `3`-tournament `{0, 1, 2}`
(`0 → 1 → 2 → 0`), acyclic out-star `{3, 4, 5}` (`3 → 4`, `3 → 5`) of unique `1`-kernel `{3}`, and
two-way cross-arcs `0 → 3` and `4 → 1`. -/
def twoWayOutKernelBenchmarkFinSix : Digraph (Fin 6) where
  Adj u v :=
    (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 0) ∨
      (u = 0 ∧ v = 3) ∨ (u = 4 ∧ v = 1) ∨ (u = 3 ∧ v = 4) ∨ (u = 3 ∧ v = 5)

/-- Definitional unfolding of `twoWayOutKernelBenchmarkFinSix`. -/
lemma twoWayOutKernelBenchmarkFinSix_def :
    twoWayOutKernelBenchmarkFinSix =
      ⟨fun u v ↦ (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 0) ∨
        (u = 0 ∧ v = 3) ∨ (u = 4 ∧ v = 1) ∨ (u = 3 ∧ v = 4) ∨ (u = 3 ∧ v = 5)⟩ := rfl

/-- Adjacency characterization in `twoWayOutKernelBenchmarkFinSix`. -/
@[simp, grind =] theorem twoWayOutKernelBenchmarkFinSix_adj (u v : Fin 6) :
    twoWayOutKernelBenchmarkFinSix.Adj u v ↔
      (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 0) ∨
        (u = 0 ∧ v = 3) ∨ (u = 4 ∧ v = 1) ∨ (u = 3 ∧ v = 4) ∨ (u = 3 ∧ v = 5) := .rfl

/-- Non-degeneracy and joint hypothesis benchmark for `twoWayOutKernelBenchmarkFinSix`: `{3, 4, 5}`
is a break (and not a one-way break) of the source-free digraph `twoWayOutKernelBenchmarkFinSix`
(which is neither acyclic nor a tournament), `{3}` is a `1`-kernel of the acyclic side satisfying
`1 + 1 ≤ 6 / 2` without covering `({3, 4, 5})ᶜ`, and `twoWayOutKernelBenchmarkFinSix` admits a
`2`-kernel of cardinality at most `3`. -/
theorem twoWayOutKernelBenchmarkFinSix_properties :
    twoWayOutKernelBenchmarkFinSix.IsBreak ({3, 4, 5} : Set (Fin 6)) ∧
      twoWayOutKernelBenchmarkFinSix.IsSourceFree ∧
      ¬ twoWayOutKernelBenchmarkFinSix.IsAcyclic ∧
      ¬ twoWayOutKernelBenchmarkFinSix.IsTournament ∧
      ¬ IsOneWayBreak twoWayOutKernelBenchmarkFinSix ({3, 4, 5} : Set (Fin 6)) ∧
      (twoWayOutKernelBenchmarkFinSix.induce ({3, 4, 5} : Set (Fin 6))).IsStepKernel 1
        (Subtype.val ⁻¹' ({3} : Set (Fin 6))) ∧
      ¬ (({3, 4, 5} : Set (Fin 6))ᶜ ⊆
        twoWayOutKernelBenchmarkFinSix.closedOutImage ({3} : Set (Fin 6))) ∧
      (({3} : Set (Fin 6)).ncard : ℝ) + 1 ≤ (6 : ℝ) / 2 ∧
      ∃ Q : Set (Fin 6), twoWayOutKernelBenchmarkFinSix.IsStepKernel 2 Q ∧ (Q.ncard : ℝ) ≤ 3 := by
  have hor : twoWayOutKernelBenchmarkFinSix.IsOriented := by
    intro u v huv hvu
    fin_cases u <;> fin_cases v <;> simp_all
  have hB : twoWayOutKernelBenchmarkFinSix.IsBreak ({3, 4, 5} : Set (Fin 6)) := by
    refine ⟨hor, special_isAcyclic_of_lt fun ⟨a, ha⟩ ⟨b, hb⟩ hab ↦ ?_, ?_⟩
    · simp only [induce_adj] at hab
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha hb
      change a < b
      rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;> simp_all
    · rw [isTournament_iff_isLoopless_and_forall_ne]
      refine ⟨hor.isLoopless.induce _, fun ⟨a, ha⟩ ⟨b, hb⟩ hab ↦ ?_⟩
      have hne : a ≠ b := Subtype.coe_ne_coe.mpr hab
      simp only [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff] at ha hb
      simp only [induce_adj]
      fin_cases a <;> fin_cases b <;> simp_all
  have hsrc : twoWayOutKernelBenchmarkFinSix.IsSourceFree := by
    rw [isSourceFree_iff]
    intro v
    fin_cases v
    exacts [⟨2, by simp⟩, ⟨0, by simp⟩, ⟨1, by simp⟩, ⟨0, by simp⟩, ⟨3, by simp⟩, ⟨3, by simp⟩]
  have hK1 : (twoWayOutKernelBenchmarkFinSix.induce ({3, 4, 5} : Set (Fin 6))).IsStepKernel 1
      (Subtype.val ⁻¹' ({3} : Set (Fin 6))) := by
    rw [isStepKernel_one_iff]
    refine ⟨fun ⟨a, _⟩ ha ⟨b, _⟩ hb hab ↦ ?_, Set.eq_univ_iff_forall.mpr fun ⟨y, hy⟩ ↦ ?_⟩
    · simp only [Set.mem_preimage, Set.mem_singleton_iff] at ha hb
      subst ha hb
      exact (hor.isLoopless.induce _) _ hab
    · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hy
      rcases hy with rfl | rfl | rfl
      exacts [.inl rfl, .inr ⟨⟨3, by simp⟩, rfl, by simp⟩, .inr ⟨⟨3, by simp⟩, rfl, by simp⟩]
  have hcard : (({3} : Set (Fin 6)).ncard : ℝ) + 1 ≤ (6 : ℝ) / 2 := by
    rw [Set.ncard_singleton]
    norm_num
  refine ⟨hB, hsrc, ?_, ?_, ?_, hK1, ?_, hcard, ?_⟩
  · intro hacyc
    have h01 : twoWayOutKernelBenchmarkFinSix.Adj 0 1 := by simp
    have h12 : twoWayOutKernelBenchmarkFinSix.Adj 1 2 := by simp
    have h20 : twoWayOutKernelBenchmarkFinSix.Adj 2 0 := by simp
    exact hacyc 0 (((TransGen.single h01).tail h12).tail h20)
  · intro hT
    rcases hT.adj_or_adj (by decide : (2 : Fin 6) ≠ 5) with h | h <;> simp at h
  · intro hOW
    exact hOW.not_adj_of_mem (s := 4) (by simp) (t := 1) (by simp) (by simp)
  · intro hcov
    have h1 : (1 : Fin 6) ∈ twoWayOutKernelBenchmarkFinSix.closedOutImage ({3} : Set (Fin 6)) :=
      hcov (by simp)
    simp at h1
  · obtain ⟨Q, hQ, hQc⟩ := exists_quasiKernel_le_half_of_outKernel_side_fin hB
      (by simp : ({3} : Set (Fin 6)) ⊆ {3, 4, 5}) hK1 (.inl hcard)
    exact ⟨Q, hQ, by linarith⟩

end Benchmarks

end Papers.arxiv_2606_16571
