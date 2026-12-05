module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David V. Feldman, Alexander Wilce, "A Note
   on Compactness and Clique Size", arXiv:2608.13320, https://arxiv.org/abs/2608.13320. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
public import Papers.arxiv_2608_13320.Defs

/-!
# Triangular Cell Partition of $\mathbb{N}$, Partial Sections, and Diagonal Closure

This module formalizes the combinatorial partition of $\mathbb{N}$ into finite triangular cells,
the common-cell orthogonality relation on $\mathbb{N}$ and its pushforward to
$\beta\mathbb{N} \times \beta\mathbb{N}$, and the diagonal closure characterization for partial
sections from Section 4 of David V. Feldman and Alexander Wilce, *A Note on Compactness and Clique
Size* (`arXiv:2608.13320`), under standard Lean axioms.

We partition $\mathbb{N}$ into consecutive intervals
$A_n = [n(n + 1)/2, (n + 1)(n + 2)/2)$ (`Papers.arxiv_2608_13320.natTriangularCell`) of every
positive cardinality $n + 1$, join distinct elements of a common cell by the orthogonality relation
$R_0$ (`Papers.arxiv_2608_13320.natCellRel`), and push $R_0$ forward to
$\beta\mathbb{N} \times \beta\mathbb{N}$ along `Prod.map pure pure`
(`Papers.arxiv_2608_13320.betaNatCellRel`). A subset $S \subseteq \mathbb{N}$ is a *partial
section* (`Papers.arxiv_2608_13320.IsNatPartialSection`) if $|S \cap A_n| \le 1$ for every
$n \in \mathbb{N}$. We prove:
1. Partition properties of $(A_n)_{n \in \mathbb{N}}$: finiteness, nonemptiness, exact cardinality
   $n + 1$, pairwise disjointness, cell-index map `natCellIndex`, and $\bigcup_n A_n = \mathbb{N}$,
   together with symmetry of the closure $\overline{R_0}$ in
   $\beta\mathbb{N} \times \beta\mathbb{N}$.
2. Characterization of partial sections via `encard` and injectivity of `natCellIndex`, extraction
   of an infinite partial section inside every infinite subset $B \subseteq \mathbb{N}$, and the
   diagonal closure criterion $(u, u) \in \overline{R_0}$ iff no member of $u$ is a partial
   section (`Papers.arxiv_2608_13320.mem_closure_betaNatCellRel_diag_iff`).
3. Decomposition of any subset $B \subseteq \mathbb{N}$ meeting every cell in at most $k$ points
   into a union of $k$ partial sections, implying that any ultrafilter containing such a $B$
   already contains a partial section.

## Main declarations

- `Papers.arxiv_2608_13320.natTriangularCell`, `Papers.arxiv_2608_13320.natCellIndex`,
  `Papers.arxiv_2608_13320.ncard_natTriangularCell`,
  `Papers.arxiv_2608_13320.encard_natTriangularCell`,
  `Papers.arxiv_2608_13320.pairwise_disjoint_natTriangularCell`,
  `Papers.arxiv_2608_13320.iUnion_natTriangularCell`: partition of $\mathbb{N}$ into triangular
  cells of cardinality $n + 1$ and cell-index map.
- `Papers.arxiv_2608_13320.natCellRel`,
  `Papers.arxiv_2608_13320.isOrthogonalityRel_natCellRel`,
  `Papers.arxiv_2608_13320.isRelClique_natCellRel_natTriangularCell`,
  `Papers.arxiv_2608_13320.betaNatCellRel`,
  `Papers.arxiv_2608_13320.isSymmetric_closure_betaNatCellRel`: common-cell orthogonality
  relation on $\mathbb{N}$ and its image in $\beta\mathbb{N} \times \beta\mathbb{N}$.
- `Papers.arxiv_2608_13320.IsNatPartialSection`,
  `Papers.arxiv_2608_13320.infinite_cells_inter_nonempty_of_infinite`,
  `Papers.arxiv_2608_13320.exists_infinite_isNatPartialSection_subset`,
  `Papers.arxiv_2608_13320.mem_closure_betaNatCellRel_diag_iff`,
  `Papers.arxiv_2608_13320.exists_biUnion_isNatPartialSection_of_encard_inter_le`,
  `Papers.arxiv_2608_13320.exists_isNatPartialSection_mem_of_bounded_cell_inter`: partial
  sections, diagonal closure characterization, and bounded transversal decomposition.

## Source correspondence

- Section 4, $\beta\omega$ triangular cell partition and common-cell relation $R_0$:
  `natTriangularCell`, `natCellIndex`, `ncard_natTriangularCell`, `encard_natTriangularCell`,
  `pairwise_disjoint_natTriangularCell`, `iUnion_natTriangularCell`, `natCellRel`,
  `betaNatCellRel`, `isSymmetric_closure_betaNatCellRel`.
- Section 4, partial sections, diagonal of $\overline{R_0}$, and bounded cell transversals:
  `IsNatPartialSection`, `exists_infinite_isNatPartialSection_subset`,
  `mem_closure_betaNatCellRel_diag_iff`,
  `exists_biUnion_isNatPartialSection_of_encard_inter_le`,
  `exists_isNatPartialSection_mem_of_bounded_cell_inter`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2608_13320

open Filter Function Set Topology TopologicalSpace

/-! ### 1. Triangular cell partition of $\mathbb{N}$ and common-cell orthogonality -/

section TriangularCells

/-- The $n$-th triangular cell $[n(n + 1)/2, (n + 1)(n + 2)/2)$ in $\mathbb{N}$, of size $n + 1$. -/
def natTriangularCell (n : ℕ) : Set ℕ :=
  Set.Ico (n * (n + 1) / 2) ((n + 1) * (n + 2) / 2)

lemma natTriangularCell_def (n : ℕ) :
    natTriangularCell n = Set.Ico (n * (n + 1) / 2) ((n + 1) * (n + 2) / 2) := by rfl

@[simp, grind =]
theorem mem_natTriangularCell_iff {n k : ℕ} :
    k ∈ natTriangularCell n ↔ n * (n + 1) / 2 ≤ k ∧ k < (n + 1) * (n + 2) / 2 :=
  Set.mem_Ico

/-- Recurrence $(n + 1)(n + 2)/2 = n(n + 1)/2 + (n + 1)$ for triangular numbers. -/
theorem nat_succ_mul_succ_div_two (n : ℕ) :
    (n + 1) * (n + 2) / 2 = n * (n + 1) / 2 + (n + 1) := by
  have h : (n + 1) * (n + 2) = n * (n + 1) + (n + 1) * 2 := by ring
  rw [h, Nat.add_mul_div_right _ _ (by positivity)]

private lemma nat_triangular_mono : Monotone fun n : ℕ ↦ n * (n + 1) / 2 := by
  intro m n hmn
  exact Nat.div_le_div_right (Nat.mul_le_mul hmn (Nat.add_le_add_right hmn 1))

/-- Each triangular cell `natTriangularCell n` is finite. -/
theorem finite_natTriangularCell (n : ℕ) : (natTriangularCell n).Finite :=
  Set.finite_Ico _ _

/-- Each triangular cell `natTriangularCell n` is nonempty. -/
theorem nonempty_natTriangularCell (n : ℕ) : (natTriangularCell n).Nonempty := by
  refine ⟨n * (n + 1) / 2, mem_natTriangularCell_iff.mpr ⟨le_rfl, ?_⟩⟩
  rw [nat_succ_mul_succ_div_two]
  omega

/-- The $n$-th triangular cell `natTriangularCell n` has cardinality $n + 1$. -/
theorem ncard_natTriangularCell (n : ℕ) : (natTriangularCell n).ncard = n + 1 := by
  rw [natTriangularCell_def, ← Finset.coe_Ico, Set.ncard_coe_finset, Nat.card_Ico,
    nat_succ_mul_succ_div_two]
  omega

/-- The $n$-th triangular cell `natTriangularCell n` has extended cardinality $n + 1$. -/
theorem encard_natTriangularCell (n : ℕ) : (natTriangularCell n).encard = n + 1 := by
  rw [← (finite_natTriangularCell n).cast_ncard_eq, ncard_natTriangularCell, Nat.cast_add,
    Nat.cast_one]

/-- Distinct triangular cells are pairwise disjoint. -/
theorem pairwise_disjoint_natTriangularCell : Pairwise (Disjoint on natTriangularCell) := by
  have hlt : ∀ {m n : ℕ}, m < n → Disjoint (natTriangularCell m) (natTriangularCell n) := by
    intro m n hmn
    have hle : (m + 1) * (m + 2) / 2 ≤ n * (n + 1) / 2 := nat_triangular_mono hmn
    exact Set.disjoint_left.mpr fun k hkm hkn ↦
      not_lt_of_ge ((mem_natTriangularCell_iff.mp hkn).1.trans' hle)
        (mem_natTriangularCell_iff.mp hkm).2
  intro m n hmn
  rcases lt_or_gt_of_ne hmn with h | h
  · exact hlt h
  · exact (hlt h).symm

/-- Every $k \in \mathbb{N}$ satisfies $k < (n + 1)(n + 2)/2$ for some $n \in \mathbb{N}$. -/
theorem exists_lt_succ_triangular (k : ℕ) : ∃ n : ℕ, k < (n + 1) * (n + 2) / 2 :=
  ⟨k, by rw [nat_succ_mul_succ_div_two]; omega⟩

/-- Index of the unique triangular cell containing $k \in \mathbb{N}$. -/
def natCellIndex (k : ℕ) : ℕ :=
  Nat.find (exists_lt_succ_triangular k)

lemma natCellIndex_def (k : ℕ) :
    natCellIndex k = Nat.find (exists_lt_succ_triangular k) := by rfl

/-- Every natural number $k$ belongs to `natTriangularCell (natCellIndex k)`. -/
theorem mem_natTriangularCell_natCellIndex (k : ℕ) :
    k ∈ natTriangularCell (natCellIndex k) := by
  rw [mem_natTriangularCell_iff, natCellIndex_def]
  refine ⟨?_, Nat.find_spec (exists_lt_succ_triangular k)⟩
  rcases eq_or_ne (Nat.find (exists_lt_succ_triangular k)) 0 with h0 | hne
  · rw [h0]
    exact Nat.zero_le k
  · obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hne
    have hmin := Nat.find_min (exists_lt_succ_triangular k) (hm ▸ Nat.lt_succ_self m)
    rw [hm]
    exact not_lt.mp hmin

/-- A natural number $k$ lies in `natTriangularCell n` if and only if `natCellIndex k = n`. -/
theorem mem_natTriangularCell_iff_natCellIndex_eq {n k : ℕ} :
    k ∈ natTriangularCell n ↔ natCellIndex k = n := by
  refine ⟨fun hk ↦ ?_, fun h ↦ h ▸ mem_natTriangularCell_natCellIndex k⟩
  by_contra hne
  exact Set.disjoint_left.mp (pairwise_disjoint_natTriangularCell hne)
    (mem_natTriangularCell_natCellIndex k) hk

/-- The triangular cells `natTriangularCell n` cover all of $\mathbb{N}$. -/
theorem iUnion_natTriangularCell : ⋃ n : ℕ, natTriangularCell n = Set.univ :=
  Set.eq_univ_iff_forall.mpr fun k ↦
    Set.mem_iUnion.mpr ⟨natCellIndex k, mem_natTriangularCell_natCellIndex k⟩

/-- Common-cell orthogonality relation $R_0$ on $\mathbb{N}$, joining distinct elements of a common
triangular cell. -/
def natCellRel : Set (ℕ × ℕ) :=
  {p | p.1 ≠ p.2 ∧ natCellIndex p.1 = natCellIndex p.2}

lemma natCellRel_def :
    natCellRel = {p | p.1 ≠ p.2 ∧ natCellIndex p.1 = natCellIndex p.2} := by rfl

@[simp, grind =]
theorem mem_natCellRel_iff {p : ℕ × ℕ} :
    p ∈ natCellRel ↔ p.1 ≠ p.2 ∧ natCellIndex p.1 = natCellIndex p.2 :=
  Iff.rfl

/-- The common-cell relation `natCellRel` is an orthogonality relation on $\mathbb{N}$. -/
theorem isOrthogonalityRel_natCellRel : IsOrthogonalityRel natCellRel :=
  isOrthogonalityRel_iff.mpr ⟨fun _ h ↦ h.1 rfl, fun _ _ h ↦ ⟨h.1.symm, h.2.symm⟩⟩

/-- Each triangular cell `natTriangularCell n` is a clique of `natCellRel`. -/
theorem isRelClique_natCellRel_natTriangularCell (n : ℕ) :
    IsRelClique natCellRel (natTriangularCell n) :=
  isRelClique_iff.mpr fun _ hx _ hy hne ↦ mem_natCellRel_iff.mpr
    ⟨hne, (mem_natTriangularCell_iff_natCellIndex_eq.mp hx).trans
      (mem_natTriangularCell_iff_natCellIndex_eq.mp hy).symm⟩

/-- Image in $\beta\mathbb{N} \times \beta\mathbb{N}$ of the common-cell relation `natCellRel`
under `Prod.map pure pure`. -/
def betaNatCellRel : Set (Ultrafilter ℕ × Ultrafilter ℕ) :=
  Prod.map (pure : ℕ → Ultrafilter ℕ) pure '' natCellRel

lemma betaNatCellRel_def :
    betaNatCellRel = Prod.map (pure : ℕ → Ultrafilter ℕ) pure '' natCellRel := by rfl

/-- Membership characterization for `betaNatCellRel`. -/
theorem mem_betaNatCellRel_iff {q : Ultrafilter ℕ × Ultrafilter ℕ} :
    q ∈ betaNatCellRel ↔
      ∃ a b : ℕ, a ≠ b ∧ natCellIndex a = natCellIndex b ∧ (pure a, pure b) = q := by
  rw [betaNatCellRel_def, Set.mem_image]
  refine ⟨fun ⟨⟨a, b⟩, hab, hq⟩ ↦ ⟨a, b, hab.1, hab.2, hq⟩,
    fun ⟨a, b, hne, hidx, hq⟩ ↦ ⟨(a, b), ⟨hne, hidx⟩, hq⟩⟩

/-- The closure of `betaNatCellRel` in $\beta\mathbb{N} \times \beta\mathbb{N}$ is symmetric. -/
theorem isSymmetric_closure_betaNatCellRel :
    ∀ ⦃u v : Ultrafilter ℕ⦄,
      (u, v) ∈ closure betaNatCellRel → (v, u) ∈ closure betaNatCellRel := by
  intro u v huv
  have hswap_sub : Prod.swap '' betaNatCellRel ⊆ betaNatCellRel := by
    rintro _ ⟨q, hq, rfl⟩
    obtain ⟨a, b, hne, hidx, rfl⟩ := mem_betaNatCellRel_iff.mp hq
    exact mem_betaNatCellRel_iff.mpr ⟨b, a, hne.symm, hidx.symm, rfl⟩
  exact closure_mono hswap_sub
    (image_closure_subset_closure_image continuous_swap ⟨(u, v), huv, rfl⟩)

end TriangularCells

/-! ### 2. Partial sections, diagonal closure, and bounded transversal decomposition -/

section PartialSections

/-- A subset $S \subseteq \mathbb{N}$ is a *partial section* of the triangular cell partition if it
meets every cell `natTriangularCell n` in at most one point. -/
def IsNatPartialSection (S : Set ℕ) : Prop :=
  ∀ n : ℕ, (S ∩ natTriangularCell n).Subsingleton

lemma isNatPartialSection_def (S : Set ℕ) :
    IsNatPartialSection S = ∀ n : ℕ, (S ∩ natTriangularCell n).Subsingleton := by rfl

@[simp, grind =]
theorem isNatPartialSection_iff {S : Set ℕ} :
    IsNatPartialSection S ↔ ∀ n : ℕ, (S ∩ natTriangularCell n).Subsingleton := by rfl

/-- Cellwise subsingleton property of a partial section. -/
theorem IsNatPartialSection.subsingleton {S : Set ℕ} (hS : IsNatPartialSection S) (n : ℕ) :
    (S ∩ natTriangularCell n).Subsingleton :=
  isNatPartialSection_iff.mp hS n

/-- Extended-cardinality characterization: $S$ is a partial section iff
$(S \cap \mathrm{natTriangularCell}\ n).\mathrm{encard} \le 1$ for every $n \in \mathbb{N}$. -/
theorem isNatPartialSection_iff_encard_le_one {S : Set ℕ} :
    IsNatPartialSection S ↔ ∀ n : ℕ, (S ∩ natTriangularCell n).encard ≤ 1 :=
  forall_congr' fun _ ↦ Set.encard_le_one_iff_subsingleton.symm

/-- Cell-index injectivity characterization: $S$ is a partial section iff `natCellIndex` is
injective on $S$. -/
theorem isNatPartialSection_iff_injOn_natCellIndex {S : Set ℕ} :
    IsNatPartialSection S ↔ S.InjOn natCellIndex := by
  refine ⟨fun h a ha b hb hab ↦ ?_, fun h n a ⟨haS, haC⟩ b ⟨hbS, hbC⟩ ↦
    h haS hbS ((mem_natTriangularCell_iff_natCellIndex_eq.mp haC).trans
      (mem_natTriangularCell_iff_natCellIndex_eq.mp hbC).symm)⟩
  exact h.subsingleton (natCellIndex a) ⟨ha, mem_natTriangularCell_natCellIndex a⟩
    ⟨hb, hab ▸ mem_natTriangularCell_natCellIndex b⟩

/-- The empty set is a partial section. -/
theorem isNatPartialSection_empty : IsNatPartialSection ∅ :=
  isNatPartialSection_iff.mpr fun n ↦ by simp

/-- Every singleton subset of $\mathbb{N}$ is a partial section. -/
theorem isNatPartialSection_singleton (m : ℕ) : IsNatPartialSection {m} :=
  isNatPartialSection_iff.mpr fun _ ↦ Set.subsingleton_singleton.anti Set.inter_subset_left

/-- Every subset of a partial section is a partial section. -/
theorem IsNatPartialSection.subset {S T : Set ℕ} (hT : IsNatPartialSection T) (hST : S ⊆ T) :
    IsNatPartialSection S :=
  isNatPartialSection_iff.mpr fun n ↦ (hT.subsingleton n).anti (Set.inter_subset_inter_left _ hST)

/-- Every infinite subset $B \subseteq \mathbb{N}$ meets infinitely many triangular cells. -/
theorem infinite_cells_inter_nonempty_of_infinite {B : Set ℕ} (hB : B.Infinite) :
    {n : ℕ | (B ∩ natTriangularCell n).Nonempty}.Infinite := by
  intro hfin
  refine hB ((hfin.biUnion fun n _ ↦ finite_natTriangularCell n).subset fun b hb ↦ ?_)
  exact Set.mem_biUnion ⟨b, hb, mem_natTriangularCell_natCellIndex b⟩
    (mem_natTriangularCell_natCellIndex b)

/-- Every infinite subset $B \subseteq \mathbb{N}$ contains an infinite partial section. -/
theorem exists_infinite_isNatPartialSection_subset {B : Set ℕ} (hB : B.Infinite) :
    ∃ S ⊆ B, S.Infinite ∧ IsNatPartialSection S := by
  let I : Set ℕ := {n : ℕ | (B ∩ natTriangularCell n).Nonempty}
  have hIinf : I.Infinite := infinite_cells_inter_nonempty_of_infinite hB
  let f : I → ℕ := fun n ↦ n.2.some
  have hfB : ∀ n : I, f n ∈ B := fun n ↦ n.2.some_mem.1
  have hfidx : ∀ n : I, natCellIndex (f n) = n.1 :=
    fun n ↦ mem_natTriangularCell_iff_natCellIndex_eq.mp n.2.some_mem.2
  have hfinj : Injective f := fun m n hmn ↦
    Subtype.ext ((hfidx m).symm.trans ((congrArg natCellIndex hmn).trans (hfidx n)))
  have : Infinite I := hIinf.to_subtype
  refine ⟨Set.range f, Set.range_subset_iff.mpr hfB, Set.infinite_range_of_injective hfinj,
    isNatPartialSection_iff_injOn_natCellIndex.mpr ?_⟩
  rintro _ ⟨m, rfl⟩ _ ⟨n, rfl⟩ hmn
  exact congrArg f (Subtype.ext ((hfidx m).symm.trans (hmn.trans (hfidx n))))

/-- Diagonal closure characterization in $\beta\mathbb{N} \times \beta\mathbb{N}$: an ultrafilter
$u$ satisfies $(u, u) \in \overline{\mathrm{betaNatCellRel}}$ if and only if no member of $u$ is a
partial section. -/
theorem mem_closure_betaNatCellRel_diag_iff {u : Ultrafilter ℕ} :
    (u, u) ∈ closure betaNatCellRel ↔ ¬ ∃ S ∈ (u : Filter ℕ), IsNatPartialSection S := by
  constructor
  · rintro hcl ⟨S, hSu, hS⟩
    have hUo : IsOpen {v : Ultrafilter ℕ | S ∈ (v : Filter ℕ)} := ultrafilter_isOpen_basic S
    obtain ⟨⟨u₁, u₂⟩, ⟨⟨haS, hbS⟩, hrel⟩⟩ :=
      mem_closure_iff.mp hcl _ (hUo.prod hUo) ⟨hSu, hSu⟩
    obtain ⟨a, b, hne, hidx, heq⟩ := mem_betaNatCellRel_iff.mp hrel
    rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
    have ha : a ∈ S := Ultrafilter.mem_pure.mp haS
    have hb : b ∈ S := Ultrafilter.mem_pure.mp hbS
    exact hne (isNatPartialSection_iff_injOn_natCellIndex.mp hS ha hb hidx)
  · intro hno
    refine mem_closure_iff.mpr fun W hWo huW ↦ ?_
    obtain ⟨U₁, U₂, hU₁o, hU₂o, hu₁, hu₂, hsub⟩ := isOpen_prod_iff.mp hWo u u huW
    obtain ⟨_, ⟨B₁, rfl⟩, hB₁u, hB₁sub⟩ :=
      ultrafilterBasis_is_basis.mem_nhds_iff.mp (hU₁o.mem_nhds hu₁)
    obtain ⟨_, ⟨B₂, rfl⟩, hB₂u, hB₂sub⟩ :=
      ultrafilterBasis_is_basis.mem_nhds_iff.mp (hU₂o.mem_nhds hu₂)
    have hnot : ¬ IsNatPartialSection (B₁ ∩ B₂) :=
      fun hpart ↦ hno ⟨B₁ ∩ B₂, Filter.inter_mem hB₁u hB₂u, hpart⟩
    rw [isNatPartialSection_iff_injOn_natCellIndex, Set.InjOn] at hnot
    push Not at hnot
    obtain ⟨a, ⟨ha₁, _⟩, b, ⟨_, hb₂⟩, hidx, hne⟩ := hnot
    refine ⟨(pure a, pure b),
      hsub ⟨hB₁sub (Ultrafilter.mem_pure.mpr ha₁), hB₂sub (Ultrafilter.mem_pure.mpr hb₂)⟩,
      mem_betaNatCellRel_iff.mpr ⟨a, b, hne, hidx, rfl⟩⟩

/-- Bounded transversal decomposition: if $B \subseteq \mathbb{N}$ meets every triangular cell in
at most $k$ points, then $B$ decomposes as a union of $k$ partial sections. -/
theorem exists_biUnion_isNatPartialSection_of_encard_inter_le {B : Set ℕ} {k : ℕ}
    (hB : ∀ n : ℕ, (B ∩ natTriangularCell n).encard ≤ k) :
    ∃ S : ℕ → Set ℕ, (∀ i < k, IsNatPartialSection (S i)) ∧
      B = ⋃ i ∈ Finset.range k, S i := by
  let F : ℕ → Finset ℕ := fun n ↦
    ((finite_natTriangularCell n).subset (Set.inter_subset_right (s := B))).toFinset
  have hFcoe : ∀ n : ℕ, (F n : Set ℕ) = B ∩ natTriangularCell n :=
    fun n ↦ Set.Finite.coe_toFinset _
  have hFcard : ∀ n : ℕ, (F n).card ≤ k := fun n ↦ ENat.natCast_le_natCast.mp <| by
    rw [← Set.encard_coe_eq_coe_finsetCard, hFcoe]
    exact hB n
  let S : ℕ → Set ℕ := fun i ↦
    ⋃ (n : ℕ) (hi : i < (F n).card), {(F n).orderEmbOfFin rfl ⟨i, hi⟩}
  have hSpart : ∀ i : ℕ, IsNatPartialSection (S i) :=
    fun i ↦ isNatPartialSection_iff.mpr fun m a ha b hb ↦ by
      obtain ⟨n₁, ⟨hi₁, rfl⟩⟩ : ∃ n₁, ∃ hi₁ : i < (F n₁).card,
          a = (F n₁).orderEmbOfFin rfl ⟨i, hi₁⟩ := by simpa [S] using ha.1
      obtain ⟨n₂, ⟨hi₂, rfl⟩⟩ : ∃ n₂, ∃ hi₂ : i < (F n₂).card,
          b = (F n₂).orderEmbOfFin rfl ⟨i, hi₂⟩ := by simpa [S] using hb.1
      have hm₁ : n₁ = m := by
        have haF : (F n₁).orderEmbOfFin rfl ⟨i, hi₁⟩ ∈ (F n₁ : Set ℕ) :=
          Finset.orderEmbOfFin_mem (F n₁) rfl ⟨i, hi₁⟩
        rw [hFcoe] at haF
        exact (mem_natTriangularCell_iff_natCellIndex_eq.mp haF.2).symm.trans
          (mem_natTriangularCell_iff_natCellIndex_eq.mp ha.2)
      have hm₂ : n₂ = m := by
        have hbF : (F n₂).orderEmbOfFin rfl ⟨i, hi₂⟩ ∈ (F n₂ : Set ℕ) :=
          Finset.orderEmbOfFin_mem (F n₂) rfl ⟨i, hi₂⟩
        rw [hFcoe] at hbF
        exact (mem_natTriangularCell_iff_natCellIndex_eq.mp hbF.2).symm.trans
          (mem_natTriangularCell_iff_natCellIndex_eq.mp hb.2)
      subst hm₁; subst hm₂
      rfl
  refine ⟨S, fun i _ ↦ hSpart i, Set.Subset.antisymm (fun x hxB ↦ ?_) (fun x hxU ↦ ?_)⟩
  · have hxF : x ∈ (F (natCellIndex x) : Set ℕ) := by
      rw [hFcoe]
      exact ⟨hxB, mem_natTriangularCell_natCellIndex x⟩
    rw [← Finset.range_orderEmbOfFin (F (natCellIndex x)) rfl] at hxF
    obtain ⟨j, hjx⟩ := hxF
    refine Set.mem_biUnion (Finset.mem_range.mpr (j.2.trans_le (hFcard (natCellIndex x)))) ?_
    exact Set.mem_iUnion₂.mpr ⟨natCellIndex x, j.2, hjx.symm⟩
  · obtain ⟨i, _, hxSi⟩ := Set.mem_iUnion₂.mp hxU
    obtain ⟨n, hi, rfl⟩ : ∃ n, ∃ hi : i < (F n).card,
        x = (F n).orderEmbOfFin rfl ⟨i, hi⟩ := by simpa [S] using hxSi
    have hxF : (F n).orderEmbOfFin rfl ⟨i, hi⟩ ∈ (F n : Set ℕ) :=
      Finset.orderEmbOfFin_mem (F n) rfl ⟨i, hi⟩
    rw [hFcoe] at hxF
    exact hxF.1

/-- Any ultrafilter containing a subset $B \subseteq \mathbb{N}$ with bounded cell intersections
already contains a partial section. -/
theorem exists_isNatPartialSection_mem_of_bounded_cell_inter {u : Ultrafilter ℕ} {B : Set ℕ}
    {k : ℕ} (hBu : B ∈ (u : Filter ℕ))
    (hB : ∀ n : ℕ, (B ∩ natTriangularCell n).encard ≤ k) :
    ∃ S ∈ (u : Filter ℕ), IsNatPartialSection S := by
  obtain ⟨S, hSpart, hBeq⟩ := exists_biUnion_isNatPartialSection_of_encard_inter_le hB
  have hmem : (⋃ i ∈ (Finset.range k : Set ℕ), S i) ∈ u := by
    simpa only [Finset.mem_coe, ← hBeq, Ultrafilter.mem_coe] using hBu
  obtain ⟨i, hi, hSiu⟩ :=
    (Ultrafilter.finite_biUnion_mem_iff (Finset.finite_toSet (Finset.range k))).mp hmem
  exact ⟨S i, hSiu, hSpart i (Finset.mem_range.mp hi)⟩

end PartialSections

end Papers.arxiv_2608_13320

end
