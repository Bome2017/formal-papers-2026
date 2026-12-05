module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Spencer Daugherty, Michaela Fahnestock,
   Shawn Huxtable, Michael Larson, Nourah Al Munayes, Storey Peacock, "Counting and constructing
   Latin tableaux", arXiv:2610.29291v1, https://arxiv.org/abs/2610.29291v1. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_29291.Monotonicity
public import Papers.arxiv_2610_29291.Examples
public import PaperLib.Combinatorics.Matroid.RotaBasis
public import PaperLib.LinearAlgebra.Basis.RotaBasisConjecture

/-!
# Open Problems and Classical Conjectures

Formalization of the open conjectures and structural open-problem witnesses from Section 1
(Conjecture 1.3, alongside `YoungDiagram.WPCFreeMatroidsConjecture` from
`PaperLib.Combinatorics.Young.WidePartition` for Conjecture 1.2) and Section 6
(Conjectures 6.1--6.3 and surrounding partition witnesses) of Daugherty et al.
(`arXiv:2610.29291`), proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2610_29291.DisjointBasesMatroidRota`,
  `Papers.arxiv_2610_29291.matroid_rotaBasisConjecture_iff_disjointBases`,
  `Papers.arxiv_2610_29291.matroid_rota_implies_vectorSpace_rota`:
  Conjecture 1.3 (Rota's basis conjecture), disjoint-bases matroid equivalence, and `Module`
  implication.
- `Papers.arxiv_2610_29291.IsSingleBoxIncrement`,
  `Papers.arxiv_2610_29291.ltCount_le_of_isSingleBoxIncrement_zero`,
  `Papers.arxiv_2610_29291.BoxMonotonicityConjecture`,
  `Papers.arxiv_2610_29291.diagram655321`, `Papers.arxiv_2610_29291.diagram655331`,
  `Papers.arxiv_2610_29291.isLatin_diagram655331_of_boxMonotonicity`:
  Conjecture 6.1, top-row `i = 0` monotonicity, and `(6, 5, 5, 3, 3, 1)` conditional witness.
- `Papers.arxiv_2610_29291.SingleColAddConjecture`,
  `Papers.arxiv_2610_29291.singleColAddConjecture_iff_wide`:
  Conjecture 6.2 and equivalence with its wide restriction.
- `Papers.arxiv_2610_29291.diagram65433`, `Papers.arxiv_2610_29291.tableau65433`,
  `Papers.arxiv_2610_29291.isLatin_diagram65433`,
  `Papers.arxiv_2610_29291.isWide_diagram65433`,
  `Papers.arxiv_2610_29291.not_isWide_55433`,
  `Papers.arxiv_2610_29291.not_isWide_64433`,
  `Papers.arxiv_2610_29291.not_isWide_65333`,
  `Papers.arxiv_2610_29291.tableau_diagram65433_top_row_split`:
  properties, non-wide predecessors, and forced top-row split of `(6, 5, 4, 3, 3)`.
- `Papers.arxiv_2610_29291.nearStaircase33`,
  `Papers.arxiv_2610_29291.NearStaircase33CountConjecture`,
  `Papers.arxiv_2610_29291.nearStaircase33_five`,
  `Papers.arxiv_2610_29291.nearStaircase33_six`,
  `Papers.arxiv_2610_29291.isWide_test_shapes_section6`:
  near-staircase Conjecture 6.3, base identifications, and wideness of the six final test shapes.

## Source correspondence

Corresponds to Sections 1 and 6 of Daugherty et al. (`arXiv:2610.29291`).
-/

public section

namespace Papers.arxiv_2610_29291

open scoped BigOperators Finset
open YoungDiagram (IsWide IsLatin LatinTableau ltCount isLatin_iff_ltCount_pos)

/-! ### Rota's Basis Conjecture (`conj:rota`, `final.tex:180-182`) -/

section RotaConjecture

open Function

universe u

/-- Disjoint-bases matroid formulation of Rota's basis conjecture in universe `u`: given `n`
pairwise disjoint bases `B 0, ..., B (n - 1)` of a rank-`n` matroid `M`, there exist `n` pairwise
disjoint bases `A 0, ..., A (n - 1)` of `M` such that each `A j` meets each `B i` in a unique
element. -/
def DisjointBasesMatroidRota : Prop :=
  ∀ (α : Type u) (M : Matroid α) (n : ℕ),
    M.eRank = (n : ℕ∞) →
    ∀ B : Fin n → Set α, Pairwise (Disjoint on B) → (∀ i, M.IsBase (B i)) →
      ∃ A : Fin n → Set α, Pairwise (Disjoint on A) ∧ (∀ j, M.IsBase (A j)) ∧
        ∀ j i, ∃! x, x ∈ A j ∩ B i

/-- Logical characterization of `DisjointBasesMatroidRota`. -/
@[simp]
theorem disjointBasesMatroidRota_iff :
    DisjointBasesMatroidRota.{u} ↔
      ∀ (α : Type u) (M : Matroid α) (n : ℕ),
        M.eRank = (n : ℕ∞) →
        ∀ B : Fin n → Set α, Pairwise (Disjoint on B) → (∀ i, M.IsBase (B i)) →
          ∃ A : Fin n → Set α, Pairwise (Disjoint on A) ∧ (∀ j, M.IsBase (A j)) ∧
            ∀ j i, ∃! x, x ∈ A j ∩ B i :=
  Iff.rfl

/-- Explicit propositional definition of `DisjointBasesMatroidRota`. -/
theorem disjointBasesMatroidRota_def :
    DisjointBasesMatroidRota.{u} =
      (∀ (α : Type u) (M : Matroid α) (n : ℕ),
        M.eRank = (n : ℕ∞) →
        ∀ B : Fin n → Set α, Pairwise (Disjoint on B) → (∀ i, M.IsBase (B i)) →
          ∃ A : Fin n → Set α, Pairwise (Disjoint on A) ∧ (∀ j, M.IsBase (A j)) ∧
            ∀ j i, ∃! x, x ∈ A j ∩ B i) :=
  propext disjointBasesMatroidRota_iff

/-- Equivalence between `Matroid.RotaBasisConjecture.{u}` (arbitrary basis tuples via coloured
transversal bases) and `DisjointBasesMatroidRota.{u}` (pairwise disjoint basis tuples via pairwise
disjoint transversal basis subsets). -/
theorem matroid_rotaBasisConjecture_iff_disjointBases :
    Matroid.RotaBasisConjecture.{u} ↔ DisjointBasesMatroidRota.{u} := by
  rw [Matroid.rotaBasisConjecture_iff, disjointBasesMatroidRota_iff]
  constructor
  · intro h α M n hr B hdisj hB
    obtain ⟨T, hTdisj, htb⟩ := (Matroid.rotaBasisConjectureFor_iff M n).mp (h α M n) hr B hB
    have hrf : M.RankFinite := (M.eRank_ne_top_iff).mp (by rw [hr]; exact ENat.natCast_ne_top n)
    have hrank : M.rank = n := by
      have hcast := Matroid.cast_rank_eq M
      rw [hr] at hcast
      exact Nat.cast_injective hcast
    have hcard : Fintype.card (Fin n) = M.rank := by rw [Fintype.card_fin, hrank]
    let A : Fin n → Set α := fun j ↦ Prod.fst '' T j
    refine ⟨A, fun j₁ j₂ hne ↦ Set.disjoint_left.mpr ?_, fun j ↦ (htb j).2, fun j i ↦ ?_⟩
    · rintro x ⟨p₁, hp₁, rfl⟩ ⟨p₂, hp₂, heq⟩
      have hc₁ : p₁.1 ∈ B p₁.2 := (htb j₁).1.subset_colouredUniv hp₁
      have hc₂ : p₁.1 ∈ B p₂.2 := heq ▸ (htb j₂).1.subset_colouredUniv hp₂
      have hceq : p₁.2 = p₂.2 := by
        by_contra hne'
        exact Set.disjoint_left.mp (hdisj hne') hc₁ hc₂
      exact Set.disjoint_left.mp (hTdisj hne) hp₁ ((Prod.ext heq.symm hceq) ▸ hp₂)
    · have himem : i ∈ Prod.snd '' T j := by
        rw [(htb j).snd_image_eq_univ hcard]
        exact Set.mem_univ i
      rcases himem with ⟨p, hpT, rfl⟩
      refine ⟨p.1, ⟨⟨p, hpT, rfl⟩, (htb j).1.subset_colouredUniv hpT⟩, fun y ⟨hyA, hyB⟩ ↦ ?_⟩
      rcases hyA with ⟨q, hqT, rfl⟩
      have hqB : q.1 ∈ B q.2 := (htb j).1.subset_colouredUniv hqT
      have hq2 : q.2 = p.2 := by
        by_contra hne'
        exact Set.disjoint_left.mp (hdisj hne') hqB hyB
      exact congrArg Prod.fst ((htb j).1.injOn_snd hqT hpT hq2)
  · intro h α M n
    rw [Matroid.rotaBasisConjectureFor_iff]
    intro hr B hB
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · exact Matroid.hasDisjointTransversalBases_zero M B
    · have hsub : ∀ c, B c ⊆ M.E := fun c ↦ (hB c).subset_ground
      have hbase : ∃ c, M.IsBase (B c) := ⟨⟨0, hn⟩, hB ⟨0, hn⟩⟩
      let M' := M.colouredMatroid B
      have hrf : M.RankFinite := (M.eRank_ne_top_iff).mp (by rw [hr]; exact ENat.natCast_ne_top n)
      have hrf' : M'.RankFinite := inferInstance
      have hrank' : M'.eRank = (n : ℕ∞) := by
        rw [← Matroid.cast_rank_eq M', Matroid.colouredMatroid_rank_eq hsub hbase,
          Matroid.cast_rank_eq M, hr]
      have hBslice : ∀ i, M'.IsBase (Matroid.colouredSlice B i) := by
        intro i
        rw [Matroid.colouredMatroid_isBase_iff hsub hbase]
        refine ⟨?_, ?_, ?_⟩
        · have himg : Prod.fst '' Matroid.colouredSlice B i = B i := by
            ext x; simp [Matroid.colouredSlice_def]
          exact himg ▸ hB i
        · intro _ hp _ hq heq
          exact Prod.ext heq ((Matroid.mem_colouredSlice_iff.mp hp).2.trans
            (Matroid.mem_colouredSlice_iff.mp hq).2.symm)
        · intro p hp
          rw [Matroid.mem_colouredSlice_iff] at hp
          rw [Matroid.mem_colouredUniv_iff, hp.2]
          exact hp.1
      obtain ⟨A, hAdisj, hAbase, hAuniq⟩ :=
        h (α × Fin n) M' n hrank' (Matroid.colouredSlice B)
          (Matroid.pairwise_disjoint_colouredSlice B) hBslice
      refine ⟨A, hAdisj, fun j ↦ ?_⟩
      obtain ⟨hAb, hAfst, hAU⟩ := (Matroid.colouredMatroid_isBase_iff hsub hbase).mp (hAbase j)
      have hAsnd : (A j).InjOn Prod.snd := by
        intro p₁ hp₁ p₂ hp₂ hsnd
        have hp₁_s : p₁ ∈ Matroid.colouredSlice B p₁.2 :=
          Matroid.mem_colouredSlice_iff.mpr ⟨hAU hp₁, rfl⟩
        have hp₂_s : p₂ ∈ Matroid.colouredSlice B p₁.2 :=
          Matroid.mem_colouredSlice_iff.mpr ⟨hsnd ▸ hAU hp₂, hsnd.symm⟩
        exact (hAuniq j p₁.2).unique ⟨hp₁, hp₁_s⟩ ⟨hp₂, hp₂_s⟩
      exact ⟨⟨hAU, hAfst, hAsnd, hAb.indep⟩, hAb⟩

/-- Bridging the matroid form of Rota's basis conjecture to both the permutation-tuple formulation
`Module.RotaBasisConjecture F` and the `Module.HasDisjointTransversalBases` formulation for every
field `F` in universe `u`. -/
theorem matroid_rota_implies_vectorSpace_rota (h : Matroid.RotaBasisConjecture.{u})
    (F : Type u) [Field F] :
    Module.RotaBasisConjecture F ∧
      ∀ (n : ℕ) (B : Fin n → Module.Basis (Fin n) F (Fin n → F)),
        Module.HasDisjointTransversalBases B n := by
  have hm := h.module_rotaBasisConjecture F
  refine ⟨hm, fun n B ↦ ?_⟩
  simpa [Fintype.card_fin] using (Module.hasDisjointTransversalBases_card_iff B).mpr (hm n B)

end RotaConjecture

/-! ### Single-Box Addition Conjecture (`conj:box`, `final.tex:717-721`) -/

/-- `lam` is obtained from `μ` by adding a single box to row `i`, where `i` is not the bottom row
of `lam` (in 0-indexed rows, `i + 1 < lam.colLen 0`). -/
def IsSingleBoxIncrement (lam μ : YoungDiagram) (i : ℕ) : Prop :=
  i + 1 < lam.colLen 0 ∧ lam.rowLen i = μ.rowLen i + 1 ∧ ∀ j, j ≠ i → lam.rowLen j = μ.rowLen j

/-- Logical characterization of `IsSingleBoxIncrement`. -/
@[simp]
theorem isSingleBoxIncrement_iff {lam μ : YoungDiagram} {i : ℕ} :
    IsSingleBoxIncrement lam μ i ↔
      i + 1 < lam.colLen 0 ∧ lam.rowLen i = μ.rowLen i + 1 ∧
        ∀ j, j ≠ i → lam.rowLen j = μ.rowLen j :=
  Iff.rfl

/-- Explicit propositional definition of `IsSingleBoxIncrement`. -/
theorem isSingleBoxIncrement_def (lam μ : YoungDiagram) (i : ℕ) :
    IsSingleBoxIncrement lam μ i =
      (i + 1 < lam.colLen 0 ∧ lam.rowLen i = μ.rowLen i + 1 ∧
        ∀ j, j ≠ i → lam.rowLen j = μ.rowLen j) :=
  propext isSingleBoxIncrement_iff

/-- Under `IsSingleBoxIncrement lam μ i`, `μ` and `lam` have the same number of parts. -/
theorem IsSingleBoxIncrement.colLen_zero_eq {lam μ : YoungDiagram} {i : ℕ}
    (h : IsSingleBoxIncrement lam μ i) : μ.colLen 0 = lam.colLen 0 := by
  refine eq_of_forall_lt_iff fun k ↦ ?_
  rw [← YoungDiagram.mem_iff_lt_colLen, YoungDiagram.mem_iff_lt_rowLen,
    ← YoungDiagram.mem_iff_lt_colLen, YoungDiagram.mem_iff_lt_rowLen]
  by_cases hki : k = i
  · subst hki
    have hpos_lam : 0 < lam.rowLen k := YoungDiagram.mem_iff_lt_rowLen.mp
      (YoungDiagram.mem_iff_lt_colLen.mpr (Nat.lt_of_succ_lt h.1))
    have hpos_mu : 0 < μ.rowLen k := by
      have hnext : 0 < lam.rowLen (k + 1) :=
        YoungDiagram.mem_iff_lt_rowLen.mp (YoungDiagram.mem_iff_lt_colLen.mpr h.1)
      have := h.2.2 (k + 1) (Nat.succ_ne_self k)
      have := μ.rowLen_anti k (k + 1) (Nat.le_succ k); omega
    exact ⟨fun _ ↦ hpos_lam, fun _ ↦ hpos_mu⟩
  · rw [h.2.2 k hki]

/-- Unconditional top-row specialization (`i = 0`) of single-box monotonicity: adding one box to
row `0` of a partition with at least two rows weakly increases `ltCount`. -/
theorem ltCount_le_of_isSingleBoxIncrement_zero {lam μ : YoungDiagram}
    (h : IsSingleBoxIncrement lam μ 0) :
    ltCount μ ≤ ltCount lam := by
  have hlam_eq : lam = addBoxFirstRow μ := YoungDiagram.rowLen_injective (funext fun j ↦ by
    rw [rowLen_addBoxFirstRow]; split_ifs with hj
    · subst hj; exact h.2.1
    · exact h.2.2 j hj)
  exact hlam_eq ▸ ltCount_le_addBoxFirstRow μ

/-- Single-box addition conjecture on wide partitions: adding one box to any non-bottom row of a
wide partition while remaining wide weakly increases the number of Latin tableaux. -/
def BoxMonotonicityConjecture : Prop :=
  ∀ (lam μ : YoungDiagram) (i : ℕ),
    IsWide lam → IsWide μ → IsSingleBoxIncrement lam μ i → ltCount μ ≤ ltCount lam

/-- Logical characterization of `BoxMonotonicityConjecture`. -/
@[simp]
theorem boxMonotonicityConjecture_iff :
    BoxMonotonicityConjecture ↔
      ∀ (lam μ : YoungDiagram) (i : ℕ),
        IsWide lam → IsWide μ → IsSingleBoxIncrement lam μ i → ltCount μ ≤ ltCount lam :=
  Iff.rfl

/-- Explicit propositional definition of `BoxMonotonicityConjecture`. -/
theorem boxMonotonicityConjecture_def :
    BoxMonotonicityConjecture =
      (∀ (lam μ : YoungDiagram) (i : ℕ),
        IsWide lam → IsWide μ → IsSingleBoxIncrement lam μ i → ltCount μ ≤ ltCount lam) :=
  propext boxMonotonicityConjecture_iff

/-- The Young diagram `(6, 5, 5, 3, 2, 1)` of size `22`. -/
@[expose] def diagram655321 : YoungDiagram :=
  YoungDiagram.ofRowLens [6, 5, 5, 3, 2, 1] (by decide)

/-- Unfolded definition of `diagram655321`. -/
theorem diagram655321_def :
    diagram655321 = YoungDiagram.ofRowLens [6, 5, 5, 3, 2, 1] (by decide) :=
  rfl

/-- The Young diagram `(6, 5, 5, 3, 3, 1)` of size `23`. -/
@[expose] def diagram655331 : YoungDiagram :=
  YoungDiagram.ofRowLens [6, 5, 5, 3, 3, 1] (by decide)

/-- Unfolded definition of `diagram655331`. -/
theorem diagram655331_def :
    diagram655331 = YoungDiagram.ofRowLens [6, 5, 5, 3, 3, 1] (by decide) :=
  rfl

/-- `(6, 5, 5, 3, 2, 1)` is Latin (proved unconditionally via the repeated-part gap criterion with
`r = 1`, `p = 5`, and `m = 4`). -/
theorem isLatin_diagram655321 : IsLatin diagram655321 := by
  have hmiss : ∀ m, m ≠ 0 → m ∉ ([6, 5, 5, 3, 2, 1] : List ℕ) →
      ∀ j, diagram655321.rowLen j ≠ m := by
    intro m hm0 hm j
    rcases Nat.lt_or_ge j 6 with hj | hj
    · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hm
      interval_cases j <;> simp [diagram655321_def, rowLen_ofRowLens_eq_getD] <;> omega
    · rw [diagram655321_def, rowLen_ofRowLens_eq_getD,
        List.getD_eq_default _ _ (by simpa using hj)]
      exact hm0.symm
  refine isLatin_of_repeated_part_exists_gap (r := 1) (p := 5) (m := 4) ?_
    (by simp [diagram655321_def, rowLen_ofRowLens_eq_getD])
    (by simp [diagram655321_def, rowLen_ofRowLens_eq_getD])
    ?_ (by decide) (by decide) (hmiss 4 (by decide) (by decide))
    (hmiss (4 + 5) (by decide) (by decide))
  · rw [← YoungDiagram.mem_iff_lt_colLen, YoungDiagram.mem_iff_lt_rowLen, diagram655321_def,
      rowLen_ofRowLens_eq_getD]
    decide
  · intro i₁ i₂ h12 hi₂ hne
    have hlt := YoungDiagram.mem_iff_lt_rowLen.mp hi₂
    have hi₂_lt : i₂ < 6 := Nat.lt_of_not_le fun hge ↦ by
      rw [diagram655321_def, rowLen_ofRowLens_eq_getD, List.getD_eq_default _ _ hge] at hlt
      omega
    have hi₁_lt : i₁ < 6 := by omega
    interval_cases i₁ <;> interval_cases i₂ <;>
      simp_all [diagram655321_def, rowLen_ofRowLens_eq_getD]

/-- `(6, 5, 5, 3, 2, 1)` is wide. -/
theorem isWide_diagram655321 : IsWide diagram655321 :=
  isLatin_diagram655321.isWide

/-- `(6, 5, 5, 3, 3, 1)` is wide. -/
theorem isWide_diagram655331 : IsWide diagram655331 :=
  (isWide_ofRowLens_iff_listIsWideBool [6, 5, 5, 3, 3, 1] (by decide)).mpr (by decide)

/-- `(6, 5, 5, 3, 3, 1)` is obtained from `(6, 5, 5, 3, 2, 1)` by adding one box to row `4`
(0-indexed). -/
theorem isSingleBoxIncrement_655331_655321 :
    IsSingleBoxIncrement diagram655331 diagram655321 4 := by
  refine ⟨?_, by simp [diagram655331_def, diagram655321_def, rowLen_ofRowLens_eq_getD],
    fun j hj ↦ ?_⟩
  · rw [← YoungDiagram.mem_iff_lt_colLen, YoungDiagram.mem_iff_lt_rowLen, diagram655331_def,
      rowLen_ofRowLens_eq_getD]
    decide
  · rcases Nat.lt_or_ge j 6 with hj6 | hj6
    · interval_cases j <;>
        simp_all [diagram655331_def, diagram655321_def, rowLen_ofRowLens_eq_getD]
    · rw [diagram655331_def, diagram655321_def, rowLen_ofRowLens_eq_getD,
        rowLen_ofRowLens_eq_getD, List.getD_eq_default _ _ (by simpa using hj6),
        List.getD_eq_default _ _ (by simpa using hj6)]

/-- Conditional Latinness of `(6, 5, 5, 3, 3, 1)` assuming `BoxMonotonicityConjecture`. -/
theorem isLatin_diagram655331_of_boxMonotonicity (h : BoxMonotonicityConjecture) :
    IsLatin diagram655331 := by
  rw [isLatin_iff_ltCount_pos]
  exact (isLatin_iff_ltCount_pos.mp isLatin_diagram655321).trans_le
    (h diagram655331 diagram655321 4 isWide_diagram655331 isWide_diagram655321
      isSingleBoxIncrement_655331_655321)

/-! ### Single-Column Addition Conjecture (`final.tex:723-725`) -/

/-- Adding a single column `(1)^k` with `μ.colLen 0 ≤ k ≤ μ.colLen 0 + 1` weakly increases
`ltCount`. -/
def SingleColAddConjecture : Prop :=
  ∀ (μ : YoungDiagram) (k : ℕ),
    μ.colLen 0 ≤ k → k ≤ μ.colLen 0 + 1 → ltCount μ ≤ ltCount (partAdd (singleCol k) μ)

/-- Logical characterization of `SingleColAddConjecture`. -/
@[simp]
theorem singleColAddConjecture_iff :
    SingleColAddConjecture ↔
      ∀ (μ : YoungDiagram) (k : ℕ),
        μ.colLen 0 ≤ k → k ≤ μ.colLen 0 + 1 → ltCount μ ≤ ltCount (partAdd (singleCol k) μ) :=
  Iff.rfl

/-- Explicit propositional definition of `SingleColAddConjecture`. -/
theorem singleColAddConjecture_def :
    SingleColAddConjecture =
      (∀ (μ : YoungDiagram) (k : ℕ),
        μ.colLen 0 ≤ k → k ≤ μ.colLen 0 + 1 → ltCount μ ≤ ltCount (partAdd (singleCol k) μ)) :=
  propext singleColAddConjecture_iff

/-- By Reiner's theorem (`IsLatin.isWide`), restricting `SingleColAddConjecture` to wide diagrams
`IsWide μ` is equivalent to the unrestricted statement (since non-wide diagrams satisfy
`ltCount μ = 0`). -/
theorem singleColAddConjecture_iff_wide :
    SingleColAddConjecture ↔
      ∀ (μ : YoungDiagram) (k : ℕ),
        IsWide μ → μ.colLen 0 ≤ k → k ≤ μ.colLen 0 + 1 →
          ltCount μ ≤ ltCount (partAdd (singleCol k) μ) := by
  refine ⟨fun h μ k _ hk1 hk2 ↦ h μ k hk1 hk2, fun h μ k hk1 hk2 ↦ ?_⟩
  by_cases hw : IsWide μ
  · exact h μ k hw hk1 hk2
  · have hnot : ¬ ltCount μ > 0 := fun hp ↦ hw (isLatin_iff_ltCount_pos.mpr hp).isWide
    rw [show ltCount μ = 0 by omega]; exact Nat.zero_le _

/-! ### The Partition `(6, 5, 4, 3, 3)` (`final.tex:727-738`) -/

/-- The Young diagram `(6, 5, 4, 3, 3)` of size `21`. -/
@[expose] def diagram65433 : YoungDiagram :=
  YoungDiagram.ofRowLens [6, 5, 4, 3, 3] (by decide)

/-- Unfolded definition of `diagram65433`. -/
theorem diagram65433_def :
    diagram65433 = YoungDiagram.ofRowLens [6, 5, 4, 3, 3] (by decide) :=
  rfl

/-- Row lengths of `diagram65433`. -/
@[simp]
theorem rowLen_diagram65433 (i : ℕ) :
    diagram65433.rowLen i = ([6, 5, 4, 3, 3] : List ℕ).getD i 0 :=
  rowLen_ofRowLens_eq_getD [6, 5, 4, 3, 3] (by decide) i

/-- Number of parts of `diagram65433`. -/
@[simp]
theorem colLen_zero_diagram65433 : diagram65433.colLen 0 = 5 := by
  refine eq_of_forall_lt_iff fun i ↦ ?_
  rw [← YoungDiagram.mem_iff_lt_colLen, YoungDiagram.mem_iff_lt_rowLen, rowLen_diagram65433]
  rcases Nat.lt_or_ge i 5 with hi | hi
  · interval_cases i <;> decide
  · rw [List.getD_eq_default _ _ (by simpa using hi)]; omega

/-- Number of boxes in `diagram65433` is `21`. -/
@[simp]
theorem card_diagram65433 : diagram65433.card = 21 := by
  rw [YoungDiagram.card_eq_sum_range_rowLen diagram65433 colLen_zero_diagram65433.le]
  simp [Finset.sum_range_succ, rowLen_diagram65433]

private def val65433 : ℕ → ℕ → ℕ
  | 0, 0 => 6 | 0, 1 => 5 | 0, 2 => 4 | 0, 3 => 3 | 0, 4 => 2 | 0, 5 => 1
  | 1, 0 => 4 | 1, 1 => 1 | 1, 2 => 5 | 1, 3 => 2 | 1, 4 => 3
  | 2, 0 => 2 | 2, 1 => 4 | 2, 2 => 3 | 2, 3 => 1
  | 3, 0 => 1 | 3, 1 => 3 | 3, 2 => 2
  | 4, 0 => 3 | 4, 1 => 2 | 4, 2 => 1
  | _, _ => 0

private theorem diagram65433_lt5 {i j : ℕ} (h : (i, j) ∈ diagram65433) : i < 5 := by
  simpa [colLen_zero_diagram65433] using YoungDiagram.lt_colLen_zero_of_mem h

private theorem diagram65433_lt6 {i j : ℕ} (h : (i, j) ∈ diagram65433) : j < 6 :=
  (YoungDiagram.mem_iff_lt_rowLen.mp h).trans_le
    ((diagram65433.rowLen_anti 0 i i.zero_le).trans_eq (by simp))

/-- Explicit Latin tableau of shape `(6, 5, 4, 3, 3)` with rows `[6, 5, 4, 3, 2, 1]`,
`[4, 1, 5, 2, 3]`, `[2, 4, 3, 1]`, `[1, 3, 2]`, and `[3, 2, 1]`. -/
def tableau65433 : LatinTableau diagram65433 :=
  LatinTableau.mkOfRowIcc val65433
    (fun i j hij ↦ by
      rw [YoungDiagram.mem_iff_lt_rowLen, rowLen_diagram65433] at hij
      by_cases hi : i < 5
      · by_cases hj : j < 6
        · exact (by decide : ∀ (a : Fin 5) (b : Fin 6),
            ([6, 5, 4, 3, 3] : List ℕ).getD a.val 0 ≤ b.val → val65433 a.val b.val = 0)
            ⟨i, hi⟩ ⟨j, hj⟩ (Nat.le_of_not_lt hij)
        · rcases i with _ | _ | _ | _ | _ | i <;> (try rfl) <;>
            (rcases j with _ | _ | _ | _ | _ | _ | j <;> first | rfl | omega)
      · rcases i with _ | _ | _ | _ | _ | i <;> first | rfl | omega)
    (fun i j hij ↦ by
      have hm := YoungDiagram.mem_iff_lt_rowLen.mp hij
      rw [rowLen_diagram65433] at hm ⊢
      exact Finset.mem_Icc.mpr ((by decide : ∀ (a : Fin 5) (b : Fin 6),
        b.val < ([6, 5, 4, 3, 3] : List ℕ).getD a.val 0 →
          1 ≤ val65433 a.val b.val ∧
            val65433 a.val b.val ≤ ([6, 5, 4, 3, 3] : List ℕ).getD a.val 0)
        ⟨i, diagram65433_lt5 hij⟩ ⟨j, diagram65433_lt6 hij⟩ hm))
    (fun i j₁ hj₁ j₂ hj₂ heq ↦ by
      have hj₁' : (i, j₁) ∈ diagram65433 := hj₁
      have hj₂' : (i, j₂) ∈ diagram65433 := hj₂
      have hm₁ := YoungDiagram.mem_iff_lt_rowLen.mp hj₁'
      have hm₂ := YoungDiagram.mem_iff_lt_rowLen.mp hj₂'
      rw [rowLen_diagram65433] at hm₁ hm₂
      exact congrArg Fin.val ((by decide : ∀ (a : Fin 5) (b c : Fin 6),
        b.val < ([6, 5, 4, 3, 3] : List ℕ).getD a.val 0 →
        c.val < ([6, 5, 4, 3, 3] : List ℕ).getD a.val 0 →
        val65433 a.val b.val = val65433 a.val c.val → b = c)
        ⟨i, diagram65433_lt5 hj₁'⟩ ⟨j₁, diagram65433_lt6 hj₁'⟩ ⟨j₂, diagram65433_lt6 hj₂'⟩
        hm₁ hm₂ heq))
    (fun j i₁ hi₁ i₂ hi₂ heq ↦ by
      have hi₁' : (i₁, j) ∈ diagram65433 := hi₁
      have hi₂' : (i₂, j) ∈ diagram65433 := hi₂
      have hm₁ := YoungDiagram.mem_iff_lt_rowLen.mp hi₁'
      have hm₂ := YoungDiagram.mem_iff_lt_rowLen.mp hi₂'
      rw [rowLen_diagram65433] at hm₁ hm₂
      exact congrArg Fin.val ((by decide : ∀ (b : Fin 6) (a c : Fin 5),
        b.val < ([6, 5, 4, 3, 3] : List ℕ).getD a.val 0 →
        b.val < ([6, 5, 4, 3, 3] : List ℕ).getD c.val 0 →
        val65433 a.val b.val = val65433 c.val b.val → a = c)
        ⟨j, diagram65433_lt6 hi₁'⟩ ⟨i₁, diagram65433_lt5 hi₁'⟩ ⟨i₂, diagram65433_lt5 hi₂'⟩
        hm₁ hm₂ heq))

/-- `(6, 5, 4, 3, 3)` is Latin. -/
theorem isLatin_diagram65433 : IsLatin diagram65433 :=
  YoungDiagram.isLatin_iff.mpr ⟨tableau65433⟩

/-- `(6, 5, 4, 3, 3)` is wide. -/
theorem isWide_diagram65433 : IsWide diagram65433 :=
  isLatin_diagram65433.isWide

/-- `(5, 5, 4, 3, 3)` is not wide. -/
theorem not_isWide_55433 : ¬ IsWide (YoungDiagram.ofRowLens [5, 5, 4, 3, 3] (by decide)) := by
  rw [isWide_ofRowLens_iff_listIsWideBool]; decide

/-- `(6, 4, 4, 3, 3)` is not wide. -/
theorem not_isWide_64433 : ¬ IsWide (YoungDiagram.ofRowLens [6, 4, 4, 3, 3] (by decide)) := by
  rw [isWide_ofRowLens_iff_listIsWideBool]; decide

/-- `(6, 5, 3, 3, 3)` is not wide. -/
theorem not_isWide_65333 : ¬ IsWide (YoungDiagram.ofRowLens [6, 5, 3, 3, 3] (by decide)) := by
  rw [isWide_ofRowLens_iff_listIsWideBool]; decide

private theorem eq_triple_of_subset_card_three {a b c : ℕ} {S : Finset ℕ}
    (hsub : ({a, b, c} : Finset ℕ) ⊆ S) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hcard : S.card = 3) : ({a, b, c} : Finset ℕ) = S := by
  refine Finset.eq_of_subset_of_card_le hsub ?_
  rw [Finset.card_insert_of_notMem (by simp [hab, hac]),
    Finset.card_insert_of_notMem (by simp [hbc]), Finset.card_singleton, hcard]

/-- Every Latin tableau `T` of shape `(6, 5, 4, 3, 3)` places `{4, 5, 6}` in the first three cells
`(0, 0), (0, 1), (0, 2)` of the top row and `{1, 2, 3}` in the last three cells
`(0, 3), (0, 4), (0, 5)` of the top row. -/
theorem tableau_diagram65433_top_row_split (T : LatinTableau diagram65433) :
    ({T.val 0 0, T.val 0 1, T.val 0 2} : Finset ℕ) = {4, 5, 6} ∧
      ({T.val 0 3, T.val 0 4, T.val 0 5} : Finset ℕ) = {1, 2, 3} := by
  let fib : ℕ → Finset (ℕ × ℕ) := fun v ↦
    (Finset.Icc 1 4 ×ˢ Finset.range 5).filter fun p ↦ p ∈ diagram65433 ∧ T.val p.1 p.2 = v
  let fibL : ℕ → Finset (ℕ × ℕ) := fun v ↦ (fib v).filter fun p ↦ p.2 < 3
  let fibR : ℕ → Finset (ℕ × ℕ) := fun v ↦ (fib v).filter fun p ↦ 3 ≤ p.2
  have hfib_card : ∀ v ∈ ({1, 2, 3} : Finset ℕ), (fib v).card = 4 := fun v hv ↦ by
    rw [show (4 : ℕ) = (Finset.Icc 1 4).card by decide]
    refine Finset.card_bij (fun p _ ↦ p.1)
      (fun p hp ↦ (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1)
      (fun p₁ hp₁ p₂ hp₂ hfst ↦ by
        obtain ⟨_, hm₁, hv₁⟩ := Finset.mem_filter.mp hp₁
        obtain ⟨_, hm₂, hv₂⟩ := Finset.mem_filter.mp hp₂
        exact Prod.ext hfst
          (T.row_injOn p₁.1 hm₁ (hfst ▸ hm₂) (hv₁.trans (hfst ▸ hv₂).symm)))
      (fun i hi ↦ by
        have ⟨hi1, hi4⟩ := Finset.mem_Icc.mp hi
        have h35 : 3 ≤ diagram65433.rowLen i ∧ diagram65433.rowLen i ≤ 5 := by
          rw [rowLen_diagram65433]; interval_cases i <;> decide
        have hv_Icc : v ∈ Finset.Icc 1 (diagram65433.rowLen i) := by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hv
          simp only [Finset.mem_Icc]; omega
        rw [← T.row_image_eq_Icc i] at hv_Icc
        obtain ⟨j, hj_rng, hj_val⟩ := Finset.mem_image.mp hv_Icc
        have hj_lt : j < diagram65433.rowLen i := Finset.mem_range.mp hj_rng
        exact ⟨(i, j), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
          ⟨hi, Finset.mem_range.mpr (hj_lt.trans_le h35.2)⟩,
          YoungDiagram.mem_iff_lt_rowLen.mpr hj_lt, hj_val⟩, rfl⟩)
  have hfib_split : ∀ v, (fib v).card = (fibL v).card + (fibR v).card := fun v ↦ by
    rw [← Finset.card_filter_add_card_filter_not (s := fib v) (p := fun p ↦ p.2 < 3)]
    congr 2; ext p; simp [fibR]
  have hfibL_inj : ∀ v, Set.InjOn Prod.snd (fibL v : Set (ℕ × ℕ)) := by
    intro v p₁ hp₁ p₂ hp₂ hsnd
    obtain ⟨_, hm₁, hv₁⟩ := Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_coe.mp hp₁)).1
    obtain ⟨_, hm₂, hv₂⟩ := Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_coe.mp hp₂)).1
    exact Prod.ext (T.col_injOn p₁.2 hm₁ (hsnd ▸ hm₂) (hv₁.trans (hsnd ▸ hv₂).symm)) hsnd
  have hfibL_sub : ∀ v, (fibL v).image Prod.snd ⊆ Finset.range 3 := fun v j hj ↦ by
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hj
    exact Finset.mem_range.mpr (Finset.mem_filter.mp hp).2
  have hfibL_le : ∀ v, (fibL v).card ≤ 3 := fun v ↦
    ((Finset.card_image_of_injOn (hfibL_inj v)).symm.trans_le
      (Finset.card_le_card (hfibL_sub v))).trans_eq (Finset.card_range 3)
  have hfibR_sub : fibR 1 ∪ fibR 2 ∪ fibR 3 ⊆ ({(1, 3), (1, 4), (2, 3)} : Finset (ℕ × ℕ)) := by
    intro ⟨a, b⟩ hab
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc,
      Finset.mem_range, fibR, fib] at hab
    have hm : (a, b) ∈ diagram65433 ∧ 1 ≤ a ∧ a ≤ 4 ∧ 3 ≤ b ∧ b < 5 := by
      rcases hab with (⟨⟨⟨⟨⟨ha1, ha4⟩, hb5⟩, hm, _⟩, hb3⟩⟩ |
        ⟨⟨⟨⟨⟨ha1, ha4⟩, hb5⟩, hm, _⟩, hb3⟩⟩) |
        ⟨⟨⟨⟨⟨ha1, ha4⟩, hb5⟩, hm, _⟩, hb3⟩⟩ <;> exact ⟨hm, ha1, ha4, hb3, hb5⟩
    rw [YoungDiagram.mem_iff_lt_rowLen, rowLen_diagram65433] at hm
    rcases hm with ⟨hm, ha1, ha4, hb3, hb5⟩
    interval_cases a <;> interval_cases b <;> simp_all
  have hfibR_disj : ∀ a b, a ≠ b → Disjoint (fibR a) (fibR b) := fun a b hab ↦
    Finset.disjoint_left.mpr fun p h1 h2 ↦ by
      simp only [Finset.mem_filter, fibR, fib] at h1 h2
      exact hab (h1.1.2.2.symm.trans h2.1.2.2)
  have hfibR_sum : (fibR 1).card + (fibR 2).card + (fibR 3).card ≤ 3 := by
    rw [← Finset.card_union_of_disjoint (hfibR_disj 1 2 (by decide)),
      ← Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr
        ⟨hfibR_disj 1 3 (by decide), hfibR_disj 2 3 (by decide)⟩)]
    exact (Finset.card_le_card hfibR_sub).trans (by decide)
  have hfibL_eq3 : ∀ v ∈ ({1, 2, 3} : Finset ℕ), (fibL v).card = 3 := by
    have hc1 := hfib_card 1 (by decide); have hc2 := hfib_card 2 (by decide)
    have hc3 := hfib_card 3 (by decide); have hs1 := hfib_split 1; have hs2 := hfib_split 2
    have hs3 := hfib_split 3; have hl1 := hfibL_le 1; have hl2 := hfibL_le 2
    have hl3 := hfibL_le 3
    intro v hv
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl | rfl <;> omega
  have hleft_ne : ∀ j < 3, ∀ v ∈ ({1, 2, 3} : Finset ℕ), T.val 0 j ≠ v := by
    intro j hj v hv
    have himg : (fibL v).image Prod.snd = Finset.range 3 := Finset.eq_of_subset_of_card_le
      (hfibL_sub v) (by rw [Finset.card_image_of_injOn (hfibL_inj v), hfibL_eq3 v hv,
        Finset.card_range])
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp (himg ▸ Finset.mem_range.mpr hj)
    obtain ⟨hprod, hm, hval⟩ := Finset.mem_filter.mp (Finset.mem_filter.mp hp).1
    have hp1 : 1 ≤ p.1 := (Finset.mem_Icc.mp (Finset.mem_product.mp hprod).1).1
    have h0mem : (0, p.2) ∈ diagram65433 := by
      rw [YoungDiagram.mem_iff_lt_rowLen, rowLen_diagram65433]; exact hj.trans (by decide)
    exact hval ▸ T.col_ne h0mem hm (by omega)
  have hmem_row0 : ∀ j < 6, (0, j) ∈ diagram65433 := fun j hj ↦ by
    rw [YoungDiagram.mem_iff_lt_rowLen, rowLen_diagram65433]; exact hj
  have hval_row0 : ∀ j < 6, 1 ≤ T.val 0 j ∧ T.val 0 j ≤ 6 := fun j hj ↦ by
    simpa [rowLen_diagram65433] using Finset.mem_Icc.mp (T.val_mem_Icc_rowLen (hmem_row0 j hj))
  have row0_triple : ∀ j₀ j₁ j₂ : ℕ, ∀ S : Finset ℕ,
      j₀ < 6 → j₁ < 6 → j₂ < 6 → j₀ ≠ j₁ → j₀ ≠ j₂ → j₁ ≠ j₂ → S.card = 3 →
      (∀ j ∈ ({j₀, j₁, j₂} : Finset ℕ), T.val 0 j ∈ S) →
      ({T.val 0 j₀, T.val 0 j₁, T.val 0 j₂} : Finset ℕ) = S := by
    intro j₀ j₁ j₂ S h0 h1 h2 h01 h02 h12 hS hmemS
    refine eq_triple_of_subset_card_three ?_
      (T.row_ne (hmem_row0 j₀ h0) (hmem_row0 j₁ h1) h01)
      (T.row_ne (hmem_row0 j₀ h0) (hmem_row0 j₂ h2) h02)
      (T.row_ne (hmem_row0 j₁ h1) (hmem_row0 j₂ h2) h12) hS
    intro v hv
    rcases (by simpa using hv : v = T.val 0 j₀ ∨ v = T.val 0 j₁ ∨ v = T.val 0 j₂) with
      rfl | rfl | rfl <;> exact hmemS _ (by simp)
  have hleft_eq : ({T.val 0 0, T.val 0 1, T.val 0 2} : Finset ℕ) = {4, 5, 6} :=
    row0_triple 0 1 2 {4, 5, 6} (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) fun j hj ↦ by
      have hj3 : j < 3 := by
        rcases (by simpa using hj : j = 0 ∨ j = 1 ∨ j = 2) with rfl | rfl | rfl <;> decide
      have ⟨h1, h6⟩ := hval_row0 j (by omega)
      have := hleft_ne j hj3 1 (by decide); have := hleft_ne j hj3 2 (by decide)
      have := hleft_ne j hj3 3 (by decide)
      simp only [Finset.mem_insert, Finset.mem_singleton]; omega
  have hright_eq : ({T.val 0 3, T.val 0 4, T.val 0 5} : Finset ℕ) = {1, 2, 3} :=
    row0_triple 3 4 5 {1, 2, 3} (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) fun j hj ↦ by
      have ⟨hj3, hj6⟩ : 3 ≤ j ∧ j < 6 := by
        rcases (by simpa using hj : j = 3 ∨ j = 4 ∨ j = 5) with rfl | rfl | rfl <;> decide
      have ⟨h1, h6⟩ := hval_row0 j hj6
      have hn : ∀ a < 3, T.val 0 j ≠ T.val 0 a := fun a ha ↦
        T.row_ne (hmem_row0 j hj6) (hmem_row0 a (by omega)) (by omega)
      have hn456 : T.val 0 j ∉ ({4, 5, 6} : Finset ℕ) := by
        rw [← hleft_eq]
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨hn 0 (by decide), hn 1 (by decide), hn 2 (by decide)⟩
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hn456 ⊢; omega
  exact ⟨hleft_eq, hright_eq⟩

/-! ### Near-Staircase Count Conjecture and Six Final Test Shapes (`final.tex:739-744`) -/

/-- Antitonicity of the row-length sequence `(k, k - 1, ..., 5, 4, 3, 3)` for `k ≥ 5`. -/
theorem nearStaircase33_anti (k : ℕ) (_hk : 5 ≤ k) :
    Antitone (fun i : Fin (k - 1) ↦ if i.val < k - 2 then k - i.val else 3) := fun a b hab ↦ by
  have hab' : a.val ≤ b.val := Fin.le_def.mp hab
  dsimp only; split_ifs <;> omega

/-- The near-staircase Young diagram `(k, k - 1, ..., 5, 4, 3, 3)` with `k - 1` rows for `k ≥ 5`.
-/
@[expose] def nearStaircase33 (k : ℕ) (hk : 5 ≤ k) : YoungDiagram :=
  YoungDiagram.ofRowLensFin
    (fun i : Fin (k - 1) ↦ if i.val < k - 2 then k - i.val else 3)
    (nearStaircase33_anti k hk)

/-- Unfolded definition of `nearStaircase33`. -/
theorem nearStaircase33_def (k : ℕ) (hk : 5 ≤ k) :
    nearStaircase33 k hk =
      YoungDiagram.ofRowLensFin
        (fun i : Fin (k - 1) ↦ if i.val < k - 2 then k - i.val else 3)
        (nearStaircase33_anti k hk) :=
  rfl

/-- Row lengths of `nearStaircase33 k hk`. -/
@[simp]
theorem rowLen_nearStaircase33 (k : ℕ) (hk : 5 ≤ k) (i : ℕ) :
    (nearStaircase33 k hk).rowLen i =
      if i < k - 1 then (if i < k - 2 then k - i else 3) else 0 := by
  by_cases hi : i < k - 1 <;> simp only [hi, ↓reduceIte]
  · exact YoungDiagram.rowLen_ofRowLensFin _ (nearStaircase33_anti k hk) ⟨i, hi⟩
  · exact YoungDiagram.rowLen_ofRowLensFin_eq_zero_of_le _ _ (Nat.not_lt.mp hi)

/-- Number of parts of `nearStaircase33 k hk` equals `k - 1`. -/
@[simp]
theorem colLen_zero_nearStaircase33 (k : ℕ) (hk : 5 ≤ k) :
    (nearStaircase33 k hk).colLen 0 = k - 1 := by
  refine eq_of_forall_lt_iff fun i ↦ ?_
  rw [← YoungDiagram.mem_iff_lt_colLen, YoungDiagram.mem_iff_lt_rowLen, rowLen_nearStaircase33]
  split_ifs <;> omega

/-- At `k = 5`, `nearStaircase33` coincides with `(5, 4, 3, 3)` (`diagram5433`). -/
theorem nearStaircase33_five : nearStaircase33 5 (by decide) = diagram5433 :=
  YoungDiagram.rowLen_injective (funext fun i ↦ by
    rw [rowLen_nearStaircase33, rowLen_diagram5433]
    rcases Nat.lt_or_ge i 4 with hi | hi
    · interval_cases i <;> decide
    · split_ifs <;> omega)

/-- At `k = 6`, `nearStaircase33` coincides with `(6, 5, 4, 3, 3)` (`diagram65433`). -/
theorem nearStaircase33_six : nearStaircase33 6 (by decide) = diagram65433 :=
  YoungDiagram.rowLen_injective (funext fun i ↦ by
    rw [rowLen_nearStaircase33, rowLen_diagram65433]
    rcases Nat.lt_or_ge i 5 with hi | hi
    · interval_cases i <;> decide
    · rw [List.getD_eq_default _ _ (by simpa using hi)]; split_ifs <;> omega)

/-- Near-staircase enumeration conjecture: for every `k ≥ 5`, the number of Latin tableaux of
shape `(k, k - 1, ..., 5, 4, 3, 3)` equals `9 * 4 ^ (k - 3)`. -/
def NearStaircase33CountConjecture : Prop :=
  ∀ (k : ℕ) (hk : 5 ≤ k), ltCount (nearStaircase33 k hk) = 9 * 4 ^ (k - 3)

/-- Logical characterization of `NearStaircase33CountConjecture`. -/
@[simp]
theorem nearStaircase33CountConjecture_iff :
    NearStaircase33CountConjecture ↔
      ∀ (k : ℕ) (hk : 5 ≤ k), ltCount (nearStaircase33 k hk) = 9 * 4 ^ (k - 3) :=
  Iff.rfl

/-- Explicit propositional definition of `NearStaircase33CountConjecture`. -/
theorem nearStaircase33CountConjecture_def :
    NearStaircase33CountConjecture =
      (∀ (k : ℕ) (hk : 5 ≤ k), ltCount (nearStaircase33 k hk) = 9 * 4 ^ (k - 3)) :=
  propext nearStaircase33CountConjecture_iff

/-- Conditionally, `NearStaircase33CountConjecture` implies every `nearStaircase33 k hk` is
Latin. -/
theorem isLatin_nearStaircase33_of_countConjecture (h : NearStaircase33CountConjecture)
    {k : ℕ} (hk : 5 ≤ k) : IsLatin (nearStaircase33 k hk) := by
  rw [isLatin_iff_ltCount_pos, h k hk]; positivity

/-- All six concrete test partitions listed as open test cases for the wide partition conjecture
on free matroids are wide: `(8, 7, 5, 4, 4, 4)`, `(8, 6, 5, 5, 4, 4)`, `(7, 6, 6, 5, 4, 4)`,
`(7, 7, 6, 4, 4, 2, 2)`, `(7, 7, 5, 5, 4, 2, 2)`, and `(7, 7, 6, 5, 3, 3, 2)`. -/
theorem isWide_test_shapes_section6 :
    IsWide (YoungDiagram.ofRowLens [8, 7, 5, 4, 4, 4] (by decide)) ∧
    IsWide (YoungDiagram.ofRowLens [8, 6, 5, 5, 4, 4] (by decide)) ∧
    IsWide (YoungDiagram.ofRowLens [7, 6, 6, 5, 4, 4] (by decide)) ∧
    IsWide (YoungDiagram.ofRowLens [7, 7, 6, 4, 4, 2, 2] (by decide)) ∧
    IsWide (YoungDiagram.ofRowLens [7, 7, 5, 5, 4, 2, 2] (by decide)) ∧
    IsWide (YoungDiagram.ofRowLens [7, 7, 6, 5, 3, 3, 2] (by decide)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    exact (isWide_ofRowLens_iff_listIsWideBool _ (by decide)).mpr (by decide)

end Papers.arxiv_2610_29291
