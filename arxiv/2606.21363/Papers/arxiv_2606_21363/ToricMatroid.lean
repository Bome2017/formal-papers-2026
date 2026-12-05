module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vicent Ribas, "Zombie Compositions in
   Assembly Algebras and an Upper Bound on the Size of Chemical Space", arXiv:2606.21363,
   https://arxiv.org/abs/2606.21363. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Matroid.BasisExchange
public import PaperLib.Combinatorics.Matroid.Flat
public import PaperLib.Combinatorics.Matroid.Rank
public import PaperLib.Combinatorics.Matroid.Representable
public import PaperLib.Combinatorics.MatroidColoring.ListColoring
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Papers.arxiv_2606_21363.ConstructionSystem

/-!
# Toric Matroids, Block Matroids, Constraints, and Compatibility Cliques

Formalization of the matroid-theoretic constructions and compatibility characterizations for
assembly algebras from Vicent Ribas, "Zombie Compositions in Assembly Algebras and an Upper Bound
on the Size of Chemical Space" (`arXiv:2606.21363v1`), proved under standard Lean axioms.

## Main declarations

* `toricMatroid`: the linear matroid `M(S)` over `ℚ` on the columns of `compositionMatrixRat α`,
  with `(toricMatroid α).rank = (compositionMatrixRat α).rank` and `≤ m`.
* `blockMatroid`: the linear matroid `M*(S)` over `ℚ` on the rows of `compositionMatrixRat α`,
  with `(blockMatroid α).rank = (toricMatroid α).rank`, kernel rank-nullity
  `(blockMatroid α).rank + Module.finrank ℚ (LinearMap.ker (compositionMatrixRat α)ᵀ.mulVecLin)`
  `= m`, and circuit characterization via minimal linear row relations.
* `AssemblyAlgebra.restrictBlocks`: restriction of an assembly algebra along an embedding of
  building blocks `ι : Fin m' ↪ Fin m`, with constructibility preservation, support vanishing
  outside `Set.range ι`, and growth monotonicity `growthFunction (S.restrictBlocks ι) a ≤
  growthFunction S a`.
* Matroid restriction/deletion theorems: `blockMatroid_restrict_eq_delete`,
  `blockMatroid_restrict_rank_le`, `blockMatroid_deleteElem_rank_lt_iff`,
  `blockMatroid_restrict_rank_eq_iff_spanning`,
  `blockMatroid_restrict_rank_eq_iff_forall_isCocircuit`, and
  `blockMatroid_restrict_eq_blockMatroid_of_supported` (together with row-projection and
  sub-ensemble rank bounds).
* `IsSupportSeparating`, `nonpropGraph`, `toricMatroid_indep_of_isClique`,
  `cliqueNum_le_toricMatroid_rank`, `toricCompat_clique_eq_indep_iff`: compatibility clique-complex
  inclusion under support separation and exact equality characterization via unit-capacity
  partition matroids and non-proportionality.
* Concrete benchmarks on `wordComp ∘ wordEnsemble`, coloopless vs coloop block matroids,
  nontrivial unit-capacity partition matroids, and sharpness witnesses.

## Source correspondence

Corresponds to Section 3 ("The Toric Matroid", `\label{sec:matroid}`) and Section 8 ("Further
Algebraic Structure", `\label{sec:toric-compat}`) of `skeleton.tex`:

* `\label{def:toric-matroid}`: `toricMatroid`, `toricMatroid_indep_iff`, `toricMatroid_rank_eq`,
  `toricMatroid_rank_le`.
* `\label{def:dual-matroid}`: `blockMatroid`, `blockMatroid_indep_iff`, `blockMatroid_rank_eq`,
  `blockMatroid_rank_eq_toricMatroid_rank`, `blockMatroid_rank_add_ker_eq`,
  `blockMatroid_isCircuit_iff`, `blockMatroid_isCircuit_iff_minimal_relation`.
* `\label{thm:constraints}`: `AssemblyAlgebra.restrictBlocks`, `reachableSet_restrictBlocks_subset`,
  `growthFunction_restrictBlocks_le`, `IsCompositionMorphism.restrictBlocks`,
  `blockMatroid_restrict_eq_delete`, `blockMatroid_restrict_rank_le`,
  `blockMatroid_deleteElem_rank_lt_iff`, `blockMatroid_restrict_rank_eq_iff_spanning`,
  `blockMatroid_restrict_rank_eq_iff_forall_isCocircuit`,
  `blockMatroid_restrict_eq_blockMatroid_of_supported`.
* `\label{prop:toric-compat}`: `IsSupportSeparating`, `nonpropGraph`,
  `toricMatroid_indep_of_isClique`, `cliqueNum_le_toricMatroid_rank`,
  `toricCompat_clique_eq_indep_iff`.

## Formalization notes

* In `\label{thm:constraints}` (`arXiv:2606.21363v1`), item (1) refers to "the toric matroid of
  $\mathcal{S}'$" where the formula $M^*|_{\BB'}$ and proof refer to the block matroid $M^*$. In
  item (2), `((blockMatroid α) ↾ BB').rank = (blockMatroid α).rank` holds if and only if
  `Set.univ \ BB'` contains no cocircuit of `blockMatroid α` (equivalently, `BB'` is spanning in
  `blockMatroid α`). The condition "contains no coloop" characterizes single-element deletions
  (`blockMatroid_deleteElem_rank_lt_iff`) and is necessary in general, but not sufficient when
  `Set.univ \ BB'` contains a non-singleton cocircuit (`coupledPairBlocks_drop_no_coloop`).
* In `\label{prop:toric-compat}` (`arXiv:2606.21363v1`), part (1) requires that all compositions
  be nonzero (`∀ j, α j ≠ 0`, i.e. `toricMatroid α` is loopless), since a zero vector forms a
  singleton clique in every compatibility graph while being dependent in `toricMatroid α`;
  part (2) requires `toricMatroid α` to be a unit-capacity partition matroid
  (`Matroid.IsUnitPartitionMatroid`), since higher-capacity partition matroids such as $U_{2,3}$
  have circuits of cardinality at least `3` whose pairs are independent and non-proportional
  (`u23Blocks_not_clique_eq_indep`).
-/

@[expose] public section

namespace Papers.arxiv_2606_21363

open scoped Matroid Matrix

/-! ### 1. Toric Matroid on Ensemble Columns -/

section ToricMatroid

/-- The toric matroid `M(S)` over `ℚ` on the column index set `Fin N`, where `I ⊆ Fin N` is
independent if and only if the corresponding columns `α j` are `ℚ`-linearly independent. -/
def toricMatroid {m N : ℕ} (α : Fin N → (Fin m → ℕ)) : Matroid (Fin N) :=
  Matroid.vectorMatroid ℚ (fun j i ↦ (α j i : ℚ)) Set.univ

/-- Definitional unfolding of `toricMatroid`. -/
theorem toricMatroid_def {m N : ℕ} (α : Fin N → (Fin m → ℕ)) :
    toricMatroid α = Matroid.vectorMatroid ℚ (fun j i ↦ (α j i : ℚ)) Set.univ := rfl

@[simp, grind =] theorem toricMatroid_ground {m N : ℕ} (α : Fin N → (Fin m → ℕ)) :
    (toricMatroid α).E = Set.univ := rfl

/-- Independence in `toricMatroid α` is `ℚ`-linear independence of the selected compositions. -/
@[simp, grind =] theorem toricMatroid_indep_iff {m N : ℕ} {α : Fin N → (Fin m → ℕ)}
    {I : Set (Fin N)} :
    (toricMatroid α).Indep I ↔
      LinearIndependent ℚ (fun j : I ↦ fun i : Fin m ↦ (α j i : ℚ)) := by
  simp [toricMatroid_def]

/-- Independence in `toricMatroid α` expressed in terms of the columns of
`compositionMatrixRat α`. -/
theorem toricMatroid_indep_iff_col {m N : ℕ} {α : Fin N → (Fin m → ℕ)} {I : Set (Fin N)} :
    (toricMatroid α).Indep I ↔
      LinearIndependent ℚ (fun j : I ↦ (compositionMatrixRat α).col j) := by
  rw [toricMatroid_indep_iff]; rfl

/-- `LinearIndepOn` characterization of independence in `toricMatroid α`. -/
theorem toricMatroid_indep_iff_linearIndepOn {m N : ℕ} {α : Fin N → (Fin m → ℕ)}
    {I : Set (Fin N)} :
    (toricMatroid α).Indep I ↔ LinearIndepOn ℚ (compositionMatrixRat α).col I := by
  rw [toricMatroid_indep_iff_col]; rfl

/-- Every `toricMatroid α` is linearly representable over `ℚ`. -/
theorem toricMatroid_isRepresentableOver {m N : ℕ} (α : Fin N → (Fin m → ℕ)) :
    (toricMatroid α).IsRepresentableOver ℚ :=
  Matroid.vectorMatroid_isRepresentableOver ℚ _ _

/-- An element `j : Fin N` is a loop of `toricMatroid α` if and only if `α j = 0`. -/
@[simp, grind =] theorem toricMatroid_isLoop_iff {m N : ℕ} {α : Fin N → (Fin m → ℕ)}
    {j : Fin N} : (toricMatroid α).IsLoop j ↔ α j = 0 := by
  rw [← Matroid.not_isNonloop_iff (Set.mem_univ j), ← Matroid.indep_singleton,
    toricMatroid_indep_iff]
  constructor
  · intro hdep
    by_contra hne
    apply hdep
    refine linearIndependent_iff'.2 fun s g hsum x hx ↦ ?_
    have hs : s = {x} := Finset.eq_singleton_iff_unique_mem.2
      ⟨hx, fun z _ ↦ Subtype.ext (z.2.trans x.2.symm)⟩
    subst hs
    obtain ⟨i₀, hi₀⟩ : ∃ i₀ : Fin m, α j i₀ ≠ 0 := by
      by_contra! hall; exact hne (funext hall)
    have h0 := congrFun hsum i₀
    have hxj : (x : Fin N) = j := x.2
    simp only [Finset.sum_singleton, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, hxj,
      mul_eq_zero, Nat.cast_eq_zero] at h0
    exact h0.resolve_right hi₀
  · intro hj hli
    apply hli.ne_zero ⟨j, rfl⟩
    ext i; simp [hj]

/-- `toricMatroid α` is loopless if and only if every composition vector `α j` is nonzero. -/
theorem toricMatroid_loopless_iff {m N : ℕ} (α : Fin N → (Fin m → ℕ)) :
    (toricMatroid α).Loopless ↔ ∀ j : Fin N, α j ≠ 0 := by
  rw [Matroid.loopless_iff_forall_isNonloop]
  refine ⟨fun h j ↦ ?_, fun h j _ ↦ ?_⟩
  · rw [ne_eq, ← toricMatroid_isLoop_iff]
    exact (h j (Set.mem_univ j)).not_isLoop
  · rw [← Matroid.not_isLoop_iff (Set.mem_univ j), toricMatroid_isLoop_iff]
    exact h j

/-- The rank of `toricMatroid α` equals the `ℚ`-rank of `compositionMatrixRat α`. -/
theorem toricMatroid_rank_eq {m N : ℕ} (α : Fin N → (Fin m → ℕ)) :
    (toricMatroid α).rank = (compositionMatrixRat α).rank := by
  have hcol : (fun j i ↦ (α j i : ℚ)) = (compositionMatrixRat α).col := rfl
  rw [toricMatroid_def, Matroid.vectorMatroid_rank_eq_finrank, Set.image_univ, hcol,
    Matrix.rank_eq_finrank_span_cols]

/-- The rank of `toricMatroid α` is at most the number `m` of building blocks. -/
theorem toricMatroid_rank_le {m N : ℕ} (α : Fin N → (Fin m → ℕ)) :
    (toricMatroid α).rank ≤ m := by
  rw [toricMatroid_rank_eq]
  exact (compositionMatrixRat α).rank_le_height

/-- The rank of `toricMatroid α` is at most the ensemble size `N`. -/
theorem toricMatroid_rank_le_width {m N : ℕ} (α : Fin N → (Fin m → ℕ)) :
    (toricMatroid α).rank ≤ N := by
  rw [toricMatroid_rank_eq]
  exact (compositionMatrixRat α).rank_le_width

/-- Rank-nullity identity for the column space of `compositionMatrixRat α`:
`dim ker(A) + r(M) = N`. -/
theorem toricMatroid_ker_add_rank {m N : ℕ} (α : Fin N → (Fin m → ℕ)) :
    Module.finrank ℚ (LinearMap.ker (compositionMatrixRat α).mulVecLin) +
      (toricMatroid α).rank = N := by
  rw [toricMatroid_rank_eq, Matrix.rank, add_comm]
  simpa [Module.finrank_fin_fun] using
    LinearMap.finrank_range_add_finrank_ker (compositionMatrixRat α).mulVecLin

end ToricMatroid

/-! ### 2. Block Matroid on Building-Block Rows -/

section BlockMatroid

/-- The block matroid `M*(S)` over `ℚ` on the building-block index set `Fin m`, where
`B ⊆ Fin m` is independent if and only if the rows of `compositionMatrixRat α` indexed by `B`
are `ℚ`-linearly independent. -/
def blockMatroid {m N : ℕ} (α : Fin N → (Fin m → ℕ)) : Matroid (Fin m) :=
  Matroid.vectorMatroid ℚ (compositionMatrixRat α).row Set.univ

/-- Definitional unfolding of `blockMatroid`. -/
theorem blockMatroid_def {m N : ℕ} (α : Fin N → (Fin m → ℕ)) :
    blockMatroid α = Matroid.vectorMatroid ℚ (compositionMatrixRat α).row Set.univ := rfl

@[simp, grind =] theorem blockMatroid_ground {m N : ℕ} (α : Fin N → (Fin m → ℕ)) :
    (blockMatroid α).E = Set.univ := rfl

/-- Independence in `blockMatroid α` is `ℚ`-linear independence of the selected rows of
`compositionMatrixRat α`. -/
@[simp, grind =] theorem blockMatroid_indep_iff {m N : ℕ} {α : Fin N → (Fin m → ℕ)}
    {B : Set (Fin m)} :
    (blockMatroid α).Indep B ↔
      LinearIndependent ℚ (fun i : B ↦ (compositionMatrixRat α).row i) := by
  simp [blockMatroid_def]

/-- `LinearIndepOn` characterization of independence in `blockMatroid α`. -/
theorem blockMatroid_indep_iff_linearIndepOn {m N : ℕ} {α : Fin N → (Fin m → ℕ)}
    {B : Set (Fin m)} :
    (blockMatroid α).Indep B ↔ LinearIndepOn ℚ (compositionMatrixRat α).row B := by
  rw [blockMatroid_indep_iff]; rfl

/-- Every `blockMatroid α` is linearly representable over `ℚ`. -/
theorem blockMatroid_isRepresentableOver {m N : ℕ} (α : Fin N → (Fin m → ℕ)) :
    (blockMatroid α).IsRepresentableOver ℚ :=
  Matroid.vectorMatroid_isRepresentableOver ℚ _ _

/-- A building block `i : Fin m` is a loop of `blockMatroid α` if and only if it appears with
multiplicity `0` in every composition `α j`. -/
@[simp, grind =] theorem blockMatroid_isLoop_iff {m N : ℕ} {α : Fin N → (Fin m → ℕ)}
    {i : Fin m} : (blockMatroid α).IsLoop i ↔ ∀ j : Fin N, α j i = 0 := by
  rw [← Matroid.not_isNonloop_iff (Set.mem_univ i), ← Matroid.indep_singleton,
    blockMatroid_indep_iff]
  constructor
  · intro hdep
    by_contra! hne
    obtain ⟨j₀, hj₀⟩ := hne
    apply hdep
    refine linearIndependent_iff'.2 fun s g hsum x hx ↦ ?_
    have hs : s = {x} := Finset.eq_singleton_iff_unique_mem.2
      ⟨hx, fun z _ ↦ Subtype.ext (z.2.trans x.2.symm)⟩
    subst hs
    have h0 := congrFun hsum j₀
    have hxi : (x : Fin m) = i := x.2
    simp only [Finset.sum_singleton, Pi.smul_apply, Matrix.row_apply, compositionMatrixRat_apply,
      smul_eq_mul, Pi.zero_apply, hxi, mul_eq_zero, Nat.cast_eq_zero] at h0
    exact h0.resolve_right hj₀
  · intro hi hli
    apply hli.ne_zero ⟨i, rfl⟩
    ext j; simp [hi j]

/-- The rank of `blockMatroid α` equals the `ℚ`-rank of `compositionMatrixRat α`. -/
theorem blockMatroid_rank_eq {m N : ℕ} (α : Fin N → (Fin m → ℕ)) :
    (blockMatroid α).rank = (compositionMatrixRat α).rank := by
  rw [blockMatroid_def, Matroid.vectorMatroid_rank_eq_finrank, Set.image_univ,
    Matrix.rank_eq_finrank_span_row]

/-- The block matroid `M*(S)` and toric matroid `M(S)` have equal rank. -/
theorem blockMatroid_rank_eq_toricMatroid_rank {m N : ℕ} (α : Fin N → (Fin m → ℕ)) :
    (blockMatroid α).rank = (toricMatroid α).rank := by
  rw [blockMatroid_rank_eq, toricMatroid_rank_eq]

/-- Row rank-nullity identity: the rank of `blockMatroid α` plus the dimension of the space of
linear relations among the rows of `compositionMatrixRat α` equals `m`. -/
theorem blockMatroid_rank_add_ker_eq {m N : ℕ} (α : Fin N → (Fin m → ℕ)) :
    (blockMatroid α).rank +
      Module.finrank ℚ (LinearMap.ker ((compositionMatrixRat α)ᵀ).mulVecLin) = m := by
  have hrange : Module.finrank ℚ (LinearMap.range ((compositionMatrixRat α)ᵀ).mulVecLin) =
      (blockMatroid α).rank := by
    rw [← Matrix.rank, Matrix.rank_transpose, blockMatroid_rank_eq]
  simpa [hrange, Module.finrank_fin_fun] using
    LinearMap.finrank_range_add_finrank_ker ((compositionMatrixRat α)ᵀ).mulVecLin

/-- The number `m - r*` of independent linear relations among the building blocks equals the
dimension of `ker ((compositionMatrixRat α)ᵀ.mulVecLin)`. -/
theorem finrank_ker_transpose_eq_sub {m N : ℕ} (α : Fin N → (Fin m → ℕ)) :
    Module.finrank ℚ (LinearMap.ker ((compositionMatrixRat α)ᵀ).mulVecLin) =
      m - (blockMatroid α).rank := by
  have h := blockMatroid_rank_add_ker_eq α
  omega

/-- Circuits of `blockMatroid α` are minimal subsets of building blocks with linearly dependent
rows in `compositionMatrixRat α`. -/
theorem blockMatroid_isCircuit_iff {m N : ℕ} {α : Fin N → (Fin m → ℕ)} {C : Set (Fin m)} :
    (blockMatroid α).IsCircuit C ↔
      Minimal (fun B : Set (Fin m) ↦
        ¬ LinearIndependent ℚ (fun i : B ↦ (compositionMatrixRat α).row i)) C := by
  rw [Matroid.isCircuit_iff_minimal_not_indep (Set.subset_univ C)]
  simp_rw [blockMatroid_indep_iff]

private lemma sum_filter_mul_eq_subtype {m : ℕ} (B : Set (Fin m)) [Fintype B] (f : Fin m → ℚ)
    (c : Fin m → ℚ) (hc : ∀ i ∉ B, c i = 0) :
    (∑ i : Fin m, f i * c i) = ∑ i : B, f i.1 * c i.1 := by
  classical
  rw [← Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin m)) (· ∈ B)]
  have h0 : ∑ i ∈ Finset.univ.filter (· ∉ B), f i * c i = 0 :=
    Finset.sum_eq_zero fun i hi ↦ by simp [hc i (Finset.mem_filter.1 hi).2]
  rw [h0, add_zero]
  exact Finset.sum_bij (fun i hi ↦ (⟨i, (Finset.mem_filter.1 hi).2⟩ : B))
    (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ Subtype.mk.inj h)
    (fun b _ ↦ ⟨b.1, Finset.mem_filter.2 ⟨Finset.mem_univ _, b.2⟩, rfl⟩)
    fun _ _ ↦ rfl

private lemma not_linearIndependent_rows_iff_exists_ker {m N : ℕ} {α : Fin N → (Fin m → ℕ)}
    (B : Set (Fin m)) :
    (¬ LinearIndependent ℚ (fun i : B ↦ (compositionMatrixRat α).row i)) ↔
      ∃ c : Fin m → ℚ, c ≠ 0 ∧ (∀ i ∉ B, c i = 0) ∧ ((compositionMatrixRat α)ᵀ) *ᵥ c = 0 := by
  classical
  have : Fintype B := Fintype.ofFinite B
  constructor
  · intro hdep
    rw [Fintype.not_linearIndependent_iff] at hdep
    obtain ⟨g, hsum, i₀, hi₀⟩ := hdep
    let c : Fin m → ℚ := fun i ↦ if hi : i ∈ B then g ⟨i, hi⟩ else 0
    have hcB : ∀ i ∉ B, c i = 0 := fun i hi ↦ dite_eq_right hi
    refine ⟨c, fun hc ↦ hi₀ (by simpa [c, i₀.2] using congrFun hc i₀.1), hcB, ?_⟩
    ext j
    have hsumj : (∑ i : B, g i * (compositionMatrixRat α).row i.1 j) = 0 := by
      simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using congrFun hsum j
    rw [Matrix.mulVec, dotProduct, sum_filter_mul_eq_subtype B _ c hcB, Pi.zero_apply, ← hsumj]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [c, i.2, mul_comm]
  · rintro ⟨c, hcne, hcB, hmul⟩ hli
    obtain ⟨i₀, hi₀⟩ := Function.ne_iff.1 hcne
    have hi₀B : i₀ ∈ B := by_contra fun hnot ↦ hi₀ (hcB i₀ hnot)
    have hsum : ∑ i : B, c i.1 • (compositionMatrixRat α).row i.1 = 0 := by
      ext j
      have hmulj := congrFun hmul j
      simp only [Matrix.mulVec, dotProduct, Pi.zero_apply] at hmulj
      rw [sum_filter_mul_eq_subtype B _ c hcB] at hmulj
      simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_comm] using hmulj
    exact hi₀ (Fintype.linearIndependent_iff.1 hli (fun i ↦ c i.1) hsum ⟨i₀, hi₀B⟩)

/-- Circuits of `blockMatroid α` are minimal nonempty supports of linear dependencies among the
rows of `compositionMatrixRat α`. -/
theorem blockMatroid_isCircuit_iff_minimal_relation {m N : ℕ} {α : Fin N → (Fin m → ℕ)}
    {C : Set (Fin m)} :
    (blockMatroid α).IsCircuit C ↔
      Minimal (fun B : Set (Fin m) ↦
        ∃ c : Fin m → ℚ, c ≠ 0 ∧ (∀ i ∉ B, c i = 0) ∧ ((compositionMatrixRat α)ᵀ) *ᵥ c = 0) C := by
  rw [blockMatroid_isCircuit_iff]
  simp_rw [not_linearIndependent_rows_iff_exists_ker]

/-- Every circuit `C` of `blockMatroid α` is the exact support of a linear relation in the
kernel of `(compositionMatrixRat α)ᵀ`. -/
theorem blockMatroid_isCircuit_exists_support_eq {m N : ℕ} {α : Fin N → (Fin m → ℕ)}
    {C : Set (Fin m)} (hC : (blockMatroid α).IsCircuit C) :
    ∃ c : Fin m → ℚ, Function.support c = C ∧ ((compositionMatrixRat α)ᵀ) *ᵥ c = 0 := by
  rw [blockMatroid_isCircuit_iff_minimal_relation] at hC
  obtain ⟨c, hcne, hcC, hmul⟩ := hC.prop
  refine ⟨c, Set.Subset.antisymm (fun i hi ↦ by_contra fun hnot ↦ hi (hcC i hnot)) ?_, hmul⟩
  exact hC.le_of_le ⟨c, hcne, fun i hi ↦ by_contra fun hne ↦ hi hne, hmul⟩
    fun i hi ↦ by_contra fun hnot ↦ hi (hcC i hnot)

end BlockMatroid

/-! ### 3. Block Restriction and Constraints as Matroid Operations -/

section Constraints

/-- Restriction of an assembly algebra `S` to a subfamily of building blocks indexed by
`ι : Fin m' ↪ Fin m`, keeping the same carrier `X`, assembly operation `join`, joining multiplicity
`nu`, and atomic part-count `n0`. -/
def AssemblyAlgebra.restrictBlocks {m m' : ℕ} {X : Type*} (S : AssemblyAlgebra m X)
    (ι : Fin m' ↪ Fin m) : AssemblyAlgebra m' X where
  blocks := ι.trans S.blocks
  join := S.join
  nu := S.nu
  n0 := S.n0

@[simp, grind =] theorem AssemblyAlgebra.restrictBlocks_blocks {m m' : ℕ} {X : Type*}
    (S : AssemblyAlgebra m X) (ι : Fin m' ↪ Fin m) (k : Fin m') :
    (S.restrictBlocks ι).blocks k = S.blocks (ι k) := rfl

@[simp, grind =] theorem AssemblyAlgebra.restrictBlocks_join {m m' : ℕ} {X : Type*}
    (S : AssemblyAlgebra m X) (ι : Fin m' ↪ Fin m) :
    (S.restrictBlocks ι).join = S.join := rfl

@[simp, grind =] theorem AssemblyAlgebra.restrictBlocks_nu {m m' : ℕ} {X : Type*}
    (S : AssemblyAlgebra m X) (ι : Fin m' ↪ Fin m) :
    (S.restrictBlocks ι).nu = S.nu := rfl

@[simp, grind =] theorem AssemblyAlgebra.restrictBlocks_n0 {m m' : ℕ} {X : Type*}
    (S : AssemblyAlgebra m X) (ι : Fin m' ↪ Fin m) :
    (S.restrictBlocks ι).n0 = S.n0 := rfl

theorem AssemblyAlgebra.restrictBlocks_blockSet_subset {m m' : ℕ} {X : Type*}
    (S : AssemblyAlgebra m X) (ι : Fin m' ↪ Fin m) :
    ((S.restrictBlocks ι).blockSet : Set X) ⊆ (S.blockSet : Set X) := by
  intro x hx
  rw [Finset.mem_coe, AssemblyAlgebra.mem_blockSet_iff] at hx ⊢
  obtain ⟨k, rfl⟩ := hx
  exact ⟨ι k, rfl⟩

/-- Lifting an assembly tree from `S.restrictBlocks ι` to `S`. -/
def AssemblyTree.liftBlocks {m m' : ℕ} {X : Type*} {S : AssemblyAlgebra m X}
    {ι : Fin m' ↪ Fin m} : AssemblyTree (S.restrictBlocks ι) → AssemblyTree S
  | .leaf k => .leaf (ι k)
  | .node val l r => .node val l.liftBlocks r.liftBlocks

@[simp, grind =] theorem AssemblyTree.root_liftBlocks {m m' : ℕ} {X : Type*}
    {S : AssemblyAlgebra m X} {ι : Fin m' ↪ Fin m} (T : AssemblyTree (S.restrictBlocks ι)) :
    T.liftBlocks.root = T.root := by
  cases T <;> simp [liftBlocks]

@[simp, grind =] theorem AssemblyTree.depth_liftBlocks {m m' : ℕ} {X : Type*}
    {S : AssemblyAlgebra m X} {ι : Fin m' ↪ Fin m} (T : AssemblyTree (S.restrictBlocks ι)) :
    T.liftBlocks.depth = T.depth := by
  induction T with
  | leaf _ => rfl
  | node _ l r ihl ihr => simp [liftBlocks, ihl, ihr]

@[simp, grind =] theorem AssemblyTree.leafCount_liftBlocks {m m' : ℕ} {X : Type*}
    {S : AssemblyAlgebra m X} {ι : Fin m' ↪ Fin m} (T : AssemblyTree (S.restrictBlocks ι)) :
    T.liftBlocks.leafCount = T.leafCount := by
  induction T with
  | leaf _ => rfl
  | node _ l r ihl ihr => simp [liftBlocks, ihl, ihr]

@[simp, grind =] theorem AssemblyTree.isRealizable_liftBlocks {m m' : ℕ} {X : Type*}
    {S : AssemblyAlgebra m X} {ι : Fin m' ↪ Fin m} (T : AssemblyTree (S.restrictBlocks ι)) :
    T.liftBlocks.IsRealizable ↔ T.IsRealizable := by
  induction T with
  | leaf _ => simp [liftBlocks]
  | node _ l r ihl ihr => simp [liftBlocks, ihl, ihr]

theorem AssemblyTree.composition_liftBlocks_eq_zero_of_notMem {m m' : ℕ} {X : Type*}
    {S : AssemblyAlgebra m X} {ι : Fin m' ↪ Fin m} (T : AssemblyTree (S.restrictBlocks ι))
    {i : Fin m} (hi : i ∉ Set.range ι) : T.liftBlocks.composition i = 0 := by
  induction T with
  | leaf k =>
    simp only [liftBlocks, composition_leaf, Pi.single_apply]
    split_ifs with h
    · exact (hi ⟨k, h.symm⟩).elim
    · rfl
  | node _ l r ihl ihr => simp [liftBlocks, ihl, ihr]

theorem AssemblyTree.composition_liftBlocks_apply {m m' : ℕ} {X : Type*}
    {S : AssemblyAlgebra m X} {ι : Fin m' ↪ Fin m} (T : AssemblyTree (S.restrictBlocks ι))
    (k : Fin m') : T.liftBlocks.composition (ι k) = T.composition k := by
  induction T with
  | leaf j =>
    simp only [liftBlocks, composition_leaf, Pi.single_apply, ι.injective.eq_iff]
  | node _ l r ihl ihr => simp [liftBlocks, ihl, ihr]

theorem isAssemblyTreeFor_liftBlocks {m m' : ℕ} {X : Type*} {S : AssemblyAlgebra m X}
    {ι : Fin m' ↪ Fin m} {O : X} {T : AssemblyTree (S.restrictBlocks ι)} :
    IsAssemblyTreeFor S O T.liftBlocks ↔ IsAssemblyTreeFor (S.restrictBlocks ι) O T := by
  simp [isAssemblyTreeFor_def]

theorem Constructible.of_restrictBlocks {m m' : ℕ} {X : Type*} {S : AssemblyAlgebra m X}
    {ι : Fin m' ↪ Fin m} {O : X} (h : Constructible (S.restrictBlocks ι) O) :
    Constructible S O :=
  let ⟨T, hT⟩ := h
  ⟨T.liftBlocks, isAssemblyTreeFor_liftBlocks.2 hT⟩

theorem assemblyIndex_le_restrictBlocks {m m' : ℕ} {X : Type*} {S : AssemblyAlgebra m X}
    {ι : Fin m' ↪ Fin m} {O : X} (h : Constructible (S.restrictBlocks ι) O) :
    assemblyIndex S O ≤ assemblyIndex (S.restrictBlocks ι) O := by
  obtain ⟨T, hT, hdepth⟩ := exists_assemblyTree_depth_eq_assemblyIndex h
  calc assemblyIndex S O ≤ T.liftBlocks.depth :=
        assemblyIndex_le_depth (isAssemblyTreeFor_liftBlocks.2 hT)
    _ = T.depth := T.depth_liftBlocks
    _ = assemblyIndex (S.restrictBlocks ι) O := hdepth

/-- Objects reachable within depth `a` using restricted blocks `ι` remain reachable within depth
`a` in the ambient assembly algebra `S`. -/
theorem reachableSet_restrictBlocks_subset {m m' : ℕ} {X : Type*} (S : AssemblyAlgebra m X)
    (ι : Fin m' ↪ Fin m) (a : ℕ) :
    reachableSet (S.restrictBlocks ι) a ⊆ reachableSet S a := fun _ ⟨hc, hle⟩ ↦
  ⟨hc.of_restrictBlocks, (assemblyIndex_le_restrictBlocks hc).trans hle⟩

/-- Restricting the available building blocks never increases the growth function `N(a)`. -/
theorem growthFunction_restrictBlocks_le {m m' : ℕ} {X : Type*} (S : AssemblyAlgebra m X)
    (ι : Fin m' ↪ Fin m) {a : ℕ} (hfin : (reachableSet S a).Finite) :
    growthFunction (S.restrictBlocks ι) a ≤ growthFunction S a :=
  Set.ncard_le_ncard (reachableSet_restrictBlocks_subset S ι a) hfin

/-- Projecting a composition morphism `π` along a block embedding `ι` yields a composition
morphism for `S.restrictBlocks ι`. -/
theorem IsCompositionMorphism.restrictBlocks {m m' : ℕ} {X : Type*} {S : AssemblyAlgebra m X}
    {π : X → (Fin m → ℕ)} (hπ : IsCompositionMorphism S π) (ι : Fin m' ↪ Fin m) :
    IsCompositionMorphism (S.restrictBlocks ι) (fun x k ↦ π x (ι k)) := by
  refine ⟨fun j ↦ ?_, fun x y z hz ↦ ?_⟩
  · ext k; dsimp only
    rw [AssemblyAlgebra.restrictBlocks_blocks, hπ.1 (ι j), Pi.single_apply, Pi.single_apply]
    simp [ι.injective.eq_iff]
  · simp only [AssemblyAlgebra.restrictBlocks_join] at hz
    ext k; simp [hπ.2 hz]

/-- Every object constructible from restricted blocks `ι` has zero multiplicity along any ambient
building block outside `Set.range ι`. -/
theorem IsCompositionMorphism.eq_zero_of_constructible_restrictBlocks {m m' : ℕ} {X : Type*}
    {S : AssemblyAlgebra m X} {π : X → (Fin m → ℕ)} (hπ : IsCompositionMorphism S π)
    {ι : Fin m' ↪ Fin m} {O : X} (h : Constructible (S.restrictBlocks ι) O) {i : Fin m}
    (hi : i ∉ Set.range ι) : π O i = 0 := by
  obtain ⟨T, hT⟩ := h
  rw [hπ.composition_eq_of_isAssemblyTreeFor (isAssemblyTreeFor_liftBlocks.2 hT)]
  exact T.composition_liftBlocks_eq_zero_of_notMem hi

/-- Restricting `blockMatroid α` to `BB'` coincides with deleting `Set.univ \ BB'`. -/
theorem blockMatroid_restrict_eq_delete {m N : ℕ} (α : Fin N → (Fin m → ℕ))
    (BB' : Set (Fin m)) :
    (blockMatroid α) ↾ BB' = (blockMatroid α) ＼ (Set.univ \ BB') := by
  rw [← Matroid.delete_compl (Set.subset_univ BB'), blockMatroid_ground]

/-- Deleting `B` from `blockMatroid α` coincides with restricting to `Set.univ \ B`. -/
theorem blockMatroid_delete_eq_restrict {m N : ℕ} (α : Fin N → (Fin m → ℕ))
    (B : Set (Fin m)) :
    (blockMatroid α) ＼ B = (blockMatroid α) ↾ (Set.univ \ B) := rfl

/-- The rank of `(blockMatroid α) ↾ BB'` equals `(blockMatroid α).rk BB'`. -/
theorem blockMatroid_restrict_rank_eq_rk {m N : ℕ} (α : Fin N → (Fin m → ℕ))
    (BB' : Set (Fin m)) :
    ((blockMatroid α) ↾ BB').rank = (blockMatroid α).rk BB' := by
  rw [← Matroid.rk_ground, Matroid.restrict_ground_eq, Matroid.restrict_rk_eq _ Set.Subset.rfl]

/-- Restricting the block matroid to `BB'` does not increase its rank. -/
theorem blockMatroid_restrict_rank_le {m N : ℕ} (α : Fin N → (Fin m → ℕ))
    (BB' : Set (Fin m)) :
    ((blockMatroid α) ↾ BB').rank ≤ (blockMatroid α).rank := by
  rw [blockMatroid_restrict_rank_eq_rk]
  exact (blockMatroid α).rk_le_rank BB'

/-- Deleting a subset `B` of building blocks does not increase the rank of `blockMatroid α`. -/
theorem blockMatroid_delete_rank_le {m N : ℕ} (α : Fin N → (Fin m → ℕ)) (B : Set (Fin m)) :
    ((blockMatroid α) ＼ B).rank ≤ (blockMatroid α).rank := by
  rw [blockMatroid_delete_eq_restrict]
  exact blockMatroid_restrict_rank_le α (Set.univ \ B)

/-- Deleting a coloop drops the rank of `blockMatroid α` by `1`. -/
theorem blockMatroid_deleteElem_rank_add_one_of_isColoop {m N : ℕ} {α : Fin N → (Fin m → ℕ)}
    {b : Fin m} (hb : (blockMatroid α).IsColoop b) :
    ((blockMatroid α) ＼ {b}).rank + 1 = (blockMatroid α).rank :=
  hb.deleteElem_rank_add_one_eq

/-- Deleting a non-coloop preserves the rank of `blockMatroid α`. -/
theorem blockMatroid_deleteElem_rank_eq_of_not_isColoop {m N : ℕ} {α : Fin N → (Fin m → ℕ)}
    {b : Fin m} (hb : ¬ (blockMatroid α).IsColoop b) :
    ((blockMatroid α) ＼ {b}).rank = (blockMatroid α).rank :=
  Matroid.deleteElem_rank_eq_of_not_isColoop hb

/-- Deleting a single building block `b` strictly lowers the rank of `blockMatroid α` if and only
if `b` is a coloop of `blockMatroid α`. -/
theorem blockMatroid_deleteElem_rank_lt_iff {m N : ℕ} (α : Fin N → (Fin m → ℕ)) (b : Fin m) :
    ((blockMatroid α) ＼ {b}).rank < (blockMatroid α).rank ↔ (blockMatroid α).IsColoop b := by
  constructor
  · intro hlt
    by_contra hnot
    rw [blockMatroid_deleteElem_rank_eq_of_not_isColoop hnot] at hlt
    exact lt_irrefl _ hlt
  · intro hb
    have h := blockMatroid_deleteElem_rank_add_one_of_isColoop hb
    omega

/-- Sharp characterization of rank preservation under block restriction:
`((blockMatroid α) ↾ BB').rank = (blockMatroid α).rank` holds if and only if `BB'` is spanning
in `blockMatroid α`. -/
theorem blockMatroid_restrict_rank_eq_iff_spanning {m N : ℕ} (α : Fin N → (Fin m → ℕ))
    (BB' : Set (Fin m)) :
    ((blockMatroid α) ↾ BB').rank = (blockMatroid α).rank ↔ (blockMatroid α).Spanning BB' := by
  rw [blockMatroid_restrict_rank_eq_rk]
  constructor
  · intro heq
    rw [Matroid.spanning_iff_eRk_le (by simp : BB' ⊆ (blockMatroid α).E),
      ← Matroid.cast_rank_eq, ← Matroid.cast_rk_eq ((blockMatroid α).isRkFinite_set BB'),
      Nat.cast_le]
    exact heq.ge
  · intro hsp
    rw [Matroid.spanning_iff_eRk_le (by simp : BB' ⊆ (blockMatroid α).E),
      ← Matroid.cast_rank_eq, ← Matroid.cast_rk_eq ((blockMatroid α).isRkFinite_set BB'),
      Nat.cast_le] at hsp
    exact le_antisymm ((blockMatroid α).rk_le_rank BB') hsp

/-- Sharp cocircuit characterization of rank preservation under block restriction:
`((blockMatroid α) ↾ BB').rank = (blockMatroid α).rank` holds if and only if `Set.univ \ BB'`
contains no cocircuit of `blockMatroid α`. -/
theorem blockMatroid_restrict_rank_eq_iff_forall_isCocircuit {m N : ℕ}
    (α : Fin N → (Fin m → ℕ)) (BB' : Set (Fin m)) :
    ((blockMatroid α) ↾ BB').rank = (blockMatroid α).rank ↔
      ∀ D, (blockMatroid α).IsCocircuit D → ¬ D ⊆ Set.univ \ BB' := by
  rw [blockMatroid_restrict_rank_eq_iff_spanning,
    Matroid.spanning_iff_compl_coindep (Set.subset_univ BB'), blockMatroid_ground,
    Matroid.coindep_iff_forall_subset_not_isCocircuit, blockMatroid_ground,
    and_iff_left (Set.subset_univ _)]
  exact forall_congr' fun _ ↦ imp_not_comm

/-- Hyperplane characterization of rank preservation under block restriction:
`((blockMatroid α) ↾ BB').rank = (blockMatroid α).rank` holds if and only if `BB'` is contained in
no hyperplane of `blockMatroid α`. -/
theorem blockMatroid_restrict_rank_eq_iff_forall_isHyperplane {m N : ℕ}
    (α : Fin N → (Fin m → ℕ)) (BB' : Set (Fin m)) :
    ((blockMatroid α) ↾ BB').rank = (blockMatroid α).rank ↔
      ∀ H, (blockMatroid α).IsHyperplane H → ¬ BB' ⊆ H := by
  rw [blockMatroid_restrict_rank_eq_iff_forall_isCocircuit]
  constructor
  · intro h D hD hBBD
    have hK := (Matroid.isHyperplane_iff_compl_isCocircuit.1 hD).1
    rw [blockMatroid_ground] at hK
    exact h _ hK fun x hx ↦ ⟨Set.mem_univ x, fun hxB ↦ hx.2 (hBBD hxB)⟩
  · intro h D hD hDU
    have hH := (Matroid.isCocircuit_iff_compl_isHyperplane.1 hD).1
    rw [blockMatroid_ground] at hH
    exact h _ hH fun x hxB ↦ ⟨Set.mem_univ x, fun hxD ↦ (hDU hxD).2 hxB⟩

/-- Necessary coloop condition for rank preservation: if `((blockMatroid α) ↾ BB').rank =
(blockMatroid α).rank`, then `Set.univ \ BB'` contains no coloop of `blockMatroid α`. -/
theorem blockMatroid_restrict_not_isColoop_of_rank_eq {m N : ℕ} {α : Fin N → (Fin m → ℕ)}
    {BB' : Set (Fin m)} (heq : ((blockMatroid α) ↾ BB').rank = (blockMatroid α).rank) :
    ∀ b ∈ Set.univ \ BB', ¬ (blockMatroid α).IsColoop b := fun b hb hcol ↦
  (blockMatroid_restrict_rank_eq_iff_forall_isCocircuit α BB').1 heq {b} hcol.isCocircuit
    (Set.singleton_subset_iff.2 hb)

/-- Deletion form of the sharp cocircuit criterion: deleting `B` preserves the rank of
`blockMatroid α` if and only if `B` contains no cocircuit of `blockMatroid α`. -/
theorem blockMatroid_delete_rank_eq_iff_forall_isCocircuit {m N : ℕ}
    (α : Fin N → (Fin m → ℕ)) (B : Set (Fin m)) :
    ((blockMatroid α) ＼ B).rank = (blockMatroid α).rank ↔
      ∀ D, (blockMatroid α).IsCocircuit D → ¬ D ⊆ B := by
  rw [blockMatroid_delete_eq_restrict, blockMatroid_restrict_rank_eq_iff_forall_isCocircuit]
  simp only [Set.sdiff_sdiff_cancel_left (Set.subset_univ B)]

/-- If two ensembles `α'` and `α` agree on every row in `BB'`, their block matroids have the same
restriction to `BB'`. -/
theorem blockMatroid_restrict_eq_of_eqOn {m N : ℕ} {α α' : Fin N → (Fin m → ℕ)}
    {BB' : Set (Fin m)} (h : ∀ j i, i ∈ BB' → α' j i = α j i) :
    (blockMatroid α') ↾ BB' = (blockMatroid α) ↾ BB' := by
  refine Matroid.ext_indep rfl fun I (hI : I ⊆ BB') ↦ ?_
  simp only [Matroid.restrict_indep_iff, blockMatroid_indep_iff, and_iff_left hI]
  have hfun : (fun i : I ↦ (compositionMatrixRat α').row i) =
      fun i : I ↦ (compositionMatrixRat α).row i := by
    ext i j
    simp [Matrix.row_apply, compositionMatrixRat_apply, h j i.1 (hI i.2)]
  rw [hfun]

/-- When every composition `α j` is supported inside `BB'`, `blockMatroid α` and
`(blockMatroid α) ↾ BB'` have the same rank and agree on all independent sets. -/
theorem blockMatroid_restrict_eq_blockMatroid_of_supported {m N : ℕ} {α : Fin N → (Fin m → ℕ)}
    {BB' : Set (Fin m)} (hsupp : ∀ j i, i ∉ BB' → α j i = 0) :
    (∀ I : Set (Fin m), (blockMatroid α).Indep I ↔ ((blockMatroid α) ↾ BB').Indep I) ∧
      ((blockMatroid α) ↾ BB').rank = (blockMatroid α).rank := by
  have hind : ∀ I : Set (Fin m), (blockMatroid α).Indep I ↔ ((blockMatroid α) ↾ BB').Indep I := by
    intro I
    rw [Matroid.restrict_indep_iff]
    refine ⟨fun hI ↦ ⟨hI, fun i hi ↦ by_contra fun hnot ↦ ?_⟩, And.left⟩
    exact (blockMatroid_isLoop_iff.2 fun j ↦ hsupp j i hnot).notMem_of_indep hI hi
  refine ⟨hind, le_antisymm (blockMatroid_restrict_rank_le α BB') ?_⟩
  obtain ⟨B, hB⟩ := (blockMatroid α).exists_isBase
  have hB' : ((blockMatroid α) ↾ BB').Indep B := (hind B).1 hB.indep
  rw [← hB.ncard_eq_rank, ← hB'.rk_eq_ncard]
  exact ((blockMatroid α) ↾ BB').rk_le_rank B

/-- Mapping the block matroid of row-projected compositions `fun j k ↦ α j (ι k)` along
`ι : Fin m' ↪ Fin m` equals the matroid restriction `(blockMatroid α) ↾ Set.range ι`. -/
theorem blockMatroid_projectRows_map_eq {m m' N : ℕ} (α : Fin N → (Fin m → ℕ))
    (ι : Fin m' ↪ Fin m) :
    (blockMatroid fun j k ↦ α j (ι k)).mapEmbedding ι = (blockMatroid α) ↾ Set.range ι := by
  refine Matroid.ext_indep (by simp [Set.image_univ]) fun I hI ↦ ?_
  rw [Matroid.mapEmbedding_ground_eq, blockMatroid_ground, Set.image_univ] at hI
  rw [Matroid.mapEmbedding_indep_iff, Matroid.restrict_indep_iff, and_iff_left hI,
    and_iff_left hI, blockMatroid_indep_iff, blockMatroid_indep_iff]
  let J : Set (Fin m') := ι ⁻¹' I
  let e : J ≃ I :=
    ⟨fun x ↦ ⟨ι x.1, x.2⟩,
      fun y ↦ ⟨Classical.choose (hI y.2), by
        change ι (Classical.choose (hI y.2)) ∈ I
        rw [Classical.choose_spec (hI y.2)]
        exact y.2⟩,
      fun x ↦ Subtype.ext (ι.injective (Classical.choose_spec (hI x.2))),
      fun y ↦ Subtype.ext (Classical.choose_spec (hI y.2))⟩
  have hcomp : (fun x : I ↦ (compositionMatrixRat α).row x) ∘ e =
      fun x : J ↦ (compositionMatrixRat fun j k ↦ α j (ι k)).row x := by
    ext x j; simp [e]
  rw [← linearIndependent_equiv e, hcomp]

/-- The block matroid of row-projected compositions `fun j k ↦ α j (ι k)` has the same rank as
`(blockMatroid α) ↾ Set.range ι`. -/
theorem blockMatroid_projectRows_rank_eq {m m' N : ℕ} (α : Fin N → (Fin m → ℕ))
    (ι : Fin m' ↪ Fin m) :
    (blockMatroid fun j k ↦ α j (ι k)).rank = ((blockMatroid α) ↾ Set.range ι).rank := by
  have he : ((blockMatroid fun j k ↦ α j (ι k)).map ι ι.injective.injOn).eRank =
      (blockMatroid fun j k ↦ α j (ι k)).eRank :=
    Matroid.eRank_map _ _
  change ((blockMatroid fun j k ↦ α j (ι k)).mapEmbedding ι).eRank =
    (blockMatroid fun j k ↦ α j (ι k)).eRank at he
  rw [blockMatroid_projectRows_map_eq] at he
  rw [← Nat.cast_inj (R := ℕ∞), Matroid.cast_rank_eq, Matroid.cast_rank_eq, he]

/-- Any `BB'`-supported sub-ensemble `α ∘ f` has block matroid independent sets contained in
`(blockMatroid α) ↾ BB'`. -/
theorem blockMatroid_subensemble_indep_of_supported {m N N' : ℕ} {α : Fin N → (Fin m → ℕ)}
    {f : Fin N' → Fin N} {BB' : Set (Fin m)} (hsupp : ∀ j i, i ∉ BB' → α (f j) i = 0)
    {B : Set (Fin m)} (hB : (blockMatroid (α ∘ f)).Indep B) :
    ((blockMatroid α) ↾ BB').Indep B := by
  classical
  have : Fintype B := Fintype.ofFinite B
  rw [Matroid.restrict_indep_iff]
  refine ⟨?_, fun i hi ↦ by_contra fun hnot ↦
    (blockMatroid_isLoop_iff.2 fun j ↦ hsupp j i hnot).notMem_of_indep hB hi⟩
  rw [blockMatroid_indep_iff, Fintype.linearIndependent_iff] at hB ⊢
  intro g hsum b
  refine hB g ?_ b
  ext j
  simpa [Finset.sum_apply, Matrix.row_apply, compositionMatrixRat_apply, Function.comp_apply] using
    congrFun hsum (f j)

/-- Rank bound for a `BB'`-supported sub-ensemble:
`(blockMatroid (α ∘ f)).rank ≤ ((blockMatroid α) ↾ BB').rank`. -/
theorem blockMatroid_subensemble_rank_le {m N N' : ℕ} {α : Fin N → (Fin m → ℕ)}
    {f : Fin N' → Fin N} {BB' : Set (Fin m)} (hsupp : ∀ j i, i ∉ BB' → α (f j) i = 0) :
    (blockMatroid (α ∘ f)).rank ≤ ((blockMatroid α) ↾ BB').rank := by
  obtain ⟨B, hB⟩ := (blockMatroid (α ∘ f)).exists_isBase
  have hB' := blockMatroid_subensemble_indep_of_supported hsupp hB.indep
  rw [← hB.ncard_eq_rank, ← hB'.rk_eq_ncard]
  exact ((blockMatroid α) ↾ BB').rk_le_rank B

/-- Under a composition morphism `π`, restricting an ensemble `O` to objects constructible from a
block subset `ι : Fin m' ↪ Fin m` produces a block matroid of rank at most
`((blockMatroid (fun j ↦ π (O j))) ↾ Set.range ι).rank`. -/
theorem blockMatroid_restrictBlocks_ensemble_rank_le {m m' N N' : ℕ} {X : Type*}
    {S : AssemblyAlgebra m X} {π : X → (Fin m → ℕ)} (hπ : IsCompositionMorphism S π)
    {ι : Fin m' ↪ Fin m} {O : Fin N → X} {f : Fin N' → Fin N}
    (hcons : ∀ j : Fin N', Constructible (S.restrictBlocks ι) (O (f j))) :
    (blockMatroid fun j k ↦ π (O (f j)) (ι k)).rank ≤
      ((blockMatroid fun j ↦ π (O j)) ↾ Set.range ι).rank := by
  have hsupp : ∀ j i, i ∉ Set.range ι → π (O (f j)) i = 0 := fun j i hi ↦
    hπ.eq_zero_of_constructible_restrictBlocks (hcons j) hi
  rw [blockMatroid_projectRows_rank_eq (fun j ↦ π (O (f j))) ι]
  exact (blockMatroid_restrict_rank_le (fun j ↦ π (O (f j))) (Set.range ι)).trans
    (blockMatroid_subensemble_rank_le (α := fun j ↦ π (O j)) hsupp)

end Constraints

/-! ### 4. Compatibility Clique Complex, Support Separation, and Partition Matroids -/

section Compatibility

/-- A compatibility graph `G` on `Fin N` is support-separating for compositions `α` when every
pair of adjacent objects has disjoint building-block supports. -/
def IsSupportSeparating {m N : ℕ} (α : Fin N → (Fin m → ℕ)) (G : SimpleGraph (Fin N)) : Prop :=
  ∀ i j : Fin N, G.Adj i j → Disjoint (Function.support (α i)) (Function.support (α j))

/-- Definitional unfolding of `IsSupportSeparating`. -/
theorem isSupportSeparating_def {m N : ℕ} (α : Fin N → (Fin m → ℕ))
    (G : SimpleGraph (Fin N)) :
    IsSupportSeparating α G ↔
      ∀ i j : Fin N, G.Adj i j → Disjoint (Function.support (α i)) (Function.support (α j)) :=
  Iff.rfl

/-- The non-proportionality compatibility graph on `Fin N`: two distinct indices `i ≠ j` are
adjacent if and only if no positive natural numbers `a, b` satisfy `a • α i = b • α j`. -/
def nonpropGraph {m N : ℕ} (α : Fin N → (Fin m → ℕ)) : SimpleGraph (Fin N) where
  Adj i j := i ≠ j ∧ ¬ ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ a • α i = b • α j
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, fun ⟨a, b, ha, hb, hab⟩ ↦ h.2 ⟨b, a, hb, ha, hab.symm⟩⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Adjacency characterization for `nonpropGraph`. -/
@[simp, grind =] theorem nonpropGraph_adj {m N : ℕ} (α : Fin N → (Fin m → ℕ)) (i j : Fin N) :
    (nonpropGraph α).Adj i j ↔
      i ≠ j ∧ ¬ ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ a • α i = b • α j := Iff.rfl

/-- If every composition `α j` is nonzero and `G` is support-separating, then every compatibility
clique `I` is independent in `toricMatroid α`. -/
theorem toricMatroid_indep_of_isClique {m N : ℕ} {α : Fin N → (Fin m → ℕ)}
    {G : SimpleGraph (Fin N)} (hα : ∀ j, α j ≠ 0) (hsep : IsSupportSeparating α G)
    {I : Set (Fin N)} (hI : G.IsClique I) : (toricMatroid α).Indep I := by
  classical
  rw [toricMatroid_indep_iff, Fintype.linearIndependent_iff]
  intro g hsum j
  obtain ⟨i₀, hi₀⟩ : ∃ i₀ : Fin m, α j.1 i₀ ≠ 0 := by
    by_contra! hall; exact hα j.1 (funext hall)
  have hsum_i₀ := congrFun hsum i₀
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hsum_i₀
  have hsingle : (∑ k : I, g k * (α k.1 i₀ : ℚ)) = g j * (α j.1 i₀ : ℚ) := by
    refine Finset.sum_eq_single j (fun k _ hkj ↦ ?_) (fun h ↦ (h (Finset.mem_univ j)).elim)
    have hne : j.1 ≠ k.1 := fun heq ↦ hkj (Subtype.ext heq).symm
    have hdisj := hsep j.1 k.1 (hI j.2 k.2 hne)
    have hnot : i₀ ∉ Function.support (α k.1) :=
      Set.disjoint_left.1 hdisj (Function.mem_support.2 hi₀)
    have hk0 : α k.1 i₀ = 0 := not_not.1 (by simpa [Function.mem_support] using hnot)
    simp [hk0]
  rw [hsingle, mul_eq_zero, Nat.cast_eq_zero] at hsum_i₀
  exact hsum_i₀.resolve_right hi₀

/-- Every finite clique in a support-separating compatibility graph on nonzero compositions has size
at most `(toricMatroid α).rank`. -/
theorem clique_card_le_toricMatroid_rank {m N : ℕ} {α : Fin N → (Fin m → ℕ)}
    {G : SimpleGraph (Fin N)} (hα : ∀ j, α j ≠ 0) (hsep : IsSupportSeparating α G)
    {s : Finset (Fin N)} (hs : G.IsClique (s : Set (Fin N))) :
    s.card ≤ (toricMatroid α).rank := by
  have hind := toricMatroid_indep_of_isClique hα hsep hs
  have hcard : s.card = (toricMatroid α).rk (s : Set (Fin N)) := by
    rw [hind.rk_eq_ncard, Set.ncard_coe_finset]
  rw [hcard]
  exact (toricMatroid α).rk_le_rank (s : Set (Fin N))

/-- Every clique set in a support-separating compatibility graph on nonzero compositions has `ncard`
at most `(toricMatroid α).rank`. -/
theorem clique_ncard_le_toricMatroid_rank {m N : ℕ} {α : Fin N → (Fin m → ℕ)}
    {G : SimpleGraph (Fin N)} (hα : ∀ j, α j ≠ 0) (hsep : IsSupportSeparating α G)
    {I : Set (Fin N)} (hI : G.IsClique I) :
    I.ncard ≤ (toricMatroid α).rank := by
  have hind := toricMatroid_indep_of_isClique hα hsep hI
  rw [← hind.rk_eq_ncard]
  exact (toricMatroid α).rk_le_rank I

/-- Under nonzero compositions and support separation, the clique number `ω(G)` is bounded above
by the rank of `toricMatroid α`. -/
theorem cliqueNum_le_toricMatroid_rank {m N : ℕ} {α : Fin N → (Fin m → ℕ)}
    {G : SimpleGraph (Fin N)} (hα : ∀ j, α j ≠ 0) (hsep : IsSupportSeparating α G) :
    G.cliqueNum ≤ (toricMatroid α).rank := by
  obtain ⟨s, hs⟩ := G.exists_isNClique_cliqueNum
  rw [← hs.card_eq]
  exact clique_card_le_toricMatroid_rank hα hsep hs.isClique

private lemma pair_indep_toricMatroid_iff_nonprop_aux {m N : ℕ} {α : Fin N → (Fin m → ℕ)}
    (hα : ∀ j, α j ≠ 0) {i j : Fin N} (hne : i ≠ j) :
    (toricMatroid α).Indep {i, j} ↔ (nonpropGraph α).Adj i j := by
  classical
  let e : Bool ≃ ({i, j} : Set (Fin N)) :=
    { toFun := fun b ↦ if b then ⟨i, Set.mem_insert i {j}⟩ else
        ⟨j, Set.mem_insert_of_mem i rfl⟩
      invFun := fun x ↦ decide (x.1 = i)
      left_inv := fun b ↦ by cases b <;> simp [hne.symm]
      right_inv := fun x ↦ by
        rcases x with ⟨y, rfl | rfl⟩
        · simp
        · simp [hne.symm] }
  let v : Fin N → (Fin m → ℚ) := fun k r ↦ (α k r : ℚ)
  have hcomp : (fun x : ({i, j} : Set (Fin N)) ↦ fun r : Fin m ↦ (α x r : ℚ)) ∘ e =
      fun b : Bool ↦ if b then v i else v j := by
    ext b r; cases b <;> simp [e, v]
  have hli_iff : (toricMatroid α).Indep {i, j} ↔
      LinearIndependent ℚ (fun b : Bool ↦ if b then v i else v j) := by
    rw [toricMatroid_indep_iff, ← linearIndependent_equiv e, hcomp]
  rw [hli_iff, nonpropGraph_adj, and_iff_right hne]
  constructor
  · rintro hli ⟨a, b, ha, hb, hab⟩
    let g : Bool → ℚ := fun t ↦ if t then (a : ℚ) else -(b : ℚ)
    have hsum : ∑ t : Bool, g t • (if t then v i else v j) = 0 := by
      rw [Fintype.sum_bool]
      ext r
      have hr : (a : ℚ) * (α i r : ℚ) = (b : ℚ) * (α j r : ℚ) := by
        exact_mod_cast congrFun hab r
      simp [g, v, hr]
    have h0 := Fintype.linearIndependent_iff.1 hli g hsum true
    simp only [g, ↓reduceIte, Nat.cast_eq_zero] at h0
    omega
  · intro hnp
    by_contra hli
    rw [Fintype.not_linearIndependent_iff] at hli
    obtain ⟨g, hsum, b₀, hb₀⟩ := hli
    rw [Fintype.sum_bool] at hsum
    have hpq : g true ≠ 0 ∧ g false ≠ 0 := by
      have hi_nz : v i ≠ 0 := fun h ↦ hα i (funext fun r ↦ by simpa [v] using congrFun h r)
      have hj_nz : v j ≠ 0 := fun h ↦ hα j (funext fun r ↦ by simpa [v] using congrFun h r)
      constructor
      · intro hpt
        have hqt : g false ≠ 0 := by cases b₀ <;> simp_all
        rw [hpt, zero_smul, zero_add, smul_eq_zero] at hsum
        exact hj_nz (hsum.resolve_left hqt)
      · intro hqf
        have hpt : g true ≠ 0 := by cases b₀ <;> simp_all
        rw [hqf, zero_smul, add_zero, smul_eq_zero] at hsum
        exact hi_nz (hsum.resolve_left hpt)
    have hpos_pair : ∃ x y : ℚ, 0 < x ∧ 0 < y ∧ x • v i = y • v j := by
      obtain ⟨r₀, hr₀⟩ : ∃ r₀ : Fin m, α i r₀ ≠ 0 := by
        by_contra! hall; exact hα i (funext hall)
      have hr₀q : (0 : ℚ) < v i r₀ := Nat.cast_pos.2 (Nat.pos_of_ne_zero hr₀)
      have hev := congrFun hsum r₀
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, ↓reduceIte,
        Bool.false_eq_true] at hev
      have hj_nn : (0 : ℚ) ≤ v j r₀ := Nat.cast_nonneg _
      rcases lt_or_gt_of_ne hpq.1 with hp_neg | hp_pos
      · have hq_pos : 0 < g false := by
          by_contra! hq_le
          have h1 : g true * v i r₀ < 0 := mul_neg_of_neg_of_pos hp_neg hr₀q
          have h2 : g false * v j r₀ ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hq_le hj_nn
          linarith
        refine ⟨-g true, g false, neg_pos.2 hp_neg, hq_pos, ?_⟩
        ext r
        have hr := congrFun hsum r
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, ↓reduceIte,
          Bool.false_eq_true] at hr ⊢
        linarith
      · have hq_neg : g false < 0 := by
          by_contra! hq_ge
          have h1 : 0 < g true * v i r₀ := mul_pos hp_pos hr₀q
          have h2 : 0 ≤ g false * v j r₀ := mul_nonneg hq_ge hj_nn
          linarith
        refine ⟨g true, -g false, hp_pos, neg_pos.2 hq_neg, ?_⟩
        ext r
        have hr := congrFun hsum r
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, ↓reduceIte,
          Bool.false_eq_true] at hr ⊢
        linarith
    obtain ⟨x, y, hx, hy, hxy⟩ := hpos_pair
    have hxnum : 0 < x.num := Rat.num_pos.2 hx
    have hynum : 0 < y.num := Rat.num_pos.2 hy
    let a : ℕ := x.num.toNat * y.den
    let b : ℕ := y.num.toNat * x.den
    refine hnp ⟨a, b, Nat.mul_pos (Int.lt_toNat.2 hxnum) y.pos,
      Nat.mul_pos (Int.lt_toNat.2 hynum) x.pos, funext fun r ↦ ?_⟩
    have hxyr := congrFun hxy r
    simp only [Pi.smul_apply, smul_eq_mul, v] at hxyr
    have hxq : x = (x.num.toNat : ℚ) / (x.den : ℚ) := by
      conv_lhs => rw [← Rat.num_div_den x, ← Int.toNat_of_nonneg hxnum.le, Int.cast_natCast]
    have hyq : y = (y.num.toNat : ℚ) / (y.den : ℚ) := by
      conv_lhs => rw [← Rat.num_div_den y, ← Int.toNat_of_nonneg hynum.le, Int.cast_natCast]
    have hxden : (x.den : ℚ) ≠ 0 := Nat.cast_ne_zero.2 x.pos.ne'
    have hyden : (y.den : ℚ) ≠ 0 := Nat.cast_ne_zero.2 y.pos.ne'
    rw [hxq, hyq, div_mul_eq_mul_div, div_mul_eq_mul_div, div_eq_div_iff hxden hyden] at hxyr
    exact Nat.cast_injective (show ((a * α i r : ℕ) : ℚ) = ((b * α j r : ℕ) : ℚ) by
      simp only [a, b, Nat.cast_mul]; linarith)

/-- For nonzero compositions, a distinct pair `{i, j}` is independent in `toricMatroid α` if and
only if `i` and `j` are adjacent in `nonpropGraph α`. -/
theorem toricMatroid_indep_pair_iff_nonpropGraph {m N : ℕ} {α : Fin N → (Fin m → ℕ)}
    (hα : ∀ j, α j ≠ 0) {i j : Fin N} (hne : i ≠ j) :
    (toricMatroid α).Indep {i, j} ↔ (nonpropGraph α).Adj i j :=
  pair_indep_toricMatroid_iff_nonprop_aux hα hne

/-- Sharp characterization of compatibility-clique equality with the toric matroid: assuming all
compositions are nonzero, the clique complex of `G` equals the independent sets of `toricMatroid α`
if and only if `toricMatroid α` is a unit-capacity partition matroid and `G = nonpropGraph α`. -/
theorem toricCompat_clique_eq_indep_iff {m N : ℕ} {α : Fin N → (Fin m → ℕ)}
    {G : SimpleGraph (Fin N)} (hα : ∀ j, α j ≠ 0) :
    {I : Set (Fin N) | G.IsClique I} = {I | (toricMatroid α).Indep I} ↔
      (toricMatroid α).IsUnitPartitionMatroid ∧ G = nonpropGraph α := by
  let M := toricMatroid α
  have hL : M.Loopless := (toricMatroid_loopless_iff α).2 hα
  constructor
  · intro hEq
    have hiff : ∀ I : Set (Fin N), G.IsClique I ↔ M.Indep I := fun I ↦ Set.ext_iff.1 hEq I
    have hG : G = nonpropGraph α := by
      ext i j
      by_cases hij : i = j
      · subst hij; simp
      · have hpair : G.IsClique {i, j} ↔ G.Adj i j := by simp [hij]
        rw [← hpair, hiff {i, j}, toricMatroid_indep_pair_iff_nonpropGraph hα hij]
    refine ⟨?_, hG⟩
    let S : Set (Set (Fin N)) := Set.range fun j : Fin N ↦ M.closure {j}
    have hS : S.PairwiseDisjoint id := by
      rintro _ ⟨j₁, rfl⟩ _ ⟨j₂, rfl⟩ hne
      refine Set.disjoint_left.2 fun z hz₁ hz₂ ↦ hne ?_
      have hnz : M.IsNonloop z := M.isNonloop_of_loopless (Set.mem_univ z)
      exact (hnz.closure_eq_of_mem_closure hz₁).symm.trans (hnz.closure_eq_of_mem_closure hz₂)
    have hsub : ∀ B ∈ S, B ⊆ M.E := fun _ _ ↦ Set.subset_univ _
    have hcov : ⋃₀ S = M.E := by
      ext j
      simp only [Set.mem_sUnion, S, Set.mem_range]
      exact ⟨fun _ ↦ Set.mem_univ j, fun _ ↦ ⟨M.closure {j}, ⟨j, rfl⟩,
        M.mem_closure_self j (Set.mem_univ j)⟩⟩
    refine ⟨S, hS, hsub, hcov, Matroid.ext_indep rfl fun I _ ↦ ?_⟩
    have hcov' : M.E ⊆ ⋃ B : S, B.1 := by rw [← Set.sUnion_eq_iUnion, hcov]
    rw [Matroid.partitionMatroid_indep_iff_of_subset hcov',
      and_iff_right (show I ⊆ M.E from Set.subset_univ I)]
    constructor
    · rintro hI ⟨B, j, rfl⟩
      rw [Nat.cast_one, Set.encard_le_one_iff]
      intro a b ⟨haI, haB⟩ ⟨hbI, hbB⟩
      by_contra hne
      have ha_nl : M.IsNonloop a := M.isNonloop_of_loopless (Set.mem_univ a)
      have hb_nl : M.IsNonloop b := M.isNonloop_of_loopless (Set.mem_univ b)
      have hcl : M.closure {a} = M.closure {b} :=
        (ha_nl.closure_eq_of_mem_closure haB).trans (hb_nl.closure_eq_of_mem_closure hbB).symm
      rcases (ha_nl.closure_eq_closure_iff_eq_or_dep hb_nl).1 hcl with rfl | hdep
      · exact hne rfl
      · exact hdep (hI.subset (Set.pair_subset haI hbI))
    · intro hcap
      rw [← hiff]
      intro a ha b hb hne
      have ha_nl : M.IsNonloop a := M.isNonloop_of_loopless (Set.mem_univ a)
      have hb_nl : M.IsNonloop b := M.isNonloop_of_loopless (Set.mem_univ b)
      have hcl_ne : M.closure {a} ≠ M.closure {b} := by
        intro hcl
        have haM : a ∈ I ∩ M.closure {a} := ⟨ha, M.mem_closure_self a (Set.mem_univ a)⟩
        have hbM : b ∈ I ∩ M.closure {a} :=
          ⟨hb, hcl ▸ M.mem_closure_self b (Set.mem_univ b)⟩
        have hle1 : (I ∩ M.closure {a}).encard ≤ 1 := by
          simpa using hcap ⟨M.closure {a}, a, rfl⟩
        exact hne (Set.encard_le_one_iff.1 hle1 a b haM hbM)
      have hind_ab : M.Indep {a, b} := by
        by_contra hdep
        exact hcl_ne ((ha_nl.closure_eq_closure_iff_eq_or_dep hb_nl).2 (Or.inr hdep))
      exact ((hiff {a, b}).2 hind_ab) (Set.mem_insert a {b}) (Set.mem_insert_of_mem a rfl) hne
  · rintro ⟨⟨S, hS, hsub, hcov, hMeq⟩, rfl⟩
    ext I
    have hcov' : M.E ⊆ ⋃ B : S, B.1 := by rw [← Set.sUnion_eq_iUnion, hcov]
    have hpart : M.Indep I ↔ ∀ B : S, (I ∩ B.1).encard ≤ 1 := by
      dsimp only [M]
      conv_lhs => rw [hMeq]
      rw [Matroid.partitionMatroid_indep_iff_of_subset hcov',
        and_iff_right (show I ⊆ (toricMatroid α).E from Set.subset_univ I)]
      simp only [Nat.cast_one]
    rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, SimpleGraph.isClique_iff, hpart]
    constructor
    · intro hcli B
      rw [Set.encard_le_one_iff]
      intro a b ⟨haI, haB⟩ ⟨hbI, hbB⟩
      by_contra hne
      have hind_ab : M.Indep {a, b} :=
        (toricMatroid_indep_pair_iff_nonpropGraph hα hne).2 (hcli haI hbI hne)
      dsimp only [M] at hind_ab
      rw [hMeq, Matroid.partitionMatroid_indep_iff_of_subset hcov'] at hind_ab
      have hle1 : ({a, b} ∩ B.1).encard ≤ 1 := by simpa using hind_ab.2 B
      exact hne (Set.encard_le_one_iff.1 hle1 a b
        ⟨Set.mem_insert a {b}, haB⟩ ⟨Set.mem_insert_of_mem a rfl, hbB⟩)
    · intro hcap a ha b hb hne
      rw [← toricMatroid_indep_pair_iff_nonpropGraph hα hne]
      change M.Indep {a, b}
      dsimp only [M]
      rw [hMeq, Matroid.partitionMatroid_indep_iff_of_subset hcov']
      refine ⟨Set.subset_univ _, fun B ↦ ?_⟩
      exact (Set.encard_le_encard (Set.inter_subset_inter_left B.1
        (Set.pair_subset ha hb))).trans (by simpa using hcap B)

end Compatibility

/-! ### 5. Non-Vacuity Benchmarks and Sharpness Witnesses -/

section Benchmarks

private theorem wordAlpha_ne_zero : ∀ j : Fin 4, (wordComp ∘ wordEnsemble) j ≠ 0 := by
  intro j h0
  fin_cases j
  · exact absurd (congrFun h0 0) (by decide)
  · exact absurd (congrFun h0 1) (by decide)
  · exact absurd (congrFun h0 0) (by decide)
  · exact absurd (congrFun h0 0) (by decide)

theorem toricMatroid_wordAlpha_loopless :
    (toricMatroid (wordComp ∘ wordEnsemble)).Loopless :=
  (toricMatroid_loopless_iff _).2 wordAlpha_ne_zero

theorem toricMatroid_wordAlpha_indep_zero_one :
    (toricMatroid (wordComp ∘ wordEnsemble)).Indep {0, 1} := by
  rw [toricMatroid_indep_iff, Fintype.linearIndependent_iff]
  intro g hsum x
  have h0 := congrFun hsum 0
  have h1 := congrFun hsum 1
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h0 h1
  have hpair : (Finset.univ : Finset ({0, 1} : Set (Fin 4))) =
      {⟨0, Set.mem_insert 0 {1}⟩, ⟨1, Set.mem_insert_of_mem 0 rfl⟩} := by
    ext ⟨y, hy⟩; rcases hy with rfl | rfl <;> simp
  rw [hpair, Finset.sum_pair (by decide)] at h0 h1
  have c00 : (wordComp ∘ wordEnsemble) 0 0 = 2 := by decide
  have c01 : (wordComp ∘ wordEnsemble) 0 1 = 0 := by decide
  have c10 : (wordComp ∘ wordEnsemble) 1 0 = 0 := by decide
  have c11 : (wordComp ∘ wordEnsemble) 1 1 = 2 := by decide
  rw [c00, c10] at h0; rw [c01, c11] at h1
  norm_num at h0 h1
  rcases x with ⟨y, hy⟩
  rcases hy with rfl | rfl <;> linarith

theorem toricMatroid_wordAlpha_rank :
    (toricMatroid (wordComp ∘ wordEnsemble)).rank = 2 := by
  refine le_antisymm (toricMatroid_rank_le _) ?_
  have hrk : (toricMatroid (wordComp ∘ wordEnsemble)).rk {0, 1} = 2 := by
    rw [toricMatroid_wordAlpha_indep_zero_one.rk_eq_ncard, Set.ncard_pair (by decide)]
  exact hrk.symm.trans_le ((toricMatroid (wordComp ∘ wordEnsemble)).rk_le_rank {0, 1})

theorem blockMatroid_wordAlpha_rank :
    (blockMatroid (wordComp ∘ wordEnsemble)).rank = 2 := by
  rw [blockMatroid_rank_eq_toricMatroid_rank, toricMatroid_wordAlpha_rank]

theorem finrank_ker_wordAlpha_transpose :
    Module.finrank ℚ
      (LinearMap.ker ((compositionMatrixRat (wordComp ∘ wordEnsemble))ᵀ).mulVecLin) = 0 := by
  rw [finrank_ker_transpose_eq_sub, blockMatroid_wordAlpha_rank]

theorem toricMatroid_wordAlpha_not_isColoop (j : Fin 4) :
    ¬ (toricMatroid (wordComp ∘ wordEnsemble)).IsColoop j := by
  rw [Matroid.isColoop_iff_notMem_closure_compl (Set.mem_univ j), not_not, toricMatroid_def,
    Matroid.mem_vectorMatroid_closure_iff, Matroid.vectorMatroid_ground]
  refine ⟨Set.mem_univ j, ?_⟩
  let v : Fin 4 → (Fin 2 → ℚ) := fun k i ↦ ((wordComp ∘ wordEnsemble) k i : ℚ)
  have hv0 : v 0 = ![2, 0] := by ext i; fin_cases i <;> decide
  have hv1 : v 1 = ![0, 2] := by ext i; fin_cases i <;> decide
  have hv2 : v 2 = ![1, 1] := by ext i; fin_cases i <;> decide
  have hv3 : v 3 = ![1, 1] := by ext i; fin_cases i <;> decide
  have hmem (k : Fin 4) (hk : k ≠ j) :
      v k ∈ Submodule.span ℚ (v '' ((Set.univ \ {j}) ∩ Set.univ)) :=
    Submodule.subset_span ⟨k, ⟨⟨Set.mem_univ k, hk⟩, Set.mem_univ k⟩, rfl⟩
  fin_cases j
  · change v 0 ∈ Submodule.span ℚ (v '' ((Set.univ \ {0}) ∩ Set.univ))
    have hlin : v 0 = (2 : ℚ) • v 2 - v 1 := by
      rw [hv0, hv1, hv2]; ext i; fin_cases i <;> norm_num
    rw [hlin]
    exact Submodule.sub_mem _ (Submodule.smul_mem _ _ (hmem 2 (by decide))) (hmem 1 (by decide))
  · change v 1 ∈ Submodule.span ℚ (v '' ((Set.univ \ {1}) ∩ Set.univ))
    have hlin : v 1 = (2 : ℚ) • v 2 - v 0 := by
      rw [hv0, hv1, hv2]; ext i; fin_cases i <;> norm_num
    rw [hlin]
    exact Submodule.sub_mem _ (Submodule.smul_mem _ _ (hmem 2 (by decide))) (hmem 0 (by decide))
  · change v 2 ∈ Submodule.span ℚ (v '' ((Set.univ \ {2}) ∩ Set.univ))
    rw [show v 2 = v 3 from hv2.trans hv3.symm]; exact hmem 3 (by decide)
  · change v 3 ∈ Submodule.span ℚ (v '' ((Set.univ \ {3}) ∩ Set.univ))
    rw [show v 3 = v 2 from hv3.trans hv2.symm]; exact hmem 2 (by decide)

/-- Standard coordinate ensemble `![ ![1, 0], ![0, 1] ]` with two essential blocks (coloops). -/
def basisTwoBlocks : Fin 2 → (Fin 2 → ℕ) := ![![1, 0], ![0, 1]]

theorem basisTwoBlocks_blockMatroid_rank : (blockMatroid basisTwoBlocks).rank = 2 := by
  have hind : (blockMatroid basisTwoBlocks).Indep Set.univ := by
    rw [blockMatroid_indep_iff, Fintype.linearIndependent_iff]
    intro g hsum x
    have hi := congrFun hsum x.1
    simp only [Finset.sum_apply, Pi.smul_apply, Matrix.row_apply, compositionMatrixRat_apply,
      smul_eq_mul, Pi.zero_apply] at hi
    have huniv : (Finset.univ : Finset (Set.univ : Set (Fin 2))) =
        {⟨0, trivial⟩, ⟨1, trivial⟩} := by ext ⟨y, _⟩; fin_cases y <;> simp
    rw [huniv, Finset.sum_pair (by decide)] at hi
    fin_cases x <;> simp [basisTwoBlocks] at hi ⊢ <;> linarith
  refine le_antisymm
    (by rw [blockMatroid_rank_eq]; exact (compositionMatrixRat _).rank_le_height) ?_
  have hrk : (blockMatroid basisTwoBlocks).rk (blockMatroid basisTwoBlocks).E = 2 := by
    rw [blockMatroid_ground, hind.rk_eq_ncard, Set.ncard_univ, Nat.card_fin]
  rw [Matroid.rk_ground] at hrk
  exact hrk.ge

theorem basisTwoBlocks_isColoop (b : Fin 2) : (blockMatroid basisTwoBlocks).IsColoop b := by
  rw [← blockMatroid_deleteElem_rank_lt_iff, basisTwoBlocks_blockMatroid_rank]
  have hle : ((blockMatroid basisTwoBlocks) ＼ {b}).rank ≤ 1 := by
    rw [blockMatroid_delete_eq_restrict, blockMatroid_restrict_rank_eq_rk]
    refine ((blockMatroid basisTwoBlocks).rk_le_ncard (Set.toFinite _)).trans_eq ?_
    rw [Set.ncard_sdiff (Set.subset_univ _), Set.ncard_univ, Nat.card_fin, Set.ncard_singleton]
  omega

theorem basisTwoBlocks_delete_zero_rank :
    ((blockMatroid basisTwoBlocks) ＼ {0}).rank = 1 := by
  have h := blockMatroid_deleteElem_rank_add_one_of_isColoop (basisTwoBlocks_isColoop 0)
  rw [basisTwoBlocks_blockMatroid_rank] at h
  omega

/-- Coupled single-object ensemble `![ ![1, 1] ]` on two building blocks: `blockMatroid` has
rank `1` and no coloops, yet restricting to `∅` drops rank to `0` because `{0, 1}` is a
non-singleton cocircuit. -/
def coupledPairBlocks : Fin 1 → (Fin 2 → ℕ) := ![![1, 1]]

theorem coupledPairBlocks_blockMatroid_rank : (blockMatroid coupledPairBlocks).rank = 1 := by
  have hind0 : (blockMatroid coupledPairBlocks).Indep {0} := by
    rw [blockMatroid_indep_iff, Fintype.linearIndependent_iff]
    intro g hsum x
    have h0 := congrFun hsum 0
    have hpair : (Finset.univ : Finset ({0} : Set (Fin 2))) = {⟨0, rfl⟩} := by
      ext ⟨y, hy⟩; simp [show y = 0 from hy]
    simp only [Finset.sum_apply, Pi.smul_apply, Matrix.row_apply, compositionMatrixRat_apply,
      smul_eq_mul, Pi.zero_apply, hpair, Finset.sum_singleton, coupledPairBlocks,
      Matrix.cons_val_zero, Nat.cast_one, mul_one] at h0
    have hx : x = ⟨0, rfl⟩ := Subtype.ext x.2
    rw [hx, h0]
  have hle : (blockMatroid coupledPairBlocks).rank ≤ 1 := by
    rw [blockMatroid_rank_eq]; exact (compositionMatrixRat coupledPairBlocks).rank_le_width
  have hrk : (blockMatroid coupledPairBlocks).rk {0} = 1 := by
    rw [hind0.rk_eq_ncard, Set.ncard_singleton]
  exact le_antisymm hle (hrk.symm.trans_le ((blockMatroid coupledPairBlocks).rk_le_rank {0}))

theorem coupledPairBlocks_not_isColoop (b : Fin 2) :
    ¬ (blockMatroid coupledPairBlocks).IsColoop b := by
  rw [Matroid.isColoop_iff_notMem_closure_compl (Set.mem_univ b), not_not, blockMatroid_def,
    Matroid.mem_vectorMatroid_closure_iff, Matroid.vectorMatroid_ground]
  refine ⟨Set.mem_univ b, ?_⟩
  let b' : Fin 2 := if b = 0 then 1 else 0
  have hne : b' ≠ b := by fin_cases b <;> decide
  have hrow : (compositionMatrixRat coupledPairBlocks).row b =
      (compositionMatrixRat coupledPairBlocks).row b' := by
    ext j; fin_cases j; fin_cases b <;> simp [b', coupledPairBlocks]
  rw [hrow]
  exact Submodule.subset_span ⟨b', ⟨⟨Set.mem_univ b', hne⟩, Set.mem_univ b'⟩, rfl⟩

theorem coupledPairBlocks_drop_no_coloop :
    (∀ b ∈ Set.univ \ (∅ : Set (Fin 2)), ¬ (blockMatroid coupledPairBlocks).IsColoop b) ∧
      ((blockMatroid coupledPairBlocks) ↾ ∅).rank < (blockMatroid coupledPairBlocks).rank := by
  refine ⟨fun b _ ↦ coupledPairBlocks_not_isColoop b, ?_⟩
  rw [blockMatroid_restrict_rank_eq_rk, Matroid.rk_empty, coupledPairBlocks_blockMatroid_rank]
  decide

/-- Nontrivial unit-capacity partition matroid benchmark with two parallel classes `{0, 1}` and
`{2}` over `Fin 2`. -/
def unitPartBlocks : Fin 3 → (Fin 2 → ℕ) := ![![1, 0], ![2, 0], ![0, 1]]

private theorem unitPartBlocks_ne_zero : ∀ j : Fin 3, unitPartBlocks j ≠ 0 := by
  intro j h0; fin_cases j
  · exact absurd (congrFun h0 0) (by decide)
  · exact absurd (congrFun h0 0) (by decide)
  · exact absurd (congrFun h0 1) (by decide)

theorem unitPartBlocks_isSupportSeparating :
    IsSupportSeparating unitPartBlocks (nonpropGraph unitPartBlocks) := by
  intro i j hadj
  rw [nonpropGraph_adj] at hadj
  fin_cases i <;> fin_cases j
  · exact (hadj.1 rfl).elim
  · exact absurd ⟨2, 1, by decide, by decide, by ext r; fin_cases r <;> decide⟩ hadj.2
  · exact Set.disjoint_left.2 fun r hr₁ hr₂ ↦ by fin_cases r <;> simp_all [unitPartBlocks]
  · exact absurd ⟨1, 2, by decide, by decide, by ext r; fin_cases r <;> decide⟩ hadj.2
  · exact (hadj.1 rfl).elim
  · exact Set.disjoint_left.2 fun r hr₁ hr₂ ↦ by fin_cases r <;> simp_all [unitPartBlocks]
  · exact Set.disjoint_left.2 fun r hr₁ hr₂ ↦ by fin_cases r <;> simp_all [unitPartBlocks]
  · exact Set.disjoint_left.2 fun r hr₁ hr₂ ↦ by fin_cases r <;> simp_all [unitPartBlocks]
  · exact (hadj.1 rfl).elim

theorem unitPartBlocks_toricCompat :
    (toricMatroid unitPartBlocks).IsUnitPartitionMatroid ∧
      {I : Set (Fin 3) | (nonpropGraph unitPartBlocks).IsClique I} =
        {I | (toricMatroid unitPartBlocks).Indep I} ∧
      (nonpropGraph unitPartBlocks).cliqueNum = 2 ∧
      (toricMatroid unitPartBlocks).rank = 2 := by
  have hadj02 : (nonpropGraph unitPartBlocks).Adj 0 2 := by
    rw [nonpropGraph_adj]
    refine ⟨by decide, fun ⟨a, b, ha, _, hab⟩ ↦ ?_⟩
    have h0 := congrFun hab 0
    have u00 : unitPartBlocks 0 0 = 1 := rfl
    have u20 : unitPartBlocks 2 0 = 0 := rfl
    simp only [Pi.smul_apply, smul_eq_mul, u00, u20, mul_one, mul_zero] at h0
    omega
  have hadj12 : (nonpropGraph unitPartBlocks).Adj 1 2 := by
    rw [nonpropGraph_adj]
    refine ⟨by decide, fun ⟨a, b, ha, _, hab⟩ ↦ ?_⟩
    have h0 := congrFun hab 0
    have u10 : unitPartBlocks 1 0 = 2 := rfl
    have u20 : unitPartBlocks 2 0 = 0 := rfl
    simp only [Pi.smul_apply, smul_eq_mul, u10, u20, mul_zero] at h0
    omega
  have hcli02 : (nonpropGraph unitPartBlocks).IsClique ({0, 2} : Set (Fin 3)) :=
    SimpleGraph.isClique_pair.2 fun _ ↦ hadj02
  have hcli12 : (nonpropGraph unitPartBlocks).IsClique ({1, 2} : Set (Fin 3)) :=
    SimpleGraph.isClique_pair.2 fun _ ↦ hadj12
  have hind02 : (toricMatroid unitPartBlocks).Indep {0, 2} :=
    toricMatroid_indep_of_isClique unitPartBlocks_ne_zero unitPartBlocks_isSupportSeparating hcli02
  have hind12 : (toricMatroid unitPartBlocks).Indep {1, 2} :=
    toricMatroid_indep_of_isClique unitPartBlocks_ne_zero unitPartBlocks_isSupportSeparating hcli12
  have hdep01 : ¬ (toricMatroid unitPartBlocks).Indep {0, 1} := by
    rw [toricMatroid_indep_pair_iff_nonpropGraph unitPartBlocks_ne_zero (by decide),
      nonpropGraph_adj]
    rintro ⟨_, h⟩
    exact h ⟨2, 1, by decide, by decide, by ext r; fin_cases r <;> decide⟩
  have hunit : (toricMatroid unitPartBlocks).IsUnitPartitionMatroid := by
    let S : Set (Set (Fin 3)) := {{0, 1}, {2}}
    have hS : S.PairwiseDisjoint id := by
      intro x hx y hy hne
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
      · exact (hne rfl).elim
      · exact Set.disjoint_left.2 fun z hz₁ hz₂ ↦ by simp_all
      · exact Set.disjoint_left.2 fun z hz₁ hz₂ ↦ by simp_all
      · exact (hne rfl).elim
    have hsub : ∀ B ∈ S, B ⊆ (toricMatroid unitPartBlocks).E := fun _ _ ↦ Set.subset_univ _
    have hcov : ⋃₀ S = (toricMatroid unitPartBlocks).E := by
      ext j
      simp only [Set.mem_sUnion, S, toricMatroid_ground, Set.mem_univ, iff_true]
      fin_cases j
      · exact ⟨{0, 1}, Or.inl rfl, by simp⟩
      · exact ⟨{0, 1}, Or.inl rfl, by simp⟩
      · exact ⟨{2}, Or.inr rfl, by simp⟩
    have hcov' : (toricMatroid unitPartBlocks).E ⊆ ⋃ B : S, B.1 := by
      rw [← Set.sUnion_eq_iUnion, hcov]
    refine ⟨S, hS, hsub, hcov, Matroid.ext_indep rfl fun I _ ↦ ?_⟩
    rw [Matroid.partitionMatroid_indep_iff_of_subset hcov', toricMatroid_ground,
      and_iff_right (Set.subset_univ I)]
    constructor
    · intro hI B
      simp only [Nat.cast_one]
      rw [Set.encard_le_one_iff]
      intro a b ⟨haI, haB⟩ ⟨hbI, hbB⟩
      rcases B.2 with hB | hB
      · rw [hB] at haB hbB
        by_contra hne
        have hsub01 : ({0, 1} : Set (Fin 3)) ⊆ I := fun z hz ↦ by
          rcases hz with rfl | rfl <;> rcases haB with rfl | rfl <;>
            rcases hbB with rfl | rfl <;> simp_all
        exact hdep01 (hI.subset hsub01)
      · rw [hB] at haB hbB; simp_all
    · intro hcap
      have h01_not : ¬ ((0 : Fin 3) ∈ I ∧ (1 : Fin 3) ∈ I) := by
        rintro ⟨h0, h1⟩
        have hle : (I ∩ ({0, 1} : Set (Fin 3))).encard ≤ 1 := by
          simpa using hcap ⟨{0, 1}, Or.inl rfl⟩
        exact absurd (Set.encard_le_one_iff.1 hle 0 1 ⟨h0, by simp⟩ ⟨h1, by simp⟩) (by decide)
      have hsub : I ⊆ {0, 2} ∨ I ⊆ {1, 2} := by
        by_cases h0 : (0 : Fin 3) ∈ I
        · exact Or.inl fun z hz ↦ by fin_cases z <;> simp_all
        · exact Or.inr fun z hz ↦ by fin_cases z <;> simp_all
      rcases hsub with h | h
      · exact hind02.subset h
      · exact hind12.subset h
  have hEq : {I : Set (Fin 3) | (nonpropGraph unitPartBlocks).IsClique I} =
      {I | (toricMatroid unitPartBlocks).Indep I} :=
    (toricCompat_clique_eq_indep_iff unitPartBlocks_ne_zero).2 ⟨hunit, rfl⟩
  have hrank : (toricMatroid unitPartBlocks).rank = 2 := by
    refine le_antisymm (toricMatroid_rank_le _) ?_
    exact (Set.ncard_pair (by decide : (0 : Fin 3) ≠ 2)).symm.trans_le
      (clique_ncard_le_toricMatroid_rank unitPartBlocks_ne_zero
        unitPartBlocks_isSupportSeparating hcli02)
  have hcliq : (nonpropGraph unitPartBlocks).cliqueNum = 2 := by
    refine le_antisymm ((cliqueNum_le_toricMatroid_rank unitPartBlocks_ne_zero
      unitPartBlocks_isSupportSeparating).trans_eq hrank) ?_
    have hcli : (nonpropGraph unitPartBlocks).IsNClique 2 ({0, 2} : Finset (Fin 3)) :=
      ⟨by rw [Finset.coe_insert, Finset.coe_singleton]; exact hcli02, Finset.card_pair (by decide)⟩
    exact hcli.card_eq.symm.trans_le hcli.isClique.card_le_cliqueNum
  exact ⟨hunit, hEq, hcliq, hrank⟩

/-- Uniform matroid `U_{2,3}` realized by `![ ![1, 0], ![0, 1], ![1, 1] ]`: a partition matroid
with capacity `2` where every pair is non-proportional yet `{0, 1, 2}` is dependent, witnessing
that `IsUnitPartitionMatroid` cannot be weakened to `IsPartitionMatroid`. -/
def u23Blocks : Fin 3 → (Fin 2 → ℕ) := ![![1, 0], ![0, 1], ![1, 1]]

private theorem u23Blocks_nonprop_top : nonpropGraph u23Blocks = ⊤ := by
  ext i j
  rw [nonpropGraph_adj, SimpleGraph.top_adj]
  refine ⟨fun h ↦ h.1, fun hne ↦ ⟨hne, fun ⟨a, b, ha, hb, hab⟩ ↦ ?_⟩⟩
  fin_cases i <;> fin_cases j
  · exact hne rfl
  · have h0 := congrFun hab 0; simp [u23Blocks] at h0; omega
  · have h1 := congrFun hab 1; simp [u23Blocks] at h1; omega
  · have h0 := congrFun hab 0; simp [u23Blocks] at h0; omega
  · exact hne rfl
  · have h0 := congrFun hab 0; simp [u23Blocks] at h0; omega
  · have h1 := congrFun hab 1; simp [u23Blocks] at h1; omega
  · have h0 := congrFun hab 0; simp [u23Blocks] at h0; omega
  · exact hne rfl

theorem u23Blocks_not_clique_eq_indep :
    (toricMatroid u23Blocks).IsPartitionMatroid ∧
      ¬ (toricMatroid u23Blocks).IsUnitPartitionMatroid ∧
      {I : Set (Fin 3) | (nonpropGraph u23Blocks).IsClique I} ≠
        {I | (toricMatroid u23Blocks).Indep I} := by
  have hne0 : ∀ j : Fin 3, u23Blocks j ≠ 0 := by
    intro j h0; fin_cases j
    · exact absurd (congrFun h0 0) (by decide)
    · exact absurd (congrFun h0 1) (by decide)
    · exact absurd (congrFun h0 0) (by decide)
  have hdep : ¬ (toricMatroid u23Blocks).Indep Set.univ := by
    rw [toricMatroid_indep_iff, Fintype.linearIndependent_iff]
    intro hli
    let g : ↥(Set.univ : Set (Fin 3)) → ℚ := fun x ↦ if x.1 = 2 then -1 else 1
    have hsum :
        ∑ x : ↥(Set.univ : Set (Fin 3)), g x • (fun r : Fin 2 ↦ (u23Blocks x.1 r : ℚ)) = 0 := by
      ext r
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
      have huniv : (Finset.univ : Finset (Set.univ : Set (Fin 3))) =
          {⟨0, trivial⟩, ⟨1, trivial⟩, ⟨2, trivial⟩} := by ext x; fin_cases x <;> simp
      rw [huniv, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
        Finset.sum_singleton]
      dsimp only
      have u00 : (u23Blocks 0 0 : ℚ) = 1 := rfl
      have u10 : (u23Blocks 1 0 : ℚ) = 0 := rfl
      have u20 : (u23Blocks 2 0 : ℚ) = 1 := rfl
      have u01 : (u23Blocks 0 1 : ℚ) = 0 := rfl
      have u11 : (u23Blocks 1 1 : ℚ) = 1 := rfl
      have u21 : (u23Blocks 2 1 : ℚ) = 1 := rfl
      fin_cases r
      · norm_num [g, u00, u10, u20]
      · norm_num [g, u01, u11, u21]
    exact absurd (hli g hsum ⟨0, trivial⟩) (by simp [g])
  have hpart : (toricMatroid u23Blocks).IsPartitionMatroid := by
    let P : Unit → Set (Fin 3) := fun _ ↦ Set.univ
    have hP : Pairwise (Function.onFun Disjoint P) := fun _ _ h ↦ (h rfl).elim
    have hcov : Set.univ ⊆ ⋃ _ : Unit, P () := fun x _ ↦ Set.mem_iUnion.mpr ⟨(), Set.mem_univ x⟩
    have heq : toricMatroid u23Blocks = Matroid.partitionMatroid Set.univ P (fun _ ↦ 2) hP := by
      refine Matroid.ext_indep rfl fun I _ ↦ ?_
      rw [Matroid.partitionMatroid_indep_iff_of_subset hcov, and_iff_right (Set.subset_univ I)]
      have hI_le : (I ∩ Set.univ).encard ≤ 2 ↔ I ≠ Set.univ := by
        rw [Set.inter_univ]
        constructor
        · intro hle huniv
          rw [huniv, Set.encard_univ, ENat.card_eq_coe_fintype_card, Fintype.card_fin] at hle
          exact absurd hle (by decide)
        · intro hne
          have hcard : I.ncard < 3 := by
            by_contra! hge
            exact hne (Set.eq_of_subset_of_ncard_le (Set.subset_univ I)
              (by simpa [Set.ncard_univ] using hge) (Set.toFinite _))
          rw [← (Set.toFinite I).cast_ncard_eq]
          exact Nat.cast_le.2 (Nat.lt_succ_iff.1 hcard)
      simp only [P, Nat.cast_ofNat, forall_const]
      rw [hI_le]
      refine ⟨fun hI huniv ↦ hdep (huniv ▸ hI), fun hne ↦ ?_⟩
      obtain ⟨a, ha⟩ : ∃ a : Fin 3, a ∉ I := by
        by_contra! hall; exact hne (Set.eq_univ_iff_forall.2 hall)
      have hind_pair {u v : Fin 3} (huv : u ≠ v) : (toricMatroid u23Blocks).Indep {u, v} := by
        rw [toricMatroid_indep_pair_iff_nonpropGraph hne0 huv, u23Blocks_nonprop_top,
          SimpleGraph.top_adj]
        exact huv
      fin_cases a
      · exact (hind_pair (by decide : (1 : Fin 3) ≠ 2)).subset fun x hx ↦ by
          fin_cases x <;> simp_all
      · exact (hind_pair (by decide : (0 : Fin 3) ≠ 2)).subset fun x hx ↦ by
          fin_cases x <;> simp_all
      · exact (hind_pair (by decide : (0 : Fin 3) ≠ 1)).subset fun x hx ↦ by
          fin_cases x <;> simp_all
    rw [heq]
    exact Matroid.isPartitionMatroid_partitionMatroid Set.univ P (fun _ ↦ 2) hP hcov
  have hneq : {I : Set (Fin 3) | (nonpropGraph u23Blocks).IsClique I} ≠
      {I | (toricMatroid u23Blocks).Indep I} := by
    intro heq
    have hcli : (nonpropGraph u23Blocks).IsClique Set.univ := by
      rw [u23Blocks_nonprop_top]; exact SimpleGraph.IsClique.top Set.univ
    exact hdep ((Set.ext_iff.1 heq Set.univ).1 hcli)
  exact ⟨hpart, fun hu ↦ hneq ((toricCompat_clique_eq_indep_iff hne0).2 ⟨hu, rfl⟩), hneq⟩

theorem wordAssemblyAlgebra_restrictBlocks_zero_benchmark :
    let ι : Fin 1 ↪ Fin 2 := ⟨fun _ ↦ 0, fun a b _ ↦ Subsingleton.elim a b⟩
    wordComp [0, 0] 1 = 0 ∧
      growthFunction (wordAssemblyAlgebra.restrictBlocks ι) 1 ≤
        growthFunction wordAssemblyAlgebra 1 := by
  intro ι
  have hcons : Constructible (wordAssemblyAlgebra.restrictBlocks ι) [0, 0] :=
    constructible_join (constructible_block _ 0) (constructible_block _ 0) (by
      rw [AssemblyAlgebra.restrictBlocks_join, AssemblyAlgebra.restrictBlocks_blocks,
        wordAssemblyAlgebra_join, wordAssemblyAlgebra_blocks, Set.mem_singleton_iff]
      rfl)
  have hzero := isCompositionMorphism_wordComp.eq_zero_of_constructible_restrictBlocks hcons
    (i := 1) (by rintro ⟨x, hx⟩; fin_cases x; exact absurd hx (by decide))
  have hfin : (reachableSet wordAssemblyAlgebra 1).Finite :=
    finite_reachableSet_of_finite_join wordAssemblyAlgebra (fun _ _ ↦ Set.finite_singleton _) 1
  exact ⟨hzero, growthFunction_restrictBlocks_le wordAssemblyAlgebra ι hfin⟩

end Benchmarks

end Papers.arxiv_2606_21363
