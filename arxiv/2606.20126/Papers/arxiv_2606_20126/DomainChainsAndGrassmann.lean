module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter Semrl, "Order embeddings of real
   matrix domains", arXiv:2606.20126, https://arxiv.org/abs/2606.20126. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_20126.RankOneAlpha
public import PaperLib.LinearAlgebra.Grassmannian.Basic

import Mathlib.Topology.Connected.PathConnected
import TauCeti.Analysis.InnerProductSpace.CourantFischer
import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Analysis.Matrix.HermitianSignature.Basic
import TauCeti.Analysis.Matrix.HermitianSignature.Continuity
import TauCeti.Analysis.Matrix.PosDef

/-!
# Matrix Domain Chains, Order-Interval Convexity in `U_A`, and Grassmann Distance

Formalization of the domain-chain, interval-containment, rank-one boundary positivity, and
Grassmannian rank-preservation lemmas in Section 3 of Peter Šemrl's paper, proved under standard
Lean axioms (generalizing the paper's standing `n ≥ 2` convention to arbitrary `n : ℕ`):

## Main declarations

* `IsIntervalChain`, `openMatrixInterval_subset_interior_Icc`, `lemma_trivialn`: every point in a
  matrix domain `U` is connected to `Z ∈ U` by a finite overlapping chain of closed matrix
  intervals `[A_j, B_j] ⊆ U` with nonempty interior overlap.
* `Icc_subset_domainU_of_le`, `lemma_uzivee`: order intervals `[X, Y]` with `X, Y ∈ U_A` and
  `X ≤ Y` (in particular `X < Y`) are contained in `U_A`.
* `lemma_frusti`: rank-one boundary invertibility and rank-`(n - 1)` condition on `B - (A + t P)`
  implies `A < B`.
* `grassmannDist`, `pairToDoubleFinEquiv`, `rowVecMap`, `blockRowSubspace`,
  `finiteGrassmannPoint`, `lemma_kinez`, `sympForm`, `IsSelfDualSubspace`, `mobiusBlockEquiv`,
  `rank_psiMat_sub_eq_of_isUnit`, `rank_psiMat_sub_eq`: Grassmannian distance `d(M, N)` on
  `Gr(n, 2n)`, canonical `[I | T]` representations, self-dual Lagrangian subspaces, and rank
  invariance `rank (ψ_A(Y) - ψ_A(X)) = rank (Y - X)` on `W_A`.

## Source correspondence

Citing `orderembedreal.tex` (`arXiv:2606.20126`, lines 733–898):
* Lines 733–734 (eigenvalue-count monotonicity): `eigenvalues₀_mono`,
  `card_pos_eigenvalues₀_le_of_le`, `card_neg_eigenvalues₀_le_of_le`.
* Lemma `\ref{trivialn}` (lines 737–749): `IsIntervalChain`, `lemma_trivialn`.
* Lemma `\ref{uzivee}` (lines 754–772, incl. eq. `\ref{puna}`): `Icc_subset_domainU_of_le`,
  `lemma_uzivee`.
* Lemma `\ref{frusti}` (lines 774–791): `lemma_frusti`.
* Lines 793–846 (Grassmann distance, `[X | Y]` equivalence, canonical `[I | T]`, self-duality)
  and Lemma `\ref{kinez}` (lines 829–834): `grassmannDist`, `blockRowSubspace`,
  `finiteGrassmannPoint`, `lemma_kinez`, `IsSelfDualSubspace`.
* Proof of Proposition `\ref{predmain}`, eq. `\ref{avavav}` (lines 877–898): `mobiusBlockEquiv`,
  `rank_psiMat_sub_eq_of_isUnit`, `rank_psiMat_sub_eq`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2606_20126

open scoped Matrix MatrixOrder Matrix.Norms.L2Operator InnerProductSpace

section IntervalChains

/-- Open matrix intervals `(C, D)` lie inside the topological interior of `[C, D]`. -/
theorem openMatrixInterval_subset_interior_Icc {n : ℕ} (C D : SymmetricMatrix n) :
    OpenMatrixInterval C D ⊆ interior (Set.Icc C D) :=
  interior_maximal (openMatrixInterval_subset_Icc C D) (isOpen_openMatrixInterval C D)

/-- A point `X` is linked to `Z` in `U` by an overlapping chain of closed matrix intervals
`[A_j, B_j] ⊆ U` (`A_j < B_j`) with nonempty interior overlap and `Z ∈ (A_0, B_0)`,
`X ∈ (A_{m-1}, B_{m-1})`. -/
@[expose] def IsIntervalChain {n : ℕ} (U : Set (SymmetricMatrix n)) (Z X : SymmetricMatrix n) :
    Prop :=
  ∃ (m : ℕ) (hm : 0 < m) (A B : Fin m → SymmetricMatrix n),
    (∀ j : Fin m,
      A j ∈ U ∧ B j ∈ U ∧ StrictlyLoewnerLT (A j) (B j) ∧ Set.Icc (A j) (B j) ⊆ U) ∧
    (∀ (j : Fin m) (hj : (j : ℕ) + 1 < m),
      (interior (Set.Icc (A j) (B j) ∩
        Set.Icc (A ⟨(j : ℕ) + 1, hj⟩) (B ⟨(j : ℕ) + 1, hj⟩))).Nonempty) ∧
    Z ∈ OpenMatrixInterval (A ⟨0, hm⟩) (B ⟨0, hm⟩) ∧
    X ∈ OpenMatrixInterval (A ⟨m - 1, Nat.sub_lt hm Nat.one_pos⟩)
      (B ⟨m - 1, Nat.sub_lt hm Nat.one_pos⟩)

/-- Definitional equality for `IsIntervalChain`. -/
theorem isIntervalChain_def {n : ℕ} (U : Set (SymmetricMatrix n)) (Z X : SymmetricMatrix n) :
    IsIntervalChain U Z X =
      (∃ (m : ℕ) (hm : 0 < m) (A B : Fin m → SymmetricMatrix n),
        (∀ j : Fin m,
          A j ∈ U ∧ B j ∈ U ∧ StrictlyLoewnerLT (A j) (B j) ∧ Set.Icc (A j) (B j) ⊆ U) ∧
        (∀ (j : Fin m) (hj : (j : ℕ) + 1 < m),
          (interior (Set.Icc (A j) (B j) ∩
            Set.Icc (A ⟨(j : ℕ) + 1, hj⟩) (B ⟨(j : ℕ) + 1, hj⟩))).Nonempty) ∧
        Z ∈ OpenMatrixInterval (A ⟨0, hm⟩) (B ⟨0, hm⟩) ∧
        X ∈ OpenMatrixInterval (A ⟨m - 1, Nat.sub_lt hm Nat.one_pos⟩)
          (B ⟨m - 1, Nat.sub_lt hm Nat.one_pos⟩)) :=
  rfl

/-- Unfolding characterization of `IsIntervalChain`. -/
@[simp, grind =]
theorem isIntervalChain_iff {n : ℕ} {U : Set (SymmetricMatrix n)} {Z X : SymmetricMatrix n} :
    IsIntervalChain U Z X ↔
      ∃ (m : ℕ) (hm : 0 < m) (A B : Fin m → SymmetricMatrix n),
        (∀ j : Fin m,
          A j ∈ U ∧ B j ∈ U ∧ StrictlyLoewnerLT (A j) (B j) ∧ Set.Icc (A j) (B j) ⊆ U) ∧
        (∀ (j : Fin m) (hj : (j : ℕ) + 1 < m),
          (interior (Set.Icc (A j) (B j) ∩
            Set.Icc (A ⟨(j : ℕ) + 1, hj⟩) (B ⟨(j : ℕ) + 1, hj⟩))).Nonempty) ∧
        Z ∈ OpenMatrixInterval (A ⟨0, hm⟩) (B ⟨0, hm⟩) ∧
        X ∈ OpenMatrixInterval (A ⟨m - 1, Nat.sub_lt hm Nat.one_pos⟩)
          (B ⟨m - 1, Nat.sub_lt hm Nat.one_pos⟩) :=
  Iff.rfl

/-- Any element `X` satisfying `IsIntervalChain U Z X` lies in `U`. -/
theorem IsIntervalChain.mem {n : ℕ} {U : Set (SymmetricMatrix n)} {Z X : SymmetricMatrix n}
    (h : IsIntervalChain U Z X) : X ∈ U := by
  obtain ⟨m, hm, A, B, hAB, _, _, hX⟩ := h
  exact (hAB ⟨m - 1, Nat.sub_lt hm Nat.one_pos⟩).2.2.2
    (openMatrixInterval_subset_Icc _ _ hX)

private lemma symm_dist_eq_norm_sub' {n : ℕ} (X Y : SymmetricMatrix n) :
    dist X Y = ‖(X : Matrix (Fin n) (Fin n) ℝ) - (Y : Matrix (Fin n) (Fin n) ℝ)‖ := by
  rw [Subtype.dist_eq, dist_eq_norm]

private lemma strictlyLoewnerLT_sub_add_smul_one {n : ℕ} (Y : SymmetricMatrix n) {δ : ℝ}
    (hδ : 0 < δ) : StrictlyLoewnerLT (Y - δ • 1) (Y + δ • 1) := by
  rw [strictlyLoewnerLT_iff]
  have hmat : ((Y + δ • 1 : SymmetricMatrix n) : Matrix (Fin n) (Fin n) ℝ) -
      ((Y - δ • 1 : SymmetricMatrix n) : Matrix (Fin n) (Fin n) ℝ) = (2 * δ) • 1 := by
    ext i j; simp; ring
  rw [hmat]
  exact Matrix.PosDef.one.smul (by positivity)

private lemma mem_openMatrixInterval_smul_one_self {n : ℕ} (Y : SymmetricMatrix n) {δ : ℝ}
    (hδ : 0 < δ) : Y ∈ OpenMatrixInterval (Y - δ • 1) (Y + δ • 1) := by
  rw [mem_openMatrixInterval_smul_one_iff hδ, sub_self, norm_zero]
  exact hδ

private lemma exists_Icc_smul_one_subset_of_isOpen {n : ℕ} {U : Set (SymmetricMatrix n)}
    (hU : IsOpen U) {Y : SymmetricMatrix n} (hY : Y ∈ U) :
    ∃ δ : ℝ, 0 < δ ∧ Set.Icc (Y - δ • 1) (Y + δ • 1) ⊆ U := by
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hU Y hY
  refine ⟨ε / 2, by positivity, fun X hX ↦ hball ?_⟩
  rw [Metric.mem_ball, symm_dist_eq_norm_sub']
  have hle := (norm_sub_le_iff_Icc_smul_one (by positivity : (0 : ℝ) ≤ ε / 2)).mpr hX
  linarith

private lemma isIntervalChain_self {n : ℕ} {U : Set (SymmetricMatrix n)} (hU : IsOpen U)
    {Z : SymmetricMatrix n} (hZ : Z ∈ U) : IsIntervalChain U Z Z := by
  obtain ⟨δ, hδ, hsub⟩ := exists_Icc_smul_one_subset_of_isOpen hU hZ
  have hlt := strictlyLoewnerLT_sub_add_smul_one Z hδ
  have hmem := mem_openMatrixInterval_smul_one_self Z hδ
  refine ⟨1, Nat.one_pos, fun _ ↦ Z - δ • 1, fun _ ↦ Z + δ • 1, fun _ ↦ ?_,
    fun j hj ↦ by omega, hmem, hmem⟩
  exact ⟨hsub (Set.left_mem_Icc.mpr hlt.le), hsub (Set.right_mem_Icc.mpr hlt.le), hlt, hsub⟩

private lemma isIntervalChain_append_smul_one {n : ℕ} {U : Set (SymmetricMatrix n)}
    (_hU : IsOpen U) {Z X Y : SymmetricMatrix n} (hX : IsIntervalChain U Z X)
    (_hY : Y ∈ U) {δ : ℝ} (hδ : 0 < δ) (hsub : Set.Icc (Y - δ • 1) (Y + δ • 1) ⊆ U)
    (hXN : X ∈ OpenMatrixInterval (Y - δ • 1) (Y + δ • 1)) :
    IsIntervalChain U Z Y := by
  obtain ⟨m, hm, A, B, hAB, hov, hZ, hXlast⟩ := hX
  let A' : Fin (m + 1) → SymmetricMatrix n := Fin.snoc A (Y - δ • 1)
  let B' : Fin (m + 1) → SymmetricMatrix n := Fin.snoc B (Y + δ • 1)
  have hlt := strictlyLoewnerLT_sub_add_smul_one Y hδ
  have hYmem := mem_openMatrixInterval_smul_one_self Y hδ
  refine ⟨m + 1, Nat.succ_pos m, A', B', ?_, ?_, ?_, ?_⟩
  · intro j
    refine Fin.lastCases ?_ (fun k ↦ ?_) j
    · simp only [A', B', Fin.snoc_last]
      exact ⟨hsub (Set.left_mem_Icc.mpr hlt.le), hsub (Set.right_mem_Icc.mpr hlt.le), hlt, hsub⟩
    · simp only [A', B', Fin.snoc_castSucc]
      exact hAB k
  · intro j hj
    by_cases hjm : (j : ℕ) + 1 < m
    · have hj_lt : (j : ℕ) < m := Nat.lt_trans (Nat.lt_succ_self _) hjm
      let k : Fin m := ⟨j, hj_lt⟩
      have hjk : j = k.castSucc := Fin.ext rfl
      have hj1k : (⟨(j : ℕ) + 1, hj⟩ : Fin (m + 1)) = (⟨(k : ℕ) + 1, hjm⟩ : Fin m).castSucc :=
        Fin.ext rfl
      rw [hj1k, hjk]
      simp only [A', B', Fin.snoc_castSucc]
      exact hov k hjm
    · have hjeq : (j : ℕ) = m - 1 := by omega
      let klast : Fin m := ⟨m - 1, Nat.sub_lt hm Nat.one_pos⟩
      have hjk : j = klast.castSucc := Fin.ext hjeq
      have hj1 : (⟨(j : ℕ) + 1, hj⟩ : Fin (m + 1)) = Fin.last m := Fin.ext (by
        simp [hjeq]; omega)
      rw [hj1, hjk]
      simp only [A', B', Fin.snoc_castSucc, Fin.snoc_last]
      have hopen : IsOpen (OpenMatrixInterval (A klast) (B klast) ∩
          OpenMatrixInterval (Y - δ • 1) (Y + δ • 1)) :=
        (isOpen_openMatrixInterval _ _).inter (isOpen_openMatrixInterval _ _)
      have hsubset : OpenMatrixInterval (A klast) (B klast) ∩
          OpenMatrixInterval (Y - δ • 1) (Y + δ • 1) ⊆
          Set.Icc (A klast) (B klast) ∩ Set.Icc (Y - δ • 1) (Y + δ • 1) :=
        Set.inter_subset_inter (openMatrixInterval_subset_Icc _ _)
          (openMatrixInterval_subset_Icc _ _)
      exact ⟨X, interior_maximal hsubset hopen ⟨hXlast, hXN⟩⟩
  · have h0 : (⟨0, Nat.succ_pos m⟩ : Fin (m + 1)) = (⟨0, hm⟩ : Fin m).castSucc := Fin.ext rfl
    rw [h0]; simp only [A', B', Fin.snoc_castSucc]; exact hZ
  · have hm' : (⟨m + 1 - 1, Nat.sub_lt (Nat.succ_pos m) Nat.one_pos⟩ : Fin (m + 1)) =
        Fin.last m := Fin.ext (by simp)
    rw [hm']; simp only [A', B', Fin.snoc_last]; exact hYmem

/-- **Lemma `trivialn`**: If `U ⊆ S_n` is a matrix domain and `Z ∈ U`, then every `X ∈ U`
satisfies `IsIntervalChain U Z X`. -/
theorem lemma_trivialn {n : ℕ} {U : Set (SymmetricMatrix n)} (hU : IsMatrixDomain U)
    {Z : SymmetricMatrix n} (hZ : Z ∈ U) : ∀ X ∈ U, IsIntervalChain U Z X := by
  let W : Set (SymmetricMatrix n) := {X ∈ U | IsIntervalChain U Z X}
  have hW_open : IsOpen W := by
    rw [isOpen_iff_forall_mem_open]
    rintro X ⟨_, hX⟩
    obtain ⟨m, hm, A, B, hAB, hov, hZ', hXlast⟩ := hX
    let klast : Fin m := ⟨m - 1, Nat.sub_lt hm Nat.one_pos⟩
    refine ⟨OpenMatrixInterval (A klast) (B klast), fun Y hY ↦ ⟨?_, ?_⟩,
      isOpen_openMatrixInterval _ _, hXlast⟩
    · exact (hAB klast).2.2.2 (openMatrixInterval_subset_Icc _ _ hY)
    · exact ⟨m, hm, A, B, hAB, hov, hZ', hY⟩
  have hUW_open : IsOpen (U \ W) := by
    rw [isOpen_iff_forall_mem_open]
    rintro Y ⟨hYU, hYW⟩
    obtain ⟨δ, hδ, hsub⟩ := exists_Icc_smul_one_subset_of_isOpen hU.isOpen hYU
    refine ⟨OpenMatrixInterval (Y - δ • 1) (Y + δ • 1), fun X hX ↦ ?_,
      isOpen_openMatrixInterval _ _, mem_openMatrixInterval_smul_one_self Y hδ⟩
    refine ⟨hsub (openMatrixInterval_subset_Icc _ _ hX), fun hXW ↦ hYW ?_⟩
    exact ⟨hYU, isIntervalChain_append_smul_one hU.isOpen hXW.2 hYU hδ hsub hX⟩
  intro X hX
  by_contra hnot
  have hsub : U ⊆ W ∪ (U \ W) := fun Y hY ↦ by
    classical exact if hYW : Y ∈ W then Or.inl hYW else Or.inr ⟨hY, hYW⟩
  have hneW : (U ∩ W).Nonempty := ⟨Z, hZ, hZ, isIntervalChain_self hU.isOpen hZ⟩
  have hneUW : (U ∩ (U \ W)).Nonempty := ⟨X, hX, hX, fun hXW ↦ hnot hXW.2⟩
  obtain ⟨Y, _, hYW, _, hYnotW⟩ := hU.isConnected.isPreconnected W (U \ W) hW_open hUW_open hsub
    hneW hneUW
  exact hYnotW hYW

/-- Set-equality form of **Lemma `trivialn`**: `{X ∈ U | IsIntervalChain U Z X} = U`. -/
theorem setOf_isIntervalChain_eq {n : ℕ} {U : Set (SymmetricMatrix n)} (hU : IsMatrixDomain U)
    {Z : SymmetricMatrix n} (hZ : Z ∈ U) : {X ∈ U | IsIntervalChain U Z X} = U :=
  Set.ext fun X ↦ ⟨fun h ↦ h.1, fun h ↦ ⟨h, lemma_trivialn hU hZ X h⟩⟩

end IntervalChains

section OrderIntervalContainment

/-- Loewner monotonicity of sorted eigenvalues `eigenvalues₀` for real symmetric matrices. -/
theorem eigenvalues₀_mono {n : ℕ} {A B : SymmetricMatrix n} (hAB : A ≤ B)
    (k : Fin (Fintype.card (Fin n))) :
    (symm_isHermitian A).eigenvalues₀ k ≤ (symm_isHermitian B).eigenvalues₀ k := by
  have hA := Matrix.isSymmetric_toEuclideanLin_iff.mpr (symm_isHermitian A)
  have hB := Matrix.isSymmetric_toEuclideanLin_iff.mpr (symm_isHermitian B)
  have hP := symm_le_iff.mp hAB
  have hq : ∀ x : EuclideanSpace ℝ (Fin n),
      RCLike.re ⟪(A : Matrix (Fin n) (Fin n) ℝ).toEuclideanLin x, x⟫_ℝ ≤
      RCLike.re ⟪(B : Matrix (Fin n) (Fin n) ℝ).toEuclideanLin x, x⟫_ℝ := fun x ↦ by
    have hnn := hP.dotProduct_mulVec_nonneg x.ofLp
    simp only [star_trivial, Matrix.sub_mulVec, dotProduct_sub] at hnn
    have hinner : ∀ M : Matrix (Fin n) (Fin n) ℝ,
        ⟪x, M.toEuclideanLin x⟫_ℝ = x.ofLp ⬝ᵥ M *ᵥ x.ofLp := fun M ↦
      Matrix.inner_toEuclideanCLM M x x
    rw [RCLike.re_to_real, RCLike.re_to_real, real_inner_comm x _, real_inner_comm x _,
      hinner, hinner]
    linarith
  have hmono := hA.eigenvalue_mono hB finrank_euclideanSpace hq k
  simpa only [Matrix.IsHermitian.eigenvalues₀] using hmono

/-- If `A ≤ B` in `S_n`, then `B` has at least as many positive eigenvalues as `A`. -/
theorem card_pos_eigenvalues₀_le_of_le {n : ℕ} {A B : SymmetricMatrix n} (hAB : A ≤ B) :
    Fintype.card {k : Fin (Fintype.card (Fin n)) // 0 < (symm_isHermitian A).eigenvalues₀ k} ≤
      Fintype.card {k : Fin (Fintype.card (Fin n)) // 0 < (symm_isHermitian B).eigenvalues₀ k} := by
  classical
  exact Fintype.card_subtype_mono _ _ fun k hk ↦ lt_of_lt_of_le hk (eigenvalues₀_mono hAB k)

/-- If `A ≤ B` in `S_n`, then `A` has at least as many negative eigenvalues as `B`. -/
theorem card_neg_eigenvalues₀_le_of_le {n : ℕ} {A B : SymmetricMatrix n} (hAB : A ≤ B) :
    Fintype.card {k : Fin (Fintype.card (Fin n)) // (symm_isHermitian B).eigenvalues₀ k < 0} ≤
      Fintype.card {k : Fin (Fintype.card (Fin n)) // (symm_isHermitian A).eigenvalues₀ k < 0} := by
  classical
  exact Fintype.card_subtype_mono _ _ fun k hk ↦ lt_of_le_of_lt (eigenvalues₀_mono hAB k) hk

private lemma isUnit_iff_eigenvalues₀_ne_zero {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : M.IsHermitian) :
    IsUnit M ↔ ∀ k : Fin (Fintype.card (Fin n)), hM.eigenvalues₀ k ≠ 0 := by
  classical
  have hcard : Fintype.card {k : Fin (Fintype.card (Fin n)) // hM.eigenvalues₀ k ≠ 0} = n ↔
      ∀ k : Fin (Fintype.card (Fin n)), hM.eigenvalues₀ k ≠ 0 := by
    rw [Fintype.card_subtype]
    have hcard_univ : (Finset.univ : Finset (Fin (Fintype.card (Fin n)))).card = n := by
      rw [Finset.card_univ, Fintype.card_fin, Fintype.card_fin]
    refine ⟨fun h k ↦ ?_, fun h ↦ by
      rw [Finset.filter_true_of_mem (fun k _ ↦ h k), hcard_univ]⟩
    by_contra hk0
    have hsub : Finset.univ.filter (fun i : Fin (Fintype.card (Fin n)) ↦
        hM.eigenvalues₀ i ≠ 0) ⊆ Finset.univ.erase k := fun i hi ↦
      Finset.mem_erase.mpr ⟨fun hik ↦ (Finset.mem_filter.mp hi).2 (hik ▸ hk0), Finset.mem_univ i⟩
    have hk_pos : 0 < n :=
      Nat.zero_lt_of_lt (Nat.lt_of_lt_of_eq k.isLt (Fintype.card_fin n))
    have hle := Finset.card_le_card hsub
    rw [h, Finset.card_erase_of_mem (Finset.mem_univ k), hcard_univ] at hle
    omega
  have hrank : IsUnit M ↔ M.rank = n := by
    refine ⟨fun hunit ↦ ?_, fun hrank ↦ ?_⟩
    · have hsurj : Function.Surjective M.mulVecLin := fun v ↦
        ⟨M⁻¹ *ᵥ v, by
          rw [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec,
            Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hunit),
            Matrix.one_mulVec]⟩
      rw [Matrix.rank, LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_pi,
        Fintype.card_fin]
    · have htop : LinearMap.range M.mulVecLin = ⊤ := Submodule.eq_top_of_finrank_eq (by
        simpa [Matrix.rank, Module.finrank_pi, Fintype.card_fin] using hrank)
      have hsurj : Function.Surjective M.mulVecLin := LinearMap.range_eq_top.mp htop
      have hbij : Function.Bijective M.mulVecLin :=
        ⟨LinearMap.injective_iff_surjective.mpr hsurj, hsurj⟩
      let e : (Fin n → ℝ) ≃ₗ[ℝ] (Fin n → ℝ) := LinearEquiv.ofBijective M.mulVecLin hbij
      let Minv : Matrix (Fin n) (Fin n) ℝ := LinearMap.toMatrix' e.symm.toLinearMap
      refine ⟨⟨M, Minv, ?_, ?_⟩, rfl⟩
      · apply Matrix.toLin'.injective; apply LinearMap.ext; intro v
        have h1 : Matrix.toLin' (M * Minv) v = M *ᵥ e.symm v := by
          rw [Matrix.toLin'_mul, LinearMap.comp_apply, Matrix.toLin'_apply,
            Matrix.toLin'_toMatrix']; rfl
        rw [h1, Matrix.toLin'_one, LinearMap.id_apply]; exact e.apply_symm_apply v
      · apply Matrix.toLin'.injective; apply LinearMap.ext; intro v
        have h1 : Matrix.toLin' (Minv * M) v = e.symm (M *ᵥ v) := by
          rw [Matrix.toLin'_mul, LinearMap.comp_apply, Matrix.toLin'_toMatrix',
            Matrix.toLin'_apply]; rfl
        rw [h1, Matrix.toLin'_one, LinearMap.id_apply]; exact e.symm_apply_apply v
  rw [hrank, hM.rank_eq_card_non_zero_eigenvalues₀]
  exact hcard

private lemma eigenvalues₀_sign_split {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : M.IsHermitian) (hne : ∀ k : Fin (Fintype.card (Fin n)), hM.eigenvalues₀ k ≠ 0) :
    let p : ℕ := Fintype.card {k : Fin (Fintype.card (Fin n)) // 0 < hM.eigenvalues₀ k}
    (∀ k : Fin (Fintype.card (Fin n)), (k : ℕ) < p → 0 < hM.eigenvalues₀ k) ∧
    (∀ k : Fin (Fintype.card (Fin n)), p ≤ (k : ℕ) → hM.eigenvalues₀ k < 0) ∧
    hM.signature = 2 * (p : ℤ) - n := by
  classical
  intro p
  have hpos : ∀ k : Fin (Fintype.card (Fin n)), (k : ℕ) < p → 0 < hM.eigenvalues₀ k := by
    intro k hk
    by_contra hle; push Not at hle
    have hcard : p ≤ k := by
      let hsub : {i : Fin (Fintype.card (Fin n)) // 0 < hM.eigenvalues₀ i} → Fin k := fun i ↦
        ⟨i.1.1, lt_of_not_ge fun hik ↦ by
          have := (hM.eigenvalues₀_antitone hik).trans hle
          linarith [i.2]⟩
      have hinj : Function.Injective hsub := fun a b hab ↦
        Subtype.ext (Fin.ext (congrArg (Fin.val : Fin (k : ℕ) → ℕ) hab))
      simpa only [Fintype.card_fin] using Fintype.card_le_of_injective hsub hinj
    omega
  have hneg : ∀ k : Fin (Fintype.card (Fin n)), p ≤ (k : ℕ) → hM.eigenvalues₀ k < 0 := by
    intro k hk
    by_contra hge; push Not at hge
    have hposk : 0 < hM.eigenvalues₀ k := lt_of_le_of_ne hge (hne k).symm
    have hcard : (k : ℕ) + 1 ≤ p := by
      let hsub : Fin ((k : ℕ) + 1) →
          {i : Fin (Fintype.card (Fin n)) // 0 < hM.eigenvalues₀ i} := fun j ↦
        ⟨⟨j.1, lt_of_le_of_lt (Nat.le_of_lt_succ j.2) k.2⟩,
          lt_of_lt_of_le hposk (hM.eigenvalues₀_antitone (by
            change (j : ℕ) ≤ k; omega))⟩
      have hinj : Function.Injective hsub := fun a b hab ↦
        Fin.ext (congrArg (fun x :
          {i : Fin (Fintype.card (Fin n)) // 0 < hM.eigenvalues₀ i} ↦ (x.1 : ℕ)) hab)
      simpa only [Fintype.card_fin] using Fintype.card_le_of_injective hsub hinj
    omega
  have hsig : hM.signature = 2 * (p : ℤ) - n := by
    rw [Matrix.IsHermitian.signature_def]
    let e : Fin (Fintype.card (Fin n)) ≃ Fin n :=
      Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin n)))
    have hsum : (∑ i : Fin n, if 0 < hM.eigenvalues i then (1 : ℤ)
          else if hM.eigenvalues i < 0 then -1 else 0) =
        ∑ k : Fin (Fintype.card (Fin n)), if (k : ℕ) < p then (1 : ℤ) else -1 := by
      refine (Fintype.sum_equiv e (fun k ↦ if (k : ℕ) < p then (1 : ℤ) else -1)
        (fun i ↦ if 0 < hM.eigenvalues i then (1 : ℤ)
          else if hM.eigenvalues i < 0 then -1 else 0) fun k ↦ ?_).symm
      rw [show e k = Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin n))) k from rfl,
        hM.eigenvalues_apply_equivOfCardEq]
      by_cases hk : (k : ℕ) < p
      · simp [hk, hpos k hk]
      · have hnk := hneg k (by omega)
        have hnotpos : ¬ 0 < hM.eigenvalues₀ k := by linarith
        simp [hk, hnotpos, hnk]
    rw [hsum]
    have hp_le : p ≤ n := by
      simpa only [Fintype.card_fin] using
        Fintype.card_subtype_le (fun k : Fin (Fintype.card (Fin n)) ↦ 0 < hM.eigenvalues₀ k)
    have hsplit : (∑ k : Fin (Fintype.card (Fin n)), if (k : ℕ) < p then (1 : ℤ) else -1) =
        (∑ k : Fin (Fintype.card (Fin n)), if (k : ℕ) < p then (1 : ℤ) else 0) -
        (∑ k : Fin (Fintype.card (Fin n)), if p ≤ (k : ℕ) then (1 : ℤ) else 0) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      split_ifs <;> omega
    have hs1 : (∑ k : Fin (Fintype.card (Fin n)), if (k : ℕ) < p then (1 : ℤ) else 0) =
        (p : ℤ) := by
      rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const_zero, add_zero, nsmul_eq_mul, mul_one]
      have hcard1 : (Finset.univ.filter fun k : Fin (Fintype.card (Fin n)) ↦ (k : ℕ) < p).card =
          p := by
        conv_rhs => rw [← Finset.card_fin p]
        refine Finset.card_bij (fun k hk ↦ ⟨k.1, (Finset.mem_filter.mp hk).2⟩) ?_ ?_ ?_
        · intro a _; exact Finset.mem_univ _
        · intro a _ b _ hab; exact Fin.ext (congrArg (Fin.val : Fin p → ℕ) hab)
        · intro b _; refine ⟨⟨b.1, by rw [Fintype.card_fin]; omega⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, b.2⟩, rfl⟩
      rw [hcard1]
    have hs2 : (∑ k : Fin (Fintype.card (Fin n)), if p ≤ (k : ℕ) then (1 : ℤ) else 0) =
        ((n - p : ℕ) : ℤ) := by
      rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const_zero, add_zero, nsmul_eq_mul, mul_one]
      have hcard2 : (Finset.univ.filter fun k : Fin (Fintype.card (Fin n)) ↦ p ≤ (k : ℕ)).card =
          n - p := by
        conv_rhs => rw [← Finset.card_fin (n - p)]
        refine Finset.card_bij (fun k hk ↦ ⟨k.1 - p, by
          have hk1 := (Finset.mem_filter.mp hk).2
          have hk2 : (k : ℕ) < n := by simpa only [Fintype.card_fin] using k.2
          omega⟩) ?_ ?_ ?_
        · intro a _; exact Finset.mem_univ _
        · intro a ha b hb hab
          have ha' := (Finset.mem_filter.mp ha).2
          have hb' := (Finset.mem_filter.mp hb).2
          exact Fin.ext (by have := congrArg Fin.val hab; dsimp at this; omega)
        · intro b _; refine ⟨⟨b.1 + p, by rw [Fintype.card_fin]; omega⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩, Fin.ext (by simp)⟩
      rw [hcard2]
    rw [hsplit, hs1, hs2, Nat.cast_sub hp_le]
    ring
  exact ⟨hpos, hneg, hsig⟩

private lemma signature_eq_of_isPathConnected_isUnit {n : ℕ}
    {B : unitInterval → Matrix (Fin n) (Fin n) ℝ} (hB : ∀ t, (B t).IsHermitian)
    (hcont : Continuous B) (hunit : ∀ t, IsUnit (B t)) :
    (hB 1).signature = (hB 0).signature := by
  have hdet : ∀ t, IsUnit (B t).det := fun t ↦ (Matrix.isUnit_iff_isUnit_det _).mp (hunit t)
  have hf_cont : Continuous (fun t ↦ (hB t).signature) := by
    rw [continuous_iff_continuousAt]
    intro t
    exact tendsto_nhds_of_eventually_eq
      (Matrix.IsHermitian.eventually_signature_eq_of_continuousAt hB hcont.continuousAt (hdet t))
  exact isPreconnected_univ.constant
    (fun t _ ↦ hf_cont.continuousAt.continuousWithinAt) (Set.mem_univ 1) (Set.mem_univ 0)

/-- Order-interval containment in `domainU A` for `X, Y ∈ domainU A`. -/
theorem Icc_subset_domainU {n : ℕ} (A : SymmetricMatrix n) {X Y : SymmetricMatrix n}
    (hX : X ∈ domainU A) (hY : Y ∈ domainU A) :
    Set.Icc X Y ⊆ domainU A := by
  classical
  have hA := symm_isHermitian A
  let U : Matrix (Fin n) (Fin n) ℝ := hA.eigenvectorUnitary
  let d : Fin n → ℝ := hA.eigenvalues
  let sqrtAbsD : Fin n → ℝ := fun i ↦ Real.sqrt |d i|
  let signD : Fin n → ℝ := fun i ↦ if 0 ≤ d i then 1 else -1
  have hU_mul_Ut : U * Uᵀ = 1 := by
    simpa [U, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
      Unitary.coe_mul_star_self hA.eigenvectorUnitary
  have hUt_mul_U : Uᵀ * U = 1 := by
    simpa [U, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
      Unitary.coe_star_mul_self hA.eigenvectorUnitary
  let conjU : Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ := fun M ↦ U * M * Uᵀ
  have hconjU_mul : ∀ M₁ M₂, conjU M₁ * conjU M₂ = conjU (M₁ * M₂) := fun M₁ M₂ ↦ by
    dsimp only [conjU]
    calc U * M₁ * Uᵀ * (U * M₂ * Uᵀ)
      _ = U * M₁ * (Uᵀ * U) * M₂ * Uᵀ := by simp only [Matrix.mul_assoc]
      _ = U * (M₁ * M₂) * Uᵀ := by rw [hUt_mul_U, Matrix.mul_one]; simp only [Matrix.mul_assoc]
  have hconjU_diag_herm : ∀ f : Fin n → ℝ, (conjU (Matrix.diagonal f)).IsHermitian := fun f ↦ by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
    dsimp only [conjU]
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
      Matrix.diagonal_transpose, Matrix.mul_assoc]
  let sqrtAbsA : Matrix (Fin n) (Fin n) ℝ := conjU (Matrix.diagonal sqrtAbsD)
  let S : Matrix (Fin n) (Fin n) ℝ := conjU (Matrix.diagonal signD)
  have hsqrt_herm : sqrtAbsA.IsHermitian := hconjU_diag_herm sqrtAbsD
  have hS_herm : S.IsHermitian := hconjU_diag_herm signD
  have hSS : S * S = 1 := by
    have hdiag : Matrix.diagonal signD * Matrix.diagonal signD = 1 := by
      rw [Matrix.diagonal_mul_diagonal]
      ext i j; simp only [Matrix.diagonal_apply, Matrix.one_apply]
      split_ifs with hij
      · subst hij; dsimp only [signD]; split_ifs <;> norm_num
      · rfl
    calc S * S = conjU (Matrix.diagonal signD * Matrix.diagonal signD) := hconjU_mul _ _
      _ = conjU 1 := by rw [hdiag]
      _ = 1 := by dsimp only [conjU]; rw [Matrix.mul_one, hU_mul_Ut]
  have hS_unit : IsUnit S := ⟨⟨S, S, hSS, hSS⟩, rfl⟩
  have hA_fac : sqrtAbsA * S * sqrtAbsA = (A : Matrix (Fin n) (Fin n) ℝ) := by
    have hdiag : Matrix.diagonal sqrtAbsD * Matrix.diagonal signD * Matrix.diagonal sqrtAbsD =
        Matrix.diagonal d := by
      rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
      ext i j; simp only [Matrix.diagonal_apply]
      split_ifs with hij
      · subst hij
        dsimp only [sqrtAbsD, signD]
        split_ifs with hdi
        · rw [abs_of_nonneg hdi, mul_one, Real.mul_self_sqrt hdi]
        · have hlt : d i < 0 := lt_of_not_ge hdi
          rw [abs_of_neg hlt]; ring_nf; rw [Real.sq_sqrt (by linarith)]; ring
      · rfl
    calc sqrtAbsA * S * sqrtAbsA
      _ = conjU (Matrix.diagonal sqrtAbsD * Matrix.diagonal signD * Matrix.diagonal sqrtAbsD) := by
          rw [hconjU_mul, hconjU_mul]
      _ = conjU (Matrix.diagonal d) := by rw [hdiag]
      _ = (A : Matrix (Fin n) (Fin n) ℝ) := by
          have hspec := hA.spectral_theorem
          rw [Unitary.conjStarAlgAut_apply] at hspec
          have hstar : (star hA.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ) = Uᵀ := by
            simp [U, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial]
          have hdiagR : (Matrix.diagonal (RCLike.ofReal ∘ d) : Matrix (Fin n) (Fin n) ℝ) =
              Matrix.diagonal d := by ext i j; simp
          rw [hstar, hdiagR] at hspec
          exact hspec.symm
  let g : SymmetricMatrix n → Matrix (Fin n) (Fin n) ℝ := fun Z ↦
    sqrtAbsA * (Z : Matrix (Fin n) (Fin n) ℝ) * sqrtAbsA + S
  have hsqrt_T : sqrtAbsAᵀ = sqrtAbsA := by simpa using hsqrt_herm.eq
  have hg_herm : ∀ Z, (g Z).IsHermitian := fun Z ↦ by
    have h1 : (sqrtAbsA * (Z : Matrix (Fin n) (Fin n) ℝ) * sqrtAbsA).IsHermitian := by
      rw [Matrix.IsHermitian]
      calc (sqrtAbsA * (Z : Matrix (Fin n) (Fin n) ℝ) * sqrtAbsA)ᴴ
        _ = (sqrtAbsA * (Z : Matrix (Fin n) (Fin n) ℝ) * sqrtAbsA)ᵀ :=
            Matrix.conjTranspose_eq_transpose_of_trivial _
        _ = sqrtAbsAᵀ * (sqrtAbsA * (Z : Matrix (Fin n) (Fin n) ℝ))ᵀ :=
            Matrix.transpose_mul (sqrtAbsA * ↑Z) sqrtAbsA
        _ = sqrtAbsA * ((Z : Matrix (Fin n) (Fin n) ℝ)ᵀ * sqrtAbsAᵀ) := by
            rw [hsqrt_T]
            congr 1
            exact (Matrix.transpose_mul sqrtAbsA (Z : Matrix (Fin n) (Fin n) ℝ)).trans
              (by rw [hsqrt_T])
        _ = sqrtAbsA * (Z : Matrix (Fin n) (Fin n) ℝ) * sqrtAbsA := by
            rw [(symm_isSymm Z).eq, hsqrt_T]
            exact (Matrix.mul_assoc sqrtAbsA (Z : Matrix (Fin n) (Fin n) ℝ) sqrtAbsA).symm
    exact h1.add hS_herm
  have hg_unit_iff : ∀ Z, Z ∈ domainW A ↔ IsUnit (g Z) := fun Z ↦ by
    rw [mem_domainW_iff, ← hA_fac]
    have hmul1 : (Z : Matrix (Fin n) (Fin n) ℝ) * (sqrtAbsA * S * sqrtAbsA) + 1 =
        ((Z : Matrix (Fin n) (Fin n) ℝ) * sqrtAbsA * S) * sqrtAbsA + 1 := by
      simp only [Matrix.mul_assoc]
    have hmul2 : sqrtAbsA * ((Z : Matrix (Fin n) (Fin n) ℝ) * sqrtAbsA * S) + 1 =
        (sqrtAbsA * (Z : Matrix (Fin n) (Fin n) ℝ) * sqrtAbsA) * S + 1 := by
      simp only [Matrix.mul_assoc]
    have hmulS : ((sqrtAbsA * (Z : Matrix (Fin n) (Fin n) ℝ) * sqrtAbsA) * S + 1) * S = g Z := by
      calc ((sqrtAbsA * (Z : Matrix (Fin n) (Fin n) ℝ) * sqrtAbsA) * S + 1) * S
        _ = (sqrtAbsA * (Z : Matrix (Fin n) (Fin n) ℝ) * sqrtAbsA) * (S * S) + S := by
            rw [Matrix.add_mul, Matrix.one_mul, Matrix.mul_assoc]
        _ = g Z := by rw [hSS, Matrix.mul_one]
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · rw [hmul1] at h
      have h' := isUnit_mul_add_one_comm h
      rw [hmul2] at h'
      rw [← hmulS]
      exact h'.mul hS_unit
    · rw [← hmulS] at h
      have h' : IsUnit ((sqrtAbsA * (Z : Matrix (Fin n) (Fin n) ℝ) * sqrtAbsA) * S + 1) := by
        simpa [Matrix.mul_assoc, hSS] using h.mul hS_unit
      rw [← hmul2] at h'
      have h'' := isUnit_mul_add_one_comm h'
      simpa only [hmul1] using h''
  have hg_cont : Continuous g :=
    ((continuous_const.mul continuous_subtype_val).mul continuous_const).add continuous_const
  have hpc := (isMatrixDomain_domainU A).isPathConnected
  obtain ⟨γX, hγX⟩ := hpc.joinedIn 0 (zero_mem_domainU A) X hX
  obtain ⟨γY, hγY⟩ := hpc.joinedIn 0 (zero_mem_domainU A) Y hY
  have hg0 : g 0 = S := by simp [g]
  have hsigX : (hg_herm X).signature = hS_herm.signature := by
    have h1 := signature_eq_of_isPathConnected_isUnit (B := fun t ↦ g (γX t))
      (fun t ↦ hg_herm (γX t)) (hg_cont.comp γX.continuous)
      (fun t ↦ (hg_unit_iff (γX t)).mp (domainU_subset_domainW A (hγX t)))
    simpa [hg0] using h1
  have hsigY : (hg_herm Y).signature = hS_herm.signature := by
    have h1 := signature_eq_of_isPathConnected_isUnit (B := fun t ↦ g (γY t))
      (fun t ↦ hg_herm (γY t)) (hg_cont.comp γY.continuous)
      (fun t ↦ (hg_unit_iff (γY t)).mp (domainU_subset_domainW A (hγY t)))
    simpa [hg0] using h1
  have hX_ne : ∀ k, (hg_herm X).eigenvalues₀ k ≠ 0 :=
    (isUnit_iff_eigenvalues₀_ne_zero (hg_herm X)).mp
      ((hg_unit_iff X).mp (domainU_subset_domainW A hX))
  have hY_ne : ∀ k, (hg_herm Y).eigenvalues₀ k ≠ 0 :=
    (isUnit_iff_eigenvalues₀_ne_zero (hg_herm Y)).mp
      ((hg_unit_iff Y).mp (domainU_subset_domainW A hY))
  obtain ⟨hX_pos, _, hX_sig⟩ := eigenvalues₀_sign_split (hg_herm X) hX_ne
  obtain ⟨_, hY_neg, hY_sig⟩ := eigenvalues₀_sign_split (hg_herm Y) hY_ne
  set pX := Fintype.card {k : Fin (Fintype.card (Fin n)) // 0 < (hg_herm X).eigenvalues₀ k}
  set pY := Fintype.card {k : Fin (Fintype.card (Fin n)) // 0 < (hg_herm Y).eigenvalues₀ k}
  have hp_eq : pX = pY := by
    have hsig_eq : (2 : ℤ) * (pX : ℤ) - n = 2 * (pY : ℤ) - n := by
      rw [← hX_sig, ← hY_sig, hsigX, hsigY]
    omega
  have hg_mono : ∀ Z₁ Z₂ : SymmetricMatrix n, Z₁ ≤ Z₂ →
      ∀ k : Fin (Fintype.card (Fin n)),
        (hg_herm Z₁).eigenvalues₀ k ≤ (hg_herm Z₂).eigenvalues₀ k := by
    intro Z₁ Z₂ h12 k
    let M₁ : SymmetricMatrix n := symmOf (g Z₁) (hg_herm Z₁)
    let M₂ : SymmetricMatrix n := symmOf (g Z₂) (hg_herm Z₂)
    have hM12 : M₁ ≤ M₂ := by
      rw [symm_le_iff]
      have hdiff : (M₂ : Matrix (Fin n) (Fin n) ℝ) - M₁ =
          sqrtAbsAᴴ * ((Z₂ : Matrix (Fin n) (Fin n) ℝ) - Z₁) * sqrtAbsA := by
        simp only [M₁, M₂, coe_symmOf, g]
        rw [show sqrtAbsAᴴ = sqrtAbsA from hsqrt_herm.eq]
        noncomm_ring
      rw [hdiff]
      exact (symm_le_iff.mp h12).conjTranspose_mul_mul_same sqrtAbsA
    exact eigenvalues₀_mono hM12 k
  have hIcc_W : Set.Icc X Y ⊆ domainW A := by
    intro Z hZ
    rw [hg_unit_iff, isUnit_iff_eigenvalues₀_ne_zero (hg_herm Z)]
    intro k
    by_cases hk : (k : ℕ) < pX
    · have h1 := hX_pos k hk
      have h2 := hg_mono X Z hZ.1 k
      linarith
    · have hk' : pY ≤ (k : ℕ) := by omega
      have h1 := hY_neg k hk'
      have h2 := hg_mono Z Y hZ.2 k
      linarith
  intro Z hZ
  let γ : unitInterval → SymmetricMatrix n := fun t ↦ (1 - (t : ℝ)) • X + (t : ℝ) • Z
  have hγ_cont : Continuous γ :=
    ((continuous_const.sub continuous_subtype_val).smul continuous_const).add
      (continuous_subtype_val.smul continuous_const)
  have hγ_mem : γ '' Set.univ ⊆ domainW A := by
    rintro _ ⟨t, -, rfl⟩
    apply hIcc_W
    have ht0 : (0 : ℝ) ≤ t := t.2.1
    have ht1 : (0 : ℝ) ≤ 1 - (t : ℝ) := sub_nonneg.mpr t.2.2
    refine ⟨?_, ?_⟩
    · rw [symm_le_iff]
      have hdiff : ((γ t : SymmetricMatrix n) : Matrix (Fin n) (Fin n) ℝ) - X =
          (t : ℝ) • ((Z : Matrix (Fin n) (Fin n) ℝ) - X) := by
        simp only [γ, coe_add_symm, coe_smul_symm]
        ext i j; simp; ring
      rw [hdiff]
      exact (symm_le_iff.mp hZ.1).smul ht0
    · rw [symm_le_iff]
      have hdiff : (Y : Matrix (Fin n) (Fin n) ℝ) - (γ t : SymmetricMatrix n) =
          ((Y : Matrix (Fin n) (Fin n) ℝ) - Z) +
            (1 - (t : ℝ)) • ((Z : Matrix (Fin n) (Fin n) ℝ) - X) := by
        simp only [γ, coe_add_symm, coe_smul_symm]
        ext i j; simp; ring
      rw [hdiff]
      exact (symm_le_iff.mp hZ.2).add ((symm_le_iff.mp hZ.1).smul ht1)
  have hsub_comp : γ '' Set.univ ⊆ connectedComponentIn (domainW A) X :=
    (isPreconnected_univ.image γ hγ_cont.continuousOn).subset_connectedComponentIn
      ⟨0, Set.mem_univ _, by simp [γ]⟩ hγ_mem
  rw [domainU_def, connectedComponentIn_eq hX]
  exact hsub_comp ⟨1, Set.mem_univ _, by simp [γ]⟩

/-- **Lemma `uzivee`**: If `X, Y ∈ U_A` (generalizing `2 ≤ n` and `X < Y`, which is only needed
for `[X, Y]` to be non-degenerate), then `[X, Y] ⊆ U_A`. -/
theorem lemma_uzivee {n : ℕ} (A : SymmetricMatrix n) {X Y : SymmetricMatrix n}
    (hX : X ∈ domainU A) (hY : Y ∈ domainU A) :
    Set.Icc X Y ⊆ domainU A :=
  Icc_subset_domainU A hX hY

end OrderIntervalContainment

section RankOnePositivity

private lemma isUnit_of_rank_eq {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ} (hr : M.rank = n) :
    IsUnit M := by
  have htop : LinearMap.range M.mulVecLin = ⊤ := Submodule.eq_top_of_finrank_eq (by
    simpa [Matrix.rank, Module.finrank_pi, Fintype.card_fin] using hr)
  have hsurj : Function.Surjective M.mulVecLin := LinearMap.range_eq_top.mp htop
  have hbij : Function.Bijective M.mulVecLin :=
    ⟨LinearMap.injective_iff_surjective.mpr hsurj, hsurj⟩
  let e : (Fin n → ℝ) ≃ₗ[ℝ] (Fin n → ℝ) := LinearEquiv.ofBijective M.mulVecLin hbij
  let Minv : Matrix (Fin n) (Fin n) ℝ := LinearMap.toMatrix' e.symm.toLinearMap
  refine ⟨⟨M, Minv, ?_, ?_⟩, rfl⟩
  · apply Matrix.toLin'.injective; apply LinearMap.ext; intro v
    have h1 : Matrix.toLin' (M * Minv) v = M *ᵥ e.symm v := by
      rw [Matrix.toLin'_mul, LinearMap.comp_apply, Matrix.toLin'_apply,
        Matrix.toLin'_toMatrix']; rfl
    rw [h1, Matrix.toLin'_one, LinearMap.id_apply]; exact e.apply_symm_apply v
  · apply Matrix.toLin'.injective; apply LinearMap.ext; intro v
    have h1 : Matrix.toLin' (Minv * M) v = e.symm (M *ᵥ v) := by
      rw [Matrix.toLin'_mul, LinearMap.comp_apply, Matrix.toLin'_toMatrix',
        Matrix.toLin'_apply]; rfl
    rw [h1, Matrix.toLin'_one, LinearMap.id_apply]; exact e.symm_apply_apply v

private lemma not_isUnit_of_rank_lt {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ} (hr : M.rank < n) :
    ¬ IsUnit M := by
  intro hunit
  have hsurj : Function.Surjective M.mulVecLin := fun v ↦
    ⟨M⁻¹ *ᵥ v, by
      rw [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec,
        Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hunit),
        Matrix.one_mulVec]⟩
  have hrank : M.rank = n := by
    rw [Matrix.rank, LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_pi,
      Fintype.card_fin]
  omega

private lemma exists_nonzero_mulVec_eq_zero_of_not_isUnit {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    (hnot : ¬ IsUnit M) : ∃ w : Fin n → ℝ, w ≠ 0 ∧ M *ᵥ w = 0 := by
  by_contra hall
  push Not at hall
  have hinj : Function.Injective M.mulVecLin :=
    (injective_iff_map_eq_zero M.mulVecLin).mpr fun w hw ↦ by
      by_contra hw0
      exact hall w hw0 hw
  have hbij : Function.Bijective M.mulVecLin :=
    ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩
  have hrank : M.rank = n := by
    rw [Matrix.rank, LinearMap.range_eq_top.mpr hbij.2, finrank_top, Module.finrank_pi,
      Fintype.card_fin]
  exact hnot (isUnit_of_rank_eq hrank)

/-- **Lemma `frusti`**: If `A, B ∈ S_n` and for every `P ∈ P_n^1` there exist `s, t > 0` such
that `B - (A + s P)` is invertible and `B - (A + t P)` has rank `n - 1`, then `A < B`. -/
theorem lemma_frusti {n : ℕ} {A B : SymmetricMatrix n}
    (h : ∀ P : RankOneProj n, ∃ s > (0 : ℝ), ∃ t > (0 : ℝ),
      IsUnit ((B : Matrix (Fin n) (Fin n) ℝ) - (A + s • P.1)) ∧
      ((B : Matrix (Fin n) (Fin n) ℝ) - (A + t • P.1)).rank = n - 1) :
    StrictlyLoewnerLT A B := by
  by_cases hn0 : n = 0
  · subst hn0
    rw [strictlyLoewnerLT_iff]
    refine Matrix.PosDef.of_dotProduct_mulVec_pos ((symm_isHermitian B).sub (symm_isHermitian A))
      fun v hv ↦ absurd (Subsingleton.elim v 0) hv
  · have hn_pos : 0 < n := Nat.pos_of_ne_zero hn0
    set M : Matrix (Fin n) (Fin n) ℝ := (B : Matrix (Fin n) (Fin n) ℝ) - A
    have hM_herm : M.IsHermitian := (symm_isHermitian B).sub (symm_isHermitian A)
    let i₀ : Fin n := ⟨0, hn_pos⟩
    let e₀ : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (Pi.single i₀ (1 : ℝ))
    have he₀ : ‖e₀‖ = 1 := by
      have hsq : ‖e₀‖ ^ 2 = 1 := by
        rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct]
        simp [e₀, dotProduct, Pi.single_apply]
      nlinarith [norm_nonneg e₀]
    let P₀ : RankOneProj n := rankOneProjOfUnitVec e₀ he₀
    have hP₀_mat : (P₀.1 : Matrix (Fin n) (Fin n) ℝ) =
        Matrix.of (fun i j ↦ if i = i₀ then (Pi.single i₀ (1 : ℝ) j) else 0) := by
      ext i j
      simp only [P₀, coe_rankOneProjOfUnitVec, Matrix.vecMulVec_apply, e₀, Matrix.of_apply]
      by_cases hi : i = i₀ <;> by_cases hj : j = i₀ <;> simp [hi, hj]
    have hdet_affine : ∀ r : ℝ,
        ((B : Matrix (Fin n) (Fin n) ℝ) - (A + r • P₀.1)).det =
          M.det + (-r) * (M.updateRow i₀ (Pi.single i₀ (1 : ℝ))).det := by
      intro r
      have hrow : ((B : Matrix (Fin n) (Fin n) ℝ) - (A + r • P₀.1)) =
          M.updateRow i₀ (M i₀ + (-r) • Pi.single i₀ (1 : ℝ)) := by
        ext i j
        have hij : ((B : Matrix (Fin n) (Fin n) ℝ) - (A + r • P₀.1)) i j =
            M i j - r * (P₀.1 : Matrix (Fin n) (Fin n) ℝ) i j := by
          simp [M, add_comm, sub_eq_add_neg]
          ring
        rw [hij, hP₀_mat]
        by_cases hi : i = i₀
        · subst hi; simp [Matrix.updateRow_self]; ring
        · simp [hi]
      rw [hrow, Matrix.det_updateRow_add, Matrix.updateRow_eq_self, Matrix.det_updateRow_smul]
    obtain ⟨s₀, hs₀, t₀, ht₀, hs₀_unit, ht₀_rank⟩ := h P₀
    have hs₀_det : ((B : Matrix (Fin n) (Fin n) ℝ) - (A + s₀ • P₀.1)).det ≠ 0 :=
      ((Matrix.isUnit_iff_isUnit_det _).mp hs₀_unit).ne_zero
    have ht₀_det : ((B : Matrix (Fin n) (Fin n) ℝ) - (A + t₀ • P₀.1)).det = 0 := by
      have hnot := not_isUnit_of_rank_lt (by rw [ht₀_rank]; omega)
      by_contra hne
      exact hnot ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hne))
    have hM_det_ne : M.det ≠ 0 := by
      intro hMd
      have hc0 : (M.updateRow i₀ (Pi.single i₀ (1 : ℝ))).det = 0 := by
        have ht := hdet_affine t₀
        rw [ht₀_det, hMd, zero_add] at ht
        have hmul : (-t₀) * (M.updateRow i₀ (Pi.single i₀ (1 : ℝ))).det = 0 := ht.symm
        rcases mul_eq_zero.mp hmul with h1 | h2
        · linarith
        · exact h2
      have hs := hdet_affine s₀
      rw [hMd, hc0, mul_zero, add_zero] at hs
      exact hs₀_det hs
    have hM_unit : IsUnit M :=
      (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hM_det_ne)
    let _ : Invertible M := hM_unit.invertible
    have hMinv_herm : M⁻¹.IsHermitian := by
      rw [Matrix.IsHermitian, Matrix.conjTranspose_nonsing_inv, hM_herm.eq]
    have hMinv_pd : M⁻¹.PosDef := by
      refine Matrix.PosDef.of_dotProduct_mulVec_pos hMinv_herm fun v hv ↦ ?_
      let vLp : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 v
      have hv_norm : ‖vLp‖ ≠ 0 := norm_ne_zero_iff.mpr ((WithLp.toLp_eq_zero 2).ne.mpr hv)
      let x : EuclideanSpace ℝ (Fin n) := ‖vLp‖⁻¹ • vLp
      have hx : ‖x‖ = 1 := by simp [x, norm_smul, inv_mul_cancel₀ hv_norm]
      let P : RankOneProj n := rankOneProjOfUnitVec x hx
      obtain ⟨_, _, t, ht, _, ht_rank⟩ := h P
      have hnot : ¬ IsUnit ((B : Matrix (Fin n) (Fin n) ℝ) - (A + t • P.1)) :=
        not_isUnit_of_rank_lt (by rw [ht_rank]; omega)
      let K : Matrix (Fin n) (Fin n) ℝ := 1 - t • (M⁻¹ * P.1)
      have hfac : (B : Matrix (Fin n) (Fin n) ℝ) - (A + t • P.1) = M * K := by
        dsimp only [K]
        rw [Matrix.mul_sub, Matrix.mul_one, Matrix.mul_smul, ← Matrix.mul_assoc,
          Matrix.mul_inv_of_invertible, Matrix.one_mul]
        simp only [M]
        abel
      have hK_not : ¬ IsUnit K := fun hKu ↦ hnot (hfac ▸ hM_unit.mul hKu)
      obtain ⟨w, hw0, hKw⟩ := exists_nonzero_mulVec_eq_zero_of_not_isUnit hK_not
      have hPw : (P.1 : Matrix (Fin n) (Fin n) ℝ) *ᵥ w = (x.ofLp ⬝ᵥ w) • x.ofLp := by
        ext i
        simp only [P, coe_rankOneProjOfUnitVec, Matrix.mulVec, Matrix.vecMulVec_apply,
          dotProduct, Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
        exact Finset.sum_congr rfl fun k _ ↦ by ring
      have hw_eq : w = (t * (x.ofLp ⬝ᵥ w)) • (M⁻¹ *ᵥ x.ofLp) := by
        have hsub0 : w - t • (M⁻¹ *ᵥ ((P.1 : Matrix (Fin n) (Fin n) ℝ) *ᵥ w)) = 0 := by
          simpa [K, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec,
            Matrix.mulVec_mulVec] using hKw
        rw [hPw, Matrix.mulVec_smul, smul_smul] at hsub0
        exact sub_eq_zero.mp hsub0
      have hxw : x.ofLp ⬝ᵥ w ≠ 0 := by
        intro h0
        rw [h0, mul_zero, zero_smul] at hw_eq
        exact hw0 hw_eq
      have hquad_x : x.ofLp ⬝ᵥ M⁻¹ *ᵥ x.ofLp = t⁻¹ := by
        have hdot := congr_arg (fun z : Fin n → ℝ ↦ x.ofLp ⬝ᵥ z) hw_eq
        rw [dotProduct_smul, smul_eq_mul] at hdot
        have h1 : 1 = t * (x.ofLp ⬝ᵥ M⁻¹ *ᵥ x.ofLp) := by
          apply mul_left_cancel₀ hxw
          calc (x.ofLp ⬝ᵥ w) * 1 = x.ofLp ⬝ᵥ w := mul_one _
            _ = (t * (x.ofLp ⬝ᵥ w)) * (x.ofLp ⬝ᵥ M⁻¹ *ᵥ x.ofLp) := hdot
            _ = (x.ofLp ⬝ᵥ w) * (t * (x.ofLp ⬝ᵥ M⁻¹ *ᵥ x.ofLp)) := by ring
        exact eq_inv_of_mul_eq_one_right h1.symm
      have hv_eq : v = ‖vLp‖ • x.ofLp := by
        ext i; simp only [x, vLp, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]
        rw [← mul_assoc, mul_inv_cancel₀ hv_norm, one_mul]
      rw [star_trivial, hv_eq, Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul,
        smul_eq_mul, hquad_x]
      have hpos_norm : 0 < ‖vLp‖ := norm_pos_iff.mpr ((WithLp.toLp_eq_zero 2).ne.mpr hv)
      exact mul_pos hpos_norm (mul_pos hpos_norm (inv_pos.mpr ht))
    have hMinv_inv : (M⁻¹)⁻¹ = M := Matrix.inv_inv_of_invertible M
    rw [strictlyLoewnerLT_iff]
    change M.PosDef
    rw [← hMinv_inv]
    exact hMinv_pd.inv

end RankOnePositivity

section GrassmannAndMobius

/-- The Grassmann distance `d(M₁, M₂) = k - dim (M₁ ∩ M₂)` on `Grassmannian ℝ k (Fin N → ℝ)`. -/
@[expose] noncomputable def grassmannDist {k N : ℕ} (M₁ M₂ : Grassmannian ℝ k (Fin N → ℝ)) : ℕ :=
  k - Module.finrank ℝ (M₁.submodule ⊓ M₂.submodule : Submodule ℝ (Fin N → ℝ))

/-- Definitional equality for `grassmannDist`. -/
theorem grassmannDist_def {k N : ℕ} (M₁ M₂ : Grassmannian ℝ k (Fin N → ℝ)) :
    grassmannDist M₁ M₂ =
      k - Module.finrank ℝ (M₁.submodule ⊓ M₂.submodule : Submodule ℝ (Fin N → ℝ)) :=
  rfl

/-- `Module.finrank ℝ (M₁ ⊓ M₂) ≤ k` for `M₁, M₂ : Grassmannian ℝ k (Fin N → ℝ)`. -/
theorem finrank_inf_le_grassmann {k N : ℕ} (M₁ M₂ : Grassmannian ℝ k (Fin N → ℝ)) :
    Module.finrank ℝ (M₁.submodule ⊓ M₂.submodule : Submodule ℝ (Fin N → ℝ)) ≤ k :=
  (Submodule.finrank_mono inf_le_left).trans_eq M₁.finrank_submodule

/-- `grassmannDist M₁ M₂ ≤ k` for `M₁, M₂ : Grassmannian ℝ k (Fin N → ℝ)`. -/
theorem grassmannDist_le {k N : ℕ} (M₁ M₂ : Grassmannian ℝ k (Fin N → ℝ)) :
    grassmannDist M₁ M₂ ≤ k :=
  Nat.sub_le _ _

/-- `dim (M₁ ∩ M₂) + d(M₁, M₂) = k`. -/
theorem finrank_inf_add_grassmannDist {k N : ℕ} (M₁ M₂ : Grassmannian ℝ k (Fin N → ℝ)) :
    Module.finrank ℝ (M₁.submodule ⊓ M₂.submodule : Submodule ℝ (Fin N → ℝ)) +
      grassmannDist M₁ M₂ = k :=
  Nat.add_sub_of_le (finrank_inf_le_grassmann M₁ M₂)

/-- `dim (M₁ + M₂) = k + d(M₁, M₂)`. -/
theorem grassmannDist_sup_add {k N : ℕ} (M₁ M₂ : Grassmannian ℝ k (Fin N → ℝ)) :
    Module.finrank ℝ (M₁.submodule ⊔ M₂.submodule : Submodule ℝ (Fin N → ℝ)) =
      k + grassmannDist M₁ M₂ := by
  have h := Submodule.finrank_sup_add_finrank_inf_eq M₁.submodule M₂.submodule
  rw [M₁.finrank_submodule, M₂.finrank_submodule] at h
  have hle := finrank_inf_le_grassmann M₁ M₂
  rw [grassmannDist_def]
  omega

/-- `d(M₁, M₂) = r ↔ dim (M₁ ∩ M₂) = k - r` (when `r ≤ k`). -/
theorem grassmannDist_eq_iff_finrank_inf {k N : ℕ} {M₁ M₂ : Grassmannian ℝ k (Fin N → ℝ)}
    {r : ℕ} (hr : r ≤ k) :
    grassmannDist M₁ M₂ = r ↔
      Module.finrank ℝ (M₁.submodule ⊓ M₂.submodule : Submodule ℝ (Fin N → ℝ)) = k - r := by
  have hadd := finrank_inf_add_grassmannDist M₁ M₂
  omega

/-- `d(M₁, M₂) = r ↔ dim (M₁ + M₂) = k + r`. -/
theorem grassmannDist_eq_iff_finrank_sup {k N : ℕ} {M₁ M₂ : Grassmannian ℝ k (Fin N → ℝ)}
    {r : ℕ} :
    grassmannDist M₁ M₂ = r ↔
      Module.finrank ℝ (M₁.submodule ⊔ M₂.submodule : Submodule ℝ (Fin N → ℝ)) = k + r := by
  rw [grassmannDist_sup_add]; omega

/-- `d(M, M) = 0`. -/
@[simp]
theorem grassmannDist_self {k N : ℕ} (M : Grassmannian ℝ k (Fin N → ℝ)) :
    grassmannDist M M = 0 := by
  rw [grassmannDist_def, inf_idem, M.finrank_submodule, Nat.sub_self]

/-- Symmetry of Grassmann distance: `d(M₁, M₂) = d(M₂, M₁)`. -/
theorem grassmannDist_comm {k N : ℕ} (M₁ M₂ : Grassmannian ℝ k (Fin N → ℝ)) :
    grassmannDist M₁ M₂ = grassmannDist M₂ M₁ := by
  rw [grassmannDist_def, grassmannDist_def, inf_comm]

/-- A linear equivalence on `Fin N → ℝ` preserves Grassmann distance. -/
theorem grassmannDist_mapEquiv {k N : ℕ} (e : (Fin N → ℝ) ≃ₗ[ℝ] (Fin N → ℝ))
    (M₁ M₂ : Grassmannian ℝ k (Fin N → ℝ)) :
    grassmannDist (Grassmannian.mapEquiv e M₁) (Grassmannian.mapEquiv e M₂) =
      grassmannDist M₁ M₂ := by
  rw [grassmannDist_def, grassmannDist_def, Grassmannian.mapEquiv_submodule,
    Grassmannian.mapEquiv_submodule,
    ← Submodule.map_inf (e : (Fin N → ℝ) →ₗ[ℝ] (Fin N → ℝ)) e.injective,
    LinearEquiv.finrank_map_eq]

/-- Linear equivalence `(Fin n → ℝ) × (Fin n → ℝ) ≃ₗ[ℝ] (Fin (2 * n) → ℝ)` concatenating two
`n`-vectors into a `2n`-vector. -/
@[expose] def pairToDoubleFinEquiv (n : ℕ) :
    ((Fin n → ℝ) × (Fin n → ℝ)) ≃ₗ[ℝ] (Fin (2 * n) → ℝ) where
  toFun p := fun i ↦ Fin.append p.1 p.2 (Fin.cast (two_mul n) i)
  invFun w :=
    (fun i ↦ w (Fin.cast (two_mul n).symm (Fin.castAdd n i)),
     fun i ↦ w (Fin.cast (two_mul n).symm (Fin.natAdd n i)))
  left_inv p := by
    ext i
    · change Fin.append p.1 p.2
          (Fin.cast (two_mul n) (Fin.cast (two_mul n).symm (Fin.castAdd n i))) = p.1 i
      rw [show Fin.cast (two_mul n) (Fin.cast (two_mul n).symm (Fin.castAdd n i)) =
          Fin.castAdd n i from rfl, Fin.append_left]
    · change Fin.append p.1 p.2
          (Fin.cast (two_mul n) (Fin.cast (two_mul n).symm (Fin.natAdd n i))) = p.2 i
      rw [show Fin.cast (two_mul n) (Fin.cast (two_mul n).symm (Fin.natAdd n i)) =
          Fin.natAdd n i from rfl, Fin.append_right]
  right_inv w := by
    ext k
    dsimp only
    have hk : Fin.cast (two_mul n) k =
        finSumFinEquiv (finSumFinEquiv.symm (Fin.cast (two_mul n) k)) :=
      (finSumFinEquiv.apply_symm_apply _).symm
    rcases h : finSumFinEquiv.symm (Fin.cast (two_mul n) k) with i | i
    · have hcast : Fin.cast (two_mul n) k = Fin.castAdd n i := by
        rw [hk, h]; rfl
      rw [hcast, Fin.append_left]
      congr 1; exact Fin.ext (by rw [← hcast]; simp)
    · have hcast : Fin.cast (two_mul n) k = Fin.natAdd n i := by
        rw [hk, h]; rfl
      rw [hcast, Fin.append_right]
      congr 1; exact Fin.ext (by rw [← hcast]; simp)
  map_add' p q := by
    ext k
    simp only [Pi.add_apply]
    rcases h : finSumFinEquiv.symm (Fin.cast (two_mul n) k) with i | i
    · have hcast : Fin.cast (two_mul n) k = Fin.castAdd n i := by
        rw [← finSumFinEquiv.apply_symm_apply (Fin.cast (two_mul n) k), h]; rfl
      rw [hcast, Fin.append_left, Fin.append_left, Fin.append_left]; rfl
    · have hcast : Fin.cast (two_mul n) k = Fin.natAdd n i := by
        rw [← finSumFinEquiv.apply_symm_apply (Fin.cast (two_mul n) k), h]; rfl
      rw [hcast, Fin.append_right, Fin.append_right, Fin.append_right]; rfl
  map_smul' c p := by
    ext k
    simp only [Pi.smul_apply, RingHom.id_apply]
    rcases h : finSumFinEquiv.symm (Fin.cast (two_mul n) k) with i | i
    · have hcast : Fin.cast (two_mul n) k = Fin.castAdd n i := by
        rw [← finSumFinEquiv.apply_symm_apply (Fin.cast (two_mul n) k), h]; rfl
      rw [hcast, Fin.append_left, Fin.append_left]; rfl
    · have hcast : Fin.cast (two_mul n) k = Fin.natAdd n i := by
        rw [← finSumFinEquiv.apply_symm_apply (Fin.cast (two_mul n) k), h]; rfl
      rw [hcast, Fin.append_right, Fin.append_right]; rfl

/-- Forward evaluation of `pairToDoubleFinEquiv`. -/
@[simp]
theorem pairToDoubleFinEquiv_apply (n : ℕ) (u v : Fin n → ℝ) :
    pairToDoubleFinEquiv n (u, v) = fun i ↦ Fin.append u v (Fin.cast (two_mul n) i) :=
  rfl

/-- Inverse evaluation of `pairToDoubleFinEquiv`. -/
@[simp]
theorem pairToDoubleFinEquiv_symm_apply (n : ℕ) (w : Fin (2 * n) → ℝ) :
    (pairToDoubleFinEquiv n).symm w =
      (fun i ↦ w (Fin.cast (two_mul n).symm (Fin.castAdd n i)),
       fun i ↦ w (Fin.cast (two_mul n).symm (Fin.natAdd n i))) :=
  rfl

/-- Linear map `u ↦ [u ᵥ* X | u ᵥ* Y]` into `Fin (2 * n) → ℝ` forming the row space of `[X | Y]`. -/
@[expose] def rowVecMap {n : ℕ} (X Y : Matrix (Fin n) (Fin n) ℝ) :
    (Fin n → ℝ) →ₗ[ℝ] (Fin (2 * n) → ℝ) where
  toFun u := pairToDoubleFinEquiv n (u ᵥ* X, u ᵥ* Y)
  map_add' u₁ u₂ := by
    rw [Matrix.add_vecMul, Matrix.add_vecMul, ← Prod.mk_add_mk, map_add]
  map_smul' c u := by
    rw [Matrix.smul_vecMul, Matrix.smul_vecMul, ← Prod.smul_mk, map_smul, RingHom.id_apply]

/-- Definitional evaluation of `rowVecMap`. -/
@[simp]
theorem rowVecMap_apply {n : ℕ} (X Y : Matrix (Fin n) (Fin n) ℝ) (u : Fin n → ℝ) :
    rowVecMap X Y u = pairToDoubleFinEquiv n (u ᵥ* X, u ᵥ* Y) :=
  rfl

/-- The map `rowVecMap 1 T : u ↦ (u, u ᵥ* T)` is injective. -/
theorem rowVecMap_one_injective {n : ℕ} (T : Matrix (Fin n) (Fin n) ℝ) :
    Function.Injective (rowVecMap 1 T) := by
  intro u₁ u₂ hu
  have h' := (pairToDoubleFinEquiv n).injective hu
  have h1 := congr_arg Prod.fst h'
  simpa using h1

/-- The row subspace of the `n × 2n` block matrix `[X | Y]` in `Fin (2 * n) → ℝ`. -/
@[expose] def blockRowSubspace {n : ℕ} (X Y : Matrix (Fin n) (Fin n) ℝ) :
    Submodule ℝ (Fin (2 * n) → ℝ) :=
  LinearMap.range (rowVecMap X Y)

/-- Definitional equality for `blockRowSubspace`. -/
theorem blockRowSubspace_def {n : ℕ} (X Y : Matrix (Fin n) (Fin n) ℝ) :
    blockRowSubspace X Y = LinearMap.range (rowVecMap X Y) :=
  rfl

/-- Membership characterization for `blockRowSubspace`. -/
@[simp]
theorem mem_blockRowSubspace_iff {n : ℕ} {X Y : Matrix (Fin n) (Fin n) ℝ}
    {w : Fin (2 * n) → ℝ} :
    w ∈ blockRowSubspace X Y ↔ ∃ u : Fin n → ℝ, pairToDoubleFinEquiv n (u ᵥ* X, u ᵥ* Y) = w :=
  Iff.rfl

/-- Left multiplication by an invertible `n × n` matrix `Q` preserves `blockRowSubspace`:
`[Q * X | Q * Y]` and `[X | Y]` span the same subspace. -/
theorem blockRowSubspace_mul_left {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : IsUnit Q)
    (X Y : Matrix (Fin n) (Fin n) ℝ) :
    blockRowSubspace (Q * X) (Q * Y) = blockRowSubspace X Y := by
  let _ : Invertible Q := hQ.invertible
  ext w
  simp only [mem_blockRowSubspace_iff]
  refine ⟨fun ⟨u, hu⟩ ↦ ⟨u ᵥ* Q, ?_⟩, fun ⟨u, hu⟩ ↦ ⟨u ᵥ* Q⁻¹, ?_⟩⟩
  · simpa [Matrix.vecMul_vecMul] using hu
  · simpa [Matrix.vecMul_vecMul, Matrix.inv_mul_of_invertible, Matrix.vecMul_one] using hu

/-- Dimension of the row space of `[1 | T]` is `n`. -/
theorem finrank_blockRowSubspace_one {n : ℕ} (T : Matrix (Fin n) (Fin n) ℝ) :
    Module.finrank ℝ (blockRowSubspace 1 T) = n := by
  rw [blockRowSubspace_def, LinearMap.finrank_range_of_inj (rowVecMap_one_injective T),
    Module.finrank_pi, Fintype.card_fin]

/-- Canonical finite Grassmannian point in `Gr(n, 2n)` represented by `[I | T]`. -/
@[expose] def finiteGrassmannPoint {n : ℕ} (T : Matrix (Fin n) (Fin n) ℝ) :
    Grassmannian ℝ n (Fin (2 * n) → ℝ) :=
  ⟨blockRowSubspace 1 T, inferInstance, finrank_blockRowSubspace_one T⟩

/-- The underlying submodule of `finiteGrassmannPoint T` is `blockRowSubspace 1 T`. -/
@[simp]
theorem finiteGrassmannPoint_submodule {n : ℕ} (T : Matrix (Fin n) (Fin n) ℝ) :
    (finiteGrassmannPoint T).submodule = blockRowSubspace 1 T :=
  rfl

/-- Membership characterization for `finiteGrassmannPoint T`. -/
@[simp]
theorem mem_finiteGrassmannPoint_iff {n : ℕ} {T : Matrix (Fin n) (Fin n) ℝ}
    {w : Fin (2 * n) → ℝ} :
    w ∈ finiteGrassmannPoint T ↔ ∃ u : Fin n → ℝ, pairToDoubleFinEquiv n (u, u ᵥ* T) = w := by
  rw [← Grassmannian.mem_submodule_iff, finiteGrassmannPoint_submodule, mem_blockRowSubspace_iff]
  simp

/-- Uniqueness of the canonical matrix `T` representing `finiteGrassmannPoint T`. -/
theorem finiteGrassmannPoint_injective {n : ℕ} :
    Function.Injective (finiteGrassmannPoint (n := n)) := by
  intro T S hTS
  ext i j
  have hmem : pairToDoubleFinEquiv n (Pi.single i 1, (Pi.single i 1) ᵥ* T) ∈
      finiteGrassmannPoint S := by
    rw [← hTS, mem_finiteGrassmannPoint_iff]
    exact ⟨Pi.single i 1, rfl⟩
  rw [mem_finiteGrassmannPoint_iff] at hmem
  obtain ⟨u, hu⟩ := hmem
  have hpair := (pairToDoubleFinEquiv n).injective hu
  have hu_eq : u = Pi.single i 1 := congr_arg Prod.fst hpair
  have hv_eq := congr_arg (fun v : Fin n → ℝ ↦ v j) (congr_arg Prod.snd hpair)
  rw [hu_eq] at hv_eq
  simpa using hv_eq.symm

/-- Any block `[X | Y]` with `X` invertible represents `finiteGrassmannPoint (X⁻¹ * Y)`. -/
theorem blockRowSubspace_eq_finiteGrassmannPoint_of_isUnit {n : ℕ}
    {X : Matrix (Fin n) (Fin n) ℝ} (hX : IsUnit X) (Y : Matrix (Fin n) (Fin n) ℝ) :
    blockRowSubspace X Y = (finiteGrassmannPoint (X⁻¹ * Y)).submodule := by
  let _ : Invertible X := hX.invertible
  rw [finiteGrassmannPoint_submodule,
    ← blockRowSubspace_mul_left (Matrix.isUnit_nonsing_inv_iff.mpr hX) X Y,
    Matrix.inv_mul_of_invertible]

/-- **Lemma `kinez`**: For two finite points `[I | T]` and `[I | S]` in `Gr(n, 2n)`,
`d(M, N) = rank (T - S)`. -/
theorem lemma_kinez {n : ℕ} (T S : Matrix (Fin n) (Fin n) ℝ) :
    grassmannDist (finiteGrassmannPoint T) (finiteGrassmannPoint S) = (T - S).rank := by
  rw [grassmannDist_def, finiteGrassmannPoint_submodule, finiteGrassmannPoint_submodule]
  have hinf : blockRowSubspace 1 T ⊓ blockRowSubspace 1 S =
      Submodule.map (rowVecMap 1 T) (LinearMap.ker ((T - S)ᵀ).mulVecLin) := by
    ext w
    simp only [Submodule.mem_inf, mem_blockRowSubspace_iff, Matrix.vecMul_one,
      Submodule.mem_map, LinearMap.mem_ker, Matrix.mulVecLin_apply, rowVecMap_apply]
    refine ⟨fun ⟨⟨u, hu⟩, ⟨v, hv⟩⟩ ↦ ⟨u, ?_, hu⟩, fun ⟨u, hu_ker, hu⟩ ↦ ⟨⟨u, hu⟩, ⟨u, ?_⟩⟩⟩
    · have hpair := (pairToDoubleFinEquiv n).injective (hv.trans hu.symm)
      have huv : v = u := congr_arg Prod.fst hpair
      have hST : u ᵥ* T = v ᵥ* S := (congr_arg Prod.snd hpair).symm
      rw [← huv] at hST
      have hTS : u ᵥ* T - u ᵥ* S = 0 := by
        rw [← huv, hST, sub_self]
      rw [← Matrix.vecMul_sub, ← Matrix.mulVec_transpose] at hTS
      exact hTS
    · rw [← hu]
      congr 1
      rw [Matrix.mulVec_transpose, Matrix.vecMul_sub, sub_eq_zero] at hu_ker
      exact congr_arg (u, ·) hu_ker.symm
  have hfin_inf : Module.finrank ℝ
      (blockRowSubspace 1 T ⊓ blockRowSubspace 1 S : Submodule ℝ (Fin (2 * n) → ℝ)) =
      Module.finrank ℝ (LinearMap.ker ((T - S)ᵀ).mulVecLin) := by
    rw [hinf]
    exact (LinearEquiv.finrank_eq
      ((LinearMap.ker ((T - S)ᵀ).mulVecLin).equivMapOfInjective (rowVecMap 1 T)
        (rowVecMap_one_injective T))).symm
  have hrn := LinearMap.finrank_range_add_finrank_ker ((T - S)ᵀ).mulVecLin
  rw [Module.finrank_pi, Fintype.card_fin] at hrn
  have hrk : Module.finrank ℝ (LinearMap.range ((T - S)ᵀ).mulVecLin) = (T - S).rank := by
    change ((T - S)ᵀ).rank = (T - S).rank
    exact Matrix.rank_transpose _
  rw [hfin_inf]
  omega

/-- Two finite points `[I | T]` and `[I | S]` are adjacent (`d = 1`) iff `rank (T - S) = 1`. -/
theorem grassmannDist_eq_one_iff_rank_sub_eq_one {n : ℕ} (T S : Matrix (Fin n) (Fin n) ℝ) :
    grassmannDist (finiteGrassmannPoint T) (finiteGrassmannPoint S) = 1 ↔ (T - S).rank = 1 := by
  rw [lemma_kinez]

/-- Standard symplectic pairing on `ℝ^{2n}` corresponding to `K = [[0, I], [-I, 0]]`. -/
@[expose] def sympForm {n : ℕ} (w₁ w₂ : Fin (2 * n) → ℝ) : ℝ :=
  let p₁ := (pairToDoubleFinEquiv n).symm w₁
  let p₂ := (pairToDoubleFinEquiv n).symm w₂
  p₁.1 ⬝ᵥ p₂.2 - p₁.2 ⬝ᵥ p₂.1

/-- Evaluation of `sympForm` on concatenated pairs `(u₁, v₁)` and `(u₂, v₂)`. -/
theorem sympForm_pair {n : ℕ} (u₁ v₁ u₂ v₂ : Fin n → ℝ) :
    sympForm (pairToDoubleFinEquiv n (u₁, v₁)) (pairToDoubleFinEquiv n (u₂, v₂)) =
      u₁ ⬝ᵥ v₂ - v₁ ⬝ᵥ u₂ := by
  simp only [sympForm, LinearEquiv.symm_apply_apply]

/-- A subspace `M ≤ ℝ^{2n}` is self-dual (Lagrangian-isotropic) if `sympForm` vanishes on `M`. -/
@[expose] def IsSelfDualSubspace {n : ℕ} (M : Submodule ℝ (Fin (2 * n) → ℝ)) : Prop :=
  ∀ w₁ ∈ M, ∀ w₂ ∈ M, sympForm w₁ w₂ = 0

/-- Unfolding characterization of `IsSelfDualSubspace`. -/
@[simp, grind =]
theorem isSelfDualSubspace_iff {n : ℕ} {M : Submodule ℝ (Fin (2 * n) → ℝ)} :
    IsSelfDualSubspace M ↔ ∀ w₁ ∈ M, ∀ w₂ ∈ M, sympForm w₁ w₂ = 0 :=
  Iff.rfl

private lemma vecMul_dotProduct_vecMul {n : ℕ} (u z : Fin n → ℝ) (X Y : Matrix (Fin n) (Fin n) ℝ) :
    (u ᵥ* X) ⬝ᵥ (z ᵥ* Y) = u ⬝ᵥ (X * Yᵀ) *ᵥ z := by
  simp only [dotProduct, Matrix.vecMul, Matrix.mulVec, Matrix.mul_apply, Matrix.transpose_apply]
  calc ∑ j : Fin n, (∑ i : Fin n, u i * X i j) * (∑ k : Fin n, z k * Y k j)
    _ = ∑ j : Fin n, ∑ i : Fin n, ∑ k : Fin n, u i * X i j * (z k * Y k j) := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.mul_sum]
    _ = ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, u i * X i j * (z k * Y k j) := Finset.sum_comm
    _ = ∑ i : Fin n, u i * ∑ k : Fin n, (∑ j : Fin n, X i j * Y k j) * z k := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.sum_comm, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ by ring

/-- `blockRowSubspace X Y` is self-dual if and only if `X * Yᵀ = Y * Xᵀ`. -/
theorem isSelfDualSubspace_blockRowSubspace_iff {n : ℕ} (X Y : Matrix (Fin n) (Fin n) ℝ) :
    IsSelfDualSubspace (blockRowSubspace X Y) ↔ X * Yᵀ = Y * Xᵀ := by
  rw [isSelfDualSubspace_iff]
  refine ⟨fun h ↦ ?_, fun h w₁ hw₁ w₂ hw₂ ↦ ?_⟩
  · ext i j
    have h0 := h (rowVecMap X Y (Pi.single i 1)) ⟨Pi.single i 1, rfl⟩
      (rowVecMap X Y (Pi.single j 1)) ⟨Pi.single j 1, rfl⟩
    simp only [rowVecMap_apply, sympForm_pair, vecMul_dotProduct_vecMul] at h0
    have hdiff : (Pi.single i (1 : ℝ)) ⬝ᵥ (X * Yᵀ - Y * Xᵀ) *ᵥ (Pi.single j 1) = 0 := by
      simp only [Matrix.sub_mulVec, dotProduct_sub]
      exact h0
    have hdiff' : (X * Yᵀ) i j - (Y * Xᵀ) i j = 0 := by
      simpa [dotProduct, Matrix.mulVec_single, Matrix.sub_apply, Pi.single_apply, ite_mul, one_mul,
        zero_mul, Finset.sum_ite_eq, Finset.mem_univ] using hdiff
    exact sub_eq_zero.mp hdiff'
  · obtain ⟨u, rfl⟩ := hw₁
    obtain ⟨z, rfl⟩ := hw₂
    simp only [rowVecMap_apply, sympForm_pair, vecMul_dotProduct_vecMul, h, sub_self]

/-- A finite point `[I | T]` is self-dual if and only if `T` is symmetric (`T.IsSymm`). -/
theorem isSelfDualSubspace_finiteGrassmannPoint_iff {n : ℕ} (T : Matrix (Fin n) (Fin n) ℝ) :
    IsSelfDualSubspace (finiteGrassmannPoint T).submodule ↔ T.IsSymm := by
  rw [finiteGrassmannPoint_submodule, isSelfDualSubspace_blockRowSubspace_iff, Matrix.one_mul,
    Matrix.transpose_one, Matrix.mul_one]
  exact Iff.rfl

private def shearPairEquiv {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    ((Fin n → ℝ) × (Fin n → ℝ)) ≃ₗ[ℝ] ((Fin n → ℝ) × (Fin n → ℝ)) where
  toFun p := (p.1 + p.2 ᵥ* A, p.2)
  invFun p := (p.1 - p.2 ᵥ* A, p.2)
  left_inv p := by ext <;> simp
  right_inv p := by ext <;> simp
  map_add' p q := by ext <;> simp [Matrix.add_vecMul, add_add_add_comm]
  map_smul' c p := by ext <;> simp [Matrix.smul_vecMul]

/-- Invertible `2n × 2n` block transformation corresponding to right-multiplication by
`[[I, 0], [A, I]]` on row vectors `(u, v) ↦ (u + v ᵥ* A, v)`. -/
def mobiusBlockEquiv {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    (Fin (2 * n) → ℝ) ≃ₗ[ℝ] (Fin (2 * n) → ℝ) :=
  (pairToDoubleFinEquiv n).symm.trans ((shearPairEquiv A).trans (pairToDoubleFinEquiv n))

/-- Action of `mobiusBlockEquiv A` on concatenated pairs `(u, v)`. -/
theorem mobiusBlockEquiv_pair {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (u v : Fin n → ℝ) :
    mobiusBlockEquiv A (pairToDoubleFinEquiv n (u, v)) =
      pairToDoubleFinEquiv n (u + v ᵥ* A, v) := by
  rw [mobiusBlockEquiv, LinearEquiv.trans_apply, LinearEquiv.trans_apply,
    LinearEquiv.symm_apply_apply]
  rfl

/-- The inverse of `mobiusBlockEquiv A` is `mobiusBlockEquiv (-A)`. -/
@[simp]
theorem mobiusBlockEquiv_symm {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    (mobiusBlockEquiv A).symm = mobiusBlockEquiv (-A) := by
  ext w i
  simp [mobiusBlockEquiv, shearPairEquiv, Matrix.vecMul_neg, sub_eq_add_neg]

/-- Applying `mobiusBlockEquiv A` to the finite point `[I | X]` yields `[I | (X * A + I)⁻¹ * X]`
whenever `X * A + I` is invertible. -/
theorem mapEquiv_mobiusBlockEquiv_finiteGrassmannPoint {n : ℕ}
    (A : SymmetricMatrix n) {X : Matrix (Fin n) (Fin n) ℝ}
    (hX : IsUnit (X * (A : Matrix (Fin n) (Fin n) ℝ) + 1)) :
    Grassmannian.mapEquiv (mobiusBlockEquiv (A : Matrix (Fin n) (Fin n) ℝ))
      (finiteGrassmannPoint X) = finiteGrassmannPoint (psiMat A X) := by
  apply Grassmannian.ext
  rw [psiMat_def, Grassmannian.mapEquiv_submodule,
    ← blockRowSubspace_eq_finiteGrassmannPoint_of_isUnit hX X]
  ext w
  simp only [Submodule.mem_map, LinearEquiv.coe_coe, Grassmannian.mem_submodule_iff,
    mem_finiteGrassmannPoint_iff, mem_blockRowSubspace_iff]
  refine ⟨fun ⟨v, ⟨u, hu⟩, hv⟩ ↦ ⟨u, ?_⟩, fun ⟨u, hu⟩ ↦ ⟨pairToDoubleFinEquiv n (u, u ᵥ* X),
    ⟨u, rfl⟩, ?_⟩⟩
  · rw [← hv, ← hu, mobiusBlockEquiv_pair]
    congr 1; ext <;> simp [Matrix.vecMul_vecMul, Matrix.vecMul_add, Matrix.vecMul_one, add_comm]
  · rw [← hu, mobiusBlockEquiv_pair]
    congr 1; ext <;> simp [Matrix.vecMul_vecMul, Matrix.vecMul_add, Matrix.vecMul_one, add_comm]

/-- **Equation `(\ref{avavav})`** (matrix form): For `A ∈ S_n` and `X, Y` with `X A + I` and
`Y A + I` invertible, `rank (ψ_A(Y) - ψ_A(X)) = rank (Y - X)`. -/
theorem rank_psiMat_sub_eq_of_isUnit {n : ℕ} (A : SymmetricMatrix n)
    {X Y : Matrix (Fin n) (Fin n) ℝ}
    (hX : IsUnit (X * (A : Matrix (Fin n) (Fin n) ℝ) + 1))
    (hY : IsUnit (Y * (A : Matrix (Fin n) (Fin n) ℝ) + 1)) :
    (psiMat A Y - psiMat A X).rank = (Y - X).rank := by
  rw [← lemma_kinez (psiMat A Y) (psiMat A X),
    ← mapEquiv_mobiusBlockEquiv_finiteGrassmannPoint A hY,
    ← mapEquiv_mobiusBlockEquiv_finiteGrassmannPoint A hX,
    grassmannDist_mapEquiv, lemma_kinez]

/-- **Equation `(\ref{avavav})`**: For `A ∈ S_n` and `X, Y ∈ W_A` (in particular `X, Y ∈ U_A`),
`rank (ψ_A(Y) - ψ_A(X)) = rank (Y - X)`. -/
theorem rank_psiMat_sub_eq {n : ℕ} (A : SymmetricMatrix n) {X Y : SymmetricMatrix n}
    (hX : X ∈ domainW A) (hY : Y ∈ domainW A) :
    (psiMat A Y - psiMat A X).rank =
      ((Y : Matrix (Fin n) (Fin n) ℝ) - X).rank :=
  rank_psiMat_sub_eq_of_isUnit A hX hY

end GrassmannAndMobius

end Papers.arxiv_2606_20126
