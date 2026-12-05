module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Jang Soo Kim, Victor Reiner, and
Laura Schoenzeit, "Note on adjacency spectra for twice punctured hypercubes",
arXiv:2608.27887 (v1), https://arxiv.org/abs/2608.27887v1. Original paper copyright (c) 2026
Jang Soo Kim, Victor Reiner, and Laura Schoenzeit, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (Section 5 of
CC BY 4.0, https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import PaperLib.LinearAlgebra.Matrix.KacMatrix
public import Papers.arxiv_2608_27887.HypercubeSpectrum

/-!
# Common Eigenspaces and Walsh Difference Subspaces for Punctured Hypercubes

This module formalizes the first part of Section 3 of
Jang Soo Kim, Victor Reiner, and Laura Schoenzeit, *Note on adjacency spectra for twice punctured
hypercubes* (`arXiv:2608.27887v1`), constructing the once- and twice-punctured hypercube graphs
$\hat{Q}_n, \hat{\hat{Q}}_n$, the nested subspaces $\hat{\hat{V}} \le \hat{V} \le V$, the
transported adjacency endomorphisms, the $S_n$-permutation actions, and the common Walsh
difference eigenspaces $\hat{\hat{V}}_{n-2k}$.

## Main declarations (all in `namespace Papers.arxiv_2608_27887`)
- **Punctured hypercubes and nested spaces**: `PuncturedZModCube`, `TwicePuncturedZModCube`,
  `card_puncturedZModCube`, `card_twicePuncturedZModCube`, `puncturedHypercubeGraph`,
  `twicePuncturedHypercubeGraph`, `isBipartite_puncturedHypercubeGraph`,
  `isBipartite_twicePuncturedHypercubeGraph`, `puncturedCubeSpace`, `twicePuncturedCubeSpace`,
  `twicePuncturedCubeSpace_le_puncturedCubeSpace`, `puncturedCubeSpaceEquiv`,
  `twicePuncturedCubeSpaceEquiv`, `puncturedHypercubeAdjEnd`, `twicePuncturedHypercubeAdjEnd`,
  `puncturedEigenspaceEquiv`, `twicePuncturedEigenspaceEquiv`, `permPuncturedZModCube`,
  `permTwicePuncturedZModCube`, `permPuncturedHypercubeIso`, `permTwicePuncturedHypercubeIso`,
  `permPuncturedCubeSpaceLin`, `permTwicePuncturedCubeSpaceLin`.
- **Walsh difference eigenvectors and common eigenspaces $\hat{\hat{V}}_{n-2k}$**:
  `hypercubeWalshVec_sub_mem_puncturedCubeSpace`,
  `hypercubeWalshVec_sub_mem_twicePuncturedCubeSpace`,
  `hasEigenvector_zmodHypercubeGraph_walshVec_sub`,
  `hasEigenvector_puncturedHypercubeAdjEnd_walshVec_sub`,
  `hasEigenvector_puncturedHypercubeGraph_walshVec_sub`,
  `hasEigenvector_twicePuncturedHypercubeAdjEnd_walshVec_sub`,
  `hasEigenvector_twicePuncturedHypercubeGraph_walshVec_sub`, `commonHypercubeWeightSpace`,
  `puncturedCommonWeightSpace`, `twicePuncturedCommonWeightSpace`,
  `puncturedCommonWeightSpaceEquiv`, `twicePuncturedCommonWeightSpaceEquiv`.

## Source correspondence
Corresponds to `hypercube_spectra.tex` (`arXiv:2608.27887v1`),
Section 3 (`\label{sec:common-eigensapces}`, lines 350–440).

## Formalization Notes
None.
-/

@[expose] public section
namespace Papers.arxiv_2608_27887
open Finset Function SimpleGraph
open scoped Matrix Polynomial

/-! ### 1. Punctured Hypercubes $\hat{Q}_n, \hat{\hat{Q}}_n$ and Nested Subspaces
$\hat{\hat{V}} \le \hat{V} \le V$ -/

section PuncturedGraphsAndSpaces

/-- Vertex type $\mathbb{Z}_2^n \setminus \{\mathbb{0}_n\}$ of $\hat{Q}_n$. -/
abbrev PuncturedZModCube (n : ℕ) : Type := {u : Fin n → ZMod 2 // u ≠ zeroZModVertex n}

/-- Vertex type $\mathbb{Z}_2^n \setminus \{\mathbb{0}_n, \mathbb{1}_n\}$ of $\hat{\hat{Q}}_n$.
-/
abbrev TwicePuncturedZModCube (n : ℕ) : Type :=
  {u : Fin n → ZMod 2 // u ≠ zeroZModVertex n ∧ u ≠ allOnesZModVertex n}

/-- Exact vertex count $2^n - 1$ of `PuncturedZModCube n`. -/
theorem card_puncturedZModCube (n : ℕ) : Fintype.card (PuncturedZModCube n) = 2 ^ n - 1 := by
  rw [Fintype.card_subtype_compl, Fintype.card_pi]
  simp only [Fintype.card_fin, ZMod.card, prod_const, card_univ]
  have h1 : Fintype.card {u : Fin n → ZMod 2 // u = zeroZModVertex n} = 1 :=
    Fintype.card_unique
  rw [h1]

/-- Exact vertex count $2^n - 2$ of `TwicePuncturedZModCube n` for $1 \le n$. -/
theorem card_twicePuncturedZModCube {n : ℕ} (hn : 1 ≤ n) :
    Fintype.card (TwicePuncturedZModCube n) = 2 ^ n - 2 := by
  have hne : allOnesZModVertex n ≠ zeroZModVertex n :=
    (zeroZModVertex_ne_allOnesZModVertex_iff.mpr hn).symm
  have heq : (Finset.univ.filter fun u : Fin n → ZMod 2 ↦
      u ≠ zeroZModVertex n ∧ u ≠ allOnesZModVertex n) =
      (Finset.univ.erase (zeroZModVertex n)).erase (allOnesZModVertex n) := by
    ext u; simp [and_comm]
  rw [Fintype.card_subtype, heq,
    Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ _⟩),
    Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_pi]
  simp only [Fintype.card_fin, ZMod.card, prod_const, card_univ]; omega

/-- The once-punctured $n$-cube graph $\hat{Q}_n$ on $\mathbb{Z}_2^n \setminus \{\mathbb{0}_n\}$.
-/
def puncturedHypercubeGraph (n : ℕ) : SimpleGraph (PuncturedZModCube n) :=
  (zmodHypercubeGraph n).induce {u : Fin n → ZMod 2 | u ≠ zeroZModVertex n}

theorem puncturedHypercubeGraph_def (n : ℕ) :
    puncturedHypercubeGraph n =
      (zmodHypercubeGraph n).induce {u : Fin n → ZMod 2 | u ≠ zeroZModVertex n} := rfl

instance instDecidableRelPuncturedHypercubeGraphAdj (n : ℕ) :
    DecidableRel (puncturedHypercubeGraph n).Adj :=
  inferInstanceAs (DecidableRel ((zmodHypercubeGraph n).comap Subtype.val).Adj)

@[simp, grind =]
theorem puncturedHypercubeGraph_adj_iff {n : ℕ} {u v : PuncturedZModCube n} :
    (puncturedHypercubeGraph n).Adj u v ↔ hammingDist u.1 v.1 = 1 :=
  zmodHypercubeGraph_adj_iff_hammingDist

/-- The twice-punctured $n$-cube graph $\hat{\hat{Q}}_n$ on
$\mathbb{Z}_2^n \setminus \{\mathbb{0}_n, \mathbb{1}_n\}$. -/
def twicePuncturedHypercubeGraph (n : ℕ) : SimpleGraph (TwicePuncturedZModCube n) :=
  (zmodHypercubeGraph n).induce
    {u : Fin n → ZMod 2 | u ≠ zeroZModVertex n ∧ u ≠ allOnesZModVertex n}

theorem twicePuncturedHypercubeGraph_def (n : ℕ) :
    twicePuncturedHypercubeGraph n = (zmodHypercubeGraph n).induce
      {u : Fin n → ZMod 2 | u ≠ zeroZModVertex n ∧ u ≠ allOnesZModVertex n} := rfl

instance instDecidableRelTwicePuncturedHypercubeGraphAdj (n : ℕ) :
    DecidableRel (twicePuncturedHypercubeGraph n).Adj :=
  inferInstanceAs (DecidableRel ((zmodHypercubeGraph n).comap Subtype.val).Adj)

@[simp, grind =]
theorem twicePuncturedHypercubeGraph_adj_iff {n : ℕ} {u v : TwicePuncturedZModCube n} :
    (twicePuncturedHypercubeGraph n).Adj u v ↔ hammingDist u.1 v.1 = 1 :=
  zmodHypercubeGraph_adj_iff_hammingDist

/-- Every once-punctured hypercube graph `puncturedHypercubeGraph n` is bipartite. -/
theorem isBipartite_puncturedHypercubeGraph (n : ℕ) :
    (puncturedHypercubeGraph n).IsBipartite :=
  let ⟨c⟩ := isBipartite_zmodHypercubeGraph n; ⟨c.comp ⟨Subtype.val, fun h ↦ h⟩⟩

/-- Every twice-punctured hypercube graph `twicePuncturedHypercubeGraph n` is bipartite. -/
theorem isBipartite_twicePuncturedHypercubeGraph (n : ℕ) :
    (twicePuncturedHypercubeGraph n).IsBipartite :=
  let ⟨c⟩ := isBipartite_zmodHypercubeGraph n; ⟨c.comp ⟨Subtype.val, fun h ↦ h⟩⟩

/-- Subspace $\hat{V} \le \mathbb{R}^{\mathbb{Z}_2^n}$ where the $\mathbb{0}_n$-coordinate
vanishes. -/
def puncturedCubeSpace (n : ℕ) : Submodule ℝ ((Fin n → ZMod 2) → ℝ) where
  carrier := {g | g (zeroZModVertex n) = 0}
  add_mem' ha hb := by
    simp only [Set.mem_ofPred_eq] at ha hb ⊢; rw [Pi.add_apply, ha, hb, add_zero]
  zero_mem' := rfl
  smul_mem' r _ hx := by
    simp only [Set.mem_ofPred_eq] at hx ⊢; rw [Pi.smul_apply, smul_eq_mul, hx, mul_zero]

theorem puncturedCubeSpace_def (n : ℕ) :
    (puncturedCubeSpace n : Set ((Fin n → ZMod 2) → ℝ)) =
      {g | g (zeroZModVertex n) = 0} := rfl

@[simp, grind =]
theorem mem_puncturedCubeSpace_iff {n : ℕ} {g : (Fin n → ZMod 2) → ℝ} :
    g ∈ puncturedCubeSpace n ↔ g (zeroZModVertex n) = 0 := Iff.rfl

/-- Subspace $\hat{\hat{V}} \le \mathbb{R}^{\mathbb{Z}_2^n}$ where both the
$\mathbb{0}_n$- and $\mathbb{1}_n$-coordinates vanish. -/
def twicePuncturedCubeSpace (n : ℕ) : Submodule ℝ ((Fin n → ZMod 2) → ℝ) where
  carrier := {g | g (zeroZModVertex n) = 0 ∧ g (allOnesZModVertex n) = 0}
  add_mem' ha hb := by
    simp only [Set.mem_ofPred_eq] at ha hb ⊢
    exact ⟨by rw [Pi.add_apply, ha.1, hb.1, add_zero],
      by rw [Pi.add_apply, ha.2, hb.2, add_zero]⟩
  zero_mem' := ⟨rfl, rfl⟩
  smul_mem' r _ hx := by
    simp only [Set.mem_ofPred_eq] at hx ⊢
    exact ⟨by rw [Pi.smul_apply, smul_eq_mul, hx.1, mul_zero],
      by rw [Pi.smul_apply, smul_eq_mul, hx.2, mul_zero]⟩

theorem twicePuncturedCubeSpace_def (n : ℕ) :
    (twicePuncturedCubeSpace n : Set ((Fin n → ZMod 2) → ℝ)) =
      {g | g (zeroZModVertex n) = 0 ∧ g (allOnesZModVertex n) = 0} := rfl

@[simp, grind =]
theorem mem_twicePuncturedCubeSpace_iff {n : ℕ} {g : (Fin n → ZMod 2) → ℝ} :
    g ∈ twicePuncturedCubeSpace n ↔
      g (zeroZModVertex n) = 0 ∧ g (allOnesZModVertex n) = 0 := Iff.rfl

/-- Nested inclusion $\hat{\hat{V}} \le \hat{V}$. -/
theorem twicePuncturedCubeSpace_le_puncturedCubeSpace (n : ℕ) :
    twicePuncturedCubeSpace n ≤ puncturedCubeSpace n := fun _ hg ↦ hg.1

/-- `zmodCubeBasisVec u` belongs to `puncturedCubeSpace n` iff `u ≠ zeroZModVertex n`. -/
@[grind =]
theorem zmodCubeBasisVec_mem_puncturedCubeSpace_iff {n : ℕ} {u : Fin n → ZMod 2} :
    zmodCubeBasisVec u ∈ puncturedCubeSpace n ↔ u ≠ zeroZModVertex n := by simp [eq_comm]

/-- `zmodCubeBasisVec u` belongs to `twicePuncturedCubeSpace n` iff `u` avoids both poles. -/
@[grind =]
theorem zmodCubeBasisVec_mem_twicePuncturedCubeSpace_iff {n : ℕ} {u : Fin n → ZMod 2} :
    zmodCubeBasisVec u ∈ twicePuncturedCubeSpace n ↔
      u ≠ zeroZModVertex n ∧ u ≠ allOnesZModVertex n := by simp [eq_comm]

/-- Linear equivalence identifying `puncturedCubeSpace n` with `PuncturedZModCube n → ℝ`. -/
def puncturedCubeSpaceEquiv (n : ℕ) :
    puncturedCubeSpace n ≃ₗ[ℝ] (PuncturedZModCube n → ℝ) where
  toFun g u := g.1 u.1
  invFun f := ⟨fun v ↦ if hv : v ≠ zeroZModVertex n then f ⟨v, hv⟩ else 0, by simp⟩
  map_add' _ _ := rfl; map_smul' _ _ := rfl
  left_inv g := Subtype.ext <| funext fun v ↦ by
    dsimp only; by_cases hv : v ≠ zeroZModVertex n
    · exact dite_eq_left hv
    · rw [dite_eq_right (fun h ↦ absurd h hv), not_not.mp hv]; exact g.2.symm
  right_inv f := funext fun u ↦ dite_eq_left u.2

@[simp, grind =]
theorem puncturedCubeSpaceEquiv_apply (n : ℕ) (g : puncturedCubeSpace n)
    (u : PuncturedZModCube n) : puncturedCubeSpaceEquiv n g u = g.1 u.1 := rfl

@[simp, grind =]
theorem puncturedCubeSpaceEquiv_symm_apply_coe (n : ℕ) (f : PuncturedZModCube n → ℝ)
    (v : Fin n → ZMod 2) :
    ((puncturedCubeSpaceEquiv n).symm f : (Fin n → ZMod 2) → ℝ) v =
      if hv : v ≠ zeroZModVertex n then f ⟨v, hv⟩ else 0 := rfl

/-- `puncturedCubeSpaceEquiv n` preserves `dotProduct`. -/
@[simp]
theorem dotProduct_puncturedCubeSpaceEquiv {n : ℕ} (f g : puncturedCubeSpace n) :
    dotProduct (puncturedCubeSpaceEquiv n f) (puncturedCubeSpaceEquiv n g) =
      dotProduct f.1 g.1 := by
  simp only [dotProduct, puncturedCubeSpaceEquiv_apply]
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun v ↦ v ≠ zeroZModVertex n)]
  have h0 : ∑ v ∈ Finset.univ.filter (fun v ↦ ¬ v ≠ zeroZModVertex n), f.1 v * g.1 v = 0 :=
    Finset.sum_eq_zero fun v hv ↦ by
      rw [not_not.mp (Finset.mem_filter.mp hv).2, f.2, zero_mul]
  rw [h0, add_zero]
  exact (Finset.sum_subtype (Finset.univ.filter fun v ↦ v ≠ zeroZModVertex n)
    (fun _ ↦ by simp) (fun v ↦ f.1 v * g.1 v)).symm

/-- Dimension formula $\dim_{\mathbb{R}} \hat{V} = 2^n - 1$. -/
@[simp]
theorem finrank_puncturedCubeSpace (n : ℕ) :
    Module.finrank ℝ (puncturedCubeSpace n) = 2 ^ n - 1 := by
  rw [(puncturedCubeSpaceEquiv n).finrank_eq, Module.finrank_pi, card_puncturedZModCube]

/-- Linear equivalence identifying `twicePuncturedCubeSpace n` with `TwicePuncturedZModCube n → ℝ`.
-/
def twicePuncturedCubeSpaceEquiv (n : ℕ) :
    twicePuncturedCubeSpace n ≃ₗ[ℝ] (TwicePuncturedZModCube n → ℝ) where
  toFun g u := g.1 u.1
  invFun f := ⟨fun v ↦
      if hv : v ≠ zeroZModVertex n ∧ v ≠ allOnesZModVertex n then f ⟨v, hv⟩ else 0, by simp⟩
  map_add' _ _ := rfl; map_smul' _ _ := rfl
  left_inv g := Subtype.ext <| funext fun v ↦ by
    dsimp only; by_cases hv : v ≠ zeroZModVertex n ∧ v ≠ allOnesZModVertex n
    · exact dite_eq_left hv
    · rw [dite_eq_right (fun h ↦ absurd h hv)]
      rcases not_and_or.mp hv with hv0 | hv1
      · rw [not_not.mp hv0]; exact g.2.1.symm
      · rw [not_not.mp hv1]; exact g.2.2.symm
  right_inv f := funext fun u ↦ dite_eq_left u.2

@[simp, grind =]
theorem twicePuncturedCubeSpaceEquiv_apply (n : ℕ) (g : twicePuncturedCubeSpace n)
    (u : TwicePuncturedZModCube n) : twicePuncturedCubeSpaceEquiv n g u = g.1 u.1 := rfl

@[simp, grind =]
theorem twicePuncturedCubeSpaceEquiv_symm_apply_coe (n : ℕ) (f : TwicePuncturedZModCube n → ℝ)
    (v : Fin n → ZMod 2) :
    ((twicePuncturedCubeSpaceEquiv n).symm f : (Fin n → ZMod 2) → ℝ) v =
      if hv : v ≠ zeroZModVertex n ∧ v ≠ allOnesZModVertex n then f ⟨v, hv⟩ else 0 := rfl

/-- `twicePuncturedCubeSpaceEquiv n` preserves `dotProduct`. -/
@[simp]
theorem dotProduct_twicePuncturedCubeSpaceEquiv {n : ℕ} (f g : twicePuncturedCubeSpace n) :
    dotProduct (twicePuncturedCubeSpaceEquiv n f) (twicePuncturedCubeSpaceEquiv n g) =
      dotProduct f.1 g.1 := by
  simp only [dotProduct, twicePuncturedCubeSpaceEquiv_apply]
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
    (fun v ↦ v ≠ zeroZModVertex n ∧ v ≠ allOnesZModVertex n)]
  have h0 : ∑ v ∈ Finset.univ.filter
      (fun v ↦ ¬ (v ≠ zeroZModVertex n ∧ v ≠ allOnesZModVertex n)), f.1 v * g.1 v = 0 :=
    Finset.sum_eq_zero fun v hv ↦ by
      rcases not_and_or.mp (Finset.mem_filter.mp hv).2 with hv0 | hv1
      · rw [not_not.mp hv0, f.2.1, zero_mul]
      · rw [not_not.mp hv1, f.2.2, zero_mul]
  rw [h0, add_zero]
  exact (Finset.sum_subtype
    (Finset.univ.filter fun v ↦ v ≠ zeroZModVertex n ∧ v ≠ allOnesZModVertex n)
    (fun _ ↦ by simp) (fun v ↦ f.1 v * g.1 v)).symm

/-- Dimension formula $\dim_{\mathbb{R}} \hat{\hat{V}} = 2^n - 2$ for $1 \le n$. -/
theorem finrank_twicePuncturedCubeSpace {n : ℕ} (hn : 1 ≤ n) :
    Module.finrank ℝ (twicePuncturedCubeSpace n) = 2 ^ n - 2 := by
  rw [(twicePuncturedCubeSpaceEquiv n).finrank_eq, Module.finrank_pi,
    card_twicePuncturedZModCube hn]

/-- The adjacency operator $A_{\hat{Q}_n}$ on `puncturedCubeSpace n` ($\hat{V}$). -/
noncomputable def puncturedHypercubeAdjEnd (n : ℕ) : Module.End ℝ (puncturedCubeSpace n) :=
  (puncturedCubeSpaceEquiv n).symm.toLinearMap.comp
    (((puncturedHypercubeGraph n).adjMatrix ℝ).toLin'.comp
      (puncturedCubeSpaceEquiv n).toLinearMap)

theorem puncturedHypercubeAdjEnd_def (n : ℕ) :
    puncturedHypercubeAdjEnd n = (puncturedCubeSpaceEquiv n).symm.toLinearMap.comp
      (((puncturedHypercubeGraph n).adjMatrix ℝ).toLin'.comp
        (puncturedCubeSpaceEquiv n).toLinearMap) := rfl

@[simp, grind =]
theorem puncturedCubeSpaceEquiv_puncturedHypercubeAdjEnd {n : ℕ} (g : puncturedCubeSpace n) :
    puncturedCubeSpaceEquiv n (puncturedHypercubeAdjEnd n g) =
      ((puncturedHypercubeGraph n).adjMatrix ℝ).mulVec (puncturedCubeSpaceEquiv n g) := by
  simp [puncturedHypercubeAdjEnd_def]

/-- Coordinate formula for `puncturedHypercubeAdjEnd n`. -/
theorem puncturedHypercubeAdjEnd_apply_coe {n : ℕ} (g : puncturedCubeSpace n)
    (w : Fin n → ZMod 2) :
    (puncturedHypercubeAdjEnd n g : (Fin n → ZMod 2) → ℝ) w =
      if w ≠ zeroZModVertex n then (((zmodHypercubeGraph n).adjMatrix ℝ).mulVec g.1) w else 0 := by
  rw [puncturedHypercubeAdjEnd_def]
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, puncturedCubeSpaceEquiv_symm_apply_coe,
    Matrix.toLin'_apply]
  split_ifs with hw
  · rw [adjMatrix_mulVec_apply, adjMatrix_mulVec_apply,
      ← Finset.sum_filter_add_sum_filter_not ((zmodHypercubeGraph n).neighborFinset w)
        (fun v ↦ v ≠ zeroZModVertex n)]
    have h0 : ∑ v ∈ ((zmodHypercubeGraph n).neighborFinset w).filter
        (fun v ↦ ¬ v ≠ zeroZModVertex n), g.1 v = 0 :=
      Finset.sum_eq_zero fun v hv ↦ by rw [not_not.mp (Finset.mem_filter.mp hv).2]; exact g.2
    rw [h0, add_zero]
    refine Finset.sum_bij (fun u _ ↦ u.1) (fun u hu ↦ ?_) (fun _ _ _ _ h ↦ Subtype.ext h)
      (fun v hv ↦ ⟨⟨v, (Finset.mem_filter.mp hv).2⟩, ?_, rfl⟩) (fun _ _ ↦ rfl)
    · rw [Finset.mem_filter, mem_neighborFinset]
      exact ⟨(mem_neighborFinset (puncturedHypercubeGraph n) ⟨w, hw⟩ u).mp hu, u.2⟩
    · rw [mem_neighborFinset]
      exact (mem_neighborFinset (zmodHypercubeGraph n) w v).mp (Finset.mem_filter.mp hv).1
  · rfl

/-- Action of `puncturedHypercubeAdjEnd n` on $\mathbf{e}_u$ ($u \neq \mathbb{0}_n$). -/
theorem puncturedHypercubeAdjEnd_basisVec {n : ℕ} {u : Fin n → ZMod 2}
    (hu : u ≠ zeroZModVertex n) :
    (puncturedHypercubeAdjEnd n
        ⟨zmodCubeBasisVec u, zmodCubeBasisVec_mem_puncturedCubeSpace_iff.mpr hu⟩ :
        (Fin n → ZMod 2) → ℝ) =
      ∑ w ∈ Finset.univ.filter (fun w ↦ w ≠ zeroZModVertex n ∧ hammingDist u w = 1),
        zmodCubeBasisVec w := by
  ext v; rw [puncturedHypercubeAdjEnd_apply_coe, adjMatrix_zmodHypercubeGraph_mulVec_basisVec,
    Finset.sum_apply, Finset.sum_apply]
  simp only [zmodCubeBasisVec_apply, Finset.sum_ite_eq, Finset.mem_filter, Finset.mem_univ,
    true_and]
  by_cases hv : v ≠ zeroZModVertex n <;> simp [hv]

/-- The adjacency operator $A_{\hat{\hat{Q}}_n}$ on `twicePuncturedCubeSpace n` ($\hat{\hat{V}}$).
-/
noncomputable def twicePuncturedHypercubeAdjEnd (n : ℕ) :
    Module.End ℝ (twicePuncturedCubeSpace n) :=
  (twicePuncturedCubeSpaceEquiv n).symm.toLinearMap.comp
    (((twicePuncturedHypercubeGraph n).adjMatrix ℝ).toLin'.comp
      (twicePuncturedCubeSpaceEquiv n).toLinearMap)

theorem twicePuncturedHypercubeAdjEnd_def (n : ℕ) :
    twicePuncturedHypercubeAdjEnd n = (twicePuncturedCubeSpaceEquiv n).symm.toLinearMap.comp
      (((twicePuncturedHypercubeGraph n).adjMatrix ℝ).toLin'.comp
        (twicePuncturedCubeSpaceEquiv n).toLinearMap) := rfl

@[simp, grind =]
theorem twicePuncturedCubeSpaceEquiv_twicePuncturedHypercubeAdjEnd {n : ℕ}
    (g : twicePuncturedCubeSpace n) :
    twicePuncturedCubeSpaceEquiv n (twicePuncturedHypercubeAdjEnd n g) =
      ((twicePuncturedHypercubeGraph n).adjMatrix ℝ).mulVec
        (twicePuncturedCubeSpaceEquiv n g) := by
  simp [twicePuncturedHypercubeAdjEnd_def]

/-- Coordinate formula for `twicePuncturedHypercubeAdjEnd n`. -/
theorem twicePuncturedHypercubeAdjEnd_apply_coe {n : ℕ} (g : twicePuncturedCubeSpace n)
    (w : Fin n → ZMod 2) :
    (twicePuncturedHypercubeAdjEnd n g : (Fin n → ZMod 2) → ℝ) w =
      if w ≠ zeroZModVertex n ∧ w ≠ allOnesZModVertex n then
        (((zmodHypercubeGraph n).adjMatrix ℝ).mulVec g.1) w
      else 0 := by
  rw [twicePuncturedHypercubeAdjEnd_def]
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, twicePuncturedCubeSpaceEquiv_symm_apply_coe,
    Matrix.toLin'_apply]
  split_ifs with hw
  · rw [adjMatrix_mulVec_apply, adjMatrix_mulVec_apply,
      ← Finset.sum_filter_add_sum_filter_not ((zmodHypercubeGraph n).neighborFinset w)
        (fun v ↦ v ≠ zeroZModVertex n ∧ v ≠ allOnesZModVertex n)]
    have h0 : ∑ v ∈ ((zmodHypercubeGraph n).neighborFinset w).filter
        (fun v ↦ ¬ (v ≠ zeroZModVertex n ∧ v ≠ allOnesZModVertex n)), g.1 v = 0 :=
      Finset.sum_eq_zero fun v hv ↦ by
        rcases not_and_or.mp (Finset.mem_filter.mp hv).2 with hv0 | hv1
        · rw [not_not.mp hv0]; exact g.2.1
        · rw [not_not.mp hv1]; exact g.2.2
    rw [h0, add_zero]
    refine Finset.sum_bij (fun u _ ↦ u.1) (fun u hu ↦ ?_) (fun _ _ _ _ h ↦ Subtype.ext h)
      (fun v hv ↦ ⟨⟨v, (Finset.mem_filter.mp hv).2⟩, ?_, rfl⟩) (fun _ _ ↦ rfl)
    · rw [Finset.mem_filter, mem_neighborFinset]
      exact ⟨(mem_neighborFinset (twicePuncturedHypercubeGraph n) ⟨w, hw⟩ u).mp hu, u.2⟩
    · rw [mem_neighborFinset]
      exact (mem_neighborFinset (zmodHypercubeGraph n) w v).mp (Finset.mem_filter.mp hv).1
  · rfl

/-- Action of `twicePuncturedHypercubeAdjEnd n` on $\mathbf{e}_v$
($v \notin \{\mathbb{0}_n, \mathbb{1}_n\}$). -/
theorem twicePuncturedHypercubeAdjEnd_basisVec {n : ℕ} {v : Fin n → ZMod 2}
    (hv0 : v ≠ zeroZModVertex n) (hv1 : v ≠ allOnesZModVertex n) :
    (twicePuncturedHypercubeAdjEnd n
        ⟨zmodCubeBasisVec v,
          zmodCubeBasisVec_mem_twicePuncturedCubeSpace_iff.mpr ⟨hv0, hv1⟩⟩ :
        (Fin n → ZMod 2) → ℝ) =
      ∑ w ∈ Finset.univ.filter
        (fun w ↦ (w ≠ zeroZModVertex n ∧ w ≠ allOnesZModVertex n) ∧ hammingDist v w = 1),
        zmodCubeBasisVec w := by
  ext x; rw [twicePuncturedHypercubeAdjEnd_apply_coe, adjMatrix_zmodHypercubeGraph_mulVec_basisVec,
    Finset.sum_apply, Finset.sum_apply]
  simp only [zmodCubeBasisVec_apply, Finset.sum_ite_eq, Finset.mem_filter, Finset.mem_univ,
    true_and]
  by_cases hx : x ≠ zeroZModVertex n ∧ x ≠ allOnesZModVertex n <;> simp [hx]

/-- `puncturedCubeSpaceEquiv n` intertwines `puncturedHypercubeAdjEnd n` eigenspaces with
`(puncturedHypercubeGraph n).eigenspace θ`. -/
theorem puncturedCubeSpaceEquiv_mem_eigenspace_iff {n : ℕ} (θ : ℝ) (g : puncturedCubeSpace n) :
    puncturedCubeSpaceEquiv n g ∈ (puncturedHypercubeGraph n).eigenspace θ ↔
      g ∈ Module.End.eigenspace (puncturedHypercubeAdjEnd n) θ := by
  rw [mem_eigenspace_iff, Module.End.mem_eigenspace_iff,
    ← puncturedCubeSpaceEquiv_puncturedHypercubeAdjEnd, ← map_smul]
  exact (puncturedCubeSpaceEquiv n).injective.eq_iff

/-- Linear equivalence between `Module.End.eigenspace (puncturedHypercubeAdjEnd n) θ` and
`(puncturedHypercubeGraph n).eigenspace θ`. -/
noncomputable def puncturedEigenspaceEquiv (n : ℕ) (θ : ℝ) :
    Module.End.eigenspace (puncturedHypercubeAdjEnd n) θ ≃ₗ[ℝ]
      (puncturedHypercubeGraph n).eigenspace θ where
  toFun g := ⟨puncturedCubeSpaceEquiv n g.1,
    (puncturedCubeSpaceEquiv_mem_eigenspace_iff θ g.1).mpr g.2⟩
  invFun f := ⟨(puncturedCubeSpaceEquiv n).symm f.1, by
    rw [← puncturedCubeSpaceEquiv_mem_eigenspace_iff, LinearEquiv.apply_symm_apply]; exact f.2⟩
  map_add' x y := Subtype.ext (map_add (puncturedCubeSpaceEquiv n) x.1 y.1)
  map_smul' r x := Subtype.ext (map_smul (puncturedCubeSpaceEquiv n) r x.1)
  left_inv x := Subtype.ext ((puncturedCubeSpaceEquiv n).symm_apply_apply x.1)
  right_inv y := Subtype.ext ((puncturedCubeSpaceEquiv n).apply_symm_apply y.1)

/-- `twicePuncturedCubeSpaceEquiv n` intertwines `twicePuncturedHypercubeAdjEnd n` eigenspaces
with `(twicePuncturedHypercubeGraph n).eigenspace θ`. -/
theorem twicePuncturedCubeSpaceEquiv_mem_eigenspace_iff {n : ℕ} (θ : ℝ)
    (g : twicePuncturedCubeSpace n) :
    twicePuncturedCubeSpaceEquiv n g ∈ (twicePuncturedHypercubeGraph n).eigenspace θ ↔
      g ∈ Module.End.eigenspace (twicePuncturedHypercubeAdjEnd n) θ := by
  rw [mem_eigenspace_iff, Module.End.mem_eigenspace_iff,
    ← twicePuncturedCubeSpaceEquiv_twicePuncturedHypercubeAdjEnd, ← map_smul]
  exact (twicePuncturedCubeSpaceEquiv n).injective.eq_iff

/-- Linear equivalence between `Module.End.eigenspace (twicePuncturedHypercubeAdjEnd n) θ` and
`(twicePuncturedHypercubeGraph n).eigenspace θ`. -/
noncomputable def twicePuncturedEigenspaceEquiv (n : ℕ) (θ : ℝ) :
    Module.End.eigenspace (twicePuncturedHypercubeAdjEnd n) θ ≃ₗ[ℝ]
      (twicePuncturedHypercubeGraph n).eigenspace θ where
  toFun g := ⟨twicePuncturedCubeSpaceEquiv n g.1,
    (twicePuncturedCubeSpaceEquiv_mem_eigenspace_iff θ g.1).mpr g.2⟩
  invFun f := ⟨(twicePuncturedCubeSpaceEquiv n).symm f.1, by
    rw [← twicePuncturedCubeSpaceEquiv_mem_eigenspace_iff, LinearEquiv.apply_symm_apply]
    exact f.2⟩
  map_add' x y := Subtype.ext (map_add (twicePuncturedCubeSpaceEquiv n) x.1 y.1)
  map_smul' r x := Subtype.ext (map_smul (twicePuncturedCubeSpaceEquiv n) r x.1)
  left_inv x := Subtype.ext ((twicePuncturedCubeSpaceEquiv n).symm_apply_apply x.1)
  right_inv y := Subtype.ext ((twicePuncturedCubeSpaceEquiv n).apply_symm_apply y.1)

/-- Coordinate permutations preserve non-equality with $\mathbb{0}_n$. -/
theorem permZModCube_ne_zeroZModVertex {n : ℕ} (σ : Equiv.Perm (Fin n))
    {u : Fin n → ZMod 2} (hu : u ≠ zeroZModVertex n) : permZModCube σ u ≠ zeroZModVertex n :=
  fun h ↦ hu (by rw [← permZModCube_inv_self σ u, h, permZModCube_zeroZModVertex])

/-- Coordinate permutations preserve non-equality with $\mathbb{1}_n$. -/
theorem permZModCube_ne_allOnesZModVertex {n : ℕ} (σ : Equiv.Perm (Fin n))
    {u : Fin n → ZMod 2} (hu : u ≠ allOnesZModVertex n) :
    permZModCube σ u ≠ allOnesZModVertex n :=
  fun h ↦ hu (by rw [← permZModCube_inv_self σ u, h, permZModCube_allOnesZModVertex])

/-- Permutation of `PuncturedZModCube n` induced by `permZModCube σ`. -/
def permPuncturedZModCube {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    PuncturedZModCube n ≃ PuncturedZModCube n where
  toFun u := ⟨permZModCube σ u.1, permZModCube_ne_zeroZModVertex σ u.2⟩
  invFun u := ⟨permZModCube σ⁻¹ u.1, permZModCube_ne_zeroZModVertex σ⁻¹ u.2⟩
  left_inv u := Subtype.ext (permZModCube_inv_self σ u.1)
  right_inv u := Subtype.ext (permZModCube_self_inv σ u.1)

@[simp, grind =]
theorem permPuncturedZModCube_apply_coe {n : ℕ} (σ : Equiv.Perm (Fin n))
    (u : PuncturedZModCube n) : (permPuncturedZModCube σ u).1 = permZModCube σ u.1 := rfl

@[simp, grind =]
theorem permPuncturedZModCube_symm {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    (permPuncturedZModCube (n := n) σ).symm = permPuncturedZModCube σ⁻¹ := rfl

/-- Permutation of `TwicePuncturedZModCube n` induced by `permZModCube σ`. -/
def permTwicePuncturedZModCube {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    TwicePuncturedZModCube n ≃ TwicePuncturedZModCube n where
  toFun u := ⟨permZModCube σ u.1,
    ⟨permZModCube_ne_zeroZModVertex σ u.2.1, permZModCube_ne_allOnesZModVertex σ u.2.2⟩⟩
  invFun u := ⟨permZModCube σ⁻¹ u.1,
    ⟨permZModCube_ne_zeroZModVertex σ⁻¹ u.2.1, permZModCube_ne_allOnesZModVertex σ⁻¹ u.2.2⟩⟩
  left_inv u := Subtype.ext (permZModCube_inv_self σ u.1)
  right_inv u := Subtype.ext (permZModCube_self_inv σ u.1)

@[simp, grind =]
theorem permTwicePuncturedZModCube_apply_coe {n : ℕ} (σ : Equiv.Perm (Fin n))
    (u : TwicePuncturedZModCube n) :
    (permTwicePuncturedZModCube σ u).1 = permZModCube σ u.1 := rfl

@[simp, grind =]
theorem permTwicePuncturedZModCube_symm {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    (permTwicePuncturedZModCube (n := n) σ).symm = permTwicePuncturedZModCube σ⁻¹ := rfl

/-- Graph automorphism of `puncturedHypercubeGraph n` induced by `σ : Equiv.Perm (Fin n)`. -/
def permPuncturedHypercubeIso {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    puncturedHypercubeGraph n ≃g puncturedHypercubeGraph n where
  toEquiv := permPuncturedZModCube σ; map_rel_iff' := by simp

@[simp, grind =]
theorem permPuncturedHypercubeIso_apply {n : ℕ} (σ : Equiv.Perm (Fin n))
    (u : PuncturedZModCube n) : permPuncturedHypercubeIso σ u = permPuncturedZModCube σ u := rfl

@[simp, grind =]
theorem permPuncturedHypercubeIso_symm {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    (permPuncturedHypercubeIso (n := n) σ).symm = permPuncturedHypercubeIso σ⁻¹ := rfl

/-- Graph automorphism of `twicePuncturedHypercubeGraph n` induced by `σ : Equiv.Perm (Fin n)`. -/
def permTwicePuncturedHypercubeIso {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    twicePuncturedHypercubeGraph n ≃g twicePuncturedHypercubeGraph n where
  toEquiv := permTwicePuncturedZModCube σ; map_rel_iff' := by simp

@[simp, grind =]
theorem permTwicePuncturedHypercubeIso_apply {n : ℕ} (σ : Equiv.Perm (Fin n))
    (u : TwicePuncturedZModCube n) :
    permTwicePuncturedHypercubeIso σ u = permTwicePuncturedZModCube σ u := rfl

@[simp, grind =]
theorem permTwicePuncturedHypercubeIso_symm {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    (permTwicePuncturedHypercubeIso (n := n) σ).symm = permTwicePuncturedHypercubeIso σ⁻¹ := rfl

/-- Membership in `puncturedCubeSpace n` is invariant under `permZModCubeLin σ`. -/
theorem permZModCubeLin_mem_puncturedCubeSpace_iff {n : ℕ} (σ : Equiv.Perm (Fin n))
    (g : (Fin n → ZMod 2) → ℝ) :
    permZModCubeLin σ g ∈ puncturedCubeSpace n ↔ g ∈ puncturedCubeSpace n := by simp

/-- Membership in `twicePuncturedCubeSpace n` is invariant under `permZModCubeLin σ`. -/
theorem permZModCubeLin_mem_twicePuncturedCubeSpace_iff {n : ℕ} (σ : Equiv.Perm (Fin n))
    (g : (Fin n → ZMod 2) → ℝ) :
    permZModCubeLin σ g ∈ twicePuncturedCubeSpace n ↔ g ∈ twicePuncturedCubeSpace n := by simp

/-- Linear automorphism of `puncturedCubeSpace n` ($\hat{V}$) induced by `permZModCubeLin σ`. -/
def permPuncturedCubeSpaceLin {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    puncturedCubeSpace n ≃ₗ[ℝ] puncturedCubeSpace n where
  toFun g := ⟨permZModCubeLin σ g.1, (permZModCubeLin_mem_puncturedCubeSpace_iff σ g.1).mpr g.2⟩
  invFun g := ⟨permZModCubeLin σ⁻¹ g.1,
    (permZModCubeLin_mem_puncturedCubeSpace_iff σ⁻¹ g.1).mpr g.2⟩
  map_add' x y := Subtype.ext (map_add (permZModCubeLin σ) x.1 y.1)
  map_smul' r x := Subtype.ext (map_smul (permZModCubeLin σ) r x.1)
  left_inv x := Subtype.ext <| by
    dsimp only; rw [← permZModCubeLin_mul_apply, inv_mul_cancel, permZModCubeLin_one,
      LinearEquiv.refl_apply]
  right_inv x := Subtype.ext <| by
    dsimp only; rw [← permZModCubeLin_mul_apply, mul_inv_cancel, permZModCubeLin_one,
      LinearEquiv.refl_apply]

@[simp, grind =]
theorem permPuncturedCubeSpaceLin_apply_coe {n : ℕ} (σ : Equiv.Perm (Fin n))
    (g : puncturedCubeSpace n) :
    (permPuncturedCubeSpaceLin σ g : (Fin n → ZMod 2) → ℝ) = permZModCubeLin σ g.1 := rfl

/-- Linear automorphism of `twicePuncturedCubeSpace n` ($\hat{\hat{V}}$) induced by
`permZModCubeLin σ`. -/
def permTwicePuncturedCubeSpaceLin {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    twicePuncturedCubeSpace n ≃ₗ[ℝ] twicePuncturedCubeSpace n where
  toFun g := ⟨permZModCubeLin σ g.1,
    (permZModCubeLin_mem_twicePuncturedCubeSpace_iff σ g.1).mpr g.2⟩
  invFun g := ⟨permZModCubeLin σ⁻¹ g.1,
    (permZModCubeLin_mem_twicePuncturedCubeSpace_iff σ⁻¹ g.1).mpr g.2⟩
  map_add' x y := Subtype.ext (map_add (permZModCubeLin σ) x.1 y.1)
  map_smul' r x := Subtype.ext (map_smul (permZModCubeLin σ) r x.1)
  left_inv x := Subtype.ext <| by
    dsimp only; rw [← permZModCubeLin_mul_apply, inv_mul_cancel, permZModCubeLin_one,
      LinearEquiv.refl_apply]
  right_inv x := Subtype.ext <| by
    dsimp only; rw [← permZModCubeLin_mul_apply, mul_inv_cancel, permZModCubeLin_one,
      LinearEquiv.refl_apply]

@[simp, grind =]
theorem permTwicePuncturedCubeSpaceLin_apply_coe {n : ℕ} (σ : Equiv.Perm (Fin n))
    (g : twicePuncturedCubeSpace n) :
    (permTwicePuncturedCubeSpaceLin σ g : (Fin n → ZMod 2) → ℝ) = permZModCubeLin σ g.1 := rfl

/-- `permPuncturedCubeSpaceLin σ` commutes with `puncturedHypercubeAdjEnd n`. -/
theorem puncturedHypercubeAdjEnd_permPuncturedCubeSpaceLin {n : ℕ} (σ : Equiv.Perm (Fin n))
    (g : puncturedCubeSpace n) :
    puncturedHypercubeAdjEnd n (permPuncturedCubeSpaceLin σ g) =
      permPuncturedCubeSpaceLin σ (puncturedHypercubeAdjEnd n g) := by
  apply Subtype.ext; ext w
  rw [puncturedHypercubeAdjEnd_apply_coe, permPuncturedCubeSpaceLin_apply_coe,
    adjMatrix_zmodHypercubeGraph_mulVec_permZModCubeLin, permZModCubeLin_apply,
    permPuncturedCubeSpaceLin_apply_coe, permZModCubeLin_apply, puncturedHypercubeAdjEnd_apply_coe]
  have hiff : w ≠ zeroZModVertex n ↔ permZModCube σ⁻¹ w ≠ zeroZModVertex n :=
    ⟨permZModCube_ne_zeroZModVertex σ⁻¹, fun h hw ↦ h (by simp [hw])⟩
  by_cases hw : w ≠ zeroZModVertex n
  · rw [ite_eq_left hw, ite_eq_left (hiff.mp hw)]
  · rw [ite_eq_right hw, ite_eq_right (mt hiff.mpr hw)]

/-- `permPuncturedCubeSpaceLin σ` preserves eigenspaces of `puncturedHypercubeAdjEnd n`. -/
theorem permPuncturedCubeSpaceLin_mem_eigenspace_iff {n : ℕ} (σ : Equiv.Perm (Fin n)) (θ : ℝ)
    (g : puncturedCubeSpace n) :
    permPuncturedCubeSpaceLin σ g ∈ Module.End.eigenspace (puncturedHypercubeAdjEnd n) θ ↔
      g ∈ Module.End.eigenspace (puncturedHypercubeAdjEnd n) θ := by
  rw [Module.End.mem_eigenspace_iff, Module.End.mem_eigenspace_iff,
    puncturedHypercubeAdjEnd_permPuncturedCubeSpaceLin, ← map_smul]
  exact (permPuncturedCubeSpaceLin σ).injective.eq_iff

/-- `permTwicePuncturedCubeSpaceLin σ` commutes with `twicePuncturedHypercubeAdjEnd n`. -/
theorem twicePuncturedHypercubeAdjEnd_permTwicePuncturedCubeSpaceLin {n : ℕ}
    (σ : Equiv.Perm (Fin n)) (g : twicePuncturedCubeSpace n) :
    twicePuncturedHypercubeAdjEnd n (permTwicePuncturedCubeSpaceLin σ g) =
      permTwicePuncturedCubeSpaceLin σ (twicePuncturedHypercubeAdjEnd n g) := by
  apply Subtype.ext; ext w
  rw [twicePuncturedHypercubeAdjEnd_apply_coe, permTwicePuncturedCubeSpaceLin_apply_coe,
    adjMatrix_zmodHypercubeGraph_mulVec_permZModCubeLin, permZModCubeLin_apply,
    permTwicePuncturedCubeSpaceLin_apply_coe, permZModCubeLin_apply,
    twicePuncturedHypercubeAdjEnd_apply_coe]
  have hiff : (w ≠ zeroZModVertex n ∧ w ≠ allOnesZModVertex n) ↔
      (permZModCube σ⁻¹ w ≠ zeroZModVertex n ∧ permZModCube σ⁻¹ w ≠ allOnesZModVertex n) :=
    ⟨fun ⟨h0, h1⟩ ↦ ⟨permZModCube_ne_zeroZModVertex σ⁻¹ h0,
        permZModCube_ne_allOnesZModVertex σ⁻¹ h1⟩,
      fun ⟨h0, h1⟩ ↦ ⟨fun hw ↦ h0 (by simp [hw]), fun hw ↦ h1 (by simp [hw])⟩⟩
  by_cases hw : w ≠ zeroZModVertex n ∧ w ≠ allOnesZModVertex n
  · rw [ite_eq_left hw, ite_eq_left (hiff.mp hw)]
  · rw [ite_eq_right hw, ite_eq_right (mt hiff.mpr hw)]

/-- `permTwicePuncturedCubeSpaceLin σ` preserves eigenspaces of `twicePuncturedHypercubeAdjEnd n`.
-/
theorem permTwicePuncturedCubeSpaceLin_mem_eigenspace_iff {n : ℕ} (σ : Equiv.Perm (Fin n))
    (θ : ℝ) (g : twicePuncturedCubeSpace n) :
    permTwicePuncturedCubeSpaceLin σ g ∈
        Module.End.eigenspace (twicePuncturedHypercubeAdjEnd n) θ ↔
      g ∈ Module.End.eigenspace (twicePuncturedHypercubeAdjEnd n) θ := by
  rw [Module.End.mem_eigenspace_iff, Module.End.mem_eigenspace_iff,
    twicePuncturedHypercubeAdjEnd_permTwicePuncturedCubeSpaceLin, ← map_smul]
  exact (permTwicePuncturedCubeSpaceLin σ).injective.eq_iff

end PuncturedGraphsAndSpaces

/-! ### 2. Walsh Difference Eigenvectors and Common Eigenspaces $\hat{\hat{V}}_{n-2k}$ -/

section CommonEigenspaces

/-- Any $\theta$-eigenvector of `zmodHypercubeGraph n` in `puncturedCubeSpace n` lies in the
$\theta$-eigenspace of `puncturedHypercubeAdjEnd n`. -/
theorem mem_eigenspace_puncturedHypercubeAdjEnd_of_mem_eigenspace {n : ℕ} {θ : ℝ}
    {g : (Fin n → ZMod 2) → ℝ} (hg : g ∈ puncturedCubeSpace n)
    (heig : g ∈ (zmodHypercubeGraph n).eigenspace θ) :
    (⟨g, hg⟩ : puncturedCubeSpace n) ∈ Module.End.eigenspace (puncturedHypercubeAdjEnd n) θ := by
  rw [Module.End.mem_eigenspace_iff]; apply Subtype.ext; ext w
  rw [puncturedHypercubeAdjEnd_apply_coe, (mem_eigenspace_iff _ _ _).mp heig]
  by_cases hw : w ≠ zeroZModVertex n
  · simp [hw]
  · push Not at hw; subst hw; simp [mem_puncturedCubeSpace_iff.mp hg]

/-- Any $\theta$-eigenvector of `zmodHypercubeGraph n` in `twicePuncturedCubeSpace n` lies in the
$\theta$-eigenspace of `twicePuncturedHypercubeAdjEnd n`. -/
theorem mem_eigenspace_twicePuncturedHypercubeAdjEnd_of_mem_eigenspace {n : ℕ} {θ : ℝ}
    {g : (Fin n → ZMod 2) → ℝ} (hg : g ∈ twicePuncturedCubeSpace n)
    (heig : g ∈ (zmodHypercubeGraph n).eigenspace θ) :
    (⟨g, hg⟩ : twicePuncturedCubeSpace n) ∈
      Module.End.eigenspace (twicePuncturedHypercubeAdjEnd n) θ := by
  rw [Module.End.mem_eigenspace_iff]; apply Subtype.ext; ext w
  rw [twicePuncturedHypercubeAdjEnd_apply_coe, (mem_eigenspace_iff _ _ _).mp heig]
  by_cases hw : w ≠ zeroZModVertex n ∧ w ≠ allOnesZModVertex n
  · simp [hw]
  · simp only [hw, ↓reduceIte, Submodule.coe_smul_of_tower, Pi.smul_apply, smul_eq_mul]
    rcases not_and_or.mp hw with hw0 | hw1
    · rw [not_not.mp hw0, hg.1, mul_zero]
    · rw [not_not.mp hw1, hg.2, mul_zero]

/-- Every Walsh difference $E_u - E_v$ lies in `puncturedCubeSpace n` ($\hat{V}$). -/
theorem hypercubeWalshVec_sub_mem_puncturedCubeSpace {n : ℕ} (u v : Fin n → ZMod 2) :
    hypercubeWalshVec u - hypercubeWalshVec v ∈ puncturedCubeSpace n := by
  rw [mem_puncturedCubeSpace_iff, Pi.sub_apply, hypercubeWalshVec_zeroZModVertex,
    hypercubeWalshVec_zeroZModVertex, sub_self]

/-- Whenever $\omega(u) = \omega(v)$, $E_u - E_v$ lies in `twicePuncturedCubeSpace n`
($\hat{\hat{V}}$). -/
theorem hypercubeWalshVec_sub_mem_twicePuncturedCubeSpace {n : ℕ} {u v : Fin n → ZMod 2}
    (hw : zmodHammingWeight u = zmodHammingWeight v) :
    hypercubeWalshVec u - hypercubeWalshVec v ∈ twicePuncturedCubeSpace n := by
  rw [mem_twicePuncturedCubeSpace_iff]
  refine ⟨hypercubeWalshVec_sub_mem_puncturedCubeSpace u v, ?_⟩
  rw [Pi.sub_apply, hypercubeWalshVec_allOnesZModVertex, hypercubeWalshVec_allOnesZModVertex, hw,
    sub_self]

@[simp, grind =]
theorem hypercubeWalshVec_sub_ne_zero_iff {n : ℕ} {u v : Fin n → ZMod 2} :
    hypercubeWalshVec u - hypercubeWalshVec v ≠ 0 ↔ u ≠ v := by
  rw [sub_ne_zero, (linearIndependent_hypercubeWalshVec n).injective.ne_iff]

/-- If $u \neq v$ in $\mathbb{Z}_2^n$ share weight $k$, then $1 \le k$ and $k + 1 \le n$. -/
theorem weight_bounds_of_ne_of_zmodHammingWeight_eq {n k : ℕ} {u v : Fin n → ZMod 2}
    (huv : u ≠ v) (hu : zmodHammingWeight u = k) (hv : zmodHammingWeight v = k) :
    1 ≤ k ∧ k + 1 ≤ n := by
  have hle : k ≤ n := hu ▸ zmodHammingWeight_le u
  have hk0 : k ≠ 0 := fun h0 ↦ huv <| by
    rw [zmodHammingWeight_eq_zero_iff_eq_zeroZModVertex.mp (hu.trans h0),
      zmodHammingWeight_eq_zero_iff_eq_zeroZModVertex.mp (hv.trans h0)]
  have hkn : k ≠ n := fun hn ↦ huv <| by
    rw [zmodHammingWeight_eq_iff_eq_allOnesZModVertex.mp (hu.trans hn),
      zmodHammingWeight_eq_iff_eq_allOnesZModVertex.mp (hv.trans hn)]
  omega

/-- Distinct vertices $u \neq v$ of equal weight $k$ exist iff $1 \le k \le n - 1$. -/
theorem exists_ne_zmodHammingWeight_eq_iff {n k : ℕ} :
    (∃ u v : Fin n → ZMod 2, u ≠ v ∧ zmodHammingWeight u = k ∧ zmodHammingWeight v = k) ↔
      1 ≤ k ∧ k ≤ n - 1 := by
  refine ⟨fun ⟨u, v, huv, hu, hv⟩ ↦ ?_, fun ⟨hk1, hkn⟩ ↦ ?_⟩
  · have hb := weight_bounds_of_ne_of_zmodHammingWeight_eq huv hu hv; omega
  · have hlt : 1 < Fintype.card {u : Fin n → ZMod 2 // zmodHammingWeight u = k} := by
      rw [card_zmodWeightSlice]
      by_contra hle
      have hch1 : n.choose k = 0 ∨ n.choose k = 1 := by omega
      rcases hch1 with h0 | h1
      · have hpos := Nat.choose_pos (by omega : k ≤ n); omega
      · rcases Nat.choose_eq_one_iff.mp h1 with h0 | hn <;> omega
    obtain ⟨u, v, huv⟩ := Fintype.one_lt_card_iff.mp hlt
    exact ⟨u.1, v.1, Subtype.val_injective.ne huv, u.2, v.2⟩

/-- For $\omega(u) = \omega(v) = k$, $E_u - E_v$ lies in `(zmodHypercubeGraph n).eigenspace
(n - 2k)`. -/
theorem hypercubeWalshVec_sub_mem_eigenspace {n k : ℕ} {u v : Fin n → ZMod 2}
    (hu : zmodHammingWeight u = k) (hv : zmodHammingWeight v = k) :
    hypercubeWalshVec u - hypercubeWalshVec v ∈
      (zmodHypercubeGraph n).eigenspace ((n : ℝ) - 2 * (k : ℝ)) :=
  Submodule.sub_mem _ (hu ▸ hypercubeWalshVec_mem_eigenspace u)
    (hv ▸ hypercubeWalshVec_mem_eigenspace v)

/-- **Common Walsh difference eigenvector for $Q_n$**. -/
theorem hasEigenvector_zmodHypercubeGraph_walshVec_sub {n k : ℕ} {u v : Fin n → ZMod 2}
    (huv : u ≠ v) (hu : zmodHammingWeight u = k) (hv : zmodHammingWeight v = k) :
    Module.End.HasEigenvector ((zmodHypercubeGraph n).adjMatrix ℝ).toLin'
      ((n : ℝ) - 2 * (k : ℝ)) (hypercubeWalshVec u - hypercubeWalshVec v) := by
  rw [Module.End.hasEigenvector_iff, Module.End.mem_eigenspace_iff]
  exact ⟨(mem_eigenspace_iff _ _ _).mp (hypercubeWalshVec_sub_mem_eigenspace hu hv),
    hypercubeWalshVec_sub_ne_zero_iff.mpr huv⟩

/-- **Common Walsh difference eigenvector for $\hat{Q}_n$ on $\hat{V}$**. -/
theorem hasEigenvector_puncturedHypercubeAdjEnd_walshVec_sub {n k : ℕ} {u v : Fin n → ZMod 2}
    (huv : u ≠ v) (hu : zmodHammingWeight u = k) (hv : zmodHammingWeight v = k) :
    Module.End.HasEigenvector (puncturedHypercubeAdjEnd n) ((n : ℝ) - 2 * (k : ℝ))
      ⟨hypercubeWalshVec u - hypercubeWalshVec v,
        hypercubeWalshVec_sub_mem_puncturedCubeSpace u v⟩ :=
  ⟨mem_eigenspace_puncturedHypercubeAdjEnd_of_mem_eigenspace _
      (hypercubeWalshVec_sub_mem_eigenspace hu hv),
    fun h0 ↦ hypercubeWalshVec_sub_ne_zero_iff.mpr huv (congrArg Subtype.val h0)⟩

/-- **Common Walsh difference eigenvector for $\hat{Q}_n$** on `PuncturedZModCube n → ℝ`. -/
theorem hasEigenvector_puncturedHypercubeGraph_walshVec_sub {n k : ℕ} {u v : Fin n → ZMod 2}
    (huv : u ≠ v) (hu : zmodHammingWeight u = k) (hv : zmodHammingWeight v = k) :
    Module.End.HasEigenvector ((puncturedHypercubeGraph n).adjMatrix ℝ).toLin'
      ((n : ℝ) - 2 * (k : ℝ))
      (puncturedCubeSpaceEquiv n
        ⟨hypercubeWalshVec u - hypercubeWalshVec v,
          hypercubeWalshVec_sub_mem_puncturedCubeSpace u v⟩) := by
  have heig := hasEigenvector_puncturedHypercubeAdjEnd_walshVec_sub huv hu hv
  rw [Module.End.hasEigenvector_iff, Module.End.mem_eigenspace_iff, Matrix.toLin'_apply,
    ← mem_eigenspace_iff, puncturedCubeSpaceEquiv_mem_eigenspace_iff]
  exact ⟨heig.1, (map_ne_zero_iff (puncturedCubeSpaceEquiv n)
    (puncturedCubeSpaceEquiv n).injective).mpr heig.2⟩

/-- **Common Walsh difference eigenvector for $\hat{\hat{Q}}_n$ on $\hat{\hat{V}}$**. -/
theorem hasEigenvector_twicePuncturedHypercubeAdjEnd_walshVec_sub {n k : ℕ}
    {u v : Fin n → ZMod 2} (huv : u ≠ v) (hu : zmodHammingWeight u = k)
    (hv : zmodHammingWeight v = k) :
    Module.End.HasEigenvector (twicePuncturedHypercubeAdjEnd n) ((n : ℝ) - 2 * (k : ℝ))
      ⟨hypercubeWalshVec u - hypercubeWalshVec v,
        hypercubeWalshVec_sub_mem_twicePuncturedCubeSpace (hu.trans hv.symm)⟩ :=
  ⟨mem_eigenspace_twicePuncturedHypercubeAdjEnd_of_mem_eigenspace _
      (hypercubeWalshVec_sub_mem_eigenspace hu hv),
    fun h0 ↦ hypercubeWalshVec_sub_ne_zero_iff.mpr huv (congrArg Subtype.val h0)⟩

/-- **Common Walsh difference eigenvector for $\hat{\hat{Q}}_n$** on
`TwicePuncturedZModCube n → ℝ`. -/
theorem hasEigenvector_twicePuncturedHypercubeGraph_walshVec_sub {n k : ℕ}
    {u v : Fin n → ZMod 2} (huv : u ≠ v) (hu : zmodHammingWeight u = k)
    (hv : zmodHammingWeight v = k) :
    Module.End.HasEigenvector ((twicePuncturedHypercubeGraph n).adjMatrix ℝ).toLin'
      ((n : ℝ) - 2 * (k : ℝ))
      (twicePuncturedCubeSpaceEquiv n
        ⟨hypercubeWalshVec u - hypercubeWalshVec v,
          hypercubeWalshVec_sub_mem_twicePuncturedCubeSpace (hu.trans hv.symm)⟩) := by
  have heig := hasEigenvector_twicePuncturedHypercubeAdjEnd_walshVec_sub huv hu hv
  rw [Module.End.hasEigenvector_iff, Module.End.mem_eigenspace_iff, Matrix.toLin'_apply,
    ← mem_eigenspace_iff, twicePuncturedCubeSpaceEquiv_mem_eigenspace_iff]
  exact ⟨heig.1, (map_ne_zero_iff (twicePuncturedCubeSpaceEquiv n)
    (twicePuncturedCubeSpaceEquiv n).injective).mpr heig.2⟩

/-- The common weight-$k$ Walsh-difference subspace $\hat{\hat{V}}_{n-2k}$. -/
noncomputable def commonHypercubeWeightSpace (n k : ℕ) :
    Submodule ℝ ((Fin n → ZMod 2) → ℝ) :=
  Submodule.span ℝ {hypercubeWalshVec u - hypercubeWalshVec v |
    (u : Fin n → ZMod 2) (v : Fin n → ZMod 2)
    (_ : zmodHammingWeight u = k) (_ : zmodHammingWeight v = k)}

theorem commonHypercubeWeightSpace_def (n k : ℕ) :
    commonHypercubeWeightSpace n k = Submodule.span ℝ
      {hypercubeWalshVec u - hypercubeWalshVec v |
        (u : Fin n → ZMod 2) (v : Fin n → ZMod 2)
        (_ : zmodHammingWeight u = k) (_ : zmodHammingWeight v = k)} := rfl

/-- Every $E_u - E_v$ with $\omega(u) = \omega(v) = k$ lies in `commonHypercubeWeightSpace n k`.
-/
theorem hypercubeWalshVec_sub_mem_commonHypercubeWeightSpace {n k : ℕ} {u v : Fin n → ZMod 2}
    (hu : zmodHammingWeight u = k) (hv : zmodHammingWeight v = k) :
    hypercubeWalshVec u - hypercubeWalshVec v ∈ commonHypercubeWeightSpace n k :=
  Submodule.subset_span ⟨u, v, hu, hv, rfl⟩

/-- `commonHypercubeWeightSpace n k ≤ hypercubeWeightSpace n k`. -/
theorem commonHypercubeWeightSpace_le_hypercubeWeightSpace (n k : ℕ) :
    commonHypercubeWeightSpace n k ≤ hypercubeWeightSpace n k := by
  rw [commonHypercubeWeightSpace_def, Submodule.span_le]
  rintro _ ⟨u, v, hu, hv, rfl⟩
  exact Submodule.sub_mem _ (hypercubeWalshVec_mem_hypercubeWeightSpace hu)
    (hypercubeWalshVec_mem_hypercubeWeightSpace hv)

/-- `commonHypercubeWeightSpace n k ≤ twicePuncturedCubeSpace n` ($\hat{\hat{V}}$). -/
theorem commonHypercubeWeightSpace_le_twicePuncturedCubeSpace (n k : ℕ) :
    commonHypercubeWeightSpace n k ≤ twicePuncturedCubeSpace n := by
  rw [commonHypercubeWeightSpace_def, Submodule.span_le]
  rintro _ ⟨u, v, hu, hv, rfl⟩
  exact hypercubeWalshVec_sub_mem_twicePuncturedCubeSpace (hu.trans hv.symm)

/-- `commonHypercubeWeightSpace n k ≤ puncturedCubeSpace n` ($\hat{V}$). -/
theorem commonHypercubeWeightSpace_le_puncturedCubeSpace (n k : ℕ) :
    commonHypercubeWeightSpace n k ≤ puncturedCubeSpace n :=
  (commonHypercubeWeightSpace_le_twicePuncturedCubeSpace n k).trans
    (twicePuncturedCubeSpace_le_puncturedCubeSpace n)

@[simp]
theorem commonHypercubeWeightSpace_zero (n : ℕ) : commonHypercubeWeightSpace n 0 = ⊥ := by
  rw [commonHypercubeWeightSpace_def, Submodule.span_eq_bot]
  rintro _ ⟨u, v, hu, hv, rfl⟩
  rw [zmodHammingWeight_eq_zero_iff_eq_zeroZModVertex.mp hu,
    zmodHammingWeight_eq_zero_iff_eq_zeroZModVertex.mp hv, sub_self]

@[simp]
theorem commonHypercubeWeightSpace_self (n : ℕ) : commonHypercubeWeightSpace n n = ⊥ := by
  rw [commonHypercubeWeightSpace_def, Submodule.span_eq_bot]
  rintro _ ⟨u, v, hu, hv, rfl⟩
  rw [zmodHammingWeight_eq_iff_eq_allOnesZModVertex.mp hu,
    zmodHammingWeight_eq_iff_eq_allOnesZModVertex.mp hv, sub_self]

theorem commonHypercubeWeightSpace_eq_bot_of_gt {n k : ℕ} (hk : n < k) :
    commonHypercubeWeightSpace n k = ⊥ := by
  rw [commonHypercubeWeightSpace_def, Submodule.span_eq_bot]
  rintro _ ⟨u, _, hu, _, rfl⟩; exact absurd (hu ▸ zmodHammingWeight_le u) (not_le.mpr hk)

/-- Embedded common weight-$k$ subspace inside `puncturedCubeSpace n` ($\hat{V}$). -/
noncomputable def puncturedCommonWeightSpace (n k : ℕ) : Submodule ℝ (puncturedCubeSpace n) :=
  (commonHypercubeWeightSpace n k).comap (puncturedCubeSpace n).subtype

theorem puncturedCommonWeightSpace_def (n k : ℕ) :
    puncturedCommonWeightSpace n k =
      (commonHypercubeWeightSpace n k).comap (puncturedCubeSpace n).subtype := rfl

@[simp, grind =]
theorem mem_puncturedCommonWeightSpace_iff {n k : ℕ} {g : puncturedCubeSpace n} :
    g ∈ puncturedCommonWeightSpace n k ↔ g.1 ∈ commonHypercubeWeightSpace n k := Iff.rfl

/-- `puncturedCommonWeightSpace n k` lies in the $(n - 2k)$-eigenspace of
`puncturedHypercubeAdjEnd n`. -/
theorem puncturedCommonWeightSpace_le_eigenspace (n k : ℕ) :
    puncturedCommonWeightSpace n k ≤
      Module.End.eigenspace (puncturedHypercubeAdjEnd n) ((n : ℝ) - 2 * (k : ℝ)) := fun g hg ↦
  mem_eigenspace_puncturedHypercubeAdjEnd_of_mem_eigenspace g.2 <| by
    rw [eigenspace_zmodHypercubeGraph_eq]
    exact commonHypercubeWeightSpace_le_hypercubeWeightSpace n k hg

/-- Embedded common weight-$k$ subspace inside `twicePuncturedCubeSpace n` ($\hat{\hat{V}}$). -/
noncomputable def twicePuncturedCommonWeightSpace (n k : ℕ) :
    Submodule ℝ (twicePuncturedCubeSpace n) :=
  (commonHypercubeWeightSpace n k).comap (twicePuncturedCubeSpace n).subtype

theorem twicePuncturedCommonWeightSpace_def (n k : ℕ) :
    twicePuncturedCommonWeightSpace n k =
      (commonHypercubeWeightSpace n k).comap (twicePuncturedCubeSpace n).subtype := rfl

@[simp, grind =]
theorem mem_twicePuncturedCommonWeightSpace_iff {n k : ℕ} {g : twicePuncturedCubeSpace n} :
    g ∈ twicePuncturedCommonWeightSpace n k ↔ g.1 ∈ commonHypercubeWeightSpace n k := Iff.rfl

/-- `twicePuncturedCommonWeightSpace n k` lies in the $(n - 2k)$-eigenspace of
`twicePuncturedHypercubeAdjEnd n`. -/
theorem twicePuncturedCommonWeightSpace_le_eigenspace (n k : ℕ) :
    twicePuncturedCommonWeightSpace n k ≤
      Module.End.eigenspace (twicePuncturedHypercubeAdjEnd n) ((n : ℝ) - 2 * (k : ℝ)) :=
  fun g hg ↦ mem_eigenspace_twicePuncturedHypercubeAdjEnd_of_mem_eigenspace g.2 <| by
    rw [eigenspace_zmodHypercubeGraph_eq]
    exact commonHypercubeWeightSpace_le_hypercubeWeightSpace n k hg

/-- Linear equivalence identifying `puncturedCommonWeightSpace n k` with
`commonHypercubeWeightSpace n k`. -/
noncomputable def puncturedCommonWeightSpaceEquiv (n k : ℕ) :
    puncturedCommonWeightSpace n k ≃ₗ[ℝ] commonHypercubeWeightSpace n k where
  toFun x := ⟨x.1.1, x.2⟩
  invFun y := ⟨⟨y.1, commonHypercubeWeightSpace_le_puncturedCubeSpace n k y.2⟩, y.2⟩
  map_add' _ _ := rfl; map_smul' _ _ := rfl; left_inv _ := rfl; right_inv _ := rfl

/-- Linear equivalence identifying `twicePuncturedCommonWeightSpace n k` with
`commonHypercubeWeightSpace n k`. -/
noncomputable def twicePuncturedCommonWeightSpaceEquiv (n k : ℕ) :
    twicePuncturedCommonWeightSpace n k ≃ₗ[ℝ] commonHypercubeWeightSpace n k where
  toFun x := ⟨x.1.1, x.2⟩
  invFun y := ⟨⟨y.1, commonHypercubeWeightSpace_le_twicePuncturedCubeSpace n k y.2⟩, y.2⟩
  map_add' _ _ := rfl; map_smul' _ _ := rfl; left_inv _ := rfl; right_inv _ := rfl

@[simp]
theorem permZModCubeLin_mem_commonHypercubeWeightSpace_iff {n k : ℕ} (σ : Equiv.Perm (Fin n))
    (g : (Fin n → ZMod 2) → ℝ) :
    permZModCubeLin σ g ∈ commonHypercubeWeightSpace n k ↔
      g ∈ commonHypercubeWeightSpace n k := by
  have hle : ∀ τ : Equiv.Perm (Fin n), ∀ f ∈ commonHypercubeWeightSpace n k,
      permZModCubeLin τ f ∈ commonHypercubeWeightSpace n k := by
    intro τ
    have hmap : Submodule.map (permZModCubeLin τ).toLinearMap (commonHypercubeWeightSpace n k) ≤
        commonHypercubeWeightSpace n k := by
      rw [commonHypercubeWeightSpace_def, Submodule.map_span_le]
      rintro _ ⟨u, v, hu, hv, rfl⟩
      simp only [LinearEquiv.coe_coe, map_sub, permZModCubeLin_hypercubeWalshVec]
      exact hypercubeWalshVec_sub_mem_commonHypercubeWeightSpace (by simp [hu]) (by simp [hv])
    exact fun f hf ↦ hmap (Submodule.mem_map_of_mem hf)
  refine ⟨fun h ↦ ?_, hle σ g⟩
  have hinv := hle σ⁻¹ (permZModCubeLin σ g) h
  rwa [← permZModCubeLin_mul_apply, inv_mul_cancel, permZModCubeLin_one, LinearEquiv.refl_apply]
    at hinv

end CommonEigenspaces

end Papers.arxiv_2608_27887
