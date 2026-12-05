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

public import Papers.arxiv_2608_27887.RadialSubspaces

/-!
# Kac Matrix Realizations of Adjacency Operators on Punctured Hypercube Radial Subspaces

This module formalizes the concluding matrix-realization results of Section 3
(`\label{sec:common-eigensapces}`, lines 520–560) of Jang Soo Kim, Victor Reiner, and
Laura Schoenzeit, *Note on adjacency spectra for twice punctured hypercubes* (`arXiv:2608.27887v1`):

1. **Action of $A_{Q_n}$ on weight indicators**:
   `adjMatrix_zmodHypercubeGraph_mulVec_weightIndicatorVec` establishes
   $A_{Q_n} e_k = (k + 1) e_{k+1} + (n - k + 1) e_{k-1}$.
2. **Invariance and restricted adjacency endomorphisms**: invariance of $U, \hat{U}, \hat{\hat{U}}$
   under $A_{Q_n}, A_{\hat{Q}_n}, A_{\hat{\hat{Q}}_n}$, defining the restricted operators
   `radialAdjEnd`, `puncturedRadialAdjEnd`, and `twicePuncturedRadialAdjEnd`.
3. **Matrix identities ($K^T, L, M$)**:
   - `toMatrix_radialAdjEnd_radialIndicatorBasis`: matrix of $A_{Q_n}|_U$ in
     $(e_0, \dots, e_n)$ is `Matrix.kacMatrixTranspose ℝ n` ($K^T$).
   - `toMatrix_puncturedRadialAdjEnd_puncturedIndicatorBasis`: matrix of
     $A_{\hat{Q}_n}|_{\hat{U}}$ in $(e_1, \dots, e_n)$ is `Matrix.trailingKacSubmatrix ℝ n` ($L$).
   - `toMatrix_twicePuncturedRadialAdjEnd_twicePuncturedIndicatorBasis`: matrix of
     $A_{\hat{\hat{Q}}_n}|_{\hat{\hat{U}}}$ in $(e_1, \dots, e_{n-1})$ is
     `Matrix.interiorKacSubmatrix ℝ n` ($M$).

## Main declarations (all in `namespace Papers.arxiv_2608_27887`)
- `adjMatrix_zmodHypercubeGraph_mulVec_weightIndicatorVec`,
  `adjMatrix_zmodHypercubeGraph_mulVec_mem_radialWalshSpace`,
  `puncturedHypercubeAdjEnd_mem_puncturedRadialSubspace`,
  `twicePuncturedHypercubeAdjEnd_mem_twicePuncturedRadialSubspace`.
- `radialAdjEnd`, `puncturedRadialAdjEnd`, `twicePuncturedRadialAdjEnd`.
- `toMatrix_radialAdjEnd_radialIndicatorBasis`,
  `toMatrix_puncturedRadialAdjEnd_puncturedIndicatorBasis`,
  `toMatrix_twicePuncturedRadialAdjEnd_twicePuncturedIndicatorBasis`.

## Source correspondence
Corresponds to `hypercube_spectra.tex` (`arXiv:2608.27887v1`),
Section 3 (`\label{sec:common-eigensapces}`, lines 520–560).

## Formalization Notes
None.
-/

@[expose] public section
namespace Papers.arxiv_2608_27887
open Finset Function SimpleGraph
open scoped Matrix Polynomial

section KacMatrixRealizations

private lemma zmodHammingWeight_add_single_one {n : ℕ} (w : Fin n → ZMod 2) (i : Fin n) :
    zmodHammingWeight (w + Pi.single i (1 : ZMod 2)) =
      if w i = 0 then zmodHammingWeight w + 1 else zmodHammingWeight w - 1 := by
  rw [zmodHammingWeight_eq_card_ones, zmodHammingWeight_eq_card_ones]
  have hcoord : ∀ j : Fin n, (w + Pi.single (M := fun _ ↦ ZMod 2) i 1) j =
      if j = i then w i + 1 else w j := fun j ↦ by
    rw [Pi.add_apply]; by_cases hji : j = i
    · subst hji; rw [Pi.single_eq_same, ite_eq_left rfl]
    · rw [Pi.single_eq_of_ne hji, add_zero, ite_eq_right hji]
  by_cases hwi : w i = 0
  · rw [ite_eq_left hwi]
    have hflt : (Finset.univ.filter fun j : Fin n ↦
        (w + Pi.single (M := fun _ ↦ ZMod 2) i 1) j = 1) =
        insert i (Finset.univ.filter fun j : Fin n ↦ w j = 1) := by
      ext j; rw [Finset.mem_filter, Finset.mem_insert, Finset.mem_filter, hcoord j]
      by_cases hji : j = i
      · subst hji; simp [hwi]
      · simp [hji]
    rw [hflt, Finset.card_insert_of_notMem (by simp [hwi])]
  · have hwi1 : w i = 1 := by
      generalize w i = x at hwi ⊢; fin_cases x
      · exact (hwi rfl).elim
      · rfl
    rw [ite_eq_right hwi]
    have hflt : (Finset.univ.filter fun j : Fin n ↦
        (w + Pi.single (M := fun _ ↦ ZMod 2) i 1) j = 1) =
        (Finset.univ.filter fun j : Fin n ↦ w j = 1).erase i := by
      ext j; rw [Finset.mem_filter, Finset.mem_erase, Finset.mem_filter, hcoord j]
      by_cases hji : j = i
      · subst hji; have h2 : (1 + 1 : ZMod 2) ≠ 1 := by decide
        simp [hwi1, h2]
      · simp [hji]
    rw [hflt]
    exact Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwi1⟩)

private lemma card_neighbors_of_weight {n k : ℕ} (w : Fin n → ZMod 2) :
    (Finset.univ.filter fun v : Fin n → ZMod 2 ↦
        hammingDist w v = 1 ∧ zmodHammingWeight v = k).card =
      if zmodHammingWeight w + 1 = k then n - zmodHammingWeight w
      else if zmodHammingWeight w = k + 1 then zmodHammingWeight w
      else 0 := by
  have hbij : (Finset.univ.filter fun v : Fin n → ZMod 2 ↦
      hammingDist w v = 1 ∧ zmodHammingWeight v = k) =
      (Finset.univ.filter fun i : Fin n ↦
        zmodHammingWeight (w + Pi.single i 1) = k).image
        (fun i : Fin n ↦ w + Pi.single i 1) := by
    ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    rw [← zmodHypercubeGraph_adj_iff_hammingDist, zmodHypercubeGraph_adj_iff_exists_add_single]
    exact ⟨fun ⟨⟨i, hi⟩, hvk⟩ ↦ ⟨i, hi ▸ hvk, hi.symm⟩,
      fun ⟨i, hik, hiv⟩ ↦ ⟨⟨i, hiv.symm⟩, hiv ▸ hik⟩⟩
  rw [hbij, Finset.card_image_of_injective _ (add_single_one_injective w)]
  have hcard1 : (Finset.univ.filter fun i : Fin n ↦ w i = 1).card = zmodHammingWeight w :=
    (zmodHammingWeight_eq_card_ones w).symm
  have hcard0 : (Finset.univ.filter fun i : Fin n ↦ w i = 0).card = n - zmodHammingWeight w := by
    have hpart := Finset.card_filter_add_card_filter_not
      (s := Finset.univ) (p := fun i : Fin n ↦ w i = 0)
    have hnot : (Finset.univ.filter fun i : Fin n ↦ ¬ w i = 0) =
        Finset.univ.filter fun i : Fin n ↦ w i = 1 := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have hx : w i = 0 ∨ w i = 1 := by generalize w i = x; fin_cases x <;> [left; right] <;> rfl
      rcases hx with h0 | h1
      · simp [h0]
      · simp [h1]
    rw [hnot, hcard1, Finset.card_univ, Fintype.card_fin] at hpart; omega
  split_ifs with h1 h2
  · have hflt : (Finset.univ.filter fun i : Fin n ↦
        zmodHammingWeight (w + Pi.single i (1 : ZMod 2)) = k) =
        Finset.univ.filter fun i : Fin n ↦ w i = 0 := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and,
        zmodHammingWeight_add_single_one]
      by_cases hwi : w i = 0
      · simp [hwi, h1]
      · simp [hwi]; omega
    rw [hflt, hcard0]
  · have h1pos : 1 ≤ zmodHammingWeight w := by omega
    have hflt : (Finset.univ.filter fun i : Fin n ↦
        zmodHammingWeight (w + Pi.single i (1 : ZMod 2)) = k) =
        Finset.univ.filter fun i : Fin n ↦ w i = 1 := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and,
        zmodHammingWeight_add_single_one]
      by_cases hwi : w i = 0
      · simp [hwi]; omega
      · have hwi1 : w i = 1 := by
          generalize w i = x at hwi ⊢; fin_cases x
          · exact (hwi rfl).elim
          · rfl
        simp [hwi1]; omega
    rw [hflt, hcard1]
  · refine Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun i _ ↦ ?_)
    rw [zmodHammingWeight_add_single_one]; by_cases hwi : w i = 0
    · simp [hwi, h1]
    · simp only [hwi, ↓reduceIte]
      by_cases hw0 : zmodHammingWeight w = 0
      · exfalso; have := zmodHammingWeight_eq_zero_iff_eq_zeroZModVertex.mp hw0
        subst this; exact hwi (zeroZModVertex_apply n i)
      · omega

/-- Action of $A_{Q_n}$ on weight indicator $e_k$ ($k \le n$):
$A_{Q_n} e_k = (k + 1) e_{k+1} + (n - k + 1) e_{k-1}$. -/
theorem adjMatrix_zmodHypercubeGraph_mulVec_weightIndicatorVec {n k : ℕ} (hk : k ≤ n) :
    ((zmodHypercubeGraph n).adjMatrix ℝ).mulVec (weightIndicatorVec n k) =
      (if k + 1 ≤ n then ((k + 1 : ℕ) : ℝ) • weightIndicatorVec n (k + 1) else 0) +
      (if 1 ≤ k then ((n - k + 1 : ℕ) : ℝ) • weightIndicatorVec n (k - 1) else 0) := by
  ext w; rw [adjMatrix_mulVec_apply, Pi.add_apply]
  have hsum : ∑ v ∈ (zmodHypercubeGraph n).neighborFinset w, weightIndicatorVec n k v =
      ((Finset.univ.filter fun v : Fin n → ZMod 2 ↦
        hammingDist w v = 1 ∧ zmodHammingWeight v = k).card : ℝ) := by
    rw [neighborFinset_zmodHypercubeGraph_eq_filter]
    simp only [weightIndicatorVec_apply, Finset.sum_boole, Finset.filter_filter]
  rw [hsum, card_neighbors_of_weight]
  have hwle : zmodHammingWeight w ≤ n := zmodHammingWeight_le w
  by_cases hk1 : k + 1 ≤ n <;> by_cases hk0 : 1 ≤ k
  · simp only [hk1, ↓reduceIte, hk0, Pi.smul_apply, smul_eq_mul, weightIndicatorVec_apply]
    split_ifs <;> first | (exfalso; omega) | exact_mod_cast (by omega : _ = _)
  · simp only [hk1, ↓reduceIte, hk0, Pi.smul_apply, smul_eq_mul, weightIndicatorVec_apply,
      Pi.zero_apply, add_zero]
    split_ifs <;> first | (exfalso; omega) | exact_mod_cast (by omega : _ = _)
  · simp only [hk1, ↓reduceIte, hk0, Pi.smul_apply, smul_eq_mul, weightIndicatorVec_apply,
      Pi.zero_apply, zero_add]
    split_ifs <;> first | (exfalso; omega) | exact_mod_cast (by omega : _ = _)
  · simp only [hk1, ↓reduceIte, hk0, Pi.zero_apply, add_zero]
    split_ifs <;> first | (exfalso; omega) | simp

/-- Invariance of `radialWalshSpace n` ($U$) under $A_{Q_n}$. -/
theorem adjMatrix_zmodHypercubeGraph_mulVec_mem_radialWalshSpace {n : ℕ}
    {g : (Fin n → ZMod 2) → ℝ} (hg : g ∈ radialWalshSpace n) :
    ((zmodHypercubeGraph n).adjMatrix ℝ).mulVec g ∈ radialWalshSpace n := by
  rw [radialWalshSpace_eq_span_weightIndicatorVec] at hg ⊢
  induction hg using Submodule.span_induction with
  | mem x hx =>
    rcases hx with ⟨k, rfl⟩
    change ((zmodHypercubeGraph n).adjMatrix ℝ).mulVec (weightIndicatorVec n k.val) ∈ _
    rw [adjMatrix_zmodHypercubeGraph_mulVec_weightIndicatorVec (Nat.le_of_lt_succ k.isLt)]
    refine Submodule.add_mem _ ?_ ?_
    · split_ifs with h
      · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨k.val + 1, by omega⟩, rfl⟩)
      · exact Submodule.zero_mem _
    · split_ifs with h
      · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨k.val - 1, by omega⟩, rfl⟩)
      · exact Submodule.zero_mem _
  | zero => simp [Matrix.mulVec_zero]
  | add x y _ _ hx hy => rw [Matrix.mulVec_add]; exact Submodule.add_mem _ hx hy
  | smul c x _ hx => rw [Matrix.mulVec_smul]; exact Submodule.smul_mem _ c hx

/-- Invariance of `puncturedRadialSubspace n` ($\hat{U}$) under `puncturedHypercubeAdjEnd n`. -/
theorem puncturedHypercubeAdjEnd_mem_puncturedRadialSubspace {n : ℕ}
    {g : puncturedCubeSpace n} (hg : g ∈ puncturedRadialSubspace n) :
    puncturedHypercubeAdjEnd n g ∈ puncturedRadialSubspace n := by
  rw [mem_puncturedRadialSubspace_iff, mem_radialWalshSpace_iff_perm_fixed] at hg ⊢
  intro σ; have heq := puncturedHypercubeAdjEnd_permPuncturedCubeSpaceLin σ g
  rw [show permPuncturedCubeSpaceLin σ g = g from Subtype.ext (hg σ)] at heq
  exact (congrArg Subtype.val heq).symm

/-- Invariance of `twicePuncturedRadialSubspace n` ($\hat{\hat{U}}$) under
`twicePuncturedHypercubeAdjEnd n`. -/
theorem twicePuncturedHypercubeAdjEnd_mem_twicePuncturedRadialSubspace {n : ℕ}
    {g : twicePuncturedCubeSpace n} (hg : g ∈ twicePuncturedRadialSubspace n) :
    twicePuncturedHypercubeAdjEnd n g ∈ twicePuncturedRadialSubspace n := by
  rw [mem_twicePuncturedRadialSubspace_iff, mem_radialWalshSpace_iff_perm_fixed] at hg ⊢
  intro σ; have heq := twicePuncturedHypercubeAdjEnd_permTwicePuncturedCubeSpaceLin σ g
  rw [show permTwicePuncturedCubeSpaceLin σ g = g from Subtype.ext (hg σ)] at heq
  exact (congrArg Subtype.val heq).symm

/-- Restricted adjacency endomorphism $A_{Q_n}|_U$ on `radialWalshSpace n`. -/
noncomputable def radialAdjEnd (n : ℕ) : Module.End ℝ (radialWalshSpace n) :=
  ((zmodHypercubeGraph n).adjMatrix ℝ).toLin'.restrict fun _ hg ↦
    adjMatrix_zmodHypercubeGraph_mulVec_mem_radialWalshSpace hg

@[simp, grind =]
theorem coe_radialAdjEnd_apply {n : ℕ} (g : radialWalshSpace n) :
    (radialAdjEnd n g : (Fin n → ZMod 2) → ℝ) =
      ((zmodHypercubeGraph n).adjMatrix ℝ).mulVec g.1 := rfl

/-- Restricted adjacency endomorphism $A_{\hat{Q}_n}|_{\hat{U}}$ on `puncturedRadialSubspace n`.
-/
noncomputable def puncturedRadialAdjEnd (n : ℕ) : Module.End ℝ (puncturedRadialSubspace n) :=
  (puncturedHypercubeAdjEnd n).restrict fun _ hg ↦
    puncturedHypercubeAdjEnd_mem_puncturedRadialSubspace hg

@[simp, grind =]
theorem coe_puncturedRadialAdjEnd_apply {n : ℕ} (g : puncturedRadialSubspace n) :
    (puncturedRadialAdjEnd n g : puncturedCubeSpace n) =
      puncturedHypercubeAdjEnd n g.1 := rfl

/-- Restricted adjacency endomorphism $A_{\hat{\hat{Q}}_n}|_{\hat{\hat{U}}}$ on
`twicePuncturedRadialSubspace n`. -/
noncomputable def twicePuncturedRadialAdjEnd (n : ℕ) :
    Module.End ℝ (twicePuncturedRadialSubspace n) :=
  (twicePuncturedHypercubeAdjEnd n).restrict fun _ hg ↦
    twicePuncturedHypercubeAdjEnd_mem_twicePuncturedRadialSubspace hg

@[simp, grind =]
theorem coe_twicePuncturedRadialAdjEnd_apply {n : ℕ} (g : twicePuncturedRadialSubspace n) :
    (twicePuncturedRadialAdjEnd n g : twicePuncturedCubeSpace n) =
      twicePuncturedHypercubeAdjEnd n g.1 := rfl

private lemma fin_single_coord {m : ℕ} (i j : Fin m) (c : ℝ) (h1 : (j : ℕ) + 1 < m) :
    (c • Finsupp.single (⟨(j : ℕ) + 1, h1⟩ : Fin m) (1 : ℝ)) i =
      if (i : ℕ) = (j : ℕ) + 1 then c else 0 := by
  rw [Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, Finsupp.single_apply, mul_ite, mul_one,
    mul_zero]
  by_cases hij : (i : ℕ) = (j : ℕ) + 1
  · rw [ite_eq_left (Fin.ext hij.symm), ite_eq_left hij]
  · rw [ite_eq_right (fun he ↦ hij (congrArg Fin.val he).symm), ite_eq_right hij]

private lemma fin_pred_single_coord {m : ℕ} (i j : Fin m) (c : ℝ) (h1 : 1 ≤ (j : ℕ)) :
    (c • Finsupp.single (⟨(j : ℕ) - 1, by omega⟩ : Fin m) (1 : ℝ)) i =
      if (i : ℕ) + 1 = (j : ℕ) then c else 0 := by
  rw [Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, Finsupp.single_apply, mul_ite, mul_one,
    mul_zero]
  by_cases hij : (i : ℕ) + 1 = (j : ℕ)
  · rw [ite_eq_left (Fin.ext (Nat.sub_eq_of_eq_add hij.symm)), ite_eq_left hij]
  · rw [ite_eq_right (fun he ↦ hij (by have := congrArg Fin.val he; dsimp only at this; omega)),
      ite_eq_right hij]

private lemma sum_ite_pred_succ {a b : ℝ} {i j : ℕ} :
    (if i = j + 1 then a else 0) + (if i + 1 = j then b else 0) =
      if i + 1 = j then b else if i = j + 1 then a else 0 := by
  split_ifs with h1 h2 h3 <;> first | (exfalso; omega) | simp

/-- **Matrix representation $K$**: in `radialIndicatorBasis n` $(e_0, \dots, e_n)$ of $U$,
`radialAdjEnd n` has matrix `Matrix.kacMatrixTranspose ℝ n`. -/
theorem toMatrix_radialAdjEnd_radialIndicatorBasis (n : ℕ) :
    LinearMap.toMatrix (radialIndicatorBasis n) (radialIndicatorBasis n) (radialAdjEnd n) =
      Matrix.kacMatrixTranspose ℝ n := by
  ext i j; rw [LinearMap.toMatrix_apply, Matrix.kacMatrixTranspose_apply]
  have hjlt : (j : ℕ) ≤ n := Nat.le_of_lt_succ j.isLt
  have hrepr : (radialIndicatorBasis n).repr (radialAdjEnd n (radialIndicatorBasis n j)) =
      (if h : (j : ℕ) + 1 ≤ n then (((j : ℕ) + 1 : ℕ) : ℝ) •
          Finsupp.single (⟨(j : ℕ) + 1, by omega⟩ : Fin (n + 1)) 1 else 0) +
        (if h : 1 ≤ (j : ℕ) then ((n - (j : ℕ) + 1 : ℕ) : ℝ) •
          Finsupp.single (⟨(j : ℕ) - 1, by omega⟩ : Fin (n + 1)) 1 else 0) := by
    apply (radialIndicatorBasis n).repr.symm.injective; apply Subtype.ext
    rw [LinearEquiv.symm_apply_apply, coe_radialAdjEnd_apply, radialIndicatorBasis_apply_coe,
      adjMatrix_zmodHypercubeGraph_mulVec_weightIndicatorVec hjlt]
    simp only [map_add, Submodule.coe_add]; congr 1
    · by_cases hj : (j : ℕ) + 1 ≤ n
      · rw [dite_eq_left hj, ite_eq_left hj, map_smul]
        simp only [Submodule.coe_smul_of_tower, Module.Basis.repr_symm_apply,
          Finsupp.linearCombination_single, one_smul, radialIndicatorBasis_apply_coe]
      · rw [dite_eq_right hj, ite_eq_right hj, map_zero, Submodule.coe_zero]
    · by_cases hj : 1 ≤ (j : ℕ)
      · rw [dite_eq_left hj, ite_eq_left hj, map_smul]
        simp only [Submodule.coe_smul_of_tower, Module.Basis.repr_symm_apply,
          Finsupp.linearCombination_single, one_smul, radialIndicatorBasis_apply_coe]
      · rw [dite_eq_right hj, ite_eq_right hj, map_zero, Submodule.coe_zero]
  rw [hrepr, Finsupp.coe_add, Pi.add_apply]
  have h1 : (if h : (j : ℕ) + 1 ≤ n then (((j : ℕ) + 1 : ℕ) : ℝ) •
      Finsupp.single (⟨(j : ℕ) + 1, by omega⟩ : Fin (n + 1)) (1 : ℝ) else 0) i =
      if (i : ℕ) = (j : ℕ) + 1 then (((j : ℕ) + 1 : ℕ) : ℝ) else 0 := by
    by_cases hj : (j : ℕ) + 1 ≤ n
    · rw [dite_eq_left hj, fin_single_coord i j _ (by omega)]
    · rw [dite_eq_right hj, Finsupp.zero_apply]
      exact (ite_eq_right (fun h ↦ hj (by have : i.val < n + 1 := i.isLt; omega))).symm
  have h2 : (if h : 1 ≤ (j : ℕ) then ((n - (j : ℕ) + 1 : ℕ) : ℝ) •
      Finsupp.single (⟨(j : ℕ) - 1, by omega⟩ : Fin (n + 1)) (1 : ℝ) else 0) i =
      if (i : ℕ) + 1 = (j : ℕ) then ((n - (i : ℕ) : ℕ) : ℝ) else 0 := by
    by_cases hj : 1 ≤ (j : ℕ)
    · rw [dite_eq_left hj, fin_pred_single_coord i j _ hj]
      by_cases hij : (i : ℕ) + 1 = (j : ℕ)
      · rw [ite_eq_left hij, ite_eq_left hij]; congr 1; omega
      · rw [ite_eq_right hij, ite_eq_right hij]
    · rw [dite_eq_right hj, Finsupp.zero_apply]
      exact (ite_eq_right (fun h ↦ hj (by omega))).symm
  rw [h1, h2, sum_ite_pred_succ]

/-- **Matrix representation $L$**: in `puncturedIndicatorBasis n` $(e_1, \dots, e_n)$ of
$\hat{U}$, `puncturedRadialAdjEnd n` has matrix `Matrix.trailingKacSubmatrix ℝ n`. -/
theorem toMatrix_puncturedRadialAdjEnd_puncturedIndicatorBasis (n : ℕ) :
    LinearMap.toMatrix (puncturedIndicatorBasis n) (puncturedIndicatorBasis n)
        (puncturedRadialAdjEnd n) =
      Matrix.trailingKacSubmatrix ℝ n := by
  ext i j; rw [LinearMap.toMatrix_apply, Matrix.trailingKacSubmatrix_apply]
  have hjlt : (j : ℕ) + 1 ≤ n := j.isLt
  have hmap : ((puncturedRadialAdjEnd n (puncturedIndicatorBasis n j) : puncturedCubeSpace n) :
      (Fin n → ZMod 2) → ℝ) =
      (if (j : ℕ) + 2 ≤ n then (((j : ℕ) + 2 : ℕ) : ℝ) • weightIndicatorVec n ((j : ℕ) + 2)
        else 0) +
      (if 1 ≤ (j : ℕ) then ((n - (j : ℕ) : ℕ) : ℝ) • weightIndicatorVec n (j : ℕ) else 0) := by
    ext w
    rw [coe_puncturedRadialAdjEnd_apply, puncturedHypercubeAdjEnd_apply_coe,
      puncturedIndicatorBasis_apply_coe,
      adjMatrix_zmodHypercubeGraph_mulVec_weightIndicatorVec hjlt]
    by_cases hw : w ≠ zeroZModVertex n
    · rw [ite_eq_left hw, Pi.add_apply, Pi.add_apply]
      have hsub : (j : ℕ) + 1 - 1 = (j : ℕ) := Nat.add_sub_cancel _ 1
      have hn : n - ((j : ℕ) + 1) + 1 = n - (j : ℕ) := by omega
      rw [hsub, hn, ite_eq_left (by omega : 1 ≤ (j : ℕ) + 1)]
      have hwne : zmodHammingWeight w ≠ 0 := fun hw0 ↦
        hw (zmodHammingWeight_eq_zero_iff_eq_zeroZModVertex.mp hw0)
      by_cases hlt : (j : ℕ) + 2 ≤ n <;> by_cases hj1 : 1 ≤ (j : ℕ)
      · simp [hj1, (by omega : (j : ℕ) + 1 + 1 ≤ n), add_assoc]
      · have hne : zmodHammingWeight w ≠ (j : ℕ) := by omega
        simp [hj1, (by omega : (j : ℕ) + 1 + 1 ≤ n), hne, add_assoc]
      · simp [hj1, (by omega : ¬ (j : ℕ) + 1 + 1 ≤ n)]
      · have hne : zmodHammingWeight w ≠ (j : ℕ) := by omega
        simp [hj1, (by omega : ¬ (j : ℕ) + 1 + 1 ≤ n), hne]
    · rw [ite_eq_right hw]; have hw0 : w = zeroZModVertex n := not_not.mp hw; subst hw0
      rw [Pi.add_apply]
      by_cases h1 : (j : ℕ) + 2 ≤ n <;> by_cases h2 : 1 ≤ (j : ℕ)
      · rw [ite_eq_left h1, ite_eq_left h2, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul,
          weightIndicatorVec_zeroZModVertex, weightIndicatorVec_zeroZModVertex,
          ite_eq_right (by omega : (j : ℕ) + 2 ≠ 0), ite_eq_right (by omega : (j : ℕ) ≠ 0),
          mul_zero, mul_zero, add_zero]
      · rw [ite_eq_left h1, ite_eq_right h2, Pi.smul_apply, smul_eq_mul,
          weightIndicatorVec_zeroZModVertex, ite_eq_right (by omega : (j : ℕ) + 2 ≠ 0), mul_zero,
          Pi.zero_apply, add_zero]
      · rw [ite_eq_right h1, ite_eq_left h2, Pi.zero_apply, zero_add, Pi.smul_apply, smul_eq_mul,
          weightIndicatorVec_zeroZModVertex, ite_eq_right (by omega : (j : ℕ) ≠ 0), mul_zero]
      · rw [ite_eq_right h1, ite_eq_right h2, Pi.zero_apply, add_zero]
  have hrepr : (puncturedIndicatorBasis n).repr
      (puncturedRadialAdjEnd n (puncturedIndicatorBasis n j)) =
      (if h : (j : ℕ) + 2 ≤ n then (((j : ℕ) + 2 : ℕ) : ℝ) •
          Finsupp.single (⟨(j : ℕ) + 1, by omega⟩ : Fin n) 1 else 0) +
        (if h : 1 ≤ (j : ℕ) then ((n - (j : ℕ) : ℕ) : ℝ) •
          Finsupp.single (⟨(j : ℕ) - 1, by omega⟩ : Fin n) 1 else 0) := by
    apply (puncturedIndicatorBasis n).repr.symm.injective; apply Subtype.ext; apply Subtype.ext
    rw [LinearEquiv.symm_apply_apply, hmap]; simp only [map_add, Submodule.coe_add]; congr 1
    · by_cases hj : (j : ℕ) + 2 ≤ n
      · rw [dite_eq_left hj, ite_eq_left hj, map_smul]
        simp only [Submodule.coe_smul_of_tower, Module.Basis.repr_symm_apply,
          Finsupp.linearCombination_single, one_smul, puncturedIndicatorBasis_apply_coe]
      · rw [dite_eq_right hj, ite_eq_right hj, map_zero, Submodule.coe_zero]; rfl
    · by_cases hj : 1 ≤ (j : ℕ)
      · rw [dite_eq_left hj, ite_eq_left hj, map_smul]
        simp only [Submodule.coe_smul_of_tower, Module.Basis.repr_symm_apply,
          Finsupp.linearCombination_single, one_smul, puncturedIndicatorBasis_apply_coe]
        congr 2; omega
      · rw [dite_eq_right hj, ite_eq_right hj, map_zero, Submodule.coe_zero]; rfl
  rw [hrepr, Finsupp.coe_add, Pi.add_apply]
  have h1 : (if h : (j : ℕ) + 2 ≤ n then (((j : ℕ) + 2 : ℕ) : ℝ) •
      Finsupp.single (⟨(j : ℕ) + 1, by omega⟩ : Fin n) (1 : ℝ) else 0) i =
      if (i : ℕ) = (j : ℕ) + 1 then (((j : ℕ) + 2 : ℕ) : ℝ) else 0 := by
    by_cases hj : (j : ℕ) + 2 ≤ n
    · rw [dite_eq_left hj, fin_single_coord i j _ (by omega)]
    · rw [dite_eq_right hj, Finsupp.zero_apply]
      exact (ite_eq_right (fun h ↦ hj (by omega))).symm
  have h2 : (if h : 1 ≤ (j : ℕ) then ((n - (j : ℕ) : ℕ) : ℝ) •
      Finsupp.single (⟨(j : ℕ) - 1, by omega⟩ : Fin n) (1 : ℝ) else 0) i =
      if (i : ℕ) + 1 = (j : ℕ) then ((n - ((i : ℕ) + 1) : ℕ) : ℝ) else 0 := by
    by_cases hj : 1 ≤ (j : ℕ)
    · rw [dite_eq_left hj, fin_pred_single_coord i j _ hj]
      by_cases hij : (i : ℕ) + 1 = (j : ℕ)
      · rw [ite_eq_left hij, ite_eq_left hij]; congr 1; omega
      · rw [ite_eq_right hij, ite_eq_right hij]
    · rw [dite_eq_right hj, Finsupp.zero_apply]
      exact (ite_eq_right (fun h ↦ hj (by omega))).symm
  rw [h1, h2, sum_ite_pred_succ]

/-- **Matrix representation $M$**: for $1 \le n$, in `twicePuncturedIndicatorBasis n hn`
$(e_1, \dots, e_{n-1})$ of $\hat{\hat{U}}$, `twicePuncturedRadialAdjEnd n` has matrix
`Matrix.interiorKacSubmatrix ℝ n`. -/
theorem toMatrix_twicePuncturedRadialAdjEnd_twicePuncturedIndicatorBasis (n : ℕ) (hn : 1 ≤ n) :
    LinearMap.toMatrix (twicePuncturedIndicatorBasis n hn) (twicePuncturedIndicatorBasis n hn)
        (twicePuncturedRadialAdjEnd n) =
      Matrix.interiorKacSubmatrix ℝ n := by
  ext i j; rw [LinearMap.toMatrix_apply, Matrix.interiorKacSubmatrix_apply]
  have hjlt : (j : ℕ) + 1 ≤ n - 1 := j.isLt
  have hmap : ((twicePuncturedRadialAdjEnd n (twicePuncturedIndicatorBasis n hn j) :
      twicePuncturedCubeSpace n) : (Fin n → ZMod 2) → ℝ) =
      (if (j : ℕ) + 2 < n then (((j : ℕ) + 2 : ℕ) : ℝ) • weightIndicatorVec n ((j : ℕ) + 2)
        else 0) +
      (if 1 ≤ (j : ℕ) then ((n - (j : ℕ) : ℕ) : ℝ) • weightIndicatorVec n (j : ℕ) else 0) := by
    ext w
    rw [coe_twicePuncturedRadialAdjEnd_apply, twicePuncturedHypercubeAdjEnd_apply_coe,
      twicePuncturedIndicatorBasis_apply_coe,
      adjMatrix_zmodHypercubeGraph_mulVec_weightIndicatorVec (by omega)]
    by_cases hw : w ≠ zeroZModVertex n ∧ w ≠ allOnesZModVertex n
    · rw [ite_eq_left hw, Pi.add_apply, Pi.add_apply]
      have hsub : (j : ℕ) + 1 - 1 = (j : ℕ) := Nat.add_sub_cancel _ 1
      have hn' : n - ((j : ℕ) + 1) + 1 = n - (j : ℕ) := by omega
      rw [hsub, hn', ite_eq_left (by omega : 1 ≤ (j : ℕ) + 1)]
      have hwne0 : zmodHammingWeight w ≠ 0 := fun hw0 ↦
        hw.1 (zmodHammingWeight_eq_zero_iff_eq_zeroZModVertex.mp hw0)
      have hwnen : zmodHammingWeight w ≠ n := fun hwn ↦
        hw.2 (zmodHammingWeight_eq_iff_eq_allOnesZModVertex.mp hwn)
      by_cases hlt : (j : ℕ) + 2 < n <;> by_cases hj1 : 1 ≤ (j : ℕ)
      · simp [hlt, hj1, (by omega : (j : ℕ) + 1 + 1 ≤ n), add_assoc]
      · have hne : zmodHammingWeight w ≠ (j : ℕ) := by omega
        simp [hlt, hj1, (by omega : (j : ℕ) + 1 + 1 ≤ n), hne, add_assoc]
      · have hne : zmodHammingWeight w ≠ (j : ℕ) + 1 + 1 := by omega
        simp [hlt, hj1, (by omega : (j : ℕ) + 1 + 1 ≤ n), hne]
      · have hne1 : zmodHammingWeight w ≠ (j : ℕ) + 1 + 1 := by omega
        have hne2 : zmodHammingWeight w ≠ (j : ℕ) := by omega
        simp [hlt, hj1, (by omega : (j : ℕ) + 1 + 1 ≤ n), hne1, hne2]
    · rw [ite_eq_right hw]; rcases not_and_or.mp hw with hw0 | hw1
      · rw [not_not.mp hw0, Pi.add_apply]
        by_cases h1 : (j : ℕ) + 2 < n <;> by_cases h2 : 1 ≤ (j : ℕ)
        · rw [ite_eq_left h1, ite_eq_left h2, Pi.smul_apply, Pi.smul_apply, smul_eq_mul,
            smul_eq_mul, weightIndicatorVec_zeroZModVertex, weightIndicatorVec_zeroZModVertex,
            ite_eq_right (by omega : (j : ℕ) + 2 ≠ 0), ite_eq_right (by omega : (j : ℕ) ≠ 0),
            mul_zero, mul_zero, add_zero]
        · rw [ite_eq_left h1, ite_eq_right h2, Pi.smul_apply, smul_eq_mul,
            weightIndicatorVec_zeroZModVertex, ite_eq_right (by omega : (j : ℕ) + 2 ≠ 0),
            mul_zero, Pi.zero_apply, add_zero]
        · rw [ite_eq_right h1, ite_eq_left h2, Pi.zero_apply, zero_add, Pi.smul_apply, smul_eq_mul,
            weightIndicatorVec_zeroZModVertex, ite_eq_right (by omega : (j : ℕ) ≠ 0), mul_zero]
        · rw [ite_eq_right h1, ite_eq_right h2, Pi.zero_apply, add_zero]
      · rw [not_not.mp hw1, Pi.add_apply]
        by_cases h1 : (j : ℕ) + 2 < n <;> by_cases h2 : 1 ≤ (j : ℕ)
        · rw [ite_eq_left h1, ite_eq_left h2, Pi.smul_apply, Pi.smul_apply, smul_eq_mul,
            smul_eq_mul, weightIndicatorVec_allOnesZModVertex,
            weightIndicatorVec_allOnesZModVertex, ite_eq_right (by omega : (j : ℕ) + 2 ≠ n),
            ite_eq_right (by omega : (j : ℕ) ≠ n), mul_zero, mul_zero, add_zero]
        · rw [ite_eq_left h1, ite_eq_right h2, Pi.smul_apply, smul_eq_mul,
            weightIndicatorVec_allOnesZModVertex, ite_eq_right (by omega : (j : ℕ) + 2 ≠ n),
            mul_zero, Pi.zero_apply, add_zero]
        · rw [ite_eq_right h1, ite_eq_left h2, Pi.zero_apply, zero_add, Pi.smul_apply, smul_eq_mul,
            weightIndicatorVec_allOnesZModVertex, ite_eq_right (by omega : (j : ℕ) ≠ n), mul_zero]
        · rw [ite_eq_right h1, ite_eq_right h2, Pi.zero_apply, add_zero]
  have hrepr : (twicePuncturedIndicatorBasis n hn).repr
      (twicePuncturedRadialAdjEnd n (twicePuncturedIndicatorBasis n hn j)) =
      (if h : (j : ℕ) + 2 < n then (((j : ℕ) + 2 : ℕ) : ℝ) •
          Finsupp.single (⟨(j : ℕ) + 1, by omega⟩ : Fin (n - 1)) 1 else 0) +
        (if h : 1 ≤ (j : ℕ) then ((n - (j : ℕ) : ℕ) : ℝ) •
          Finsupp.single (⟨(j : ℕ) - 1, by omega⟩ : Fin (n - 1)) 1 else 0) := by
    apply (twicePuncturedIndicatorBasis n hn).repr.symm.injective
    apply Subtype.ext; apply Subtype.ext
    rw [LinearEquiv.symm_apply_apply, hmap]; simp only [map_add, Submodule.coe_add]; congr 1
    · by_cases hj : (j : ℕ) + 2 < n
      · rw [dite_eq_left hj, ite_eq_left hj, map_smul]
        simp only [Submodule.coe_smul_of_tower, Module.Basis.repr_symm_apply,
          Finsupp.linearCombination_single, one_smul, twicePuncturedIndicatorBasis_apply_coe]
      · rw [dite_eq_right hj, ite_eq_right hj, map_zero, Submodule.coe_zero]; rfl
    · by_cases hj : 1 ≤ (j : ℕ)
      · rw [dite_eq_left hj, ite_eq_left hj, map_smul]
        simp only [Submodule.coe_smul_of_tower, Module.Basis.repr_symm_apply,
          Finsupp.linearCombination_single, one_smul, twicePuncturedIndicatorBasis_apply_coe]
        congr 2; omega
      · rw [dite_eq_right hj, ite_eq_right hj, map_zero, Submodule.coe_zero]; rfl
  rw [hrepr, Finsupp.coe_add, Pi.add_apply]
  have h1 : (if h : (j : ℕ) + 2 < n then (((j : ℕ) + 2 : ℕ) : ℝ) •
      Finsupp.single (⟨(j : ℕ) + 1, by omega⟩ : Fin (n - 1)) (1 : ℝ) else 0) i =
      if (i : ℕ) = (j : ℕ) + 1 then (((j : ℕ) + 2 : ℕ) : ℝ) else 0 := by
    by_cases hj : (j : ℕ) + 2 < n
    · rw [dite_eq_left hj, fin_single_coord i j _ (by omega)]
    · rw [dite_eq_right hj, Finsupp.zero_apply]
      exact (ite_eq_right (fun h ↦ hj (by omega))).symm
  have h2 : (if h : 1 ≤ (j : ℕ) then ((n - (j : ℕ) : ℕ) : ℝ) •
      Finsupp.single (⟨(j : ℕ) - 1, by omega⟩ : Fin (n - 1)) (1 : ℝ) else 0) i =
      if (i : ℕ) + 1 = (j : ℕ) then ((n - ((i : ℕ) + 1) : ℕ) : ℝ) else 0 := by
    by_cases hj : 1 ≤ (j : ℕ)
    · rw [dite_eq_left hj, fin_pred_single_coord i j _ hj]
      by_cases hij : (i : ℕ) + 1 = (j : ℕ)
      · rw [ite_eq_left hij, ite_eq_left hij]; congr 1; omega
      · rw [ite_eq_right hij, ite_eq_right hij]
    · rw [dite_eq_right hj, Finsupp.zero_apply]
      exact (ite_eq_right (fun h ↦ hj (by omega))).symm
  rw [h1, h2, sum_ite_pred_succ]

end KacMatrixRealizations

end Papers.arxiv_2608_27887
