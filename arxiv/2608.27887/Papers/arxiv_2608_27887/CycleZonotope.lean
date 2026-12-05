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

public import PaperLib.Geometry.Convex.Zonotope
public import Mathlib.LinearAlgebra.Dimension.Finrank

import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Cycle Graphical Zonotope $Z_{n-1}$, Minimal Dependence, and Sign Patterns

This module formalizes the first part of Section 1 of Jang Soo Kim, Victor
Reiner, and Laura Schoenzeit, *Note on adjacency spectra for twice punctured hypercubes*
(`arXiv:2608.27887v1`), constructing the cycle graphical zonotope $Z_{n-1}$ and characterizing its
proper exposed faces via sign patterns:

1. **Cycle graphical zonotope $Z_{n-1}$ and minimal dependence**: the cyclic difference vectors
   $v_i = e_i - e_{i + 1 \bmod n}$ sum to $0$, span `zeroSumHyperplane n` of dimension
   $n - 1$, and satisfy minimal dependence: every proper subset of generators is linearly
   independent. The cycle zonotope `cycleZonotope n` equals the linear image of the unit
   $n$-cube $[0, 1]^n$, lies in `zeroSumHyperplane n`, and is a convex polytope.
2. **Proper exposed faces and sign-pattern realization**: for every linear functional $\varphi$,
   $\sum_{i} \varphi(v_i) = 0$, so either $\varphi(v_i) = 0$ for all $i$ (giving the improper face
   $Z_{n-1}$) or both `zonotopePosIndices` and `zonotopeNegIndices` are nonempty. Conversely, every
   disjoint pair $(I_+, I_-)$ of nonempty subsets of `Fin n` (corresponding to proper faces of the
   $n$-cube avoiding both $\mathbb{0}_n$ and $\mathbb{1}_n$) is realized as the positive/negative
   sign pattern of an explicit linear functional `cycleSignFunctional`.

The extreme-point bijection with $\hat{\hat{Q}}_n$ and the Escobar–McWhirter boundary 1-skeleton
isomorphism continue in `Papers.arxiv_2608_27887.ZonotopeSkeleton`.

## Main declarations (all in `namespace Papers.arxiv_2608_27887`)
- **Cyclic generators, zero-sum hyperplane, and minimal dependence**: `cycleSucc`, `cyclePred`,
  `cycleDiffVec`, `sum_cycleDiffVec`, `not_linearIndependent_cycleDiffVec`, `zeroSumHyperplane`,
  `finrank_zeroSumHyperplane`, `span_cycleDiffVec_eq_zeroSumHyperplane`,
  `eq_of_sub_cyclePred_eq_zero`, `linearIndependent_cycleDiffVec_subtype`, `cycleZonotope`,
  `cycleZonotopeProj`, `cycleZonotope_eq_image_unitCube`, `cycleZonotope_subset_zeroSumHyperplane`,
  `isPolytope_cycleZonotope`, `convex_cycleZonotope`, `neg_mem_cycleZonotope_iff`.
- **Exposed faces and sign-pattern realization**: `sum_apply_cycleDiffVec`,
  `zonotopePosIndices_cycleDiffVec_nonempty_and_neg_nonempty_of_exists_ne_zero`,
  `zonotopeMaxFace_cycleDiffVec_ne_iff`, `isExposed_zonotopeMaxFace_cycleDiffVec`,
  `cycleSignFunctional`, `zonotopePosIndices_cycleSignFunctional`,
  `zonotopeNegIndices_cycleSignFunctional`, `zonotopeZeroIndices_cycleSignFunctional`.

## Source correspondence
Corresponds to `hypercube_spectra.tex` (`arXiv:2608.27887v1`),
Section 1 (`\label{sec:intro}`, lines 110–128):
- Zonotopes as Minkowski sums and linear images of $[0, 1]^n$, minimal dependence of
  $\{e_1 - e_2, \dots, e_n - e_1\}$ in $\{x \in \mathbb{R}^n : \sum_i x_i = 0\}$, and the cycle
  graphical zonotope $Z_{n-1}$ (lines 111–125): `cycleSucc`, `cycleDiffVec`, `sum_cycleDiffVec`,
  `not_linearIndependent_cycleDiffVec`, `zeroSumHyperplane`, `finrank_zeroSumHyperplane`,
  `span_cycleDiffVec_eq_zeroSumHyperplane`, `linearIndependent_cycleDiffVec_subtype`,
  `cycleZonotope`, `cycleZonotopeProj`, `cycleZonotope_eq_image_unitCube`,
  `cycleZonotope_subset_zeroSumHyperplane`, `isPolytope_cycleZonotope`.
- Proper exposed faces and sign patterns avoiding $\mathbb{0}_n$ and $\mathbb{1}_n$
  (lines 126–128): `zonotopeMaxFace_cycleDiffVec_ne_iff`, `cycleSignFunctional`,
  `zonotopePosIndices_cycleSignFunctional`, `zonotopeNegIndices_cycleSignFunctional`,
  `zonotopeZeroIndices_cycleSignFunctional`.

## Formalization Notes
None.
-/

@[expose] public section

namespace Papers.arxiv_2608_27887

open Convex Finset Function Set

/-! ### 1. Cyclic Difference Generators, Zero-Sum Hyperplane, and Minimal Dependence -/

section CycleGenerators

/-- Cyclic successor `i ↦ (i + 1) mod n` on `Fin n`. -/
def cycleSucc {n : ℕ} (i : Fin n) : Fin n := ⟨(i.val + 1) % n, Nat.mod_lt _ i.pos⟩

theorem cycleSucc_def {n : ℕ} (i : Fin n) :
    cycleSucc i = ⟨(i.val + 1) % n, Nat.mod_lt _ i.pos⟩ := rfl

@[simp, grind =]
theorem val_cycleSucc {n : ℕ} (i : Fin n) : (cycleSucc i).val = (i.val + 1) % n := rfl

/-- Cyclic predecessor `i ↦ (i + n - 1) mod n` on `Fin n`. -/
def cyclePred {n : ℕ} (i : Fin n) : Fin n := ⟨(i.val + (n - 1)) % n, Nat.mod_lt _ i.pos⟩

theorem cyclePred_def {n : ℕ} (i : Fin n) :
    cyclePred i = ⟨(i.val + (n - 1)) % n, Nat.mod_lt _ i.pos⟩ := rfl

@[simp, grind =]
theorem val_cyclePred {n : ℕ} (i : Fin n) : (cyclePred i).val = (i.val + (n - 1)) % n := rfl

@[simp, grind =]
theorem cyclePred_cycleSucc {n : ℕ} (i : Fin n) : cyclePred (cycleSucc i) = i := by
  ext; simp only [val_cyclePred, val_cycleSucc]
  have hi : i.val < n := i.isLt
  by_cases hlast : i.val + 1 = n
  · have hn1 : n - 1 < n := by omega
    rw [hlast, Nat.mod_self, zero_add, Nat.mod_eq_of_lt hn1]; omega
  · have hlt : i.val + 1 < n := by omega
    rw [Nat.mod_eq_of_lt hlt, show i.val + 1 + (n - 1) = i.val + n by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt hi]

@[simp, grind =]
theorem cycleSucc_cyclePred {n : ℕ} (i : Fin n) : cycleSucc (cyclePred i) = i := by
  ext; simp only [val_cycleSucc, val_cyclePred]
  have hi : i.val < n := i.isLt
  rcases eq_or_ne i.val 0 with h0 | hpos
  · have hn1 : n - 1 < n := by omega
    rw [h0, zero_add, Nat.mod_eq_of_lt hn1, show n - 1 + 1 = n by omega, Nat.mod_self]
  · have hmod : (i.val + (n - 1)) % n = i.val - 1 := by
      rw [show i.val + (n - 1) = (i.val - 1) + n by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega)]
    rw [hmod, show i.val - 1 + 1 = i.val by omega, Nat.mod_eq_of_lt hi]

/-- Cyclic successor bundled as a permutation `Equiv.Perm (Fin n)`. -/
def cycleSuccEquiv (n : ℕ) : Equiv.Perm (Fin n) where
  toFun := cycleSucc
  invFun := cyclePred
  left_inv := cyclePred_cycleSucc
  right_inv := cycleSucc_cyclePred

@[simp, grind =]
theorem cycleSuccEquiv_apply {n : ℕ} (i : Fin n) : cycleSuccEquiv n i = cycleSucc i := rfl

@[simp, grind =]
theorem cycleSuccEquiv_symm_apply {n : ℕ} (i : Fin n) :
    (cycleSuccEquiv n).symm i = cyclePred i := rfl

private lemma val_iterate_cycleSucc {n : ℕ} (i : Fin n) (k : ℕ) :
    ((cycleSucc^[k]) i).val = (i.val + k) % n := by
  induction k generalizing i with
  | zero => simp [Nat.mod_eq_of_lt i.isLt]
  | succ k ih =>
    rw [Function.iterate_succ_apply, ih, val_cycleSucc]
    conv_rhs => rw [← Nat.add_assoc, add_right_comm]
    rw [Nat.add_mod, Nat.mod_mod_of_dvd _ (dvd_refl n), ← Nat.add_mod]

/-- For `2 ≤ n`, `cycleSucc i ≠ i` at every coordinate `i : Fin n`. -/
theorem cycleSucc_ne_self {n : ℕ} (hn : 2 ≤ n) (i : Fin n) : cycleSucc i ≠ i := by
  intro h; have hval := congrArg Fin.val h; simp only [val_cycleSucc] at hval
  by_cases hlast : i.val + 1 = n
  · rw [hlast, Nat.mod_self] at hval; omega
  · rw [Nat.mod_eq_of_lt (by omega)] at hval; omega

/-- The $i$-th cyclic difference generator vector $v_i = e_i - e_{i + 1 \bmod n} \in \mathbb{R}^n$.
-/
def cycleDiffVec (n : ℕ) (i : Fin n) : Fin n → ℝ := Pi.single i 1 - Pi.single (cycleSucc i) 1

theorem cycleDiffVec_def (n : ℕ) (i : Fin n) :
    cycleDiffVec n i = Pi.single i 1 - Pi.single (cycleSucc i) 1 := rfl

@[simp, grind =]
theorem cycleDiffVec_apply (n : ℕ) (i j : Fin n) :
    cycleDiffVec n i j = (if j = i then (1 : ℝ) else 0) - if j = cycleSucc i then 1 else 0 := by
  simp [cycleDiffVec_def, Pi.single_apply]

/-- For `2 ≤ n`, every cyclic difference generator `cycleDiffVec n i` is nonzero. -/
theorem cycleDiffVec_ne_zero {n : ℕ} (hn : 2 ≤ n) (i : Fin n) : cycleDiffVec n i ≠ 0 := by
  intro h; have hi := congrFun h i; simp [cycleDiffVec_apply, (cycleSucc_ne_self hn i).symm] at hi

/-- Coordinate evaluation of a linear combination `∑ i, c i • cycleDiffVec n i` at `j : Fin n`. -/
theorem sum_smul_cycleDiffVec_apply {n : ℕ} (c : Fin n → ℝ) (j : Fin n) :
    (∑ i : Fin n, c i • cycleDiffVec n i) j = c j - c (cyclePred j) := by
  rw [Finset.sum_apply]
  have hiff : ∀ i : Fin n, j = cycleSucc i ↔ i = cyclePred j := fun i ↦
    ⟨fun h ↦ by rw [h, cyclePred_cycleSucc], fun h ↦ by rw [h, cycleSucc_cyclePred]⟩
  simp only [Pi.smul_apply, smul_eq_mul, cycleDiffVec_apply, mul_sub, mul_ite, mul_one, mul_zero,
    Finset.sum_sub_distrib, hiff]
  simp

/-- Coordinate evaluation of a subset sum `∑ i ∈ t, cycleDiffVec n i` at `j : Fin n`. -/
theorem sum_cycleDiffVec_finset_apply {n : ℕ} (t : Finset (Fin n)) (j : Fin n) :
    (∑ i ∈ t, cycleDiffVec n i) j =
      (if j ∈ t then (1 : ℝ) else 0) - if cyclePred j ∈ t then 1 else 0 := by
  have h : ∑ i ∈ t, cycleDiffVec n i =
      ∑ i : Fin n, (if i ∈ t then (1 : ℝ) else 0) • cycleDiffVec n i := by simp [ite_smul]
  rw [h, sum_smul_cycleDiffVec_apply]

/-- The full sum of the cyclic difference generators vanishes: $\sum_{i=1}^n v_i = 0$. -/
@[simp]
theorem sum_cycleDiffVec (n : ℕ) : ∑ i : Fin n, cycleDiffVec n i = 0 := by
  ext j; rw [sum_cycleDiffVec_finset_apply]; simp

/-- For `1 ≤ n`, the full family `cycleDiffVec n` is linearly dependent. -/
theorem not_linearIndependent_cycleDiffVec {n : ℕ} (hn : 1 ≤ n) :
    ¬ LinearIndependent ℝ (cycleDiffVec n) := by
  intro hli
  have hsum : ∑ i : Fin n, (1 : ℝ) • cycleDiffVec n i = 0 := by simp
  have h0 := Fintype.linearIndependent_iff.mp hli (fun _ ↦ (1 : ℝ)) hsum ⟨0, hn⟩
  norm_num at h0

/-- The coordinate-sum linear functional $\Sigma(x) = \sum_{i=1}^n x_i$ on $\mathbb{R}^n$. -/
def coordSumLinearMap (n : ℕ) : (Fin n → ℝ) →ₗ[ℝ] ℝ where
  toFun x := ∑ i : Fin n, x i
  map_add' _ _ := Finset.sum_add_distrib
  map_smul' _ _ := by simp [Finset.mul_sum]

theorem coordSumLinearMap_def (n : ℕ) (x : Fin n → ℝ) :
    coordSumLinearMap n x = ∑ i : Fin n, x i := rfl

@[simp, grind =]
theorem coordSumLinearMap_apply (n : ℕ) (x : Fin n → ℝ) :
    coordSumLinearMap n x = ∑ i : Fin n, x i := rfl

/-- The zero-sum hyperplane $\{x \in \mathbb{R}^n : \sum_{i=1}^n x_i = 0\}$ as an
$\mathbb{R}$-linear subspace of `Fin n → ℝ`. -/
def zeroSumHyperplane (n : ℕ) : Submodule ℝ (Fin n → ℝ) := LinearMap.ker (coordSumLinearMap n)

theorem zeroSumHyperplane_def (n : ℕ) :
    zeroSumHyperplane n = LinearMap.ker (coordSumLinearMap n) := rfl

@[simp, grind =]
theorem mem_zeroSumHyperplane_iff {n : ℕ} {x : Fin n → ℝ} :
    x ∈ zeroSumHyperplane n ↔ ∑ i : Fin n, x i = 0 := Iff.rfl

/-- Every cyclic difference generator `cycleDiffVec n i` lies in `zeroSumHyperplane n`. -/
theorem cycleDiffVec_mem_zeroSumHyperplane (n : ℕ) (i : Fin n) :
    cycleDiffVec n i ∈ zeroSumHyperplane n := by
  rw [mem_zeroSumHyperplane_iff, cycleDiffVec_def, Pi.sub_def, Finset.sum_sub_distrib]; simp

/-- Dimension formula $\dim_{\mathbb{R}}(\mathrm{zeroSumHyperplane}\, n) = n - 1$. -/
@[simp]
theorem finrank_zeroSumHyperplane (n : ℕ) :
    Module.finrank ℝ (zeroSumHyperplane n) = n - 1 := by
  rcases n with _ | m
  · have htop : zeroSumHyperplane 0 = ⊤ := by ext x; simp
    rw [htop, finrank_top, Module.finrank_pi, Fintype.card_fin]
  · have hsurj : Function.Surjective (coordSumLinearMap (m + 1)) := fun r ↦
      ⟨Pi.single 0 r, by simp [coordSumLinearMap_apply]⟩
    have hrange : LinearMap.range (coordSumLinearMap (m + 1)) = ⊤ :=
      LinearMap.range_eq_top.mpr hsurj
    have h := LinearMap.finrank_range_add_finrank_ker (coordSumLinearMap (m + 1))
    rw [hrange, finrank_top, Module.finrank_self, ← zeroSumHyperplane_def, Module.finrank_pi,
      Fintype.card_fin] at h
    omega

/-- Any function `c : Fin n → ℝ` with vanishing cyclic differences `c j - c (cyclePred j) = 0` is
constant on `Fin n`. -/
theorem eq_of_sub_cyclePred_eq_zero {n : ℕ} {c : Fin n → ℝ}
    (hc : ∀ j : Fin n, c j - c (cyclePred j) = 0) (i j : Fin n) :
    c i = c j := by
  have hstep : ∀ x : Fin n, c (cycleSucc x) = c x := fun x ↦ by
    have h := hc (cycleSucc x); rw [cyclePred_cycleSucc] at h; exact sub_eq_zero.mp h
  have hiter : ∀ (x : Fin n) (k : ℕ), c ((cycleSucc^[k]) x) = c x := by
    intro x k; induction k generalizing x with
    | zero => rfl
    | succ k ih => rw [Function.iterate_succ_apply', hstep, ih]
  have h0 : ∀ x : Fin n, c x = c ⟨0, i.pos⟩ := fun x ↦ by
    have hx : (cycleSucc^[x.val]) ⟨0, i.pos⟩ = x := by
      ext; rw [val_iterate_cycleSucc, zero_add, Nat.mod_eq_of_lt x.isLt]
    rw [← hx, hiter]
  exact (h0 i).trans (h0 j).symm

/-- **Minimal dependence (linear independence of proper subsets)**: for every proper subset
`s ≠ Finset.univ` of `Fin n`, the restricted generator family `fun i : s ↦ cycleDiffVec n i.1` is
linearly independent over `ℝ`. -/
theorem linearIndependent_cycleDiffVec_subtype {n : ℕ} {s : Finset (Fin n)}
    (hs : s ≠ Finset.univ) :
    LinearIndependent ℝ (fun i : s ↦ cycleDiffVec n i.1) := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro c hc
  obtain ⟨i₀, hi₀⟩ : ∃ i₀ : Fin n, i₀ ∉ s := by
    by_contra! hall; exact hs (Finset.eq_univ_iff_forall.mpr hall)
  let cExt : Fin n → ℝ := fun i ↦ if hi : i ∈ s then c ⟨i, hi⟩ else 0
  have hsum_eq : ∑ i : Fin n, cExt i • cycleDiffVec n i = ∑ i : s, c i • cycleDiffVec n i.1 := by
    have hfilter : ∑ i : Fin n, cExt i • cycleDiffVec n i =
        ∑ i ∈ s, cExt i • cycleDiffVec n i := by
      rw [← Finset.sum_subset (Finset.subset_univ s)]
      intro i _ his; simp [cExt, his]
    rw [hfilter, ← Finset.sum_coe_sort s]
    exact Finset.sum_congr rfl fun i _ ↦ by simp [cExt, i.2]
  rw [hc] at hsum_eq
  have hdiff : ∀ j : Fin n, cExt j - cExt (cyclePred j) = 0 := fun j ↦ by
    rw [← sum_smul_cycleDiffVec_apply, hsum_eq, Pi.zero_apply]
  have hi₀0 : cExt i₀ = 0 := by simp [cExt, hi₀]
  intro ⟨i, hi⟩
  have heq : cExt i = cExt i₀ := eq_of_sub_cyclePred_eq_zero hdiff i i₀
  simpa [cExt, hi] using heq.trans hi₀0

/-- Deleting a single coordinate `i₀ : Fin n` yields `n - 1` linearly independent cyclic difference
vectors spanning `zeroSumHyperplane n`. -/
theorem span_cycleDiffVec_erase_eq_zeroSumHyperplane {n : ℕ} (i₀ : Fin n) :
    Submodule.span ℝ (cycleDiffVec n '' (Finset.univ.erase i₀ : Set (Fin n))) =
      zeroSumHyperplane n := by
  let s : Finset (Fin n) := Finset.univ.erase i₀
  have hs_ne : s ≠ Finset.univ := by
    intro h; have hi₀_in : i₀ ∈ s := h.symm ▸ Finset.mem_univ i₀
    exact Finset.notMem_erase i₀ Finset.univ hi₀_in
  have hli := linearIndependent_cycleDiffVec_subtype hs_ne
  have hle : Submodule.span ℝ (cycleDiffVec n '' (s : Set (Fin n))) ≤ zeroSumHyperplane n := by
    rw [Submodule.span_le]; rintro _ ⟨i, -, rfl⟩; exact cycleDiffVec_mem_zeroSumHyperplane n i
  have hrange : Set.range (fun i : s ↦ cycleDiffVec n i.1) =
      cycleDiffVec n '' (s : Set (Fin n)) := by ext x; simp
  refine Submodule.eq_of_le_of_finrank_eq hle ?_
  rw [← hrange, finrank_span_eq_card hli, Fintype.card_coe,
    Finset.card_erase_of_mem (Finset.mem_univ i₀), Finset.card_univ, Fintype.card_fin,
    finrank_zeroSumHyperplane]

/-- The cyclic difference generators `{cycleDiffVec n i}_{i : Fin n}` span `zeroSumHyperplane n`. -/
theorem span_cycleDiffVec_eq_zeroSumHyperplane (n : ℕ) :
    Submodule.span ℝ (Set.range (cycleDiffVec n)) = zeroSumHyperplane n := by
  rcases n with _ | m
  · apply Subsingleton.elim
  · refine le_antisymm ?_ ?_
    · rw [Submodule.span_le]; rintro _ ⟨i, rfl⟩; exact cycleDiffVec_mem_zeroSumHyperplane (m + 1) i
    · rw [← span_cycleDiffVec_erase_eq_zeroSumHyperplane (0 : Fin (m + 1))]
      exact Submodule.span_mono (Set.image_subset_range _ _)

/-- **Cycle graphical zonotope** $Z_{n-1} \subseteq \mathbb{R}^n$, defined as the zonotope generated
by all cyclic difference vectors $\{e_i - e_{i + 1 \bmod n}\}_{i \in \mathrm{Fin}\, n}$. -/
def cycleZonotope (n : ℕ) : Set (Fin n → ℝ) := zonotope Finset.univ (cycleDiffVec n)

theorem cycleZonotope_def (n : ℕ) :
    cycleZonotope n = zonotope Finset.univ (cycleDiffVec n) := rfl

@[simp, grind =]
theorem mem_cycleZonotope_iff {n : ℕ} {x : Fin n → ℝ} :
    x ∈ cycleZonotope n ↔
      ∃ c : Fin n → ℝ, (∀ i, 0 ≤ c i ∧ c i ≤ 1) ∧ ∑ i : Fin n, c i • cycleDiffVec n i = x := by
  simp [cycleZonotope_def]

/-- Linear projection $\pi_n : \mathbb{R}^n \to \mathbb{R}^n$, $c \mapsto \sum_{i=1}^n c_i v_i$,
carrying the unit $n$-cube $[0, 1]^n$ onto $Z_{n-1}$. -/
def cycleZonotopeProj (n : ℕ) : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ) where
  toFun c := ∑ i : Fin n, c i • cycleDiffVec n i
  map_add' _ _ := by simp_rw [Pi.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' _ _ := by simp_rw [Pi.smul_apply, smul_eq_mul, mul_smul, ← Finset.smul_sum]; rfl

theorem cycleZonotopeProj_def (n : ℕ) (c : Fin n → ℝ) :
    cycleZonotopeProj n c = ∑ i : Fin n, c i • cycleDiffVec n i := rfl

@[simp, grind =]
theorem cycleZonotopeProj_apply (n : ℕ) (c : Fin n → ℝ) :
    cycleZonotopeProj n c = ∑ i : Fin n, c i • cycleDiffVec n i := rfl

/-- `cycleZonotope n` is the linear image of the unit $n$-cube $\{c : \forall i, c_i \in [0, 1]\}$
under `cycleZonotopeProj n`. -/
theorem cycleZonotope_eq_image_unitCube (n : ℕ) :
    cycleZonotope n = cycleZonotopeProj n '' {c : Fin n → ℝ | ∀ i, c i ∈ Set.Icc (0 : ℝ) 1} := by
  ext x; simp [mem_cycleZonotope_iff, Set.mem_Icc]

/-- Every point of `cycleZonotope n` lies in `zeroSumHyperplane n`. -/
theorem cycleZonotope_subset_zeroSumHyperplane (n : ℕ) :
    cycleZonotope n ⊆ (zeroSumHyperplane n : Set (Fin n → ℝ)) := by
  rintro _ ⟨c, -, rfl⟩
  exact Submodule.sum_mem _ fun i _ ↦
    Submodule.smul_mem _ (c i) (cycleDiffVec_mem_zeroSumHyperplane n i)

/-- Every cycle graphical zonotope `cycleZonotope n` is a convex polytope. -/
theorem isPolytope_cycleZonotope (n : ℕ) : IsPolytope (cycleZonotope n) :=
  isPolytope_zonotope Finset.univ (cycleDiffVec n)

/-- Every cycle graphical zonotope `cycleZonotope n` is convex. -/
theorem convex_cycleZonotope (n : ℕ) : Convex ℝ (cycleZonotope n) :=
  convex_zonotope Finset.univ (cycleDiffVec n)

/-- Central symmetry of `cycleZonotope n` about the origin: `-x ∈ cycleZonotope n ↔
x ∈ cycleZonotope n` (since $\sum_i v_i = 0$). -/
theorem neg_mem_cycleZonotope_iff {n : ℕ} {x : Fin n → ℝ} :
    -x ∈ cycleZonotope n ↔ x ∈ cycleZonotope n := by
  have h :=
    sub_mem_zonotope_iff (s := (Finset.univ : Finset (Fin n))) (v := cycleDiffVec n) (x := x)
  simpa [cycleZonotope_def, sum_cycleDiffVec] using h

end CycleGenerators

/-! ### 2. Proper Exposed Faces and Sign-Pattern Realization -/

section SignPatternsAndExposedFaces

/-- For any linear functional $\varphi \in (\mathbb{R}^n)^*$, $\sum_{i=1}^n \varphi(v_i) = 0$. -/
@[simp]
theorem sum_apply_cycleDiffVec {n : ℕ} (φ : Module.Dual ℝ (Fin n → ℝ)) :
    ∑ i : Fin n, φ (cycleDiffVec n i) = 0 := by
  rw [← map_sum, sum_cycleDiffVec, map_zero]

/-- If $\varphi(v_i) = 0$ for every $i$, then `zonotopeMaxFace` is the improper face
`cycleZonotope n`. -/
theorem zonotopeMaxFace_cycleDiffVec_eq_self_of_forall_eq_zero {n : ℕ}
    {φ : Module.Dual ℝ (Fin n → ℝ)} (h0 : ∀ i : Fin n, φ (cycleDiffVec n i) = 0) :
    zonotopeMaxFace Finset.univ (cycleDiffVec n) φ = cycleZonotope n := by
  have hpos : zonotopePosIndices Finset.univ (cycleDiffVec n) φ = ∅ := by ext i; simp [h0 i]
  have hzero : zonotopeZeroIndices Finset.univ (cycleDiffVec n) φ = Finset.univ := by
    ext i; simp [h0 i]
  rw [zonotopeMaxFace_eq_translate, hpos, hzero, Finset.sum_empty, ← cycleZonotope_def]; simp

/-- If $\varphi(v_i) \neq 0$ for at least one generator, then BOTH `zonotopePosIndices` and
`zonotopeNegIndices` are nonempty (because $\sum_i \varphi(v_i) = 0$). -/
theorem zonotopePosIndices_cycleDiffVec_nonempty_and_neg_nonempty_of_exists_ne_zero {n : ℕ}
    {φ : Module.Dual ℝ (Fin n → ℝ)} (hne : ∃ i : Fin n, φ (cycleDiffVec n i) ≠ 0) :
    (zonotopePosIndices Finset.univ (cycleDiffVec n) φ).Nonempty ∧
      (zonotopeNegIndices Finset.univ (cycleDiffVec n) φ).Nonempty := by
  obtain ⟨i₀, hi₀⟩ := hne
  have hsum : ∑ i : Fin n, φ (cycleDiffVec n i) = 0 := sum_apply_cycleDiffVec φ
  refine ⟨?_, ?_⟩
  · by_contra hno_pos; rw [Finset.not_nonempty_iff_eq_empty] at hno_pos
    have hle : ∀ i ∈ (Finset.univ : Finset (Fin n)), φ (cycleDiffVec n i) ≤ 0 := fun i _ ↦ by
      by_contra hgt
      have hmem : i ∈ zonotopePosIndices Finset.univ (cycleDiffVec n) φ := by
        simp [lt_of_not_ge hgt]
      exact Finset.notMem_empty i (hno_pos ▸ hmem)
    exact hi₀ ((Finset.sum_eq_zero_iff_of_nonpos hle).mp hsum i₀ (Finset.mem_univ i₀))
  · by_contra hno_neg; rw [Finset.not_nonempty_iff_eq_empty] at hno_neg
    have hge : ∀ i ∈ (Finset.univ : Finset (Fin n)), 0 ≤ φ (cycleDiffVec n i) := fun i _ ↦ by
      by_contra hlt
      have hmem : i ∈ zonotopeNegIndices Finset.univ (cycleDiffVec n) φ := by
        simp [lt_of_not_ge hlt]
      exact Finset.notMem_empty i (hno_neg ▸ hmem)
    exact hi₀ ((Finset.sum_eq_zero_iff_of_nonneg hge).mp hsum i₀ (Finset.mem_univ i₀))

/-- Whenever $\varphi$ does not vanish on all cyclic generators, its zero-index set is a proper
subset of `Finset.univ`. -/
theorem zonotopeZeroIndices_cycleDiffVec_ne_univ_of_exists_ne_zero {n : ℕ}
    {φ : Module.Dual ℝ (Fin n → ℝ)} (hne : ∃ i : Fin n, φ (cycleDiffVec n i) ≠ 0) :
    zonotopeZeroIndices Finset.univ (cycleDiffVec n) φ ≠ Finset.univ := by
  obtain ⟨i₀, hi₀⟩ := hne
  exact fun huniv ↦ hi₀ (mem_zonotopeZeroIndices_iff.mp (huniv.symm ▸ Finset.mem_univ i₀)).2

/-- `zonotopeMaxFace Finset.univ (cycleDiffVec n) φ` is a proper subset of `cycleZonotope n` if and
only if `∃ i, φ (cycleDiffVec n i) ≠ 0`. -/
theorem zonotopeMaxFace_cycleDiffVec_ne_iff {n : ℕ} {φ : Module.Dual ℝ (Fin n → ℝ)} :
    zonotopeMaxFace Finset.univ (cycleDiffVec n) φ ≠ cycleZonotope n ↔
      ∃ i : Fin n, φ (cycleDiffVec n i) ≠ 0 := by
  refine ⟨fun hne ↦ ?_, fun hne heq ↦ ?_⟩
  · by_contra! hall; exact hne (zonotopeMaxFace_cycleDiffVec_eq_self_of_forall_eq_zero hall)
  · obtain ⟨⟨i_pos, hipos⟩, -⟩ :=
      zonotopePosIndices_cycleDiffVec_nonempty_and_neg_nonempty_of_exists_ne_zero hne
    have h0_mem : (0 : Fin n → ℝ) ∈ zonotopeMaxFace Finset.univ (cycleDiffVec n) φ := by
      rw [heq, cycleZonotope_def]; exact zero_mem_zonotope Finset.univ (cycleDiffVec n)
    have h0_eq := (mem_zonotopeMaxFace_iff_apply_eq.mp h0_mem).2
    rw [map_zero] at h0_eq
    have hsum_pos : 0 < ∑ i ∈ zonotopePosIndices Finset.univ (cycleDiffVec n) φ,
        φ (cycleDiffVec n i) :=
      Finset.sum_pos (fun i hi ↦ (mem_zonotopePosIndices_iff.mp hi).2) ⟨i_pos, hipos⟩
    linarith

/-- Every maximizing face `zonotopeMaxFace Finset.univ (cycleDiffVec n) φ` is an exposed face of
`cycleZonotope n`. -/
theorem isExposed_zonotopeMaxFace_cycleDiffVec {n : ℕ} (φ : Module.Dual ℝ (Fin n → ℝ)) :
    IsExposed ℝ (cycleZonotope n) (zonotopeMaxFace Finset.univ (cycleDiffVec n) φ) :=
  isExposed_zonotopeMaxFace_of_continuous Finset.univ (cycleDiffVec n)
    (LinearMap.continuous_of_finiteDimensional φ)

/-- Balanced difference profile $d_i$: $|I_-|$ for $i \in I_+$, $-|I_+|$ for $i \in I_- \setminus
I_+$, and $0$ otherwise. -/
def cycleSignDiff {n : ℕ} (Ipos Ineg : Finset (Fin n)) (i : Fin n) : ℝ :=
  if i ∈ Ipos then (Ineg.card : ℝ) else if i ∈ Ineg then -(Ipos.card : ℝ) else 0

theorem cycleSignDiff_def {n : ℕ} (Ipos Ineg : Finset (Fin n)) (i : Fin n) :
    cycleSignDiff Ipos Ineg i =
      if i ∈ Ipos then (Ineg.card : ℝ) else if i ∈ Ineg then -(Ipos.card : ℝ) else 0 := rfl

private lemma sum_cycleSignDiff_of_disjoint {n : ℕ} {Ipos Ineg : Finset (Fin n)}
    (hdisj : Disjoint Ipos Ineg) :
    ∑ i : Fin n, cycleSignDiff Ipos Ineg i = 0 := by
  have hsplit : ∀ i : Fin n, cycleSignDiff Ipos Ineg i =
      (if i ∈ Ipos then (Ineg.card : ℝ) else 0) + (if i ∈ Ineg then -(Ipos.card : ℝ) else 0) := by
    intro i; rw [cycleSignDiff_def]
    by_cases hp : i ∈ Ipos
    · simp [hp, Finset.disjoint_left.mp hdisj hp]
    · simp [hp]
  simp_rw [hsplit]
  rw [Finset.sum_add_distrib, ← Finset.sum_filter, ← Finset.sum_filter]
  have hf1 : Finset.univ.filter (· ∈ Ipos) = Ipos := by ext i; simp
  have hf2 : Finset.univ.filter (· ∈ Ineg) = Ineg := by ext i; simp
  rw [hf1, hf2, Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul]; ring

/-- Prefix-sum weight vector $w_k = -\sum_{j < k} d_j$ realizing cyclic differences $w_i - w_{i+1} =
d_i$. -/
def cycleSignWeight {n : ℕ} (Ipos Ineg : Finset (Fin n)) (k : Fin n) : ℝ :=
  -∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j.val < k.val), cycleSignDiff Ipos Ineg j

theorem cycleSignWeight_def {n : ℕ} (Ipos Ineg : Finset (Fin n)) (k : Fin n) :
    cycleSignWeight Ipos Ineg k =
      -∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j.val < k.val), cycleSignDiff Ipos Ineg j := rfl

/-- Explicit linear functional $\varphi_{I_+, I_-}(x) = \sum_{k=1}^n w_k x_k$ realizing any
disjoint nonempty sign pattern $(I_+, I_-)$ on `cycleDiffVec n`. -/
def cycleSignFunctional {n : ℕ} (Ipos Ineg : Finset (Fin n)) :
    Module.Dual ℝ (Fin n → ℝ) where
  toFun x := ∑ k : Fin n, cycleSignWeight Ipos Ineg k * x k
  map_add' _ _ := by simp_rw [Pi.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' _ _ := by simp_rw [Pi.smul_apply, smul_eq_mul, mul_left_comm, ← Finset.mul_sum]; rfl

theorem cycleSignFunctional_def {n : ℕ} (Ipos Ineg : Finset (Fin n)) (x : Fin n → ℝ) :
    cycleSignFunctional Ipos Ineg x = ∑ k : Fin n, cycleSignWeight Ipos Ineg k * x k := rfl

@[simp, grind =]
theorem cycleSignFunctional_apply {n : ℕ} (Ipos Ineg : Finset (Fin n)) (x : Fin n → ℝ) :
    cycleSignFunctional Ipos Ineg x = ∑ k : Fin n, cycleSignWeight Ipos Ineg k * x k := rfl

/-- Evaluation of `cycleSignFunctional Ipos Ineg` on `cycleDiffVec n i` when `Disjoint Ipos Ineg`:
`φ (v_i) = cycleSignDiff Ipos Ineg i`. -/
theorem cycleSignFunctional_cycleDiffVec {n : ℕ} {Ipos Ineg : Finset (Fin n)}
    (hdisj : Disjoint Ipos Ineg) (i : Fin n) :
    cycleSignFunctional Ipos Ineg (cycleDiffVec n i) = cycleSignDiff Ipos Ineg i := by
  have hw_single : ∀ a : Fin n,
      cycleSignFunctional Ipos Ineg (Pi.single a 1) = cycleSignWeight Ipos Ineg a := fun a ↦ by
    rw [cycleSignFunctional_apply, Fintype.sum_eq_single a]
    · simp
    · intro k hk; simp [Pi.single_eq_of_ne hk]
  rw [cycleDiffVec_def, map_sub, hw_single, hw_single]
  by_cases hlast : i.val + 1 = n
  · have hsucc : cycleSucc i = ⟨0, i.pos⟩ := by ext; simp [val_cycleSucc, hlast]
    have hw0 : cycleSignWeight Ipos Ineg ⟨0, i.pos⟩ = 0 := by simp [cycleSignWeight_def]
    rw [hsucc, hw0, sub_zero, cycleSignWeight_def]
    have hpart : (Finset.univ : Finset (Fin n)) =
        insert i (Finset.univ.filter fun j : Fin n ↦ j.val < i.val) := by
      ext j; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_filter, true_and, true_iff]
      rcases lt_trichotomy j.val i.val with hlt | heq | hgt
      · exact Or.inr hlt
      · exact Or.inl (Fin.ext heq)
      · exfalso; have := j.isLt; omega
    have htot := sum_cycleSignDiff_of_disjoint hdisj
    rw [hpart, Finset.sum_insert (by simp)] at htot
    linarith
  · have hsucc_val : (cycleSucc i).val = i.val + 1 := by
      rw [val_cycleSucc, Nat.mod_eq_of_lt (by have := i.isLt; omega)]
    have hfilt : (Finset.univ.filter fun j : Fin n ↦ j.val < (cycleSucc i).val) =
        insert i (Finset.univ.filter fun j : Fin n ↦ j.val < i.val) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, hsucc_val]
      exact ⟨fun hj ↦ (Nat.lt_succ_iff_lt_or_eq.mp hj).symm.imp Fin.ext id,
        fun hj ↦ by rcases hj with rfl | hji <;> omega⟩
    rw [cycleSignWeight_def, cycleSignWeight_def, hfilt, Finset.sum_insert (by simp)]; ring

/-- **Sign-pattern realization (positive indices)**: for disjoint nonempty `Ipos, Ineg ⊆ Fin n`,
`zonotopePosIndices` of `cycleSignFunctional Ipos Ineg` equals `Ipos`. -/
@[simp]
theorem zonotopePosIndices_cycleSignFunctional {n : ℕ} {Ipos Ineg : Finset (Fin n)}
    (hdisj : Disjoint Ipos Ineg) (hpos : Ipos.Nonempty) (hneg : Ineg.Nonempty) :
    zonotopePosIndices Finset.univ (cycleDiffVec n) (cycleSignFunctional Ipos Ineg) = Ipos := by
  have hcpos : (0 : ℝ) < Ineg.card := Nat.cast_pos.mpr hneg.card_pos
  have hcneg : (0 : ℝ) < Ipos.card := Nat.cast_pos.mpr hpos.card_pos
  ext i; rw [mem_zonotopePosIndices_iff, cycleSignFunctional_cycleDiffVec hdisj, cycleSignDiff_def]
  simp only [Finset.mem_univ, true_and]
  by_cases hip : i ∈ Ipos
  · simp [hip, hcpos]
  · by_cases hin : i ∈ Ineg
    · simp only [hip, hin, ↓reduceIte, iff_false, not_lt]; linarith
    · simp [hip, hin]

/-- **Sign-pattern realization (negative indices)**: for disjoint nonempty `Ipos, Ineg ⊆ Fin n`,
`zonotopeNegIndices` of `cycleSignFunctional Ipos Ineg` equals `Ineg`. -/
@[simp]
theorem zonotopeNegIndices_cycleSignFunctional {n : ℕ} {Ipos Ineg : Finset (Fin n)}
    (hdisj : Disjoint Ipos Ineg) (hpos : Ipos.Nonempty) (hneg : Ineg.Nonempty) :
    zonotopeNegIndices Finset.univ (cycleDiffVec n) (cycleSignFunctional Ipos Ineg) = Ineg := by
  have hcpos : (0 : ℝ) < Ineg.card := Nat.cast_pos.mpr hneg.card_pos
  have hcneg : (0 : ℝ) < Ipos.card := Nat.cast_pos.mpr hpos.card_pos
  ext i; rw [mem_zonotopeNegIndices_iff, cycleSignFunctional_cycleDiffVec hdisj, cycleSignDiff_def]
  simp only [Finset.mem_univ, true_and]
  by_cases hip : i ∈ Ipos
  · simp only [hip, Finset.disjoint_left.mp hdisj hip, ↓reduceIte, iff_false, not_lt]; linarith
  · by_cases hin : i ∈ Ineg
    · simp [hip, hin, hcneg]
    · simp [hip, hin]

/-- **Sign-pattern realization (zero indices)**: for disjoint nonempty `Ipos, Ineg ⊆ Fin n`,
`zonotopeZeroIndices` of `cycleSignFunctional Ipos Ineg` equals `(Ipos ∪ Ineg)ᶜ`. -/
@[simp]
theorem zonotopeZeroIndices_cycleSignFunctional {n : ℕ} {Ipos Ineg : Finset (Fin n)}
    (hdisj : Disjoint Ipos Ineg) (hpos : Ipos.Nonempty) (hneg : Ineg.Nonempty) :
    zonotopeZeroIndices Finset.univ (cycleDiffVec n) (cycleSignFunctional Ipos Ineg) =
      (Ipos ∪ Ineg)ᶜ := by
  have hcpos : (Ineg.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hneg.card_pos.ne'
  have hcneg : (Ipos.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hpos.card_pos.ne'
  ext i; rw [mem_zonotopeZeroIndices_iff, cycleSignFunctional_cycleDiffVec hdisj, cycleSignDiff_def]
  simp only [Finset.mem_univ, true_and, Finset.mem_compl, Finset.mem_union]
  by_cases hip : i ∈ Ipos
  · simp [hip, hcpos]
  · by_cases hin : i ∈ Ineg
    · simp [hip, hin, hcneg]
    · simp [hip, hin]

end SignPatternsAndExposedFaces

end Papers.arxiv_2608_27887
