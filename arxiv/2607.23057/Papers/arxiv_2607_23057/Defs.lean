module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xia Huang, Dong Ye, "Asymptotically sharp
   Hardy-Rellich inequalities on lattices", arXiv:2607.23057, https://arxiv.org/abs/2607.23057.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Finsupp.Defs
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.Order.ConditionallyCompleteLattice.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Basic

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Data.Finsupp.Basic
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Definitions for Asymptotically Sharp Hardy–Rellich Inequalities

Core definitions and basic API for the discrete lattice $\mathbb{Z}^d$ and the flat torus
$\mathbb{T}^d = [-\pi, \pi]^d$ used throughout the formalization of Huang and Ye's
asymptotically sharp Hardy–Rellich inequalities (`arXiv:2607.23057v1`).

## Main declarations

* `Papers.arxiv_2607_23057.LatticePoint`, `latticeNormSq`, `IsVanishingOrigin`: lattice
  coordinates, Euclidean norm squared, and finitely supported functions vanishing at the origin.
* `Papers.arxiv_2607_23057.discreteGrad`, `discreteGradSq`, `discreteLaplacian`,
  `discreteLaplacianIter`, `discreteHighGradNormSq`, `latticeHardyRellichConst`: discrete
  differential operators and the sharp lattice Hardy–Rellich constants $\mathcal{C}_{m,d}$.
* `Papers.arxiv_2607_23057.torusCube`, `IsPeriodicTorus`, `IsTorusSmooth`,
  `IsZeroMeanTorusSmooth`: periodic and zero-mean $C^k$ spaces on $[-\pi, \pi]^d$.
* `Papers.arxiv_2607_23057.torusPartial`, `torusGradSq`, `torusLaplacian`,
  `torusLaplacianIter`, `torusHighGradNormSq`, `torusWeight`, `normTorusWeight`,
  `torusHardyRellichConst`: continuous differential operators, anisotropic trigonometric weights
  $\omega$ and $\rho$, and the sharp torus Hardy–Rellich constants $C_{d,k,\ell,\gamma}$.

## Source correspondence

* Lattice definitions and constants $\mathcal{C}_{m,d}$: `Huang-Ye.tex` lines 160–183 (equation
  (1.4)).
* Torus spaces, operators, weights $\omega, \rho$, and constants $C_{d,k,\ell,\gamma}$:
  `Huang-Ye.tex` lines 204–236 (Theorem 1.3, equation (1.5)) and line 399.
-/

public section

namespace Papers.arxiv_2607_23057

open scoped ContDiff

section Lattice

/-- A point of the $d$-dimensional integer lattice $\mathbb{Z}^d$. -/
abbrev LatticePoint (d : ℕ) := Fin d → ℤ

/-- The squared Euclidean norm $|n|^2 = \sum_{j=1}^d n_j^2$ of a lattice point
$n \in \mathbb{Z}^d$. -/
@[expose] def latticeNormSq {d : ℕ} (n : LatticePoint d) : ℝ :=
  ∑ j : Fin d, (n j : ℝ) ^ 2

theorem latticeNormSq_def {d : ℕ} :
    (latticeNormSq : LatticePoint d → ℝ) = fun n ↦ ∑ j : Fin d, (n j : ℝ) ^ 2 :=
  rfl

@[simp]
theorem latticeNormSq_apply {d : ℕ} (n : LatticePoint d) :
    latticeNormSq n = ∑ j : Fin d, (n j : ℝ) ^ 2 :=
  rfl

theorem latticeNormSq_zero {d : ℕ} : latticeNormSq (0 : LatticePoint d) = 0 := by
  simp

theorem latticeNormSq_nonneg {d : ℕ} (n : LatticePoint d) : 0 ≤ latticeNormSq n :=
  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

theorem latticeNormSq_eq_zero {d : ℕ} {n : LatticePoint d} :
    latticeNormSq n = 0 ↔ n = 0 := by
  rw [latticeNormSq_apply, Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)]
  simp [funext_iff]

theorem latticeNormSq_pos {d : ℕ} {n : LatticePoint d} (hn : n ≠ 0) :
    0 < latticeNormSq n :=
  lt_of_le_of_ne (latticeNormSq_nonneg n) (Ne.symm (mt latticeNormSq_eq_zero.mp hn))

theorem latticeNormSq_single {d : ℕ} (j : Fin d) (z : ℤ) :
    latticeNormSq (Pi.single j z) = (z : ℝ) ^ 2 := by
  rw [latticeNormSq_apply, Finset.sum_eq_single j]
  · simp
  · intro i _ hij
    simp [Pi.single_eq_of_ne hij]
  · intro hj
    exact absurd (Finset.mem_univ j) hj

theorem latticeNormSq_neg {d : ℕ} (n : LatticePoint d) :
    latticeNormSq (-n) = latticeNormSq n := by
  simp [latticeNormSq_apply]

/-- Predicate asserting that a finitely supported function $u \in C_c(\mathbb{Z}^d)$ vanishes at
the origin $0 \in \mathbb{Z}^d$, i.e., $u \in \mathcal{E}_0(\mathbb{Z}^d)$. -/
@[expose] def IsVanishingOrigin {d : ℕ} (u : LatticePoint d →₀ ℝ) : Prop :=
  u 0 = 0

@[simp]
theorem isVanishingOrigin_iff {d : ℕ} (u : LatticePoint d →₀ ℝ) :
    IsVanishingOrigin u ↔ u 0 = 0 :=
  Iff.rfl

theorem isVanishingOrigin_zero {d : ℕ} :
    IsVanishingOrigin (0 : LatticePoint d →₀ ℝ) :=
  rfl

/-- The $j$-th backward difference $(\nabla u(n))_j = u(n) - u(n - e_j)$ on $\mathbb{Z}^d$. -/
@[expose] def discreteGrad {d : ℕ} (u : LatticePoint d → ℝ) (n : LatticePoint d)
    (j : Fin d) : ℝ :=
  u n - u (n - Pi.single j 1)

theorem discreteGrad_def {d : ℕ} :
    (discreteGrad : (LatticePoint d → ℝ) → LatticePoint d → Fin d → ℝ) =
      fun u n j ↦ u n - u (n - Pi.single j 1) :=
  rfl

@[simp]
theorem discreteGrad_apply {d : ℕ} (u : LatticePoint d → ℝ) (n : LatticePoint d) (j : Fin d) :
    discreteGrad u n j = u n - u (n - Pi.single j 1) :=
  rfl

theorem discreteGrad_zero {d : ℕ} (n : LatticePoint d) (j : Fin d) :
    discreteGrad (0 : LatticePoint d → ℝ) n j = 0 := by
  simp

/-- The squared Euclidean norm $|\nabla u(n)|^2 = \sum_{j=1}^d |u(n) - u(n - e_j)|^2$ of the
discrete gradient on $\mathbb{Z}^d$. -/
@[expose] def discreteGradSq {d : ℕ} (u : LatticePoint d → ℝ) (n : LatticePoint d) : ℝ :=
  ∑ j : Fin d, (discreteGrad u n j) ^ 2

theorem discreteGradSq_def {d : ℕ} :
    (discreteGradSq : (LatticePoint d → ℝ) → LatticePoint d → ℝ) =
      fun u n ↦ ∑ j : Fin d, (discreteGrad u n j) ^ 2 :=
  rfl

@[simp]
theorem discreteGradSq_apply {d : ℕ} (u : LatticePoint d → ℝ) (n : LatticePoint d) :
    discreteGradSq u n = ∑ j : Fin d, (discreteGrad u n j) ^ 2 :=
  rfl

theorem discreteGradSq_zero {d : ℕ} (n : LatticePoint d) :
    discreteGradSq (0 : LatticePoint d → ℝ) n = 0 := by
  simp

theorem discreteGradSq_nonneg {d : ℕ} (u : LatticePoint d → ℝ) (n : LatticePoint d) :
    0 ≤ discreteGradSq u n :=
  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- The discrete Laplacian $\Delta u(n) = \sum_{j=1}^d (2 u(n) - u(n - e_j) - u(n + e_j))$ on
$\mathbb{Z}^d$. -/
@[expose] def discreteLaplacian {d : ℕ} (u : LatticePoint d → ℝ) (n : LatticePoint d) : ℝ :=
  ∑ j : Fin d, (2 * u n - u (n - Pi.single j 1) - u (n + Pi.single j 1))

theorem discreteLaplacian_def {d : ℕ} :
    (discreteLaplacian : (LatticePoint d → ℝ) → LatticePoint d → ℝ) =
      fun u n ↦ ∑ j : Fin d, (2 * u n - u (n - Pi.single j 1) - u (n + Pi.single j 1)) :=
  rfl

@[simp]
theorem discreteLaplacian_apply {d : ℕ} (u : LatticePoint d → ℝ) (n : LatticePoint d) :
    discreteLaplacian u n =
      ∑ j : Fin d, (2 * u n - u (n - Pi.single j 1) - u (n + Pi.single j 1)) :=
  rfl

theorem discreteLaplacian_zero {d : ℕ} (n : LatticePoint d) :
    discreteLaplacian (0 : LatticePoint d → ℝ) n = 0 := by
  simp

/-- The $k$-th iterate $\Delta^k$ of the discrete Laplacian on $\mathbb{Z}^d$. -/
@[expose] def discreteLaplacianIter {d : ℕ} : ℕ → (LatticePoint d → ℝ) → LatticePoint d → ℝ
  | 0 => id
  | k + 1 => fun u ↦ discreteLaplacian (discreteLaplacianIter k u)

@[simp]
theorem discreteLaplacianIter_zero {d : ℕ} (u : LatticePoint d → ℝ) :
    discreteLaplacianIter 0 u = u :=
  rfl

@[simp]
theorem discreteLaplacianIter_succ {d : ℕ} (k : ℕ) (u : LatticePoint d → ℝ) :
    discreteLaplacianIter (k + 1) u = discreteLaplacian (discreteLaplacianIter k u) :=
  rfl

@[simp]
theorem discreteLaplacianIter_zero_fn {d : ℕ} (k : ℕ) :
    discreteLaplacianIter k (0 : LatticePoint d → ℝ) = 0 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    ext n
    simp [ih]

/-- The squared norm $|\mathcal{D}^m u(n)|^2$ of the $m$-th order discrete differential operator
on $\mathbb{Z}^d$, equal to $|\Delta^{m/2} u(n)|^2$ for even $m$ and
$|\nabla \Delta^{(m-1)/2} u(n)|^2$ for odd $m$. -/
@[expose] def discreteHighGradNormSq {d : ℕ} (m : ℕ) (u : LatticePoint d → ℝ)
    (n : LatticePoint d) : ℝ :=
  if Even m then
    (discreteLaplacianIter (m / 2) u n) ^ 2
  else
    discreteGradSq (discreteLaplacianIter ((m - 1) / 2) u) n

theorem discreteHighGradNormSq_def {d : ℕ} (m : ℕ) :
    (discreteHighGradNormSq m : (LatticePoint d → ℝ) → LatticePoint d → ℝ) = fun u n ↦
      if Even m then
        (discreteLaplacianIter (m / 2) u n) ^ 2
      else
        discreteGradSq (discreteLaplacianIter ((m - 1) / 2) u) n :=
  rfl

@[simp]
theorem discreteHighGradNormSq_apply {d : ℕ} (m : ℕ) (u : LatticePoint d → ℝ)
    (n : LatticePoint d) :
    discreteHighGradNormSq m u n =
      if Even m then
        (discreteLaplacianIter (m / 2) u n) ^ 2
      else
        discreteGradSq (discreteLaplacianIter ((m - 1) / 2) u) n :=
  rfl

theorem discreteHighGradNormSq_even {d : ℕ} {m : ℕ} (hm : Even m) (u : LatticePoint d → ℝ)
    (n : LatticePoint d) :
    discreteHighGradNormSq m u n = (discreteLaplacianIter (m / 2) u n) ^ 2 := by
  simp [hm]

theorem discreteHighGradNormSq_odd {d : ℕ} {m : ℕ} (hm : Odd m) (u : LatticePoint d → ℝ)
    (n : LatticePoint d) :
    discreteHighGradNormSq m u n = discreteGradSq (discreteLaplacianIter ((m - 1) / 2) u) n := by
  simp [Nat.not_even_iff_odd.mpr hm]

theorem discreteHighGradNormSq_zero_fn {d : ℕ} (m : ℕ) (n : LatticePoint d) :
    discreteHighGradNormSq m (0 : LatticePoint d → ℝ) n = 0 := by
  simp [discreteHighGradNormSq_apply]

theorem discreteHighGradNormSq_nonneg {d : ℕ} (m : ℕ) (u : LatticePoint d → ℝ)
    (n : LatticePoint d) :
    0 ≤ discreteHighGradNormSq m u n := by
  rw [discreteHighGradNormSq_apply]
  split_ifs
  · exact sq_nonneg _
  · exact discreteGradSq_nonneg _ _

private theorem exists_finset_discreteGrad {d : ℕ} {f : LatticePoint d → ℝ}
    (hf : ∃ S : Finset (LatticePoint d), ∀ n ∉ S, f n = 0) (j : Fin d) :
    ∃ S' : Finset (LatticePoint d), ∀ n ∉ S', discreteGrad f n j = 0 := by
  classical
  obtain ⟨S, hS⟩ := hf
  refine ⟨S ∪ S.image (· + Pi.single j 1), fun n hn ↦ ?_⟩
  simp only [Finset.mem_union, Finset.mem_image, not_or, not_exists, not_and] at hn
  have h1 : f n = 0 := hS n hn.1
  have h2 : f (n - Pi.single j 1) = 0 := hS _ fun hmem ↦ hn.2 _ hmem (sub_add_cancel n _)
  simp [h1, h2]

private theorem exists_finset_discreteGradSq {d : ℕ} {f : LatticePoint d → ℝ}
    (hf : ∃ S : Finset (LatticePoint d), ∀ n ∉ S, f n = 0) :
    ∃ S' : Finset (LatticePoint d), ∀ n ∉ S', discreteGradSq f n = 0 := by
  classical
  obtain ⟨S, hS⟩ := hf
  refine ⟨Finset.univ.biUnion fun j : Fin d ↦ S ∪ S.image (· + Pi.single j 1), fun n hn ↦ ?_⟩
  rw [discreteGradSq_apply]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  have hnj : n ∉ S ∪ S.image (· + Pi.single j 1) := fun hmem ↦
    hn (Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, hmem⟩)
  simp only [Finset.mem_union, Finset.mem_image, not_or, not_exists, not_and] at hnj
  have h1 : f n = 0 := hS n hnj.1
  have h2 : f (n - Pi.single j 1) = 0 := hS _ fun hmem ↦ hnj.2 _ hmem (sub_add_cancel n _)
  simp [h1, h2]

private theorem exists_finset_discreteLaplacian {d : ℕ} {f : LatticePoint d → ℝ}
    (hf : ∃ S : Finset (LatticePoint d), ∀ n ∉ S, f n = 0) :
    ∃ S' : Finset (LatticePoint d), ∀ n ∉ S', discreteLaplacian f n = 0 := by
  classical
  obtain ⟨S, hS⟩ := hf
  refine ⟨S ∪ Finset.univ.biUnion fun j : Fin d ↦
    S.image (· + Pi.single j 1) ∪ S.image (· - Pi.single j 1), fun n hn ↦ ?_⟩
  simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image,
    not_or, not_exists, not_and] at hn
  rw [discreteLaplacian_apply]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  have h0 : f n = 0 := hS n hn.1
  have h1 : f (n - Pi.single j 1) = 0 :=
    hS _ fun hmem ↦ (hn.2 j).1 _ hmem (sub_add_cancel n _)
  have h2 : f (n + Pi.single j 1) = 0 :=
    hS _ fun hmem ↦ (hn.2 j).2 _ hmem (add_sub_cancel_right n _)
  simp [h0, h1, h2]

private theorem exists_finset_discreteLaplacianIter {d : ℕ} (k : ℕ) {f : LatticePoint d → ℝ}
    (hf : ∃ S : Finset (LatticePoint d), ∀ n ∉ S, f n = 0) :
    ∃ S' : Finset (LatticePoint d), ∀ n ∉ S', discreteLaplacianIter k f n = 0 := by
  induction k with
  | zero => exact hf
  | succ k ih => exact exists_finset_discreteLaplacian ih

private theorem exists_finset_discreteHighGradNormSq {d : ℕ} (m : ℕ) (u : LatticePoint d →₀ ℝ) :
    ∃ S : Finset (LatticePoint d), ∀ n ∉ S, discreteHighGradNormSq m u n = 0 := by
  have hu : ∃ S : Finset (LatticePoint d), ∀ n ∉ S, (u : LatticePoint d → ℝ) n = 0 :=
    ⟨u.support, fun _ hn ↦ Finsupp.notMem_support_iff.mp hn⟩
  by_cases hm : Even m
  · obtain ⟨S, hS⟩ := exists_finset_discreteLaplacianIter (m / 2) hu
    refine ⟨S, fun n hn ↦ ?_⟩
    rw [discreteHighGradNormSq_even hm, hS n hn, sq, zero_mul]
  · obtain ⟨S, hS⟩ := exists_finset_discreteGradSq
      (exists_finset_discreteLaplacianIter ((m - 1) / 2) hu)
    refine ⟨S, fun n hn ↦ ?_⟩
    rw [discreteHighGradNormSq_odd (Nat.not_even_iff_odd.mp hm), hS n hn]

theorem finite_support_discreteGrad {d : ℕ} {f : LatticePoint d → ℝ}
    (hf : (Function.support f).Finite) (j : Fin d) :
    (Function.support (fun n ↦ discreteGrad f n j)).Finite := by
  obtain ⟨S, hS⟩ := exists_finset_discreteGrad ⟨hf.toFinset, fun n hn ↦ by
    by_contra hfn
    exact hn (hf.mem_toFinset.mpr hfn)⟩ j
  refine S.finite_toSet.subset fun n hn ↦ ?_
  by_contra hnS
  exact hn (hS n hnS)

theorem finite_support_discreteLaplacian {d : ℕ} {f : LatticePoint d → ℝ}
    (hf : (Function.support f).Finite) :
    (Function.support (discreteLaplacian f)).Finite := by
  obtain ⟨S, hS⟩ := exists_finset_discreteLaplacian ⟨hf.toFinset, fun n hn ↦ by
    by_contra hfn
    exact hn (hf.mem_toFinset.mpr hfn)⟩
  refine S.finite_toSet.subset fun n hn ↦ ?_
  by_contra hnS
  exact hn (hS n hnS)

theorem finite_support_discreteLaplacianIter {d : ℕ} (k : ℕ) {f : LatticePoint d → ℝ}
    (hf : (Function.support f).Finite) :
    (Function.support (discreteLaplacianIter k f)).Finite := by
  induction k with
  | zero => exact hf
  | succ k ih => exact finite_support_discreteLaplacian ih

theorem finite_support_discreteHighGradNormSq {d : ℕ} (m : ℕ) (u : LatticePoint d →₀ ℝ) :
    (Function.support (discreteHighGradNormSq m u)).Finite := by
  obtain ⟨S, hS⟩ := exists_finset_discreteHighGradNormSq m u
  refine S.finite_toSet.subset fun n hn ↦ ?_
  by_contra hnS
  exact hn (hS n hnS)

theorem summable_discreteHighGradNormSq {d : ℕ} (m : ℕ) (u : LatticePoint d →₀ ℝ) :
    Summable (discreteHighGradNormSq m u) := by
  obtain ⟨S, hS⟩ := exists_finset_discreteHighGradNormSq m u
  exact summable_of_ne_finset_zero hS

theorem summable_latticeWeight_sq {d : ℕ} (m : ℕ) (u : LatticePoint d →₀ ℝ) :
    Summable (fun n : LatticePoint d ↦
      if n = 0 then 0 else (u n) ^ 2 / (latticeNormSq n) ^ m) := by
  refine summable_of_ne_finset_zero (s := u.support) fun n hn ↦ ?_
  have hun : u n = 0 := Finsupp.notMem_support_iff.mp hn
  simp [hun]

/-- The sharp Hardy–Rellich constant $\mathcal{C}_{m,d}$ on the lattice $\mathbb{Z}^d$, defined as
the supremum of constants $C$ satisfying
$C \sum_{n \neq 0} \frac{|u(n)|^2}{|n|^{2m}} \le \sum_{n \in \mathbb{Z}^d} |\mathcal{D}^m u(n)|^2$
for all $u \in \mathcal{E}_0(\mathbb{Z}^d)$. -/
@[expose] noncomputable def latticeHardyRellichConst (m d : ℕ) : ℝ :=
  sSup {C : ℝ | ∀ u : LatticePoint d →₀ ℝ, IsVanishingOrigin u →
    C * ∑' n : LatticePoint d, (if n = 0 then 0 else (u n) ^ 2 / (latticeNormSq n) ^ m) ≤
      ∑' n : LatticePoint d, discreteHighGradNormSq m u n}

theorem latticeHardyRellichConst_def (m d : ℕ) :
    latticeHardyRellichConst m d =
      sSup {C : ℝ | ∀ u : LatticePoint d →₀ ℝ, IsVanishingOrigin u →
        C * ∑' n : LatticePoint d, (if n = 0 then 0 else (u n) ^ 2 / (latticeNormSq n) ^ m) ≤
          ∑' n : LatticePoint d, discreteHighGradNormSq m u n} :=
  rfl

private theorem zero_mem_latticeHardyRellichSet (m d : ℕ) :
    (0 : ℝ) ∈ {C : ℝ | ∀ u : LatticePoint d →₀ ℝ, IsVanishingOrigin u →
      C * ∑' n : LatticePoint d, (if n = 0 then 0 else (u n) ^ 2 / (latticeNormSq n) ^ m) ≤
        ∑' n : LatticePoint d, discreteHighGradNormSq m u n} := by
  intro u _
  rw [zero_mul]
  exact tsum_nonneg fun n ↦ discreteHighGradNormSq_nonneg m u n

theorem bddAbove_latticeHardyRellichSet (m d : ℕ) (hd : 1 ≤ d) :
    BddAbove {C : ℝ | ∀ u : LatticePoint d →₀ ℝ, IsVanishingOrigin u →
      C * ∑' n : LatticePoint d, (if n = 0 then 0 else (u n) ^ 2 / (latticeNormSq n) ^ m) ≤
        ∑' n : LatticePoint d, discreteHighGradNormSq m u n} := by
  classical
  let i₀ : Fin d := ⟨0, hd⟩
  let e₀ : LatticePoint d := Pi.single i₀ 1
  let u₀ : LatticePoint d →₀ ℝ := Finsupp.single e₀ 1 - Finsupp.single (-e₀) 1
  have he₀_ne : e₀ ≠ 0 := by
    intro h
    have := congr_fun h i₀
    simp [e₀] at this
  have hneg_ne : -e₀ ≠ 0 := neg_ne_zero.mpr he₀_ne
  have he₀_ne_neg : e₀ ≠ -e₀ := by
    intro h
    have := congr_fun h i₀
    simp [e₀] at this
  have hu₀_zero : IsVanishingOrigin u₀ := by
    simp [isVanishingOrigin_iff, u₀, he₀_ne.symm, hneg_ne.symm]
  let g : LatticePoint d → ℝ := fun n ↦
    if n = 0 then 0 else (u₀ n) ^ 2 / (latticeNormSq n) ^ m
  have hg_sum : ∑' n, g n = 2 := by
    have hsupp : Function.support g ⊆ ({e₀, -e₀} : Finset (LatticePoint d)) := by
      intro n hn
      simp only [g, Function.mem_support, ne_eq] at hn
      split_ifs at hn with h0
      · exact absurd rfl hn
      · by_cases h1 : n = e₀
        · simp [h1]
        · by_cases h2 : n = -e₀
          · simp [h2]
          · exfalso
            apply hn
            simp [u₀, Ne.symm h1, Ne.symm h2]
    rw [tsum_eq_sum (s := {e₀, -e₀}) (fun n hn ↦ by
      by_contra hgn
      exact hn (hsupp (Function.mem_support.mpr hgn)))]
    rw [Finset.sum_pair he₀_ne_neg]
    have hnorm : latticeNormSq e₀ = 1 := by
      dsimp only [e₀]
      rw [latticeNormSq_single]
      norm_num
    have hge : g e₀ = 1 := by
      simp only [g, u₀, he₀_ne, ↓reduceIte, Finsupp.sub_apply, Finsupp.single_eq_same,
        Finsupp.single_eq_of_ne he₀_ne_neg, sub_zero, one_pow, hnorm, div_one]
    have hgne : g (-e₀) = 1 := by
      simp only [g, u₀, hneg_ne, ↓reduceIte, Finsupp.sub_apply,
        Finsupp.single_eq_of_ne he₀_ne_neg.symm, Finsupp.single_eq_same, zero_sub, neg_sq,
        one_pow, latticeNormSq_neg, hnorm, div_one]
    linarith
  refine ⟨(∑' n : LatticePoint d, discreteHighGradNormSq m u₀ n) / 2, fun C hC ↦ ?_⟩
  have hCu₀ := hC u₀ hu₀_zero
  change C * ∑' n, g n ≤ _ at hCu₀
  rw [hg_sum] at hCu₀
  linarith

theorem latticeHardyRellichConst_nonneg (m d : ℕ) :
    0 ≤ latticeHardyRellichConst m d := by
  by_cases hd : 1 ≤ d
  · exact le_csSup (bddAbove_latticeHardyRellichSet m d hd) (zero_mem_latticeHardyRellichSet m d)
  · have hd0 : d = 0 := Nat.eq_zero_of_not_pos hd
    subst hd0
    have huniv : {C : ℝ | ∀ u : LatticePoint 0 →₀ ℝ, IsVanishingOrigin u →
        C * ∑' n : LatticePoint 0, (if n = 0 then 0 else (u n) ^ 2 / (latticeNormSq n) ^ m) ≤
          ∑' n : LatticePoint 0, discreteHighGradNormSq m u n} = Set.univ := by
      ext C
      simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      intro u hu
      have hu0 : u = 0 := by
        refine Finsupp.ext fun n ↦ ?_
        have hn0 : n = 0 := funext fun i ↦ Fin.elim0 i
        rw [hn0]
        exact hu
      simp [hu0]
    rw [latticeHardyRellichConst_def, huniv, Real.sSup_univ]

theorem latticeHardyRellichConst_spec (m d : ℕ) (u : LatticePoint d →₀ ℝ)
    (hu : IsVanishingOrigin u) :
    latticeHardyRellichConst m d *
        ∑' n : LatticePoint d, (if n = 0 then 0 else (u n) ^ 2 / (latticeNormSq n) ^ m) ≤
      ∑' n : LatticePoint d, discreteHighGradNormSq m u n := by
  by_cases hd : 1 ≤ d
  · set denom := ∑' n : LatticePoint d, if n = 0 then 0 else (u n) ^ 2 / (latticeNormSq n) ^ m
    have hdenom_nonneg : 0 ≤ denom := by
      refine tsum_nonneg fun n ↦ ?_
      split_ifs
      · exact le_rfl
      · exact div_nonneg (sq_nonneg _) (pow_nonneg (latticeNormSq_nonneg n) m)
    rcases eq_or_lt_of_le hdenom_nonneg with h0 | hpos
    · rw [← h0, mul_zero]
      exact tsum_nonneg fun n ↦ discreteHighGradNormSq_nonneg m u n
    · rw [← le_div_iff₀ hpos]
      refine csSup_le ⟨0, zero_mem_latticeHardyRellichSet m d⟩ fun C hC ↦ ?_
      rw [le_div_iff₀ hpos]
      exact hC u hu
  · have hd0 : d = 0 := Nat.eq_zero_of_not_pos hd
    subst hd0
    have hu0 : u = 0 := by
      refine Finsupp.ext fun n ↦ ?_
      have hn0 : n = 0 := funext fun i ↦ Fin.elim0 i
      rw [hn0]
      exact hu
    simp [hu0]

end Lattice

section Torus

/-- The fundamental cube $[-\pi, \pi]^d \subset \mathbb{R}^d$ representing the flat torus
$\mathbb{T}^d$. -/
@[expose] def torusCube (d : ℕ) : Set (EuclideanSpace ℝ (Fin d)) :=
  {x | ∀ j : Fin d, x.ofLp j ∈ Set.Icc (-Real.pi) Real.pi}

theorem torusCube_def (d : ℕ) :
    torusCube d = {x | ∀ j : Fin d, x.ofLp j ∈ Set.Icc (-Real.pi) Real.pi} :=
  rfl

@[simp]
theorem mem_torusCube_iff {d : ℕ} {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ torusCube d ↔ ∀ j : Fin d, x.ofLp j ∈ Set.Icc (-Real.pi) Real.pi :=
  Iff.rfl

theorem isClosed_torusCube (d : ℕ) : IsClosed (torusCube d) := by
  have heq : torusCube d = ⋂ j : Fin d,
      (fun x : EuclideanSpace ℝ (Fin d) ↦ x.ofLp j) ⁻¹' Set.Icc (-Real.pi) Real.pi := by
    ext x
    simp
  rw [heq]
  exact isClosed_iInter fun j ↦ isClosed_Icc.preimage (EuclideanSpace.proj j).continuous

theorem isCompact_torusCube (d : ℕ) : IsCompact (torusCube d) := by
  refine Metric.isCompact_iff_isClosed_bounded.mpr ⟨isClosed_torusCube d, ?_⟩
  rw [isBounded_iff_forall_norm_le]
  refine ⟨√(d : ℝ) * Real.pi, fun x hx ↦ ?_⟩
  have hsq : ‖x‖ ^ 2 ≤ (√(d : ℝ) * Real.pi) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, mul_pow, Real.sq_sqrt (Nat.cast_nonneg d)]
    calc
      ∑ j : Fin d, ‖x.ofLp j‖ ^ 2 ≤ ∑ _j : Fin d, Real.pi ^ 2 := by
        refine Finset.sum_le_sum fun j _ ↦ ?_
        rw [Real.norm_eq_abs, sq_abs]
        have habs : |x.ofLp j| ≤ Real.pi := abs_le.mpr (hx j)
        exact sq_le_sq.mpr (by rwa [abs_of_nonneg Real.pi_pos.le])
      _ = (d : ℝ) * Real.pi ^ 2 := by simp
  nlinarith [norm_nonneg x, mul_nonneg (Real.sqrt_nonneg d) Real.pi_pos.le]

theorem measurableSet_torusCube (d : ℕ) : MeasurableSet (torusCube d) :=
  (isCompact_torusCube d).measurableSet

/-- Predicate asserting that $\varphi : \mathbb{R}^d \to \mathbb{R}$ is $2\pi$-periodic in every
coordinate direction. -/
@[expose] def IsPeriodicTorus (d : ℕ) (φ : EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  ∀ x : EuclideanSpace ℝ (Fin d), ∀ j : Fin d,
    φ (x + (2 * Real.pi) • WithLp.toLp 2 (Pi.single j 1)) = φ x

@[simp]
theorem isPeriodicTorus_iff {d : ℕ} {φ : EuclideanSpace ℝ (Fin d) → ℝ} :
    IsPeriodicTorus d φ ↔ ∀ x : EuclideanSpace ℝ (Fin d), ∀ j : Fin d,
      φ (x + (2 * Real.pi) • WithLp.toLp 2 (Pi.single j 1)) = φ x :=
  Iff.rfl

/-- The space $C^k(\mathbb{T}^d)$ of $2\pi$-periodic $C^k$ functions on $\mathbb{R}^d$. -/
@[expose] def IsTorusSmooth (d : ℕ) (k : ℕ∞ω) (φ : EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  ContDiff ℝ k φ ∧ IsPeriodicTorus d φ

@[simp]
theorem isTorusSmooth_iff {d : ℕ} {k : ℕ∞ω} {φ : EuclideanSpace ℝ (Fin d) → ℝ} :
    IsTorusSmooth d k φ ↔ ContDiff ℝ k φ ∧ IsPeriodicTorus d φ :=
  Iff.rfl

/-- The space $\dot{C}^k(\mathbb{T}^d)$ of $2\pi$-periodic $C^k$ functions with zero average over
$[-\pi, \pi]^d$. -/
@[expose] def IsZeroMeanTorusSmooth (d : ℕ) (k : ℕ∞ω) (φ : EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  IsTorusSmooth d k φ ∧ ∫ x in torusCube d, φ x = 0

@[simp]
theorem isZeroMeanTorusSmooth_iff {d : ℕ} {k : ℕ∞ω} {φ : EuclideanSpace ℝ (Fin d) → ℝ} :
    IsZeroMeanTorusSmooth d k φ ↔ IsTorusSmooth d k φ ∧ ∫ x in torusCube d, φ x = 0 :=
  Iff.rfl

/-- The $j$-th partial derivative $\partial_{x_j} \varphi(x) = D\varphi(x)(e_j)$ on
$\mathbb{R}^d$. -/
@[expose] noncomputable def torusPartial {d : ℕ} (j : Fin d)
    (φ : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  fderiv ℝ φ x (WithLp.toLp 2 (Pi.single j 1))

theorem torusPartial_def {d : ℕ} (j : Fin d) :
    (torusPartial j : (EuclideanSpace ℝ (Fin d) → ℝ) → EuclideanSpace ℝ (Fin d) → ℝ) =
      fun φ x ↦ fderiv ℝ φ x (WithLp.toLp 2 (Pi.single j 1)) :=
  rfl

@[simp]
theorem torusPartial_apply {d : ℕ} (j : Fin d) (φ : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    torusPartial j φ x = fderiv ℝ φ x (WithLp.toLp 2 (Pi.single j 1)) :=
  rfl

theorem torusPartial_zero {d : ℕ} (j : Fin d) (x : EuclideanSpace ℝ (Fin d)) :
    torusPartial j (0 : EuclideanSpace ℝ (Fin d) → ℝ) x = 0 := by
  simp

/-- The squared Euclidean norm $|\nabla \varphi(x)|^2 = \sum_{j=1}^d (\partial_{x_j} \varphi(x))^2$
of the gradient on $\mathbb{T}^d$. -/
@[expose] noncomputable def torusGradSq {d : ℕ} (φ : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑ j : Fin d, (torusPartial j φ x) ^ 2

theorem torusGradSq_def {d : ℕ} :
    (torusGradSq : (EuclideanSpace ℝ (Fin d) → ℝ) → EuclideanSpace ℝ (Fin d) → ℝ) =
      fun φ x ↦ ∑ j : Fin d, (torusPartial j φ x) ^ 2 :=
  rfl

@[simp]
theorem torusGradSq_apply {d : ℕ} (φ : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    torusGradSq φ x = ∑ j : Fin d, (torusPartial j φ x) ^ 2 :=
  rfl

theorem torusGradSq_zero {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    torusGradSq (0 : EuclideanSpace ℝ (Fin d) → ℝ) x = 0 := by
  simp

theorem torusGradSq_nonneg {d : ℕ} (φ : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    0 ≤ torusGradSq φ x :=
  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- The Euclidean Laplacian $\Delta \varphi(x) = \sum_{j=1}^d \partial_{x_j}^2 \varphi(x)$ on
$\mathbb{T}^d$. -/
@[expose] noncomputable def torusLaplacian {d : ℕ} (φ : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑ j : Fin d, torusPartial j (torusPartial j φ) x

theorem torusLaplacian_def {d : ℕ} :
    (torusLaplacian : (EuclideanSpace ℝ (Fin d) → ℝ) → EuclideanSpace ℝ (Fin d) → ℝ) =
      fun φ x ↦ ∑ j : Fin d, torusPartial j (torusPartial j φ) x :=
  rfl

@[simp]
theorem torusLaplacian_apply {d : ℕ} (φ : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    torusLaplacian φ x = ∑ j : Fin d, torusPartial j (torusPartial j φ) x :=
  rfl

theorem torusLaplacian_zero {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    torusLaplacian (0 : EuclideanSpace ℝ (Fin d) → ℝ) x = 0 := by
  have h0 : ∀ j : Fin d, torusPartial j (0 : EuclideanSpace ℝ (Fin d) → ℝ) = 0 :=
    fun j ↦ funext (torusPartial_zero j)
  simp [h0]

/-- The $k$-th iterate $\Delta^k$ of the Laplacian on $\mathbb{T}^d$. -/
@[expose] noncomputable def torusLaplacianIter {d : ℕ} :
    ℕ → (EuclideanSpace ℝ (Fin d) → ℝ) → EuclideanSpace ℝ (Fin d) → ℝ
  | 0 => id
  | k + 1 => fun φ ↦ torusLaplacian (torusLaplacianIter k φ)

@[simp]
theorem torusLaplacianIter_zero {d : ℕ} (φ : EuclideanSpace ℝ (Fin d) → ℝ) :
    torusLaplacianIter 0 φ = φ :=
  rfl

@[simp]
theorem torusLaplacianIter_succ {d : ℕ} (k : ℕ) (φ : EuclideanSpace ℝ (Fin d) → ℝ) :
    torusLaplacianIter (k + 1) φ = torusLaplacian (torusLaplacianIter k φ) :=
  rfl

@[simp]
theorem torusLaplacianIter_zero_fn {d : ℕ} (k : ℕ) :
    torusLaplacianIter k (0 : EuclideanSpace ℝ (Fin d) → ℝ) = 0 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [torusLaplacianIter_succ, ih]
    ext x
    exact torusLaplacian_zero x

/-- The squared norm $|D^\ell \varphi(x)|^2$ of the $\ell$-th order differential operator on
$\mathbb{T}^d$, equal to $|\Delta^{\ell/2} \varphi(x)|^2$ for even $\ell$ and
$|\nabla \Delta^{(\ell-1)/2} \varphi(x)|^2$ for odd $\ell$. -/
@[expose] noncomputable def torusHighGradNormSq {d : ℕ} (l : ℕ)
    (φ : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  if Even l then
    (torusLaplacianIter (l / 2) φ x) ^ 2
  else
    torusGradSq (torusLaplacianIter ((l - 1) / 2) φ) x

theorem torusHighGradNormSq_def {d : ℕ} (l : ℕ) :
    (torusHighGradNormSq l : (EuclideanSpace ℝ (Fin d) → ℝ) → EuclideanSpace ℝ (Fin d) → ℝ) =
      fun φ x ↦
        if Even l then
          (torusLaplacianIter (l / 2) φ x) ^ 2
        else
          torusGradSq (torusLaplacianIter ((l - 1) / 2) φ) x :=
  rfl

@[simp]
theorem torusHighGradNormSq_apply {d : ℕ} (l : ℕ) (φ : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    torusHighGradNormSq l φ x =
      if Even l then
        (torusLaplacianIter (l / 2) φ x) ^ 2
      else
        torusGradSq (torusLaplacianIter ((l - 1) / 2) φ) x :=
  rfl

theorem torusHighGradNormSq_even {d : ℕ} {l : ℕ} (hl : Even l) (φ : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    torusHighGradNormSq l φ x = (torusLaplacianIter (l / 2) φ x) ^ 2 := by
  simp [hl]

theorem torusHighGradNormSq_odd {d : ℕ} {l : ℕ} (hl : Odd l) (φ : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    torusHighGradNormSq l φ x = torusGradSq (torusLaplacianIter ((l - 1) / 2) φ) x := by
  simp [Nat.not_even_iff_odd.mpr hl]

theorem torusHighGradNormSq_zero_fn {d : ℕ} (l : ℕ) (x : EuclideanSpace ℝ (Fin d)) :
    torusHighGradNormSq l (0 : EuclideanSpace ℝ (Fin d) → ℝ) x = 0 := by
  simp [torusHighGradNormSq_apply]

theorem torusHighGradNormSq_nonneg {d : ℕ} (l : ℕ) (φ : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    0 ≤ torusHighGradNormSq l φ x := by
  rw [torusHighGradNormSq_apply]
  split_ifs
  · exact sq_nonneg _
  · exact torusGradSq_nonneg _ _

/-- The anisotropic trigonometric weight $\omega(x) = \sum_{j=1}^d \sin^2(x_j / 2)$ on
$\mathbb{T}^d$. -/
@[expose] noncomputable def torusWeight (d : ℕ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑ j : Fin d, (Real.sin (x.ofLp j / 2)) ^ 2

theorem torusWeight_def (d : ℕ) :
    torusWeight d = fun x : EuclideanSpace ℝ (Fin d) ↦
      ∑ j : Fin d, (Real.sin (x.ofLp j / 2)) ^ 2 :=
  rfl

@[simp]
theorem torusWeight_apply (d : ℕ) (x : EuclideanSpace ℝ (Fin d)) :
    torusWeight d x = ∑ j : Fin d, (Real.sin (x.ofLp j / 2)) ^ 2 :=
  rfl

theorem torusWeight_nonneg (d : ℕ) (x : EuclideanSpace ℝ (Fin d)) :
    0 ≤ torusWeight d x :=
  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

theorem torusWeight_le_dim (d : ℕ) (x : EuclideanSpace ℝ (Fin d)) :
    torusWeight d x ≤ (d : ℝ) := by
  calc
    torusWeight d x = ∑ j : Fin d, (Real.sin (x.ofLp j / 2)) ^ 2 := rfl
    _ ≤ ∑ _j : Fin d, (1 : ℝ) := Finset.sum_le_sum fun j _ ↦ Real.sin_sq_le_one _
    _ = (d : ℝ) := by simp

theorem isPeriodicTorus_torusWeight (d : ℕ) :
    IsPeriodicTorus d (torusWeight d) := by
  intro x j
  simp only [torusWeight_apply, WithLp.ofLp_add, WithLp.ofLp_smul,
    Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases hij : i = j
  · subst hij
    simp only [Pi.single_eq_same, mul_one]
    have harg : (x.ofLp i + 2 * Real.pi) / 2 = x.ofLp i / 2 + Real.pi := by ring
    rw [harg, Real.sin_add_pi, neg_sq]
  · simp [Pi.single_eq_of_ne hij]

theorem contDiff_torusWeight (d : ℕ) (k : ℕ∞ω) :
    ContDiff ℝ k (torusWeight d) := by
  refine ContDiff.sum fun j _ ↦ ?_
  let p : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ := EuclideanSpace.proj j
  exact (Real.contDiff_sin.comp (p.contDiff.div_const 2)).pow 2

theorem isTorusSmooth_torusWeight (d : ℕ) (k : ℕ∞ω) :
    IsTorusSmooth d k (torusWeight d) :=
  ⟨contDiff_torusWeight d k, isPeriodicTorus_torusWeight d⟩

/-- The normalized anisotropic weight $\rho(x) = \frac{2}{d} \omega(x)$ on $\mathbb{T}^d$. -/
@[expose] noncomputable def normTorusWeight (d : ℕ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (2 / (d : ℝ)) * torusWeight d x

theorem normTorusWeight_def (d : ℕ) :
    normTorusWeight d = fun x : EuclideanSpace ℝ (Fin d) ↦ (2 / (d : ℝ)) * torusWeight d x :=
  rfl

@[simp]
theorem normTorusWeight_apply (d : ℕ) (x : EuclideanSpace ℝ (Fin d)) :
    normTorusWeight d x = (2 / (d : ℝ)) * torusWeight d x :=
  rfl

theorem normTorusWeight_nonneg (d : ℕ) (x : EuclideanSpace ℝ (Fin d)) :
    0 ≤ normTorusWeight d x :=
  mul_nonneg (div_nonneg zero_le_two (Nat.cast_nonneg d)) (torusWeight_nonneg d x)

theorem normTorusWeight_le_two (d : ℕ) (x : EuclideanSpace ℝ (Fin d)) :
    normTorusWeight d x ≤ 2 := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simp [normTorusWeight_apply]
  · have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
    rw [normTorusWeight_apply, div_mul_eq_mul_div, div_le_iff₀ hd_pos]
    have hle := torusWeight_le_dim d x
    linarith

theorem isPeriodicTorus_normTorusWeight (d : ℕ) :
    IsPeriodicTorus d (normTorusWeight d) := by
  intro x j
  rw [normTorusWeight_apply, normTorusWeight_apply, isPeriodicTorus_torusWeight d x j]

theorem contDiff_normTorusWeight (d : ℕ) (k : ℕ∞ω) :
    ContDiff ℝ k (normTorusWeight d) :=
  contDiff_const.mul (contDiff_torusWeight d k)

theorem isTorusSmooth_normTorusWeight (d : ℕ) (k : ℕ∞ω) :
    IsTorusSmooth d k (normTorusWeight d) :=
  ⟨contDiff_normTorusWeight d k, isPeriodicTorus_normTorusWeight d⟩

/-- The sharp weighted Hardy–Rellich constant $C_{d,k,\ell,\gamma}$ on the flat torus
$\mathbb{T}^d$, defined as the supremum of constants $C$ satisfying
$C \int_{\mathbb{T}^d} |D^\ell \varphi|^2 \omega^{\gamma - k + \ell}\,dx \le
\int_{\mathbb{T}^d} |D^k \varphi|^2 \omega^\gamma\,dx$ for all
$\varphi \in \dot{C}^k(\mathbb{T}^d)$. -/
@[expose] noncomputable def torusHardyRellichConst (d k l γ : ℕ) : ℝ :=
  sSup {C : ℝ | ∀ φ : EuclideanSpace ℝ (Fin d) → ℝ, IsZeroMeanTorusSmooth d k φ →
    C * ∫ x in torusCube d, torusHighGradNormSq l φ x * (torusWeight d x) ^ (γ + l - k) ≤
      ∫ x in torusCube d, torusHighGradNormSq k φ x * (torusWeight d x) ^ γ}

theorem torusHardyRellichConst_def (d k l γ : ℕ) :
    torusHardyRellichConst d k l γ =
      sSup {C : ℝ | ∀ φ : EuclideanSpace ℝ (Fin d) → ℝ, IsZeroMeanTorusSmooth d k φ →
        C * ∫ x in torusCube d, torusHighGradNormSq l φ x * (torusWeight d x) ^ (γ + l - k) ≤
          ∫ x in torusCube d, torusHighGradNormSq k φ x * (torusWeight d x) ^ γ} :=
  rfl

private theorem zero_mem_torusHardyRellichSet (d k l γ : ℕ) :
    (0 : ℝ) ∈ {C : ℝ | ∀ φ : EuclideanSpace ℝ (Fin d) → ℝ, IsZeroMeanTorusSmooth d k φ →
      C * ∫ x in torusCube d, torusHighGradNormSq l φ x * (torusWeight d x) ^ (γ + l - k) ≤
        ∫ x in torusCube d, torusHighGradNormSq k φ x * (torusWeight d x) ^ γ} := by
  intro φ _
  rw [zero_mul]
  refine MeasureTheory.integral_nonneg fun x ↦ ?_
  exact mul_nonneg (torusHighGradNormSq_nonneg k φ x) (pow_nonneg (torusWeight_nonneg d x) γ)

private theorem torusPartial_sin_coord {d : ℕ} (i₀ j : Fin d)
    (x : EuclideanSpace ℝ (Fin d)) :
    torusPartial j (fun y : EuclideanSpace ℝ (Fin d) ↦ Real.sin (y.ofLp i₀)) x =
      if j = i₀ then Real.cos (x.ofLp i₀) else 0 := by
  let L : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ := EuclideanSpace.proj i₀
  have hcomp : (fun y : EuclideanSpace ℝ (Fin d) ↦ Real.sin (y.ofLp i₀)) = Real.sin ∘ L := rfl
  have hfderiv : fderiv ℝ (Real.sin ∘ L) x = (Real.cos (L x)) • L :=
    ((Real.hasDerivAt_sin (L x)).comp_hasFDerivAt x L.hasFDerivAt).fderiv
  rw [torusPartial_apply, hcomp, hfderiv, smul_apply, smul_eq_mul]
  by_cases hji : j = i₀
  · subst hji
    simp [L, EuclideanSpace.proj]
  · simp [L, EuclideanSpace.proj, hji]

private theorem torusPartial_cos_coord {d : ℕ} (i₀ j : Fin d)
    (x : EuclideanSpace ℝ (Fin d)) :
    torusPartial j (fun y : EuclideanSpace ℝ (Fin d) ↦ Real.cos (y.ofLp i₀)) x =
      if j = i₀ then -Real.sin (x.ofLp i₀) else 0 := by
  let L : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ := EuclideanSpace.proj i₀
  have hcomp : (fun y : EuclideanSpace ℝ (Fin d) ↦ Real.cos (y.ofLp i₀)) = Real.cos ∘ L := rfl
  have hfderiv : fderiv ℝ (Real.cos ∘ L) x = (-Real.sin (L x)) • L :=
    ((Real.hasDerivAt_cos (L x)).comp_hasFDerivAt x L.hasFDerivAt).fderiv
  rw [torusPartial_apply, hcomp, hfderiv, smul_apply, smul_eq_mul]
  by_cases hji : j = i₀
  · subst hji
    simp [L, EuclideanSpace.proj]
  · simp [L, EuclideanSpace.proj, hji]

private theorem torusPartial_const_mul {d : ℕ} (j : Fin d) (c : ℝ)
    (φ : EuclideanSpace ℝ (Fin d) → ℝ) (hφ : Differentiable ℝ φ)
    (x : EuclideanSpace ℝ (Fin d)) :
    torusPartial j (fun y ↦ c * φ y) x = c * torusPartial j φ x := by
  rw [torusPartial_apply, torusPartial_apply]
  have hf : fderiv ℝ (fun y ↦ c * φ y) x = c • fderiv ℝ φ x :=
    fderiv_const_mul (hφ x) c
  rw [hf, smul_apply, smul_eq_mul]

private theorem torusLaplacianIter_sin_coord {d : ℕ} (i₀ : Fin d) (r : ℕ) :
    torusLaplacianIter r (fun y : EuclideanSpace ℝ (Fin d) ↦ Real.sin (y.ofLp i₀)) =
      fun x ↦ (-1 : ℝ) ^ r * Real.sin (x.ofLp i₀) := by
  let L : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ := EuclideanSpace.proj i₀
  have hsin_diff : Differentiable ℝ (fun y : EuclideanSpace ℝ (Fin d) ↦ Real.sin (y.ofLp i₀)) :=
    Real.differentiable_sin.comp L.differentiable
  have hcos_diff : Differentiable ℝ (fun y : EuclideanSpace ℝ (Fin d) ↦ Real.cos (y.ofLp i₀)) :=
    Real.differentiable_cos.comp L.differentiable
  induction r with
  | zero =>
    ext x
    simp
  | succ r ih =>
    ext x
    rw [torusLaplacianIter_succ, ih, torusLaplacian_apply]
    have hstep1 : ∀ j : Fin d,
        torusPartial j (fun y : EuclideanSpace ℝ (Fin d) ↦ (-1 : ℝ) ^ r * Real.sin (y.ofLp i₀)) =
          fun y ↦ if j = i₀ then (-1 : ℝ) ^ r * Real.cos (y.ofLp i₀) else 0 := by
      intro j
      ext y
      rw [torusPartial_const_mul j _ _ hsin_diff y, torusPartial_sin_coord]
      split_ifs <;> ring
    simp only [hstep1]
    rw [Finset.sum_eq_single i₀]
    · simp only [↓reduceIte]
      rw [torusPartial_const_mul i₀ _ _ hcos_diff x, torusPartial_cos_coord]
      simp [pow_succ]
    · intro j _ hji
      simp [hji]
    · intro hi₀
      exact absurd (Finset.mem_univ i₀) hi₀

private theorem torusHighGradNormSq_sin_coord {d : ℕ} (i₀ : Fin d) (l : ℕ)
    (x : EuclideanSpace ℝ (Fin d)) :
    torusHighGradNormSq l (fun y : EuclideanSpace ℝ (Fin d) ↦ Real.sin (y.ofLp i₀)) x =
      if Even l then (Real.sin (x.ofLp i₀)) ^ 2 else (Real.cos (x.ofLp i₀)) ^ 2 := by
  let L : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ := EuclideanSpace.proj i₀
  rw [torusHighGradNormSq_apply]
  split_ifs with hl
  · rw [torusLaplacianIter_sin_coord]
    have hsq : ((-1 : ℝ) ^ (l / 2)) ^ 2 = 1 := by
      rw [← pow_mul, mul_comm, pow_mul, neg_one_sq, one_pow]
    calc
      ((-1 : ℝ) ^ (l / 2) * Real.sin (x.ofLp i₀)) ^ 2 =
          ((-1 : ℝ) ^ (l / 2)) ^ 2 * (Real.sin (x.ofLp i₀)) ^ 2 := by ring
      _ = (Real.sin (x.ofLp i₀)) ^ 2 := by rw [hsq, one_mul]
  · rw [torusLaplacianIter_sin_coord, torusGradSq_apply]
    have hsin_diff : Differentiable ℝ (fun y : EuclideanSpace ℝ (Fin d) ↦ Real.sin (y.ofLp i₀)) :=
      Real.differentiable_sin.comp L.differentiable
    rw [Finset.sum_eq_single i₀]
    · rw [torusPartial_const_mul i₀ _ _ hsin_diff x, torusPartial_sin_coord]
      simp only [↓reduceIte]
      have hsq : ((-1 : ℝ) ^ ((l - 1) / 2)) ^ 2 = 1 := by
        rw [← pow_mul, mul_comm, pow_mul, neg_one_sq, one_pow]
      calc
        ((-1 : ℝ) ^ ((l - 1) / 2) * Real.cos (x.ofLp i₀)) ^ 2 =
            ((-1 : ℝ) ^ ((l - 1) / 2)) ^ 2 * (Real.cos (x.ofLp i₀)) ^ 2 := by ring
        _ = (Real.cos (x.ofLp i₀)) ^ 2 := by rw [hsq, one_mul]
    · intro j _ hji
      rw [torusPartial_const_mul j _ _ hsin_diff x, torusPartial_sin_coord]
      simp [hji]
    · intro hi₀
      exact absurd (Finset.mem_univ i₀) hi₀

theorem bddAbove_torusHardyRellichSet (d k l γ : ℕ) (hd : 1 ≤ d) :
    BddAbove {C : ℝ | ∀ φ : EuclideanSpace ℝ (Fin d) → ℝ, IsZeroMeanTorusSmooth d k φ →
      C * ∫ x in torusCube d, torusHighGradNormSq l φ x * (torusWeight d x) ^ (γ + l - k) ≤
        ∫ x in torusCube d, torusHighGradNormSq k φ x * (torusWeight d x) ^ γ} := by
  let i₀ : Fin d := ⟨0, hd⟩
  let L : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ := EuclideanSpace.proj i₀
  let φ₁ : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ Real.sin (x.ofLp i₀)
  have hφ₁_smooth : ContDiff ℝ k φ₁ :=
    Real.contDiff_sin.comp L.contDiff
  have hφ₁_per : IsPeriodicTorus d φ₁ := by
    intro x j
    simp only [φ₁, WithLp.ofLp_add, WithLp.ofLp_smul,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    by_cases hji : i₀ = j
    · subst hji
      simp [Real.sin_add_two_pi]
    · simp [Pi.single_eq_of_ne hji]
  have hφ₁_mean : ∫ x in torusCube d, φ₁ x = 0 := by
    let negE := LinearIsometryEquiv.neg ℝ (E := EuclideanSpace ℝ (Fin d))
    have hmp : MeasureTheory.MeasurePreserving negE MeasureTheory.volume MeasureTheory.volume :=
      negE.measurePreserving
    have hemb : MeasurableEmbedding negE := negE.toHomeomorph.measurableEmbedding
    have hpre : negE ⁻¹' torusCube d = torusCube d := by
      ext x
      simp only [Set.mem_preimage, mem_torusCube_iff, negE, LinearIsometryEquiv.coe_neg,
        WithLp.ofLp_neg, Pi.neg_apply, Set.mem_Icc]
      constructor
      · intro hx j
        exact ⟨by linarith [(hx j).2], by linarith [(hx j).1]⟩
      · intro hx j
        exact ⟨by linarith [(hx j).2], by linarith [(hx j).1]⟩
    have hneg_int : ∫ x in torusCube d, φ₁ x = ∫ x in torusCube d, φ₁ (-x) := by
      have h1 := hmp.setIntegral_preimage_emb hemb φ₁ (torusCube d)
      rw [hpre] at h1
      exact h1.symm
    have hneg_val : (fun x ↦ φ₁ (-x)) = fun x ↦ -φ₁ x := by
      ext x
      simp [φ₁, Real.sin_neg]
    rw [hneg_val, MeasureTheory.integral_neg] at hneg_int
    linarith
  have hφ₁_zm : IsZeroMeanTorusSmooth d k φ₁ := ⟨⟨hφ₁_smooth, hφ₁_per⟩, hφ₁_mean⟩
  let g : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦
    torusHighGradNormSq l φ₁ x * (torusWeight d x) ^ (γ + l - k)
  have hg_cont : Continuous g := by
    have h1 : Continuous (torusHighGradNormSq l φ₁) := by
      have heq : torusHighGradNormSq l φ₁ =
          fun x ↦ if Even l then (Real.sin (x.ofLp i₀)) ^ 2 else (Real.cos (x.ofLp i₀)) ^ 2 := by
        ext x
        exact torusHighGradNormSq_sin_coord i₀ l x
      rw [heq]
      split_ifs
      · exact (Real.continuous_sin.comp L.continuous).pow 2
      · exact (Real.continuous_cos.comp L.continuous).pow 2
    exact h1.mul ((contDiff_torusWeight d 0).continuous.pow _)
  have hg_nonneg : ∀ x, 0 ≤ g x := fun x ↦
    mul_nonneg (torusHighGradNormSq_nonneg l φ₁ x) (pow_nonneg (torusWeight_nonneg d x) _)
  let x₀ : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 (fun _ : Fin d ↦ Real.pi / 4)
  have hx₀_pos : 0 < g x₀ := by
    have h1 : 0 < torusHighGradNormSq l φ₁ x₀ := by
      rw [torusHighGradNormSq_sin_coord]
      simp only [x₀]
      split_ifs
      · have hsin : 0 < Real.sin (Real.pi / 4) :=
          Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])
        exact sq_pos_of_pos hsin
      · have hcos : 0 < Real.cos (Real.pi / 4) :=
          Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
        exact sq_pos_of_pos hcos
    have h2 : 0 < torusWeight d x₀ := by
      refine lt_of_lt_of_le ?_ (Finset.single_le_sum
        (fun j _ ↦ sq_nonneg (Real.sin (x₀.ofLp j / 2))) (Finset.mem_univ i₀))
      have harg : x₀.ofLp i₀ / 2 = Real.pi / 8 := by
        simp [x₀]
        ring
      rw [harg]
      exact sq_pos_of_pos (Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos]))
    exact mul_pos h1 (pow_pos h2 _)
  let U : Set (EuclideanSpace ℝ (Fin d)) :=
    {x | ∀ j : Fin d, x.ofLp j ∈ Set.Ioo (-Real.pi) Real.pi} ∩ Function.support g
  have hU_open : IsOpen U := by
    refine IsOpen.inter ?_ (isOpen_ne_fun hg_cont continuous_const)
    have heq : {x : EuclideanSpace ℝ (Fin d) | ∀ j : Fin d, x.ofLp j ∈ Set.Ioo (-Real.pi) Real.pi} =
        ⋂ j : Fin d, (fun x : EuclideanSpace ℝ (Fin d) ↦ x.ofLp j) ⁻¹'
          Set.Ioo (-Real.pi) Real.pi := by
      ext x
      simp
    rw [heq]
    exact isOpen_iInter_of_finite fun j ↦ isOpen_Ioo.preimage (EuclideanSpace.proj j).continuous
  have hx₀_U : x₀ ∈ U := by
    refine ⟨fun j ↦ ?_, Function.mem_support.mpr (ne_of_gt hx₀_pos)⟩
    simp only [x₀, Set.mem_Ioo]
    exact ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have hU_sub : U ⊆ Function.support g ∩ torusCube d := by
    intro x ⟨hx_open, hx_supp⟩
    exact ⟨hx_supp, fun j ↦ Set.Ioo_subset_Icc_self (hx_open j)⟩
  have hdenom_pos : 0 < ∫ x in torusCube d, g x := by
    rw [MeasureTheory.setIntegral_pos_iff_support_of_nonneg_ae
      (Filter.Eventually.of_forall hg_nonneg)
      (hg_cont.continuousOn.integrableOn_compact (isCompact_torusCube d))]
    exact lt_of_lt_of_le (hU_open.measure_pos MeasureTheory.volume ⟨x₀, hx₀_U⟩)
      (MeasureTheory.measure_mono hU_sub)
  refine ⟨(∫ x in torusCube d, torusHighGradNormSq k φ₁ x * (torusWeight d x) ^ γ) /
      ∫ x in torusCube d, g x, fun C hC ↦ ?_⟩
  rw [le_div_iff₀ hdenom_pos]
  exact hC φ₁ hφ₁_zm

theorem torusHardyRellichConst_nonneg (d k l γ : ℕ) :
    0 ≤ torusHardyRellichConst d k l γ := by
  by_cases hd : 1 ≤ d
  · exact le_csSup (bddAbove_torusHardyRellichSet d k l γ hd)
      (zero_mem_torusHardyRellichSet d k l γ)
  · have hd0 : d = 0 := Nat.eq_zero_of_not_pos hd
    subst hd0
    have hvol0 : MeasureTheory.volume (Set.univ : Set (EuclideanSpace ℝ (Fin 0))) = 1 := by
      rw [← (PiLp.volume_preserving_toLp (Fin 0)).measure_preimage
        MeasurableSet.univ.nullMeasurableSet, Set.preimage_univ,
        MeasureTheory.volume_pi, MeasureTheory.Measure.pi_univ]; simp
    have huniv : {C : ℝ | ∀ φ : EuclideanSpace ℝ (Fin 0) → ℝ, IsZeroMeanTorusSmooth 0 k φ →
        C * ∫ x in torusCube 0, torusHighGradNormSq l φ x * (torusWeight 0 x) ^ (γ + l - k) ≤
          ∫ x in torusCube 0, torusHighGradNormSq k φ x * (torusWeight 0 x) ^ γ} = Set.univ := by
      ext C
      simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      intro φ hφ
      have hφ0 : φ = 0 := by
        ext x
        have hcube : torusCube 0 = Set.univ := by
          ext y
          simp
        have hmean := hφ.2
        rw [hcube, MeasureTheory.setIntegral_univ, MeasureTheory.integral_unique] at hmean
        simp only [MeasureTheory.Measure.real, hvol0, ENNReal.toReal_one, one_smul] at hmean
        exact (congr_arg φ (Subsingleton.elim x _)).trans hmean
      simp [hφ0]
    rw [torusHardyRellichConst_def, huniv, Real.sSup_univ]

theorem torusHardyRellichConst_spec (d k l γ : ℕ) (φ : EuclideanSpace ℝ (Fin d) → ℝ)
    (hφ : IsZeroMeanTorusSmooth d k φ) :
    torusHardyRellichConst d k l γ *
        ∫ x in torusCube d, torusHighGradNormSq l φ x * (torusWeight d x) ^ (γ + l - k) ≤
      ∫ x in torusCube d, torusHighGradNormSq k φ x * (torusWeight d x) ^ γ := by
  by_cases hd : 1 ≤ d
  · set denom := ∫ x in torusCube d,
      torusHighGradNormSq l φ x * (torusWeight d x) ^ (γ + l - k)
    have hdenom_nonneg : 0 ≤ denom :=
      MeasureTheory.integral_nonneg fun x ↦
        mul_nonneg (torusHighGradNormSq_nonneg l φ x) (pow_nonneg (torusWeight_nonneg d x) _)
    rcases eq_or_lt_of_le hdenom_nonneg with h0 | hpos
    · rw [← h0, mul_zero]
      exact MeasureTheory.integral_nonneg fun x ↦
        mul_nonneg (torusHighGradNormSq_nonneg k φ x) (pow_nonneg (torusWeight_nonneg d x) _)
    · rw [← le_div_iff₀ hpos]
      refine csSup_le ⟨0, zero_mem_torusHardyRellichSet d k l γ⟩ fun C hC ↦ ?_
      rw [le_div_iff₀ hpos]
      exact hC φ hφ
  · have hd0 : d = 0 := Nat.eq_zero_of_not_pos hd
    subst hd0
    have hvol0 : MeasureTheory.volume (Set.univ : Set (EuclideanSpace ℝ (Fin 0))) = 1 := by
      rw [← (PiLp.volume_preserving_toLp (Fin 0)).measure_preimage
        MeasurableSet.univ.nullMeasurableSet, Set.preimage_univ,
        MeasureTheory.volume_pi, MeasureTheory.Measure.pi_univ]; simp
    have hφ0 : φ = 0 := by
      ext x
      have hcube : torusCube 0 = Set.univ := by
        ext y
        simp
      have hmean := hφ.2
      rw [hcube, MeasureTheory.setIntegral_univ, MeasureTheory.integral_unique] at hmean
      simp only [MeasureTheory.Measure.real, hvol0, ENNReal.toReal_one, one_smul] at hmean
      exact (congr_arg φ (Subsingleton.elim x _)).trans hmean
    simp [hφ0]

end Torus

end Papers.arxiv_2607_23057
