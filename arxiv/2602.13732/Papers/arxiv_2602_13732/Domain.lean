module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chika Hayashida, Joe Kamimoto, "Unbounded
   Reinhardt domains with finite-dimensional Bergman spaces in $\C^n$", arXiv:2602.13732,
   https://arxiv.org/abs/2602.13732, DOI: https://doi.org/10.1007/s12220-025-02297-6. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SeveralComplexVariables.Reinhardt
public import PaperLib.Analysis.SeveralComplexVariablesDbar.PseudoconvexDomain
public import PaperLib.Geometry.BoundedSymmetricDomain.BergmanKernel

import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Unbounded Reinhardt Domains, Smooth-Boundary Approximations, and Non-Pseudoconvexity

This module formalizes under standard Lean axioms the geometric foundations for the unbounded
Reinhardt domains $D(a) \subset \mathbb{C}^n$ introduced by Hayashida and Kamimoto, together with
the fattened comparison domain $\tilde{D}(a)$, an explicit $C^\infty$-smooth-boundary Reinhardt
domain $\Omega(a)$ strictly sandwiched between $D(a)$ and $\tilde{D}(a)$, and a direct
plurisubharmonic Kontinuitätssatz proof that $D(a)$ fails to be plurisubharmonically convex,
pseudoconvex, holomorphically convex, or a domain of holomorphy whenever $n \ge 2$ and $a > 0$.

## Main declarations

* `Papers.arxiv_2602_13732.complexVolume`,
  `Papers.arxiv_2602_13732.measurePreserving_toLp`,
  `Papers.arxiv_2602_13732.measurePreserving_ofLp`: Lebesgue additive Haar measure on
  `EuclideanSpace ℂ (Fin n)` and measure-preserving equivalences with `Fin n → ℂ`.
* `Papers.arxiv_2602_13732.reinhardtDomain`,
  `Papers.arxiv_2602_13732.fattenedReinhardtDomain`,
  `Papers.arxiv_2602_13732.smoothDefiningFunction`,
  `Papers.arxiv_2602_13732.smoothReinhardtDomain`: the domains $D(a)$, $\tilde{D}(a)$, and
  $\Omega(a) = \{\rho_a < 0\}$ in `EuclideanSpace ℂ (Fin n)`, with membership characterizations for
  general $n$ and $n = m + 1$.
* `Papers.arxiv_2602_13732.diagVec`, `Papers.arxiv_2602_13732.isOpen_reinhardtDomain`,
  `Papers.arxiv_2602_13732.not_isBounded_reinhardtDomain`,
  `Papers.arxiv_2602_13732.isPathConnected_reinhardtDomain`,
  `Papers.arxiv_2602_13732.isConnected_reinhardtDomain`,
  `Papers.arxiv_2602_13732.balanced_reinhardtDomain`,
  `Papers.arxiv_2602_13732.isReinhardt_preimage_reinhardtDomain`,
  `Papers.arxiv_2602_13732.not_isCompleteReinhardt_preimage_reinhardtDomain`: topological,
  metric, balanced, and Reinhardt properties of $D(a)$, $\tilde{D}(a)$, and $\Omega(a)$.
* `Papers.arxiv_2602_13732.reinhardtDomain_ssubset_smoothReinhardtDomain`,
  `Papers.arxiv_2602_13732.smoothReinhardtDomain_ssubset_fattenedReinhardtDomain`,
  `Papers.arxiv_2602_13732.disjoint_frontier_reinhardtDomain_fattenedReinhardtDomain`,
  `Papers.arxiv_2602_13732.contDiff_smoothDefiningFunction`,
  `Papers.arxiv_2602_13732.fderiv_smoothDefiningFunction_ne_zero`,
  `Papers.arxiv_2602_13732.frontier_smoothReinhardtDomain_eq`: strict inclusions, disjoint
  frontiers, smoothness, and nonvanishing boundary gradient for $\Omega(a)$.
* `Papers.arxiv_2602_13732.not_isPshConvex_reinhardtDomain`,
  `Papers.arxiv_2602_13732.not_isPseudoconvex_reinhardtDomain`,
  `Papers.arxiv_2602_13732.not_isHolomorphicallyConvex_reinhardtDomain`,
  `Papers.arxiv_2602_13732.not_isDomainOfHolomorphy_reinhardtDomain`: failure of
  plurisubharmonic convexity, pseudoconvexity, holomorphic convexity, and domain-of-holomorphy
  status for $D(a)$ when $n \ge 2$ and $a > 0$.

## Source correspondence

In `hsc251010.tex` (`arXiv:2602.13732`):

* Section 1, `\label{eqn:1.1}`: `reinhardtDomain`, `zero_mem_reinhardtDomain`,
  `isOpen_reinhardtDomain`, `not_isBounded_reinhardtDomain`, `isPathConnected_reinhardtDomain`,
  `isConnected_reinhardtDomain`, `balanced_reinhardtDomain`,
  `isReinhardt_preimage_reinhardtDomain`, `not_isCompleteReinhardt_preimage_reinhardtDomain`.
* Section 2, Remark (i) (lines 479--505): `fattenedReinhardtDomain`, `smoothDefiningFunction`,
  `smoothReinhardtDomain`, `reinhardtDomain_ssubset_smoothReinhardtDomain`,
  `smoothReinhardtDomain_ssubset_fattenedReinhardtDomain`,
  `disjoint_frontier_reinhardtDomain_fattenedReinhardtDomain`, `contDiff_smoothDefiningFunction`,
  `fderiv_smoothDefiningFunction_ne_zero`,
  `fderiv_smoothDefiningFunction_ne_zero_of_mem_frontier`, `frontier_smoothReinhardtDomain_eq`.
* Section 2, Remark (ii) (lines 506--526): `not_isPshConvex_reinhardtDomain`,
  `not_isPseudoconvex_reinhardtDomain`, `not_isHolomorphicallyConvex_reinhardtDomain`,
  `not_isDomainOfHolomorphy_reinhardtDomain`.

## Formalization Notes

* In Section 1 (`hsc251010.tex`, line 184), the prose refers to $D(a)$ as an "unbounded complete
  Reinhardt domain". Under the standard several-complex-variables definition of a complete
  Reinhardt domain (closure under coordinatewise modulus contraction $|w_i| \le |z_i|$,
  `Complex.IsCompleteReinhardt`), $D(a)$ is not complete when $n \ge 2$ and $a > 0$: the diagonal
  point $(1, \dots, 1)$ lies in $D(a)$, whereas $(0, 1, \dots, 1)$ satisfies $|w_i| \le |z_i|$ for
  every $i$ yet violates $||w_1|^2 - |w_n|^2| = 1 < 2^{-a}$
  (`not_isCompleteReinhardt_preimage_reinhardtDomain`). Instead, $D(a)$ is a connected Reinhardt
  domain containing $0$ that is balanced (`balanced_reinhardtDomain`) for $a \ge 0$, which suffices
  for all subsequent arguments and numbered theorems in the paper.
-/

@[expose] public section

open Bornology Filter Function MeasureTheory Metric Set
open scoped ContDiff ENNReal Topology

namespace Papers.arxiv_2602_13732

/-! ### Lebesgue Measure on `EuclideanSpace ℂ (Fin n)` -/

/-- Lebesgue additive Haar measure on `EuclideanSpace ℂ (Fin n)` defined as the `PiLp 2` product of
one-dimensional complex Lebesgue measure `volume : Measure ℂ`. -/
noncomputable abbrev complexVolume (n : ℕ) : Measure (EuclideanSpace ℂ (Fin n)) :=
  Complex.piLpMeasure (fun _ : Fin n ↦ (volume : Measure ℂ))

/-- The canonical measurable equivalence `MeasurableEquiv.toLp 2 (Fin n → ℂ)` is measure-preserving
from product Lebesgue measure `volume` to `complexVolume n`. -/
theorem measurePreserving_toLp (n : ℕ) :
    MeasurePreserving (MeasurableEquiv.toLp 2 (Fin n → ℂ))
      (volume : Measure (Fin n → ℂ)) (complexVolume n) :=
  ⟨WithLp.measurable_toLp 2 (Fin n → ℂ), (Complex.piLpMeasure_def _).symm⟩

/-- The inverse measurable equivalence `(MeasurableEquiv.toLp 2 (Fin n → ℂ)).symm` is
measure-preserving from `complexVolume n` to `volume : Measure (Fin n → ℂ)`. -/
theorem measurePreserving_ofLp (n : ℕ) :
    MeasurePreserving (MeasurableEquiv.toLp 2 (Fin n → ℂ)).symm
      (complexVolume n) (volume : Measure (Fin n → ℂ)) :=
  (measurePreserving_toLp n).symm

/-! ### Definitions of $D(a)$, $\tilde{D}(a)$, and Smooth-Boundary $\Omega(a)$ -/

/-- The Hayashida--Kamimoto unbounded Reinhardt domain
$D(a) = \{z \in \mathbb{C}^n : ||z_k|^2 - |z_n|^2| < (|z_n|^2 + 1)^{-a}\text{ for }k < n\}$ in
`EuclideanSpace ℂ (Fin n)`. -/
def reinhardtDomain (n : ℕ) (a : ℝ) : Set (EuclideanSpace ℂ (Fin n)) :=
  {z | ∀ (k j : Fin n), k.val + 1 < n → j.val + 1 = n →
    |‖z k‖ ^ 2 - ‖z j‖ ^ 2| < 1 / (‖z j‖ ^ 2 + 1) ^ a}

/-- Explicit unfolding of `reinhardtDomain`. -/
theorem reinhardtDomain_def (n : ℕ) (a : ℝ) :
    reinhardtDomain n a =
      {z | ∀ (k j : Fin n), k.val + 1 < n → j.val + 1 = n →
        |‖z k‖ ^ 2 - ‖z j‖ ^ 2| < 1 / (‖z j‖ ^ 2 + 1) ^ a} :=
  rfl

@[simp, grind =]
theorem mem_reinhardtDomain_iff {n : ℕ} {a : ℝ} {z : EuclideanSpace ℂ (Fin n)} :
    z ∈ reinhardtDomain n a ↔
      ∀ (k j : Fin n), k.val + 1 < n → j.val + 1 = n →
        |‖z k‖ ^ 2 - ‖z j‖ ^ 2| < 1 / (‖z j‖ ^ 2 + 1) ^ a :=
  Iff.rfl

/-- Membership in `reinhardtDomain n a` when `0 < n`, expressed against the final coordinate
`⟨n - 1, _⟩ : Fin n`. -/
theorem mem_reinhardtDomain_iff_of_pos {n : ℕ} (hn : 0 < n) {a : ℝ}
    {z : EuclideanSpace ℂ (Fin n)} :
    z ∈ reinhardtDomain n a ↔
      ∀ k : Fin n, k.val + 1 < n →
        |‖z k‖ ^ 2 - ‖z ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩‖ ^ 2| <
          1 / (‖z ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩‖ ^ 2 + 1) ^ a := by
  rw [mem_reinhardtDomain_iff]
  constructor
  · exact fun hz k hk ↦ hz k ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ hk (by dsimp; omega)
  · intro hz k j hk hj
    have hj_eq : j = ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ := Fin.ext (by dsimp; omega)
    subst hj_eq
    exact hz k hk

/-- Membership in `reinhardtDomain (m + 1) a` expressed via `Fin.castSucc` and `Fin.last m`. -/
theorem mem_reinhardtDomain_succ_iff {m : ℕ} {a : ℝ} {z : EuclideanSpace ℂ (Fin (m + 1))} :
    z ∈ reinhardtDomain (m + 1) a ↔
      ∀ k : Fin m,
        |‖z k.castSucc‖ ^ 2 - ‖z (Fin.last m)‖ ^ 2| <
          1 / (‖z (Fin.last m)‖ ^ 2 + 1) ^ a := by
  rw [mem_reinhardtDomain_iff]
  constructor
  · exact fun hz k ↦ hz k.castSucc (Fin.last m)
      (by rw [Fin.val_castSucc]; exact Nat.add_lt_add_right k.isLt 1)
      (by simp [Fin.last])
  · intro hz k j hk hj
    have hj_eq : j = Fin.last m := Fin.ext (by simp [Fin.last]; omega)
    subst hj_eq
    exact hz ⟨k.val, by omega⟩

/-- The fattened Reinhardt comparison domain
$\tilde{D}(a) = \{z \in \mathbb{C}^n : ||z_k|^2 - |z_n|^2| < 2 (|z_n|^2 + 1)^{-a}$
$\text{ for } k < n\}$ in `EuclideanSpace ℂ (Fin n)`. -/
def fattenedReinhardtDomain (n : ℕ) (a : ℝ) : Set (EuclideanSpace ℂ (Fin n)) :=
  {z | ∀ (k j : Fin n), k.val + 1 < n → j.val + 1 = n →
    |‖z k‖ ^ 2 - ‖z j‖ ^ 2| < 2 / (‖z j‖ ^ 2 + 1) ^ a}

/-- Explicit unfolding of `fattenedReinhardtDomain`. -/
theorem fattenedReinhardtDomain_def (n : ℕ) (a : ℝ) :
    fattenedReinhardtDomain n a =
      {z | ∀ (k j : Fin n), k.val + 1 < n → j.val + 1 = n →
        |‖z k‖ ^ 2 - ‖z j‖ ^ 2| < 2 / (‖z j‖ ^ 2 + 1) ^ a} :=
  rfl

@[simp, grind =]
theorem mem_fattenedReinhardtDomain_iff {n : ℕ} {a : ℝ} {z : EuclideanSpace ℂ (Fin n)} :
    z ∈ fattenedReinhardtDomain n a ↔
      ∀ (k j : Fin n), k.val + 1 < n → j.val + 1 = n →
        |‖z k‖ ^ 2 - ‖z j‖ ^ 2| < 2 / (‖z j‖ ^ 2 + 1) ^ a :=
  Iff.rfl

/-- Membership in `fattenedReinhardtDomain (m + 1) a` expressed via `Fin.castSucc` and
`Fin.last m`. -/
theorem mem_fattenedReinhardtDomain_succ_iff {m : ℕ} {a : ℝ}
    {z : EuclideanSpace ℂ (Fin (m + 1))} :
    z ∈ fattenedReinhardtDomain (m + 1) a ↔
      ∀ k : Fin m,
        |‖z k.castSucc‖ ^ 2 - ‖z (Fin.last m)‖ ^ 2| <
          2 / (‖z (Fin.last m)‖ ^ 2 + 1) ^ a := by
  rw [mem_fattenedReinhardtDomain_iff]
  constructor
  · exact fun hz k ↦ hz k.castSucc (Fin.last m)
      (by rw [Fin.val_castSucc]; exact Nat.add_lt_add_right k.isLt 1)
      (by simp [Fin.last])
  · intro hz k j hk hj
    have hj_eq : j = Fin.last m := Fin.ext (by simp [Fin.last]; omega)
    subst hj_eq
    exact hz ⟨k.val, by omega⟩

/-- Smooth Reinhardt defining function
$\rho_a(z) = \sum_{k < n} ((|z_n|^2 + 1)^a (|z_k|^2 - |z_n|^2))^{2n} - (3/2)^{2n}$ on
`EuclideanSpace ℂ (Fin n)`. -/
noncomputable def smoothDefiningFunction (n : ℕ) (a : ℝ)
    (z : EuclideanSpace ℂ (Fin n)) : ℝ :=
  (∑ k ∈ Finset.univ.filter (fun k : Fin n ↦ k.val + 1 < n),
    ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j.val + 1 = n),
      ((‖z j‖ ^ 2 + 1) ^ a * (‖z k‖ ^ 2 - ‖z j‖ ^ 2)) ^ (2 * n)) -
    (3 / 2 : ℝ) ^ (2 * n)

/-- Explicit unfolding of `smoothDefiningFunction`. -/
theorem smoothDefiningFunction_def (n : ℕ) (a : ℝ) (z : EuclideanSpace ℂ (Fin n)) :
    smoothDefiningFunction n a z =
      (∑ k ∈ Finset.univ.filter (fun k : Fin n ↦ k.val + 1 < n),
        ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j.val + 1 = n),
          ((‖z j‖ ^ 2 + 1) ^ a * (‖z k‖ ^ 2 - ‖z j‖ ^ 2)) ^ (2 * n)) -
        (3 / 2 : ℝ) ^ (2 * n) :=
  rfl

/-- Evaluation of `smoothDefiningFunction (m + 1) a z` via `Fin.castSucc` and `Fin.last m`. -/
theorem smoothDefiningFunction_succ_apply (m : ℕ) (a : ℝ)
    (z : EuclideanSpace ℂ (Fin (m + 1))) :
    smoothDefiningFunction (m + 1) a z =
      (∑ k : Fin m,
        ((‖z (Fin.last m)‖ ^ 2 + 1) ^ a *
          (‖z k.castSucc‖ ^ 2 - ‖z (Fin.last m)‖ ^ 2)) ^ (2 * (m + 1))) -
        (3 / 2 : ℝ) ^ (2 * (m + 1)) := by
  rw [smoothDefiningFunction_def]
  have hlast : Finset.univ.filter (fun j : Fin (m + 1) ↦ j.val + 1 = m + 1) = {Fin.last m} := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Fin.ext_iff,
      Fin.val_last]
    omega
  have hinit : Finset.univ.filter (fun k : Fin (m + 1) ↦ k.val + 1 < m + 1) =
      Finset.univ.image Fin.castSucc := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · intro hk
      exact ⟨⟨k.val, by omega⟩, rfl⟩
    · rintro ⟨i, rfl⟩
      rw [Fin.val_castSucc]
      exact Nat.add_lt_add_right i.isLt 1
  rw [hlast, hinit, Finset.sum_image (fun _ _ _ _ h ↦ Fin.castSucc_injective m h)]
  simp

/-- The explicit smooth-boundary Reinhardt domain
$\Omega(a) = \{z \in \mathbb{C}^n : \rho_a(z) < 0\}$ in `EuclideanSpace ℂ (Fin n)`. -/
def smoothReinhardtDomain (n : ℕ) (a : ℝ) : Set (EuclideanSpace ℂ (Fin n)) :=
  {z | smoothDefiningFunction n a z < 0}

/-- Explicit unfolding of `smoothReinhardtDomain`. -/
theorem smoothReinhardtDomain_def (n : ℕ) (a : ℝ) :
    smoothReinhardtDomain n a = {z | smoothDefiningFunction n a z < 0} :=
  rfl

@[simp, grind =]
theorem mem_smoothReinhardtDomain_iff {n : ℕ} {a : ℝ} {z : EuclideanSpace ℂ (Fin n)} :
    z ∈ smoothReinhardtDomain n a ↔ smoothDefiningFunction n a z < 0 :=
  Iff.rfl

/-! ### Smoothness of `smoothDefiningFunction` -/

private lemma contDiff_coord_norm_sq {n : ℕ} (i : Fin n) :
    ContDiff ℝ ∞ (fun z : EuclideanSpace ℂ (Fin n) ↦ ‖z i‖ ^ 2) := by
  let proj : EuclideanSpace ℂ (Fin n) →L[ℝ] ℂ :=
    (EuclideanSpace.proj i).restrictScalars ℝ
  have hre : ContDiff ℝ ∞ (fun z : EuclideanSpace ℂ (Fin n) ↦ (z i).re) :=
    (Complex.reCLM.comp proj).contDiff
  have him : ContDiff ℝ ∞ (fun z : EuclideanSpace ℂ (Fin n) ↦ (z i).im) :=
    (Complex.imCLM.comp proj).contDiff
  have heq : (fun z : EuclideanSpace ℂ (Fin n) ↦ ‖z i‖ ^ 2) =
      fun z ↦ (z i).re ^ 2 + (z i).im ^ 2 := by
    ext z
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    ring
  rw [heq]
  exact (hre.pow 2).add (him.pow 2)

/-- `smoothDefiningFunction n a` is $C^\infty$-smooth over `ℝ` on `EuclideanSpace ℂ (Fin n)`. -/
theorem contDiff_smoothDefiningFunction (n : ℕ) (a : ℝ) :
    ContDiff ℝ ∞ (smoothDefiningFunction n a) := by
  unfold smoothDefiningFunction
  refine (ContDiff.sum fun k _ ↦ ContDiff.sum fun j _ ↦ ?_).sub contDiff_const
  have hrpow : ContDiff ℝ ∞ (fun z : EuclideanSpace ℂ (Fin n) ↦ (‖z j‖ ^ 2 + 1) ^ a) :=
    ((contDiff_coord_norm_sq j).add contDiff_const).rpow_const_of_ne fun z ↦ by positivity
  have hsub : ContDiff ℝ ∞ (fun z : EuclideanSpace ℂ (Fin n) ↦ ‖z k‖ ^ 2 - ‖z j‖ ^ 2) :=
    (contDiff_coord_norm_sq k).sub (contDiff_coord_norm_sq j)
  exact (hrpow.mul hsub).pow (2 * n)

/-! ### Topological, Metric, Balanced, and Reinhardt Properties -/

/-- Constant diagonal vector $(w, \dots, w)$ in `EuclideanSpace ℂ (Fin n)`. -/
def diagVec (n : ℕ) (w : ℂ) : EuclideanSpace ℂ (Fin n) :=
  WithLp.toLp 2 (fun _ : Fin n ↦ w)

/-- Explicit unfolding of `diagVec`. -/
theorem diagVec_def (n : ℕ) (w : ℂ) :
    diagVec n w = WithLp.toLp 2 (fun _ : Fin n ↦ w) :=
  rfl

@[simp, grind =]
theorem diagVec_apply (n : ℕ) (w : ℂ) (i : Fin n) : diagVec n w i = w :=
  rfl

@[simp]
theorem diagVec_zero (n : ℕ) : diagVec n 0 = 0 := by
  ext i
  simp

/-- Every diagonal vector `diagVec n w` belongs to `reinhardtDomain n a`. -/
theorem diagVec_mem_reinhardtDomain (n : ℕ) (a : ℝ) (w : ℂ) :
    diagVec n w ∈ reinhardtDomain n a := by
  rw [mem_reinhardtDomain_iff]
  intro k j _ _
  simp only [diagVec_apply, sub_self, abs_zero]
  positivity

/-- Every diagonal vector `diagVec n w` belongs to `fattenedReinhardtDomain n a`. -/
theorem diagVec_mem_fattenedReinhardtDomain (n : ℕ) (a : ℝ) (w : ℂ) :
    diagVec n w ∈ fattenedReinhardtDomain n a := by
  rw [mem_fattenedReinhardtDomain_iff]
  intro k j _ _
  simp only [diagVec_apply, sub_self, abs_zero]
  positivity

/-- Every diagonal vector `diagVec n w` belongs to `smoothReinhardtDomain n a`. -/
theorem diagVec_mem_smoothReinhardtDomain (n : ℕ) (a : ℝ) (w : ℂ) :
    diagVec n w ∈ smoothReinhardtDomain n a := by
  rw [mem_smoothReinhardtDomain_iff]
  cases n with
  | zero =>
      simp [smoothDefiningFunction_def]
  | succ m =>
      rw [smoothDefiningFunction_succ_apply]
      have hzero : (0 : ℝ) ^ (2 * (m + 1)) = 0 := zero_pow (by positivity)
      simp only [diagVec_apply, sub_self, mul_zero, hzero, Finset.sum_const_zero, zero_sub,
        Left.neg_neg_iff]
      positivity

/-- The origin `0` belongs to `reinhardtDomain n a`. -/
theorem zero_mem_reinhardtDomain (n : ℕ) (a : ℝ) :
    (0 : EuclideanSpace ℂ (Fin n)) ∈ reinhardtDomain n a :=
  diagVec_zero n ▸ diagVec_mem_reinhardtDomain n a 0

/-- The origin `0` belongs to `fattenedReinhardtDomain n a`. -/
theorem zero_mem_fattenedReinhardtDomain (n : ℕ) (a : ℝ) :
    (0 : EuclideanSpace ℂ (Fin n)) ∈ fattenedReinhardtDomain n a :=
  diagVec_zero n ▸ diagVec_mem_fattenedReinhardtDomain n a 0

/-- The origin `0` belongs to `smoothReinhardtDomain n a`. -/
theorem zero_mem_smoothReinhardtDomain (n : ℕ) (a : ℝ) :
    (0 : EuclideanSpace ℂ (Fin n)) ∈ smoothReinhardtDomain n a :=
  diagVec_zero n ▸ diagVec_mem_smoothReinhardtDomain n a 0

private lemma isOpen_widthReinhardt (n : ℕ) (a c : ℝ) :
    IsOpen {z : EuclideanSpace ℂ (Fin n) |
      ∀ (k j : Fin n), k.val + 1 < n → j.val + 1 = n →
        |‖z k‖ ^ 2 - ‖z j‖ ^ 2| < c / (‖z j‖ ^ 2 + 1) ^ a} := by
  have heq : {z : EuclideanSpace ℂ (Fin n) |
      ∀ (k j : Fin n), k.val + 1 < n → j.val + 1 = n →
        |‖z k‖ ^ 2 - ‖z j‖ ^ 2| < c / (‖z j‖ ^ 2 + 1) ^ a} =
      ⋂ (k : Fin n) (j : Fin n),
        {z | k.val + 1 < n ∧ j.val + 1 = n →
          |‖z k‖ ^ 2 - ‖z j‖ ^ 2| < c / (‖z j‖ ^ 2 + 1) ^ a} := by
    ext z
    simp [and_imp]
  rw [heq]
  refine isOpen_iInter_of_finite fun k ↦ isOpen_iInter_of_finite fun j ↦ ?_
  by_cases hkj : k.val + 1 < n ∧ j.val + 1 = n
  · have hset : {z : EuclideanSpace ℂ (Fin n) |
        k.val + 1 < n ∧ j.val + 1 = n →
          |‖z k‖ ^ 2 - ‖z j‖ ^ 2| < c / (‖z j‖ ^ 2 + 1) ^ a} =
        {z | |‖z k‖ ^ 2 - ‖z j‖ ^ 2| < c / (‖z j‖ ^ 2 + 1) ^ a} := by
      ext z
      simp [hkj]
    rw [hset]
    have hck : Continuous (fun z : EuclideanSpace ℂ (Fin n) ↦ ‖z k‖ ^ 2) :=
      (contDiff_coord_norm_sq k).continuous
    have hcj : Continuous (fun z : EuclideanSpace ℂ (Fin n) ↦ ‖z j‖ ^ 2) :=
      (contDiff_coord_norm_sq j).continuous
    have hbase : Continuous (fun z : EuclideanSpace ℂ (Fin n) ↦ ‖z j‖ ^ 2 + 1) :=
      hcj.add continuous_const
    have hrhs : Continuous (fun z : EuclideanSpace ℂ (Fin n) ↦ c / (‖z j‖ ^ 2 + 1) ^ a) :=
      continuous_const.div
        (hbase.rpow_const fun z ↦ Or.inl (by positivity))
        (fun z ↦ (Real.rpow_pos_of_pos (by positivity) a).ne')
    exact isOpen_lt (continuous_abs.comp (hck.sub hcj)) hrhs
  · simp [hkj]

/-- `reinhardtDomain n a` is open in `EuclideanSpace ℂ (Fin n)`. -/
theorem isOpen_reinhardtDomain (n : ℕ) (a : ℝ) : IsOpen (reinhardtDomain n a) :=
  isOpen_widthReinhardt n a 1

/-- `fattenedReinhardtDomain n a` is open in `EuclideanSpace ℂ (Fin n)`. -/
theorem isOpen_fattenedReinhardtDomain (n : ℕ) (a : ℝ) :
    IsOpen (fattenedReinhardtDomain n a) :=
  isOpen_widthReinhardt n a 2

/-- `smoothReinhardtDomain n a` is open in `EuclideanSpace ℂ (Fin n)`. -/
theorem isOpen_smoothReinhardtDomain (n : ℕ) (a : ℝ) :
    IsOpen (smoothReinhardtDomain n a) :=
  isOpen_Iio.preimage (contDiff_smoothDefiningFunction n a).continuous

private lemma not_isBounded_of_diagVec_mem {n : ℕ} (hn : 1 ≤ n)
    {S : Set (EuclideanSpace ℂ (Fin n))} (hS : ∀ w : ℂ, diagVec n w ∈ S) :
    ¬ IsBounded S := by
  intro hbdd
  obtain ⟨R, hR⟩ := hbdd.subset_closedBall (0 : EuclideanSpace ℂ (Fin n))
  let r : ℝ := max R 0 + 1
  have hr_pos : 0 < r := by positivity
  have hmem : diagVec n (r : ℂ) ∈ closedBall (0 : EuclideanSpace ℂ (Fin n)) R := hR (hS (r : ℂ))
  rw [mem_closedBall_zero_iff] at hmem
  let i₀ : Fin n := ⟨0, hn⟩
  have hcoord : r ≤ ‖diagVec n (r : ℂ)‖ := by
    have h1 : ‖diagVec n (r : ℂ) i₀‖ ≤ ‖diagVec n (r : ℂ)‖ := PiLp.norm_apply_le _ i₀
    simpa [diagVec_apply, abs_of_pos hr_pos] using h1
  linarith [le_max_left R 0]

/-- For `1 ≤ n`, `reinhardtDomain n a` is unbounded in `EuclideanSpace ℂ (Fin n)`. -/
theorem not_isBounded_reinhardtDomain {n : ℕ} (hn : 1 ≤ n) (a : ℝ) :
    ¬ IsBounded (reinhardtDomain n a) :=
  not_isBounded_of_diagVec_mem hn (diagVec_mem_reinhardtDomain n a)

/-- For `1 ≤ n`, `fattenedReinhardtDomain n a` is unbounded in `EuclideanSpace ℂ (Fin n)`. -/
theorem not_isBounded_fattenedReinhardtDomain {n : ℕ} (hn : 1 ≤ n) (a : ℝ) :
    ¬ IsBounded (fattenedReinhardtDomain n a) :=
  not_isBounded_of_diagVec_mem hn (diagVec_mem_fattenedReinhardtDomain n a)

/-- For `1 ≤ n`, `smoothReinhardtDomain n a` is unbounded in `EuclideanSpace ℂ (Fin n)`. -/
theorem not_isBounded_smoothReinhardtDomain {n : ℕ} (hn : 1 ≤ n) (a : ℝ) :
    ¬ IsBounded (smoothReinhardtDomain n a) :=
  not_isBounded_of_diagVec_mem hn (diagVec_mem_smoothReinhardtDomain n a)

private lemma continuous_toLp_of_pi {n : ℕ} {X : Type*} [TopologicalSpace X]
    {f : X → Fin n → ℂ} (hf : Continuous f) :
    Continuous (fun x ↦ WithLp.toLp 2 (f x)) :=
  (PiLp.continuousLinearEquiv 2 ℂ (fun _ : Fin n ↦ ℂ)).symm.continuous.comp hf

private lemma isPathConnected_of_radial_shrink (n : ℕ) {S : Set (EuclideanSpace ℂ (Fin n))}
    (hdiag : ∀ w : ℂ, diagVec n w ∈ S)
    (hrot : ∀ ⦃z w : EuclideanSpace ℂ (Fin n)⦄, z ∈ S → (∀ i, ‖w i‖ = ‖z i‖) → w ∈ S)
    (hshrink : ∀ ⦃z w : EuclideanSpace ℂ (Fin n)⦄, z ∈ S → ∀ t ∈ Icc (0 : ℝ) 1,
      (∀ i j : Fin n, j.val + 1 = n →
        ‖w j‖ = ‖z j‖ ∧ ‖w i‖ ^ 2 - ‖w j‖ ^ 2 = (1 - t) * (‖z i‖ ^ 2 - ‖z j‖ ^ 2)) →
      w ∈ S) :
    IsPathConnected S := by
  have h0 : (0 : EuclideanSpace ℂ (Fin n)) ∈ S := diagVec_zero n ▸ hdiag 0
  refine ⟨0, h0, fun {z} hz ↦ ?_⟩
  cases n with
  | zero =>
      exact Subsingleton.elim 0 z ▸ JoinedIn.refl h0
  | succ m =>
      let rVec : EuclideanSpace ℂ (Fin (m + 1)) :=
        WithLp.toLp 2 (fun i ↦ (‖z i‖ : ℂ))
      have hrVec_norm : ∀ i, ‖rVec i‖ = ‖z i‖ := fun i ↦
        Complex.norm_of_nonneg (norm_nonneg (z i))
      have hrVec_mem : rVec ∈ S := hrot hz hrVec_norm
      let γ₁ : ℝ → EuclideanSpace ℂ (Fin (m + 1)) := fun t ↦
        WithLp.toLp 2 (fun i ↦
          (‖z i‖ : ℂ) * Complex.exp ((((1 - t) * (z i).arg : ℝ) : ℂ) * Complex.I))
      have hγ₁_cont : Continuous γ₁ :=
        continuous_toLp_of_pi (continuous_pi fun i ↦ by fun_prop)
      have hγ₁_zero : γ₁ 0 = z := by
        ext i
        simp [γ₁, Complex.norm_mul_exp_arg_mul_I]
      have hγ₁_one : γ₁ 1 = rVec := by
        ext i
        simp [γ₁, rVec]
      have hγ₁_mem : ∀ t : unitInterval, γ₁ t ∈ S := fun t ↦
        hrot hz fun i ↦ by
          dsimp only [γ₁]
          rw [WithLp.ofLp_toLp, norm_mul, Complex.norm_of_nonneg (norm_nonneg _),
            Complex.norm_exp_ofReal_mul_I, mul_one]
      have hJ₁ : JoinedIn S z rVec :=
        ⟨{ toFun := fun t : unitInterval ↦ γ₁ t
           continuous_toFun := hγ₁_cont.comp continuous_subtype_val
           source' := hγ₁_zero
           target' := hγ₁_one }, hγ₁_mem⟩
      let rLast : ℝ := ‖z (Fin.last m)‖
      let dVec : EuclideanSpace ℂ (Fin (m + 1)) := diagVec (m + 1) (rLast : ℂ)
      let γ₂ : ℝ → EuclideanSpace ℂ (Fin (m + 1)) := fun t ↦
        WithLp.toLp 2 (fun i ↦
          (Real.sqrt ((1 - t) * ‖z i‖ ^ 2 + t * rLast ^ 2) : ℂ))
      have hγ₂_cont : Continuous γ₂ :=
        continuous_toLp_of_pi (continuous_pi fun i ↦ by fun_prop)
      have hγ₂_zero : γ₂ 0 = rVec := by
        ext i
        simp [γ₂, rVec, Real.sqrt_sq (norm_nonneg _)]
      have hγ₂_one : γ₂ 1 = dVec := by
        ext i
        simp [γ₂, dVec, rLast, Real.sqrt_sq (norm_nonneg _)]
      have hγ₂_mem : ∀ t : unitInterval, γ₂ t ∈ S := by
        intro t
        have ht := t.2
        have ht0 : 0 ≤ (t : ℝ) := ht.1
        have ht1 : 0 ≤ 1 - (t : ℝ) := sub_nonneg.mpr ht.2
        refine hshrink hrVec_mem t ⟨ht0, ht.2⟩ fun i j hj ↦ ?_
        have hj_eq : j = Fin.last m := Fin.ext (by simp [Fin.last]; omega)
        subst hj_eq
        have hnonneg_i : 0 ≤ (1 - (t : ℝ)) * ‖z i‖ ^ 2 + (t : ℝ) * rLast ^ 2 := by positivity
        have hnorm_i : ‖γ₂ t i‖ = Real.sqrt ((1 - (t : ℝ)) * ‖z i‖ ^ 2 + (t : ℝ) * rLast ^ 2) :=
          Complex.norm_of_nonneg (Real.sqrt_nonneg _)
        have hnorm_last : ‖γ₂ t (Fin.last m)‖ = rLast := by
          have hring : (1 - (t : ℝ)) * ‖z (Fin.last m)‖ ^ 2 + (t : ℝ) * rLast ^ 2 = rLast ^ 2 := by
            dsimp [rLast]; ring
          rw [Complex.norm_of_nonneg (Real.sqrt_nonneg _), hring,
            Real.sqrt_sq (norm_nonneg (z (Fin.last m)))]
        refine ⟨hnorm_last.trans (hrVec_norm (Fin.last m)).symm, ?_⟩
        rw [hnorm_i, Real.sq_sqrt hnonneg_i, hnorm_last, hrVec_norm i, hrVec_norm (Fin.last m)]
        dsimp [rLast]
        ring
      have hJ₂ : JoinedIn S rVec dVec :=
        ⟨{ toFun := fun t : unitInterval ↦ γ₂ t
           continuous_toFun := hγ₂_cont.comp continuous_subtype_val
           source' := hγ₂_zero
           target' := hγ₂_one }, hγ₂_mem⟩
      let γ₃ : ℝ → EuclideanSpace ℂ (Fin (m + 1)) := fun t ↦
        diagVec (m + 1) (((1 - t) * rLast : ℝ) : ℂ)
      have hγ₃_cont : Continuous γ₃ :=
        continuous_toLp_of_pi (continuous_pi fun _ ↦ by fun_prop)
      have hJ₃ : JoinedIn S dVec 0 :=
        ⟨{ toFun := fun t : unitInterval ↦ γ₃ t
           continuous_toFun := hγ₃_cont.comp continuous_subtype_val
           source' := by ext i; simp [γ₃, dVec]
           target' := by ext i; simp [γ₃] }, fun _ : unitInterval ↦ hdiag _⟩
      exact (hJ₁.trans (hJ₂.trans hJ₃)).symm

/-- `reinhardtDomain n a` is path-connected for every `n : ℕ` and `a : ℝ`. -/
theorem isPathConnected_reinhardtDomain (n : ℕ) (a : ℝ) :
    IsPathConnected (reinhardtDomain n a) := by
  refine isPathConnected_of_radial_shrink n (diagVec_mem_reinhardtDomain n a)
    (fun z w hz hw k j hk hj ↦ by simpa only [hw k, hw j] using hz k j hk hj) ?_
  intro z w hz t ht hrel k j hk hj
  obtain ⟨hwj, hdiff⟩ := hrel k j hj
  have ht0 : 0 ≤ 1 - t := sub_nonneg.mpr ht.2
  have ht1 : 1 - t ≤ 1 := sub_le_self 1 ht.1
  rw [hdiff, abs_mul, abs_of_nonneg ht0, hwj]
  exact (mul_le_of_le_one_left (abs_nonneg _) ht1).trans_lt (hz k j hk hj)

/-- `fattenedReinhardtDomain n a` is path-connected for every `n : ℕ` and `a : ℝ`. -/
theorem isPathConnected_fattenedReinhardtDomain (n : ℕ) (a : ℝ) :
    IsPathConnected (fattenedReinhardtDomain n a) := by
  refine isPathConnected_of_radial_shrink n (diagVec_mem_fattenedReinhardtDomain n a)
    (fun z w hz hw k j hk hj ↦ by simpa only [hw k, hw j] using hz k j hk hj) ?_
  intro z w hz t ht hrel k j hk hj
  obtain ⟨hwj, hdiff⟩ := hrel k j hj
  have ht0 : 0 ≤ 1 - t := sub_nonneg.mpr ht.2
  have ht1 : 1 - t ≤ 1 := sub_le_self 1 ht.1
  rw [hdiff, abs_mul, abs_of_nonneg ht0, hwj]
  exact (mul_le_of_le_one_left (abs_nonneg _) ht1).trans_lt (hz k j hk hj)

/-- `smoothReinhardtDomain n a` is path-connected for every `n : ℕ` and `a : ℝ`. -/
theorem isPathConnected_smoothReinhardtDomain (n : ℕ) (a : ℝ) :
    IsPathConnected (smoothReinhardtDomain n a) := by
  refine isPathConnected_of_radial_shrink n (diagVec_mem_smoothReinhardtDomain n a)
    (fun z w hz hw ↦ ?_) (fun z w hz t ht hrel ↦ ?_)
  · rw [mem_smoothReinhardtDomain_iff] at hz ⊢
    have heq : smoothDefiningFunction n a w = smoothDefiningFunction n a z := by
      simp only [smoothDefiningFunction_def, hw]
    exact heq ▸ hz
  · cases n with
    | zero =>
        exact Subsingleton.elim z w ▸ hz
    | succ m =>
        rw [mem_smoothReinhardtDomain_iff, smoothDefiningFunction_succ_apply] at hz ⊢
        have ht0 : 0 ≤ 1 - t := sub_nonneg.mpr ht.2
        have ht1 : (1 - t) ^ (2 * (m + 1)) ≤ 1 := pow_le_one₀ ht0 (sub_le_self 1 ht.1)
        have hle : ∑ k : Fin m,
            ((‖w (Fin.last m)‖ ^ 2 + 1) ^ a *
              (‖w k.castSucc‖ ^ 2 - ‖w (Fin.last m)‖ ^ 2)) ^ (2 * (m + 1)) ≤
            ∑ k : Fin m,
              ((‖z (Fin.last m)‖ ^ 2 + 1) ^ a *
                (‖z k.castSucc‖ ^ 2 - ‖z (Fin.last m)‖ ^ 2)) ^ (2 * (m + 1)) := by
          refine Finset.sum_le_sum fun k _ ↦ ?_
          obtain ⟨hwlast, hdiff⟩ := hrel k.castSucc (Fin.last m) (by simp [Fin.last])
          let u : ℝ := (‖z (Fin.last m)‖ ^ 2 + 1) ^ a *
            (‖z k.castSucc‖ ^ 2 - ‖z (Fin.last m)‖ ^ 2)
          have hu_nonneg : 0 ≤ u ^ (2 * (m + 1)) :=
            (Even.mul_right even_two (m + 1)).pow_nonneg _
          have hterm : ((‖w (Fin.last m)‖ ^ 2 + 1) ^ a *
              (‖w k.castSucc‖ ^ 2 - ‖w (Fin.last m)‖ ^ 2)) ^ (2 * (m + 1)) =
              (1 - t) ^ (2 * (m + 1)) * u ^ (2 * (m + 1)) := by
            rw [hdiff, hwlast]
            have hmul_u : (‖z (Fin.last m)‖ ^ 2 + 1) ^ a *
                ((1 - t) * (‖z k.castSucc‖ ^ 2 - ‖z (Fin.last m)‖ ^ 2)) = (1 - t) * u := by
              dsimp [u]
              ring
            rw [hmul_u, mul_pow]
          rw [hterm]
          exact mul_le_of_le_one_left hu_nonneg ht1
        linarith

/-- `reinhardtDomain n a` is connected for every `n : ℕ` and `a : ℝ`. -/
theorem isConnected_reinhardtDomain (n : ℕ) (a : ℝ) :
    IsConnected (reinhardtDomain n a) :=
  (isPathConnected_reinhardtDomain n a).isConnected

/-- `fattenedReinhardtDomain n a` is connected for every `n : ℕ` and `a : ℝ`. -/
theorem isConnected_fattenedReinhardtDomain (n : ℕ) (a : ℝ) :
    IsConnected (fattenedReinhardtDomain n a) :=
  (isPathConnected_fattenedReinhardtDomain n a).isConnected

/-- `smoothReinhardtDomain n a` is connected for every `n : ℕ` and `a : ℝ`. -/
theorem isConnected_smoothReinhardtDomain (n : ℕ) (a : ℝ) :
    IsConnected (smoothReinhardtDomain n a) :=
  (isPathConnected_smoothReinhardtDomain n a).isConnected

/-- For `0 ≤ a`, `reinhardtDomain n a` is a balanced subset of `EuclideanSpace ℂ (Fin n)`. -/
theorem balanced_reinhardtDomain (n : ℕ) {a : ℝ} (ha : 0 ≤ a) :
    Balanced ℂ (reinhardtDomain n a) := by
  rintro c hc _ ⟨z, hz, rfl⟩
  rw [mem_reinhardtDomain_iff] at hz ⊢
  intro k j hk hj
  have hc2 : ‖c‖ ^ 2 ≤ 1 := by
    nlinarith [norm_nonneg c]
  have hnorm_i : ∀ i : Fin n, ‖(c • z) i‖ ^ 2 = ‖c‖ ^ 2 * ‖z i‖ ^ 2 := fun i ↦ by
    rw [PiLp.smul_apply, smul_eq_mul, norm_mul, mul_pow]
  rw [hnorm_i k, hnorm_i j, ← mul_sub, abs_mul, abs_of_nonneg (sq_nonneg ‖c‖)]
  have hlhs : ‖c‖ ^ 2 * |‖z k‖ ^ 2 - ‖z j‖ ^ 2| < 1 / (‖z j‖ ^ 2 + 1) ^ a :=
    (mul_le_of_le_one_left (abs_nonneg _) hc2).trans_lt (hz k j hk hj)
  have hbase : ‖c‖ ^ 2 * ‖z j‖ ^ 2 + 1 ≤ ‖z j‖ ^ 2 + 1 := by
    nlinarith [sq_nonneg ‖z j‖]
  have hrpow : (‖c‖ ^ 2 * ‖z j‖ ^ 2 + 1) ^ a ≤ (‖z j‖ ^ 2 + 1) ^ a :=
    Real.rpow_le_rpow (by positivity) hbase ha
  exact hlhs.trans_le (one_div_le_one_div_of_le (by positivity) hrpow)

/-- The preimage of `reinhardtDomain n a` in `Fin n → ℂ` is a Reinhardt set. -/
theorem isReinhardt_preimage_reinhardtDomain (n : ℕ) (a : ℝ) :
    Complex.IsReinhardt (WithLp.toLp 2 ⁻¹' reinhardtDomain n a) := by
  rw [Complex.isReinhardt_iff]
  intro z w hz hw
  simp only [mem_preimage, mem_reinhardtDomain_iff] at hz ⊢
  intro k j hk hj
  simpa only [hw k, hw j] using hz k j hk hj

/-- The preimage of `fattenedReinhardtDomain n a` in `Fin n → ℂ` is a Reinhardt set. -/
theorem isReinhardt_preimage_fattenedReinhardtDomain (n : ℕ) (a : ℝ) :
    Complex.IsReinhardt (WithLp.toLp 2 ⁻¹' fattenedReinhardtDomain n a) := by
  rw [Complex.isReinhardt_iff]
  intro z w hz hw
  simp only [mem_preimage, mem_fattenedReinhardtDomain_iff] at hz ⊢
  intro k j hk hj
  simpa only [hw k, hw j] using hz k j hk hj

/-- The preimage of `smoothReinhardtDomain n a` in `Fin n → ℂ` is a Reinhardt set. -/
theorem isReinhardt_preimage_smoothReinhardtDomain (n : ℕ) (a : ℝ) :
    Complex.IsReinhardt (WithLp.toLp 2 ⁻¹' smoothReinhardtDomain n a) := by
  rw [Complex.isReinhardt_iff]
  intro z w hz hw
  simp only [mem_preimage, mem_smoothReinhardtDomain_iff, smoothDefiningFunction_def] at hz ⊢
  simpa only [hw] using hz

/-- For `2 ≤ n` and `0 < a`, the preimage of `reinhardtDomain n a` in `Fin n → ℂ` is not a
complete Reinhardt set (`Complex.IsCompleteReinhardt`): $(1, \dots, 1) \in D(a)$ while
$(0, 1, \dots, 1) \notin D(a)$. -/
theorem not_isCompleteReinhardt_preimage_reinhardtDomain {n : ℕ} (hn : 2 ≤ n)
    {a : ℝ} (ha : 0 < a) :
    ¬ Complex.IsCompleteReinhardt (WithLp.toLp 2 ⁻¹' reinhardtDomain n a) := by
  intro hcomp
  rw [Complex.isCompleteReinhardt_iff] at hcomp
  let z : Fin n → ℂ := fun _ ↦ 1
  let w : Fin n → ℂ := fun i ↦ if i.val = 0 then 0 else 1
  have hz : z ∈ WithLp.toLp 2 ⁻¹' reinhardtDomain n a :=
    diagVec_mem_reinhardtDomain n a 1
  have hle : ∀ i : Fin n, ‖w i‖ ≤ ‖z i‖ := fun i ↦ by
    dsimp [z, w]
    split_ifs <;> simp
  have hw := hcomp hz hle
  rw [mem_preimage, mem_reinhardtDomain_iff] at hw
  let k₀ : Fin n := ⟨0, by omega⟩
  let j₀ : Fin n := ⟨n - 1, by omega⟩
  have hlt := hw k₀ j₀ (by dsimp [k₀]; omega) (by dsimp [j₀]; omega)
  have hwk : w k₀ = 0 := by simp [w, k₀]
  have hwj : w j₀ = 1 := by
    have hne : n - 1 ≠ 0 := by omega
    simp [w, j₀, hne]
  simp only [hwk, hwj, norm_zero, norm_one, one_pow,
    zero_pow (by decide : 2 ≠ 0), zero_sub, abs_neg, abs_one] at hlt
  have htwo : (1 : ℝ) < (2 : ℝ) ^ a := Real.one_lt_rpow one_lt_two ha
  have hdiv : 1 / ((1 : ℝ) + 1) ^ a < 1 := by
    rw [show (1 : ℝ) + 1 = 2 by norm_num, div_lt_one (by positivity)]
    exact htwo
  linarith

/-! ### Smooth Boundary and Strict Inclusions for $\Omega(a)$ -/

private lemma nat_cast_lt_nine_fourths_pow {m : ℕ} (hm : 1 ≤ m) :
    (m : ℝ) < (9 / 4 : ℝ) ^ (m + 1) := by
  induction m, hm using Nat.le_induction with
  | base => norm_num
  | succ d hd ih =>
      have hd_real : (1 : ℝ) ≤ d := Nat.one_le_cast.mpr hd
      calc
        ((d + 1 : ℕ) : ℝ) = (d : ℝ) + 1 := Nat.cast_add_one d
        _ ≤ 2 * (d : ℝ) := by linarith
        _ < (9 / 4 : ℝ) * (9 / 4 : ℝ) ^ (d + 1) := by nlinarith
        _ = (9 / 4 : ℝ) ^ (d + 2) := by ring

/-- `reinhardtDomain n a` is contained in `smoothReinhardtDomain n a`. -/
theorem reinhardtDomain_subset_smoothReinhardtDomain (n : ℕ) (a : ℝ) :
    reinhardtDomain n a ⊆ smoothReinhardtDomain n a := by
  intro z hz
  cases n with
  | zero =>
      simp [mem_smoothReinhardtDomain_iff, smoothDefiningFunction_def]
  | succ m =>
      rcases Nat.eq_zero_or_pos m with rfl | hm
      · rw [mem_smoothReinhardtDomain_iff, smoothDefiningFunction_succ_apply]
        norm_num
      · rw [mem_reinhardtDomain_succ_iff] at hz
        rw [mem_smoothReinhardtDomain_iff, smoothDefiningFunction_succ_apply]
        have hsum : ∑ k : Fin m,
            ((‖z (Fin.last m)‖ ^ 2 + 1) ^ a *
              (‖z k.castSucc‖ ^ 2 - ‖z (Fin.last m)‖ ^ 2)) ^ (2 * (m + 1)) ≤ (m : ℝ) := by
          calc
            ∑ k : Fin m,
                ((‖z (Fin.last m)‖ ^ 2 + 1) ^ a *
                  (‖z k.castSucc‖ ^ 2 - ‖z (Fin.last m)‖ ^ 2)) ^ (2 * (m + 1))
              ≤ ∑ _ : Fin m, (1 : ℝ) := by
                  refine Finset.sum_le_sum fun k _ ↦ ?_
                  have hrpos : 0 < (‖z (Fin.last m)‖ ^ 2 + 1) ^ a := by positivity
                  have habs : |(‖z (Fin.last m)‖ ^ 2 + 1) ^ a *
                      (‖z k.castSucc‖ ^ 2 - ‖z (Fin.last m)‖ ^ 2)| ≤ 1 := by
                    rw [abs_mul, abs_of_pos hrpos]
                    exact ((lt_div_iff₀' hrpos).mp (hz k)).le
                  rw [← (Even.mul_right even_two (m + 1)).pow_abs]
                  exact pow_le_one₀ (abs_nonneg _) habs
            _ = (m : ℝ) := by simp
        have hpow_eq : (3 / 2 : ℝ) ^ (2 * (m + 1)) = (9 / 4 : ℝ) ^ (m + 1) := by
          rw [pow_mul]
          norm_num
        linarith [nat_cast_lt_nine_fourths_pow hm, hpow_eq]

/-- For `2 ≤ n`, `reinhardtDomain n a` is strictly contained in `smoothReinhardtDomain n a`. -/
theorem reinhardtDomain_ssubset_smoothReinhardtDomain {n : ℕ} (hn : 2 ≤ n) (a : ℝ) :
    reinhardtDomain n a ⊂ smoothReinhardtDomain n a := by
  refine ssubset_iff_subset_ne.mpr ⟨reinhardtDomain_subset_smoothReinhardtDomain n a, ?_⟩
  intro heq
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  have hm : 1 ≤ m := by omega
  let z : EuclideanSpace ℂ (Fin (m + 1)) :=
    WithLp.toLp 2 (Pi.single 0 ((Real.sqrt (5 / 4) : ℝ) : ℂ))
  have hlast_ne : Fin.last m ≠ (0 : Fin (m + 1)) := by
    simp [Fin.ext_iff, Fin.last]
    omega
  have hz_last : z (Fin.last m) = 0 := by
    simp [z, Pi.single_eq_of_ne hlast_ne]
  have hz0 : ‖z 0‖ ^ 2 = 5 / 4 := by
    have hz0_eq : z 0 = ((Real.sqrt (5 / 4) : ℝ) : ℂ) := by simp [z]
    rw [hz0_eq, Complex.norm_of_nonneg (Real.sqrt_nonneg _),
      Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5 / 4)]
  have hz_smooth : z ∈ smoothReinhardtDomain (m + 1) a := by
    rw [mem_smoothReinhardtDomain_iff, smoothDefiningFunction_succ_apply, hz_last]
    let k₀ : Fin m := ⟨0, hm⟩
    have hsum_eq : (∑ k : Fin m,
        ((‖(0 : ℂ)‖ ^ 2 + 1) ^ a * (‖z k.castSucc‖ ^ 2 - ‖(0 : ℂ)‖ ^ 2)) ^ (2 * (m + 1))) =
        (5 / 4 : ℝ) ^ (2 * (m + 1)) := by
      rw [Finset.sum_eq_single k₀]
      · have hk₀ : k₀.castSucc = 0 := rfl
        rw [hk₀, hz0]
        norm_num
      · intro k _ hk_ne
        have hkne0 : k.castSucc ≠ (0 : Fin (m + 1)) :=
          fun h ↦ hk_ne (Fin.castSucc_injective m h)
        have hzk : z k.castSucc = 0 := by simp [z, Pi.single_eq_of_ne hkne0]
        rw [hzk]
        simp [zero_pow (by positivity : 2 * (m + 1) ≠ 0)]
      · intro hnot
        exact False.elim (hnot (Finset.mem_univ k₀))
    rw [hsum_eq, sub_lt_zero]
    exact pow_lt_pow_left₀ (by norm_num) (by norm_num) (by positivity)
  have hz_in : z ∈ reinhardtDomain (m + 1) a := heq ▸ hz_smooth
  rw [mem_reinhardtDomain_succ_iff] at hz_in
  have hk₀ := hz_in ⟨0, hm⟩
  have hcast : (⟨0, hm⟩ : Fin m).castSucc = 0 := rfl
  rw [hcast, hz0, hz_last] at hk₀
  norm_num at hk₀

/-- `smoothReinhardtDomain n a` is contained in `fattenedReinhardtDomain n a`. -/
theorem smoothReinhardtDomain_subset_fattenedReinhardtDomain (n : ℕ) (a : ℝ) :
    smoothReinhardtDomain n a ⊆ fattenedReinhardtDomain n a := by
  intro z hz
  cases n with
  | zero =>
      simp [mem_fattenedReinhardtDomain_iff]
  | succ m =>
      rw [mem_smoothReinhardtDomain_iff, smoothDefiningFunction_succ_apply] at hz
      rw [mem_fattenedReinhardtDomain_succ_iff]
      intro k
      let u : Fin m → ℝ := fun i ↦
        (‖z (Fin.last m)‖ ^ 2 + 1) ^ a * (‖z i.castSucc‖ ^ 2 - ‖z (Fin.last m)‖ ^ 2)
      have hnonneg : ∀ i : Fin m, 0 ≤ (u i) ^ (2 * (m + 1)) :=
        fun i ↦ (Even.mul_right even_two (m + 1)).pow_nonneg _
      have hsingle : |u k| ^ (2 * (m + 1)) < (3 / 2 : ℝ) ^ (2 * (m + 1)) := by
        rw [(Even.mul_right even_two (m + 1)).pow_abs]
        exact (Finset.single_le_sum (fun i _ ↦ hnonneg i) (Finset.mem_univ k)).trans_lt
          (sub_lt_zero.mp hz)
      have habs_lt : |u k| < 3 / 2 := by
        by_contra! hge
        exact hsingle.not_ge (pow_le_pow_left₀ (by norm_num) hge (2 * (m + 1)))
      have hrpos : 0 < (‖z (Fin.last m)‖ ^ 2 + 1) ^ a := by positivity
      rw [lt_div_iff₀' hrpos]
      have huk : |u k| =
          (‖z (Fin.last m)‖ ^ 2 + 1) ^ a * |‖z k.castSucc‖ ^ 2 - ‖z (Fin.last m)‖ ^ 2| := by
        dsimp [u]
        rw [abs_mul, abs_of_pos hrpos]
      linarith

/-- For `2 ≤ n`, `smoothReinhardtDomain n a` is strictly contained in
`fattenedReinhardtDomain n a`. -/
theorem smoothReinhardtDomain_ssubset_fattenedReinhardtDomain {n : ℕ} (hn : 2 ≤ n) (a : ℝ) :
    smoothReinhardtDomain n a ⊂ fattenedReinhardtDomain n a := by
  refine ssubset_iff_subset_ne.mpr
    ⟨smoothReinhardtDomain_subset_fattenedReinhardtDomain n a, ?_⟩
  intro heq
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  have hm : 1 ≤ m := by omega
  let z : EuclideanSpace ℂ (Fin (m + 1)) :=
    WithLp.toLp 2 (Pi.single 0 ((Real.sqrt (7 / 4) : ℝ) : ℂ))
  have hlast_ne : Fin.last m ≠ (0 : Fin (m + 1)) := by
    simp [Fin.ext_iff, Fin.last]
    omega
  have hz_last : z (Fin.last m) = 0 := by
    simp [z, Pi.single_eq_of_ne hlast_ne]
  have hz0 : ‖z 0‖ ^ 2 = 7 / 4 := by
    have hz0_eq : z 0 = ((Real.sqrt (7 / 4) : ℝ) : ℂ) := by simp [z]
    rw [hz0_eq, Complex.norm_of_nonneg (Real.sqrt_nonneg _),
      Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 7 / 4)]
  have hz_fat : z ∈ fattenedReinhardtDomain (m + 1) a := by
    rw [mem_fattenedReinhardtDomain_succ_iff]
    intro k
    rw [hz_last]
    by_cases hk0 : k.castSucc = 0
    · rw [hk0, hz0]
      norm_num
    · have hzk : z k.castSucc = 0 := by simp [z, Pi.single_eq_of_ne hk0]
      rw [hzk]
      norm_num
  have hz_smooth : z ∈ smoothReinhardtDomain (m + 1) a := heq.symm ▸ hz_fat
  rw [mem_smoothReinhardtDomain_iff, smoothDefiningFunction_succ_apply, hz_last] at hz_smooth
  let k₀ : Fin m := ⟨0, hm⟩
  have hnonneg : ∀ k : Fin m,
      0 ≤ ((‖(0 : ℂ)‖ ^ 2 + 1) ^ a * (‖z k.castSucc‖ ^ 2 - ‖(0 : ℂ)‖ ^ 2)) ^ (2 * (m + 1)) :=
    fun _ ↦ (Even.mul_right even_two (m + 1)).pow_nonneg _
  have hsingle := Finset.single_le_sum (fun k _ ↦ hnonneg k) (Finset.mem_univ k₀)
  have hk₀_val : ((‖(0 : ℂ)‖ ^ 2 + 1) ^ a *
      (‖z k₀.castSucc‖ ^ 2 - ‖(0 : ℂ)‖ ^ 2)) ^ (2 * (m + 1)) =
      (7 / 4 : ℝ) ^ (2 * (m + 1)) := by
    have hk₀ : k₀.castSucc = 0 := rfl
    rw [hk₀, hz0]
    norm_num
  have hge : (3 / 2 : ℝ) ^ (2 * (m + 1)) ≤ (7 / 4 : ℝ) ^ (2 * (m + 1)) :=
    pow_le_pow_left₀ (by norm_num) (by norm_num) (2 * (m + 1))
  linarith

/-- For `2 ≤ n`, the frontiers of `reinhardtDomain n a` and `fattenedReinhardtDomain n a` are
disjoint. -/
theorem disjoint_frontier_reinhardtDomain_fattenedReinhardtDomain {n : ℕ} (hn : 2 ≤ n)
    (a : ℝ) :
    Disjoint (frontier (reinhardtDomain n a)) (frontier (fattenedReinhardtDomain n a)) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  let C : Set (EuclideanSpace ℂ (Fin (m + 1))) :=
    ⋂ k : Fin m, {z | |‖z k.castSucc‖ ^ 2 - ‖z (Fin.last m)‖ ^ 2| ≤
      1 / (‖z (Fin.last m)‖ ^ 2 + 1) ^ a}
  have hC_closed : IsClosed C := by
    refine isClosed_iInter fun k ↦ ?_
    have hck := (contDiff_coord_norm_sq k.castSucc).continuous
    have hcl := (contDiff_coord_norm_sq (Fin.last m)).continuous
    have hbase : Continuous (fun z : EuclideanSpace ℂ (Fin (m + 1)) ↦
        ‖z (Fin.last m)‖ ^ 2 + 1) :=
      hcl.add continuous_const
    have hrhs : Continuous (fun z : EuclideanSpace ℂ (Fin (m + 1)) ↦
        1 / (‖z (Fin.last m)‖ ^ 2 + 1) ^ a) :=
      continuous_const.div
        (hbase.rpow_const fun z ↦ Or.inl (by positivity))
        (fun z ↦ (Real.rpow_pos_of_pos (by positivity) a).ne')
    exact isClosed_le (continuous_abs.comp (hck.sub hcl)) hrhs
  have hsub_C : reinhardtDomain (m + 1) a ⊆ C := fun z hz ↦
    mem_iInter.mpr fun k ↦ (mem_reinhardtDomain_succ_iff.mp hz k).le
  have hcl_fat : closure (reinhardtDomain (m + 1) a) ⊆ fattenedReinhardtDomain (m + 1) a := by
    refine (hC_closed.closure_subset_iff.mpr hsub_C).trans fun z hz ↦ ?_
    rw [mem_fattenedReinhardtDomain_succ_iff]
    intro k
    have hle := mem_iInter.mp hz k
    exact hle.trans_lt (div_lt_div_of_pos_right one_lt_two (by positivity))
  refine disjoint_left.mpr fun z hz₁ hz₂ ↦ ?_
  have hz_in : z ∈ fattenedReinhardtDomain (m + 1) a := hcl_fat hz₁.1
  rw [← (isOpen_fattenedReinhardtDomain (m + 1) a).interior_eq] at hz_in
  exact hz₂.2 hz_in

private def coordRay {n : ℕ} (z : EuclideanSpace ℂ (Fin n)) (i : Fin n) :
    EuclideanSpace ℂ (Fin n) :=
  WithLp.toLp 2 (Pi.single i (z i) : Fin n → ℂ)

private lemma norm_sq_ray_self {n : ℕ} (z : EuclideanSpace ℂ (Fin n)) (i : Fin n) (t : ℝ) :
    ‖(z + t • coordRay z i) i‖ ^ 2 = (1 + t) ^ 2 * ‖z i‖ ^ 2 := by
  have happ : (z + t • coordRay z i) i = (((1 + t : ℝ) : ℂ) * z i) := by
    rw [PiLp.add_apply, PiLp.smul_apply]
    dsimp [coordRay]
    rw [Pi.single_eq_same]
    push_cast
    ring
  rw [happ, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]

private lemma ray_apply_of_ne {n : ℕ} (z : EuclideanSpace ℂ (Fin n)) {i j : Fin n} (hij : j ≠ i)
    (t : ℝ) :
    (z + t • coordRay z i) j = z j := by
  rw [PiLp.add_apply, PiLp.smul_apply]
  dsimp [coordRay]
  rw [Pi.single_eq_of_ne hij, mul_zero, add_zero]

private lemma hasDerivAt_ray_fderiv {n : ℕ} {ρ : EuclideanSpace ℂ (Fin n) → ℝ}
    {z : EuclideanSpace ℂ (Fin n)} (hdiff : DifferentiableAt ℝ ρ z)
    (v : EuclideanSpace ℂ (Fin n)) :
    HasDerivAt (fun t : ℝ ↦ ρ (z + t • v)) ((fderiv ℝ ρ z) v) 0 := by
  have hlin : HasDerivAt (fun t : ℝ ↦ z + t • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add z
  have hfderiv : HasFDerivAt ρ (fderiv ℝ ρ z) (z + (0 : ℝ) • v) := by
    simpa using hdiff.hasFDerivAt
  exact HasFDerivAt.comp_hasDerivAt (0 : ℝ) hfderiv hlin

/-- For `2 ≤ n` and `0 < a`, the real Fréchet derivative of `smoothDefiningFunction n a` vanishes
nowhere on the zero locus `{z | smoothDefiningFunction n a z = 0}`. -/
theorem fderiv_smoothDefiningFunction_ne_zero {n : ℕ} (hn : 2 ≤ n) {a : ℝ} (ha : 0 < a)
    {z : EuclideanSpace ℂ (Fin n)} (hz : smoothDefiningFunction n a z = 0) :
    fderiv ℝ (smoothDefiningFunction n a) z ≠ 0 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  let N : ℕ := 2 * (m + 1)
  have hN_pos : 0 < N := by dsimp [N]; omega
  let u : Fin m → ℝ := fun k ↦
    (‖z (Fin.last m)‖ ^ 2 + 1) ^ a * (‖z k.castSucc‖ ^ 2 - ‖z (Fin.last m)‖ ^ 2)
  have hsum_eq : ∑ k : Fin m, (u k) ^ N = (3 / 2 : ℝ) ^ N := by
    have h0 := hz
    rw [smoothDefiningFunction_succ_apply] at h0
    linarith
  have hex_k₀ : ∃ k₀ : Fin m, u k₀ ≠ 0 := by
    by_contra! hall
    have h0 : ∑ k : Fin m, (u k) ^ N = 0 :=
      Finset.sum_eq_zero fun k _ ↦ by rw [hall k, zero_pow hN_pos.ne']
    have hpos : (0 : ℝ) < (3 / 2 : ℝ) ^ N := by positivity
    linarith
  have hdiff : DifferentiableAt ℝ (smoothDefiningFunction (m + 1) a) z :=
    (contDiff_smoothDefiningFunction (m + 1) a).differentiable (by simp) z
  intro hfd_zero
  have hray_zero : ∀ v : EuclideanSpace ℂ (Fin (m + 1)),
      HasDerivAt (fun t : ℝ ↦ smoothDefiningFunction (m + 1) a (z + t • v)) 0 0 := by
    intro v
    have hcomp := hasDerivAt_ray_fderiv hdiff v
    rw [hfd_zero, zero_apply] at hcomp
    exact hcomp
  by_cases hcase1 : ∃ k : Fin m, u k ≠ 0 ∧ z k.castSucc ≠ 0
  · obtain ⟨k₀, huk₀, hzk₀⟩ := hcase1
    let v : EuclideanSpace ℂ (Fin (m + 1)) := coordRay z k₀.castSucc
    let cLast : ℝ := (‖z (Fin.last m)‖ ^ 2 + 1) ^ a
    let r₀ : ℝ := ‖z k₀.castSucc‖ ^ 2
    let rLast : ℝ := ‖z (Fin.last m)‖ ^ 2
    have hfun_eq : (fun t : ℝ ↦ smoothDefiningFunction (m + 1) a (z + t • v)) =
        fun t ↦ (∑ k ∈ Finset.univ.erase k₀, (u k) ^ N) +
          (cLast * ((1 + t) ^ 2 * r₀ - rLast)) ^ N - (3 / 2 : ℝ) ^ N := by
      ext t
      rw [smoothDefiningFunction_succ_apply]
      have hlast_eq : (z + t • v) (Fin.last m) = z (Fin.last m) :=
        ray_apply_of_ne z (Fin.castSucc_lt_last k₀).ne' t
      rw [← Finset.sum_erase_add _ _ (Finset.mem_univ k₀)]
      congr 1
      congr 1
      · refine Finset.sum_congr rfl fun k hk ↦ ?_
        have hkne : k.castSucc ≠ k₀.castSucc := fun h ↦
          (Finset.ne_of_mem_erase hk) (Fin.castSucc_injective m h)
        rw [hlast_eq, ray_apply_of_ne z hkne t]
      · rw [hlast_eq, norm_sq_ray_self z k₀.castSucc t]
    have hφ : HasDerivAt (fun t : ℝ ↦ cLast * ((1 + t) ^ 2 * r₀ - rLast))
        (cLast * (2 * r₀)) 0 := by
      have h1 : HasDerivAt (fun t : ℝ ↦ (1 + t) ^ 2 * r₀ - rLast) (2 * r₀) 0 := by
        simpa using ((((hasDerivAt_id (0 : ℝ)).const_add 1).pow 2).mul_const r₀).sub_const rLast
      simpa using h1.const_mul cLast
    have hφ0 : cLast * ((1 + (0 : ℝ)) ^ 2 * r₀ - rLast) = u k₀ := by
      dsimp [cLast, r₀, rLast, u]
      ring
    have hpow : HasDerivAt
        (fun t : ℝ ↦ (∑ k ∈ Finset.univ.erase k₀, (u k) ^ N) +
          (cLast * ((1 + t) ^ 2 * r₀ - rLast)) ^ N - (3 / 2 : ℝ) ^ N)
        ((N : ℝ) * (u k₀) ^ (N - 1) * (cLast * (2 * r₀))) 0 := by
      have hp := hφ.pow N
      rw [hφ0] at hp
      simpa using (hp.const_add (∑ k ∈ Finset.univ.erase k₀, (u k) ^ N)).sub_const ((3 / 2 : ℝ) ^ N)
    rw [← hfun_eq] at hpow
    have hd_eq : (N : ℝ) * (u k₀) ^ (N - 1) * (cLast * (2 * r₀)) = 0 :=
      hpow.unique (hray_zero v)
    have hr₀_pos : 0 < r₀ := sq_pos_of_pos (norm_pos_iff.mpr hzk₀)
    have hcLast_pos : 0 < cLast := by dsimp [cLast]; positivity
    have hd_ne : (N : ℝ) * (u k₀) ^ (N - 1) * (cLast * (2 * r₀)) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (Nat.cast_ne_zero.mpr hN_pos.ne') (pow_ne_zero _ huk₀))
        (by positivity)
    exact hd_ne hd_eq
  · push Not at hcase1
    obtain ⟨k₀, huk₀⟩ := hex_k₀
    have hzk₀_zero : z k₀.castSucc = 0 := hcase1 k₀ huk₀
    let rLast : ℝ := ‖z (Fin.last m)‖ ^ 2
    have hrLast_pos : 0 < rLast := by
      by_contra! hle
      have hr0 : ‖z (Fin.last m)‖ ^ 2 = 0 := le_antisymm hle (sq_nonneg _)
      apply huk₀
      dsimp [u]
      rw [hzk₀_zero, norm_zero, zero_pow (by decide : 2 ≠ 0), hr0]
      ring
    let v : EuclideanSpace ℂ (Fin (m + 1)) := coordRay z (Fin.last m)
    let s : ℝ → ℝ := fun t ↦ (1 + t) ^ 2 * rLast
    have hs_deriv : HasDerivAt s (2 * rLast) 0 := by
      simpa [s] using (((hasDerivAt_id (0 : ℝ)).const_add 1).pow 2).mul_const rLast
    have hs0 : s 0 = rLast := by simp [s]
    let φ : Fin m → ℝ → ℝ := fun k t ↦ (s t + 1) ^ a * (‖z k.castSucc‖ ^ 2 - s t)
    have hfun_eq : (fun t : ℝ ↦ smoothDefiningFunction (m + 1) a (z + t • v)) =
        fun t ↦ (∑ k : Fin m, (φ k t) ^ N) - (3 / 2 : ℝ) ^ N := by
      ext t
      rw [smoothDefiningFunction_succ_apply]
      congr 1
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [ray_apply_of_ne z (Fin.castSucc_lt_last k).ne t, norm_sq_ray_self z (Fin.last m) t]
    let φ' : Fin m → ℝ := fun k ↦
      (a * (rLast + 1) ^ (a - 1) * (2 * rLast)) * (‖z k.castSucc‖ ^ 2 - rLast) +
        (rLast + 1) ^ a * (-(2 * rLast))
    have hφ_deriv : ∀ k : Fin m, HasDerivAt (φ k) (φ' k) 0 := by
      intro k
      have hs1 : HasDerivAt (fun t : ℝ ↦ s t + 1) (2 * rLast) 0 := hs_deriv.add_const 1
      have hrpow := hs1.rpow_const (p := a) (Or.inl (by rw [hs0]; positivity))
      have hsub : HasDerivAt (fun t : ℝ ↦ ‖z k.castSucc‖ ^ 2 - s t) (-(2 * rLast)) 0 :=
        hs_deriv.const_sub (‖z k.castSucc‖ ^ 2)
      have hmul : HasDerivAt (φ k) _ 0 := hrpow.mul hsub
      convert hmul using 1
      dsimp [φ']
      rw [hs0]
      ring
    have hφ0 : ∀ k : Fin m, φ k 0 = u k := fun k ↦ by simp [φ, hs0, u, rLast]
    let d : Fin m → ℝ := fun k ↦ (N : ℝ) * (u k) ^ (N - 1) * φ' k
    have hsum_deriv : HasDerivAt
        (fun t : ℝ ↦ (∑ k : Fin m, (φ k t) ^ N) - (3 / 2 : ℝ) ^ N)
        (∑ k : Fin m, d k) 0 := by
      have hsum : HasDerivAt (fun t : ℝ ↦ ∑ k : Fin m, (φ k t) ^ N) (∑ k : Fin m, d k) 0 :=
        HasDerivAt.fun_sum fun k _ ↦ by
          have hp := (hφ_deriv k).pow N
          rw [hφ0 k] at hp
          exact hp
      simpa using hsum.sub_const ((3 / 2 : ℝ) ^ N)
    rw [← hfun_eq] at hsum_deriv
    have hd_sum_zero : ∑ k : Fin m, d k = 0 := hsum_deriv.unique (hray_zero v)
    have hN1_ne : N - 1 ≠ 0 := by dsimp [N]; omega
    have hd_pos_of_ne : ∀ k : Fin m, u k ≠ 0 → 0 < d k := by
      intro k huk
      have hzk : z k.castSucc = 0 := hcase1 k huk
      have huk_neg : u k < 0 := by
        dsimp [u]
        rw [hzk, norm_zero, zero_pow (by decide : 2 ≠ 0), zero_sub]
        exact mul_neg_of_pos_of_neg (by positivity) (neg_lt_zero.mpr hrLast_pos)
      have hodd : Odd (N - 1) := ⟨m, by dsimp [N]; omega⟩
      have hu_pow_neg : (u k) ^ (N - 1) < 0 := hodd.pow_neg huk_neg
      have hφ'_neg : φ' k < 0 := by
        dsimp [φ']
        rw [hzk, norm_zero, zero_pow (by decide : 2 ≠ 0), zero_sub]
        have h1 : 0 < (a * (rLast + 1) ^ (a - 1) * (2 * rLast)) * rLast := by positivity
        have h2 : 0 < (rLast + 1) ^ a * (2 * rLast) := by positivity
        linarith
      dsimp only [d]
      rw [mul_assoc]
      exact mul_pos (Nat.cast_pos.mpr hN_pos) (mul_pos_of_neg_of_neg hu_pow_neg hφ'_neg)
    have hd_nonneg : ∀ k : Fin m, 0 ≤ d k := fun k ↦ by
      by_cases huk : u k = 0
      · simp [d, huk, zero_pow hN1_ne]
      · exact (hd_pos_of_ne k huk).le
    have hsum_pos : 0 < ∑ k : Fin m, d k :=
      Finset.sum_pos' (fun k _ ↦ hd_nonneg k)
        ⟨k₀, Finset.mem_univ k₀, hd_pos_of_ne k₀ huk₀⟩
    linarith

/-- For `2 ≤ n` and `0 < a`, the topological frontier of `smoothReinhardtDomain n a` is the exact
zero locus `{z | smoothDefiningFunction n a z = 0}`. -/
theorem frontier_smoothReinhardtDomain_eq {n : ℕ} (hn : 2 ≤ n) {a : ℝ} (ha : 0 < a) :
    frontier (smoothReinhardtDomain n a) = {z | smoothDefiningFunction n a z = 0} := by
  let ρ := smoothDefiningFunction n a
  have hρ_cont : Continuous ρ := (contDiff_smoothDefiningFunction n a).continuous
  have hopen : IsOpen (smoothReinhardtDomain n a) := isOpen_smoothReinhardtDomain n a
  ext z
  rw [frontier, hopen.interior_eq, Set.mem_sdiff, mem_smoothReinhardtDomain_iff, mem_ofPred_eq]
  constructor
  · rintro ⟨hz_cl, hz_not_lt⟩
    have hclosed : IsClosed {w | ρ w ≤ 0} := isClosed_le hρ_cont continuous_const
    have hsub : smoothReinhardtDomain n a ⊆ {w | ρ w ≤ 0} :=
      fun w hw ↦ le_of_lt (mem_smoothReinhardtDomain_iff.mp hw)
    have hle : ρ z ≤ 0 := (hclosed.closure_subset_iff.mpr hsub) hz_cl
    exact le_antisymm hle (not_lt.mp hz_not_lt)
  · intro hz0
    refine ⟨?_, by rw [hz0]; exact lt_irrefl 0⟩
    have hfd_ne : fderiv ℝ ρ z ≠ 0 := fderiv_smoothDefiningFunction_ne_zero hn ha hz0
    obtain ⟨w, hw_ne⟩ : ∃ w, (fderiv ℝ ρ z) w ≠ 0 := by
      by_contra! hall
      exact hfd_ne (ContinuousLinearMap.ext hall)
    let v : EuclideanSpace ℂ (Fin n) := if 0 < (fderiv ℝ ρ z) w then -w else w
    have hv_neg : (fderiv ℝ ρ z) v < 0 := by
      dsimp [v]
      split_ifs with hpos
      · rw [map_neg]
        linarith
      · exact lt_of_le_of_ne (not_lt.mp hpos) hw_ne
    have hdiff : DifferentiableAt ℝ ρ z :=
      (contDiff_smoothDefiningFunction n a).differentiable (by simp) z
    have hslope := (hasDerivAt_ray_fderiv hdiff v).tendsto_slope_zero_right
    have hev_neg : ∀ᶠ t : ℝ in 𝓝[>] 0,
        t⁻¹ • (ρ (z + ((0 : ℝ) + t) • v) - ρ (z + (0 : ℝ) • v)) < 0 :=
      hslope.eventually (isOpen_Iio.mem_nhds hv_neg)
    have hev_mem : ∀ᶠ t : ℝ in 𝓝[>] 0, z + t • v ∈ smoothReinhardtDomain n a := by
      filter_upwards [hev_neg, self_mem_nhdsWithin] with t ht_neg ht_pos
      have ht_pos' : 0 < t := ht_pos
      simp only [zero_add, zero_smul, add_zero, smul_eq_mul] at ht_neg
      have hz0' : ρ z = 0 := hz0
      rw [hz0', sub_zero] at ht_neg
      rw [mem_smoothReinhardtDomain_iff]
      have hmul := mul_neg_of_pos_of_neg ht_pos' ht_neg
      rwa [← mul_assoc, mul_inv_cancel₀ ht_pos'.ne', one_mul] at hmul
    have htend : Tendsto (fun t : ℝ ↦ z + t • v) (𝓝[>] 0) (𝓝 z) := by
      have hcont : Continuous (fun t : ℝ ↦ z + t • v) := by fun_prop
      simpa using hcont.tendsto 0 |>.mono_left nhdsWithin_le_nhds
    exact mem_closure_of_tendsto htend hev_mem

/-- For `2 ≤ n` and `0 < a`, the real Fréchet derivative of `smoothDefiningFunction n a` vanishes
nowhere on `frontier (smoothReinhardtDomain n a)`. -/
theorem fderiv_smoothDefiningFunction_ne_zero_of_mem_frontier {n : ℕ} (hn : 2 ≤ n)
    {a : ℝ} (ha : 0 < a) {z : EuclideanSpace ℂ (Fin n)}
    (hz : z ∈ frontier (smoothReinhardtDomain n a)) :
    fderiv ℝ (smoothDefiningFunction n a) z ≠ 0 := by
  rw [frontier_smoothReinhardtDomain_eq hn ha] at hz
  exact fderiv_smoothDefiningFunction_ne_zero hn ha hz

/-! ### Non-Pseudoconvexity of $D(a)$ via Kontinuitätssatz -/

/-- For `2 ≤ n` and `0 < a`, `reinhardtDomain n a` is not plurisubharmonically convex
(`Complex.IsPshConvex`). -/
theorem not_isPshConvex_reinhardtDomain {n : ℕ} (hn : 2 ≤ n) {a : ℝ} (ha : 0 < a) :
    ¬ Complex.IsPshConvex (reinhardtDomain n a) := by
  intro hpsh
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  have hm : 1 ≤ m := by omega
  have hm_ne : m ≠ 0 := by omega
  let g : ℝ → ℝ := fun s ↦ s ^ 2 - 1 / (s ^ 2 + 1) ^ a
  have hbase_cont : Continuous (fun s : ℝ ↦ s ^ 2 + 1) := by fun_prop
  have hg_cont : Continuous g :=
    (continuous_pow 2).sub
      (continuous_const.div
        (hbase_cont.rpow_const fun s ↦ Or.inl (by positivity))
        (fun s ↦ (Real.rpow_pos_of_pos (by positivity) a).ne'))
  have hg_mono : StrictMonoOn g (Ici 0) := by
    intro s₁ hs₁ s₂ _ hlt
    have hs₁0 : 0 ≤ s₁ := hs₁
    have hsq : s₁ ^ 2 < s₂ ^ 2 := sq_lt_sq' (by linarith) hlt
    have hrpow : (s₁ ^ 2 + 1) ^ a < (s₂ ^ 2 + 1) ^ a :=
      Real.rpow_lt_rpow (by positivity) (by linarith) ha
    have hdiv : 1 / (s₂ ^ 2 + 1) ^ a < 1 / (s₁ ^ 2 + 1) ^ a :=
      one_div_lt_one_div_of_lt (by positivity) hrpow
    dsimp [g]
    linarith
  have hg0 : g 0 < 0 := by
    dsimp [g]
    norm_num
  have hg1 : 0 < g 1 := by
    dsimp [g]
    have htwo : (1 : ℝ) < (2 : ℝ) ^ a := Real.one_lt_rpow one_lt_two ha
    have hdiv : 1 / ((1 : ℝ) ^ 2 + 1) ^ a < 1 := by
      rw [show (1 : ℝ) ^ 2 + 1 = 2 by norm_num, div_lt_one (by positivity)]
      exact htwo
    linarith
  obtain ⟨s₀, hs₀_Icc, hgs₀⟩ := intermediate_value_Icc zero_le_one hg_cont.continuousOn
    ⟨hg0.le, hg1.le⟩
  have hs₀_pos : 0 < s₀ := lt_of_le_of_ne hs₀_Icc.1 fun h ↦ by subst h; linarith
  let Φ : ℝ × ℂ → EuclideanSpace ℂ (Fin (m + 1)) := fun q ↦
    WithLp.toLp 2 (fun i : Fin (m + 1) ↦ if i.val = 0 then (q.1 : ℂ) * q.2 else (q.1 : ℂ))
  have hΦ_cont : Continuous Φ :=
    continuous_toLp_of_pi (continuous_pi fun i ↦ by
      by_cases hi : i.val = 0 <;> simp only [hi, ite_true, ite_false] <;> fun_prop)
  let K : Set (EuclideanSpace ℂ (Fin (m + 1))) :=
    Φ '' (Icc 0 s₀ ×ˢ Metric.sphere (0 : ℂ) 1)
  have hKc : IsCompact K :=
    (isCompact_Icc.prod (isCompact_sphere (0 : ℂ) 1)).image hΦ_cont
  have hK_sub : K ⊆ reinhardtDomain (m + 1) a := by
    rintro _ ⟨⟨s, ζ⟩, ⟨hs, hζ⟩, rfl⟩
    rw [mem_sphere_zero_iff_norm] at hζ
    have hnorm : ∀ i : Fin (m + 1), ‖Φ (s, ζ) i‖ = s := fun i ↦ by
      dsimp [Φ]
      split_ifs
      · rw [norm_mul, Complex.norm_of_nonneg hs.1, hζ, mul_one]
      · exact Complex.norm_of_nonneg hs.1
    rw [mem_reinhardtDomain_succ_iff]
    intro k
    rw [hnorm k.castSucc, hnorm (Fin.last m), sub_self, abs_zero]
    positivity
  let p : ℝ → EuclideanSpace ℂ (Fin (m + 1)) := fun s ↦ Φ (s, 0)
  let v : ℝ → EuclideanSpace ℂ (Fin (m + 1)) := fun s ↦
    WithLp.toLp 2 (Pi.single 0 (s : ℂ) : Fin (m + 1) → ℂ)
  have hp_add : ∀ (s : ℝ) (ζ : ℂ), p s + ζ • v s = Φ (s, ζ) := by
    intro s ζ
    ext i
    simp only [p, v, Φ, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    by_cases hi0 : i = 0
    · subst hi0
      simp [mul_comm]
    · have hval : i.val ≠ 0 := fun h ↦ hi0 (Fin.ext h)
      simp [Pi.single_eq_of_ne hi0, hval]
  have hdisc_sub : ∀ s ∈ Ioo 0 s₀, ∀ ζ ∈ closedBall (0 : ℂ) 1,
      Φ (s, ζ) ∈ reinhardtDomain (m + 1) a := by
    intro s hs ζ hζ
    rw [mem_closedBall_zero_iff] at hζ
    have hlast_norm : ‖Φ (s, ζ) (Fin.last m)‖ ^ 2 = s ^ 2 := by
      dsimp [Φ, Fin.last]
      simp only [hm_ne, ↓reduceIte, Complex.norm_of_nonneg hs.1.le]
    have hgs_lt : g s < 0 := hgs₀ ▸ hg_mono (le_of_lt hs.1) hs₀_pos.le hs.2
    have hs_lt : s ^ 2 < 1 / (s ^ 2 + 1) ^ a := sub_lt_zero.mp hgs_lt
    rw [mem_reinhardtDomain_succ_iff]
    intro k
    rw [hlast_norm]
    dsimp [Φ]
    split_ifs with hk0
    · have hζ_sq : ‖(s : ℂ) * ζ‖ ^ 2 ≤ s ^ 2 := by
        rw [norm_mul, Complex.norm_of_nonneg hs.1.le, mul_pow]
        exact mul_le_of_le_one_right (sq_nonneg s) (by nlinarith [norm_nonneg ζ])
      have habs : |‖(s : ℂ) * ζ‖ ^ 2 - s ^ 2| ≤ s ^ 2 := by
        rw [abs_of_nonpos (sub_nonpos.mpr hζ_sq)]
        linarith [sq_nonneg ‖(s : ℂ) * ζ‖]
      exact habs.trans_lt hs_lt
    · rw [Complex.norm_of_nonneg hs.1.le, sub_self, abs_zero]
      positivity
  have hp_mem_hull : ∀ s ∈ Ioo 0 s₀,
      p s ∈ Complex.pshHull (reinhardtDomain (m + 1) a) K := by
    intro s hs
    have hp_in : p s ∈ reinhardtDomain (m + 1) a :=
      hdisc_sub s hs 0 (mem_closedBall_self zero_le_one)
    refine ⟨hp_in, fun u huc hup c hc ↦ ?_⟩
    have hD : (fun ζ : ℂ ↦ p s + ζ • v s) '' closedBall (0 : ℂ) 1 ⊆
        reinhardtDomain (m + 1) a := by
      rintro _ ⟨ζ, hζ, rfl⟩
      dsimp only
      rw [hp_add]
      exact hdisc_sub s hs ζ hζ
    have hM : ∀ θ ∈ Ioc (0 : ℝ) (2 * Real.pi),
        (u (p s + circleMap 0 1 θ • v s) : EReal) ≤ (c : EReal) := by
      intro θ _
      rw [EReal.coe_le_coe_iff, hp_add]
      exact hc _ ⟨(s, circleMap 0 1 θ),
        ⟨Ioo_subset_Icc_self hs, circleMap_mem_sphere 0 zero_le_one θ⟩, rfl⟩
    exact EReal.coe_le_coe_iff.mp (hup.le_of_forall_circle_le hp_in hD hM)
  have hhull_closed : IsClosed (Complex.pshHull (reinhardtDomain (m + 1) a) K) :=
    (hpsh hK_sub hKc).isClosed
  have hp_cont : Continuous p := hΦ_cont.comp (continuous_id.prodMk continuous_const)
  have hs₀_cl : s₀ ∈ closure (Ioo 0 s₀) := by
    rw [closure_Ioo hs₀_pos.ne]
    exact right_mem_Icc.mpr hs₀_pos.le
  have himg_sub : p '' Ioo 0 s₀ ⊆ Complex.pshHull (reinhardtDomain (m + 1) a) K := by
    rintro _ ⟨s, hs, rfl⟩
    exact hp_mem_hull s hs
  have hps₀_cl : p s₀ ∈ closure (Complex.pshHull (reinhardtDomain (m + 1) a) K) :=
    closure_mono himg_sub (image_closure_subset_closure_image hp_cont ⟨s₀, hs₀_cl, rfl⟩)
  have hps₀_in : p s₀ ∈ reinhardtDomain (m + 1) a :=
    Complex.pshHull_subset _ _ (hhull_closed.closure_eq ▸ hps₀_cl)
  rw [mem_reinhardtDomain_succ_iff] at hps₀_in
  have hk0 := hps₀_in ⟨0, hm⟩
  have hp0_zero : p s₀ (⟨0, hm⟩ : Fin m).castSucc = 0 := by simp [p, Φ]
  have hp0_last : ‖p s₀ (Fin.last m)‖ ^ 2 = s₀ ^ 2 := by
    dsimp [p, Φ, Fin.last]
    simp only [hm_ne, ↓reduceIte, Complex.norm_of_nonneg hs₀_pos.le]
  rw [hp0_zero, hp0_last, norm_zero, zero_pow (by decide : 2 ≠ 0), zero_sub, abs_neg,
    abs_of_nonneg (sq_nonneg s₀)] at hk0
  have heq_s₀ : s₀ ^ 2 = 1 / (s₀ ^ 2 + 1) ^ a := sub_eq_zero.mp hgs₀
  linarith

/-- For `2 ≤ n` and `0 < a`, `reinhardtDomain n a` is not pseudoconvex
(`Complex.IsPseudoconvex`). -/
theorem not_isPseudoconvex_reinhardtDomain {n : ℕ} (hn : 2 ≤ n) {a : ℝ} (ha : 0 < a) :
    ¬ Complex.IsPseudoconvex (reinhardtDomain n a) :=
  fun h ↦ not_isPshConvex_reinhardtDomain hn ha h.isPshConvex

/-- For `2 ≤ n` and `0 < a`, `reinhardtDomain n a` is not holomorphically convex
(`Complex.IsHolomorphicallyConvex`). -/
theorem not_isHolomorphicallyConvex_reinhardtDomain {n : ℕ} (hn : 2 ≤ n) {a : ℝ} (ha : 0 < a) :
    ¬ Complex.IsHolomorphicallyConvex (reinhardtDomain n a) :=
  fun h ↦ not_isPshConvex_reinhardtDomain hn ha (h.isPshConvex (isOpen_reinhardtDomain n a))

/-- For `2 ≤ n` and `0 < a`, `reinhardtDomain n a` is not a domain of holomorphy
(`Complex.IsDomainOfHolomorphy`). -/
theorem not_isDomainOfHolomorphy_reinhardtDomain {n : ℕ} (hn : 2 ≤ n) {a : ℝ} (ha : 0 < a) :
    ¬ Complex.IsDomainOfHolomorphy (reinhardtDomain n a) := by
  intro h
  let e : EuclideanSpace ℂ (Fin n) ≃L[ℂ] (Fin n → ℂ) :=
    PiLp.continuousLinearEquiv 2 ℂ (fun _ : Fin n ↦ ℂ)
  have hdom : Complex.IsDomainOfHolomorphy (e '' reinhardtDomain n a) :=
    (Complex.isDomainOfHolomorphy_image_continuousLinearEquiv e).mpr h
  have hhol : Complex.IsHolomorphicallyConvex (reinhardtDomain n a) :=
    (Complex.isHolomorphicallyConvex_image_continuousLinearEquiv e).mp hdom.isHolomorphicallyConvex
  exact not_isHolomorphicallyConvex_reinhardtDomain hn ha hhol

end Papers.arxiv_2602_13732
