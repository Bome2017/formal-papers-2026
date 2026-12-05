module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jacob Kewarth, "Boundary and Interior of
   Root Sets of Power Series", arXiv:2610.36279v1, https://arxiv.org/abs/2610.36279v1. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Analytic.OfScalars
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import PaperLib.Dynamics.IteratedFunctionSystem.Hutchinson

import Mathlib.Analysis.Analytic.ChangeOrigin
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Topology.Bases
import Mathlib.Topology.Compactness.CountablyCompact
import Mathlib.Topology.Constructions
import Mathlib.Topology.Sequences

/-!
# Root Sets of Power Series, Attractors, and Difference Sets

This module establishes the foundational definitions and basic analytic, topological, and
dynamical API for the root set $\mathcal{M}_M$, its relative boundary
$\partial \mathcal{M}_M$ in the open unit disk $\mathbb{D}$, the affine iterated function
systems $f_{s, \lambda}(z) = \lambda z + s$, their attractors $A_{\lambda, M}$, and the
difference sets $D_{\lambda, M} = A_{\lambda, M} - A_{\lambda, M}$.

## Main declarations

- `coeffE`, `digitT`: coefficient alphabet $E_M = [-M, M] \cap \mathbb{Z}$ and digit alphabet
  $T_M = [0, M] \cap \mathbb{Z}$, with $E_M = T_M - T_M$, norm bounds, finiteness, and
  sequential compactness.
- `evalSeries`, `derivSeries`, `coeffPoly`: power series $\sum_{j=0}^\infty p_j z^j$, termwise
  derivative series $\sum_{j=0}^\infty (j+1) p_{j+1} z^j$, polynomial truncations, analyticity
  and differentiability on $\mathbb{D}$, tail/derivative bounds, and symmetries.
- `rootSet`, `boundaryM`: root set $\mathcal{M}_M \subseteq \mathbb{D}$, symmetries, relative
  closedness in $\mathbb{D}$, and relative boundary $\partial \mathcal{M}_M$ in $\mathbb{D}$.
- `ifsMap`, `attractorSet`, `differenceSet`: contracting similarity IFS maps $f_{s, \lambda}$,
  identification of the Hutchinson–Barnsley attractor with $A_{\lambda, M}$, compactness,
  self-similarity, and representation of $D_{\lambda, M}$ by $E_M$-power series.

## Source correspondence

- `Interiorpts.tex` (Introduction and Preliminaries): `coeffE`, `digitT`,
  `coeffE_eq_digitT_sub_digitT`, `evalSeries`, `derivSeries`, `coeffPoly`, `rootSet`,
  `isClosed_preimage_rootSet`, `boundaryM`, `ifsMap`, `attractorSet`,
  `attractor_eq_attractorSet`, `differenceSet`, `mem_differenceSet_iff_evalSeries`.
-/

@[expose] public section

namespace Papers.arxiv_2610_36279

section CoefficientAlphabets

open Set Filter
open scoped Topology

/-- Symmetric integer coefficient alphabet $E_M = \{ -M, \dots, M \} \subseteq \mathbb{Z}$. -/
def coeffE (M : ℕ) : Set ℤ := Set.Icc (-(M : ℤ)) (M : ℤ)
lemma coeffE_def (M : ℕ) : coeffE M = Set.Icc (-(M : ℤ)) (M : ℤ) := rfl
@[simp, grind =]
lemma mem_coeffE_iff {M : ℕ} {p : ℤ} : p ∈ coeffE M ↔ -(M : ℤ) ≤ p ∧ p ≤ M := Set.mem_Icc

/-- Nonnegative digit alphabet $T_M = \{ 0, \dots, M \} \subseteq \mathbb{Z}$. -/
def digitT (M : ℕ) : Set ℤ := Set.Icc 0 (M : ℤ)
lemma digitT_def (M : ℕ) : digitT M = Set.Icc 0 (M : ℤ) := rfl
@[simp, grind =]
lemma mem_digitT_iff {M : ℕ} {b : ℤ} : b ∈ digitT M ↔ 0 ≤ b ∧ b ≤ M := Set.mem_Icc

/-- Zero belongs to `coeffE M` for every $M \in \mathbb{N}$. -/
lemma zero_mem_coeffE (M : ℕ) : (0 : ℤ) ∈ coeffE M := by simp
/-- Zero belongs to `digitT M` for every $M \in \mathbb{N}$. -/
lemma zero_mem_digitT (M : ℕ) : (0 : ℤ) ∈ digitT M := by simp

/-- One belongs to `digitT M` whenever $1 \le M$. -/
lemma one_mem_digitT {M : ℕ} (hM : 1 ≤ M) : (1 : ℤ) ∈ digitT M := by
  simp only [mem_digitT_iff, zero_le_one, true_and]; exact_mod_cast hM

/-- One belongs to `coeffE M` whenever $1 \le M$. -/
lemma one_mem_coeffE {M : ℕ} (hM : 1 ≤ M) : (1 : ℤ) ∈ coeffE M := by
  simp only [mem_coeffE_iff]; omega

/-- The coefficient alphabet $E_M$ is closed under negation. -/
lemma neg_mem_coeffE {M : ℕ} {p : ℤ} (hp : p ∈ coeffE M) : -p ∈ coeffE M := by
  rw [mem_coeffE_iff] at hp ⊢; omega

/-- Every digit in $T_M$ belongs to $E_M$. -/
lemma digitT_subset_coeffE (M : ℕ) : digitT M ⊆ coeffE M := fun b hb ↦ by
  rw [mem_digitT_iff] at hb; rw [mem_coeffE_iff]; omega

/-- Difference representation $T_M - T_M = E_M$. -/
theorem coeffE_eq_digitT_sub_digitT (M : ℕ) :
    Set.image2 (· - ·) (digitT M) (digitT M) = coeffE M := by
  ext x; simp only [Set.mem_image2, mem_digitT_iff, mem_coeffE_iff]
  constructor
  · rintro ⟨a, ⟨ha0, haM⟩, b, ⟨hb0, hbM⟩, rfl⟩; omega
  · intro ⟨hx0, hxM⟩
    by_cases hx : 0 ≤ x
    · exact ⟨x, ⟨hx, hxM⟩, 0, ⟨le_rfl, Int.natCast_nonneg M⟩, sub_zero x⟩
    · exact ⟨0, ⟨le_rfl, Int.natCast_nonneg M⟩, -x, ⟨by omega, by omega⟩, by ring⟩

/-- Monotonicity of $E_M$ in the parameter $M$. -/
theorem coeffE_mono {M₁ M₂ : ℕ} (h : M₁ ≤ M₂) : coeffE M₁ ⊆ coeffE M₂ := fun p hp ↦ by
  rw [mem_coeffE_iff] at hp ⊢; omega

/-- Integer absolute value bound $|p| \le M$ for $p \in E_M$. -/
theorem abs_int_le_of_mem_coeffE {M : ℕ} {p : ℤ} (hp : p ∈ coeffE M) : |p| ≤ (M : ℤ) :=
  abs_le.mpr (mem_coeffE_iff.mp hp)

/-- Complex norm bound $\|(p : \mathbb{C})\| \le M$ for $p \in E_M$. -/
theorem norm_int_le_of_mem_coeffE {M : ℕ} {p : ℤ} (hp : p ∈ coeffE M) : ‖(p : ℂ)‖ ≤ (M : ℝ) := by
  rw [Complex.norm_intCast]; exact_mod_cast abs_int_le_of_mem_coeffE hp

/-- Complex norm bound $\|(b : \mathbb{C})\| \le M$ for $b \in T_M$. -/
theorem norm_int_le_of_mem_digitT {M : ℕ} {b : ℤ} (hb : b ∈ digitT M) : ‖(b : ℂ)‖ ≤ (M : ℝ) :=
  norm_int_le_of_mem_coeffE (digitT_subset_coeffE M hb)

/-- Finiteness of the symmetric coefficient alphabet $E_M$. -/
theorem finite_coeffE (M : ℕ) : (coeffE M).Finite := Set.finite_Icc (-(M : ℤ)) (M : ℤ)
/-- Finiteness of the digit alphabet $T_M$. -/
theorem finite_digitT (M : ℕ) : (digitT M).Finite := Set.finite_Icc 0 (M : ℤ)

/-- Tychonoff compactness of the sequence space $\mathbb{N} \to E_M$. -/
theorem compactSpace_coeffE_seq (M : ℕ) : CompactSpace (ℕ → coeffE M) := by
  have : Finite (coeffE M) := (finite_coeffE M).to_subtype; infer_instance

/-- Tychonoff compactness of the sequence space $\mathbb{N} \to T_M$. -/
theorem compactSpace_digitT_seq (M : ℕ) : CompactSpace (ℕ → digitT M) := by
  have : Finite (digitT M) := (finite_digitT M).to_subtype; infer_instance

/-- Sequential compactness of coefficient sequences in $E_M$: every sequence in $\mathbb{N} \to
E_M$ admits a subsequence eventually equal to a limit sequence at every coordinate $j$. -/
theorem exists_subseq_eq_of_mem_coeffE {M : ℕ} {p : ℕ → ℕ → ℤ} (hp : ∀ n j, p n j ∈ coeffE M) :
    ∃ q : ℕ → ℤ, (∀ j, q j ∈ coeffE M) ∧
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ j, ∀ᶠ n in Filter.atTop, p (φ n) j = q j := by
  have hcomp : CompactSpace (ℕ → coeffE M) := compactSpace_coeffE_seq M
  have hfc : FirstCountableTopology (ℕ → coeffE M) := inferInstance
  let x : ℕ → ℕ → coeffE M := fun n j ↦ ⟨p n j, hp n j⟩
  obtain ⟨q', φ, hφ_mono, hφ_tend⟩ := SeqCompactSpace.tendsto_subseq x
  refine ⟨fun j ↦ (q' j : ℤ), fun j ↦ (q' j).2, φ, hφ_mono, fun j ↦ ?_⟩
  have hj := (continuous_apply j).continuousAt.tendsto.comp hφ_tend
  rw [nhds_discrete, Filter.tendsto_pure] at hj
  exact hj.mono fun n hn ↦ congr_arg Subtype.val hn

/-- Sequential compactness for sequences with $p_n(0) = 1$ and $p_n(j) \in E_M$ for $j \ge 1$. -/
theorem exists_subseq_eq_of_one_le_mem_coeffE {M : ℕ} {p : ℕ → ℕ → ℤ}
    (hp0 : ∀ n, p n 0 = 1) (hp : ∀ n j, 1 ≤ j → p n j ∈ coeffE M) :
    ∃ q : ℕ → ℤ, q 0 = 1 ∧ (∀ j, 1 ≤ j → q j ∈ coeffE M) ∧
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ j, ∀ᶠ n in Filter.atTop, p (φ n) j = q j := by
  let p' : ℕ → ℕ → ℤ := fun n j ↦ if j = 0 then 0 else p n j
  obtain ⟨q', hq'mem, φ, hφ_mono, hφ_ev⟩ := exists_subseq_eq_of_mem_coeffE (M := M) (p := p')
    fun n j ↦ by cases j with | zero => simp [p'] | succ k => simp [p', hp n (k + 1) (by omega)]
  refine ⟨fun j ↦ if j = 0 then 1 else q' j, rfl, fun j hj ↦ ?_, φ, hφ_mono, fun j ↦ ?_⟩
  · simp [Nat.ne_of_gt hj, hq'mem j]
  · cases j with
    | zero => simp [hp0]
    | succ k => filter_upwards [hφ_ev (k + 1)] with n hn; simpa [p'] using hn

end CoefficientAlphabets

section PowerSeriesAndPolynomials

open Filter
open scoped NNReal ENNReal Topology Polynomial

/-- Power series evaluation $\sum_{j=0}^\infty p_j z^j$ for $p : \mathbb{N} \to \mathbb{Z}$. -/
noncomputable def evalSeries (p : ℕ → ℤ) (z : ℂ) : ℂ := ∑' j : ℕ, (p j : ℂ) * z ^ j
lemma evalSeries_def (p : ℕ → ℤ) (z : ℂ) :
    evalSeries p z = ∑' j : ℕ, (p j : ℂ) * z ^ j := rfl

/-- Formal termwise derivative series $\sum_{j=0}^\infty (j + 1) p_{j+1} z^j$ of `evalSeries p`. -/
noncomputable def derivSeries (p : ℕ → ℤ) (z : ℂ) : ℂ :=
  ∑' j : ℕ, ((j + 1 : ℕ) : ℂ) * (p (j + 1) : ℂ) * z ^ j
lemma derivSeries_def (p : ℕ → ℤ) (z : ℂ) :
    derivSeries p z = ∑' j : ℕ, ((j + 1 : ℕ) : ℂ) * (p (j + 1) : ℂ) * z ^ j := rfl

/-- Evaluation of `evalSeries p` at $z = 0$ equals $p_0$. -/
@[simp] lemma evalSeries_zero (p : ℕ → ℤ) : evalSeries p 0 = (p 0 : ℂ) := by
  rw [evalSeries_def, tsum_eq_single 0 (fun j hj ↦ by rw [zero_pow hj, mul_zero]),
    pow_zero, mul_one]

/-- Any integer sequence belonging to $E_M$ from index $N$ onward is uniformly bounded. -/
lemma exists_bound_of_from_mem_coeffE {M N : ℕ} {p : ℕ → ℤ}
    (hp : ∀ j, N ≤ j → p j ∈ coeffE M) : ∃ C : ℝ, ∀ j, ‖(p j : ℂ)‖ ≤ C := by
  refine ⟨∑ i ∈ Finset.range N, ‖(p i : ℂ)‖ + (M : ℝ), fun j ↦ ?_⟩
  by_cases hj : j < N
  · have := Finset.single_le_sum (f := fun i ↦ ‖(p i : ℂ)‖) (fun _ _ ↦ norm_nonneg _)
      (Finset.mem_range.mpr hj)
    linarith [Nat.cast_nonneg (α := ℝ) M]
  · have : 0 ≤ ∑ i ∈ Finset.range N, ‖(p i : ℂ)‖ := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
    linarith [norm_int_le_of_mem_coeffE (hp j (Nat.le_of_not_lt hj))]

/-- Any integer sequence belonging to $E_M$ for $j \ge 1$ is uniformly bounded. -/
lemma exists_bound_of_one_le_mem_coeffE {M : ℕ} {p : ℕ → ℤ}
    (hp : ∀ j, 1 ≤ j → p j ∈ coeffE M) : ∃ C : ℝ, ∀ j, ‖(p j : ℂ)‖ ≤ C :=
  exists_bound_of_from_mem_coeffE hp

private lemma summable_add_one_mul_pow {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Summable (fun j : ℕ ↦ ((j : ℝ) + 1) * r ^ j) := by
  have hrn : ‖r‖ < 1 := by simpa [Real.norm_eq_abs, abs_of_nonneg hr0] using hr1
  exact ((hasSum_coe_mul_geometric_of_norm_lt_one hrn).summable.add
    (summable_geometric_of_lt_one hr0 hr1)).congr fun j : ℕ ↦ by ring

private lemma tsum_add_one_mul_pow_of_lt_one {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    ∑' j : ℕ, ((j : ℝ) + 1) * r ^ j = 1 / (1 - r) ^ 2 := by
  have hrn : ‖r‖ < 1 := by simpa [Real.norm_eq_abs, abs_of_nonneg hr0] using hr1
  rw [show (fun j : ℕ ↦ ((j : ℝ) + 1) * r ^ j) = fun j : ℕ ↦ (j : ℝ) * r ^ j + r ^ j from
      funext fun j ↦ by ring,
    (hasSum_coe_mul_geometric_of_norm_lt_one hrn).summable.tsum_add
      (summable_geometric_of_lt_one hr0 hr1),
    tsum_coe_mul_geometric_of_norm_lt_one hrn, tsum_geometric_of_lt_one hr0 hr1, inv_eq_one_div]
  have hne : 1 - r ≠ 0 := sub_ne_zero.mpr hr1.ne'; field_simp [hne]; ring

private lemma summable_add_one_mul_add_two_mul_pow {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Summable (fun j : ℕ ↦ ((j : ℝ) + 1) * ((j : ℝ) + 2) * r ^ j) := by
  have hrn : ‖r‖ < 1 := by simpa [Real.norm_eq_abs, abs_of_nonneg hr0] using hr1
  exact (((hasSum_sq_mul_geometric_of_norm_lt_one hrn).summable.add
    ((hasSum_coe_mul_geometric_of_norm_lt_one hrn).summable.mul_left 3)).add
    ((summable_geometric_of_lt_one hr0 hr1).mul_left 2)).congr fun j : ℕ ↦ by ring

private lemma tsum_add_one_mul_add_two_mul_pow_of_lt_one {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    ∑' j : ℕ, ((j : ℝ) + 1) * ((j : ℝ) + 2) * r ^ j = 2 / (1 - r) ^ 3 := by
  have hrn : ‖r‖ < 1 := by simpa [Real.norm_eq_abs, abs_of_nonneg hr0] using hr1
  rw [show (fun j : ℕ ↦ ((j : ℝ) + 1) * ((j : ℝ) + 2) * r ^ j) =
      fun j : ℕ ↦ (j : ℝ) ^ 2 * r ^ j + 3 * ((j : ℝ) * r ^ j) + 2 * r ^ j from
      funext fun j ↦ by ring,
    (((hasSum_sq_mul_geometric_of_norm_lt_one hrn).add
      ((hasSum_coe_mul_geometric_of_norm_lt_one hrn).mul_left 3)).add
      ((summable_geometric_of_lt_one hr0 hr1).hasSum.mul_left 2)).tsum_eq,
    tsum_geometric_of_lt_one hr0 hr1, inv_eq_one_div]
  have hne : 1 - r ≠ 0 := sub_ne_zero.mpr hr1.ne'; field_simp [hne]; ring

/-- Absolute summability of `evalSeries p` on $\mathbb{D}$ when $p$ is bounded. -/
theorem summable_norm_evalSeries {p : ℕ → ℤ} {C : ℝ} (hp : ∀ j, ‖(p j : ℂ)‖ ≤ C)
    {z : ℂ} (hz : ‖z‖ < 1) : Summable (fun j : ℕ ↦ ‖(p j : ℂ) * z ^ j‖) :=
  ((summable_geometric_of_lt_one (norm_nonneg z) hz).mul_left C).of_nonneg_of_le
    (fun _ ↦ norm_nonneg _) fun j ↦ by
      rw [norm_mul, norm_pow]; exact mul_le_mul_of_nonneg_right (hp j) (by positivity)
/-- Summability of `evalSeries p` on $\mathbb{D}$ when $p$ is bounded. -/
theorem summable_evalSeries {p : ℕ → ℤ} {C : ℝ} (hp : ∀ j, ‖(p j : ℂ)‖ ≤ C)
    {z : ℂ} (hz : ‖z‖ < 1) : Summable (fun j : ℕ ↦ (p j : ℂ) * z ^ j) :=
  (summable_norm_evalSeries hp hz).of_norm
/-- `HasSum` witness for `evalSeries p z` on $\mathbb{D}$. -/
theorem hasSum_evalSeries {p : ℕ → ℤ} {C : ℝ} (hp : ∀ j, ‖(p j : ℂ)‖ ≤ C)
    {z : ℂ} (hz : ‖z‖ < 1) : HasSum (fun j : ℕ ↦ (p j : ℂ) * z ^ j) (evalSeries p z) :=
  (summable_evalSeries hp hz).hasSum

/-- Absolute summability of `derivSeries p` on $\mathbb{D}$ when $p$ is bounded. -/
theorem summable_norm_derivSeries {p : ℕ → ℤ} {C : ℝ} (hp : ∀ j, ‖(p j : ℂ)‖ ≤ C)
    {z : ℂ} (hz : ‖z‖ < 1) :
    Summable (fun j : ℕ ↦ ‖((j + 1 : ℕ) : ℂ) * (p (j + 1) : ℂ) * z ^ j‖) :=
  ((summable_add_one_mul_pow (norm_nonneg z) hz).mul_left C).of_nonneg_of_le
    (fun _ ↦ norm_nonneg _) fun j ↦ by
      rw [norm_mul, norm_mul, Complex.norm_natCast, norm_pow]
      calc ((j + 1 : ℕ) : ℝ) * ‖(p (j + 1) : ℂ)‖ * ‖z‖ ^ j ≤ ((j : ℝ) + 1) * C * ‖z‖ ^ j := by
            push_cast; have := hp (j + 1); gcongr
        _ = C * (((j : ℝ) + 1) * ‖z‖ ^ j) := by ring
/-- Summability of `derivSeries p` on $\mathbb{D}$ when $p$ is bounded. -/
theorem summable_derivSeries {p : ℕ → ℤ} {C : ℝ} (hp : ∀ j, ‖(p j : ℂ)‖ ≤ C)
    {z : ℂ} (hz : ‖z‖ < 1) :
    Summable (fun j : ℕ ↦ ((j + 1 : ℕ) : ℂ) * (p (j + 1) : ℂ) * z ^ j) :=
  (summable_norm_derivSeries hp hz).of_norm
/-- `HasSum` witness for `derivSeries p z` on $\mathbb{D}$. -/
theorem hasSum_derivSeries {p : ℕ → ℤ} {C : ℝ} (hp : ∀ j, ‖(p j : ℂ)‖ ≤ C)
    {z : ℂ} (hz : ‖z‖ < 1) :
    HasSum (fun j : ℕ ↦ ((j + 1 : ℕ) : ℂ) * (p (j + 1) : ℂ) * z ^ j) (derivSeries p z) :=
  (summable_derivSeries hp hz).hasSum

private lemma sum_ofScalars_eq (c : ℕ → ℂ) (z : ℂ) :
    (FormalMultilinearSeries.ofScalars ℂ c).sum z = ∑' j : ℕ, c j * z ^ j := by
  simp only [FormalMultilinearSeries.sum, FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul]

private lemma hasDerivAt_ofScalars {c : ℕ → ℂ}
    (hrad : (1 : ℝ≥0∞) ≤ (FormalMultilinearSeries.ofScalars ℂ c).radius)
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    HasDerivAt (fun w ↦ ∑' j : ℕ, c j * w ^ j)
      (∑' j : ℕ, ((j + 1 : ℕ) : ℂ) * c (j + 1) * z ^ j) z := by
  let q := FormalMultilinearSeries.ofScalars ℂ c
  have hzeb : z ∈ Metric.eball (0 : ℂ) (1 : ℝ≥0) := by rwa [Metric.eball_coe]
  have hznorm : ‖z‖ₑ < q.radius :=
    (by simpa [Metric.mem_eball, edist_zero_right] using hzeb : ‖z‖ₑ < 1).trans_le hrad
  have hfderiv := (q.hasFDerivAt_sum hznorm).hasDerivAt
  rw [show q.sum = fun w ↦ ∑' j : ℕ, c j * w ^ j from funext (sum_ofScalars_eq c)] at hfderiv
  have hsum := q.derivSeries.summable (by
    simpa [Metric.mem_eball, edist_zero_right] using
      hznorm.trans_le q.radius_le_radius_derivSeries)
  have hval : q.derivSeries.sum z 1 = ∑' j : ℕ, ((j + 1 : ℕ) : ℂ) * c (j + 1) * z ^ j := by
    change (ContinuousLinearMap.apply ℂ ℂ (1 : ℂ)) (∑' j : ℕ, q.derivSeries j (fun _ ↦ z)) = _
    rw [(ContinuousLinearMap.apply ℂ ℂ (1 : ℂ)).map_tsum hsum]
    refine tsum_congr fun j ↦ ?_
    have hz_smul : (fun _ : Fin j ↦ z) = fun _ : Fin j ↦ z • (1 : ℂ) := by ext; simp
    change q.derivSeries j (fun _ : Fin j ↦ z) 1 = _
    rw [hz_smul, ContinuousMultilinearMap.map_smul_univ, Finset.prod_const, Finset.card_fin]
    simp only [smul_apply, smul_eq_mul, q.derivSeries_apply_diag j 1]; simp [q, nsmul_eq_mul]; ring
  rwa [hval] at hfderiv

private lemma one_le_radius_ofScalars_eval {p : ℕ → ℤ} {C : ℝ} (hp : ∀ j, ‖(p j : ℂ)‖ ≤ C) :
    (1 : ℝ≥0∞) ≤ (FormalMultilinearSeries.ofScalars ℂ fun j ↦ (p j : ℂ)).radius :=
  FormalMultilinearSeries.le_radius_of_bound _ C (r := 1) fun n ↦ by
    simpa [FormalMultilinearSeries.ofScalars_norm] using hp n

private lemma one_le_radius_ofScalars_deriv {p : ℕ → ℤ} {C : ℝ} (hp : ∀ j, ‖(p j : ℂ)‖ ≤ C) :
    (1 : ℝ≥0∞) ≤ (FormalMultilinearSeries.ofScalars ℂ fun j ↦
      ((j + 1 : ℕ) : ℂ) * (p (j + 1) : ℂ)).radius := by
  let q' := FormalMultilinearSeries.ofScalars ℂ fun j ↦ ((j + 1 : ℕ) : ℂ) * (p (j + 1) : ℂ)
  refine ENNReal.le_of_forall_nnreal_lt fun r' hr' ↦ q'.le_radius_of_summable ?_
  have hr'lt : (r' : ℝ) < 1 := by exact_mod_cast hr'
  refine ((summable_add_one_mul_pow r'.coe_nonneg hr'lt).mul_left C).of_nonneg_of_le
    (fun _ ↦ by positivity) fun n ↦ ?_
  rw [FormalMultilinearSeries.ofScalars_norm, norm_mul, Complex.norm_natCast]
  calc ((n + 1 : ℕ) : ℝ) * ‖(p (n + 1) : ℂ)‖ * (r' : ℝ) ^ n ≤ ((n : ℝ) + 1) * C * (r' : ℝ) ^ n := by
        push_cast; have := hp (n + 1); gcongr
    _ = C * (((n : ℝ) + 1) * (r' : ℝ) ^ n) := by ring

private lemma hasFPowerSeriesOnBall_ofScalars_one {c : ℕ → ℂ} {f : ℂ → ℂ}
    (hsum : ∀ z, (FormalMultilinearSeries.ofScalars ℂ c).sum z = f z)
    (hrad : (1 : ℝ≥0∞) ≤ (FormalMultilinearSeries.ofScalars ℂ c).radius) :
    HasFPowerSeriesOnBall f (FormalMultilinearSeries.ofScalars ℂ c) 0 1 := by
  have hball := ((FormalMultilinearSeries.ofScalars ℂ c).hasFPowerSeriesOnBall
    (zero_lt_one.trans_le hrad)).mono zero_lt_one hrad
  rwa [show (FormalMultilinearSeries.ofScalars ℂ c).sum = f from funext hsum] at hball

private lemma eball_one_eq_ball_one : Metric.eball (0 : ℂ) 1 = Metric.ball (0 : ℂ) 1 := by
  simpa using (Metric.eball_coe (x := (0 : ℂ)) (ε := (1 : ℝ≥0)))

/-- Power series representation of `evalSeries p` on the open unit disk. -/
theorem hasFPowerSeriesOnBall_evalSeries {p : ℕ → ℤ} {C : ℝ} (hp : ∀ j, ‖(p j : ℂ)‖ ≤ C) :
    HasFPowerSeriesOnBall (evalSeries p)
      (FormalMultilinearSeries.ofScalars ℂ fun j ↦ (p j : ℂ)) 0 1 :=
  hasFPowerSeriesOnBall_ofScalars_one (sum_ofScalars_eq _) (one_le_radius_ofScalars_eval hp)
/-- Power series representation of `derivSeries p` on the open unit disk. -/
theorem hasFPowerSeriesOnBall_derivSeries {p : ℕ → ℤ} {C : ℝ} (hp : ∀ j, ‖(p j : ℂ)‖ ≤ C) :
    HasFPowerSeriesOnBall (derivSeries p)
      (FormalMultilinearSeries.ofScalars ℂ fun j ↦ ((j + 1 : ℕ) : ℂ) * (p (j + 1) : ℂ)) 0 1 :=
  hasFPowerSeriesOnBall_ofScalars_one (sum_ofScalars_eq _) (one_le_radius_ofScalars_deriv hp)

/-- `evalSeries p` is complex-analytic on the open unit disk $\mathbb{D}$. -/
theorem analyticOnNhd_evalSeries {p : ℕ → ℤ} {C : ℝ} (hp : ∀ j, ‖(p j : ℂ)‖ ≤ C) :
    AnalyticOnNhd ℂ (evalSeries p) (Metric.ball 0 1) :=
  eball_one_eq_ball_one ▸ (hasFPowerSeriesOnBall_evalSeries hp).analyticOnNhd
/-- `evalSeries p` is complex-differentiable on $\mathbb{D}$. -/
theorem differentiableOn_evalSeries {p : ℕ → ℤ} {C : ℝ} (hp : ∀ j, ‖(p j : ℂ)‖ ≤ C) :
    DifferentiableOn ℂ (evalSeries p) (Metric.ball 0 1) :=
  (analyticOnNhd_evalSeries hp).differentiableOn
/-- `evalSeries p` is continuous on $\mathbb{D}$. -/
theorem continuousOn_evalSeries {p : ℕ → ℤ} {C : ℝ} (hp : ∀ j, ‖(p j : ℂ)‖ ≤ C) :
    ContinuousOn (evalSeries p) (Metric.ball 0 1) :=
  (analyticOnNhd_evalSeries hp).continuousOn

/-- Term-by-term complex derivative of `evalSeries p` at any $z \in \mathbb{D}$. -/
theorem hasDerivAt_evalSeries {p : ℕ → ℤ} {C : ℝ} (hp : ∀ j, ‖(p j : ℂ)‖ ≤ C)
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) : HasDerivAt (evalSeries p) (derivSeries p z) z :=
  hasDerivAt_ofScalars (one_le_radius_ofScalars_eval hp) hz
/-- Explicit formula `deriv (evalSeries p) z = derivSeries p z` on $\mathbb{D}$. -/
theorem deriv_evalSeries_eq {p : ℕ → ℤ} {C : ℝ} (hp : ∀ j, ‖(p j : ℂ)‖ ≤ C)
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) : deriv (evalSeries p) z = derivSeries p z :=
  (hasDerivAt_evalSeries hp hz).deriv

/-- `derivSeries p` is complex-analytic on $\mathbb{D}$. -/
theorem analyticOnNhd_derivSeries {p : ℕ → ℤ} {C : ℝ} (hp : ∀ j, ‖(p j : ℂ)‖ ≤ C) :
    AnalyticOnNhd ℂ (derivSeries p) (Metric.ball 0 1) :=
  eball_one_eq_ball_one ▸ (hasFPowerSeriesOnBall_derivSeries hp).analyticOnNhd
/-- `derivSeries p` is complex-differentiable on $\mathbb{D}$. -/
theorem differentiableOn_derivSeries {p : ℕ → ℤ} {C : ℝ} (hp : ∀ j, ‖(p j : ℂ)‖ ≤ C) :
    DifferentiableOn ℂ (derivSeries p) (Metric.ball 0 1) :=
  (analyticOnNhd_derivSeries hp).differentiableOn
/-- `derivSeries p` is continuous on $\mathbb{D}$. -/
theorem continuousOn_derivSeries {p : ℕ → ℤ} {C : ℝ} (hp : ∀ j, ‖(p j : ℂ)‖ ≤ C) :
    ContinuousOn (derivSeries p) (Metric.ball 0 1) :=
  (analyticOnNhd_derivSeries hp).continuousOn

/-- Splitting off the constant term of `evalSeries p`. -/
theorem evalSeries_eq_add_tsum {p : ℕ → ℤ} {C : ℝ} (hp : ∀ j, ‖(p j : ℂ)‖ ≤ C)
    {z : ℂ} (hz : ‖z‖ < 1) :
    evalSeries p z = (p 0 : ℂ) + ∑' j : ℕ, (p (j + 1) : ℂ) * z ^ (j + 1) := by
  rw [evalSeries_def, (summable_evalSeries hp hz).tsum_eq_zero_add, pow_zero, mul_one]

/-- Conjugation equivariance of `evalSeries`. -/
theorem evalSeries_conj (p : ℕ → ℤ) (z : ℂ) :
    evalSeries p (starRingEnd ℂ z) = starRingEnd ℂ (evalSeries p z) := by
  simp only [evalSeries_def, Complex.conj_tsum, map_mul, map_pow, map_intCast]
/-- Conjugation equivariance of `derivSeries`. -/
theorem derivSeries_conj (p : ℕ → ℤ) (z : ℂ) :
    derivSeries p (starRingEnd ℂ z) = starRingEnd ℂ (derivSeries p z) := by
  simp only [derivSeries_def, Complex.conj_tsum, map_mul, map_pow, map_natCast, map_intCast]

/-- Sign-reflection invariance of `evalSeries`. -/
theorem evalSeries_neg (p : ℕ → ℤ) (z : ℂ) :
    evalSeries (fun j ↦ (-1) ^ j * p j) (-z) = evalSeries p z := by
  simp only [evalSeries_def]; refine tsum_congr fun j ↦ ?_; push_cast
  calc (-1 : ℂ) ^ j * (p j : ℂ) * (-z) ^ j = ((-1 : ℂ) * (-z)) ^ j * (p j : ℂ) := by
        rw [mul_pow]; ring
    _ = (p j : ℂ) * z ^ j := by simp [mul_comm]

/-- Uniform bound $\|P(z)\| \le M / (1 - r)$ for $\|z\| \le r < 1$ and $p_j \in E_M$. -/
theorem norm_evalSeries_le {M : ℕ} {p : ℕ → ℤ} (hp : ∀ j, p j ∈ coeffE M)
    {z : ℂ} {r : ℝ} (hz : ‖z‖ ≤ r) (hr : r < 1) : ‖evalSeries p z‖ ≤ (M : ℝ) / (1 - r) := by
  have hr0 : 0 ≤ r := (norm_nonneg z).trans hz
  have hpC : ∀ j, ‖(p j : ℂ)‖ ≤ (M : ℝ) := fun j ↦ norm_int_le_of_mem_coeffE (hp j)
  have hns := summable_norm_evalSeries hpC (hz.trans_lt hr)
  refine (norm_tsum_le_tsum_norm hns).trans ((hns.tsum_le_tsum (fun j ↦ by
    rw [norm_mul, norm_pow]; have := hpC j; gcongr)
    ((summable_geometric_of_lt_one hr0 hr).mul_left (M : ℝ))).trans
    (by rw [tsum_mul_left, tsum_geometric_of_lt_one hr0 hr, div_eq_mul_inv]))

/-- Tail bound for `evalSeries p` after degree $N$ when $p_j \in E_M$ for all $j \ge N + 1$. -/
theorem norm_evalSeries_tail_le {M N : ℕ} {p : ℕ → ℤ}
    (hp : ∀ j, N + 1 ≤ j → p j ∈ coeffE M) {z : ℂ} (hz : ‖z‖ < 1) :
    ‖evalSeries p z - ∑ j ∈ Finset.range (N + 1), (p j : ℂ) * z ^ j‖ ≤
      (M : ℝ) * ‖z‖ ^ (N + 1) / (1 - ‖z‖) := by
  obtain ⟨C, hpC⟩ := exists_bound_of_from_mem_coeffE hp
  rw [show evalSeries p z - ∑ j ∈ Finset.range (N + 1), (p j : ℂ) * z ^ j =
      ∑' k : ℕ, (p (k + (N + 1)) : ℂ) * z ^ (k + (N + 1)) by
    rw [evalSeries_def, ← (summable_evalSeries hpC hz).sum_add_tsum_nat_add (N + 1)]; ring]
  have hsn := (summable_nat_add_iff (N + 1)).mpr (summable_norm_evalSeries hpC hz)
  refine (norm_tsum_le_tsum_norm hsn).trans ((hsn.tsum_le_tsum (fun k ↦ ?_)
    ((summable_geometric_of_lt_one (norm_nonneg z) hz).mul_left ((M : ℝ) * ‖z‖ ^ (N + 1)))).trans
    (by rw [tsum_mul_left, tsum_geometric_of_lt_one (norm_nonneg z) hz, div_eq_mul_inv]))
  rw [norm_mul, norm_pow, pow_add, mul_comm (‖z‖ ^ k), ← mul_assoc]
  have hpk := norm_int_le_of_mem_coeffE (hp (k + (N + 1)) (Nat.le_add_left (N + 1) k))
  gcongr

/-- Uniform bound $\|P'(z)\| \le M / (1 - r)^2$ for $\|z\| \le r < 1$ and $p_j \in E_M$ for
$j \ge 1$. -/
theorem norm_derivSeries_le {M : ℕ} {p : ℕ → ℤ} (hp : ∀ j, 1 ≤ j → p j ∈ coeffE M)
    {z : ℂ} {r : ℝ} (hz : ‖z‖ ≤ r) (hr : r < 1) : ‖derivSeries p z‖ ≤ (M : ℝ) / (1 - r) ^ 2 := by
  have hr0 : 0 ≤ r := (norm_nonneg z).trans hz
  obtain ⟨C, hpC⟩ := exists_bound_of_one_le_mem_coeffE hp
  have hns := summable_norm_derivSeries hpC (hz.trans_lt hr)
  refine (norm_tsum_le_tsum_norm hns).trans ((hns.tsum_le_tsum (fun j ↦ ?_)
    ((summable_add_one_mul_pow hr0 hr).mul_left (M : ℝ))).trans
    (by rw [tsum_mul_left, tsum_add_one_mul_pow_of_lt_one hr0 hr]; ring_nf; rfl))
  rw [norm_mul, norm_mul, Complex.norm_natCast, norm_pow]
  have hpj := norm_int_le_of_mem_coeffE (hp (j + 1) (by omega))
  calc ((j + 1 : ℕ) : ℝ) * ‖(p (j + 1) : ℂ)‖ * ‖z‖ ^ j ≤ ((j : ℝ) + 1) * (M : ℝ) * r ^ j := by
        push_cast; gcongr
    _ = (M : ℝ) * (((j : ℝ) + 1) * r ^ j) := by ring

/-- Tail bound for `derivSeries p` after $N$ terms when $p_j \in E_M$ for $j \ge N + 1$. -/
theorem norm_derivSeries_tail_le {M N : ℕ} {p : ℕ → ℤ}
    (hp : ∀ j, N + 1 ≤ j → p j ∈ coeffE M) {z : ℂ} (hz : ‖z‖ < 1) :
    ‖derivSeries p z - ∑ j ∈ Finset.range N, ((j + 1 : ℕ) : ℂ) * (p (j + 1) : ℂ) * z ^ j‖ ≤
      (M : ℝ) * ((N : ℝ) + 1) * ‖z‖ ^ N / (1 - ‖z‖) ^ 2 := by
  obtain ⟨C, hpC⟩ := exists_bound_of_from_mem_coeffE hp
  rw [show derivSeries p z -
      ∑ j ∈ Finset.range N, ((j + 1 : ℕ) : ℂ) * (p (j + 1) : ℂ) * z ^ j =
      ∑' k : ℕ, ((k + N + 1 : ℕ) : ℂ) * (p (k + N + 1) : ℂ) * z ^ (k + N) by
    rw [derivSeries_def, ← (summable_derivSeries hpC hz).sum_add_tsum_nat_add N]; ring]
  have hsn := (summable_nat_add_iff N).mpr (summable_norm_derivSeries hpC hz)
  refine (norm_tsum_le_tsum_norm hsn).trans ((hsn.tsum_le_tsum (fun k ↦ ?_)
    ((summable_add_one_mul_pow (norm_nonneg z) hz).mul_left
      ((M : ℝ) * ((N : ℝ) + 1) * ‖z‖ ^ N))).trans
    (by rw [tsum_mul_left, tsum_add_one_mul_pow_of_lt_one (norm_nonneg z) hz]; ring_nf; rfl))
  rw [norm_mul, norm_mul, Complex.norm_natCast, norm_pow, pow_add]
  have hpk := norm_int_le_of_mem_coeffE (hp (k + N + 1) (by omega))
  have hmul : ((k + N + 1 : ℕ) : ℝ) ≤ ((k : ℝ) + 1) * ((N : ℝ) + 1) := by push_cast; nlinarith
  calc ((k + N + 1 : ℕ) : ℝ) * ‖(p (k + N + 1) : ℂ)‖ * (‖z‖ ^ k * ‖z‖ ^ N)
      ≤ (((k : ℝ) + 1) * ((N : ℝ) + 1)) * (M : ℝ) * (‖z‖ ^ k * ‖z‖ ^ N) := by gcongr
    _ = (M : ℝ) * ((N : ℝ) + 1) * ‖z‖ ^ N * (((k : ℝ) + 1) * ‖z‖ ^ k) := by ring

/-- Second-derivative series bound $\|P''(z)\| \le 2M / (1 - r)^3$ for $\|z\| \le r < 1$ and
$p_j \in E_M$ for $j \ge 1$. -/
theorem norm_deriv_deriv_evalSeries_le {M : ℕ} {p : ℕ → ℤ}
    (hp : ∀ j, 1 ≤ j → p j ∈ coeffE M) {z : ℂ} {r : ℝ} (hz : ‖z‖ ≤ r) (hr : r < 1) :
    ‖deriv (deriv (evalSeries p)) z‖ ≤ 2 * (M : ℝ) / (1 - r) ^ 3 := by
  have hr0 : 0 ≤ r := (norm_nonneg z).trans hz
  have hz1 : ‖z‖ < 1 := hz.trans_lt hr
  have hzball : z ∈ Metric.ball (0 : ℂ) 1 := by simpa [Metric.mem_ball, dist_zero_right] using hz1
  obtain ⟨C, hpC⟩ := exists_bound_of_one_le_mem_coeffE hp
  have hderiv2 := hasDerivAt_ofScalars (one_le_radius_ofScalars_deriv hpC) hzball
  have heq : deriv (evalSeries p) =ᶠ[𝓝 z] derivSeries p :=
    Filter.eventuallyEq_of_mem (Metric.isOpen_ball.mem_nhds hzball) fun w hw ↦
      deriv_evalSeries_eq hpC hw
  rw [heq.deriv_eq, show (fun w ↦ ∑' j : ℕ, (((j + 1 : ℕ) : ℂ) * (p (j + 1) : ℂ)) * w ^ j) =
      derivSeries p from funext fun w ↦ (derivSeries_def p w).symm] at *
  rw [hderiv2.deriv, show ∑' j : ℕ, ((j + 1 : ℕ) : ℂ) * (((j + 1 + 1 : ℕ) : ℂ) *
      (p (j + 1 + 1) : ℂ)) * z ^ j =
      ∑' j : ℕ, ((j + 1 : ℕ) : ℂ) * ((j + 2 : ℕ) : ℂ) * (p (j + 2) : ℂ) * z ^ j from
      tsum_congr fun j ↦ by push_cast; ring]
  have hns : Summable (fun j : ℕ ↦
      ‖((j + 1 : ℕ) : ℂ) * ((j + 2 : ℕ) : ℂ) * (p (j + 2) : ℂ) * z ^ j‖) :=
    ((summable_add_one_mul_add_two_mul_pow (norm_nonneg z) hz1).mul_left C).of_nonneg_of_le
      (fun _ ↦ norm_nonneg _) fun j ↦ by
        rw [norm_mul, norm_mul, norm_mul, Complex.norm_natCast, Complex.norm_natCast, norm_pow]
        have := hpC (j + 2)
        calc ((j + 1 : ℕ) : ℝ) * ((j + 2 : ℕ) : ℝ) * ‖(p (j + 2) : ℂ)‖ * ‖z‖ ^ j
            ≤ ((j : ℝ) + 1) * ((j : ℝ) + 2) * C * ‖z‖ ^ j := by push_cast; gcongr
          _ = C * (((j : ℝ) + 1) * ((j : ℝ) + 2) * ‖z‖ ^ j) := by ring
  refine (norm_tsum_le_tsum_norm hns).trans ((hns.tsum_le_tsum (fun j ↦ ?_)
    ((summable_add_one_mul_add_two_mul_pow hr0 hr).mul_left (M : ℝ))).trans
    (by rw [tsum_mul_left, tsum_add_one_mul_add_two_mul_pow_of_lt_one hr0 hr]; ring_nf; rfl))
  rw [norm_mul, norm_mul, norm_mul, Complex.norm_natCast, Complex.norm_natCast, norm_pow]
  have hpj := norm_int_le_of_mem_coeffE (hp (j + 2) (by omega))
  calc ((j + 1 : ℕ) : ℝ) * ((j + 2 : ℕ) : ℝ) * ‖(p (j + 2) : ℂ)‖ * ‖z‖ ^ j
      ≤ ((j : ℝ) + 1) * ((j : ℝ) + 2) * (M : ℝ) * r ^ j := by push_cast; gcongr
    _ = (M : ℝ) * (((j : ℝ) + 1) * ((j : ℝ) + 2) * r ^ j) := by ring

/-- Polynomial truncation $\sum_{j=0}^N p_j X^j \in \mathbb{C}[X]$ of a coefficient sequence. -/
noncomputable def coeffPoly (N : ℕ) (p : ℕ → ℤ) : ℂ[X] :=
  ∑ j ∈ Finset.range (N + 1), Polynomial.C (p j : ℂ) * Polynomial.X ^ j
lemma coeffPoly_def (N : ℕ) (p : ℕ → ℤ) :
    coeffPoly N p = ∑ j ∈ Finset.range (N + 1), Polynomial.C (p j : ℂ) * Polynomial.X ^ j := rfl

/-- Evaluation of `coeffPoly N p` at $z \in \mathbb{C}$. -/
theorem eval_coeffPoly_eq (N : ℕ) (p : ℕ → ℤ) (z : ℂ) :
    Polynomial.eval z (coeffPoly N p) = ∑ j ∈ Finset.range (N + 1), (p j : ℂ) * z ^ j := by
  simp [coeffPoly_def, Polynomial.eval_finsetSum]
/-- Evaluation of `coeffPoly N p` when $p_0 = 1$: $P(z) = 1 + \sum_{j=1}^N p_j z^j$. -/
theorem eval_coeffPoly_eq_one_add (N : ℕ) {p : ℕ → ℤ} (hp0 : p 0 = 1) (z : ℂ) :
    Polynomial.eval z (coeffPoly N p) = 1 + ∑ j ∈ Finset.Ico 1 (N + 1), (p j : ℂ) * z ^ j := by
  rw [eval_coeffPoly_eq, Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (Nat.succ_pos N), hp0]
  simp
/-- Formal algebraic derivative of `coeffPoly N p`. -/
theorem derivative_coeffPoly (N : ℕ) (p : ℕ → ℤ) :
    Polynomial.derivative (coeffPoly N p) =
      ∑ j ∈ Finset.range N, Polynomial.C (((j + 1 : ℕ) : ℂ) * (p (j + 1) : ℂ)) *
        Polynomial.X ^ j := by
  rw [coeffPoly_def, map_sum, Finset.sum_range_succ']
  simp only [pow_zero, mul_one, Polynomial.derivative_C, add_zero]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Polynomial.derivative_C_mul_X_pow]; simp [mul_comm, mul_assoc]
/-- Evaluation of `Polynomial.derivative (coeffPoly N p)` at $z \in \mathbb{C}$. -/
theorem eval_derivative_coeffPoly (N : ℕ) (p : ℕ → ℤ) (z : ℂ) :
    Polynomial.eval z (Polynomial.derivative (coeffPoly N p)) =
      ∑ j ∈ Finset.range N, ((j + 1 : ℕ) : ℂ) * (p (j + 1) : ℂ) * z ^ j := by
  simp [derivative_coeffPoly, Polynomial.eval_finsetSum]
/-- Uniform tail bound $\|P(z) - P_N(z)\| \le M \|z\|^{N+1} / (1 - \|z\|)$ on $\mathbb{D}$ when
$p_j \in E_M$ for all $j \ge N + 1$. -/
theorem norm_evalSeries_sub_coeffPoly_le {M N : ℕ} {p : ℕ → ℤ}
    (hp : ∀ j, N + 1 ≤ j → p j ∈ coeffE M) {z : ℂ} (hz : ‖z‖ < 1) :
    ‖evalSeries p z - Polynomial.eval z (coeffPoly N p)‖ ≤
      (M : ℝ) * ‖z‖ ^ (N + 1) / (1 - ‖z‖) := by
  rw [eval_coeffPoly_eq]; exact norm_evalSeries_tail_le hp hz

/-- Second-derivative bound $\|P_N''(z)\| \le 2M / (1 - r)^3$ for $\|z\| \le r < 1$ and
$p_j \in E_M$ for $j \ge 1$. -/
theorem norm_deriv_deriv_coeffPoly_le {M N : ℕ} {p : ℕ → ℤ}
    (hp : ∀ j, 1 ≤ j → p j ∈ coeffE M) {z : ℂ} {r : ℝ} (hz : ‖z‖ ≤ r) (hr : r < 1) :
    ‖deriv (deriv (fun w ↦ Polynomial.eval w (coeffPoly N p))) z‖ ≤
      2 * (M : ℝ) / (1 - r) ^ 3 := by
  have hr0 : 0 ≤ r := (norm_nonneg z).trans hz
  rw [show deriv (fun w ↦ Polynomial.eval w (coeffPoly N p)) =
      fun w ↦ Polynomial.eval w (Polynomial.derivative (coeffPoly N p)) from
      funext fun _ ↦ Polynomial.deriv (coeffPoly N p),
    Polynomial.deriv, derivative_coeffPoly, map_sum, Polynomial.eval_finsetSum]
  cases N with
  | zero => simp only [Finset.range_zero, Finset.sum_empty, norm_zero]; positivity
  | succ K =>
    rw [Finset.sum_range_succ', show Polynomial.eval z (Polynomial.derivative (Polynomial.C
        (((0 + 1 : ℕ) : ℂ) * (p (0 + 1) : ℂ)) * Polynomial.X ^ 0)) = 0 by simp, add_zero]
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun j _ ↦ ?_).trans
      (((summable_add_one_mul_add_two_mul_pow hr0 hr).mul_left (M : ℝ)).sum_le_tsum
        (Finset.range K) (fun j _ ↦ by positivity) |>.trans
        (by rw [tsum_mul_left, tsum_add_one_mul_add_two_mul_pow_of_lt_one hr0 hr]; ring_nf; rfl)))
    rw [Polynomial.derivative_C_mul_X_pow]
    simp only [Nat.add_sub_cancel, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
      Polynomial.eval_X, norm_mul, norm_pow, Complex.norm_natCast]
    have hpj := norm_int_le_of_mem_coeffE (hp (j + 2) (by omega))
    calc ((j + 1 + 1 : ℕ) : ℝ) * ‖(p (j + 1 + 1) : ℂ)‖ * ((j + 1 : ℕ) : ℝ) * ‖z‖ ^ j
        ≤ ((j : ℝ) + 2) * (M : ℝ) * ((j : ℝ) + 1) * r ^ j := by
          push_cast; rw [show (j : ℝ) + 1 + 1 = (j : ℝ) + 2 by ring]; gcongr
      _ = (M : ℝ) * (((j : ℝ) + 1) * ((j : ℝ) + 2) * r ^ j) := by ring

private lemma tendsto_series_of_coeff_aux {p : ℕ → ℕ → ℤ} {q : ℕ → ℤ}
    {F : (ℕ → ℤ) → ℂ → ℂ} {bound : ℕ → ℝ → ℝ} {z_seq : ℕ → ℂ} {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) 1) (hz_tend : Filter.Tendsto z_seq Filter.atTop (𝓝 z))
    (hq_cont : ContinuousAt (F q) z)
    (hbound_tend : ∀ r, 0 ≤ r → r < 1 → Filter.Tendsto (fun N ↦ bound N r) Filter.atTop (𝓝 0))
    (hbound_diff : ∀ N : ℕ, ∃ K : ℕ, ∀ᶠ n in Filter.atTop, ∀ w : ℂ, ‖w‖ < 1 →
      (∀ j ∈ Finset.range K, p n j = q j) → ‖F (p n) w - F q w‖ ≤ bound N ‖w‖)
    (hcoeff : ∀ j, ∀ᶠ n in Filter.atTop, p n j = q j)
    (hbound_mono : ∀ N x y, 0 ≤ x → x ≤ y → y < 1 → bound N x ≤ bound N y) :
    Filter.Tendsto (fun n ↦ F (p n) (z_seq n)) Filter.atTop (𝓝 (F q z)) := by
  have hznorm : ‖z‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hz
  let r : ℝ := (‖z‖ + 1) / 2
  have hzr : ‖z‖ < r := by dsimp [r]; linarith
  have hr1 : r < 1 := by dsimp [r]; linarith
  have hr0 : 0 ≤ r := (norm_nonneg z).trans hzr.le
  rw [Metric.tendsto_nhds]; intro ε hε
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp
    (Metric.tendsto_nhds.mp (hbound_tend r hr0 hr1) (ε / 2) (half_pos hε))
  have hN_lt : bound N r < ε / 2 := by
    have h := hN N le_rfl; rw [Real.dist_eq, sub_zero, abs_lt] at h; exact h.2
  obtain ⟨K, hK⟩ := hbound_diff N
  filter_upwards [(tendsto_norm.comp hz_tend).eventually (Iio_mem_nhds hzr),
    (Metric.tendsto_nhds.mp (hq_cont.tendsto.comp hz_tend)) (ε / 2) (half_pos hε),
    (Filter.eventually_all_finset (Finset.range K)).mpr fun j _ ↦ hcoeff j, hK]
    with n hzn hqn hfin hdiff
  have h12 := (hdiff (z_seq n) (hzn.trans hr1) hfin).trans
    (hbound_mono N ‖z_seq n‖ r (norm_nonneg _) hzn.le hr1)
  rw [dist_eq_norm]
  calc ‖F (p n) (z_seq n) - F q z‖
      ≤ ‖F (p n) (z_seq n) - F q (z_seq n)‖ + ‖F q (z_seq n) - F q z‖ :=
        norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ < ε / 2 + ε / 2 := add_lt_add (h12.trans_lt hN_lt) (by simpa [dist_eq_norm] using hqn)
    _ = ε := add_halves ε

/-- Convergence of `evalSeries (p n) (z n)` to `evalSeries q z` when `z n → z` in $\mathbb{D}$,
$p_n(j) \to q(j)$ pointwise, and $p_n(j), q(j) \in E_M$ for $j \ge 1$. -/
theorem tendsto_evalSeries_of_tendsto_coeff {M : ℕ} {p : ℕ → ℕ → ℤ} {q : ℕ → ℤ}
    (hp : ∀ n j, 1 ≤ j → p n j ∈ coeffE M) (hq : ∀ j, 1 ≤ j → q j ∈ coeffE M)
    (hcoeff : ∀ j, ∀ᶠ n in Filter.atTop, p n j = q j)
    {z_seq : ℕ → ℂ} {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1)
    (hz_tend : Filter.Tendsto z_seq Filter.atTop (𝓝 z)) :
    Filter.Tendsto (fun n ↦ evalSeries (p n) (z_seq n)) Filter.atTop (𝓝 (evalSeries q z)) := by
  obtain ⟨Cq, hCq⟩ := exists_bound_of_one_le_mem_coeffE hq
  refine tendsto_series_of_coeff_aux (bound := fun N r ↦ 2 * (M : ℝ) * r ^ (N + 1) / (1 - r))
    hz hz_tend (((continuousOn_evalSeries hCq) z hz).continuousAt (Metric.isOpen_ball.mem_nhds hz))
    (fun r hr0 hr1 ↦ by simpa [mul_zero, zero_div] using
      (((tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1).comp
        (tendsto_add_atTop_nat 1)).const_mul (2 * (M : ℝ))).div_const (1 - r))
    (fun N ↦ ⟨N + 1, Filter.Eventually.of_forall fun n w hw hfin ↦ ?_⟩) hcoeff
    fun N x y hx0 hxy hy1 ↦ by
      have hy0 : 0 ≤ y := hx0.trans hxy
      exact div_le_div₀ (by positivity) (by gcongr) (sub_pos.mpr hy1) (by linarith)
  have hsum_eq : ∑ j ∈ Finset.range (N + 1), (p n j : ℂ) * w ^ j =
      ∑ j ∈ Finset.range (N + 1), (q j : ℂ) * w ^ j :=
    Finset.sum_congr rfl fun j hj ↦ by rw [hfin j hj]
  rw [show evalSeries (p n) w - evalSeries q w =
      (evalSeries (p n) w - ∑ j ∈ Finset.range (N + 1), (p n j : ℂ) * w ^ j) -
        (evalSeries q w - ∑ j ∈ Finset.range (N + 1), (q j : ℂ) * w ^ j) by rw [hsum_eq]; ring]
  have h1 := norm_evalSeries_tail_le (N := N) (fun j hj ↦ hp n j (by omega)) hw
  have h2 := norm_evalSeries_tail_le (N := N) (fun j hj ↦ hq j (by omega)) hw
  exact (norm_sub_le _ _).trans ((add_le_add h1 h2).trans_eq (by ring))

/-- Convergence of `derivSeries (p n) (z n)` to `derivSeries q z` when `z n → z` in $\mathbb{D}$,
$p_n(j) \to q(j)$ pointwise, and $p_n(j), q(j) \in E_M$ for $j \ge 1$. -/
theorem tendsto_derivSeries_of_tendsto_coeff {M : ℕ} {p : ℕ → ℕ → ℤ} {q : ℕ → ℤ}
    (hp : ∀ n j, 1 ≤ j → p n j ∈ coeffE M) (hq : ∀ j, 1 ≤ j → q j ∈ coeffE M)
    (hcoeff : ∀ j, ∀ᶠ n in Filter.atTop, p n j = q j)
    {z_seq : ℕ → ℂ} {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1)
    (hz_tend : Filter.Tendsto z_seq Filter.atTop (𝓝 z)) :
    Filter.Tendsto (fun n ↦ derivSeries (p n) (z_seq n)) Filter.atTop (𝓝 (derivSeries q z)) := by
  obtain ⟨Cq, hCq⟩ := exists_bound_of_one_le_mem_coeffE hq
  refine tendsto_series_of_coeff_aux
    (bound := fun N r ↦ 2 * (M : ℝ) * ((N : ℝ) + 1) * r ^ N / (1 - r) ^ 2)
    hz hz_tend (((continuousOn_derivSeries hCq) z hz).continuousAt (Metric.isOpen_ball.mem_nhds hz))
    (fun r hr0 hr1 ↦ by
      have h0 := (summable_add_one_mul_pow hr0 hr1).tendsto_atTop_zero
      simpa [mul_zero, zero_div] using
        ((h0.const_mul (2 * (M : ℝ))).div_const ((1 - r) ^ 2)).congr fun N ↦ by ring)
    (fun N ↦ ⟨N + 1, Filter.Eventually.of_forall fun n w hw hfin ↦ ?_⟩) hcoeff
    fun N x y hx0 hxy hy1 ↦ by
      have hy0 : 0 ≤ y := hx0.trans hxy
      exact div_le_div₀ (by positivity) (by gcongr) (sq_pos_of_pos (sub_pos.mpr hy1))
        (sq_le_sq' (by linarith) (by linarith))
  have hsum_eq : ∑ j ∈ Finset.range N, ((j + 1 : ℕ) : ℂ) * (p n (j + 1) : ℂ) * w ^ j =
      ∑ j ∈ Finset.range N, ((j + 1 : ℕ) : ℂ) * (q (j + 1) : ℂ) * w ^ j :=
    Finset.sum_congr rfl fun j hj ↦ by
      rw [hfin (j + 1) (Finset.mem_range.mpr (Nat.succ_lt_succ (Finset.mem_range.mp hj)))]
  rw [show derivSeries (p n) w - derivSeries q w =
      (derivSeries (p n) w -
        ∑ j ∈ Finset.range N, ((j + 1 : ℕ) : ℂ) * (p n (j + 1) : ℂ) * w ^ j) -
      (derivSeries q w -
        ∑ j ∈ Finset.range N, ((j + 1 : ℕ) : ℂ) * (q (j + 1) : ℂ) * w ^ j) by rw [hsum_eq]; ring]
  have h1 := norm_derivSeries_tail_le (N := N) (fun j hj ↦ hp n j (by omega)) hw
  have h2 := norm_derivSeries_tail_le (N := N) (fun j hj ↦ hq j (by omega)) hw
  exact (norm_sub_le _ _).trans ((add_le_add h1 h2).trans_eq (by ring))

end PowerSeriesAndPolynomials

section RootSetAndBoundary

open Filter
open scoped Topology

/-- The root set $\mathcal{M}_M = \{ \lambda \in \mathbb{D} \mid \exists p : \mathbb{N} \to
\mathbb{Z},\; p_0 = 1,\; (\forall j \ge 1,\; p_j \in E_M),\; \sum_{j=0}^\infty p_j \lambda^j = 0
\}$. -/
def rootSet (M : ℕ) : Set ℂ :=
  { lam ∈ Metric.ball (0 : ℂ) 1 |
    ∃ p : ℕ → ℤ, p 0 = 1 ∧ (∀ j : ℕ, 1 ≤ j → p j ∈ coeffE M) ∧ evalSeries p lam = 0 }
lemma rootSet_def (M : ℕ) : rootSet M = { lam ∈ Metric.ball (0 : ℂ) 1 |
    ∃ p : ℕ → ℤ, p 0 = 1 ∧ (∀ j : ℕ, 1 ≤ j → p j ∈ coeffE M) ∧ evalSeries p lam = 0 } := rfl
@[simp, grind =]
lemma mem_rootSet_iff {M : ℕ} {lam : ℂ} : lam ∈ rootSet M ↔ lam ∈ Metric.ball (0 : ℂ) 1 ∧
    ∃ p : ℕ → ℤ, p 0 = 1 ∧ (∀ j : ℕ, 1 ≤ j → p j ∈ coeffE M) ∧ evalSeries p lam = 0 := Iff.rfl

/-- Every element of $\mathcal{M}_M$ lies in the open unit disk $\mathbb{D}$. -/
theorem rootSet_subset_ball (M : ℕ) : rootSet M ⊆ Metric.ball (0 : ℂ) 1 := fun _ h ↦ h.1

/-- Monotonicity of $\mathcal{M}_M$ in $M$. -/
theorem rootSet_mono {M₁ M₂ : ℕ} (h : M₁ ≤ M₂) : rootSet M₁ ⊆ rootSet M₂ :=
  fun _ ⟨hball, p, hp0, hp, hroot⟩ ↦ ⟨hball, p, hp0, fun j hj ↦ coeffE_mono h (hp j hj), hroot⟩

/-- Symmetry of $\mathcal{M}_M$ under negation $\lambda \mapsto -\lambda$. -/
theorem rootSet_neg_mem {M : ℕ} {lam : ℂ} : lam ∈ rootSet M ↔ -lam ∈ rootSet M := by
  have hfwd : ∀ z : ℂ, z ∈ rootSet M → -z ∈ rootSet M := by
    rintro z ⟨hz, p, hp0, hp, hroot⟩
    refine ⟨by simpa [Metric.mem_ball, dist_zero_right] using hz,
      fun j ↦ (-1) ^ j * p j, by simp [hp0], fun j hj ↦ ?_, by rw [evalSeries_neg, hroot]⟩
    dsimp only; rcases neg_one_pow_eq_or ℤ j with h1 | h1 <;> rw [h1]
    · simpa using hp j hj
    · simpa using neg_mem_coeffE (hp j hj)
  exact ⟨hfwd lam, fun h ↦ by simpa using hfwd (-lam) h⟩

/-- Symmetry of $\mathcal{M}_M$ under complex conjugation $\lambda \mapsto \overline{\lambda}$. -/
theorem rootSet_conj_mem {M : ℕ} {lam : ℂ} :
    lam ∈ rootSet M ↔ starRingEnd ℂ lam ∈ rootSet M := by
  simp only [mem_rootSet_iff, Metric.mem_ball, dist_zero_right, Complex.norm_conj,
    evalSeries_conj, map_eq_zero]

/-- $\mathcal{M}_M$ is relatively closed in the open unit disk $\mathbb{D}$. -/
theorem isClosed_preimage_rootSet (M : ℕ) :
    IsClosed ((Subtype.val : Metric.ball (0 : ℂ) 1 → ℂ) ⁻¹' rootSet M) := by
  refine IsSeqClosed.isClosed fun u y hu hy ↦ ?_
  choose p hp0 hp hroot using fun n ↦ (hu n).2
  obtain ⟨q, hq0, hq, φ, hφ_mono, hφ_ev⟩ := exists_subseq_eq_of_one_le_mem_coeffE hp0 hp
  have hy_tend := (continuous_subtype_val.tendsto y).comp (hy.comp hφ_mono.tendsto_atTop)
  have heval_tend :=
    tendsto_evalSeries_of_tendsto_coeff (fun n j hj ↦ hp (φ n) j hj) hq hφ_ev y.2 hy_tend
  have hzero : Filter.Tendsto (fun n ↦ evalSeries (p (φ n)) (u (φ n) : ℂ)) Filter.atTop (𝓝 0) :=
    tendsto_const_nhds.congr fun n ↦ (hroot (φ n)).symm
  exact ⟨y.2, q, hq0, hq, tendsto_nhds_unique heval_tend hzero⟩

/-- Relative boundary $\partial \mathcal{M}_M$ of $\mathcal{M}_M$ in $\mathbb{D}$. -/
noncomputable def boundaryM (M : ℕ) : Set ℂ :=
  Subtype.val '' frontier ((Subtype.val : Metric.ball (0 : ℂ) 1 → ℂ) ⁻¹' rootSet M)
lemma boundaryM_def (M : ℕ) : boundaryM M =
    Subtype.val '' frontier ((Subtype.val : Metric.ball (0 : ℂ) 1 → ℂ) ⁻¹' rootSet M) := rfl

/-- Characterization of the relative boundary: $\partial \mathcal{M}_M = \mathcal{M}_M \setminus
\mathrm{int} \mathcal{M}_M$. -/
theorem boundaryM_eq_sdiff_interior (M : ℕ) :
    boundaryM M = rootSet M \ interior (rootSet M) := by
  let D := Metric.ball (0 : ℂ) 1
  rw [boundaryM_def, (isClosed_preimage_rootSet M).frontier_eq,
    Set.image_sdiff Subtype.val_injective,
    show (Subtype.val : D → ℂ) '' ((Subtype.val : D → ℂ) ⁻¹' rootSet M) = rootSet M by
      rw [Subtype.image_preimage_coe, Set.inter_eq_right.mpr (rootSet_subset_ball M)],
    show (Subtype.val : D → ℂ) '' interior ((Subtype.val : D → ℂ) ⁻¹' rootSet M) =
        interior (rootSet M) from Set.Subset.antisymm
      (interior_maximal (by rintro _ ⟨x, hx, rfl⟩; exact Set.mem_preimage.mp (interior_subset hx))
        (Metric.isOpen_ball.isOpenMap_subtype_val _ isOpen_interior))
      fun z hz ↦ ⟨⟨z, rootSet_subset_ball M (interior_subset hz)⟩,
        (interior_maximal (Set.preimage_mono interior_subset)
          (isOpen_interior.preimage continuous_subtype_val)) hz, rfl⟩]

/-- Relative boundary as intersection with the open unit disk:
$\partial \mathcal{M}_M = \partial_{\mathbb{C}} \mathcal{M}_M \cap \mathbb{D}$. -/
theorem boundaryM_eq_frontier_inter_ball (M : ℕ) :
    boundaryM M = frontier (rootSet M) ∩ Metric.ball (0 : ℂ) 1 := by
  rw [boundaryM_def,
    ← Metric.isOpen_ball.isOpenMap_subtype_val.preimage_frontier_eq_frontier_preimage
      continuous_subtype_val (rootSet M), Subtype.image_preimage_coe, Set.inter_comm]

/-- Every point of $\partial \mathcal{M}_M$ lies in $\mathcal{M}_M$. -/
theorem boundaryM_subset_rootSet (M : ℕ) : boundaryM M ⊆ rootSet M := by
  rw [boundaryM_eq_sdiff_interior]; exact Set.sdiff_subset
/-- Every point of $\partial \mathcal{M}_M$ lies in the open unit disk $\mathbb{D}$. -/
theorem boundaryM_subset_ball (M : ℕ) : boundaryM M ⊆ Metric.ball (0 : ℂ) 1 :=
  (boundaryM_subset_rootSet M).trans (rootSet_subset_ball M)
@[simp, grind =]
lemma mem_boundaryM_iff {M : ℕ} {lam : ℂ} :
    lam ∈ boundaryM M ↔ lam ∈ rootSet M ∧ lam ∉ interior (rootSet M) := by
  rw [boundaryM_eq_sdiff_interior, Set.mem_sdiff]
/-- Disjointness of $\partial \mathcal{M}_M$ and $\mathrm{int} \mathcal{M}_M$. -/
theorem disjoint_boundaryM_interior (M : ℕ) :
    Disjoint (boundaryM M) (interior (rootSet M)) := by
  rw [boundaryM_eq_sdiff_interior]; exact disjoint_sdiff_self_left

end RootSetAndBoundary

section IFSAttractorAndDifferenceSet

open Set TopologicalSpace
open scoped NNReal Topology

/-- Affine similarity branch $f_{s, \lambda}(z) = \lambda z + s$ for $s \in T_M$. -/
def ifsMap {M : ℕ} (lam : ℂ) (s : Fin (M + 1)) (z : ℂ) : ℂ := lam * z + ((s : ℕ) : ℂ)
lemma ifsMap_def {M : ℕ} (lam : ℂ) (s : Fin (M + 1)) (z : ℂ) :
    ifsMap lam s z = lam * z + ((s : ℕ) : ℂ) := rfl
@[simp, grind =]
lemma ifsMap_apply {M : ℕ} (lam : ℂ) (s : Fin (M + 1)) (z : ℂ) :
    ifsMap lam s z = lam * z + ((s : ℕ) : ℂ) := rfl

/-- Each branch `ifsMap lam s` is a contracting similarity of ratio $\|\lambda\|$ whenever
$0 < \|\lambda\| < 1$. -/
theorem isContractingSimilarity_ifsMap {M : ℕ} {lam : ℂ} (hlam0 : lam ≠ 0) (hlam1 : ‖lam‖ < 1)
    (s : Fin (M + 1)) : Dynamics.IsContractingSimilarity ‖lam‖ (ifsMap lam s) := by
  refine ⟨norm_pos_iff.mpr hlam0, hlam1, fun x y ↦ ?_⟩
  simp only [ifsMap_apply, Complex.dist_eq]
  rw [show lam * x + ((s : ℕ) : ℂ) - (lam * y + ((s : ℕ) : ℂ)) = lam * (x - y) by ring, norm_mul]

/-- The IFS `{ifsMap lam s}` is hyperbolic with contraction factor $\|\lambda\|_+$ for any
$\lambda \in \mathbb{D}$. -/
theorem isHyperbolicIFSWith_ifsMap (M : ℕ) (lam : ℂ) (hlam : ‖lam‖ < 1) :
    Dynamics.IsHyperbolicIFSWith ‖lam‖₊ (ifsMap (M := M) lam) := by
  refine Dynamics.isHyperbolicIFSWith_of_dist_le (norm_nonneg lam) hlam fun s x y ↦ ?_
  simp only [ifsMap_apply, Complex.dist_eq]
  rw [show lam * x + ((s : ℕ) : ℂ) - (lam * y + ((s : ℕ) : ℂ)) = lam * (x - y) by ring, norm_mul]

/-- The IFS `{ifsMap lam s}` is hyperbolic for any $\lambda \in \mathbb{D}$. -/
theorem isHyperbolicIFS_ifsMap (M : ℕ) (lam : ℂ) (hlam : ‖lam‖ < 1) :
    Dynamics.IsHyperbolicIFS (ifsMap (M := M) lam) :=
  (isHyperbolicIFSWith_ifsMap M lam hlam).isHyperbolicIFS

/-- Series-defined attractor set
$A_{\lambda, M} = \{ \sum_{j=0}^\infty b_j \lambda^j \mid b_j \in T_M \}$. -/
noncomputable def attractorSet (M : ℕ) (lam : ℂ) : Set ℂ :=
  { z : ℂ | ∃ b : ℕ → ℤ, (∀ j, b j ∈ digitT M) ∧ ∑' j : ℕ, (b j : ℂ) * lam ^ j = z }
lemma attractorSet_def (M : ℕ) (lam : ℂ) : attractorSet M lam =
    { z : ℂ | ∃ b : ℕ → ℤ, (∀ j, b j ∈ digitT M) ∧ ∑' j : ℕ, (b j : ℂ) * lam ^ j = z } := rfl
@[simp, grind =]
lemma mem_attractorSet_iff {M : ℕ} {lam z : ℂ} : z ∈ attractorSet M lam ↔
    ∃ b : ℕ → ℤ, (∀ j, b j ∈ digitT M) ∧ ∑' j : ℕ, (b j : ℂ) * lam ^ j = z := Iff.rfl

/-- Zero always belongs to $A_{\lambda, M}$. -/
theorem zero_mem_attractorSet (M : ℕ) (lam : ℂ) : (0 : ℂ) ∈ attractorSet M lam :=
  ⟨fun _ ↦ 0, fun _ ↦ zero_mem_digitT M, by simp⟩
/-- $A_{\lambda, M}$ is nonempty for every $\lambda \in \mathbb{C}$. -/
theorem attractorSet_nonempty (M : ℕ) (lam : ℂ) : (attractorSet M lam).Nonempty :=
  ⟨0, zero_mem_attractorSet M lam⟩

/-- One belongs to $A_{\lambda, M}$ whenever $1 \le M$. -/
theorem one_mem_attractorSet {M : ℕ} (hM : 1 ≤ M) (lam : ℂ) : (1 : ℂ) ∈ attractorSet M lam :=
  ⟨fun j ↦ if j = 0 then 1 else 0,
    fun j ↦ by cases j with | zero => exact one_mem_digitT hM | succ => exact zero_mem_digitT M,
    by rw [tsum_eq_single 0 (fun j hj ↦ by simp [hj])]; simp⟩

/-- $\lambda$ belongs to $A_{\lambda, M}$ whenever $1 \le M$. -/
theorem lam_mem_attractorSet {M : ℕ} (hM : 1 ≤ M) (lam : ℂ) : lam ∈ attractorSet M lam :=
  ⟨fun j ↦ if j = 1 then 1 else 0, fun j ↦ by by_cases hj : j = 1 <;> simp [hj, hM],
    by rw [tsum_eq_single 1 (fun j hj ↦ by simp [hj])]; simp⟩

/-- Compactness of $A_{\lambda, M}$ for $\|\lambda\| < 1$. -/
theorem isCompact_attractorSet {M : ℕ} {lam : ℂ} (hlam : ‖lam‖ < 1) :
    IsCompact (attractorSet M lam) := by
  have hcomp : CompactSpace (ℕ → digitT M) := compactSpace_digitT_seq M
  let Φ : (ℕ → digitT M) → ℂ := fun b ↦ ∑' j : ℕ, ((b j : ℤ) : ℂ) * lam ^ j
  rw [show attractorSet M lam = Set.range Φ by
    ext z; simp only [mem_attractorSet_iff, Set.mem_range]
    exact ⟨fun ⟨b, hb, h⟩ ↦ ⟨fun j ↦ ⟨b j, hb j⟩, h⟩, fun ⟨b, h⟩ ↦ ⟨_, fun j ↦ (b j).2, h⟩⟩]
  refine isCompact_range (continuous_iff_continuousAt.mpr fun b₀ ↦ ?_)
  rw [ContinuousAt, Metric.tendsto_nhds]; intro ε hε
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (Metric.tendsto_nhds.mp (show Filter.Tendsto
      (fun N : ℕ ↦ (M : ℝ) * ‖lam‖ ^ (N + 1) / (1 - ‖lam‖)) Filter.atTop (𝓝 0) by
    simpa [mul_zero, zero_div] using (((tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg lam)
      hlam).comp (Filter.tendsto_add_atTop_nat 1)).const_mul (M : ℝ)).div_const (1 - ‖lam‖))
    ε hε)
  have hN_lt : (M : ℝ) * ‖lam‖ ^ (N + 1) / (1 - ‖lam‖) < ε := by
    have h := hN N le_rfl; rwa [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at h
  let U : Set (ℕ → digitT M) := { b | ∀ j ∈ Finset.range (N + 1), b j = b₀ j }
  have hU_open : IsOpen U := by
    rw [show U = ⋂ j ∈ Finset.range (N + 1), (fun b : ℕ → digitT M ↦ b j) ⁻¹' {b₀ j} by
      ext b; simp [U]]
    exact isOpen_biInter_finset fun j _ ↦ (isOpen_discrete _).preimage (continuous_apply j)
  refine Filter.eventually_iff_exists_mem.mpr ⟨U, hU_open.mem_nhds fun _ _ ↦ rfl, fun b hb ↦ ?_⟩
  rw [dist_eq_norm]
  have hbs := summable_evalSeries (fun j ↦ norm_int_le_of_mem_digitT (b j).2) hlam
  have hb0s := summable_evalSeries (fun j ↦ norm_int_le_of_mem_digitT (b₀ j).2) hlam
  rw [show Φ b - Φ b₀ = evalSeries (fun j ↦ (b j : ℤ) - (b₀ j : ℤ)) lam -
      ∑ j ∈ Finset.range (N + 1), (((b j : ℤ) - (b₀ j : ℤ) : ℤ) : ℂ) * lam ^ j by
    have h0 : ∑ j ∈ Finset.range (N + 1), (((b j : ℤ) - (b₀ j : ℤ) : ℤ) : ℂ) * lam ^ j = 0 :=
      Finset.sum_eq_zero fun j hj ↦ by rw [hb j hj, sub_self, Int.cast_zero, zero_mul]
    rw [h0, sub_zero]; dsimp [Φ, evalSeries]; rw [← hbs.tsum_sub hb0s]
    exact tsum_congr fun j ↦ by push_cast; ring]
  refine (norm_evalSeries_tail_le (fun j _ ↦ by
    have h1 := mem_digitT_iff.mp (b j).2; have h2 := mem_digitT_iff.mp (b₀ j).2
    rw [mem_coeffE_iff]; omega) hlam).trans_lt hN_lt

/-- Self-similarity of the attractor set:
$\bigcup_{s \in T_M} f_{s, \lambda}(A_{\lambda, M}) = A_{\lambda, M}$. -/
theorem attractorSet_eq_iUnion {M : ℕ} {lam : ℂ} (hlam : ‖lam‖ < 1) :
    (⋃ s : Fin (M + 1), ifsMap lam s '' attractorSet M lam) = attractorSet M lam := by
  ext z; simp only [Set.mem_iUnion, Set.mem_image, mem_attractorSet_iff, ifsMap_apply]
  constructor
  · rintro ⟨s, w, ⟨b, hb, rfl⟩, rfl⟩
    let b' : ℕ → ℤ := fun j ↦ if j = 0 then (s : ℤ) else b (j - 1)
    have hb' : ∀ j, b' j ∈ digitT M := fun j ↦ by
      cases j with
      | zero => simp only [b', ↓reduceIte, mem_digitT_iff]
                exact ⟨Nat.cast_nonneg _, by exact_mod_cast Nat.lt_succ_iff.mp s.isLt⟩
      | succ k => exact hb k
    refine ⟨b', hb', ?_⟩
    have hb_sum := summable_evalSeries (fun j ↦ norm_int_le_of_mem_digitT (hb j)) hlam
    rw [(summable_evalSeries (fun j ↦ norm_int_le_of_mem_digitT (hb' j)) hlam).tsum_eq_zero_add]
    simp only [b', ↓reduceIte, pow_zero, mul_one, Int.cast_natCast, Nat.add_eq_zero_iff,
      one_ne_zero, and_false, Nat.add_sub_cancel]
    rw [show (∑' k : ℕ, (b k : ℂ) * lam ^ (k + 1)) = lam * ∑' k : ℕ, (b k : ℂ) * lam ^ k by
      rw [← hb_sum.tsum_mul_left]; exact tsum_congr fun k ↦ by rw [pow_succ']; ring]; ring
  · rintro ⟨b, hb, rfl⟩
    have hb0 := mem_digitT_iff.mp (hb 0)
    refine ⟨⟨(b 0).toNat, Nat.lt_succ_of_le (by omega)⟩, ∑' k : ℕ, (b (k + 1) : ℂ) * lam ^ k,
      ⟨fun k ↦ b (k + 1), fun k ↦ hb (k + 1), rfl⟩, ?_⟩
    have hb_sum := summable_evalSeries (fun j ↦ norm_int_le_of_mem_digitT (hb j)) hlam
    have hb1_sum := summable_evalSeries (fun k ↦ norm_int_le_of_mem_digitT (hb (k + 1))) hlam
    rw [show lam * (∑' k : ℕ, (b (k + 1) : ℂ) * lam ^ k) =
        ∑' k : ℕ, (b (k + 1) : ℂ) * lam ^ (k + 1) by
      rw [← hb1_sum.tsum_mul_left]; exact tsum_congr fun k ↦ by rw [pow_succ']; ring,
      show (((b 0).toNat : ℕ) : ℂ) = (b 0 : ℂ) from by exact_mod_cast Int.toNat_of_nonneg hb0.1,
      hb_sum.tsum_eq_zero_add]; simp [add_comm]

/-- Identification of the Hutchinson–Barnsley attractor of `ifsMap lam` with `attractorSet M lam`
for $\lambda \in \mathbb{D}$. -/
theorem attractor_eq_attractorSet (M : ℕ) (lam : ℂ) (h1 : ‖lam‖ < 1) :
    ((isHyperbolicIFS_ifsMap M lam h1).attractor : Set ℂ) = attractorSet M lam := by
  let B : NonemptyCompacts ℂ := ⟨⟨attractorSet M lam, isCompact_attractorSet h1⟩,
    attractorSet_nonempty M lam⟩
  have hB : B = (isHyperbolicIFS_ifsMap M lam h1).attractor :=
    Dynamics.eq_attractor_of_iUnion_image_eq (isHyperbolicIFS_ifsMap M lam h1)
      (attractorSet_eq_iUnion h1)
  exact congr_arg (fun K : NonemptyCompacts ℂ ↦ (K : Set ℂ)) hB.symm

/-- Complex conjugation equivariance of $A_{\lambda, M}$. -/
theorem attractorSet_conj (M : ℕ) (lam : ℂ) :
    starRingEnd ℂ '' attractorSet M lam = attractorSet M (starRingEnd ℂ lam) := by
  ext z; simp only [Set.mem_image, mem_attractorSet_iff]
  constructor
  · rintro ⟨w, ⟨b, hb, rfl⟩, rfl⟩
    exact ⟨b, hb, by simp only [Complex.conj_tsum, map_mul, map_pow, map_intCast]⟩
  · rintro ⟨b, hb, rfl⟩
    exact ⟨_, ⟨b, hb, rfl⟩, by simp only [Complex.conj_tsum, map_mul, map_pow, map_intCast]⟩

/-- Membership characterization for conjugation of $A_{\lambda, M}$. -/
theorem mem_attractorSet_conj_iff {M : ℕ} {lam z : ℂ} :
    starRingEnd ℂ z ∈ attractorSet M (starRingEnd ℂ lam) ↔ z ∈ attractorSet M lam := by
  rw [← attractorSet_conj]
  exact ⟨fun ⟨w, hw, heq⟩ ↦ (starRingEnd ℂ).injective heq ▸ hw, fun hz ↦ ⟨z, hz, rfl⟩⟩

/-- Difference set $D_{\lambda, M} = A_{\lambda, M} - A_{\lambda, M}$. -/
noncomputable def differenceSet (M : ℕ) (lam : ℂ) : Set ℂ :=
  Set.image2 (· - ·) (attractorSet M lam) (attractorSet M lam)
lemma differenceSet_def (M : ℕ) (lam : ℂ) :
    differenceSet M lam = Set.image2 (· - ·) (attractorSet M lam) (attractorSet M lam) := rfl
@[simp, grind =]
lemma mem_differenceSet_iff {M : ℕ} {lam v : ℂ} :
    v ∈ differenceSet M lam ↔
      ∃ x ∈ attractorSet M lam, ∃ y ∈ attractorSet M lam, x - y = v := Set.mem_image2

/-- Power-series characterization of $D_{\lambda, M}$ for $\lambda \in \mathbb{D}$:
$v \in D_{\lambda, M}$ iff $v = \sum_{j=0}^\infty p_j \lambda^j$ with $p_j \in E_M$. -/
theorem mem_differenceSet_iff_evalSeries {M : ℕ} {lam v : ℂ} (hlam : ‖lam‖ < 1) :
    v ∈ differenceSet M lam ↔ ∃ p : ℕ → ℤ, (∀ j, p j ∈ coeffE M) ∧ evalSeries p lam = v := by
  rw [mem_differenceSet_iff]; constructor
  · rintro ⟨x, ⟨b, hb, rfl⟩, y, ⟨c, hc, rfl⟩, rfl⟩
    refine ⟨fun j ↦ b j - c j, fun j ↦ by
      rw [← coeffE_eq_digitT_sub_digitT M]; exact Set.mem_image2_of_mem (hb j) (hc j), ?_⟩
    have hbs := summable_evalSeries (fun j ↦ norm_int_le_of_mem_digitT (hb j)) hlam
    have hcs := summable_evalSeries (fun j ↦ norm_int_le_of_mem_digitT (hc j)) hlam
    rw [evalSeries_def, ← hbs.tsum_sub hcs]; exact tsum_congr fun j ↦ by push_cast; ring
  · rintro ⟨p, hp, rfl⟩
    let b : ℕ → ℤ := fun j ↦ max (p j) 0; let c : ℕ → ℤ := fun j ↦ max (-p j) 0
    have hb : ∀ j, b j ∈ digitT M := fun j ↦ by
      have := mem_coeffE_iff.mp (hp j); rw [mem_digitT_iff]; dsimp [b]; omega
    have hc : ∀ j, c j ∈ digitT M := fun j ↦ by
      have := mem_coeffE_iff.mp (hp j); rw [mem_digitT_iff]; dsimp [c]; omega
    refine ⟨∑' j : ℕ, (b j : ℂ) * lam ^ j, ⟨b, hb, rfl⟩,
      ∑' j : ℕ, (c j : ℂ) * lam ^ j, ⟨c, hc, rfl⟩, ?_⟩
    have hbs := summable_evalSeries (fun j ↦ norm_int_le_of_mem_digitT (hb j)) hlam
    have hcs := summable_evalSeries (fun j ↦ norm_int_le_of_mem_digitT (hc j)) hlam
    rw [← hbs.tsum_sub hcs, evalSeries_def]
    refine tsum_congr fun j ↦ ?_
    have hbc : b j - c j = p j := by dsimp [b, c]; omega
    rw [← hbc]; push_cast; ring

/-- Compactness of $D_{\lambda, M}$ for $\|\lambda\| < 1$. -/
theorem isCompact_differenceSet {M : ℕ} {lam : ℂ} (hlam : ‖lam‖ < 1) :
    IsCompact (differenceSet M lam) := by
  have hprod := (isCompact_attractorSet (M := M) hlam).prod (isCompact_attractorSet (M := M) hlam)
  rw [show differenceSet M lam =
      (fun p : ℂ × ℂ ↦ p.1 - p.2) '' (attractorSet M lam ×ˢ attractorSet M lam) by
    ext v; simp only [mem_differenceSet_iff, Set.mem_image, Set.mem_prod, Prod.exists]
    exact ⟨fun ⟨x, hx, y, hy, h⟩ ↦ ⟨x, y, ⟨hx, hy⟩, h⟩,
      fun ⟨x, y, ⟨hx, hy⟩, h⟩ ↦ ⟨x, hx, y, hy, h⟩⟩]
  exact hprod.image (continuous_fst.sub continuous_snd)

/-- Zero always belongs to $D_{\lambda, M}$. -/
theorem zero_mem_differenceSet (M : ℕ) (lam : ℂ) : (0 : ℂ) ∈ differenceSet M lam :=
  ⟨0, zero_mem_attractorSet M lam, 0, zero_mem_attractorSet M lam, sub_self 0⟩
/-- $D_{\lambda, M}$ is symmetric under negation. -/
theorem neg_mem_differenceSet_iff {M : ℕ} {lam v : ℂ} :
    -v ∈ differenceSet M lam ↔ v ∈ differenceSet M lam := by
  have hfwd : ∀ w : ℂ, w ∈ differenceSet M lam → -w ∈ differenceSet M lam := by
    rintro w ⟨x, hx, y, hy, rfl⟩; exact ⟨y, hy, x, hx, by ring⟩
  exact ⟨fun h ↦ by simpa using hfwd (-v) h, hfwd v⟩

end IFSAttractorAndDifferenceSet
end Papers.arxiv_2610_36279
end
