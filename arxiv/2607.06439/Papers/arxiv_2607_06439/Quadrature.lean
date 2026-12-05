module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: K. Castillo, Â. Macedo, "On a
   measure-theoretic reading of $\beta$-Gr\"uss-type inequalities", arXiv:2607.06439,
   https://arxiv.org/abs/2607.06439, DOI: https://doi.org/10.1007/s40324-026-00441-y. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2607.06439/README.md.
-/

public import Papers.arxiv_2607_06439.AtomicMeasure
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Atomic $\beta$-Quadrature, Fixed-Point Correction, and Singular Integrand Bounds

This module formalizes Section 6 of `beta_revised.tex`
(lines 2023--2299) under standard Lean axioms: the truncated positive $\beta$-quadrature rule
$Q_N(f)$, the omitted orbit tail masses $r_{b,N}$ and $r_{a,N}$, the mass-preserving fixed-point
corrected quadrature rule $Q_N^{\mathrm{fp}}(f)$, the modulus-of-continuity and $\alpha$-H\"older
error bounds in Proposition `prop:fixed-point-quadrature` (including the affine specialization),
the exact corner attainment example $f(x) = 1 + |x|$ for $\beta(t) = t/2$ on $[-1, 1]$, and the
integrable singularity bound in Proposition `prop:singular-quadrature`.

## Main declarations

- `Papers.«arxiv-2607.06439».BetaGrid.truncQuad`,
  `Papers.«arxiv-2607.06439».BetaGrid.rightTailMass`,
  `Papers.«arxiv-2607.06439».BetaGrid.leftTailMass`,
  `Papers.«arxiv-2607.06439».BetaGrid.fpQuad`: truncated quadrature $Q_N(f)$, omitted right and
  left tail masses $r_{b,N}, r_{a,N}$, and fixed-point corrected rule $Q_N^{\mathrm{fp}}(f)$.
- `Papers.«arxiv-2607.06439».BetaGrid.localModulus`,
  `Papers.«arxiv-2607.06439».BetaGrid.abs_betaIntegral_sub_fpQuad_le_modulus`,
  `Papers.«arxiv-2607.06439».BetaGrid.abs_betaIntegral_sub_fpQuad_le_holder`,
  `Papers.«arxiv-2607.06439».BetaGrid.abs_betaIntegral_sub_fpQuad_le_affine_holder`:
  Proposition `prop:fixed-point-quadrature`.
- `Papers.«arxiv-2607.06439».BetaGrid.jackson_half_betaIntegral_one_add_abs`,
  `Papers.«arxiv-2607.06439».BetaGrid.jackson_half_abs_sub_truncQuad_one_add_abs`,
  `Papers.«arxiv-2607.06439».BetaGrid.jackson_half_abs_sub_fpQuad_one_add_abs`,
  `Papers.«arxiv-2607.06439».BetaGrid.jackson_half_error_ratio_one_add_abs`:
  exact corner attainment example on $[-1, 1]$ with $\beta(t) = t/2$.
- `Papers.«arxiv-2607.06439».BetaGrid.integrable_of_affine_singular`,
  `Papers.«arxiv-2607.06439».BetaGrid.abs_betaIntegral_sub_truncQuad_le_affine_singular`:
  Proposition `prop:singular-quadrature`.

## Source correspondence

Source file: `beta_revised.tex` (Section 6, lines 2023--2299).
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped BigOperators

namespace Papers.arxiv_2607_06439

namespace BetaGrid

variable (G : BetaGrid)

/-- Truncated positive $\beta$-quadrature rule
$Q_N(f) := \sum_{k=0}^N w_{b,k} f(\beta^k(b)) + \sum_{k=0}^N w_{a,k} f(\beta^k(a))$. -/
def truncQuad (N : ℕ) (f : ℝ → ℝ) : ℝ :=
  (∑ k ∈ Finset.range (N + 1), G.rightWeight k * f (G.rightNode k)) +
    (∑ k ∈ Finset.range (N + 1), G.leftWeight k * f (G.leftNode k))

/-- Omitted right-orbit tail mass $r_{b,N} := \beta^{N+1}(b) - s_0$. -/
def rightTailMass (N : ℕ) : ℝ :=
  G.rightNode (N + 1) - G.s₀

/-- Omitted left-orbit tail mass $r_{a,N} := s_0 - \beta^{N+1}(a)$. -/
def leftTailMass (N : ℕ) : ℝ :=
  G.s₀ - G.leftNode (N + 1)

/-- Fixed-point corrected positive $\beta$-quadrature rule
$Q_N^{\mathrm{fp}}(f) := Q_N(f) + (r_{a,N} + r_{b,N}) f(s_0)$. -/
def fpQuad (N : ℕ) (f : ℝ → ℝ) : ℝ :=
  G.truncQuad N f + (G.leftTailMass N + G.rightTailMass N) * f G.s₀

/-- Local modulus of continuity $\omega_{f, s_0}(r)$ of $f$ at $s_0$ on $[a, b]_\beta$. -/
noncomputable def localModulus (f : ℝ → ℝ) (r : ℝ) : ℝ :=
  sSup {d : ℝ | ∃ x ∈ G.gridSet, |x - G.s₀| ≤ r ∧ d = |f x - f G.s₀|}

theorem truncQuad_def (N : ℕ) (f : ℝ → ℝ) :
    G.truncQuad N f =
      (∑ k ∈ Finset.range (N + 1), G.rightWeight k * f (G.rightNode k)) +
        (∑ k ∈ Finset.range (N + 1), G.leftWeight k * f (G.leftNode k)) := rfl

theorem rightTailMass_def (N : ℕ) : G.rightTailMass N = G.rightNode (N + 1) - G.s₀ := rfl

theorem leftTailMass_def (N : ℕ) : G.leftTailMass N = G.s₀ - G.leftNode (N + 1) := rfl

theorem fpQuad_def (N : ℕ) (f : ℝ → ℝ) :
    G.fpQuad N f = G.truncQuad N f + (G.leftTailMass N + G.rightTailMass N) * f G.s₀ := rfl

theorem localModulus_def (f : ℝ → ℝ) (r : ℝ) :
    G.localModulus f r =
      sSup {d : ℝ | ∃ x ∈ G.gridSet, |x - G.s₀| ≤ r ∧ d = |f x - f G.s₀|} := rfl

theorem rightTailMass_nonneg (N : ℕ) : 0 ≤ G.rightTailMass N :=
  sub_nonneg.mpr (G.s₀_le_rightNode (N + 1))

theorem leftTailMass_nonneg (N : ℕ) : 0 ≤ G.leftTailMass N :=
  sub_nonneg.mpr (G.leftNode_le_s₀ (N + 1))

theorem sum_rightWeight_add_rightTailMass (N : ℕ) :
    (∑ k ∈ Finset.range (N + 1), G.rightWeight k) + G.rightTailMass N = G.b - G.s₀ := by
  rw [G.sum_rightWeight_range (N + 1), rightTailMass_def]
  ring

theorem sum_leftWeight_add_leftTailMass (N : ℕ) :
    (∑ k ∈ Finset.range (N + 1), G.leftWeight k) + G.leftTailMass N = G.s₀ - G.a := by
  rw [G.sum_leftWeight_range (N + 1), leftTailMass_def]
  ring

theorem hasSum_rightWeight_tail (N : ℕ) :
    HasSum (fun k : ℕ ↦ G.rightWeight (k + (N + 1))) (G.rightTailMass N) := by
  rw [hasSum_nat_add_iff (N + 1), add_comm, G.sum_rightWeight_add_rightTailMass]
  exact G.hasSum_rightWeight

theorem hasSum_leftWeight_tail (N : ℕ) :
    HasSum (fun k : ℕ ↦ G.leftWeight (k + (N + 1))) (G.leftTailMass N) := by
  rw [hasSum_nat_add_iff (N + 1), add_comm, G.sum_leftWeight_add_leftTailMass]
  exact G.hasSum_leftWeight

theorem tsum_rightWeight_tail (N : ℕ) :
    ∑' k : ℕ, G.rightWeight (k + (N + 1)) = G.rightTailMass N :=
  (G.hasSum_rightWeight_tail N).tsum_eq

theorem tsum_leftWeight_tail (N : ℕ) :
    ∑' k : ℕ, G.leftWeight (k + (N + 1)) = G.leftTailMass N :=
  (G.hasSum_leftWeight_tail N).tsum_eq

/-- Positivity of the truncated quadrature rule $Q_N(f)$ for $f \ge 0$ on $[a, b]_\beta$. -/
theorem truncQuad_nonneg {f : ℝ → ℝ} (hf : ∀ x ∈ G.gridSet, 0 ≤ f x) (N : ℕ) :
    0 ≤ G.truncQuad N f := by
  rw [truncQuad_def]
  refine add_nonneg (Finset.sum_nonneg fun k _ ↦ ?_) (Finset.sum_nonneg fun k _ ↦ ?_)
  · exact mul_nonneg (G.rightWeight_nonneg k) (hf _ (G.rightNode_mem_gridSet k))
  · exact mul_nonneg (G.leftWeight_nonneg k) (hf _ (G.leftNode_mem_gridSet k))

/-- Positivity of the fixed-point corrected rule $Q_N^{\mathrm{fp}}(f)$ for
$f \ge 0$ on $[a, b]_\beta$. -/
theorem fpQuad_nonneg {f : ℝ → ℝ} (hf : ∀ x ∈ G.gridSet, 0 ≤ f x) (N : ℕ) :
    0 ≤ G.fpQuad N f := by
  rw [fpQuad_def]
  exact add_nonneg (G.truncQuad_nonneg hf N)
    (mul_nonneg (add_nonneg (G.leftTailMass_nonneg N) (G.rightTailMass_nonneg N))
      (hf _ G.s₀_mem_gridSet))

/-- Exactness of $Q_N^{\mathrm{fp}}$ on constant functions:
$Q_N^{\mathrm{fp}}(c) = \int_a^b c\,d_\beta x$. -/
@[simp]
theorem fpQuad_const (N : ℕ) (c : ℝ) :
    G.fpQuad N (fun _ ↦ c) = G.betaIntegral (fun _ ↦ c) := by
  rw [fpQuad_def, truncQuad_def, betaIntegral_const]
  simp only [← Finset.sum_mul]
  have hr := G.sum_rightWeight_add_rightTailMass N
  have hl := G.sum_leftWeight_add_leftTailMass N
  linear_combination c * hr + c * hl

/-- Exact decomposition relating the uncorrected and fixed-point corrected quadrature errors:
$\int_a^b f\,d_\beta x - Q_N(f) = (r_{a,N} + r_{b,N}) f(s_0) +
\left(\int_a^b f\,d_\beta x - Q_N^{\mathrm{fp}}(f)\right)$. -/
theorem betaIntegral_sub_truncQuad_eq (f : ℝ → ℝ) (N : ℕ) :
    G.betaIntegral f - G.truncQuad N f =
      (G.leftTailMass N + G.rightTailMass N) * f G.s₀ +
        (G.betaIntegral f - G.fpQuad N f) := by
  rw [fpQuad_def]
  ring

/-- Every function bounded on $[a, b]_\beta$ is $\beta$-integrable. -/
theorem integrable_of_bddOn_gridSet {f : ℝ → ℝ} {M : ℝ} (hf : ∀ x ∈ G.gridSet, |f x| ≤ M) :
    Integrable f G.betaMeasure := by
  rw [G.integrable_betaMeasure_iff]
  refine ⟨Summable.of_nonneg_of_le (fun k ↦ mul_nonneg (G.rightWeight_nonneg k) (abs_nonneg _))
    (fun k ↦ mul_le_mul_of_nonneg_left (hf _ (G.rightNode_mem_gridSet k))
      (G.rightWeight_nonneg k))
    (G.summable_rightWeight.mul_right M), ?_⟩
  exact Summable.of_nonneg_of_le (fun k ↦ mul_nonneg (G.leftWeight_nonneg k) (abs_nonneg _))
    (fun k ↦ mul_le_mul_of_nonneg_left (hf _ (G.leftNode_mem_gridSet k)) (G.leftWeight_nonneg k))
    (G.summable_leftWeight.mul_right M)

private theorem summable_right_weighted {f : ℝ → ℝ} (hf : Integrable f G.betaMeasure) :
    Summable fun k : ℕ ↦ G.rightWeight k * f (G.rightNode k) := by
  rw [G.integrable_betaMeasure_iff] at hf
  refine Summable.of_norm ?_
  simpa only [Real.norm_eq_abs, abs_mul, abs_of_nonneg (G.rightWeight_nonneg _)] using hf.1

private theorem summable_left_weighted {f : ℝ → ℝ} (hf : Integrable f G.betaMeasure) :
    Summable fun k : ℕ ↦ G.leftWeight k * f (G.leftNode k) := by
  rw [G.integrable_betaMeasure_iff] at hf
  refine Summable.of_norm ?_
  simpa only [Real.norm_eq_abs, abs_mul, abs_of_nonneg (G.leftWeight_nonneg _)] using hf.2

private theorem abs_tsum_weighted_le {w g : ℕ → ℝ} (hw : ∀ k, 0 ≤ w k)
    (hs : Summable fun k ↦ w k * |g k|) :
    |∑' k : ℕ, w k * g k| ≤ ∑' k : ℕ, w k * |g k| := by
  have hnorm : Summable fun k : ℕ ↦ ‖w k * g k‖ := by
    simpa only [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hw _)] using hs
  simpa only [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hw _)] using
    norm_tsum_le_tsum_norm hnorm

/-- Tail-series representation of the uncorrected quadrature error
$\int_a^b f\,d_\beta x - Q_N(f)$. -/
theorem betaIntegral_sub_truncQuad_eq_tsum {f : ℝ → ℝ} (hf : Integrable f G.betaMeasure) (N : ℕ) :
    G.betaIntegral f - G.truncQuad N f =
      (∑' k : ℕ, G.rightWeight (k + (N + 1)) * f (G.rightNode (k + (N + 1)))) +
        (∑' k : ℕ, G.leftWeight (k + (N + 1)) * f (G.leftNode (k + (N + 1)))) := by
  rw [G.betaIntegral_eq_tsum hf, truncQuad_def]
  rw [← (G.summable_right_weighted hf).sum_add_tsum_nat_add (N + 1),
    ← (G.summable_left_weighted hf).sum_add_tsum_nat_add (N + 1)]
  ring

/-- Tail-series representation of the fixed-point corrected quadrature error
$\int_a^b f\,d_\beta x - Q_N^{\mathrm{fp}}(f)$ in terms of $f - f(s_0)$. -/
theorem betaIntegral_sub_fpQuad_eq_tsum {f : ℝ → ℝ} (hf : Integrable f G.betaMeasure) (N : ℕ) :
    G.betaIntegral f - G.fpQuad N f =
      (∑' k : ℕ, G.rightWeight (k + (N + 1)) * (f (G.rightNode (k + (N + 1))) - f G.s₀)) +
        (∑' k : ℕ, G.leftWeight (k + (N + 1)) * (f (G.leftNode (k + (N + 1))) - f G.s₀)) := by
  have hsub : G.betaIntegral f - G.fpQuad N f =
      (G.betaIntegral f - G.truncQuad N f) -
        (G.rightTailMass N * f G.s₀ + G.leftTailMass N * f G.s₀) := by
    rw [fpQuad_def]
    ring
  rw [hsub, G.betaIntegral_sub_truncQuad_eq_tsum hf N,
    ← G.tsum_rightWeight_tail N, ← G.tsum_leftWeight_tail N,
    ← tsum_mul_right, ← tsum_mul_right]
  have hr_sum : Summable fun k : ℕ ↦ G.rightWeight (k + (N + 1)) * f (G.rightNode (k + (N + 1))) :=
    (summable_nat_add_iff (N + 1)).mpr (G.summable_right_weighted hf)
  have hl_sum : Summable fun k : ℕ ↦ G.leftWeight (k + (N + 1)) * f (G.leftNode (k + (N + 1))) :=
    (summable_nat_add_iff (N + 1)).mpr (G.summable_left_weighted hf)
  have hr_c : Summable fun k : ℕ ↦ G.rightWeight (k + (N + 1)) * f G.s₀ :=
    ((G.hasSum_rightWeight_tail N).summable).mul_right (f G.s₀)
  have hl_c : Summable fun k : ℕ ↦ G.leftWeight (k + (N + 1)) * f G.s₀ :=
    ((G.hasSum_leftWeight_tail N).summable).mul_right (f G.s₀)
  have hr_eq :
      (∑' k : ℕ, G.rightWeight (k + (N + 1)) * f (G.rightNode (k + (N + 1)))) -
        (∑' k : ℕ, G.rightWeight (k + (N + 1)) * f G.s₀) =
      ∑' k : ℕ, G.rightWeight (k + (N + 1)) * (f (G.rightNode (k + (N + 1))) - f G.s₀) := by
    rw [← hr_sum.tsum_sub hr_c]
    refine tsum_congr fun k ↦ ?_
    ring
  have hl_eq :
      (∑' k : ℕ, G.leftWeight (k + (N + 1)) * f (G.leftNode (k + (N + 1)))) -
        (∑' k : ℕ, G.leftWeight (k + (N + 1)) * f G.s₀) =
      ∑' k : ℕ, G.leftWeight (k + (N + 1)) * (f (G.leftNode (k + (N + 1))) - f G.s₀) := by
    rw [← hl_sum.tsum_sub hl_c]
    refine tsum_congr fun k ↦ ?_
    ring
  linarith

/-- Uncorrected quadrature tail bound when $|f| \le M$ on $[a, b]_\beta$:
$\left|\int_a^b f\,d_\beta x - Q_N(f)\right| \le M(r_{a,N} + r_{b,N})$. -/
theorem abs_betaIntegral_sub_truncQuad_le {f : ℝ → ℝ} {M : ℝ}
    (hf : ∀ x ∈ G.gridSet, |f x| ≤ M) (N : ℕ) :
    |G.betaIntegral f - G.truncQuad N f| ≤ M * (G.leftTailMass N + G.rightTailMass N) := by
  have hf_int := G.integrable_of_bddOn_gridSet hf
  have hf_sums := hf_int
  rw [G.integrable_betaMeasure_iff] at hf_sums
  have hr_abs := (summable_nat_add_iff (N + 1)).mpr hf_sums.1
  have hl_abs := (summable_nat_add_iff (N + 1)).mpr hf_sums.2
  have hr_le :
      ∑' k : ℕ, G.rightWeight (k + (N + 1)) * |f (G.rightNode (k + (N + 1)))| ≤
        M * G.rightTailMass N := by
    calc
      ∑' k : ℕ, G.rightWeight (k + (N + 1)) * |f (G.rightNode (k + (N + 1)))|
        ≤ ∑' k : ℕ, G.rightWeight (k + (N + 1)) * M :=
          hr_abs.tsum_le_tsum
            (fun k ↦ mul_le_mul_of_nonneg_left (hf _ (G.rightNode_mem_gridSet _))
              (G.rightWeight_nonneg _))
            (((G.hasSum_rightWeight_tail N).summable).mul_right M)
      _ = M * G.rightTailMass N := by
          rw [tsum_mul_right, G.tsum_rightWeight_tail N, mul_comm]
  have hl_le :
      ∑' k : ℕ, G.leftWeight (k + (N + 1)) * |f (G.leftNode (k + (N + 1)))| ≤
        M * G.leftTailMass N := by
    calc
      ∑' k : ℕ, G.leftWeight (k + (N + 1)) * |f (G.leftNode (k + (N + 1)))|
        ≤ ∑' k : ℕ, G.leftWeight (k + (N + 1)) * M :=
          hl_abs.tsum_le_tsum
            (fun k ↦ mul_le_mul_of_nonneg_left (hf _ (G.leftNode_mem_gridSet _))
              (G.leftWeight_nonneg _))
            (((G.hasSum_leftWeight_tail N).summable).mul_right M)
      _ = M * G.leftTailMass N := by
          rw [tsum_mul_right, G.tsum_leftWeight_tail N, mul_comm]
  rw [G.betaIntegral_sub_truncQuad_eq_tsum hf_int N]
  calc
    |(∑' k : ℕ, G.rightWeight (k + (N + 1)) * f (G.rightNode (k + (N + 1)))) +
        (∑' k : ℕ, G.leftWeight (k + (N + 1)) * f (G.leftNode (k + (N + 1))))|
      ≤ |∑' k : ℕ, G.rightWeight (k + (N + 1)) * f (G.rightNode (k + (N + 1)))| +
          |∑' k : ℕ, G.leftWeight (k + (N + 1)) * f (G.leftNode (k + (N + 1)))| :=
        abs_add_le _ _
    _ ≤ M * G.rightTailMass N + M * G.leftTailMass N := add_le_add
        ((abs_tsum_weighted_le (fun k ↦ G.rightWeight_nonneg _) hr_abs).trans hr_le)
        ((abs_tsum_weighted_le (fun k ↦ G.leftWeight_nonneg _) hl_abs).trans hl_le)
    _ = M * (G.leftTailMass N + G.rightTailMass N) := by ring

private theorem bddAbove_localModulus_set {f : ℝ → ℝ} {M : ℝ}
    (hf : ∀ x ∈ G.gridSet, |f x| ≤ M) (r : ℝ) :
    BddAbove {d : ℝ | ∃ x ∈ G.gridSet, |x - G.s₀| ≤ r ∧ d = |f x - f G.s₀|} := by
  refine ⟨M + |f G.s₀|, ?_⟩
  rintro d ⟨x, hx, _, rfl⟩
  exact (abs_sub _ _).trans (add_le_add_left (hf x hx) _)

theorem localModulus_nonneg (f : ℝ → ℝ) (r : ℝ) : 0 ≤ G.localModulus f r := by
  rw [localModulus_def]
  refine Real.sSup_nonneg ?_
  rintro d ⟨x, _, _, rfl⟩
  exact abs_nonneg _

theorem abs_sub_s₀_le_localModulus {f : ℝ → ℝ} {M r : ℝ}
    (hf : ∀ x ∈ G.gridSet, |f x| ≤ M) {x : ℝ} (hx : x ∈ G.gridSet) (hxr : |x - G.s₀| ≤ r) :
    |f x - f G.s₀| ≤ G.localModulus f r := by
  rw [localModulus_def]
  exact le_csSup (G.bddAbove_localModulus_set hf r) ⟨x, hx, hxr, rfl⟩

private theorem abs_rightNode_tail_sub_s₀_le (N k : ℕ) :
    |G.rightNode (k + (N + 1)) - G.s₀| ≤ G.rightTailMass N := by
  rw [abs_of_nonneg (sub_nonneg.mpr (G.s₀_le_rightNode _)), rightTailMass_def]
  exact sub_le_sub_right (G.antitone_rightNode (Nat.le_add_left (N + 1) k)) G.s₀

private theorem abs_leftNode_tail_sub_s₀_le (N k : ℕ) :
    |G.leftNode (k + (N + 1)) - G.s₀| ≤ G.leftTailMass N := by
  rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (G.leftNode_le_s₀ _)), leftTailMass_def]
  exact sub_le_sub_left (G.monotone_leftNode (Nat.le_add_left (N + 1) k)) G.s₀

private theorem summable_right_sub_s₀_tail {f : ℝ → ℝ}
    (hf : Integrable f G.betaMeasure) (N : ℕ) :
    Summable fun k : ℕ ↦
      G.rightWeight (k + (N + 1)) * |f (G.rightNode (k + (N + 1))) - f G.s₀| := by
  have hf_sub : Integrable (fun x ↦ f x - f G.s₀) G.betaMeasure :=
    hf.sub (integrable_const (f G.s₀))
  rw [G.integrable_betaMeasure_iff] at hf_sub
  exact (summable_nat_add_iff (N + 1)).mpr hf_sub.1

private theorem summable_left_sub_s₀_tail {f : ℝ → ℝ}
    (hf : Integrable f G.betaMeasure) (N : ℕ) :
    Summable fun k : ℕ ↦
      G.leftWeight (k + (N + 1)) * |f (G.leftNode (k + (N + 1))) - f G.s₀| := by
  have hf_sub : Integrable (fun x ↦ f x - f G.s₀) G.betaMeasure :=
    hf.sub (integrable_const (f G.s₀))
  rw [G.integrable_betaMeasure_iff] at hf_sub
  exact (summable_nat_add_iff (N + 1)).mpr hf_sub.2

private theorem abs_betaIntegral_sub_fpQuad_le_tail_abs {f : ℝ → ℝ}
    (hf : Integrable f G.betaMeasure) (N : ℕ) :
    |G.betaIntegral f - G.fpQuad N f| ≤
      (∑' k : ℕ, G.rightWeight (k + (N + 1)) * |f (G.rightNode (k + (N + 1))) - f G.s₀|) +
        (∑' k : ℕ, G.leftWeight (k + (N + 1)) * |f (G.leftNode (k + (N + 1))) - f G.s₀|) := by
  rw [G.betaIntegral_sub_fpQuad_eq_tsum hf N]
  exact (abs_add_le _ _).trans (add_le_add
    (abs_tsum_weighted_le (fun k ↦ G.rightWeight_nonneg _) (G.summable_right_sub_s₀_tail hf N))
    (abs_tsum_weighted_le (fun k ↦ G.leftWeight_nonneg _) (G.summable_left_sub_s₀_tail hf N)))

/-- Proposition `prop:fixed-point-quadrature` (modulus-of-continuity bound):
$\left|\int_a^b f\,d_\beta x - Q_N^{\mathrm{fp}}(f)\right| \le
r_{b,N}\,\omega_{f,s_0}(r_{b,N}) + r_{a,N}\,\omega_{f,s_0}(r_{a,N})$. -/
theorem abs_betaIntegral_sub_fpQuad_le_modulus {f : ℝ → ℝ} {M : ℝ}
    (hf : ∀ x ∈ G.gridSet, |f x| ≤ M) (N : ℕ) :
    |G.betaIntegral f - G.fpQuad N f| ≤
      G.rightTailMass N * G.localModulus f (G.rightTailMass N) +
        G.leftTailMass N * G.localModulus f (G.leftTailMass N) := by
  have hf_int := G.integrable_of_bddOn_gridSet hf
  have hr_le :
      ∑' k : ℕ, G.rightWeight (k + (N + 1)) * |f (G.rightNode (k + (N + 1))) - f G.s₀| ≤
        G.rightTailMass N * G.localModulus f (G.rightTailMass N) := by
    calc
      ∑' k : ℕ, G.rightWeight (k + (N + 1)) * |f (G.rightNode (k + (N + 1))) - f G.s₀|
        ≤ ∑' k : ℕ, G.rightWeight (k + (N + 1)) * G.localModulus f (G.rightTailMass N) :=
          (G.summable_right_sub_s₀_tail hf_int N).tsum_le_tsum
            (fun k ↦ mul_le_mul_of_nonneg_left
              (G.abs_sub_s₀_le_localModulus hf (G.rightNode_mem_gridSet _)
                (G.abs_rightNode_tail_sub_s₀_le N k))
              (G.rightWeight_nonneg _))
            (((G.hasSum_rightWeight_tail N).summable).mul_right _)
      _ = G.rightTailMass N * G.localModulus f (G.rightTailMass N) := by
          rw [tsum_mul_right, G.tsum_rightWeight_tail N]
  have hl_le :
      ∑' k : ℕ, G.leftWeight (k + (N + 1)) * |f (G.leftNode (k + (N + 1))) - f G.s₀| ≤
        G.leftTailMass N * G.localModulus f (G.leftTailMass N) := by
    calc
      ∑' k : ℕ, G.leftWeight (k + (N + 1)) * |f (G.leftNode (k + (N + 1))) - f G.s₀|
        ≤ ∑' k : ℕ, G.leftWeight (k + (N + 1)) * G.localModulus f (G.leftTailMass N) :=
          (G.summable_left_sub_s₀_tail hf_int N).tsum_le_tsum
            (fun k ↦ mul_le_mul_of_nonneg_left
              (G.abs_sub_s₀_le_localModulus hf (G.leftNode_mem_gridSet _)
                (G.abs_leftNode_tail_sub_s₀_le N k))
              (G.leftWeight_nonneg _))
            (((G.hasSum_leftWeight_tail N).summable).mul_right _)
      _ = G.leftTailMass N * G.localModulus f (G.leftTailMass N) := by
          rw [tsum_mul_right, G.tsum_leftWeight_tail N]
  exact (G.abs_betaIntegral_sub_fpQuad_le_tail_abs hf_int N).trans (add_le_add hr_le hl_le)

private theorem bddOn_gridSet_of_holder {f : ℝ → ℝ} {L α : ℝ}
    (hL : 0 ≤ L) (hα0 : 0 < α)
    (hf : ∀ x ∈ G.gridSet, |f x - f G.s₀| ≤ L * |x - G.s₀| ^ α) :
    ∃ M : ℝ, ∀ x ∈ G.gridSet, |f x| ≤ M := by
  refine ⟨|f G.s₀| + L * (G.b - G.a) ^ α, fun x hx ↦ ?_⟩
  have hx_mem := G.gridSet_subset_Icc hx
  have hs_mem := G.gridSet_subset_Icc G.s₀_mem_gridSet
  have hdist : |x - G.s₀| ≤ G.b - G.a := by
    rw [abs_le]
    constructor <;> linarith [hx_mem.1, hx_mem.2, hs_mem.1, hs_mem.2]
  have hrpow : |x - G.s₀| ^ α ≤ (G.b - G.a) ^ α :=
    Real.rpow_le_rpow (abs_nonneg _) hdist hα0.le
  have hfx : |f x| ≤ |f G.s₀| + |f x - f G.s₀| := by
    calc
      |f x| = |f G.s₀ + (f x - f G.s₀)| := by ring_nf
      _ ≤ |f G.s₀| + |f x - f G.s₀| := abs_add_le _ _
  linarith [hf x hx, mul_le_mul_of_nonneg_left hrpow hL]

private theorem rpow_mul_self_eq_rpow_add_one {r α : ℝ} (hr : 0 ≤ r) (hα : 0 < α) :
    r * r ^ α = r ^ (α + 1) := by
  rcases eq_or_lt_of_le hr with rfl | hr_pos
  · simp [Real.zero_rpow (by linarith : α + 1 ≠ 0)]
  · nth_rw 1 [← Real.rpow_one r]
    rw [← Real.rpow_add hr_pos, add_comm]

/-- Proposition `prop:fixed-point-quadrature` (general $\alpha$-H\"older bound):
if $|f(x) - f(s_0)| \le L |x - s_0|^\alpha$ on $[a, b]_\beta$ with $L \ge 0$ and
$0 < \alpha \le 1$, then
$\left|\int_a^b f\,d_\beta x - Q_N^{\mathrm{fp}}(f)\right| \le
L \bigl(r_{b,N}^{\alpha + 1} + r_{a,N}^{\alpha + 1}\bigr)$. -/
theorem abs_betaIntegral_sub_fpQuad_le_holder {f : ℝ → ℝ} {L α : ℝ}
    (hL : 0 ≤ L) (hα0 : 0 < α) (_hα1 : α ≤ 1)
    (hf : ∀ x ∈ G.gridSet, |f x - f G.s₀| ≤ L * |x - G.s₀| ^ α) (N : ℕ) :
    |G.betaIntegral f - G.fpQuad N f| ≤
      L * ((G.rightTailMass N) ^ (α + 1) + (G.leftTailMass N) ^ (α + 1)) := by
  obtain ⟨M, hM⟩ := G.bddOn_gridSet_of_holder hL hα0 hf
  have hf_int := G.integrable_of_bddOn_gridSet hM
  have hr_le :
      ∑' k : ℕ, G.rightWeight (k + (N + 1)) * |f (G.rightNode (k + (N + 1))) - f G.s₀| ≤
        L * (G.rightTailMass N) ^ (α + 1) := by
    calc
      ∑' k : ℕ, G.rightWeight (k + (N + 1)) * |f (G.rightNode (k + (N + 1))) - f G.s₀|
        ≤ ∑' k : ℕ, G.rightWeight (k + (N + 1)) * (L * (G.rightTailMass N) ^ α) := by
          refine (G.summable_right_sub_s₀_tail hf_int N).tsum_le_tsum
            (fun k ↦ mul_le_mul_of_nonneg_left ?_ (G.rightWeight_nonneg _))
            (((G.hasSum_rightWeight_tail N).summable).mul_right _)
          exact (hf _ (G.rightNode_mem_gridSet _)).trans
            (mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow (abs_nonneg _) (G.abs_rightNode_tail_sub_s₀_le N k) hα0.le) hL)
      _ = G.rightTailMass N * (L * (G.rightTailMass N) ^ α) := by
          rw [tsum_mul_right, G.tsum_rightWeight_tail N]
      _ = L * (G.rightTailMass N) ^ (α + 1) := by
          rw [← mul_left_comm, rpow_mul_self_eq_rpow_add_one (G.rightTailMass_nonneg N) hα0]
  have hl_le :
      ∑' k : ℕ, G.leftWeight (k + (N + 1)) * |f (G.leftNode (k + (N + 1))) - f G.s₀| ≤
        L * (G.leftTailMass N) ^ (α + 1) := by
    calc
      ∑' k : ℕ, G.leftWeight (k + (N + 1)) * |f (G.leftNode (k + (N + 1))) - f G.s₀|
        ≤ ∑' k : ℕ, G.leftWeight (k + (N + 1)) * (L * (G.leftTailMass N) ^ α) := by
          refine (G.summable_left_sub_s₀_tail hf_int N).tsum_le_tsum
            (fun k ↦ mul_le_mul_of_nonneg_left ?_ (G.leftWeight_nonneg _))
            (((G.hasSum_leftWeight_tail N).summable).mul_right _)
          exact (hf _ (G.leftNode_mem_gridSet _)).trans
            (mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow (abs_nonneg _) (G.abs_leftNode_tail_sub_s₀_le N k) hα0.le) hL)
      _ = G.leftTailMass N * (L * (G.leftTailMass N) ^ α) := by
          rw [tsum_mul_right, G.tsum_leftWeight_tail N]
      _ = L * (G.leftTailMass N) ^ (α + 1) := by
          rw [← mul_left_comm, rpow_mul_self_eq_rpow_add_one (G.leftTailMass_nonneg N) hα0]
  calc
    |G.betaIntegral f - G.fpQuad N f|
      ≤ (∑' k : ℕ, G.rightWeight (k + (N + 1)) * |f (G.rightNode (k + (N + 1))) - f G.s₀|) +
          (∑' k : ℕ, G.leftWeight (k + (N + 1)) * |f (G.leftNode (k + (N + 1))) - f G.s₀|) :=
        G.abs_betaIntegral_sub_fpQuad_le_tail_abs hf_int N
    _ ≤ L * (G.rightTailMass N) ^ (α + 1) + L * (G.leftTailMass N) ^ (α + 1) :=
        add_le_add hr_le hl_le
    _ = L * ((G.rightTailMass N) ^ (α + 1) + (G.leftTailMass N) ^ (α + 1)) := by ring

private theorem pow_rpow_eq_rpow_pow {q p : ℝ} (hq : 0 < q) (k : ℕ) :
    (q ^ k) ^ p = (q ^ p) ^ k := by
  rw [← Real.rpow_natCast q k, ← Real.rpow_mul hq.le, mul_comm,
    Real.rpow_mul hq.le, Real.rpow_natCast]

private theorem rpow_pow_eq_rpow_mul_nat {q p : ℝ} (hq : 0 < q) (n : ℕ) :
    (q ^ p) ^ n = q ^ (p * (n : ℝ)) := by
  rw [← Real.rpow_natCast (q ^ p) n, ← Real.rpow_mul hq.le]

private theorem tsum_geometric_tail_mul {r c : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (N : ℕ) :
    ∑' k : ℕ, c * r ^ (k + (N + 1)) = c * r ^ (N + 1) / (1 - r) := by
  have hterm : (fun k : ℕ ↦ c * r ^ (k + (N + 1))) = fun k : ℕ ↦ (c * r ^ (N + 1)) * r ^ k := by
    ext k
    rw [pow_add]
    ring
  rw [hterm, tsum_mul_left, tsum_geometric_of_lt_one hr0 hr1, div_eq_mul_inv]

/-- Proposition `prop:fixed-point-quadrature` (affine specialization): for
$\beta(t) = s_0 + q(t - s_0)$ with $0 < q < 1$,
$\left|\int_a^b f\,d_\beta x - Q_N^{\mathrm{fp}}(f)\right| \le
L \frac{1 - q}{1 - q^{\alpha + 1}} q^{(\alpha + 1)(N + 1)}
\bigl((b - s_0)^{\alpha + 1} + (s_0 - a)^{\alpha + 1}\bigr)$. -/
theorem abs_betaIntegral_sub_fpQuad_le_affine_holder {q s₀ a b L α : ℝ}
    (hq0 : 0 < q) (hq1 : q < 1) (hab : a < b) (has : a ≤ s₀) (hsb : s₀ ≤ b)
    (hL : 0 ≤ L) (hα0 : 0 < α) (_hα1 : α ≤ 1) {f : ℝ → ℝ}
    (hf : ∀ x ∈ (BetaGrid.affine q s₀ a b hq0 hq1 hab has hsb).gridSet,
      |f x - f s₀| ≤ L * |x - s₀| ^ α) (N : ℕ) :
    |(BetaGrid.affine q s₀ a b hq0 hq1 hab has hsb).betaIntegral f -
        (BetaGrid.affine q s₀ a b hq0 hq1 hab has hsb).fpQuad N f| ≤
      L * ((1 - q) / (1 - q ^ (α + 1))) * q ^ ((α + 1) * (N + 1)) *
        ((b - s₀) ^ (α + 1) + (s₀ - a) ^ (α + 1)) := by
  set G := BetaGrid.affine q s₀ a b hq0 hq1 hab has hsb
  have hf_grid : ∀ x ∈ G.gridSet, |f x - f G.s₀| ≤ L * |x - G.s₀| ^ α := hf
  obtain ⟨M, hM⟩ := G.bddOn_gridSet_of_holder hL hα0 hf_grid
  have hf_int := G.integrable_of_bddOn_gridSet hM
  have hr_abs := G.summable_right_sub_s₀_tail hf_int N
  have hl_abs := G.summable_left_sub_s₀_tail hf_int N
  have hr_pos : 0 < q ^ (α + 1) := Real.rpow_pos_of_pos hq0 _
  have hr_lt1 : q ^ (α + 1) < 1 := Real.rpow_lt_one hq0.le hq1 (by linarith)
  have hb0 : 0 ≤ b - s₀ := sub_nonneg.mpr hsb
  have ha0 : 0 ≤ s₀ - a := sub_nonneg.mpr has
  have hr_bound : ∀ k : ℕ,
      G.rightWeight k * |f (G.rightNode k) - f G.s₀| ≤
        L * (1 - q) * (b - s₀) ^ (α + 1) * (q ^ (α + 1)) ^ k := by
    intro k
    have hdist : |G.rightNode k - s₀| = q ^ k * (b - s₀) := by
      rw [affine_rightNode, add_sub_cancel_left,
        abs_of_nonneg (mul_nonneg (pow_nonneg hq0.le k) hb0)]
    have hfk : |f (G.rightNode k) - f G.s₀| ≤ L * (q ^ k * (b - s₀)) ^ α := by
      simpa only [G, affine_s₀, hdist] using hf (G.rightNode k) (G.rightNode_mem_gridSet k)
    calc
      G.rightWeight k * |f (G.rightNode k) - f G.s₀|
        ≤ ((1 - q) * (b - s₀) * q ^ k) * (L * (q ^ k * (b - s₀)) ^ α) := by
          rw [affine_rightWeight]
          exact mul_le_mul_of_nonneg_left hfk
            (mul_nonneg (mul_nonneg (sub_nonneg.mpr hq1.le) hb0) (pow_nonneg hq0.le k))
      _ = L * (1 - q) * ((b - s₀) * (b - s₀) ^ α) * (q ^ k * (q ^ k) ^ α) := by
          rw [Real.mul_rpow (pow_nonneg hq0.le k) hb0]
          ring
      _ = L * (1 - q) * (b - s₀) ^ (α + 1) * (q ^ (α + 1)) ^ k := by
          rw [rpow_mul_self_eq_rpow_add_one hb0 hα0,
            rpow_mul_self_eq_rpow_add_one (pow_nonneg hq0.le k) hα0,
            pow_rpow_eq_rpow_pow hq0 k]
  have hl_bound : ∀ k : ℕ,
      G.leftWeight k * |f (G.leftNode k) - f G.s₀| ≤
        L * (1 - q) * (s₀ - a) ^ (α + 1) * (q ^ (α + 1)) ^ k := by
    intro k
    have hdist : |G.leftNode k - s₀| = q ^ k * (s₀ - a) := by
      rw [affine_leftNode, sub_sub_cancel_left, abs_neg,
        abs_of_nonneg (mul_nonneg (pow_nonneg hq0.le k) ha0)]
    have hfk : |f (G.leftNode k) - f G.s₀| ≤ L * (q ^ k * (s₀ - a)) ^ α := by
      simpa only [G, affine_s₀, hdist] using hf (G.leftNode k) (G.leftNode_mem_gridSet k)
    calc
      G.leftWeight k * |f (G.leftNode k) - f G.s₀|
        ≤ ((1 - q) * (s₀ - a) * q ^ k) * (L * (q ^ k * (s₀ - a)) ^ α) := by
          rw [affine_leftWeight]
          exact mul_le_mul_of_nonneg_left hfk
            (mul_nonneg (mul_nonneg (sub_nonneg.mpr hq1.le) ha0) (pow_nonneg hq0.le k))
      _ = L * (1 - q) * ((s₀ - a) * (s₀ - a) ^ α) * (q ^ k * (q ^ k) ^ α) := by
          rw [Real.mul_rpow (pow_nonneg hq0.le k) ha0]
          ring
      _ = L * (1 - q) * (s₀ - a) ^ (α + 1) * (q ^ (α + 1)) ^ k := by
          rw [rpow_mul_self_eq_rpow_add_one ha0 hα0,
            rpow_mul_self_eq_rpow_add_one (pow_nonneg hq0.le k) hα0,
            pow_rpow_eq_rpow_pow hq0 k]
  have hgeom_tail : Summable fun k : ℕ ↦ (q ^ (α + 1)) ^ (k + (N + 1)) :=
    (summable_nat_add_iff (N + 1)).mpr (summable_geometric_of_lt_one hr_pos.le hr_lt1)
  have hr_sum_le :
      ∑' k : ℕ, G.rightWeight (k + (N + 1)) * |f (G.rightNode (k + (N + 1))) - f G.s₀| ≤
        L * ((1 - q) / (1 - q ^ (α + 1))) * q ^ ((α + 1) * (N + 1)) * (b - s₀) ^ (α + 1) := by
    calc
      ∑' k : ℕ, G.rightWeight (k + (N + 1)) * |f (G.rightNode (k + (N + 1))) - f G.s₀|
        ≤ ∑' k : ℕ, (L * (1 - q) * (b - s₀) ^ (α + 1)) * (q ^ (α + 1)) ^ (k + (N + 1)) :=
          hr_abs.tsum_le_tsum (fun k ↦ hr_bound (k + (N + 1))) (hgeom_tail.mul_left _)
      _ = (L * (1 - q) * (b - s₀) ^ (α + 1)) * (q ^ (α + 1)) ^ (N + 1) / (1 - q ^ (α + 1)) :=
          tsum_geometric_tail_mul hr_pos.le hr_lt1 N
      _ = L * ((1 - q) / (1 - q ^ (α + 1))) * q ^ ((α + 1) * (N + 1)) * (b - s₀) ^ (α + 1) := by
          rw [rpow_pow_eq_rpow_mul_nat hq0 (N + 1)]
          push_cast
          ring
  have hl_sum_le :
      ∑' k : ℕ, G.leftWeight (k + (N + 1)) * |f (G.leftNode (k + (N + 1))) - f G.s₀| ≤
        L * ((1 - q) / (1 - q ^ (α + 1))) * q ^ ((α + 1) * (N + 1)) * (s₀ - a) ^ (α + 1) := by
    calc
      ∑' k : ℕ, G.leftWeight (k + (N + 1)) * |f (G.leftNode (k + (N + 1))) - f G.s₀|
        ≤ ∑' k : ℕ, (L * (1 - q) * (s₀ - a) ^ (α + 1)) * (q ^ (α + 1)) ^ (k + (N + 1)) :=
          hl_abs.tsum_le_tsum (fun k ↦ hl_bound (k + (N + 1))) (hgeom_tail.mul_left _)
      _ = (L * (1 - q) * (s₀ - a) ^ (α + 1)) * (q ^ (α + 1)) ^ (N + 1) / (1 - q ^ (α + 1)) :=
          tsum_geometric_tail_mul hr_pos.le hr_lt1 N
      _ = L * ((1 - q) / (1 - q ^ (α + 1))) * q ^ ((α + 1) * (N + 1)) * (s₀ - a) ^ (α + 1) := by
          rw [rpow_pow_eq_rpow_mul_nat hq0 (N + 1)]
          push_cast
          ring
  calc
    |G.betaIntegral f - G.fpQuad N f|
      ≤ (∑' k : ℕ, G.rightWeight (k + (N + 1)) * |f (G.rightNode (k + (N + 1))) - f G.s₀|) +
          (∑' k : ℕ, G.leftWeight (k + (N + 1)) * |f (G.leftNode (k + (N + 1))) - f G.s₀|) :=
        G.abs_betaIntegral_sub_fpQuad_le_tail_abs hf_int N
    _ ≤ L * ((1 - q) / (1 - q ^ (α + 1))) * q ^ ((α + 1) * (N + 1)) * (b - s₀) ^ (α + 1) +
          L * ((1 - q) / (1 - q ^ (α + 1))) * q ^ ((α + 1) * (N + 1)) * (s₀ - a) ^ (α + 1) :=
        add_le_add hr_sum_le hl_sum_le
    _ = L * ((1 - q) / (1 - q ^ (α + 1))) * q ^ ((α + 1) * (N + 1)) *
          ((b - s₀) ^ (α + 1) + (s₀ - a) ^ (α + 1)) := by ring

private lemma jackson_half_term (k : ℕ) :
    (1 / 2 : ℝ) ^ (k + 1) * (1 + (1 / 2 : ℝ) ^ k) =
      (1 / 2 : ℝ) ^ (k + 1) + (1 / 2 : ℝ) * (1 / 4 : ℝ) ^ k := by
  have hpow : (1 / 2 : ℝ) ^ k * (1 / 2 : ℝ) ^ k = (1 / 4 : ℝ) ^ k := by
    rw [← mul_pow]
    norm_num
  calc
    (1 / 2 : ℝ) ^ (k + 1) * (1 + (1 / 2 : ℝ) ^ k)
      = (1 / 2 : ℝ) ^ (k + 1) + (1 / 2 : ℝ) * ((1 / 2 : ℝ) ^ k * (1 / 2 : ℝ) ^ k) := by
        rw [pow_succ']
        ring
    _ = (1 / 2 : ℝ) ^ (k + 1) + (1 / 2 : ℝ) * (1 / 4 : ℝ) ^ k := by rw [hpow]

private lemma jackson_half_tsum_orbit :
    ∑' k : ℕ, ((1 / 2 : ℝ) ^ (k + 1) * (1 + (1 / 2 : ℝ) ^ k)) = 5 / 3 := by
  have hs1 : Summable fun k : ℕ ↦ (1 / 2 : ℝ) ^ (k + 1) := by
    simpa only [pow_succ'] using
      (summable_geometric_of_lt_one (by norm_num) (by norm_num : (1 / 2 : ℝ) < 1)).mul_left (1 / 2)
  have hs2 : Summable fun k : ℕ ↦ (1 / 2 : ℝ) * (1 / 4 : ℝ) ^ k :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num : (1 / 4 : ℝ) < 1)).mul_left (1 / 2)
  simp_rw [jackson_half_term]
  rw [hs1.tsum_add hs2]
  have ht1 : ∑' k : ℕ, (1 / 2 : ℝ) ^ (k + 1) = 1 := by
    simp only [pow_succ', tsum_mul_left,
      tsum_geometric_of_lt_one (by norm_num) (by norm_num : (1 / 2 : ℝ) < 1)]
    norm_num
  have ht2 : ∑' k : ℕ, (1 / 2 : ℝ) * (1 / 4 : ℝ) ^ k = 2 / 3 := by
    rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num : (1 / 4 : ℝ) < 1)]
    norm_num
  rw [ht1, ht2]
  norm_num

private lemma jackson_half_tsum_tail (N : ℕ) :
    ∑' k : ℕ, ((1 / 2 : ℝ) ^ (k + (N + 1) + 1) * (1 + (1 / 2 : ℝ) ^ (k + (N + 1)))) =
      (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ N + (1 / 6 : ℝ) * (1 / 4 : ℝ) ^ N := by
  have h12 : Summable fun k : ℕ ↦ (1 / 2 : ℝ) ^ (k + (N + 1)) :=
    (summable_nat_add_iff (N + 1)).mpr
      (summable_geometric_of_lt_one (by norm_num) (by norm_num : (1 / 2 : ℝ) < 1))
  have hs1 : Summable fun k : ℕ ↦ (1 / 2 : ℝ) ^ (k + (N + 1) + 1) := by
    simpa only [pow_succ'] using h12.mul_left (1 / 2)
  have hs2 : Summable fun k : ℕ ↦ (1 / 2 : ℝ) * (1 / 4 : ℝ) ^ (k + (N + 1)) :=
    ((summable_nat_add_iff (N + 1)).mpr
      (summable_geometric_of_lt_one (by norm_num) (by norm_num : (1 / 4 : ℝ) < 1))).mul_left
      (1 / 2)
  simp_rw [jackson_half_term]
  rw [hs1.tsum_add hs2]
  have ht1 : ∑' k : ℕ, (1 / 2 : ℝ) ^ (k + (N + 1) + 1) = (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ N := by
    have heq : (fun k : ℕ ↦ (1 / 2 : ℝ) ^ (k + (N + 1) + 1)) =
        fun k : ℕ ↦ ((1 / 2 : ℝ) ^ (N + 2)) * (1 / 2 : ℝ) ^ k := by
      ext k
      rw [show k + (N + 1) + 1 = (N + 2) + k by omega, pow_add]
    rw [heq, tsum_mul_left,
      tsum_geometric_of_lt_one (by norm_num) (by norm_num : (1 / 2 : ℝ) < 1), pow_succ']
    ring
  have ht2 :
      ∑' k : ℕ, (1 / 2 : ℝ) * (1 / 4 : ℝ) ^ (k + (N + 1)) = (1 / 6 : ℝ) * (1 / 4 : ℝ) ^ N := by
    have heq : (fun k : ℕ ↦ (1 / 2 : ℝ) * (1 / 4 : ℝ) ^ (k + (N + 1))) =
        fun k : ℕ ↦ ((1 / 2 : ℝ) * (1 / 4 : ℝ) ^ (N + 1)) * (1 / 4 : ℝ) ^ k := by
      ext k
      rw [pow_add]
      ring
    rw [heq, tsum_mul_left,
      tsum_geometric_of_lt_one (by norm_num) (by norm_num : (1 / 4 : ℝ) < 1), pow_succ']
    norm_num
    ring
  rw [ht1, ht2]

/-- Exact corner example ($\beta(t) = t/2$ on $[-1, 1]$, $f(x) = 1 + |x|$): integrability of
$f$ with respect to $\mu_\beta$. -/
theorem jackson_half_integrable_one_add_abs :
    Integrable (fun x : ℝ ↦ 1 + |x|)
      (BetaGrid.jackson (1 / 2) (-1) 1 (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num)).betaMeasure := by
  refine BetaGrid.integrable_of_bddOn_gridSet _ (M := 2) fun x hx ↦ ?_
  have hxIcc := (BetaGrid.jackson (1 / 2) (-1) 1 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)).gridSet_subset_Icc hx
  have habs : |x| ≤ 1 := abs_le.mpr ⟨hxIcc.1, hxIcc.2⟩
  rw [abs_of_nonneg (by linarith [abs_nonneg x])]
  linarith

/-- Exact corner example ($\beta(t) = t/2$ on $[-1, 1]$, $f(x) = 1 + |x|$): exact integral
$I_\beta(f) = 10/3$. -/
theorem jackson_half_betaIntegral_one_add_abs :
    (BetaGrid.jackson (1 / 2) (-1) 1 (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)).betaIntegral (fun x : ℝ ↦ 1 + |x|) = 10 / 3 := by
  let G := BetaGrid.jackson (1 / 2) (-1) 1 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  change G.betaIntegral (fun x : ℝ ↦ 1 + |x|) = 10 / 3
  rw [G.betaIntegral_eq_tsum jackson_half_integrable_one_add_abs]
  have hr : ∀ k : ℕ, G.rightWeight k * (1 + |G.rightNode k|) =
      (1 / 2 : ℝ) ^ (k + 1) * (1 + (1 / 2 : ℝ) ^ k) := by
    intro k
    simp only [G, jackson_rightWeight, jackson_rightNode, one_mul,
      abs_of_nonneg (pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) k)]
    rw [pow_succ']
    ring
  have hl : ∀ k : ℕ, G.leftWeight k * (1 + |G.leftNode k|) =
      (1 / 2 : ℝ) ^ (k + 1) * (1 + (1 / 2 : ℝ) ^ k) := by
    intro k
    simp only [G, jackson_leftWeight, jackson_leftNode, neg_neg, neg_one_mul, abs_neg,
      abs_of_nonneg (pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) k)]
    rw [pow_succ']
    ring
  simp_rw [hr, hl, jackson_half_tsum_orbit]
  norm_num

private lemma jackson_half_betaIntegral_sub_truncQuad_eq (N : ℕ) :
    (BetaGrid.jackson (1 / 2) (-1) 1 (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num)).betaIntegral (fun x : ℝ ↦ 1 + |x|) -
      (BetaGrid.jackson (1 / 2) (-1) 1 (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num)).truncQuad N (fun x : ℝ ↦ 1 + |x|) =
      (1 / 2 : ℝ) ^ N + 1 / (3 * (4 : ℝ) ^ N) := by
  let G := BetaGrid.jackson (1 / 2) (-1) 1 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  change G.betaIntegral (fun x : ℝ ↦ 1 + |x|) - G.truncQuad N (fun x : ℝ ↦ 1 + |x|) =
    (1 / 2 : ℝ) ^ N + 1 / (3 * (4 : ℝ) ^ N)
  rw [G.betaIntegral_sub_truncQuad_eq_tsum jackson_half_integrable_one_add_abs N]
  have hr : ∀ k : ℕ, G.rightWeight (k + (N + 1)) * (1 + |G.rightNode (k + (N + 1))|) =
      (1 / 2 : ℝ) ^ (k + (N + 1) + 1) * (1 + (1 / 2 : ℝ) ^ (k + (N + 1))) := by
    intro k
    simp only [G, jackson_rightWeight, jackson_rightNode, one_mul,
      abs_of_nonneg (pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) _)]
    rw [pow_succ']
    ring
  have hl : ∀ k : ℕ, G.leftWeight (k + (N + 1)) * (1 + |G.leftNode (k + (N + 1))|) =
      (1 / 2 : ℝ) ^ (k + (N + 1) + 1) * (1 + (1 / 2 : ℝ) ^ (k + (N + 1))) := by
    intro k
    simp only [G, jackson_leftWeight, jackson_leftNode, neg_neg, neg_one_mul, abs_neg,
      abs_of_nonneg (pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) _)]
    rw [pow_succ']
    ring
  simp_rw [hr, hl, jackson_half_tsum_tail]
  have h4 : (1 / 4 : ℝ) ^ N = 1 / (4 : ℝ) ^ N := one_div_pow 4 N
  rw [h4]
  ring

/-- Exact corner example ($\beta(t) = t/2$ on $[-1, 1]$, $f(x) = 1 + |x|$): uncorrected
quadrature error $E_N = 2^{-N} + 1 / (3 \cdot 4^N)$. -/
theorem jackson_half_abs_sub_truncQuad_one_add_abs (N : ℕ) :
    |(BetaGrid.jackson (1 / 2) (-1) 1 (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num)).betaIntegral (fun x : ℝ ↦ 1 + |x|) -
      (BetaGrid.jackson (1 / 2) (-1) 1 (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num)).truncQuad N (fun x : ℝ ↦ 1 + |x|)| =
      (1 / 2 : ℝ) ^ N + 1 / (3 * (4 : ℝ) ^ N) := by
  have hpos : (0 : ℝ) < (1 / 2 : ℝ) ^ N + 1 / (3 * (4 : ℝ) ^ N) :=
    add_pos (pow_pos (by norm_num) N)
      (div_pos one_pos (mul_pos (by norm_num) (pow_pos (by norm_num) N)))
  rw [jackson_half_betaIntegral_sub_truncQuad_eq N, abs_of_pos hpos]

/-- Exact corner example ($\beta(t) = t/2$ on $[-1, 1]$, $f(x) = 1 + |x|$): fixed-point
corrected quadrature error $E_N^{\mathrm{fp}} = 1 / (3 \cdot 4^N)$, attaining the affine
Lipschitz bound with equality. -/
theorem jackson_half_abs_sub_fpQuad_one_add_abs (N : ℕ) :
    |(BetaGrid.jackson (1 / 2) (-1) 1 (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num)).betaIntegral (fun x : ℝ ↦ 1 + |x|) -
      (BetaGrid.jackson (1 / 2) (-1) 1 (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num)).fpQuad N (fun x : ℝ ↦ 1 + |x|)| =
      1 / (3 * (4 : ℝ) ^ N) := by
  let G := BetaGrid.jackson (1 / 2) (-1) 1 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  change |G.betaIntegral (fun x : ℝ ↦ 1 + |x|) - G.fpQuad N (fun x : ℝ ↦ 1 + |x|)| =
    1 / (3 * (4 : ℝ) ^ N)
  have htail_mass :
      (G.leftTailMass N + G.rightTailMass N) * (1 + |(0 : ℝ)|) = (1 / 2 : ℝ) ^ N := by
    have hs₀ : G.s₀ = 0 := rfl
    rw [leftTailMass_def, rightTailMass_def, hs₀]
    simp only [G, jackson_leftNode, jackson_rightNode, abs_zero, add_zero, mul_one, neg_one_mul,
      zero_sub, neg_neg, sub_zero, one_mul, pow_succ']
    ring
  have hdiff : G.betaIntegral (fun x : ℝ ↦ 1 + |x|) - G.fpQuad N (fun x : ℝ ↦ 1 + |x|) =
      1 / (3 * (4 : ℝ) ^ N) := by
    have heq := G.betaIntegral_sub_truncQuad_eq (fun x : ℝ ↦ 1 + |x|) N
    have htrunc : G.betaIntegral (fun x : ℝ ↦ 1 + |x|) - G.truncQuad N (fun x : ℝ ↦ 1 + |x|) =
        (1 / 2 : ℝ) ^ N + 1 / (3 * (4 : ℝ) ^ N) :=
      jackson_half_betaIntegral_sub_truncQuad_eq N
    have hs₀ : G.s₀ = 0 := rfl
    rw [hs₀, htail_mass] at heq
    linarith
  have hpos' : (0 : ℝ) < 1 / (3 * (4 : ℝ) ^ N) :=
    div_pos one_pos (mul_pos (by norm_num) (pow_pos (by norm_num) N))
  rw [hdiff, abs_of_pos hpos']

/-- Exact corner example ($\beta(t) = t/2$ on $[-1, 1]$, $f(x) = 1 + |x|$): error ratio
$E_N / E_N^{\mathrm{fp}} = 3 \cdot 2^N + 1$. -/
theorem jackson_half_error_ratio_one_add_abs (N : ℕ) :
    |(BetaGrid.jackson (1 / 2) (-1) 1 (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num)).betaIntegral (fun x : ℝ ↦ 1 + |x|) -
      (BetaGrid.jackson (1 / 2) (-1) 1 (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num)).truncQuad N (fun x : ℝ ↦ 1 + |x|)| /
    |(BetaGrid.jackson (1 / 2) (-1) 1 (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num)).betaIntegral (fun x : ℝ ↦ 1 + |x|) -
      (BetaGrid.jackson (1 / 2) (-1) 1 (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num)).fpQuad N (fun x : ℝ ↦ 1 + |x|)| =
      3 * (2 : ℝ) ^ N + 1 := by
  rw [jackson_half_abs_sub_truncQuad_one_add_abs N, jackson_half_abs_sub_fpQuad_one_add_abs N]
  have h4pos : (4 : ℝ) ^ N ≠ 0 := pow_ne_zero N (by norm_num)
  have h24 : (4 : ℝ) ^ N * (1 / 2 : ℝ) ^ N = (2 : ℝ) ^ N := by
    rw [← mul_pow]
    norm_num
  field_simp [h4pos]
  linarith [h24]

private theorem singular_orbit_term_le {q x γ : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (hx : 0 ≤ x) (hγ1 : γ < 1) {C w : ℝ} (k : ℕ)
    (hw : w ≤ C * (q ^ k * x) ^ (-γ)) :
    ((1 - q) * x * q ^ k) * w ≤ C * (1 - q) * x ^ (1 - γ) * (q ^ (1 - γ)) ^ k := by
  have h1q : 0 ≤ 1 - q := sub_nonneg.mpr hq1.le
  have hqk : 0 ≤ q ^ k := pow_nonneg hq0.le k
  have h1γ : 0 < 1 - γ := sub_pos.mpr hγ1
  have hrpow_x : x * x ^ (-γ) = x ^ (1 - γ) := by
    rcases eq_or_lt_of_le hx with rfl | hx_pos
    · simp [Real.zero_rpow h1γ.ne']
    · nth_rw 1 [← Real.rpow_one x]
      rw [← Real.rpow_add hx_pos, sub_eq_add_neg]
  have hrpow_q : q ^ k * (q ^ k) ^ (-γ) = (q ^ (1 - γ)) ^ k := by
    have hqk_pos : 0 < q ^ k := pow_pos hq0 k
    nth_rw 1 [← Real.rpow_one (q ^ k)]
    rw [← Real.rpow_add hqk_pos, sub_eq_add_neg, pow_rpow_eq_rpow_pow hq0 k]
  calc
    ((1 - q) * x * q ^ k) * w
      ≤ ((1 - q) * x * q ^ k) * (C * (q ^ k * x) ^ (-γ)) :=
        mul_le_mul_of_nonneg_left hw (mul_nonneg (mul_nonneg h1q hx) hqk)
    _ = C * (1 - q) * (x * x ^ (-γ)) * (q ^ k * (q ^ k) ^ (-γ)) := by
        rw [Real.mul_rpow hqk hx]
        ring
    _ = C * (1 - q) * x ^ (1 - γ) * (q ^ (1 - γ)) ^ k := by
        rw [hrpow_x, hrpow_q]

private theorem affine_singular_right_term_le {q s₀ a b C γ : ℝ}
    (hq0 : 0 < q) (hq1 : q < 1) (hab : a < b) (has : a ≤ s₀) (hsb : s₀ ≤ b)
    (hγ1 : γ < 1) {f : ℝ → ℝ}
    (hf : ∀ x ∈ (BetaGrid.affine q s₀ a b hq0 hq1 hab has hsb).gridSet \ {s₀},
      |f x| ≤ C * |x - s₀| ^ (-γ)) (k : ℕ) :
    (BetaGrid.affine q s₀ a b hq0 hq1 hab has hsb).rightWeight k *
        |f ((BetaGrid.affine q s₀ a b hq0 hq1 hab has hsb).rightNode k)| ≤
      C * (1 - q) * (b - s₀) ^ (1 - γ) * (q ^ (1 - γ)) ^ k := by
  set G := BetaGrid.affine q s₀ a b hq0 hq1 hab has hsb
  rw [affine_rightWeight]
  rcases eq_or_lt_of_le hsb with rfl | hsb_lt
  · simp [Real.zero_rpow (sub_pos.mpr hγ1).ne']
  · have hb_pos : 0 < b - s₀ := sub_pos.mpr hsb_lt
    have hmem : G.rightNode k ∈ G.gridSet \ {s₀} := by
      refine ⟨G.rightNode_mem_gridSet k, ?_⟩
      rw [mem_singleton_iff, affine_rightNode]
      linarith [mul_pos (pow_pos hq0 k) hb_pos]
    have hdist : |G.rightNode k - s₀| = q ^ k * (b - s₀) := by
      rw [affine_rightNode, add_sub_cancel_left,
        abs_of_nonneg (mul_nonneg (pow_nonneg hq0.le k) hb_pos.le)]
    have hfk : |f (G.rightNode k)| ≤ C * (q ^ k * (b - s₀)) ^ (-γ) := by
      simpa only [hdist] using hf (G.rightNode k) hmem
    exact singular_orbit_term_le hq0 hq1 hb_pos.le hγ1 k hfk

private theorem affine_singular_left_term_le {q s₀ a b C γ : ℝ}
    (hq0 : 0 < q) (hq1 : q < 1) (hab : a < b) (has : a ≤ s₀) (hsb : s₀ ≤ b)
    (hγ1 : γ < 1) {f : ℝ → ℝ}
    (hf : ∀ x ∈ (BetaGrid.affine q s₀ a b hq0 hq1 hab has hsb).gridSet \ {s₀},
      |f x| ≤ C * |x - s₀| ^ (-γ)) (k : ℕ) :
    (BetaGrid.affine q s₀ a b hq0 hq1 hab has hsb).leftWeight k *
        |f ((BetaGrid.affine q s₀ a b hq0 hq1 hab has hsb).leftNode k)| ≤
      C * (1 - q) * (s₀ - a) ^ (1 - γ) * (q ^ (1 - γ)) ^ k := by
  set G := BetaGrid.affine q s₀ a b hq0 hq1 hab has hsb
  rw [affine_leftWeight]
  rcases eq_or_lt_of_le has with rfl | has_lt
  · simp [Real.zero_rpow (sub_pos.mpr hγ1).ne']
  · have ha_pos : 0 < s₀ - a := sub_pos.mpr has_lt
    have hmem : G.leftNode k ∈ G.gridSet \ {s₀} := by
      refine ⟨G.leftNode_mem_gridSet k, ?_⟩
      rw [mem_singleton_iff, affine_leftNode]
      linarith [mul_pos (pow_pos hq0 k) ha_pos]
    have hdist : |G.leftNode k - s₀| = q ^ k * (s₀ - a) := by
      rw [affine_leftNode, sub_sub_cancel_left, abs_neg,
        abs_of_nonneg (mul_nonneg (pow_nonneg hq0.le k) ha_pos.le)]
    have hfk : |f (G.leftNode k)| ≤ C * (q ^ k * (s₀ - a)) ^ (-γ) := by
      simpa only [hdist] using hf (G.leftNode k) hmem
    exact singular_orbit_term_le hq0 hq1 ha_pos.le hγ1 k hfk

/-- Proposition `prop:singular-quadrature` (integrability): for affine
$\beta(t) = s_0 + q(t - s_0)$ ($0 < q < 1$) and $|f(x)| \le C |x - s_0|^{-\gamma}$ on
$[a, b]_\beta \setminus \{s_0\}$ with $C \ge 0$ and $0 \le \gamma < 1$, $f$ is absolutely
$\beta$-integrable. -/
theorem integrable_of_affine_singular {q s₀ a b C γ : ℝ}
    (hq0 : 0 < q) (hq1 : q < 1) (hab : a < b) (has : a ≤ s₀) (hsb : s₀ ≤ b)
    (_hC : 0 ≤ C) (_hγ0 : 0 ≤ γ) (hγ1 : γ < 1) {f : ℝ → ℝ}
    (hf : ∀ x ∈ (BetaGrid.affine q s₀ a b hq0 hq1 hab has hsb).gridSet \ {s₀},
      |f x| ≤ C * |x - s₀| ^ (-γ)) :
    Integrable f (BetaGrid.affine q s₀ a b hq0 hq1 hab has hsb).betaMeasure := by
  set G := BetaGrid.affine q s₀ a b hq0 hq1 hab has hsb
  have hr_pos : 0 < q ^ (1 - γ) := Real.rpow_pos_of_pos hq0 _
  have hr_lt1 : q ^ (1 - γ) < 1 := Real.rpow_lt_one hq0.le hq1 (sub_pos.mpr hγ1)
  rw [G.integrable_betaMeasure_iff]
  refine ⟨Summable.of_nonneg_of_le
      (fun k ↦ mul_nonneg (G.rightWeight_nonneg k) (abs_nonneg _))
      (affine_singular_right_term_le hq0 hq1 hab has hsb hγ1 hf)
      ((summable_geometric_of_lt_one hr_pos.le hr_lt1).mul_left _),
    Summable.of_nonneg_of_le
      (fun k ↦ mul_nonneg (G.leftWeight_nonneg k) (abs_nonneg _))
      (affine_singular_left_term_le hq0 hq1 hab has hsb hγ1 hf)
      ((summable_geometric_of_lt_one hr_pos.le hr_lt1).mul_left _)⟩

/-- Proposition `prop:singular-quadrature` (tail error bound): for affine
$\beta(t) = s_0 + q(t - s_0)$ ($0 < q < 1$) and $|f(x)| \le C |x - s_0|^{-\gamma}$ on
$[a, b]_\beta \setminus \{s_0\}$ with $C \ge 0$ and $0 \le \gamma < 1$,
$\left|\int_a^b f\,d_\beta x - Q_N(f)\right| \le
C \frac{1 - q}{1 - q^{1 - \gamma}} q^{(1 - \gamma)(N + 1)}
\bigl((b - s_0)^{1 - \gamma} + (s_0 - a)^{1 - \gamma}\bigr)$. -/
theorem abs_betaIntegral_sub_truncQuad_le_affine_singular {q s₀ a b C γ : ℝ}
    (hq0 : 0 < q) (hq1 : q < 1) (hab : a < b) (has : a ≤ s₀) (hsb : s₀ ≤ b)
    (hC : 0 ≤ C) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) {f : ℝ → ℝ}
    (hf : ∀ x ∈ (BetaGrid.affine q s₀ a b hq0 hq1 hab has hsb).gridSet \ {s₀},
      |f x| ≤ C * |x - s₀| ^ (-γ)) (N : ℕ) :
    |(BetaGrid.affine q s₀ a b hq0 hq1 hab has hsb).betaIntegral f -
        (BetaGrid.affine q s₀ a b hq0 hq1 hab has hsb).truncQuad N f| ≤
      C * ((1 - q) / (1 - q ^ (1 - γ))) * q ^ ((1 - γ) * (N + 1)) *
        ((b - s₀) ^ (1 - γ) + (s₀ - a) ^ (1 - γ)) := by
  set G := BetaGrid.affine q s₀ a b hq0 hq1 hab has hsb
  have hf_int := integrable_of_affine_singular hq0 hq1 hab has hsb hC hγ0 hγ1 hf
  have hf_sums := hf_int
  rw [G.integrable_betaMeasure_iff] at hf_sums
  have hr_abs := (summable_nat_add_iff (N + 1)).mpr hf_sums.1
  have hl_abs := (summable_nat_add_iff (N + 1)).mpr hf_sums.2
  have hr_pos : 0 < q ^ (1 - γ) := Real.rpow_pos_of_pos hq0 _
  have hr_lt1 : q ^ (1 - γ) < 1 := Real.rpow_lt_one hq0.le hq1 (sub_pos.mpr hγ1)
  have hgeom_tail : Summable fun k : ℕ ↦ (q ^ (1 - γ)) ^ (k + (N + 1)) :=
    (summable_nat_add_iff (N + 1)).mpr (summable_geometric_of_lt_one hr_pos.le hr_lt1)
  have hr_sum_le :
      ∑' k : ℕ, G.rightWeight (k + (N + 1)) * |f (G.rightNode (k + (N + 1)))| ≤
        C * ((1 - q) / (1 - q ^ (1 - γ))) * q ^ ((1 - γ) * (N + 1)) * (b - s₀) ^ (1 - γ) := by
    calc
      ∑' k : ℕ, G.rightWeight (k + (N + 1)) * |f (G.rightNode (k + (N + 1)))|
        ≤ ∑' k : ℕ, (C * (1 - q) * (b - s₀) ^ (1 - γ)) * (q ^ (1 - γ)) ^ (k + (N + 1)) :=
          hr_abs.tsum_le_tsum
            (fun k ↦ affine_singular_right_term_le hq0 hq1 hab has hsb hγ1 hf (k + (N + 1)))
            (hgeom_tail.mul_left _)
      _ = (C * (1 - q) * (b - s₀) ^ (1 - γ)) * (q ^ (1 - γ)) ^ (N + 1) / (1 - q ^ (1 - γ)) :=
          tsum_geometric_tail_mul hr_pos.le hr_lt1 N
      _ = C * ((1 - q) / (1 - q ^ (1 - γ))) * q ^ ((1 - γ) * (N + 1)) * (b - s₀) ^ (1 - γ) := by
          rw [rpow_pow_eq_rpow_mul_nat hq0 (N + 1)]
          push_cast
          ring
  have hl_sum_le :
      ∑' k : ℕ, G.leftWeight (k + (N + 1)) * |f (G.leftNode (k + (N + 1)))| ≤
        C * ((1 - q) / (1 - q ^ (1 - γ))) * q ^ ((1 - γ) * (N + 1)) * (s₀ - a) ^ (1 - γ) := by
    calc
      ∑' k : ℕ, G.leftWeight (k + (N + 1)) * |f (G.leftNode (k + (N + 1)))|
        ≤ ∑' k : ℕ, (C * (1 - q) * (s₀ - a) ^ (1 - γ)) * (q ^ (1 - γ)) ^ (k + (N + 1)) :=
          hl_abs.tsum_le_tsum
            (fun k ↦ affine_singular_left_term_le hq0 hq1 hab has hsb hγ1 hf (k + (N + 1)))
            (hgeom_tail.mul_left _)
      _ = (C * (1 - q) * (s₀ - a) ^ (1 - γ)) * (q ^ (1 - γ)) ^ (N + 1) / (1 - q ^ (1 - γ)) :=
          tsum_geometric_tail_mul hr_pos.le hr_lt1 N
      _ = C * ((1 - q) / (1 - q ^ (1 - γ))) * q ^ ((1 - γ) * (N + 1)) * (s₀ - a) ^ (1 - γ) := by
          rw [rpow_pow_eq_rpow_mul_nat hq0 (N + 1)]
          push_cast
          ring
  rw [G.betaIntegral_sub_truncQuad_eq_tsum hf_int N]
  calc
    |(∑' k : ℕ, G.rightWeight (k + (N + 1)) * f (G.rightNode (k + (N + 1)))) +
        (∑' k : ℕ, G.leftWeight (k + (N + 1)) * f (G.leftNode (k + (N + 1))))|
      ≤ |∑' k : ℕ, G.rightWeight (k + (N + 1)) * f (G.rightNode (k + (N + 1)))| +
          |∑' k : ℕ, G.leftWeight (k + (N + 1)) * f (G.leftNode (k + (N + 1)))| :=
        abs_add_le _ _
    _ ≤ C * ((1 - q) / (1 - q ^ (1 - γ))) * q ^ ((1 - γ) * (N + 1)) * (b - s₀) ^ (1 - γ) +
          C * ((1 - q) / (1 - q ^ (1 - γ))) * q ^ ((1 - γ) * (N + 1)) * (s₀ - a) ^ (1 - γ) :=
        add_le_add
          ((abs_tsum_weighted_le (fun k ↦ G.rightWeight_nonneg _) hr_abs).trans hr_sum_le)
          ((abs_tsum_weighted_le (fun k ↦ G.leftWeight_nonneg _) hl_abs).trans hl_sum_le)
    _ = C * ((1 - q) / (1 - q ^ (1 - γ))) * q ^ ((1 - γ) * (N + 1)) *
          ((b - s₀) ^ (1 - γ) + (s₀ - a) ^ (1 - γ)) := by ring

end BetaGrid

end Papers.arxiv_2607_06439
