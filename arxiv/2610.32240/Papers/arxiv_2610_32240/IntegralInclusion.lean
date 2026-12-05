module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ismat Beg, Muhammad Aslam Javed, "Nadler
   Theorem on Generalized Metric Spaces with Weighted Graphs", arXiv:2610.32240,
   https://arxiv.org/abs/2610.32240. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.MeasureTheory.Constructions.MeasurableSelection
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2610_32240.FixedPoint

import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-!
# Nonlinear Set-Valued Integral Inclusions on Continuous Function Spaces

This module formalizes the nonlinear set-valued integral inclusion application on the Banach space
$C([0, 1], \mathbb{R})$ equipped with the power-supremum distance
$d(x, y) = \|x - y\|_\infty^p$ ($p \ge 1$):

1. **Power-supremum generalized metric (`supPowDist`)**: convexity bound
   $(a + b)^p \le 2^{p-1}(a^p + b^p)$, relaxed triangle inequality with constant $M = 2^{p-1}$,
   $b$-metric and generalized metric compatibility with the uniform-convergence uniformity on
   $C([0, 1], \mathbb{R})$, strict failure of the $M = 1$ triangle inequality when $p > 1$, and
   unboundedness of $C([0, 1], \mathbb{R})$ under `supPowDist p`.
2. **Set-valued integral inclusion (`IsIntegralInclusionSolution`)**: existence theorem
   `exists_integralInclusionSolution` for $x(t) \in \int_0^t \Gamma(s, x(s))\,ds$ under nonempty
   compact values, Effros measurability in $s$, linear growth, Hausdorff Lipschitz continuity in
   $u$, and $2^{p-1} \kappa^p < 1$, proved via Carathéodory Effros measurability and an
   approximate-selection Filippov–Picard iteration built from `MeasureTheory.castaingSeq`.
3. **Set-valued integral operator, Rademacher non-closedness counterexample, and quadratic
   $b$-metric witness**: the set-valued integral operator `integralInclusionOp`, fixed-point
   equivalence `isIntegralInclusionSolution_iff_mem_integralInclusionOp`, Rademacher square-wave
   refutation `not_isClosed_integralInclusionOp_twoPoint` of closedness of $F(0)$ for non-convex
   compact values $\Gamma_0(s, u) = \{-1, 1\}$, and a concrete state- and time-dependent witness
   `exists_integralInclusionSolution_quadratic_bmetric` in the genuine $b$-metric regime $p = 2$.

## Main declarations

- `supPowDist`, `rpow_add_le_two_rpow_mul_add`, `isRelaxedTriangleWith_supPowDist`,
  `isBMetric_supPowDist`, `isGeneralizedMetric_supPowDist`,
  `not_isRelaxedTriangleWith_one_supPowDist`, `not_isBoundedSet_univ_supPowDist`
- `IsIntegralInclusionSolution`, `exists_integralInclusionSolution`
- `integralInclusionOp`, `isIntegralInclusionSolution_iff_mem_integralInclusionOp`,
  `not_isClosed_integralInclusionOp_twoPoint`, `exists_not_isClosed_integralInclusionOp`,
  `exists_integralInclusionSolution_quadratic_bmetric`

## Source correspondence

- `Beg.tex`, Section `\label{sec:applications}`:
  - Power-supremum $b$-metric on $C[0, 1]$: `supPowDist`, `rpow_add_le_two_rpow_mul_add`,
    `isRelaxedTriangleWith_supPowDist`, `isBMetric_supPowDist`, `isGeneralizedMetric_supPowDist`,
    `not_isRelaxedTriangleWith_one_supPowDist`, `not_isBoundedSet_univ_supPowDist`.
  - `\eqref{eq:inclusion}`, `\label{thm:inclusion}`: `IsIntegralInclusionSolution`,
    `exists_integralInclusionSolution`, `integralInclusionOp`,
    `isIntegralInclusionSolution_iff_mem_integralInclusionOp`,
    `exists_integralInclusionSolution_quadratic_bmetric`.

## Formalization Notes

- In `Beg.tex` (line 627), the proof of `\label{thm:inclusion}`
  asserts that the set-valued integral operator $F(x)$ is closed in $C[0, 1]$ solely from
  compactness of the values $\Gamma(s, u)$, without assuming convexity of $\Gamma(s, u)$. For
  non-convex compact values this intermediate closedness step does not hold in general: the
  constant two-point multifunction $\Gamma_0(s, u) = \{-1, 1\}$ satisfies all hypotheses of
  `\label{thm:inclusion}` (for instance with $p = 2$, $c = 1$, $\kappa = 0$), yet $F(0)$ is not
  closed in $C([0, 1], \mathbb{R})$ (`not_isClosed_integralInclusionOp_twoPoint`,
  `exists_not_isClosed_integralInclusionOp`), because primitives of high-frequency $\{-1, 1\}$
  square waves converge uniformly to $0 \notin F(0)$. Meanwhile, the theorem statement
  `\label{thm:inclusion}` itself holds unconditionally as stated without convexity
  (`exists_integralInclusionSolution`), proved directly via a Castaing approximate-selection
  Filippov–Picard iteration.
-/

public section

open Filter Function MeasureTheory Set
open scoped Topology Uniformity

namespace Papers.arxiv_2610_32240

/-! ### Power-Supremum Generalized Metric on $C([0, 1], \mathbb{R})$ -/

section SupPowDist

/-- Power-supremum distance $d(x, y) = \|x - y\|_\infty^p$ on $C([0, 1], \mathbb{R})$. -/
@[expose]
noncomputable def supPowDist (p : ℝ) (x y : C(Set.Icc (0 : ℝ) 1, ℝ)) : ℝ :=
  ‖x - y‖ ^ p

lemma supPowDist_def (p : ℝ) (x y : C(Set.Icc (0 : ℝ) 1, ℝ)) :
    supPowDist p x y = ‖x - y‖ ^ p := rfl

@[simp, grind =]
lemma supPowDist_apply (p : ℝ) (x y : C(Set.Icc (0 : ℝ) 1, ℝ)) :
    supPowDist p x y = ‖x - y‖ ^ p := rfl

/-- Convexity inequality $(a + b)^p \le 2^{p - 1} (a^p + b^p)$ for $a, b \ge 0$ and $p \ge 1$. -/
theorem rpow_add_le_two_rpow_mul_add {a b p : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hp : 1 ≤ p) :
    (a + b) ^ p ≤ 2 ^ (p - 1) * (a ^ p + b ^ p) := by
  have hconv := (convexOn_rpow hp).2 ha hb (by positivity : (0 : ℝ) ≤ 1 / 2)
    (by positivity : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) + 1 / 2 = 1)
  simp only [smul_eq_mul] at hconv
  have hmid : 1 / 2 * a + 1 / 2 * b = (a + b) / 2 := by ring
  have hrhs : 1 / 2 * a ^ p + 1 / 2 * b ^ p = (a ^ p + b ^ p) / 2 := by ring
  rw [hmid, Real.div_rpow (add_nonneg ha hb) zero_le_two, hrhs] at hconv
  have h2p_pos : (0 : ℝ) < (2 : ℝ) ^ p := Real.rpow_pos_of_pos zero_lt_two p
  have hmul := (div_le_iff₀ h2p_pos).mp hconv
  have hpow : (2 : ℝ) ^ (p - 1) = (2 : ℝ) ^ p / 2 := by
    rw [Real.rpow_sub zero_lt_two p 1, Real.rpow_one]
  calc
    (a + b) ^ p ≤ (a ^ p + b ^ p) / 2 * 2 ^ p := hmul
    _ = (2 ^ p / 2) * (a ^ p + b ^ p) := by ring
    _ = 2 ^ (p - 1) * (a ^ p + b ^ p) := by rw [← hpow]

/-- For $p \ge 1$, `supPowDist p` satisfies the relaxed triangle inequality with constant
$M = 2^{p - 1}$. -/
theorem isRelaxedTriangleWith_supPowDist {p : ℝ} (hp : 1 ≤ p) :
    IsRelaxedTriangleWith (2 ^ (p - 1)) (supPowDist p) := by
  rw [isRelaxedTriangleWith_iff]
  refine ⟨Real.one_le_rpow (by norm_num) (by linarith), fun x y z ↦ ?_⟩
  simp only [supPowDist_apply]
  have htri : ‖x - z‖ ≤ ‖x - y‖ + ‖y - z‖ := by
    simpa only [sub_add_sub_cancel] using norm_add_le (x - y) (y - z)
  exact (Real.rpow_le_rpow (norm_nonneg _) htri (by linarith)).trans
    (rpow_add_le_two_rpow_mul_add (norm_nonneg _) (norm_nonneg _) hp)

/-- For $p \ge 1$, `supPowDist p` is a symmetric $b$-metric on $C([0, 1], \mathbb{R})$ with
constant $2^{p - 1}$. -/
theorem isBMetric_supPowDist {p : ℝ} (hp : 1 ≤ p) :
    BMetric.IsBMetric (2 ^ (p - 1)) (supPowDist p) := by
  rw [isBMetric_iff_symm_and_relaxedTriangle]
  refine ⟨fun x y ↦ Real.rpow_nonneg (norm_nonneg _) p, fun x y ↦ ?_,
    fun x y ↦ by simp only [supPowDist_apply, norm_sub_rev],
    isRelaxedTriangleWith_supPowDist hp⟩
  simp only [supPowDist_apply]
  rw [Real.rpow_eq_zero (norm_nonneg _) (by linarith : p ≠ 0), norm_sub_eq_zero_iff]

/-- For $p \ge 1$, `supPowDist p` is a generalized metric compatible with the uniform-convergence
uniformity on $C([0, 1], \mathbb{R})$. -/
theorem isGeneralizedMetric_supPowDist {p : ℝ} (hp : 1 ≤ p) :
    IsGeneralizedMetric (supPowDist p) := by
  have hb := isBMetric_supPowDist hp
  have hp_pos : 0 < p := zero_lt_one.trans_le hp
  have hp_ne : p ≠ 0 := hp_pos.ne'
  rw [isGeneralizedMetric_iff]
  refine ⟨hb.nonneg, fun _ _ ↦ hb.eq_zero_iff, HasSymmetryModulus.of_symm hb.symm,
    (isRelaxedTriangleWith_supPowDist hp).hasTriangleModulus, ?_⟩
  refine Metric.uniformity_basis_dist_le.to_hasBasis
    (fun r hr ↦ ⟨r ^ p, Real.rpow_pos_of_pos hr p, ?_⟩)
    (fun ε hε ↦ ⟨ε ^ p⁻¹, Real.rpow_pos_of_pos hε p⁻¹, ?_⟩)
  · rintro ⟨x, y⟩ hxy
    rw [mem_entourage_iff, supPowDist_apply] at hxy
    rw [mem_ofPred_eq, dist_eq_norm]
    have h1 := Real.rpow_le_rpow (Real.rpow_nonneg (norm_nonneg _) p) hxy.1
      (inv_nonneg.mpr hp_pos.le)
    rwa [Real.rpow_rpow_inv (norm_nonneg _) hp_ne, Real.rpow_rpow_inv hr.le hp_ne] at h1
  · rintro ⟨x, y⟩ (hxy : dist x y ≤ ε ^ p⁻¹)
    rw [dist_eq_norm] at hxy
    rw [mem_entourage_iff, supPowDist_apply, supPowDist_apply, norm_sub_rev y x]
    have h1 := Real.rpow_le_rpow (norm_nonneg _) hxy hp_pos.le
    rw [Real.rpow_inv_rpow hε.le hp_ne] at h1
    exact ⟨h1, h1⟩

/-- For $p > 1$, `supPowDist p` strictly violates the ordinary triangle inequality ($M = 1$), so
$(C([0, 1], \mathbb{R}), \mathrm{supPowDist}\;p)$ is a genuine non-metric $b$-metric space. -/
theorem not_isRelaxedTriangleWith_one_supPowDist {p : ℝ} (hp : 1 < p) :
    ¬ IsRelaxedTriangleWith 1 (supPowDist p) := by
  rw [isRelaxedTriangleWith_iff]
  rintro ⟨_, htri⟩
  let u : C(Set.Icc (0 : ℝ) 1, ℝ) := 1
  have hu2 : (2 : ℝ) ≤ ‖u + u‖ := by
    calc (2 : ℝ) = ‖(u + u) ⟨0, le_rfl, zero_le_one⟩‖ := by
          simp only [u, ContinuousMap.add_apply, ContinuousMap.one_apply, Real.norm_eq_abs]
          norm_num
      _ ≤ ‖u + u‖ := (u + u).norm_coe_le_norm ⟨0, le_rfl, zero_le_one⟩
  have hstep := htri (u + u) u 0
  simp only [supPowDist_apply, add_sub_cancel_right, sub_zero, u, norm_one, Real.one_rpow,
    one_mul] at hstep
  have hpow : (2 : ℝ) ^ p ≤ ‖u + u‖ ^ p := Real.rpow_le_rpow zero_le_two hu2 (by linarith)
  have hgt : (2 : ℝ) < (2 : ℝ) ^ p := by
    simpa only [Real.rpow_one] using Real.rpow_lt_rpow_of_exponent_lt one_lt_two hp
  linarith

/-- For every $p \ge 1$, the whole space $C([0, 1], \mathbb{R})$ is unbounded with respect to
`supPowDist p`. -/
theorem not_isBoundedSet_univ_supPowDist {p : ℝ} (hp : 1 ≤ p) :
    ¬ BMetric.IsBoundedSet (supPowDist p) (Set.univ : Set C(Set.Icc (0 : ℝ) 1, ℝ)) := by
  rw [BMetric.isBoundedSet_iff]
  rintro ⟨M, hM0, hM⟩
  let f : C(Set.Icc (0 : ℝ) 1, ℝ) := ContinuousMap.const _ (M + 2)
  have hle : supPowDist p f 0 ≤ M := hM f trivial 0 trivial
  rw [supPowDist_apply, sub_zero] at hle
  have hnorm : M + 2 ≤ ‖f‖ := by
    have hval := f.norm_coe_le_norm ⟨0, le_rfl, zero_le_one⟩
    simpa [f, Real.norm_eq_abs, abs_of_nonneg (by linarith : 0 ≤ M + 2)] using hval
  have hpow1 : M + 2 ≤ (M + 2) ^ p := by
    simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_le (by linarith : 1 ≤ M + 2) hp
  have hpow2 : (M + 2) ^ p ≤ ‖f‖ ^ p :=
    Real.rpow_le_rpow (by linarith) hnorm (by linarith)
  linarith

end SupPowDist

/-! ### Nonlinear Set-Valued Integral Inclusion and Existence Theorem -/

section IntegralInclusion

/-- A continuous function $x \in C([0, 1], \mathbb{R})$ is a solution of the nonlinear set-valued
integral inclusion $x(t) \in \int_0^t \Gamma(s, x(s))\,ds$ if there exists an interval-integrable
function $g : \mathbb{R} \to \mathbb{R}$ on $[0, 1]$ with $g(s) \in \Gamma(s, x(s))$ for every
$s \in [0, 1]$ and $x(t) = \int_0^t g(s)\,ds$ for every $t \in [0, 1]$. -/
@[expose]
def IsIntegralInclusionSolution (Γ : Set.Icc (0 : ℝ) 1 → ℝ → Set ℝ)
    (x : C(Set.Icc (0 : ℝ) 1, ℝ)) : Prop :=
  ∃ g : ℝ → ℝ, IntervalIntegrable g MeasureTheory.volume 0 1 ∧
    (∀ s : Set.Icc (0 : ℝ) 1, g s ∈ Γ s (x s)) ∧
    ∀ t : Set.Icc (0 : ℝ) 1, x t = ∫ s in (0 : ℝ)..(t : ℝ), g s

lemma isIntegralInclusionSolution_def (Γ : Set.Icc (0 : ℝ) 1 → ℝ → Set ℝ)
    (x : C(Set.Icc (0 : ℝ) 1, ℝ)) :
    IsIntegralInclusionSolution Γ x =
      (∃ g : ℝ → ℝ, IntervalIntegrable g MeasureTheory.volume 0 1 ∧
        (∀ s : Set.Icc (0 : ℝ) 1, g s ∈ Γ s (x s)) ∧
        ∀ t : Set.Icc (0 : ℝ) 1, x t = ∫ s in (0 : ℝ)..(t : ℝ), g s) := rfl

@[grind =]
lemma isIntegralInclusionSolution_iff {Γ : Set.Icc (0 : ℝ) 1 → ℝ → Set ℝ}
    {x : C(Set.Icc (0 : ℝ) 1, ℝ)} :
    IsIntegralInclusionSolution Γ x ↔
      ∃ g : ℝ → ℝ, IntervalIntegrable g MeasureTheory.volume 0 1 ∧
        (∀ s : Set.Icc (0 : ℝ) 1, g s ∈ Γ s (x s)) ∧
        ∀ t : Set.Icc (0 : ℝ) 1, x t = ∫ s in (0 : ℝ)..(t : ℝ), g s := Iff.rfl

private lemma kappa_nonneg_of_hausdorffDist_le {κ : ℝ} {Γ : Set.Icc (0 : ℝ) 1 → ℝ → Set ℝ}
    (hΓ_lip : ∀ s u v, Metric.hausdorffDist (Γ s u) (Γ s v) ≤ κ * |u - v|) : 0 ≤ κ :=
  calc
    (0 : ℝ) ≤ Metric.hausdorffDist (Γ ⟨0, le_rfl, zero_le_one⟩ 1)
        (Γ ⟨0, le_rfl, zero_le_one⟩ 0) := Metric.hausdorffDist_nonneg
    _ ≤ κ * |(1 : ℝ) - 0| := hΓ_lip ⟨0, le_rfl, zero_le_one⟩ 1 0
    _ = κ := by norm_num

private lemma kappa_lt_one_of_two_rpow_mul_lt_one {p κ : ℝ} (hp : 1 ≤ p)
    (hκ : 2 ^ (p - 1) * κ ^ p < 1) : κ < 1 := by
  by_contra hge; push Not at hge
  have h2 : (1 : ℝ) ≤ 2 ^ (p - 1) := Real.one_le_rpow (by norm_num) (by linarith)
  have hkp : (1 : ℝ) ≤ κ ^ p := Real.one_le_rpow hge (by linarith)
  nlinarith

private lemma abs_le_of_mem_of_sSup_abs_le {c : ℝ} {Γ : Set.Icc (0 : ℝ) 1 → ℝ → Set ℝ}
    (hΓ_compact : ∀ s u, IsCompact (Γ s u))
    (hΓ_growth : ∀ s u, sSup (abs '' Γ s u) ≤ c * (1 + |u|))
    (s : Set.Icc (0 : ℝ) 1) (u : ℝ) {z : ℝ} (hz : z ∈ Γ s u) :
    |z| ≤ c * (1 + |u|) :=
  (le_csSup ((hΓ_compact s u).image continuous_abs).bddAbove ⟨z, hz, rfl⟩).trans (hΓ_growth s u)

private lemma hausdorffEDist_ne_top_of_compact {Γ : Set.Icc (0 : ℝ) 1 → ℝ → Set ℝ}
    (hΓ_ne : ∀ s u, (Γ s u).Nonempty) (hΓ_compact : ∀ s u, IsCompact (Γ s u))
    (s : Set.Icc (0 : ℝ) 1) (u v : ℝ) :
    Metric.hausdorffEDist (Γ s u) (Γ s v) ≠ ⊤ :=
  Metric.hausdorffEDist_ne_top_of_nonempty_of_bounded
    (hΓ_ne s u) (hΓ_ne s v) (hΓ_compact s u).isBounded (hΓ_compact s v).isBounded

private lemma isEffrosMeasurable_comp_continuous {κ : ℝ} {Γ : Set.Icc (0 : ℝ) 1 → ℝ → Set ℝ}
    (hΓ_ne : ∀ s u, (Γ s u).Nonempty) (hΓ_compact : ∀ s u, IsCompact (Γ s u))
    (hΓ_meas : ∀ u, MeasureTheory.IsEffrosMeasurable (fun s ↦ Γ s u))
    (hΓ_lip : ∀ s u v, Metric.hausdorffDist (Γ s u) (Γ s v) ≤ κ * |u - v|)
    (x : C(Set.Icc (0 : ℝ) 1, ℝ)) :
    MeasureTheory.IsEffrosMeasurable (fun s ↦ Γ s (x s)) := by
  have hκ0 : 0 ≤ κ := kappa_nonneg_of_hausdorffDist_le hΓ_lip
  have hball : ∀ (c₀ r : ℝ), 0 < r →
      MeasurableSet (SetValuedMap.preimage (fun s ↦ Γ s (x s)) (Metric.ball c₀ r)) := by
    intro c₀ r hr
    let A : ℕ → ℚ → Set (Set.Icc (0 : ℝ) 1) := fun m w ↦
      {s | κ * |x s - (w : ℝ)| < 1 / ((m : ℝ) + 1) ∧ 1 / ((m : ℝ) + 1) < r} ∩
        SetValuedMap.preimage (fun s ↦ Γ s (w : ℝ)) (Metric.ball c₀ (r - 1 / ((m : ℝ) + 1)))
    have h_eq : SetValuedMap.preimage (fun s ↦ Γ s (x s)) (Metric.ball c₀ r) =
        ⋃ (m : ℕ) (w : ℚ), A m w := by
      ext s
      simp only [SetValuedMap.mem_preimage_iff, mem_iUnion, A, mem_inter_iff, mem_ofPred_eq]
      constructor
      · rintro ⟨z, hzΓ, hzball⟩
        rw [Metric.mem_ball] at hzball
        have hgap : 0 < (r - dist z c₀) / 2 := by linarith
        rcases exists_nat_one_div_lt hgap with ⟨m, hm⟩
        set δ : ℝ := 1 / ((m : ℝ) + 1)
        have hδ_pos : 0 < δ := by positivity
        have hδ_step : 0 < δ / (κ + 1) := div_pos hδ_pos (by linarith)
        rcases exists_rat_btwn (by linarith : x s - δ / (κ + 1) < x s + δ / (κ + 1)) with
          ⟨w, hw₁, hw₂⟩
        have habs_w : |x s - (w : ℝ)| < δ / (κ + 1) := abs_lt.mpr ⟨by linarith, by linarith⟩
        have hmul_w : (κ + 1) * |x s - (w : ℝ)| < δ := by
          have := (lt_div_iff₀ (by linarith : 0 < κ + 1)).mp habs_w
          linarith
        have hκw : κ * |x s - (w : ℝ)| < δ :=
          lt_of_le_of_lt (by nlinarith [abs_nonneg (x s - (w : ℝ))]) hmul_w
        have hhd : Metric.hausdorffDist (Γ s (x s)) (Γ s (w : ℝ)) < δ :=
          (hΓ_lip s (x s) (w : ℝ)).trans_lt hκw
        rcases Metric.exists_dist_lt_of_hausdorffDist_lt hzΓ hhd
            (hausdorffEDist_ne_top_of_compact hΓ_ne hΓ_compact s (x s) (w : ℝ)) with
          ⟨y, hyΓ, hzy⟩
        refine ⟨m, w, ⟨hκw, by linarith [dist_nonneg (x := z) (y := c₀)]⟩, y, hyΓ, ?_⟩
        rw [Metric.mem_ball]
        have htri : dist y c₀ ≤ dist y z + dist z c₀ := dist_triangle y z c₀
        rw [dist_comm y z] at htri
        linarith
      · rintro ⟨m, w, ⟨hκw, hδr⟩, y, hyΓ, hyball⟩
        rw [Metric.mem_ball] at hyball
        have hhd : Metric.hausdorffDist (Γ s (w : ℝ)) (Γ s (x s)) < 1 / ((m : ℝ) + 1) := by
          have hlip := hΓ_lip s (w : ℝ) (x s)
          rw [abs_sub_comm] at hlip
          exact hlip.trans_lt hκw
        rcases Metric.exists_dist_lt_of_hausdorffDist_lt hyΓ hhd
            (hausdorffEDist_ne_top_of_compact hΓ_ne hΓ_compact s (w : ℝ) (x s)) with
          ⟨z, hzΓ, hyz⟩
        refine ⟨z, hzΓ, ?_⟩
        rw [Metric.mem_ball]
        have htri : dist z c₀ ≤ dist z y + dist y c₀ := dist_triangle z y c₀
        rw [dist_comm z y] at htri
        linarith
    rw [h_eq]
    refine MeasurableSet.iUnion fun m ↦ MeasurableSet.iUnion fun w ↦ ?_
    have hcont : Continuous (fun s : Set.Icc (0 : ℝ) 1 ↦ κ * |x s - (w : ℝ)|) :=
      continuous_const.mul (continuous_abs.comp (x.continuous.sub continuous_const))
    have hopen : IsOpen {s : Set.Icc (0 : ℝ) 1 | κ * |x s - (w : ℝ)| < 1 / ((m : ℝ) + 1)} :=
      isOpen_lt hcont continuous_const
    have hpre : MeasurableSet
        (SetValuedMap.preimage (fun s ↦ Γ s (w : ℝ)) (Metric.ball c₀ (r - 1 / ((m : ℝ) + 1)))) :=
      (MeasureTheory.isEffrosMeasurable_iff.mp (hΓ_meas (w : ℝ))) _ Metric.isOpen_ball
    exact (hopen.measurableSet.inter (MeasurableSet.const _)).inter hpre
  classical
  rw [MeasureTheory.isEffrosMeasurable_iff]
  intro U hU
  let B : ℚ × ℚ → Set ℝ := fun p ↦
    if 0 < (p.2 : ℝ) ∧ Metric.ball (p.1 : ℝ) (p.2 : ℝ) ⊆ U then
      Metric.ball (p.1 : ℝ) (p.2 : ℝ)
    else ∅
  have hU_eq : U = ⋃ p : ℚ × ℚ, B p := by
    refine Subset.antisymm (fun z hz ↦ ?_) (iUnion_subset fun p ↦ ?_)
    · rcases Metric.isOpen_iff.mp hU z hz with ⟨ε, hε, hsub⟩
      rcases exists_rat_btwn (half_pos hε) with ⟨r, hr0, hrε⟩
      have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr0
      rcases exists_rat_btwn (by linarith : z - (r : ℝ) < z + (r : ℝ)) with ⟨q, hq₁, hq₂⟩
      have hzq : z ∈ Metric.ball (q : ℝ) (r : ℝ) := by
        rw [Metric.mem_ball, Real.dist_eq, abs_lt]
        exact ⟨by linarith, by linarith⟩
      have hq_sub : Metric.ball (q : ℝ) (r : ℝ) ⊆ U := fun y hy ↦ hsub <| by
        rw [Metric.mem_ball] at hy hzq ⊢
        have htri : dist y z ≤ dist y (q : ℝ) + dist (q : ℝ) z := dist_triangle y (q : ℝ) z
        rw [dist_comm (q : ℝ) z] at htri
        linarith
      refine mem_iUnion.mpr ⟨(q, r), ?_⟩
      simp only [B, hr_pos, hq_sub, and_self, ↓reduceIte]
      exact hzq
    · dsimp only [B]
      split_ifs with hp
      · exact hp.2
      · exact empty_subset U
  rw [hU_eq, SetValuedMap.preimage_iUnion]
  refine MeasurableSet.iUnion fun p ↦ ?_
  dsimp only [B]
  split_ifs with hp
  · exact hball (p.1 : ℝ) (p.2 : ℝ) hp.1
  · simp only [SetValuedMap.preimage_empty, MeasurableSet.empty]

private lemma exists_measurable_approx_selection {κ : ℝ} {Γ : Set.Icc (0 : ℝ) 1 → ℝ → Set ℝ}
    (hΓ_ne : ∀ s u, (Γ s u).Nonempty) (hΓ_compact : ∀ s u, IsCompact (Γ s u))
    (hΓ_meas : ∀ u, MeasureTheory.IsEffrosMeasurable (fun s ↦ Γ s u))
    (hΓ_lip : ∀ s u v, Metric.hausdorffDist (Γ s u) (Γ s v) ≤ κ * |u - v|)
    (x x' : C(Set.Icc (0 : ℝ) 1, ℝ)) {g : Set.Icc (0 : ℝ) 1 → ℝ} (hg_meas : Measurable g)
    (hg_mem : ∀ s, g s ∈ Γ s (x s)) {ε : ℝ} (hε : 0 < ε) :
    ∃ g' : Set.Icc (0 : ℝ) 1 → ℝ, Measurable g' ∧ (∀ s, g' s ∈ Γ s (x' s)) ∧
      ∀ s, |g s - g' s| ≤ κ * ‖x - x'‖ + ε := by
  classical
  have hκ0 : 0 ≤ κ := kappa_nonneg_of_hausdorffDist_le hΓ_lip
  have hne' : ∀ s, (Γ s (x' s)).Nonempty := fun s ↦ hΓ_ne s (x' s)
  have hcl' : ∀ s, IsClosed (Γ s (x' s)) := fun s ↦ (hΓ_compact s (x' s)).isClosed
  have hmeas' : MeasureTheory.IsEffrosMeasurable (fun s ↦ Γ s (x' s)) :=
    isEffrosMeasurable_comp_continuous hΓ_ne hΓ_compact hΓ_meas hΓ_lip x'
  let u : ℕ → Set.Icc (0 : ℝ) 1 → ℝ := MeasureTheory.castaingSeq hne' hcl' hmeas'
  have hu_meas : ∀ k, Measurable (u k) := MeasureTheory.measurable_castaingSeq hne' hcl' hmeas'
  have hu_mem : ∀ k s, u k s ∈ Γ s (x' s) := MeasureTheory.castaingSeq_mem hne' hcl' hmeas'
  have hu_dense : ∀ s, closure (Set.range (fun k ↦ u k s)) = Γ s (x' s) :=
    MeasureTheory.closure_range_castaingSeq_eq hne' hcl' hmeas'
  let P : ℕ → Set.Icc (0 : ℝ) 1 → Prop := fun k s ↦ |g s - u k s| < κ * ‖x - x'‖ + ε
  have hex : ∀ s, ∃ k, P k s := fun s ↦ by
    have hpt : |x s - x' s| ≤ ‖x - x'‖ := by
      simpa only [ContinuousMap.sub_apply, Real.norm_eq_abs] using (x - x').norm_coe_le_norm s
    have hhd : Metric.hausdorffDist (Γ s (x s)) (Γ s (x' s)) < κ * ‖x - x'‖ + ε / 2 := by
      have h1 := (hΓ_lip s (x s) (x' s)).trans (mul_le_mul_of_nonneg_left hpt hκ0)
      linarith
    rcases Metric.exists_dist_lt_of_hausdorffDist_lt (hg_mem s) hhd
        (hausdorffEDist_ne_top_of_compact hΓ_ne hΓ_compact s (x s) (x' s)) with
      ⟨z, hzΓ, hgz⟩
    rw [← hu_dense s, Metric.mem_closure_range_iff] at hzΓ
    rcases hzΓ (ε / 2) (half_pos hε) with ⟨k, hzk⟩
    refine ⟨k, ?_⟩
    dsimp only [P]
    rw [← Real.dist_eq]
    have htri : dist (g s) (u k s) ≤ dist (g s) z + dist z (u k s) := dist_triangle _ z _
    linarith
  have hP_meas : ∀ k, MeasurableSet {s | P k s} := fun k ↦
    measurableSet_lt (continuous_abs.measurable.comp (hg_meas.sub (hu_meas k))) measurable_const
  refine ⟨fun s ↦ u (Nat.find (hex s)) s, Measurable.find hu_meas hP_meas hex,
    fun s ↦ hu_mem (Nat.find (hex s)) s, fun s ↦ (Nat.find_spec (hex s)).le⟩

private noncomputable def extendByZero (g : Set.Icc (0 : ℝ) 1 → ℝ) (s : ℝ) : ℝ := by
  classical exact if hs : s ∈ Set.Icc (0 : ℝ) 1 then g ⟨s, hs⟩ else 0

private lemma extendByZero_coe (g : Set.Icc (0 : ℝ) 1 → ℝ) (s : Set.Icc (0 : ℝ) 1) :
    extendByZero g (s : ℝ) = g s := by simp only [extendByZero, s.2, ↓reduceDIte]

private lemma extendByZero_of_notMem (g : Set.Icc (0 : ℝ) 1 → ℝ) {s : ℝ}
    (hs : s ∉ Set.Icc (0 : ℝ) 1) : extendByZero g s = 0 := by
  simp only [extendByZero, hs, ↓reduceDIte]

private lemma measurable_extendByZero {g : Set.Icc (0 : ℝ) 1 → ℝ} (hg : Measurable g) :
    Measurable (extendByZero g) := by
  classical
  intro U hU
  have hemb : MeasurableEmbedding (Subtype.val : Set.Icc (0 : ℝ) 1 → ℝ) :=
    MeasurableEmbedding.subtype_coe measurableSet_Icc
  have h_eq : extendByZero g ⁻¹' U = (Subtype.val '' (g ⁻¹' U)) ∪
      ((Set.Icc (0 : ℝ) 1)ᶜ ∩ if (0 : ℝ) ∈ U then Set.univ else ∅) := by
    ext s; constructor
    · intro hsU; by_cases hs : s ∈ Set.Icc (0 : ℝ) 1
      · exact Or.inl ⟨⟨s, hs⟩, by simpa only [mem_preimage, extendByZero_coe g ⟨s, hs⟩] using hsU,
          rfl⟩
      · have h0U : (0 : ℝ) ∈ U := by
          simpa only [mem_preimage, extendByZero_of_notMem g hs] using hsU
        exact Or.inr ⟨hs, by simp only [h0U, ↓reduceIte, mem_univ]⟩
    · rintro (⟨⟨t, ht⟩, htU, rfl⟩ | ⟨hs, h0⟩)
      · simpa only [mem_preimage, extendByZero_coe g ⟨t, ht⟩] using htU
      · split_ifs at h0 with h0U
        · simpa only [mem_preimage, extendByZero_of_notMem g hs] using h0U
        · exact h0.elim
  rw [h_eq]
  refine (hemb.measurableSet_image.mpr (hg hU)).union (measurableSet_Icc.compl.inter ?_)
  split_ifs <;> [exact MeasurableSet.univ; exact MeasurableSet.empty]

private lemma norm_extendByZero_le {g : Set.Icc (0 : ℝ) 1 → ℝ} {B : ℝ} (hB : 0 ≤ B)
    (hg : ∀ s, |g s| ≤ B) (s : ℝ) : ‖extendByZero g s‖ ≤ B := by
  rw [Real.norm_eq_abs]
  by_cases hs : s ∈ Set.Icc (0 : ℝ) 1
  · simpa only [extendByZero_coe g ⟨s, hs⟩] using hg ⟨s, hs⟩
  · simpa only [extendByZero_of_notMem g hs, abs_zero] using hB

private lemma intervalIntegrable_extendByZero {g : Set.Icc (0 : ℝ) 1 → ℝ} (hg : Measurable g)
    {B : ℝ} (hB : 0 ≤ B) (hbdd : ∀ s, |g s| ≤ B) (a b : ℝ) :
    IntervalIntegrable (extendByZero g) MeasureTheory.volume a b :=
  (intervalIntegrable_const (c := B)).mono_fun' (measurable_extendByZero hg).aestronglyMeasurable
    (Eventually.of_forall fun s ↦ norm_extendByZero_le hB hbdd s)

private noncomputable def primitiveMap (g : Set.Icc (0 : ℝ) 1 → ℝ) (hg : Measurable g)
    {B : ℝ} (hB : 0 ≤ B) (hbdd : ∀ s, |g s| ≤ B) : C(Set.Icc (0 : ℝ) 1, ℝ) where
  toFun t := ∫ s in (0 : ℝ)..(t : ℝ), extendByZero g s
  continuous_toFun :=
    (intervalIntegral.continuous_primitive (intervalIntegrable_extendByZero hg hB hbdd) 0).comp
      continuous_subtype_val

private lemma primitiveMap_apply (g : Set.Icc (0 : ℝ) 1 → ℝ) (hg : Measurable g)
    {B : ℝ} (hB : 0 ≤ B) (hbdd : ∀ s, |g s| ≤ B) (t : Set.Icc (0 : ℝ) 1) :
    primitiveMap g hg hB hbdd t = ∫ s in (0 : ℝ)..(t : ℝ), extendByZero g s := rfl

private lemma dist_extendByZero_le {g₁ g₂ : Set.Icc (0 : ℝ) 1 → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (hdiff : ∀ s, |g₁ s - g₂ s| ≤ M) (s : ℝ) :
    ‖extendByZero g₁ s - extendByZero g₂ s‖ ≤ M := by
  rw [Real.norm_eq_abs]
  by_cases hs : s ∈ Set.Icc (0 : ℝ) 1
  · simpa only [extendByZero_coe g₁ ⟨s, hs⟩, extendByZero_coe g₂ ⟨s, hs⟩] using hdiff ⟨s, hs⟩
  · simpa only [extendByZero_of_notMem g₁ hs, extendByZero_of_notMem g₂ hs, sub_self,
      abs_zero] using hM

private lemma norm_primitiveMap_sub_le {g₁ g₂ : Set.Icc (0 : ℝ) 1 → ℝ}
    (hg₁ : Measurable g₁) (hg₂ : Measurable g₂) {B₁ B₂ M : ℝ} (hB₁ : 0 ≤ B₁) (hB₂ : 0 ≤ B₂)
    (hbdd₁ : ∀ s, |g₁ s| ≤ B₁) (hbdd₂ : ∀ s, |g₂ s| ≤ B₂) (hM : 0 ≤ M)
    (hdiff : ∀ s, |g₁ s - g₂ s| ≤ M) :
    ‖primitiveMap g₁ hg₁ hB₁ hbdd₁ - primitiveMap g₂ hg₂ hB₂ hbdd₂‖ ≤ M := by
  refine (ContinuousMap.norm_le _ hM).mpr fun t ↦ ?_
  rw [ContinuousMap.sub_apply, primitiveMap_apply, primitiveMap_apply,
    ← intervalIntegral.integral_sub (intervalIntegrable_extendByZero hg₁ hB₁ hbdd₁ 0 (t : ℝ))
      (intervalIntegrable_extendByZero hg₂ hB₂ hbdd₂ 0 (t : ℝ))]
  have h1 := intervalIntegral.norm_integral_le_of_norm_le_const
    (a := (0 : ℝ)) (b := (t : ℝ)) (C := M)
    fun s _ ↦ dist_extendByZero_le hM hdiff s
  have ht0 : 0 ≤ (t : ℝ) := t.2.1
  have ht1 : (t : ℝ) ≤ 1 := t.2.2
  rw [sub_zero, abs_of_nonneg ht0] at h1
  exact h1.trans (by nlinarith)

private lemma summable_of_linear_contraction_add_geom {κ : ℝ} (hκ0 : 0 ≤ κ) (hκ1 : κ < 1)
    {d : ℕ → ℝ} (hd0 : ∀ n, 0 ≤ d n)
    (hrec : ∀ n, d (n + 1) ≤ κ * d n + (1 / 2 : ℝ) ^ (n + 1)) :
    Summable d := by
  have hhalf : ∀ N : ℕ, (∑ k ∈ Finset.range N, (1 / 2 : ℝ) ^ (k + 1)) ≤ 1 := by
    intro N
    have hid : (∑ k ∈ Finset.range N, (1 / 2 : ℝ) ^ (k + 1)) = 1 - (1 / 2 : ℝ) ^ N := by
      induction N with
      | zero => simp
      | succ n ih =>
        rw [Finset.sum_range_succ, ih]
        ring
    rw [hid]
    linarith [pow_nonneg (by positivity : (0 : ℝ) ≤ 1 / 2) N]
  have hden : 0 < 1 - κ := sub_pos.mpr hκ1
  refine summable_of_sum_range_le hd0 (c := (d 0 + 1) / (1 - κ)) fun M ↦ ?_
  cases M with
  | zero =>
    simp only [Finset.range_zero, Finset.sum_empty]
    exact div_nonneg (by linarith [hd0 0]) hden.le
  | succ N =>
    rw [le_div_iff₀ hden]
    have hsum_rec : (∑ k ∈ Finset.range N, d (k + 1)) ≤
        κ * (∑ k ∈ Finset.range N, d k) + ∑ k ∈ Finset.range N, (1 / 2 : ℝ) ^ (k + 1) := by
      calc
        (∑ k ∈ Finset.range N, d (k + 1)) ≤
            ∑ k ∈ Finset.range N, (κ * d k + (1 / 2 : ℝ) ^ (k + 1)) :=
          Finset.sum_le_sum fun k _ ↦ hrec k
        _ = κ * (∑ k ∈ Finset.range N, d k) + ∑ k ∈ Finset.range N, (1 / 2 : ℝ) ^ (k + 1) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    have hshift : (∑ k ∈ Finset.range (N + 1), d k) =
        (∑ k ∈ Finset.range N, d (k + 1)) + d 0 := Finset.sum_range_succ' d N
    have hsplit : (∑ k ∈ Finset.range (N + 1), d k) =
        (∑ k ∈ Finset.range N, d k) + d N := Finset.sum_range_succ d N
    have hhalfN := hhalf N
    have hdN : 0 ≤ κ * d N := mul_nonneg hκ0 (hd0 N)
    nlinarith

private lemma pointwise_growth_bound {c : ℝ} {Γ : Set.Icc (0 : ℝ) 1 → ℝ → Set ℝ}
    (hΓ_compact : ∀ s u, IsCompact (Γ s u)) (hc : 0 < c)
    (hΓ_growth : ∀ s u, sSup (abs '' Γ s u) ≤ c * (1 + |u|))
    (y : C(Set.Icc (0 : ℝ) 1, ℝ)) {h : Set.Icc (0 : ℝ) 1 → ℝ}
    (hh : ∀ s, h s ∈ Γ s (y s)) (s : Set.Icc (0 : ℝ) 1) :
    |h s| ≤ c * (1 + ‖y‖) := by
  have h1 := abs_le_of_mem_of_sSup_abs_le hΓ_compact hΓ_growth s (y s) (hh s)
  have h2 : |y s| ≤ ‖y‖ := by simpa only [Real.norm_eq_abs] using y.norm_coe_le_norm s
  exact h1.trans (mul_le_mul_of_nonneg_left (by linarith) hc.le)

private noncomputable def picardNextX {c : ℝ} {Γ : Set.Icc (0 : ℝ) 1 → ℝ → Set ℝ}
    (hΓ_compact : ∀ s u, IsCompact (Γ s u)) (hc : 0 < c)
    (hΓ_growth : ∀ s u, sSup (abs '' Γ s u) ≤ c * (1 + |u|))
    (st : {q : C(Set.Icc (0 : ℝ) 1, ℝ) × (Set.Icc (0 : ℝ) 1 → ℝ) //
      Measurable q.2 ∧ ∀ s, q.2 s ∈ Γ s (q.1 s)}) :
    C(Set.Icc (0 : ℝ) 1, ℝ) :=
  primitiveMap st.1.2 st.2.1 (mul_nonneg hc.le (by linarith [norm_nonneg st.1.1]))
    (pointwise_growth_bound hΓ_compact hc hΓ_growth st.1.1 st.2.2)

private noncomputable def picardSeq {c κ : ℝ} {Γ : Set.Icc (0 : ℝ) 1 → ℝ → Set ℝ}
    (hΓ_ne : ∀ s u, (Γ s u).Nonempty) (hΓ_compact : ∀ s u, IsCompact (Γ s u))
    (hΓ_meas : ∀ u, MeasureTheory.IsEffrosMeasurable (fun s ↦ Γ s u)) (hc : 0 < c)
    (hΓ_growth : ∀ s u, sSup (abs '' Γ s u) ≤ c * (1 + |u|))
    (hΓ_lip : ∀ s u v, Metric.hausdorffDist (Γ s u) (Γ s v) ≤ κ * |u - v|)
    (n : ℕ) : {q : C(Set.Icc (0 : ℝ) 1, ℝ) × (Set.Icc (0 : ℝ) 1 → ℝ) //
      Measurable q.2 ∧ ∀ s, q.2 s ∈ Γ s (q.1 s)} :=
  Nat.rec
    (let x₀ : C(Set.Icc (0 : ℝ) 1, ℝ) := 0
     let hne₀ : ∀ s, (Γ s (x₀ s)).Nonempty := fun s ↦ hΓ_ne s (x₀ s)
     let hcl₀ : ∀ s, IsClosed (Γ s (x₀ s)) := fun s ↦ (hΓ_compact s (x₀ s)).isClosed
     let hEff₀ := isEffrosMeasurable_comp_continuous hΓ_ne hΓ_compact hΓ_meas hΓ_lip x₀
     ⟨(x₀, MeasureTheory.measurableSelection hne₀ hcl₀ hEff₀),
       MeasureTheory.measurable_measurableSelection hne₀ hcl₀ hEff₀,
       MeasureTheory.measurableSelection_mem hne₀ hcl₀ hEff₀⟩)
    (fun k st ↦
      let x' := picardNextX hΓ_compact hc hΓ_growth st
      let hex := exists_measurable_approx_selection hΓ_ne hΓ_compact hΓ_meas hΓ_lip
        st.1.1 x' st.2.1 st.2.2 (pow_pos (by norm_num : (0 : ℝ) < 1 / 2) (k + 1))
      ⟨(x', Classical.choose hex), (Classical.choose_spec hex).1, (Classical.choose_spec hex).2.1⟩)
    n

private lemma exists_picardSeq {c κ : ℝ} {Γ : Set.Icc (0 : ℝ) 1 → ℝ → Set ℝ}
    (hΓ_ne : ∀ s u, (Γ s u).Nonempty) (hΓ_compact : ∀ s u, IsCompact (Γ s u))
    (hΓ_meas : ∀ u, MeasureTheory.IsEffrosMeasurable (fun s ↦ Γ s u)) (hc : 0 < c)
    (hΓ_growth : ∀ s u, sSup (abs '' Γ s u) ≤ c * (1 + |u|))
    (hΓ_lip : ∀ s u v, Metric.hausdorffDist (Γ s u) (Γ s v) ≤ κ * |u - v|) :
    ∃ (x : ℕ → C(Set.Icc (0 : ℝ) 1, ℝ)) (g : ℕ → Set.Icc (0 : ℝ) 1 → ℝ),
      (∀ n, Measurable (g n)) ∧ (∀ n s, g n s ∈ Γ s (x n s)) ∧
      (∀ n t, x (n + 1) t = ∫ s in (0 : ℝ)..(t : ℝ), extendByZero (g n) s) ∧
      (∀ n, ‖x (n + 2) - x (n + 1)‖ ≤ κ * ‖x (n + 1) - x n‖ + (1 / 2 : ℝ) ^ (n + 1)) ∧
      (∀ n s, |g (n + 1) s - g n s| ≤ κ * ‖x (n + 1) - x n‖ + (1 / 2 : ℝ) ^ (n + 1)) := by
  have hκ0 : 0 ≤ κ := kappa_nonneg_of_hausdorffDist_le hΓ_lip
  let seq := picardSeq hΓ_ne hΓ_compact hΓ_meas hc hΓ_growth hΓ_lip
  have hx_next : ∀ n, (seq (n + 1)).1.1 = picardNextX hΓ_compact hc hΓ_growth (seq n) :=
    fun _ ↦ rfl
  have hg_diff : ∀ n s, |(seq (n + 1)).1.2 s - (seq n).1.2 s| ≤
      κ * ‖(seq (n + 1)).1.1 - (seq n).1.1‖ + (1 / 2 : ℝ) ^ (n + 1) := fun n s ↦ by
    let hex := exists_measurable_approx_selection hΓ_ne hΓ_compact hΓ_meas hΓ_lip
      (seq n).1.1 (picardNextX hΓ_compact hc hΓ_growth (seq n)) (seq n).2.1 (seq n).2.2
      (pow_pos (by norm_num : (0 : ℝ) < 1 / 2) (n + 1))
    have hsp : |(seq n).1.2 s - (seq (n + 1)).1.2 s| ≤
        κ * ‖(seq n).1.1 - (seq (n + 1)).1.1‖ + (1 / 2 : ℝ) ^ (n + 1) :=
      (Classical.choose_spec hex).2.2 s
    rwa [abs_sub_comm, norm_sub_rev] at hsp
  refine ⟨fun n ↦ (seq n).1.1, fun n ↦ (seq n).1.2,
    fun n ↦ (seq n).2.1, fun n ↦ (seq n).2.2, fun _ _ ↦ rfl, fun n ↦ ?_, hg_diff⟩
  dsimp only; rw [hx_next (n + 1), hx_next n]
  exact norm_primitiveMap_sub_le (seq (n + 1)).2.1 (seq n).2.1
    (mul_nonneg hc.le (by linarith [norm_nonneg (seq (n + 1)).1.1]))
    (mul_nonneg hc.le (by linarith [norm_nonneg (seq n).1.1]))
    (pointwise_growth_bound hΓ_compact hc hΓ_growth (seq (n + 1)).1.1 (seq (n + 1)).2.2)
    (pointwise_growth_bound hΓ_compact hc hΓ_growth (seq n).1.1 (seq n).2.2)
    (by positivity) (hg_diff n)

private lemma tendsto_eval_of_tendsto {u : ℕ → C(Set.Icc (0 : ℝ) 1, ℝ)}
    {uStar : C(Set.Icc (0 : ℝ) 1, ℝ)} (hu : Tendsto u atTop (nhds uStar))
    (s : Set.Icc (0 : ℝ) 1) : Tendsto (fun n ↦ u n s) atTop (nhds (uStar s)) :=
  tendsto_iff_dist_tendsto_zero.mpr <|
    squeeze_zero (fun _ ↦ dist_nonneg) (fun _ ↦ ContinuousMap.dist_apply_le_dist s)
      (tendsto_iff_dist_tendsto_zero.mp hu)

/-- **Existence theorem for nonlinear set-valued integral inclusions**: let $p \ge 1$ and let
$\Gamma : [0, 1] \times \mathbb{R} \to \mathcal{P}(\mathbb{R})$ have nonempty compact values such
that $s \mapsto \Gamma(s, u)$ is Effros measurable for each $u \in \mathbb{R}$,
$\sup \{|z| : z \in \Gamma(s, u)\} \le c(1 + |u|)$ for some $c > 0$,
$H_{\mathbb{R}}(\Gamma(s, u), \Gamma(s, v)) \le \kappa |u - v|$ for all $s \in [0, 1]$ and
$u, v \in \mathbb{R}$, and $2^{p - 1} \kappa^p < 1$. Then the integral inclusion
$x(t) \in \int_0^t \Gamma(s, x(s))\,ds$ admits a solution $x \in C([0, 1], \mathbb{R})$. -/
theorem exists_integralInclusionSolution {p c κ : ℝ} (hp : 1 ≤ p)
    {Γ : Set.Icc (0 : ℝ) 1 → ℝ → Set ℝ}
    (hΓ_ne : ∀ s u, (Γ s u).Nonempty)
    (hΓ_compact : ∀ s u, IsCompact (Γ s u))
    (hΓ_meas : ∀ u, MeasureTheory.IsEffrosMeasurable (fun s ↦ Γ s u))
    (hc : 0 < c)
    (hΓ_growth : ∀ s u, sSup (abs '' Γ s u) ≤ c * (1 + |u|))
    (hΓ_lip : ∀ s u v, Metric.hausdorffDist (Γ s u) (Γ s v) ≤ κ * |u - v|)
    (hκ : 2 ^ (p - 1) * κ ^ p < 1) :
    ∃ x : C(Set.Icc (0 : ℝ) 1, ℝ), IsIntegralInclusionSolution Γ x := by
  have hκ0 : 0 ≤ κ := kappa_nonneg_of_hausdorffDist_le hΓ_lip
  have hκ1 : κ < 1 := kappa_lt_one_of_two_rpow_mul_lt_one hp hκ
  rcases exists_picardSeq hΓ_ne hΓ_compact hΓ_meas hc hΓ_growth hΓ_lip with
    ⟨x, g, hg_meas, hg_mem, hx_int, hx_step, hg_step⟩
  have hd_sum : Summable (fun n ↦ ‖x (n + 1) - x n‖) :=
    summable_of_linear_contraction_add_geom hκ0 hκ1 (fun _ ↦ norm_nonneg _) hx_step
  have hgeom_sum : Summable (fun n : ℕ ↦ (1 / 2 : ℝ) ^ (n + 1)) := by
    simpa only [pow_succ'] using (summable_geometric_two.mul_left (1 / 2 : ℝ))
  have hδ_sum : Summable (fun n ↦ κ * ‖x (n + 1) - x n‖ + (1 / 2 : ℝ) ^ (n + 1)) :=
    (hd_sum.mul_left κ).add hgeom_sum
  have hx_cauchy : CauchySeq x :=
    cauchySeq_of_dist_le_of_summable (fun n ↦ ‖x (n + 1) - x n‖)
      (fun n ↦ ((dist_eq_norm (x n) (x (n + 1))).trans (norm_sub_rev (x n) (x (n + 1)))).le)
      hd_sum
  rcases cauchySeq_tendsto_of_complete hx_cauchy with ⟨xStar, hx_tendsto⟩
  have hδ_nonneg : ∀ n, 0 ≤ κ * ‖x (n + 1) - x n‖ + (1 / 2 : ℝ) ^ (n + 1) :=
    fun n ↦ by positivity
  have hgExt_step : ∀ s n, dist (extendByZero (g n) s) (extendByZero (g (n + 1)) s) ≤
      κ * ‖x (n + 1) - x n‖ + (1 / 2 : ℝ) ^ (n + 1) := fun s n ↦ by
    rw [Real.dist_eq, abs_sub_comm, ← Real.norm_eq_abs]
    exact dist_extendByZero_le (hδ_nonneg n) (hg_step n) s
  have hgExt_conv : ∀ s, ∃ l : ℝ, Tendsto (fun n ↦ extendByZero (g n) s) atTop (nhds l) :=
    fun s ↦ cauchySeq_tendsto_of_complete
      (cauchySeq_of_dist_le_of_summable _ (hgExt_step s) hδ_sum)
  choose gStar hgStar_tendsto using hgExt_conv
  have hgStar_meas : Measurable gStar :=
    measurable_of_tendsto_metrizable (fun n ↦ measurable_extendByZero (hg_meas n))
      (tendsto_pi_nhds.mpr hgStar_tendsto)
  have hB₀ : 0 ≤ c * (1 + ‖x 0‖) := mul_nonneg hc.le (by linarith [norm_nonneg (x 0)])
  have hgExt_dom : ∀ n s, ‖extendByZero (g n) s‖ ≤
      c * (1 + ‖x 0‖) + ∑' m, (κ * ‖x (m + 1) - x m‖ + (1 / 2 : ℝ) ^ (m + 1)) := fun n s ↦ by
    have h0s : ‖extendByZero (g 0) s‖ ≤ c * (1 + ‖x 0‖) :=
      norm_extendByZero_le hB₀ (pointwise_growth_bound hΓ_compact hc hΓ_growth (x 0) (hg_mem 0)) s
    have hdist0_range : ∀ k, dist (extendByZero (g 0) s) (extendByZero (g k) s) ≤
        ∑ m ∈ Finset.range k, (κ * ‖x (m + 1) - x m‖ + (1 / 2 : ℝ) ^ (m + 1)) := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        rw [Finset.sum_range_succ]
        exact (dist_triangle _ (extendByZero (g k) s) _).trans (add_le_add ih (hgExt_step s k))
    have hdist0n : dist (extendByZero (g 0) s) (extendByZero (g n) s) ≤
        ∑' m, (κ * ‖x (m + 1) - x m‖ + (1 / 2 : ℝ) ^ (m + 1)) :=
      (hdist0_range n).trans (hδ_sum.sum_le_tsum _ fun m _ ↦ hδ_nonneg m)
    have htri : ‖extendByZero (g n) s‖ ≤
        ‖extendByZero (g 0) s‖ + dist (extendByZero (g 0) s) (extendByZero (g n) s) := by
      rw [dist_eq_norm, norm_sub_rev]
      simpa only [add_sub_cancel] using
        norm_add_le (extendByZero (g 0) s) (extendByZero (g n) s - extendByZero (g 0) s)
    exact htri.trans (add_le_add h0s hdist0n)
  have hgStar_dom : ∀ s, ‖gStar s‖ ≤
      c * (1 + ‖x 0‖) + ∑' m, (κ * ‖x (m + 1) - x m‖ + (1 / 2 : ℝ) ^ (m + 1)) := fun s ↦
    le_of_tendsto (continuous_norm.continuousAt.tendsto.comp (hgStar_tendsto s))
      (Eventually.of_forall fun n ↦ hgExt_dom n s)
  have hgStar_int : IntervalIntegrable gStar MeasureTheory.volume 0 1 :=
    intervalIntegrable_const.mono_fun' hgStar_meas.aestronglyMeasurable
      (Eventually.of_forall hgStar_dom)
  have hgStar_mem : ∀ s : Set.Icc (0 : ℝ) 1, gStar s ∈ Γ s (xStar s) := fun s ↦ by
    rw [(hΓ_compact s (xStar s)).isClosed.mem_iff_infDist_zero (hΓ_ne s (xStar s))]
    have hbound : ∀ n : ℕ, Metric.infDist (gStar s) (Γ s (xStar s)) ≤
        κ * dist (x n s) (xStar s) + dist (gStar s) (extendByZero (g n) s) := fun n ↦ by
      have h1 : Metric.infDist (gStar s) (Γ s (xStar s)) ≤
          Metric.infDist (g n s) (Γ s (xStar s)) + dist (gStar s) (g n s) :=
        Metric.infDist_le_infDist_add_dist
      have h2 : Metric.infDist (g n s) (Γ s (xStar s)) ≤
          Metric.hausdorffDist (Γ s (x n s)) (Γ s (xStar s)) :=
        Metric.infDist_le_hausdorffDist_of_mem (hg_mem n s)
          (hausdorffEDist_ne_top_of_compact hΓ_ne hΓ_compact s (x n s) (xStar s))
      have h3 : Metric.hausdorffDist (Γ s (x n s)) (Γ s (xStar s)) ≤
          κ * dist (x n s) (xStar s) := by
        simpa only [Real.dist_eq] using hΓ_lip s (x n s) (xStar s)
      have h4 : dist (gStar s) (g n s) = dist (gStar s) (extendByZero (g n) s) := by
        rw [extendByZero_coe (g n) s]
      linarith
    have hxt_s : Tendsto (fun n ↦ x n s) atTop (nhds (xStar s)) :=
      tendsto_eval_of_tendsto hx_tendsto s
    have hrhs_zero : Tendsto
        (fun n ↦ κ * dist (x n s) (xStar s) + dist (gStar s) (extendByZero (g n) s))
        atTop (nhds 0) := by
      have ht1 : Tendsto (fun n ↦ dist (x n s) (xStar s)) atTop (nhds 0) :=
        tendsto_iff_dist_tendsto_zero.mp hxt_s
      have ht2 : Tendsto (fun n ↦ dist (gStar s) (extendByZero (g n) s)) atTop (nhds 0) := by
        simpa only [dist_comm] using tendsto_iff_dist_tendsto_zero.mp (hgStar_tendsto s)
      simpa using (ht1.const_mul κ).add ht2
    exact le_antisymm (ge_of_tendsto hrhs_zero (Eventually.of_forall hbound)) Metric.infDist_nonneg
  have hxStar_eq : ∀ t : Set.Icc (0 : ℝ) 1,
      xStar t = ∫ s in (0 : ℝ)..(t : ℝ), gStar s := fun t ↦ by
    have hint_lim : Tendsto (fun n ↦ ∫ s in (0 : ℝ)..(t : ℝ), extendByZero (g n) s) atTop
        (nhds (∫ s in (0 : ℝ)..(t : ℝ), gStar s)) :=
      intervalIntegral.tendsto_integral_filter_of_dominated_convergence _
        (Eventually.of_forall fun n ↦
          (measurable_extendByZero (hg_meas n)).aestronglyMeasurable)
        (Eventually.of_forall fun n ↦ Eventually.of_forall fun s _ ↦ hgExt_dom n s)
        intervalIntegrable_const
        (Eventually.of_forall fun s _ ↦ hgStar_tendsto s)
    have hval_lim : Tendsto (fun n ↦ ∫ s in (0 : ℝ)..(t : ℝ), extendByZero (g n) s) atTop
        (nhds (xStar t)) := by
      have hseq : Tendsto (fun n ↦ x (n + 1) t) atTop (nhds (xStar t)) :=
        tendsto_eval_of_tendsto (hx_tendsto.comp (tendsto_add_atTop_nat 1)) t
      exact hseq.congr fun n ↦ hx_int n t
    exact tendsto_nhds_unique hval_lim hint_lim
  exact ⟨xStar, gStar, hgStar_int, hgStar_mem, hxStar_eq⟩

end IntegralInclusion

/-! ### Set-Valued Integral Operator, Rademacher Counterexample, and Quadratic Witness -/

section IntegralInclusionOpAndCounterexample

/-- Set-valued integral operator $F(x) \subseteq C([0, 1], \mathbb{R})$ mapping
$x \in C([0, 1], \mathbb{R})$ to the set of primitives $y(t) = \int_0^t g(s)\,ds$ of
interval-integrable functions $g : \mathbb{R} \to \mathbb{R}$ satisfying
$g(s) \in \Gamma(s, x(s))$ for Lebesgue-almost every $s \in [0, 1]$. -/
@[expose]
noncomputable def integralInclusionOp (Γ : Set.Icc (0 : ℝ) 1 → ℝ → Set ℝ)
    (x : C(Set.Icc (0 : ℝ) 1, ℝ)) : Set C(Set.Icc (0 : ℝ) 1, ℝ) :=
  {y | ∃ g : ℝ → ℝ, IntervalIntegrable g MeasureTheory.volume 0 1 ∧
    (∀ᵐ s ∂MeasureTheory.volume, ∀ hs : s ∈ Set.Icc (0 : ℝ) 1,
      g s ∈ Γ ⟨s, hs⟩ (x ⟨s, hs⟩)) ∧
    ∀ t : Set.Icc (0 : ℝ) 1, y t = ∫ s in (0 : ℝ)..(t : ℝ), g s}

lemma integralInclusionOp_def (Γ : Set.Icc (0 : ℝ) 1 → ℝ → Set ℝ)
    (x : C(Set.Icc (0 : ℝ) 1, ℝ)) :
    integralInclusionOp Γ x =
      {y | ∃ g : ℝ → ℝ, IntervalIntegrable g MeasureTheory.volume 0 1 ∧
        (∀ᵐ s ∂MeasureTheory.volume, ∀ hs : s ∈ Set.Icc (0 : ℝ) 1,
          g s ∈ Γ ⟨s, hs⟩ (x ⟨s, hs⟩)) ∧
        ∀ t : Set.Icc (0 : ℝ) 1, y t = ∫ s in (0 : ℝ)..(t : ℝ), g s} := rfl

@[simp, grind =]
lemma mem_integralInclusionOp_iff {Γ : Set.Icc (0 : ℝ) 1 → ℝ → Set ℝ}
    {x y : C(Set.Icc (0 : ℝ) 1, ℝ)} :
    y ∈ integralInclusionOp Γ x ↔
      ∃ g : ℝ → ℝ, IntervalIntegrable g MeasureTheory.volume 0 1 ∧
        (∀ᵐ s ∂MeasureTheory.volume, ∀ hs : s ∈ Set.Icc (0 : ℝ) 1,
          g s ∈ Γ ⟨s, hs⟩ (x ⟨s, hs⟩)) ∧
        ∀ t : Set.Icc (0 : ℝ) 1, y t = ∫ s in (0 : ℝ)..(t : ℝ), g s := Iff.rfl

/-- Fixed-point equivalence for the set-valued integral operator: when $\Gamma$ has nonempty
values, $x \in C([0, 1], \mathbb{R})$ solves the integral inclusion if and only if
$x \in F(x)$. -/
theorem isIntegralInclusionSolution_iff_mem_integralInclusionOp
    {Γ : Set.Icc (0 : ℝ) 1 → ℝ → Set ℝ} (hΓ_ne : ∀ s u, (Γ s u).Nonempty)
    (x : C(Set.Icc (0 : ℝ) 1, ℝ)) :
    IsIntegralInclusionSolution Γ x ↔ x ∈ integralInclusionOp Γ x := by
  rw [isIntegralInclusionSolution_iff, mem_integralInclusionOp_iff]
  refine ⟨fun ⟨g, hg_int, hg_mem, hg_eq⟩ ↦
    ⟨g, hg_int, Eventually.of_forall fun s hs ↦ hg_mem ⟨s, hs⟩, hg_eq⟩, ?_⟩
  rintro ⟨g, hg_int, hg_ae, hg_eq⟩
  classical
  let g' : ℝ → ℝ := fun s ↦
    if hs : s ∈ Set.Icc (0 : ℝ) 1 then
      if g s ∈ Γ ⟨s, hs⟩ (x ⟨s, hs⟩) then g s else (hΓ_ne ⟨s, hs⟩ (x ⟨s, hs⟩)).some
    else g s
  have hcongr : g =ᵐ[MeasureTheory.volume] g' := by
    filter_upwards [hg_ae] with s hs_ae
    dsimp only [g']
    split_ifs with hs hmem
    · rfl
    · exact (hmem (hs_ae hs)).elim
    · rfl
  refine ⟨g', hg_int.congr_ae (ae_restrict_of_ae hcongr), fun s ↦ ?_, fun t ↦ ?_⟩
  · simp only [g', s.2, ↓reduceDIte]
    split_ifs with hmem
    · exact hmem
    · exact (hΓ_ne s (x s)).some_mem
  · rw [hg_eq t]
    exact intervalIntegral.integral_congr_ae (hcongr.mono fun _ h _ ↦ h)

private noncomputable def rademacherWave (u : ℝ) : ℝ :=
  if Int.fract u < (1 / 2 : ℝ) then 1 else -1

private lemma rademacherWave_mem (u : ℝ) : rademacherWave u ∈ ({-1, 1} : Set ℝ) := by
  dsimp only [rademacherWave]; split_ifs <;> simp

private lemma norm_rademacherWave_le (u : ℝ) : ‖rademacherWave u‖ ≤ 1 := by
  dsimp only [rademacherWave]; split_ifs <;> norm_num

private lemma measurable_rademacherWave : Measurable rademacherWave :=
  Measurable.ite (measurableSet_lt measurable_fract measurable_const)
    measurable_const measurable_const

private lemma periodic_rademacherWave : Function.Periodic rademacherWave 1 :=
  fun u ↦ by simp only [rademacherWave, Int.fract_add_one]

private lemma intervalIntegrable_rademacherWave (a b : ℝ) :
    IntervalIntegrable rademacherWave MeasureTheory.volume a b :=
  (intervalIntegrable_const (c := (1 : ℝ))).mono_fun'
    measurable_rademacherWave.aestronglyMeasurable (Eventually.of_forall norm_rademacherWave_le)

private lemma integral_rademacherWave_unit : ∫ u in (0 : ℝ)..1, rademacherWave u = 0 := by
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (intervalIntegrable_rademacherWave 0 (1 / 2)) (intervalIntegrable_rademacherWave (1 / 2) 1)]
  have h1 : ∫ u in (0 : ℝ)..(1 / 2 : ℝ), rademacherWave u =
      ∫ _ in (0 : ℝ)..(1 / 2 : ℝ), (1 : ℝ) := by
    refine intervalIntegral.integral_congr_Ioo_of_le (by norm_num) fun u hu ↦ ?_
    simp only [rademacherWave, Int.fract_eq_self.mpr ⟨hu.1.le, by linarith [hu.2]⟩, hu.2,
      ↓reduceIte]
  have h2 : ∫ u in (1 / 2 : ℝ)..1, rademacherWave u =
      ∫ _ in (1 / 2 : ℝ)..1, (-1 : ℝ) := by
    refine intervalIntegral.integral_congr_Ioo_of_le (by norm_num) fun u hu ↦ ?_
    simp only [rademacherWave, Int.fract_eq_self.mpr ⟨by linarith [hu.1], hu.2⟩,
      not_lt.mpr hu.1.le, ↓reduceIte]
  rw [h1, h2]; norm_num

private lemma abs_integral_rademacherWave_le_one (x : ℝ) :
    |∫ u in (0 : ℝ)..x, rademacherWave u| ≤ 1 := by
  have h_unit : ∀ t ∈ Set.Icc (0 : ℝ) 1, |∫ u in (0 : ℝ)..t, rademacherWave u| ≤ 1 := fun t ht ↦ by
    have h := intervalIntegral.norm_integral_le_of_norm_le_const
      (a := (0 : ℝ)) (b := t) (C := (1 : ℝ)) fun u _ ↦ norm_rademacherWave_le u
    rw [Real.norm_eq_abs, sub_zero, abs_of_nonneg ht.1] at h
    exact h.trans (by linarith [ht.2])
  have hne : ((fun t ↦ ∫ u in (0 : ℝ)..t, rademacherWave u) '' Set.Icc (0 : ℝ) 1).Nonempty :=
    (Set.nonempty_Icc.mpr zero_le_one).image _
  have hsup : sSup ((fun t ↦ ∫ u in (0 : ℝ)..t, rademacherWave u) '' Set.Icc (0 : ℝ) 1) ≤ 1 := by
    refine csSup_le hne ?_; rintro _ ⟨t, ht, rfl⟩; exact (le_abs_self _).trans (h_unit t ht)
  have hinf : -1 ≤ sInf ((fun t ↦ ∫ u in (0 : ℝ)..t, rademacherWave u) '' Set.Icc (0 : ℝ) 1) := by
    refine le_csInf hne ?_; rintro _ ⟨t, ht, rfl⟩; exact neg_le_of_abs_le (h_unit t ht)
  have hupper := periodic_rademacherWave.integral_le_sSup_add_zsmul_of_pos
    (intervalIntegrable_rademacherWave 0 1) zero_lt_one x
  have hlower := periodic_rademacherWave.sInf_add_zsmul_le_integral_of_pos
    (intervalIntegrable_rademacherWave 0 1) zero_lt_one x
  rw [integral_rademacherWave_unit, smul_zero, add_zero] at hupper hlower
  exact abs_le.mpr ⟨hinf.trans hlower, hupper.trans hsup⟩

private lemma zero_notMem_integralInclusionOp_twoPoint :
    (0 : C(Set.Icc (0 : ℝ) 1, ℝ)) ∉
      integralInclusionOp (fun _ _ ↦ ({-1, 1} : Set ℝ)) 0 := by
  rw [mem_integralInclusionOp_iff]
  rintro ⟨g, hg_int, hg_ae, hg_zero⟩
  have hderiv := hg_int.ae_hasDerivAt_integral
  rw [Set.uIcc_of_le zero_le_one] at hderiv
  have hbad : ∀ᵐ s ∂MeasureTheory.volume, s ∉ Set.Ioo (0 : ℝ) 1 := by
    filter_upwards [hderiv, hg_ae] with s hs_deriv hs_mem hs_Ioo
    have hs_Icc : s ∈ Set.Icc (0 : ℝ) 1 := Set.Ioo_subset_Icc_self hs_Ioo
    have hd1 : HasDerivAt (fun t ↦ ∫ u in (0 : ℝ)..t, g u) (g s) s :=
      hs_deriv hs_Icc 0 ⟨le_rfl, zero_le_one⟩
    have heq_zero : (fun t ↦ ∫ u in (0 : ℝ)..t, g u) =ᶠ[nhds s] fun _ ↦ (0 : ℝ) := by
      filter_upwards [Ioo_mem_nhds hs_Ioo.1 hs_Ioo.2] with t ht
      exact (hg_zero ⟨t, Set.Ioo_subset_Icc_self ht⟩).symm
    have hd0 : HasDerivAt (fun t ↦ ∫ u in (0 : ℝ)..t, g u) 0 s :=
      (hasDerivAt_const s (0 : ℝ)).congr_of_eventuallyEq heq_zero
    have hg0 : g s = 0 := hd1.unique hd0
    rcases hs_mem hs_Icc with hg_neg | hg_pos
    · linarith
    · linarith [Set.mem_singleton_iff.mp hg_pos]
  have hvol_zero : MeasureTheory.volume (Set.Ioo (0 : ℝ) 1) = 0 := by
    have h1 := ae_iff.mp hbad
    simpa only [Classical.not_not, Set.ofPred_mem_eq] using h1
  rw [Real.volume_Ioo] at hvol_zero
  norm_num at hvol_zero

/-- **Rademacher square-wave counterexample**: for the non-convex compact-valued constant
multifunction $\Gamma_0(s, u) = \{-1, 1\}$, the image $F(0)$ under `integralInclusionOp` is not
closed in $C([0, 1], \mathbb{R})$. -/
theorem not_isClosed_integralInclusionOp_twoPoint :
    ¬ IsClosed (integralInclusionOp (fun _ _ ↦ ({-1, 1} : Set ℝ)) 0) := by
  intro hclosed
  let gSeq : ℕ → ℝ → ℝ := fun n s ↦ rademacherWave (((n : ℝ) + 1) * s)
  have hgSeq_int : ∀ n a b, IntervalIntegrable (gSeq n) MeasureTheory.volume a b := fun n a b ↦
    (intervalIntegrable_const (c := (1 : ℝ))).mono_fun'
      (measurable_rademacherWave.comp
        (measurable_const.mul measurable_id)).aestronglyMeasurable
      (Eventually.of_forall fun s ↦ norm_rademacherWave_le _)
  let ySeq : ℕ → C(Set.Icc (0 : ℝ) 1, ℝ) := fun n ↦
    ⟨fun t ↦ ∫ s in (0 : ℝ)..(t : ℝ), gSeq n s,
      (intervalIntegral.continuous_primitive (hgSeq_int n) 0).comp continuous_subtype_val⟩
  have hy_mem : ∀ n, ySeq n ∈ integralInclusionOp (fun _ _ ↦ ({-1, 1} : Set ℝ)) 0 := fun n ↦ by
    rw [mem_integralInclusionOp_iff]
    exact ⟨gSeq n, hgSeq_int n 0 1,
      Eventually.of_forall fun s _ ↦ rademacherWave_mem _, fun _ ↦ rfl⟩
  have hy_norm : ∀ n, ‖ySeq n‖ ≤ 1 / ((n : ℝ) + 1) := fun n ↦ by
    have hn_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    refine (ContinuousMap.norm_le _ (by positivity)).mpr fun t ↦ ?_
    change ‖∫ s in (0 : ℝ)..(t : ℝ), rademacherWave (((n : ℝ) + 1) * s)‖ ≤ 1 / ((n : ℝ) + 1)
    rw [intervalIntegral.integral_comp_mul_left rademacherWave hn_pos.ne', mul_zero, smul_eq_mul,
      Real.norm_eq_abs, abs_mul, abs_inv, abs_of_pos hn_pos]
    have habs := abs_integral_rademacherWave_le_one (((n : ℝ) + 1) * (t : ℝ))
    calc
      ((n : ℝ) + 1)⁻¹ * |∫ u in (0 : ℝ)..(((n : ℝ) + 1) * (t : ℝ)), rademacherWave u| ≤
          ((n : ℝ) + 1)⁻¹ * 1 := mul_le_mul_of_nonneg_left habs (inv_nonneg.mpr hn_pos.le)
      _ = 1 / ((n : ℝ) + 1) := by ring
  have hy_tendsto : Tendsto ySeq atTop (nhds 0) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun n ↦ norm_nonneg _)
      (fun n ↦ by simpa only [sub_zero] using hy_norm n)
      tendsto_one_div_add_atTop_nhds_zero_nat
  exact zero_notMem_integralInclusionOp_twoPoint
    (hclosed.mem_of_tendsto hy_tendsto (Eventually.of_forall hy_mem))

/-- **Joint verification of hypotheses and non-closedness of $F(0)$**: there exists a multifunction
$\Gamma_0 : [0, 1] \times \mathbb{R} \to \mathcal{P}(\mathbb{R})$ (namely
$\Gamma_0(s, u) = \{-1, 1\}$) satisfying all hypotheses of `exists_integralInclusionSolution` at
$p = 2$, $c = 1$, and $\kappa = 0$, while `integralInclusionOp Γ₀ 0` is not closed in
$C([0, 1], \mathbb{R})$. -/
theorem exists_not_isClosed_integralInclusionOp :
    ∃ Γ₀ : Set.Icc (0 : ℝ) 1 → ℝ → Set ℝ,
      (∀ s u, (Γ₀ s u).Nonempty) ∧ (∀ s u, IsCompact (Γ₀ s u)) ∧
      (∀ u, MeasureTheory.IsEffrosMeasurable (fun s ↦ Γ₀ s u)) ∧
      (∀ s u, sSup (abs '' Γ₀ s u) ≤ 1 * (1 + |u|)) ∧
      (∀ s u v, Metric.hausdorffDist (Γ₀ s u) (Γ₀ s v) ≤ 0 * |u - v|) ∧
      (2 : ℝ) ^ ((2 : ℝ) - 1) * (0 : ℝ) ^ (2 : ℝ) < 1 ∧
      ¬ IsClosed (integralInclusionOp Γ₀ 0) := by
  refine ⟨fun _ _ ↦ ({-1, 1} : Set ℝ), fun _ _ ↦ ⟨-1, by simp⟩,
    fun _ _ ↦ isCompact_singleton.insert (-1), fun _ ↦ MeasureTheory.isEffrosMeasurable_const _,
    fun _ u ↦ ?_, fun _ _ _ ↦ ?_, by norm_num, not_isClosed_integralInclusionOp_twoPoint⟩
  · refine csSup_le (Set.Nonempty.image abs ⟨-1, by simp⟩) ?_
    rintro _ ⟨z, hz, rfl⟩
    have hu0 : 0 ≤ |u| := abs_nonneg u
    rcases hz with rfl | hz1
    · linarith [show |(-1 : ℝ)| = 1 by norm_num]
    · rw [Set.mem_singleton_iff.mp hz1]; linarith [show |(1 : ℝ)| = 1 by norm_num]
  · simp only [Metric.hausdorffDist_self_zero, zero_mul, le_rfl]

/-- **Concrete quadratic $b$-metric witness ($p = 2$, $M = 2 > 1$)**: the time- and
state-dependent multifunction $\Gamma(s, u) = [s + u / 4,\; s + u / 4 + 1 / 2]$ satisfies all
hypotheses of `exists_integralInclusionSolution` with $p = 2$, $c = 2$, and $\kappa = 1 / 4$
($2^{2 - 1} (1 / 4)^2 = 1 / 8 < 1$), so the integral inclusion
$x(t) \in \int_0^t [s + x(s) / 4,\; s + x(s) / 4 + 1 / 2]\,ds$ admits a solution in
$C([0, 1], \mathbb{R})$. -/
theorem exists_integralInclusionSolution_quadratic_bmetric :
    ∃ x : C(Set.Icc (0 : ℝ) 1, ℝ),
      IsIntegralInclusionSolution
        (fun (s : Set.Icc (0 : ℝ) 1) (u : ℝ) ↦
          Set.Icc ((s : ℝ) + u / 4) ((s : ℝ) + u / 4 + 1 / 2)) x := by
  refine exists_integralInclusionSolution (p := 2) (c := 2) (κ := 1 / 4) (by norm_num)
    (fun _ _ ↦ Set.nonempty_Icc.mpr (by linarith)) (fun _ _ ↦ isCompact_Icc) (fun u ↦ ?_)
    (by norm_num) (fun s u ↦ ?_) (fun s u v ↦ ?_) (by norm_num)
  · rw [MeasureTheory.isEffrosMeasurable_iff]; intro U hU
    have h_eq : SetValuedMap.preimage
        (fun s : Set.Icc (0 : ℝ) 1 ↦ Set.Icc ((s : ℝ) + u / 4) ((s : ℝ) + u / 4 + 1 / 2)) U =
        ⋃ θ ∈ Set.Icc (0 : ℝ) (1 / 2),
          (fun s : Set.Icc (0 : ℝ) 1 ↦ (s : ℝ) + u / 4 + θ) ⁻¹' U := by
      ext s; simp only [SetValuedMap.mem_preimage_iff, mem_iUnion, mem_preimage]
      exact ⟨fun ⟨z, ⟨hz₁, hz₂⟩, hzU⟩ ↦ ⟨z - ((s : ℝ) + u / 4), ⟨by linarith, by linarith⟩,
          by simpa only [add_sub_cancel] using hzU⟩,
        fun ⟨θ, ⟨hθ₁, hθ₂⟩, hθU⟩ ↦ ⟨(s : ℝ) + u / 4 + θ, ⟨by linarith, by linarith⟩, hθU⟩⟩
    rw [h_eq]
    exact (isOpen_biUnion fun θ _ ↦ hU.preimage
      ((continuous_subtype_val.add continuous_const).add continuous_const)).measurableSet
  · refine csSup_le ((Set.nonempty_Icc.mpr (by linarith)).image abs) ?_
    rintro _ ⟨z, ⟨hz₁, hz₂⟩, rfl⟩
    rw [abs_le]; constructor <;> linarith [s.2.1, s.2.2, neg_abs_le u, le_abs_self u]
  · refine Metric.hausdorffDist_le_of_mem_dist (by positivity)
      (fun z hz ↦ ⟨z - u / 4 + v / 4, ⟨by linarith [hz.1], by linarith [hz.2]⟩, ?_⟩)
      (fun w hw ↦ ⟨w - v / 4 + u / 4, ⟨by linarith [hw.1], by linarith [hw.2]⟩, ?_⟩)
    · rw [Real.dist_eq, show z - (z - u / 4 + v / 4) = (1 / 4 : ℝ) * (u - v) by ring,
        abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / 4)]
    · rw [Real.dist_eq, show w - (w - v / 4 + u / 4) = (1 / 4 : ℝ) * (v - u) by ring,
        abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / 4), abs_sub_comm]

end IntegralInclusionOpAndCounterexample

end Papers.arxiv_2610_32240
