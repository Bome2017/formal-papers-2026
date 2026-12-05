module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shalini Rana, Naveen Kumar Jain, "Sharp
   Bohr-Type inequalities for certain classes of close-to-convex functions", arXiv:2605.22930,
   https://arxiv.org/abs/2605.22930. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Complex.PositiveRealPart
public import PaperLib.Analysis.Prestarlike.Basic
public import PaperLib.Analysis.UnivalentFunctions.CloseToConvex
public import PaperLib.Analysis.UnivalentFunctions.Starlike
public import Mathlib.Topology.MetricSpace.HausdorffDistance

import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.Analysis.Calculus.Deriv.InjOn
import TauCeti.Analysis.Complex.Conformal.ImageSimplyConnected
import TauCeti.Analysis.Complex.Conformal.Inverse.Function

/-!
# Close-to-Convex Subclasses $\mathcal{C}_1, \mathcal{C}_2, \mathcal{C}_3$ and Bohr Radii

Defines the three Silverman–Telage subclasses $\mathcal{C}_1$, $\mathcal{C}_2$, and $\mathcal{C}_3$
of normalized analytic functions on `Metric.ball (0 : ℂ) 1` (`Papers.arxiv_2605_22930.IsClassC1`,
`IsClassC2`, `IsClassC3`), the Euclidean boundary distance $d(f(0), \partial f(\mathbb{D}))$
(`boundaryDistAtZero`), and shared analytic machinery: unnormalized Carathéodory multiplier
estimates, sharp coefficient/distortion/growth bounds for normalized convex functions, Cauchy
product Taylor formulas, radial lower-growth-to-boundary-distance bounds, and power-series/root
helpers.

## Main declarations

- `Papers.arxiv_2605_22930.IsConvexUnivalentAtZero`: convex analytic functions
  $g(z) = b_1 z + \dots$ on `Metric.ball (0 : ℂ) 1` with `0 < (deriv g 0).re`.
- `Papers.arxiv_2605_22930.IsClassC1`, `Papers.arxiv_2605_22930.IsClassC2`,
  `Papers.arxiv_2605_22930.IsClassC3`: the three close-to-convex subclasses on
  `Metric.ball (0 : ℂ) 1`.
- `Papers.arxiv_2605_22930.boundaryDistAtZero`: Euclidean distance from `f 0` to
  `frontier (f '' Metric.ball 0 1)`.
- `Papers.arxiv_2605_22930.caratheodory_unnorm_bounds`: coefficient and modulus bounds for
  `z ↦ (p 0)⁻¹ * p z` when `0 < (p z).re` on `Metric.ball 0 1`.
- `Papers.arxiv_2605_22930.norm_taylorCoeffZero_le_one_of_isConvexAnalytic`,
  `Papers.arxiv_2605_22930.norm_deriv_bounds_of_isConvexAnalytic`,
  `Papers.arxiv_2605_22930.norm_bounds_of_isConvexAnalytic`: Marx–Strohhäcker / Robertson
  coefficient, distortion, and growth bounds for normalized convex functions.
- `Papers.arxiv_2605_22930.le_boundaryDistAtZero_of_radial_lower_bound`,
  `Papers.arxiv_2605_22930.boundaryDistAtZero_eq_of_radial_tendsto`: lower bound and radial
  attainment for `boundaryDistAtZero`.

## Source correspondence

In `main.tex` (`arXiv:2605.22930`):

- Section 1 (`\label{eq23}`, lines 104–124): `IsConvexUnivalentAtZero`,
  `IsClassC1`, `IsClassC2`, `IsClassC3`, `boundaryDistAtZero`.
- Auxiliary bounds used across Sections 2–4: `caratheodory_unnorm_bounds`,
  `norm_taylorCoeffZero_le_one_of_isConvexAnalytic`, `norm_deriv_bounds_of_isConvexAnalytic`,
  `norm_bounds_of_isConvexAnalytic`, `le_boundaryDistAtZero_of_radial_lower_bound`,
  `boundaryDistAtZero_eq_of_radial_tendsto`.

## Formalization Notes

In `main.tex` (Section 1, line 122), the defining differential
expression for $\mathcal{C}_3$ is printed with the outer $z$ outside the derivative,
$\mathrm{Re}(z((zf')')' / (zg')') > 0$ for $z \in \mathbb{D}$. That literal quotient
vanishes at $z = 0$ (making the literal class empty and excluding the extremal function of
Lemma `\ref{lm3}`). Furthermore, Section 1 (lines 109–124) writes $g(z) = b_1 z + \dots$
($\mathrm{Re}(b_1) > 0$) following Kaplan (1952), whereas Silverman (1972) (`\cite{Sil1972}`,
cited for Lemma `\ref{lm4}`) uses normalized convex $g(z) = z + b_2 z^2 + \dots$ ($b_1 = 1$),
which is required for the sharp lower growth/distortion bounds of Lemma 4.2 (`\eqref{growth3}`–
`\eqref{distortion3}`). `IsClassC3` uses Silverman's normalized operator
$(z(zf')')' / (zg')'$ with $g \in \text{Complex.IsConvexAnalytic}$ (see
`README.md#formalization-notes`).
-/

@[expose] public section

open Filter Metric Set Topology
open scoped Interval Real

namespace Papers.arxiv_2605_22930

/-! ### Core definitions on canonical unit-disc carriers -/

/-- A holomorphic function `g : ℂ → ℂ` on `Metric.ball (0 : ℂ) 1` of the form
`g(z) = b₁ z + ...` with `0 < (deriv g 0).re` whose normalized scaling `z ↦ g z / deriv g 0`
is a normalized convex analytic function (`Complex.IsConvexAnalytic`). -/
def IsConvexUnivalentAtZero (g : ℂ → ℂ) : Prop :=
  DifferentiableOn ℂ g (Metric.ball 0 1) ∧ g 0 = 0 ∧ 0 < (deriv g 0).re ∧
    Complex.IsConvexAnalytic (fun z ↦ g z / deriv g 0)

/-- Definitional unfolding of `IsConvexUnivalentAtZero`. -/
theorem isConvexUnivalentAtZero_def {g : ℂ → ℂ} :
    IsConvexUnivalentAtZero g ↔
      DifferentiableOn ℂ g (Metric.ball 0 1) ∧ g 0 = 0 ∧ 0 < (deriv g 0).re ∧
        Complex.IsConvexAnalytic (fun z ↦ g z / deriv g 0) :=
  Iff.rfl

/-- `IsConvexUnivalentAtZero` unfolded into elementary conditions. -/
@[simp, grind =]
theorem isConvexUnivalentAtZero_iff {g : ℂ → ℂ} :
    IsConvexUnivalentAtZero g ↔
      DifferentiableOn ℂ g (Metric.ball 0 1) ∧ g 0 = 0 ∧ 0 < (deriv g 0).re ∧
        Complex.IsConvexAnalytic (fun z ↦ g z / deriv g 0) :=
  Iff.rfl

/-- Every normalized convex analytic function belongs to `IsConvexUnivalentAtZero`. -/
theorem isConvexUnivalentAtZero_of_isConvexAnalytic {g : ℂ → ℂ}
    (hg : Complex.IsConvexAnalytic g) : IsConvexUnivalentAtZero g := by
  refine ⟨hg.isNormalizedAnalytic.differentiableOn, hg.isNormalizedAnalytic.map_zero, ?_, ?_⟩
  · rw [hg.isNormalizedAnalytic.deriv_zero, Complex.one_re]
    exact zero_lt_one
  · simpa [hg.isNormalizedAnalytic.deriv_zero] using hg

/-- The identity map belongs to `IsConvexUnivalentAtZero`. -/
theorem isConvexUnivalentAtZero_id : IsConvexUnivalentAtZero id :=
  isConvexUnivalentAtZero_of_isConvexAnalytic Complex.isConvexAnalytic_id

/-- Nonvanishing of `deriv g 0` for `g ∈ IsConvexUnivalentAtZero`. -/
theorem IsConvexUnivalentAtZero.deriv_zero_ne_zero {g : ℂ → ℂ}
    (hg : IsConvexUnivalentAtZero g) : deriv g 0 ≠ 0 := fun h0 ↦ by
  have hre := hg.2.2.1
  rw [h0, Complex.zero_re] at hre
  exact lt_irrefl 0 hre

/-- Nonvanishing of `deriv g z` throughout `Metric.ball (0 : ℂ) 1` for
`g ∈ IsConvexUnivalentAtZero`. -/
theorem IsConvexUnivalentAtZero.deriv_ne_zero {g : ℂ → ℂ} (hg : IsConvexUnivalentAtZero g)
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) : deriv g z ≠ 0 := by
  have hd_norm := hg.2.2.2.deriv_ne_zero hz
  have hd_eq : deriv (fun w ↦ g w / deriv g 0) z = deriv g z / deriv g 0 := by
    have h1 := ((hg.1.differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt.div_const
      (deriv g 0)).deriv
    simp only [div_eq_mul_inv] at h1 ⊢
    exact h1
  rw [hd_eq, div_ne_zero_iff] at hd_norm
  exact hd_norm.1

/-- Nonvanishing of `dslope g 0 z` throughout `Metric.ball (0 : ℂ) 1` for
`g ∈ IsConvexUnivalentAtZero`. -/
theorem IsConvexUnivalentAtZero.dslope_ne_zero {g : ℂ → ℂ} (hg : IsConvexUnivalentAtZero g)
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) : dslope g 0 z ≠ 0 := by
  have hds := hg.2.2.2.isSchlicht.dslope_ne_zero hz
  by_cases hz0 : z = 0
  · subst hz0
    rw [dslope_same]
    exact hg.deriv_zero_ne_zero
  · rw [dslope_of_ne _ hz0, slope_def_field, sub_zero, hg.2.1, sub_zero]
    rw [dslope_of_ne _ hz0, slope_def_field, sub_zero, hg.2.1, zero_div, sub_zero] at hds
    intro h0
    apply hds
    rw [div_div, mul_comm (deriv g 0), ← div_div, h0, zero_div]

/-- The Silverman–Telage subclass $\mathcal{C}_1$: normalized analytic functions `f` on
`Metric.ball (0 : ℂ) 1` for which there exists `g ∈ IsConvexUnivalentAtZero` satisfying
`0 < (deriv f z / dslope g 0 z).re` for all `z ∈ Metric.ball (0 : ℂ) 1` (equivalently
`0 < (z * deriv f z / g z).re` for `z ≠ 0` and `0 < (1 / deriv g 0).re` at `0`). -/
def IsClassC1 (f : ℂ → ℂ) : Prop :=
  Complex.IsNormalizedAnalytic f ∧
    ∃ g : ℂ → ℂ, IsConvexUnivalentAtZero g ∧
      ∀ z ∈ Metric.ball (0 : ℂ) 1, 0 < (deriv f z / dslope g 0 z).re

/-- Definitional characterization of `IsClassC1`. -/
@[simp, grind =]
theorem isClassC1_iff {f : ℂ → ℂ} :
    IsClassC1 f ↔
      Complex.IsNormalizedAnalytic f ∧
        ∃ g : ℂ → ℂ, IsConvexUnivalentAtZero g ∧
          ∀ z ∈ Metric.ball (0 : ℂ) 1, 0 < (deriv f z / dslope g 0 z).re :=
  Iff.rfl

/-- Every function in `IsClassC1` belongs to `Complex.IsNormalizedAnalytic`. -/
theorem IsClassC1.isNormalizedAnalytic {f : ℂ → ℂ} (hf : IsClassC1 f) :
    Complex.IsNormalizedAnalytic f :=
  hf.1

/-- The Silverman–Telage subclass $\mathcal{C}_2$: normalized analytic functions `f` on
`Metric.ball (0 : ℂ) 1` for which there exists `g ∈ IsConvexUnivalentAtZero` satisfying
`0 < (deriv (fun w ↦ w * deriv f w) z / deriv g z).re` for all `z ∈ Metric.ball (0 : ℂ) 1`. -/
def IsClassC2 (f : ℂ → ℂ) : Prop :=
  Complex.IsNormalizedAnalytic f ∧
    ∃ g : ℂ → ℂ, IsConvexUnivalentAtZero g ∧
      ∀ z ∈ Metric.ball (0 : ℂ) 1,
        0 < (deriv (fun w ↦ w * deriv f w) z / deriv g z).re

/-- Definitional characterization of `IsClassC2`. -/
@[simp, grind =]
theorem isClassC2_iff {f : ℂ → ℂ} :
    IsClassC2 f ↔
      Complex.IsNormalizedAnalytic f ∧
        ∃ g : ℂ → ℂ, IsConvexUnivalentAtZero g ∧
          ∀ z ∈ Metric.ball (0 : ℂ) 1,
            0 < (deriv (fun w ↦ w * deriv f w) z / deriv g z).re :=
  Iff.rfl

/-- Every function in `IsClassC2` belongs to `Complex.IsNormalizedAnalytic`. -/
theorem IsClassC2.isNormalizedAnalytic {f : ℂ → ℂ} (hf : IsClassC2 f) :
    Complex.IsNormalizedAnalytic f :=
  hf.1

/-- The Silverman (1972) subclass $\mathcal{C}_3$: normalized analytic functions `f` on
`Metric.ball (0 : ℂ) 1` for which there exists a normalized convex analytic function
`g ∈ Complex.IsConvexAnalytic` satisfying
`0 < (deriv (fun w ↦ w * deriv (fun u ↦ u * deriv f u) w) z / deriv (fun w ↦ w * deriv g w) z).re`
for all `z ∈ Metric.ball (0 : ℂ) 1`. -/
def IsClassC3 (f : ℂ → ℂ) : Prop :=
  Complex.IsNormalizedAnalytic f ∧
    ∃ g : ℂ → ℂ, Complex.IsConvexAnalytic g ∧
      ∀ z ∈ Metric.ball (0 : ℂ) 1,
        0 < (deriv (fun w ↦ w * deriv (fun u ↦ u * deriv f u) w) z /
          deriv (fun w ↦ w * deriv g w) z).re

/-- Definitional characterization of `IsClassC3`. -/
@[simp, grind =]
theorem isClassC3_iff {f : ℂ → ℂ} :
    IsClassC3 f ↔
      Complex.IsNormalizedAnalytic f ∧
        ∃ g : ℂ → ℂ, Complex.IsConvexAnalytic g ∧
          ∀ z ∈ Metric.ball (0 : ℂ) 1,
            0 < (deriv (fun w ↦ w * deriv (fun u ↦ u * deriv f u) w) z /
              deriv (fun w ↦ w * deriv g w) z).re :=
  Iff.rfl

/-- Every function in `IsClassC3` belongs to `Complex.IsNormalizedAnalytic`. -/
theorem IsClassC3.isNormalizedAnalytic {f : ℂ → ℂ} (hf : IsClassC3 f) :
    Complex.IsNormalizedAnalytic f :=
  hf.1

/-- Euclidean distance $d(f(0), \partial f(\mathbb{D}))$ from `f 0` to the topological boundary of
`f '' Metric.ball (0 : ℂ) 1`. -/
noncomputable def boundaryDistAtZero (f : ℂ → ℂ) : ℝ :=
  Metric.infDist (f 0) (frontier (f '' Metric.ball 0 1))

/-- Definitional unfolding of `boundaryDistAtZero`. -/
theorem boundaryDistAtZero_def (f : ℂ → ℂ) :
    boundaryDistAtZero f = Metric.infDist (f 0) (frontier (f '' Metric.ball 0 1)) :=
  rfl

/-! ### Unnormalized Carathéodory multiplier bounds -/

section CaratheodoryMultiplier

private lemma iteratedDeriv_const_eq_zero {c : ℂ} {n : ℕ} (hn : n ≠ 0) :
    iteratedDeriv n (fun _ : ℂ ↦ c) 0 = 0 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
  simp [iteratedDeriv_succ']

private lemma caratheodory_unnorm_upper {p : ℂ → ℂ}
    (hp_diff : DifferentiableOn ℂ p (Metric.ball 0 1))
    (hp_re : ∀ z ∈ Metric.ball (0 : ℂ) 1, 0 < (p z).re) :
    let h : ℂ → ℂ := fun z ↦ (p 0)⁻¹ * p z
    DifferentiableOn ℂ h (Metric.ball 0 1) ∧
      h 0 = 1 ∧
      (∀ n : ℕ, 1 ≤ n → ‖Complex.taylorCoeffZero h n‖ ≤ 2) ∧
      (∀ z ∈ Metric.ball (0 : ℂ) 1, ‖h z‖ ≤ (1 + ‖z‖) / (1 - ‖z‖)) := by
  intro h
  have h0_mem : (0 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := mem_ball_self one_pos
  have hp0_re : 0 < (p 0).re := hp_re 0 h0_mem
  have hp0_ne : p 0 ≠ 0 := fun h0 ↦ by simp [h0] at hp0_re
  have hp0_split : p 0 - Complex.I * ((p 0).im : ℂ) = ((p 0).re : ℂ) := by
    linear_combination -(Complex.re_add_im (p 0))
  let q : ℂ → ℂ := fun z ↦ (p z - Complex.I * ((p 0).im : ℂ)) / ((p 0).re : ℂ)
  have hq_norm : Complex.IsNormalizedCaratheodory q := by
    refine Complex.isNormalizedCaratheodory_iff.mpr ⟨Complex.isCaratheodoryOnDisc_iff.mpr
      ⟨(hp_diff.sub (differentiableOn_const _)).div_const _, fun z hz ↦ ?_⟩, ?_⟩
    · simp only [q, Complex.div_ofReal_re, Complex.sub_re, Complex.I_mul_re, Complex.ofReal_im,
        neg_zero, sub_zero]
      exact div_nonneg (by linarith [hp_re z hz]) hp0_re.le
    · dsimp [q]
      rw [hp0_split, div_self (Complex.ofReal_ne_zero.mpr hp0_re.ne')]
  let c : ℂ := (p 0)⁻¹ * ((p 0).re : ℂ)
  have hc_norm : ‖c‖ ≤ 1 := by
    dsimp [c]
    rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hp0_re.le,
      inv_mul_le_iff₀ (norm_pos_iff.mpr hp0_ne), mul_one]
    exact Complex.re_le_norm (p 0)
  have hh_eq : ∀ z : ℂ, h z = 1 + c * (q z - 1) := fun z ↦ by
    dsimp [h, c, q]
    have hre0 : ((p 0).re : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hp0_re.ne'
    field_simp [hp0_ne, hre0]
    have hp0_eq : p 0 = ((p 0).re : ℂ) + ((p 0).im : ℂ) * Complex.I :=
      (Complex.re_add_im (p 0)).symm
    generalize h0v : p 0 = v at hp0_eq ⊢
    nth_rw 1 [hp0_eq]
    ring
  have hh_diff : DifferentiableOn ℂ h (Metric.ball 0 1) :=
    (differentiableOn_const _).mul hp_diff
  have hh0 : h 0 = 1 := inv_mul_cancel₀ hp0_ne
  refine ⟨hh_diff, hh0, ?_, ?_⟩
  · intro n hn
    have hq_cont : ContDiffAt ℂ n q 0 :=
      ((Complex.isCaratheodoryOnDisc_iff.mp
        (Complex.isNormalizedCaratheodory_iff.mp hq_norm).1).1.analyticOnNhd
          isOpen_ball 0 h0_mem).contDiffAt
    have hiter : iteratedDeriv n h 0 = c * iteratedDeriv n q 0 := by
      have hfn : h = (fun _ : ℂ ↦ 1 - c) + (fun z : ℂ ↦ c • q z) :=
        funext fun z ↦ by change h z = (1 - c) + c * q z; rw [hh_eq z]; ring
      have hq_smul : ContDiffAt ℂ n (fun z : ℂ ↦ c • q z) 0 := hq_cont.const_smul c
      rw [hfn, iteratedDeriv_add contDiffAt_const hq_smul,
        iteratedDeriv_const_eq_zero (by omega : n ≠ 0), zero_add]
      change iteratedDeriv n (c • q) 0 = c * iteratedDeriv n q 0
      rw [iteratedDeriv_const_smul hq_cont]
      exact smul_eq_mul c _
    rw [Complex.taylorCoeffZero_def, hiter, mul_div_assoc, norm_mul]
    calc ‖c‖ * ‖iteratedDeriv n q 0 / (n.factorial : ℂ)‖
        ≤ 1 * 2 := mul_le_mul hc_norm (hq_norm.norm_iteratedDeriv_zero_div_factorial_le hn)
          (norm_nonneg _) zero_le_one
      _ = 2 := one_mul 2
  · intro z hz
    obtain ⟨_, _, hω_norm, hq_eq⟩ := hq_norm.cayleySchwarzMap_spec
    let ω : ℂ := Complex.cayleySchwarzMap q z
    have hω_le : ‖ω‖ ≤ ‖z‖ := hω_norm z hz
    have hz_lt : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
    have hω_lt : ‖ω‖ < 1 := hω_le.trans_lt hz_lt
    have h1ω_ne : 1 - ω ≠ 0 := (isUnit_one_sub_of_norm_lt_one hω_lt).ne_zero
    have hq_sub : q z - 1 = 2 * ω / (1 - ω) := by
      have hqz := hq_eq z hz
      change q z = (1 + ω) / (1 - ω) at hqz
      rw [hqz]
      field_simp [h1ω_ne]
      ring
    have h1ω_ge : 1 - ‖z‖ ≤ ‖1 - ω‖ := by
      have htri : ‖(1 : ℂ)‖ ≤ ‖1 - ω‖ + ‖ω‖ := by
        simpa using norm_add_le (1 - ω) ω
      rw [norm_one] at htri
      linarith
    have hq_sub_norm : ‖q z - 1‖ ≤ 2 * ‖z‖ / (1 - ‖z‖) := by
      rw [hq_sub, norm_div, norm_mul, Complex.norm_ofNat]
      exact div_le_div₀ (by positivity) (by linarith) (sub_pos.mpr hz_lt) h1ω_ge
    calc ‖h z‖ = ‖1 + c * (q z - 1)‖ := by rw [hh_eq z]
      _ ≤ ‖(1 : ℂ)‖ + ‖c * (q z - 1)‖ := norm_add_le _ _
      _ ≤ 1 + 1 * (2 * ‖z‖ / (1 - ‖z‖)) := by
          rw [norm_one, norm_mul]
          linarith [mul_le_mul hc_norm hq_sub_norm (norm_nonneg _) zero_le_one]
      _ = (1 + ‖z‖) / (1 - ‖z‖) := by
          have h1z : 1 - ‖z‖ ≠ 0 := (sub_pos.mpr hz_lt).ne'
          field_simp [h1z]
          ring

/-- If `p` is holomorphic on `Metric.ball (0 : ℂ) 1` with strictly positive real part everywhere on
`Metric.ball (0 : ℂ) 1`, then its normalization `h(z) = (p 0)⁻¹ * p z` satisfies `h 0 = 1`,
`‖taylorCoeffZero h n‖ ≤ 2` for all `n ≥ 1`, and
`(1 - ‖z‖) / (1 + ‖z‖) ≤ ‖h z‖ ≤ (1 + ‖z‖) / (1 - ‖z‖)` for all `z ∈ Metric.ball (0 : ℂ) 1`. -/
theorem caratheodory_unnorm_bounds {p : ℂ → ℂ}
    (hp_diff : DifferentiableOn ℂ p (Metric.ball 0 1))
    (hp_re : ∀ z ∈ Metric.ball (0 : ℂ) 1, 0 < (p z).re) :
    let h : ℂ → ℂ := fun z ↦ (p 0)⁻¹ * p z
    DifferentiableOn ℂ h (Metric.ball 0 1) ∧
      h 0 = 1 ∧
      (∀ n : ℕ, 1 ≤ n → ‖Complex.taylorCoeffZero h n‖ ≤ 2) ∧
      (∀ z ∈ Metric.ball (0 : ℂ) 1,
        (1 - ‖z‖) / (1 + ‖z‖) ≤ ‖h z‖ ∧ ‖h z‖ ≤ (1 + ‖z‖) / (1 - ‖z‖)) := by
  intro h
  obtain ⟨hh_diff, hh0, hcoeff, hupper⟩ := caratheodory_unnorm_upper hp_diff hp_re
  have hp_ne : ∀ z ∈ Metric.ball (0 : ℂ) 1, p z ≠ 0 := fun z hz h0 ↦ by
    have := hp_re z hz
    rw [h0, Complex.zero_re] at this
    exact lt_irrefl 0 this
  have hinv_diff : DifferentiableOn ℂ (fun z ↦ (p z)⁻¹) (Metric.ball 0 1) :=
    hp_diff.inv hp_ne
  have hinv_re : ∀ z ∈ Metric.ball (0 : ℂ) 1, 0 < ((p z)⁻¹).re := fun z hz ↦ by
    rw [Complex.inv_re]
    exact div_pos (hp_re z hz) (Complex.normSq_pos.mpr (hp_ne z hz))
  obtain ⟨_, _, _, hinv_upper⟩ := caratheodory_unnorm_upper hinv_diff hinv_re
  refine ⟨hh_diff, hh0, hcoeff, fun z hz ↦ ⟨?_, hupper z hz⟩⟩
  have hhz_ne : h z ≠ 0 := mul_ne_zero (inv_ne_zero (hp_ne 0 (mem_ball_self one_pos))) (hp_ne z hz)
  have hinv_eq : ((p 0)⁻¹)⁻¹ * (p z)⁻¹ = (h z)⁻¹ := by
    dsimp [h]
    rw [mul_inv, mul_comm]
  have hinv_le := hinv_upper z hz
  dsimp only at hinv_le
  rw [hinv_eq, norm_inv] at hinv_le
  have hz_lt : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  have h1z_pos : 0 < 1 - ‖z‖ := sub_pos.mpr hz_lt
  have h1pz_pos : 0 < 1 + ‖z‖ := by linarith [norm_nonneg z]
  rw [div_le_iff₀ h1pz_pos]
  have hmul := mul_le_mul_of_nonneg_left hinv_le (norm_nonneg (h z))
  rw [mul_inv_cancel₀ (norm_ne_zero_iff.mpr hhz_ne), ← mul_div_assoc, le_div_iff₀ h1z_pos,
    one_mul] at hmul
  exact hmul

end CaratheodoryMultiplier

/-! ### Taylor coefficient Cauchy product on the unit disc -/

section CauchyProduct

private lemma summable_norm_taylorCoeffZero_mul_pow {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (Metric.ball 0 1)) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    Summable (fun m : ℕ ↦ ‖Complex.taylorCoeffZero f m * z ^ m‖) := by
  have hz_lt : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  let r : ℝ := (‖z‖ + 1) / 2
  have hr_pos : 0 < r := by dsimp [r]; linarith [norm_nonneg z]
  have hr_lt : r < 1 := by dsimp [r]; linarith
  have hzr : ‖z‖ < r := by dsimp [r]; linarith
  have hsub : Metric.closedBall (0 : ℂ) r ⊆ Metric.ball (0 : ℂ) 1 :=
    Metric.closedBall_subset_ball hr_lt
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : ℂ) r).exists_bound_of_continuousOn
    (hf.continuousOn.mono hsub)
  have hd : DiffContOnCl ℂ f (Metric.ball 0 r) :=
    hf.diffContOnCl_ball (Metric.closedBall_subset_ball hr_lt)
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun m ↦ ?_)
    ((summable_geometric_of_lt_one (div_nonneg (norm_nonneg z) hr_pos.le)
      ((div_lt_one hr_pos).mpr hzr)).mul_left C)
  have hcb : ‖Complex.taylorCoeffZero f m‖ ≤ C / r ^ m := by
    rw [Complex.taylorCoeffZero_def, norm_div, Complex.norm_natCast]
    have h1 := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le m hr_pos hd
      (fun w hw ↦ hC w (Metric.sphere_subset_closedBall hw))
    have hfac : (0 : ℝ) < (m.factorial : ℝ) := by positivity
    calc ‖iteratedDeriv m f 0‖ / (m.factorial : ℝ)
        ≤ ((m.factorial : ℝ) * C / r ^ m) / (m.factorial : ℝ) :=
          div_le_div_of_nonneg_right h1 hfac.le
      _ = C / r ^ m := by
          rw [mul_div_assoc, mul_div_cancel_left₀ _ hfac.ne']
  rw [norm_mul, norm_pow]
  calc ‖Complex.taylorCoeffZero f m‖ * ‖z‖ ^ m
      ≤ (C / r ^ m) * ‖z‖ ^ m :=
        mul_le_mul_of_nonneg_right hcb (pow_nonneg (norm_nonneg z) m)
    _ = C * (‖z‖ / r) ^ m := by
        conv_rhs => rw [div_pow]
        rw [div_mul_eq_mul_div, mul_div_assoc]

/-- Taylor coefficient of a pointwise product `f₁ * f₂` on `Metric.ball (0 : ℂ) 1` via the Cauchy
product formula. -/
theorem taylorCoeffZero_mul {f₁ f₂ : ℂ → ℂ}
    (hf₁ : DifferentiableOn ℂ f₁ (Metric.ball 0 1))
    (hf₂ : DifferentiableOn ℂ f₂ (Metric.ball 0 1)) (n : ℕ) :
    Complex.taylorCoeffZero (fun z ↦ f₁ z * f₂ z) n =
      ∑ k ∈ Finset.range (n + 1),
        Complex.taylorCoeffZero f₁ k * Complex.taylorCoeffZero f₂ (n - k) := by
  have hsum : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      HasSum (fun m : ℕ ↦
        (∑ k ∈ Finset.range (m + 1),
          Complex.taylorCoeffZero f₁ k * Complex.taylorCoeffZero f₂ (m - k)) * z ^ m)
        (f₁ z * f₂ z) := by
    intro z hz
    have h1 := Complex.hasSum_taylorCoeffZero_mul_pow hf₁ hz
    have h2 := Complex.hasSum_taylorCoeffZero_mul_pow hf₂ hz
    have hs1 := summable_norm_taylorCoeffZero_mul_pow hf₁ hz
    have hs2 := summable_norm_taylorCoeffZero_mul_pow hf₂ hz
    obtain ⟨a, ha⟩ : ∃ a : ℕ → ℂ, a = Complex.taylorCoeffZero f₁ := ⟨_, rfl⟩
    obtain ⟨b, hb⟩ : ∃ b : ℕ → ℂ, b = Complex.taylorCoeffZero f₂ := ⟨_, rfl⟩
    rw [← ha] at h1 hs1 ⊢
    rw [← hb] at h2 hs2 ⊢
    let f : ℕ → ℂ := fun m ↦ a m * z ^ m
    let g : ℕ → ℂ := fun m ↦ b m * z ^ m
    have hs_prod : Summable (fun x : ℕ × ℕ ↦ f x.1 * g x.2) := by
      refine Summable.of_norm ?_
      simpa only [f, g, norm_mul] using
        Summable.mul_of_nonneg hs1 hs2 (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_nonneg _)
    have htsum_eq : f₁ z * f₂ z =
        ∑' m, ∑ k ∈ Finset.range (m + 1), f k * g (m - k) := by
      rw [← h1.tsum_eq, ← h2.tsum_eq]
      exact h1.summable.tsum_mul_tsum_eq_tsum_sum_range h2.summable hs_prod
    have hhas : HasSum (fun m : ℕ ↦ ∑ k ∈ Finset.range (m + 1), f k * g (m - k))
        (f₁ z * f₂ z) := by
      rw [htsum_eq]
      exact (summable_sum_mul_range_of_summable_mul hs_prod).hasSum
    refine hhas.congr_fun fun m ↦ ?_
    have hsmul : (∑ k ∈ Finset.range (m + 1), a k * b (m - k)) * z ^ m =
        ∑ k ∈ Finset.range (m + 1), f k * g (m - k) := by
      refine (Finset.sum_mul (Finset.range (m + 1)) (fun k ↦ a k * b (m - k)) (z ^ m)).trans ?_
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      dsimp only [f, g]
      have hkm : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      have hpow : z ^ m = z ^ k * z ^ (m - k) := by
        rw [← pow_add, Nat.add_sub_of_le hkm]
      rw [hpow]
      ring
    exact hsmul
  exact Complex.taylorCoeffZero_eq_of_hasSum_on_ball hsum n

/-- Taylor coefficient of the derivative `deriv f` at `0`:
`taylorCoeffZero (deriv f) n = (n + 1) * taylorCoeffZero f (n + 1)`. -/
theorem taylorCoeffZero_deriv {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (Metric.ball 0 1)) (n : ℕ) :
    Complex.taylorCoeffZero (deriv f) n =
      ((n + 1 : ℕ) : ℂ) * Complex.taylorCoeffZero f (n + 1) := by
  have hnhds : f =ᶠ[𝓝 (0 : ℂ)] fun z ↦ ∑' m : ℕ, Complex.taylorCoeffZero f m * z ^ m :=
    Filter.eventually_of_mem (ball_mem_nhds 0 one_pos) fun z hz ↦
      (Complex.hasSum_taylorCoeffZero_mul_pow hf hz).tsum_eq.symm
  rw [Complex.taylorCoeffZero_def, Complex.taylorCoeffZero_def, ← iteratedDeriv_succ',
    Nat.factorial_succ, Nat.cast_mul]
  have hn1 : ((n + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
  field_simp [hn1]

/-- Taylor coefficient of `z ↦ z * f z` at `0`: `0` for `n = 0` and `taylorCoeffZero f k` for
`n = k + 1`. -/
theorem taylorCoeffZero_id_mul {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (Metric.ball 0 1)) (n : ℕ) :
    Complex.taylorCoeffZero (fun z ↦ z * f z) n =
      if n = 0 then 0 else Complex.taylorCoeffZero f (n - 1) := by
  have hsum : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      HasSum (fun m : ℕ ↦ (if m = 0 then 0 else Complex.taylorCoeffZero f (m - 1)) * z ^ m)
        (z * f z) := by
    intro z hz
    refine (hasSum_nat_add_iff' 1).mp ?_
    simp only [Finset.sum_range_one, ↓reduceIte, zero_mul, sub_zero]
    refine ((Complex.hasSum_taylorCoeffZero_mul_pow hf hz).mul_left z).congr_fun fun m ↦ ?_
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, add_tsub_cancel_right,
      pow_succ]
    ring
  exact Complex.taylorCoeffZero_eq_of_hasSum_on_ball hsum n

end CauchyProduct

/-! ### General radial lower-growth-to-boundary-distance lemmas -/

section BoundaryDistance

private lemma hasDerivAt_norm_of_hasDerivAt {u : ℝ → ℂ} {u' : ℂ} {t : ℝ}
    (hu : HasDerivAt u u' t) (hu0 : u t ≠ 0) :
    HasDerivAt (fun s : ℝ ↦ ‖u s‖) ((starRingEnd ℂ (u t) * u').re / ‖u t‖) t := by
  have hnsq : HasDerivAt (fun s : ℝ ↦ Complex.normSq (u s))
      (2 * (starRingEnd ℂ (u t) * u').re) t := by
    have hre := Complex.reCLM.hasFDerivAt.comp_hasDerivAt t hu
    have him := Complex.imCLM.hasFDerivAt.comp_hasDerivAt t hu
    refine (((hre.fun_mul hre).fun_add (him.fun_mul him)).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ by simp [Complex.normSq_apply])).congr_deriv ?_
    simp only [Function.comp_apply, Complex.reCLM_apply, Complex.imCLM_apply, Complex.mul_re,
      Complex.conj_re, Complex.conj_im]
    ring
  have hsqrt := hnsq.rpow_const (p := (1 : ℝ) / 2) (Or.inl (Complex.normSq_pos.mpr hu0).ne')
  refine (hsqrt.congr_of_eventuallyEq (Eventually.of_forall fun s ↦ ?_)).congr_deriv ?_
  · dsimp only
    rw [← Real.sqrt_eq_rpow, Complex.normSq_eq_norm_sq, Real.sqrt_sq (norm_nonneg _)]
  · rw [Complex.normSq_eq_norm_sq]
    have hu_pos : 0 < ‖u t‖ := norm_pos_iff.mpr hu0
    have hsq_pos : 0 < ‖u t‖ ^ 2 := sq_pos_of_pos hu_pos
    have hpow : (‖u t‖ ^ 2) ^ ((1 : ℝ) / 2 - 1) = ‖u t‖⁻¹ := by
      have h1 : (‖u t‖ ^ 2) ^ ((1 : ℝ) / 2 - 1) = ((‖u t‖ ^ 2) ^ ((1 : ℝ) / 2))⁻¹ := by
        rw [show (1 : ℝ) / 2 - 1 = -((1 : ℝ) / 2) by norm_num, Real.rpow_neg hsq_pos.le]
      rw [h1, ← Real.sqrt_eq_rpow, Real.sqrt_sq hu_pos.le]
    have hgoal :
        2 * ((starRingEnd ℂ) (u t) * u').re * ((1 : ℝ) / 2) * (‖u t‖ ^ 2) ^ ((1 : ℝ) / 2 - 1) =
          ((starRingEnd ℂ) (u t) * u').re / ‖u t‖ := by
      rw [hpow]
      field_simp [hu_pos.ne']
    exact hgoal

private lemma segment_lift_bound {f : ℂ → ℂ} {m M : ℝ → ℝ}
    (hf_diff : DifferentiableOn ℂ f (Metric.ball 0 1)) (hf0 : f 0 = 0)
    (hf_inj : Set.InjOn f (Metric.ball 0 1))
    (hm_pos : ∀ t ∈ Set.Ico (0 : ℝ) 1, 0 < m t)
    (hM0 : M 0 = 0)
    (hM_deriv : ∀ t ∈ Set.Ico (0 : ℝ) 1, HasDerivAt M (m t) t)
    (hderiv_lb : ∀ w ∈ Metric.ball (0 : ℂ) 1, m ‖w‖ ≤ ‖deriv f w‖)
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) (hz0 : z ≠ 0) :
    M ‖z‖ ≤ ‖f z‖ := by
  have h0_mem : (0 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := mem_ball_self one_pos
  have hfz_ne : f z ≠ 0 := fun hfz ↦ hz0 (hf_inj hz h0_mem (hfz.trans hf0.symm))
  have hfz_pos : 0 < ‖f z‖ := norm_pos_iff.mpr hfz_ne
  let U : Set ℂ := f '' Metric.ball 0 1
  have hU_open : IsOpen U :=
    TauCeti.isOpen_image_of_differentiableOn_of_injOn isOpen_ball hf_diff hf_inj
  let invf : ℂ → ℂ := Function.invFunOn f (Metric.ball 0 1)
  have hinv_diff : DifferentiableOn ℂ invf U :=
    DifferentiableOn.invFunOn hf_diff isOpen_ball hf_inj
  let S : Set ℝ := {s ∈ Set.Icc (0 : ℝ) 1 | ∀ u ∈ Set.Icc (0 : ℝ) s, ((u : ℂ) * f z) ∈ U}
  have hS0 : (0 : ℝ) ∈ S := ⟨⟨le_rfl, zero_le_one⟩, fun u hu ↦ by
    have hu0 : u = 0 := le_antisymm hu.2 hu.1
    subst hu0
    exact ⟨0, h0_mem, by simp [hf0]⟩⟩
  have hSbdd : BddAbove S := ⟨1, fun _ hs ↦ hs.1.2⟩
  let s₀ : ℝ := sSup S
  have hs₀_mem_Icc : s₀ ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨le_csSup hSbdd hS0, csSup_le ⟨0, hS0⟩ fun _ hs ↦ hs.1.2⟩
  have hIco_mem : ∀ u ∈ Set.Ico (0 : ℝ) s₀, ((u : ℂ) * f z) ∈ U := by
    intro u hu
    obtain ⟨s, hsS, hus⟩ := exists_lt_of_lt_csSup ⟨0, hS0⟩ hu.2
    exact hsS.2 u ⟨hu.1, hus.le⟩
  let γ : ℝ → ℂ := fun u ↦ invf ((u : ℂ) * f z)
  have hγ_ball : ∀ u ∈ Set.Ico (0 : ℝ) s₀, γ u ∈ Metric.ball (0 : ℂ) 1 :=
    fun u hu ↦ Function.invFunOn_mem (hIco_mem u hu)
  have hfγ : ∀ u ∈ Set.Ico (0 : ℝ) s₀, f (γ u) = (u : ℂ) * f z :=
    fun u hu ↦ Function.invFunOn_eq (hIco_mem u hu)
  have hγ0 : γ 0 = 0 := by
    have h0eq : (0 : ℂ) * f z = f 0 := by simp [hf0]
    have hinv0 : invf (f 0) = 0 := hf_inj.leftInvOn_invFunOn h0_mem
    change invf ((0 : ℂ) * f z) = 0
    rwa [h0eq]
  have hγ_deriv : ∀ u ∈ Set.Ico (0 : ℝ) s₀, HasDerivAt γ (f z / deriv f (γ u)) u := by
    intro u hu
    have hmemU : (u : ℂ) * f z ∈ U := hIco_mem u hu
    have hγu_mem : γ u ∈ Metric.ball (0 : ℂ) 1 := hγ_ball u hu
    have hd_ne : deriv f (γ u) ≠ 0 :=
      TauCeti.deriv_ne_zero_of_injOn hf_diff isOpen_ball hf_inj hγu_mem
    have hinv_cont : ContinuousAt invf ((u : ℂ) * f z) :=
      (hinv_diff.differentiableAt (hU_open.mem_nhds hmemU)).continuousAt
    have hf_at : HasDerivAt f (deriv f (γ u)) (γ u) :=
      (hf_diff.differentiableAt (isOpen_ball.mem_nhds hγu_mem)).hasDerivAt
    have hev : ∀ᶠ y in 𝓝 ((u : ℂ) * f z), f (invf y) = y :=
      Filter.eventually_of_mem (hU_open.mem_nhds hmemU) fun _ hy ↦ Function.invFunOn_eq hy
    have hinv_at : HasDerivAt invf (deriv f (γ u))⁻¹ ((u : ℂ) * f z) :=
      HasDerivAt.of_local_left_inverse hinv_cont hf_at hd_ne hev
    have hline : HasDerivAt (fun t : ℝ ↦ (t : ℂ) * f z) (f z) u := by
      simpa using (hasDerivAt_id u).ofReal_comp.mul_const (f z)
    refine (hinv_at.comp u hline).congr_deriv ?_
    rw [div_eq_mul_inv, mul_comm]
  have hMγ_bound : ∀ s ∈ Set.Ico (0 : ℝ) s₀, M ‖γ s‖ ≤ s * ‖f z‖ := by
    intro s hs
    let φ : ℝ → ℝ := fun u ↦ M ‖γ u‖ - u * ‖f z‖
    have hφ_cont : ContinuousOn φ (Set.Icc 0 s) := by
      have hM_cont : ContinuousOn M (Set.Ico 0 1) := fun t ht ↦
        (hM_deriv t ht).continuousAt.continuousWithinAt
      have hγ_cont : ContinuousOn γ (Set.Icc 0 s) := fun u hu ↦
        (hγ_deriv u ⟨hu.1, hu.2.trans_lt hs.2⟩).continuousAt.continuousWithinAt
      refine (hM_cont.comp hγ_cont.norm fun u hu ↦ ?_).sub
        (continuous_id.mul continuous_const).continuousOn
      exact ⟨norm_nonneg _, mem_ball_zero_iff.mp (hγ_ball u ⟨hu.1, hu.2.trans_lt hs.2⟩)⟩
    have hφ_hasDeriv : ∀ u ∈ Set.Ioo (0 : ℝ) s,
        HasDerivAt φ
          (m ‖γ u‖ * ((starRingEnd ℂ (γ u) * (f z / deriv f (γ u))).re / ‖γ u‖) - ‖f z‖) u := by
      intro u hu
      have hu_ico : u ∈ Set.Ico (0 : ℝ) s₀ := ⟨hu.1.le, hu.2.trans hs.2⟩
      have hγu_ne : γ u ≠ 0 := fun h0 ↦ by
        have := hfγ u hu_ico
        rw [h0, hf0] at this
        rcases mul_eq_zero.mp this.symm with hu0 | hfz0
        · exact hu.1.ne' (Complex.ofReal_eq_zero.mp hu0)
        · exact hfz_ne hfz0
      have hnorm_at := hasDerivAt_norm_of_hasDerivAt (hγ_deriv u hu_ico) hγu_ne
      have hγu_lt : ‖γ u‖ < 1 := mem_ball_zero_iff.mp (hγ_ball u hu_ico)
      have hM_at : HasDerivAt (fun t : ℝ ↦ M ‖γ t‖)
          (m ‖γ u‖ * ((starRingEnd ℂ (γ u) * (f z / deriv f (γ u))).re / ‖γ u‖)) u :=
        (hM_deriv ‖γ u‖ ⟨norm_nonneg _, hγu_lt⟩).comp u hnorm_at
      exact hM_at.sub (by simpa using (hasDerivAt_id u).mul_const ‖f z‖)
    have hφ_deriv : ∀ u ∈ Set.Ioo (0 : ℝ) s, deriv φ u ≤ 0 := by
      intro u hu
      have hu_ico : u ∈ Set.Ico (0 : ℝ) s₀ := ⟨hu.1.le, hu.2.trans hs.2⟩
      have hγu_ne : γ u ≠ 0 := fun h0 ↦ by
        have := hfγ u hu_ico
        rw [h0, hf0] at this
        rcases mul_eq_zero.mp this.symm with hu0 | hfz0
        · exact hu.1.ne' (Complex.ofReal_eq_zero.mp hu0)
        · exact hfz_ne hfz0
      have hγu_lt : ‖γ u‖ < 1 := mem_ball_zero_iff.mp (hγ_ball u hu_ico)
      rw [(hφ_hasDeriv u hu).deriv, sub_nonpos]
      have hm_nn : 0 ≤ m ‖γ u‖ := (hm_pos ‖γ u‖ ⟨norm_nonneg _, hγu_lt⟩).le
      have hd_pos : 0 < ‖deriv f (γ u)‖ :=
        norm_pos_iff.mpr (TauCeti.deriv_ne_zero_of_injOn hf_diff isOpen_ball hf_inj
          (hγ_ball u hu_ico))
      have hre_le : (starRingEnd ℂ (γ u) * (f z / deriv f (γ u))).re / ‖γ u‖ ≤
          ‖f z‖ / ‖deriv f (γ u)‖ := by
        have h1 := Complex.re_le_norm (starRingEnd ℂ (γ u) * (f z / deriv f (γ u)))
        rw [norm_mul, Complex.norm_conj, norm_div] at h1
        have h2 := mul_le_mul_of_nonneg_right h1 hd_pos.le
        rw [mul_assoc, div_mul_cancel₀ _ hd_pos.ne'] at h2
        rw [div_le_div_iff₀ (norm_pos_iff.mpr hγu_ne) hd_pos]
        linarith
      calc m ‖γ u‖ * ((starRingEnd ℂ (γ u) * (f z / deriv f (γ u))).re / ‖γ u‖)
          ≤ m ‖γ u‖ * (‖f z‖ / ‖deriv f (γ u)‖) := mul_le_mul_of_nonneg_left hre_le hm_nn
        _ ≤ ‖deriv f (γ u)‖ * (‖f z‖ / ‖deriv f (γ u)‖) :=
            mul_le_mul_of_nonneg_right (hderiv_lb (γ u) (hγ_ball u hu_ico)) (by positivity)
        _ = ‖f z‖ := mul_div_cancel₀ _ hd_pos.ne'
    have hanti := antitoneOn_of_deriv_nonpos (convex_Icc 0 s) hφ_cont
      (fun u hu ↦ by
        rw [interior_Icc] at hu
        exact (hφ_hasDeriv u hu).differentiableAt.differentiableWithinAt)
      (fun u hu ↦ by rw [interior_Icc] at hu; exact hφ_deriv u hu)
    have hle := hanti ⟨le_rfl, hs.1⟩ ⟨hs.1, le_rfl⟩ hs.1
    dsimp [φ] at hle
    rw [hγ0, norm_zero, hM0, zero_mul, sub_zero] at hle
    linarith
  have hM_mono : MonotoneOn M (Set.Ico 0 1) :=
    monotoneOn_of_deriv_nonneg (convex_Ico 0 1)
      (fun t ht ↦ (hM_deriv t ht).continuousAt.continuousWithinAt)
      (fun t ht ↦ by
        rw [interior_Ico] at ht
        exact (hM_deriv t ⟨ht.1.le, ht.2⟩).differentiableAt.differentiableWithinAt)
      (fun t ht ↦ by
        rw [interior_Ico] at ht
        rw [(hM_deriv t ⟨ht.1.le, ht.2⟩).deriv]
        exact (hm_pos t ⟨ht.1.le, ht.2⟩).le)
  by_cases hs₀_mem : s₀ ∈ S
  · have hs₀_eq_one : s₀ = 1 := by
      by_contra hne
      have hs₀_lt : s₀ < 1 := lt_of_le_of_ne hs₀_mem_Icc.2 hne
      have hmemU : (s₀ : ℂ) * f z ∈ U := hs₀_mem.2 s₀ ⟨hs₀_mem_Icc.1, le_rfl⟩
      obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.isOpen_iff.mp hU_open _ hmemU
      let s₁ : ℝ := min 1 (s₀ + δ / (2 * ‖f z‖))
      have hs₀_lt_s₁ : s₀ < s₁ :=
        lt_min hs₀_lt (by linarith [div_pos hδ_pos (by positivity : 0 < 2 * ‖f z‖)])
      have hs₁_mem : s₁ ∈ S := by
        refine ⟨⟨hs₀_mem_Icc.1.trans hs₀_lt_s₁.le, min_le_left _ _⟩, fun u hu ↦ ?_⟩
        by_cases hus₀ : u ≤ s₀
        · exact hs₀_mem.2 u ⟨hu.1, hus₀⟩
        · push Not at hus₀
          apply hδ_sub
          rw [Metric.mem_ball, Complex.dist_eq, ← sub_mul, norm_mul, ← Complex.ofReal_sub,
            Complex.norm_real, Real.norm_of_nonneg (sub_nonneg.mpr hus₀.le)]
          have hu_le : u - s₀ ≤ δ / (2 * ‖f z‖) := by
            linarith [hu.2, min_le_right (1 : ℝ) (s₀ + δ / (2 * ‖f z‖))]
          calc (u - s₀) * ‖f z‖ ≤ (δ / (2 * ‖f z‖)) * ‖f z‖ :=
                mul_le_mul_of_nonneg_right hu_le hfz_pos.le
            _ = δ / 2 := by field_simp [hfz_pos.ne']
            _ < δ := half_lt_self hδ_pos
      exact not_lt_of_ge (le_csSup hSbdd hs₁_mem) hs₀_lt_s₁
    rw [hs₀_eq_one] at hs₀_mem
    have h1U : ((1 : ℝ) : ℂ) * f z ∈ U := by simpa using hs₀_mem.2 1 ⟨zero_le_one, le_rfl⟩
    have hγ1 : invf ((1 : ℝ) * f z) = z := by
      simpa using hf_inj.leftInvOn_invFunOn hz
    have hcont_line : ContinuousAt (fun s : ℝ ↦ (s : ℂ) * f z) 1 :=
      (Complex.continuous_ofReal.mul continuous_const).continuousAt
    have hinv_at : ContinuousAt invf (((1 : ℝ) : ℂ) * f z) :=
      (hinv_diff.differentiableAt (hU_open.mem_nhds h1U)).continuousAt
    have hcont_γ : ContinuousAt (fun s : ℝ ↦ invf ((s : ℂ) * f z)) 1 :=
      ContinuousAt.comp (g := invf) (f := fun s : ℝ ↦ (s : ℂ) * f z) hinv_at hcont_line
    have hcont_lhs : ContinuousAt (fun s : ℝ ↦ M ‖invf ((s : ℂ) * f z)‖) 1 := by
      have hM_at : ContinuousAt M ‖invf ((1 : ℝ) * f z)‖ := by
        rw [hγ1]
        exact (hM_deriv ‖z‖ ⟨norm_nonneg _, mem_ball_zero_iff.mp hz⟩).continuousAt
      exact hM_at.comp (x := (1 : ℝ)) hcont_γ.norm
    have hcont_rhs : ContinuousAt (fun s : ℝ ↦ s * ‖f z‖) 1 :=
      (continuous_id.mul continuous_const).continuousAt
    have hev_le : ∀ᶠ s : ℝ in 𝓝[<] (1 : ℝ), M ‖invf ((s : ℂ) * f z)‖ ≤ s * ‖f z‖ := by
      have hev_gt0 : ∀ᶠ s : ℝ in 𝓝[<] (1 : ℝ), (0 : ℝ) < s :=
        nhdsWithin_le_nhds (isOpen_Ioi.mem_nhds (zero_lt_one : (0 : ℝ) < 1))
      filter_upwards [hev_gt0,
        (self_mem_nhdsWithin : ∀ᶠ s : ℝ in 𝓝[<] (1 : ℝ), s < 1)] with s hs0 hs1
      change s < 1 at hs1
      have hs_lt : s < s₀ := by linarith [hs₀_eq_one, hs1]
      exact hMγ_bound s ⟨hs0.le, hs_lt⟩
    have hlim := le_of_tendsto_of_tendsto
      (hcont_lhs.tendsto.mono_left nhdsWithin_le_nhds)
      (hcont_rhs.tendsto.mono_left nhdsWithin_le_nhds) hev_le
    rw [hγ1, one_mul] at hlim
    exact hlim
  · have hs₀_pos : 0 < s₀ := by
      rcases eq_or_lt_of_le hs₀_mem_Icc.1 with h0 | hpos
      · exfalso; apply hs₀_mem; rwa [← h0]
      · exact hpos
    have hex_gt : ∃ s ∈ Set.Ico (0 : ℝ) s₀, ‖z‖ ≤ ‖γ s‖ := by
      by_contra hall
      push Not at hall
      have hcomp : IsCompact (Metric.closedBall (0 : ℂ) ‖z‖) := isCompact_closedBall 0 ‖z‖
      have hseq_mem : ∀ n : ℕ,
          γ (s₀ * (1 - 1 / ((n + 2 : ℕ) : ℝ))) ∈ Metric.closedBall (0 : ℂ) ‖z‖ := by
        intro n
        have hn_pos : (0 : ℝ) < (n + 2 : ℕ) := by positivity
        have h1 : 0 < 1 - 1 / ((n + 2 : ℕ) : ℝ) := by
          rw [sub_pos, div_lt_one hn_pos]; exact_mod_cast (by omega : 1 < n + 2)
        have h2 : 1 - 1 / ((n + 2 : ℕ) : ℝ) < 1 := by
          rw [sub_lt_self_iff]; positivity
        have ht_ico : s₀ * (1 - 1 / ((n + 2 : ℕ) : ℝ)) ∈ Set.Ico (0 : ℝ) s₀ :=
          ⟨mul_nonneg hs₀_pos.le h1.le, mul_lt_of_lt_one_right hs₀_pos h2⟩
        exact mem_closedBall_zero_iff.mpr (hall _ ht_ico).le
      obtain ⟨w₀, hw₀_cb, φ, hφ_mono, hφ_lim⟩ := hcomp.tendsto_subseq hseq_mem
      have hw₀_ball : w₀ ∈ Metric.ball (0 : ℂ) 1 :=
        mem_ball_zero_iff.mpr
          ((mem_closedBall_zero_iff.mp hw₀_cb).trans_lt (mem_ball_zero_iff.mp hz))
      have ht_lim : Tendsto (fun n : ℕ ↦ s₀ * (1 - 1 / ((n + 2 : ℕ) : ℝ))) atTop (𝓝 s₀) := by
        have h1 : Tendsto (fun n : ℕ ↦ ((n + 2 : ℕ) : ℝ)) atTop atTop :=
          tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 2)
        have h2 : Tendsto (fun n : ℕ ↦ s₀ * (1 - 1 / ((n + 2 : ℕ) : ℝ)))
            atTop (𝓝 (s₀ * (1 - 0))) :=
          tendsto_const_nhds.mul (tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop h1))
        simpa using h2
      have hfw₀ : f w₀ = (s₀ : ℂ) * f z := by
        have hf_cont : ContinuousAt f w₀ :=
          (hf_diff.differentiableAt (isOpen_ball.mem_nhds hw₀_ball)).continuousAt
        have hlim1 : Tendsto (fun k : ℕ ↦ f (γ (s₀ * (1 - 1 / ((φ k + 2 : ℕ) : ℝ)))))
            atTop (𝓝 (f w₀)) :=
          hf_cont.tendsto.comp hφ_lim
        have hlim2 : Tendsto (fun k : ℕ ↦
            ((s₀ * (1 - 1 / ((φ k + 2 : ℕ) : ℝ)) : ℝ) : ℂ) * f z)
            atTop (𝓝 ((s₀ : ℂ) * f z)) :=
          ((Complex.continuous_ofReal.tendsto s₀).comp
            (ht_lim.comp hφ_mono.tendsto_atTop)).mul_const _
        have heq_fn : ∀ k : ℕ, f (γ (s₀ * (1 - 1 / ((φ k + 2 : ℕ) : ℝ)))) =
            ((s₀ * (1 - 1 / ((φ k + 2 : ℕ) : ℝ)) : ℝ) : ℂ) * f z := by
          intro k
          have hn_pos : (0 : ℝ) < (φ k + 2 : ℕ) := by positivity
          have h1 : 0 < 1 - 1 / ((φ k + 2 : ℕ) : ℝ) := by
            rw [sub_pos, div_lt_one hn_pos]; exact_mod_cast (by omega : 1 < φ k + 2)
          have h2 : 1 - 1 / ((φ k + 2 : ℕ) : ℝ) < 1 := by
            rw [sub_lt_self_iff]; positivity
          exact hfγ _ ⟨mul_nonneg hs₀_pos.le h1.le, mul_lt_of_lt_one_right hs₀_pos h2⟩
        simp_rw [heq_fn] at hlim1
        exact tendsto_nhds_unique hlim1 hlim2
      apply hs₀_mem
      refine ⟨hs₀_mem_Icc, fun u hu ↦ ?_⟩
      rcases eq_or_lt_of_le hu.2 with rfl | hlt
      · exact ⟨w₀, hw₀_ball, hfw₀⟩
      · exact hIco_mem u ⟨hu.1, hlt⟩
    obtain ⟨s, hs_ico, hzs⟩ := hex_gt
    calc M ‖z‖ ≤ M ‖γ s‖ := hM_mono ⟨norm_nonneg _, mem_ball_zero_iff.mp hz⟩
          ⟨norm_nonneg _, mem_ball_zero_iff.mp (hγ_ball s hs_ico)⟩ hzs
      _ ≤ s * ‖f z‖ := hMγ_bound s hs_ico
      _ ≤ 1 * ‖f z‖ := mul_le_mul_of_nonneg_right (hs_ico.2.le.trans hs₀_mem_Icc.2) hfz_pos.le
      _ = ‖f z‖ := one_mul _

/-- General radial growth lower bound from a radial derivative lower bound on `Metric.ball 0 1`
for injective holomorphic maps fixing `0`. -/
theorem lower_growth_of_deriv_lower_bound {f : ℂ → ℂ} {m M : ℝ → ℝ}
    (hf_diff : DifferentiableOn ℂ f (Metric.ball 0 1)) (hf0 : f 0 = 0)
    (hf_inj : Set.InjOn f (Metric.ball 0 1))
    (hm_pos : ∀ t ∈ Set.Ico (0 : ℝ) 1, 0 < m t)
    (hM0 : M 0 = 0)
    (hM_deriv : ∀ t ∈ Set.Ico (0 : ℝ) 1, HasDerivAt M (m t) t)
    (hderiv_lb : ∀ w ∈ Metric.ball (0 : ℂ) 1, m ‖w‖ ≤ ‖deriv f w‖)
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    M ‖z‖ ≤ ‖f z‖ := by
  by_cases hz0 : z = 0
  · subst hz0
    simp [hf0, hM0]
  · exact segment_lift_bound hf_diff hf0 hf_inj hm_pos hM0 hM_deriv hderiv_lb hz hz0

private lemma frontier_image_ball_nonempty {f : ℂ → ℂ}
    (hf_diff : DifferentiableOn ℂ f (Metric.ball 0 1))
    (hf_inj : Set.InjOn f (Metric.ball 0 1)) :
    (frontier (f '' Metric.ball 0 1)).Nonempty := by
  let U : Set ℂ := f '' Metric.ball 0 1
  have hU_open : IsOpen U :=
    TauCeti.isOpen_image_of_differentiableOn_of_injOn isOpen_ball hf_diff hf_inj
  have hU_ne : U.Nonempty := ⟨f 0, 0, mem_ball_self one_pos, rfl⟩
  by_contra hempty
  rw [not_nonempty_iff_eq_empty] at hempty
  have hcl : closure U = U := by
    refine subset_antisymm (fun x hx ↦ ?_) subset_closure
    by_contra hnx
    have hfr : x ∈ frontier U := by
      rw [frontier, hU_open.interior_eq]
      exact ⟨hx, hnx⟩
    rw [hempty] at hfr
    exact hfr
  have hU_univ : U = Set.univ :=
    (isClopen_iff.mp ⟨closure_eq_iff_isClosed.mp hcl, hU_open⟩).resolve_left hU_ne.ne_empty
  let invf : ℂ → ℂ := Function.invFunOn f (Metric.ball 0 1)
  have hinv_diff : Differentiable ℂ invf := by
    rw [← differentiableOn_univ, ← hU_univ]
    exact DifferentiableOn.invFunOn hf_diff isOpen_ball hf_inj
  have hinv_bdd : Bornology.IsBounded (Set.range invf) :=
    Metric.isBounded_iff_subset_closedBall (0 : ℂ) |>.mpr
      ⟨1, Set.range_subset_iff.mpr fun w ↦ by
        have hwU : w ∈ U := by rw [hU_univ]; trivial
        exact mem_closedBall_zero_iff.mpr (mem_ball_zero_iff.mp (Function.invFunOn_mem hwU)).le⟩
  have hconst := hinv_diff.apply_eq_apply_of_bounded hinv_bdd 0 1
  have h0U : (0 : ℂ) ∈ U := by rw [hU_univ]; trivial
  have h1U : (1 : ℂ) ∈ U := by rw [hU_univ]; trivial
  have h0 : f (invf 0) = 0 := Function.invFunOn_eq h0U
  have h1 : f (invf 1) = 1 := Function.invFunOn_eq h1U
  rw [← hconst, h0] at h1
  exact zero_ne_one h1

/-- If `f` is schlicht on `Metric.ball 0 1` and satisfies `m ‖z‖ ≤ ‖f z‖` with
`Tendsto m (𝓝[<] 1) (𝓝 L)`, then `L ≤ boundaryDistAtZero f`. -/
theorem le_boundaryDistAtZero_of_radial_lower_bound {f : ℂ → ℂ} {m : ℝ → ℝ} {L : ℝ}
    (hf : Complex.IsSchlicht f)
    (hm_lb : ∀ z ∈ Metric.ball (0 : ℂ) 1, m ‖z‖ ≤ ‖f z‖)
    (hm_lim : Tendsto m (𝓝[<] 1) (𝓝 L)) :
    L ≤ boundaryDistAtZero f := by
  let U : Set ℂ := f '' Metric.ball 0 1
  have hU_open : IsOpen U :=
    TauCeti.isOpen_image_of_differentiableOn_of_injOn isOpen_ball
      hf.isNormalizedAnalytic.differentiableOn hf.injOn
  have hfr_ne : (frontier U).Nonempty :=
    frontier_image_ball_nonempty hf.isNormalizedAnalytic.differentiableOn hf.injOn
  rw [boundaryDistAtZero_def, Metric.le_infDist hfr_ne]
  intro w hw
  have hw_cl : w ∈ closure U := hw.1
  have hw_not_mem : w ∉ U := by
    have h2 : w ∉ interior U := hw.2
    rwa [hU_open.interior_eq] at h2
  rw [Metric.mem_closure_iff] at hw_cl
  choose y hyU hydist using fun n : ℕ ↦
    hw_cl (1 / ((n + 1 : ℕ) : ℝ)) (by positivity)
  choose z hz_ball hfz using hyU
  have hfw_lim : Tendsto (fun n : ℕ ↦ f (z n)) atTop (𝓝 w) := by
    rw [tendsto_iff_dist_tendsto_zero]
    refine squeeze_zero (g := fun n : ℕ ↦ 1 / ((n + 1 : ℕ) : ℝ))
      (fun _ ↦ dist_nonneg) (fun n ↦ ?_)
      ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop
        (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)))
    rw [hfz n, dist_comm]
    exact (hydist n).le
  have hzn_lim : Tendsto (fun n : ℕ ↦ ‖z n‖) atTop (𝓝[<] 1) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, Eventually.of_forall fun n ↦ mem_ball_zero_iff.mp (hz_ball n)⟩
    rw [Metric.tendsto_nhds]
    intro ε hε
    by_contra hnot
    rw [Filter.not_eventually] at hnot
    let r : ℝ := max 0 (1 - ε / 2)
    have hr_lt : r < 1 := max_lt zero_lt_one (by linarith)
    have hfreq : ∃ᶠ n in atTop, ‖z n‖ ≤ r := by
      refine hnot.mono fun n hn ↦ ?_
      rw [Real.dist_eq, abs_lt, not_and_or, not_lt, not_lt] at hn
      rcases hn with hle | hge
      · exact le_max_of_le_right (by linarith)
      · exfalso
        have hlt1 : ‖z n‖ < 1 := mem_ball_zero_iff.mp (hz_ball n)
        linarith
    obtain ⟨φ, hφ_mono, hφ_le⟩ := extraction_of_frequently_atTop hfreq
    have hcomp : IsCompact (Metric.closedBall (0 : ℂ) r) := isCompact_closedBall 0 r
    obtain ⟨z₀, hz₀_cb, ψ, hψ_mono, hψ_lim⟩ :=
      hcomp.tendsto_subseq fun k ↦ mem_closedBall_zero_iff.mpr (hφ_le k)
    have hz₀_ball : z₀ ∈ Metric.ball (0 : ℂ) 1 :=
      mem_ball_zero_iff.mpr ((mem_closedBall_zero_iff.mp hz₀_cb).trans_lt hr_lt)
    have hf_cont : ContinuousAt f z₀ :=
      (hf.isNormalizedAnalytic.differentiableOn.differentiableAt
        (isOpen_ball.mem_nhds hz₀_ball)).continuousAt
    have hlim1 : Tendsto (fun k : ℕ ↦ f (z (φ (ψ k)))) atTop (𝓝 (f z₀)) :=
      hf_cont.tendsto.comp hψ_lim
    have hlim2 : Tendsto (fun k : ℕ ↦ f (z (φ (ψ k)))) atTop (𝓝 w) :=
      hfw_lim.comp (hφ_mono.comp hψ_mono).tendsto_atTop
    exact hw_not_mem ⟨z₀, hz₀_ball, tendsto_nhds_unique hlim1 hlim2⟩
  have hm_zn : Tendsto (fun n : ℕ ↦ m ‖z n‖) atTop (𝓝 L) := hm_lim.comp hzn_lim
  have hnorm_zn : Tendsto (fun n : ℕ ↦ ‖f (z n)‖) atTop (𝓝 ‖w‖) := hfw_lim.norm
  have hle_w : L ≤ ‖w‖ :=
    le_of_tendsto_of_tendsto hm_zn hnorm_zn (Eventually.of_forall fun n ↦ hm_lb (z n) (hz_ball n))
  rwa [hf.isNormalizedAnalytic.map_zero, Complex.dist_eq, zero_sub, norm_neg]

/-- If `f` is schlicht on `Metric.ball 0 1`, `L ≤ boundaryDistAtZero f`, and `f(t u) → w₀` as
`t → 1⁻` for some unit vector `u` and `w₀` with `‖w₀‖ = L`, then `boundaryDistAtZero f = L`. -/
theorem boundaryDistAtZero_eq_of_radial_tendsto {f : ℂ → ℂ} {L : ℝ} {u w₀ : ℂ}
    (hf : Complex.IsSchlicht f) (hL_lb : L ≤ boundaryDistAtZero f)
    (hu : ‖u‖ = 1) (hw₀_norm : ‖w₀‖ = L)
    (hw₀_lim : Tendsto (fun t : ℝ ↦ f ((t : ℂ) * u)) (𝓝[<] 1) (𝓝 w₀)) :
    boundaryDistAtZero f = L := by
  refine le_antisymm ?_ hL_lb
  let U : Set ℂ := f '' Metric.ball 0 1
  have hU_open : IsOpen U :=
    TauCeti.isOpen_image_of_differentiableOn_of_injOn isOpen_ball
      hf.isNormalizedAnalytic.differentiableOn hf.injOn
  have hw₀_cl : w₀ ∈ closure U := by
    rw [mem_closure_iff_nhds]
    intro V hV
    have hev1 : ∀ᶠ t : ℝ in 𝓝[<] (1 : ℝ), f ((t : ℂ) * u) ∈ V := hw₀_lim hV
    have hev0 : ∀ᶠ t : ℝ in 𝓝[<] (1 : ℝ), (0 : ℝ) < t :=
      nhdsWithin_le_nhds (isOpen_Ioi.mem_nhds (zero_lt_one : (0 : ℝ) < 1))
    obtain ⟨t, htV, ht0, ht1⟩ := Filter.Eventually.exists
      (hev1.and (hev0.and (self_mem_nhdsWithin : ∀ᶠ s : ℝ in 𝓝[<] (1 : ℝ), s < 1)))
    refine ⟨f ((t : ℂ) * u), htV, (t : ℂ) * u, ?_, rfl⟩
    rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg ht0.le, hu,
      mul_one]
    exact ht1
  have hw₀_not_mem : w₀ ∉ U := by
    rintro ⟨z₀, hz₀_ball, hfz₀⟩
    have hz₀_lt : ‖z₀‖ < 1 := mem_ball_zero_iff.mp hz₀_ball
    let δ : ℝ := (1 - ‖z₀‖) / 2
    have hδ_pos : 0 < δ := half_pos (sub_pos.mpr hz₀_lt)
    have hball_sub : Metric.ball z₀ δ ⊆ Metric.ball (0 : ℂ) 1 := fun w hw ↦ by
      rw [mem_ball_zero_iff]
      have htri : ‖w‖ ≤ ‖w - z₀‖ + ‖z₀‖ := by simpa using norm_add_le (w - z₀) z₀
      have hwd : ‖w - z₀‖ < δ := by simpa [Complex.dist_eq] using Metric.mem_ball.mp hw
      dsimp [δ] at hwd
      linarith
    have hV_open : IsOpen (f '' Metric.ball z₀ δ) :=
      TauCeti.isOpen_image_of_differentiableOn_of_injOn isOpen_ball
        (hf.isNormalizedAnalytic.differentiableOn.mono hball_sub) (hf.injOn.mono hball_sub)
    have hV_nhds : f '' Metric.ball z₀ δ ∈ 𝓝 w₀ :=
      hV_open.mem_nhds ⟨z₀, Metric.mem_ball_self hδ_pos, hfz₀⟩
    have hr_lt : ‖z₀‖ + δ < 1 := by dsimp [δ]; linarith
    have hev2 : ∀ᶠ t : ℝ in 𝓝[<] (1 : ℝ),
        f ((t : ℂ) * u) ∈ f '' Metric.ball z₀ δ := hw₀_lim hV_nhds
    have hev_gtr : ∀ᶠ t : ℝ in 𝓝[<] (1 : ℝ), ‖z₀‖ + δ < t :=
      nhdsWithin_le_nhds (isOpen_Ioi.mem_nhds hr_lt)
    obtain ⟨t, htV, ht_gt, ht_lt⟩ := Filter.Eventually.exists
      (hev2.and (hev_gtr.and (self_mem_nhdsWithin : ∀ᶠ s : ℝ in 𝓝[<] (1 : ℝ), s < 1)))
    obtain ⟨z₁, hz₁_ball, hfz₁⟩ := htV
    have htu_ball : (t : ℂ) * u ∈ Metric.ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg ((norm_nonneg z₀).trans (by linarith)), hu, mul_one]
      exact ht_lt
    have heq_z : (t : ℂ) * u = z₁ := hf.injOn htu_ball (hball_sub hz₁_ball) hfz₁.symm
    have hnorm_eq := congrArg norm heq_z
    rw [norm_mul, Complex.norm_real,
      Real.norm_of_nonneg ((norm_nonneg z₀).trans (by linarith)), hu, mul_one] at hnorm_eq
    have hz₁_lt : ‖z₁‖ < ‖z₀‖ + δ := by
      have htri : ‖z₁‖ ≤ ‖z₁ - z₀‖ + ‖z₀‖ := by simpa using norm_add_le (z₁ - z₀) z₀
      have hwd : ‖z₁ - z₀‖ < δ := by simpa [Complex.dist_eq] using Metric.mem_ball.mp hz₁_ball
      linarith
    linarith
  have hw₀_fr : w₀ ∈ frontier U := by
    rw [frontier, hU_open.interior_eq]
    exact ⟨hw₀_cl, hw₀_not_mem⟩
  calc boundaryDistAtZero f ≤ dist (f 0) w₀ := Metric.infDist_le_dist_of_mem hw₀_fr
    _ = L := by rw [hf.isNormalizedAnalytic.map_zero, Complex.dist_eq, zero_sub, norm_neg, hw₀_norm]

end BoundaryDistance

/-! ### Marx–Strohhäcker / Robertson bounds for normalized convex functions -/

section ConvexBounds

private lemma sum_range_succ_mul_two (m : ℕ) :
    (∑ k ∈ Finset.range (m + 1), ((k + 1 : ℕ) : ℝ) * 2) = (m + 1 : ℝ) * ((m + 2 : ℕ) : ℝ) := by
  induction m with
  | zero => simp
  | succ d ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    ring

/-- **Robertson's coefficient bound for normalized convex functions:** if
`g ∈ Complex.IsConvexAnalytic`, then `‖Complex.taylorCoeffZero g n‖ ≤ 1` for all `n ≥ 1`. -/
theorem norm_taylorCoeffZero_le_one_of_isConvexAnalytic {g : ℂ → ℂ}
    (hg : Complex.IsConvexAnalytic g) {n : ℕ} (hn : 1 ≤ n) :
    ‖Complex.taylorCoeffZero g n‖ ≤ 1 := by
  have hg_diff : DifferentiableOn ℂ g (Metric.ball 0 1) := hg.isNormalizedAnalytic.differentiableOn
  have hg'_diff : DifferentiableOn ℂ (deriv g) (Metric.ball 0 1) := hg_diff.deriv isOpen_ball
  let P : ℂ → ℂ := fun z ↦ 1 + z * deriv (deriv g) z / deriv g z
  have hP_norm : Complex.IsNormalizedCaratheodory P := by
    refine Complex.isNormalizedCaratheodory_iff.mpr ⟨Complex.isCaratheodoryOnDisc_iff.mpr
      ⟨?_, fun z hz ↦ (hg.re_one_add_mul_deriv_div_pos hz).le⟩, ?_⟩
    · exact (differentiableOn_const 1).add
        ((differentiableOn_id.mul (hg'_diff.deriv isOpen_ball)).div hg'_diff
          fun z hz ↦ hg.deriv_ne_zero hz)
    · simp [P, hg.isNormalizedAnalytic.deriv_zero]
  have hode : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      z * deriv (deriv g) z = deriv g z * (P z - 1) := fun z hz ↦ by
    dsimp [P]
    have hd_ne := hg.deriv_ne_zero hz
    field_simp [hd_ne]
    ring
  have hode_eq : Set.EqOn (fun z ↦ z * deriv (deriv g) z)
      (fun z ↦ deriv g z * (P z - 1)) (Metric.ball 0 1) := fun z hz ↦ hode z hz
  have hcoeff_eq : ∀ m : ℕ,
      Complex.taylorCoeffZero (fun z ↦ z * deriv (deriv g) z) m =
        Complex.taylorCoeffZero (fun z ↦ deriv g z * (P z - 1)) m := by
    intro m
    rw [Complex.taylorCoeffZero_def, Complex.taylorCoeffZero_def]
    congr 1
    exact (hode_eq.eventuallyEq_of_mem (ball_mem_nhds 0 one_pos)).iteratedDeriv_eq m
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases eq_or_lt_of_le hn with rfl | hgt
    · rw [Complex.taylorCoeffZero_one, hg.isNormalizedAnalytic.deriv_zero, norm_one]
    · obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, (Nat.sub_add_cancel hn).symm⟩
      have hm_pos : 1 ≤ m := by omega
      have h1 := hcoeff_eq m
      have hP_sub_diff : DifferentiableOn ℂ (fun z ↦ P z - 1) (Metric.ball 0 1) :=
        (Complex.isCaratheodoryOnDisc_iff.mp
          (Complex.isNormalizedCaratheodory_iff.mp hP_norm).1).1.sub (differentiableOn_const 1)
      rw [taylorCoeffZero_id_mul (hg'_diff.deriv isOpen_ball) m] at h1
      simp only [show m ≠ 0 by omega, ↓reduceIte] at h1
      have hm_sub : m - 1 + 1 = m := Nat.sub_add_cancel hm_pos
      rw [taylorCoeffZero_deriv hg'_diff (m - 1), hm_sub,
        taylorCoeffZero_deriv hg_diff m,
        taylorCoeffZero_mul (f₁ := deriv g) (f₂ := fun z ↦ P z - 1) hg'_diff hP_sub_diff m]
        at h1
      have hterm0 : Complex.taylorCoeffZero (fun z ↦ P z - 1) 0 = 0 := by
        simp [Complex.taylorCoeffZero_zero, (Complex.isNormalizedCaratheodory_iff.mp hP_norm).2]
      have hsum_split :
          ∑ k ∈ Finset.range (m + 1),
            Complex.taylorCoeffZero (deriv g) k *
              Complex.taylorCoeffZero (fun z ↦ P z - 1) (m - k) =
          ∑ k ∈ Finset.range m,
            Complex.taylorCoeffZero (deriv g) k *
              Complex.taylorCoeffZero (fun z ↦ P z - 1) (m - k) := by
        rw [Finset.sum_range_succ, Nat.sub_self, hterm0, mul_zero, add_zero]
      rw [hsum_split] at h1
      have hnorm_lhs : ‖((m : ℂ) * (((m + 1 : ℕ) : ℂ) * Complex.taylorCoeffZero g (m + 1)))‖ =
          (m : ℝ) * ((m + 1 : ℕ) : ℝ) * ‖Complex.taylorCoeffZero g (m + 1)‖ := by
        rw [norm_mul, norm_mul, Complex.norm_natCast, Complex.norm_natCast, mul_assoc]
      have hnorm_rhs :
          ‖∑ k ∈ Finset.range m,
            Complex.taylorCoeffZero (deriv g) k *
              Complex.taylorCoeffZero (fun z ↦ P z - 1) (m - k)‖ ≤
          ∑ k ∈ Finset.range m, ((k + 1 : ℕ) : ℝ) * 2 := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k hk ↦ ?_)
        have hk_lt : k < m := Finset.mem_range.mp hk
        have hmk_pos : 1 ≤ m - k := by omega
        rw [norm_mul, taylorCoeffZero_deriv hg_diff k, norm_mul, Complex.norm_natCast]
        have hg_le : ‖Complex.taylorCoeffZero g (k + 1)‖ ≤ 1 :=
          ih (k + 1) (by omega) (by omega)
        have hP_cont : ContDiffAt ℂ (m - k) P 0 :=
          ((Complex.isCaratheodoryOnDisc_iff.mp
            (Complex.isNormalizedCaratheodory_iff.mp hP_norm).1).1.analyticOnNhd
              isOpen_ball 0 (mem_ball_self one_pos)).contDiffAt
        have hP_sub_coeff : Complex.taylorCoeffZero (fun z ↦ P z - 1) (m - k) =
            Complex.taylorCoeffZero P (m - k) := by
          have hsub_fn : (fun z : ℂ ↦ P z - 1) = P - fun _ : ℂ ↦ (1 : ℂ) := rfl
          rw [Complex.taylorCoeffZero_def, Complex.taylorCoeffZero_def, hsub_fn,
            iteratedDeriv_sub hP_cont contDiffAt_const,
            iteratedDeriv_const_eq_zero (by omega : m - k ≠ 0), sub_zero]
        rw [hP_sub_coeff]
        have hP_le : ‖Complex.taylorCoeffZero P (m - k)‖ ≤ 2 :=
          hP_norm.norm_iteratedDeriv_zero_div_factorial_le hmk_pos
        calc ((k + 1 : ℕ) : ℝ) * ‖Complex.taylorCoeffZero g (k + 1)‖ *
              ‖Complex.taylorCoeffZero P (m - k)‖
            ≤ ((k + 1 : ℕ) : ℝ) * 1 * 2 :=
              mul_le_mul (mul_le_mul_of_nonneg_left hg_le (by positivity)) hP_le
                (norm_nonneg _) (by positivity)
          _ = ((k + 1 : ℕ) : ℝ) * 2 := by ring
      have hsum_val : (∑ k ∈ Finset.range m, ((k + 1 : ℕ) : ℝ) * 2) =
          (m : ℝ) * ((m + 1 : ℕ) : ℝ) := by
        have h := sum_range_succ_mul_two (m - 1)
        have hm1' : m - 1 + 1 = m := hm_sub
        rw [hm1'] at h
        have hm1 : (m : ℝ) = ((m - 1 : ℕ) : ℝ) + 1 := by exact_mod_cast hm_sub.symm
        have hm2 : ((m + 1 : ℕ) : ℝ) = ((m - 1 + 2 : ℕ) : ℝ) := by
          exact_mod_cast (by omega : m + 1 = m - 1 + 2)
        rw [h, hm1, hm2]
      have hprod_pos : (0 : ℝ) < (m : ℝ) * ((m + 1 : ℕ) : ℝ) := by positivity
      have hfinal : (m : ℝ) * ((m + 1 : ℕ) : ℝ) * ‖Complex.taylorCoeffZero g (m + 1)‖ ≤
          (m : ℝ) * ((m + 1 : ℕ) : ℝ) * 1 := by
        rw [← hnorm_lhs, h1, mul_one, ← hsum_val]
        exact hnorm_rhs
      exact le_of_mul_le_mul_left hfinal hprod_pos

/-- **Distortion bounds for normalized convex functions:** for `g ∈ Complex.IsConvexAnalytic`
and `z ∈ Metric.ball (0 : ℂ) 1`,
`1 / (1 + ‖z‖) ^ 2 ≤ ‖deriv g z‖ ≤ 1 / (1 - ‖z‖) ^ 2`. -/
theorem norm_deriv_bounds_of_isConvexAnalytic {g : ℂ → ℂ}
    (hg : Complex.IsConvexAnalytic g) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    1 / (1 + ‖z‖) ^ 2 ≤ ‖deriv g z‖ ∧ ‖deriv g z‖ ≤ 1 / (1 - ‖z‖) ^ 2 := by
  have hz_lt : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  have h1z_pos : 0 < 1 - ‖z‖ := sub_pos.mpr hz_lt
  have h1pz_pos : 0 < 1 + ‖z‖ := by linarith [norm_nonneg z]
  refine ⟨?_, ?_⟩
  · by_cases hz0 : z = 0
    · subst hz0
      simp [hg.isNormalizedAnalytic.deriv_zero]
    · have hg_diff : DifferentiableOn ℂ g (Metric.ball 0 1) :=
        hg.isNormalizedAnalytic.differentiableOn
      have hg'_diff : DifferentiableOn ℂ (deriv g) (Metric.ball 0 1) := hg_diff.deriv isOpen_ball
      let P : ℂ → ℂ := fun w ↦ 1 + w * deriv (deriv g) w / deriv g w
      have hP_norm : Complex.IsNormalizedCaratheodory P := by
        refine Complex.isNormalizedCaratheodory_iff.mpr ⟨Complex.isCaratheodoryOnDisc_iff.mpr
          ⟨(differentiableOn_const 1).add
            ((differentiableOn_id.mul (hg'_diff.deriv isOpen_ball)).div hg'_diff
              fun w hw ↦ hg.deriv_ne_zero hw),
            fun w hw ↦ (hg.re_one_add_mul_deriv_div_pos hw).le⟩,
          by simp [P, hg.isNormalizedAnalytic.deriv_zero]⟩
      let u : ℂ := z / (‖z‖ : ℂ)
      have hu_norm : ‖u‖ = 1 := by
        dsimp [u]
        rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg z),
          div_self (norm_ne_zero_iff.mpr hz0)]
      let φ : ℝ → ℝ := fun t ↦ Real.log ‖deriv g ((t : ℂ) * u)‖ + 2 * Real.log (1 + t)
      have hφ_cont : ContinuousOn φ (Set.Icc 0 ‖z‖) := by
        have hline_cont : ContinuousOn (fun t : ℝ ↦ (t : ℂ) * u) (Set.Icc 0 ‖z‖) :=
          (Complex.continuous_ofReal.mul continuous_const).continuousOn
        have hline_maps : Set.MapsTo (fun t : ℝ ↦ (t : ℂ) * u) (Set.Icc 0 ‖z‖) (Metric.ball 0 1) :=
          fun t ht ↦ by
            rw [mem_ball_zero_iff, norm_mul, Complex.norm_real,
              Real.norm_of_nonneg ht.1, hu_norm, mul_one]
            exact ht.2.trans_lt hz_lt
        refine ContinuousOn.add ?_ ?_
        · refine Real.continuousOn_log.comp (hg'_diff.continuousOn.comp hline_cont hline_maps).norm
            fun t ht ↦ ?_
          exact norm_ne_zero_iff.mpr (hg.deriv_ne_zero (hline_maps ht))
        · refine continuousOn_const.mul (Real.continuousOn_log.comp
            (continuous_const.add continuous_id).continuousOn fun t ht ↦ ?_)
          simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
          have ht0 : 0 ≤ t := ht.1
          linarith
      have hφ_hasDeriv : ∀ t ∈ Set.Ioo (0 : ℝ) ‖z‖,
          HasDerivAt φ
            (((starRingEnd ℂ (deriv g ((t : ℂ) * u)) *
              (deriv (deriv g) ((t : ℂ) * u) * u)).re / ‖deriv g ((t : ℂ) * u)‖) /
              ‖deriv g ((t : ℂ) * u)‖ + 2 / (1 + t)) t := by
        intro t ht
        have ht_mem : (t : ℂ) * u ∈ Metric.ball (0 : ℂ) 1 := by
          rw [mem_ball_zero_iff, norm_mul, Complex.norm_real,
            Real.norm_of_nonneg ht.1.le, hu_norm, mul_one]
          exact ht.2.trans hz_lt
        have hd_ne : deriv g ((t : ℂ) * u) ≠ 0 := hg.deriv_ne_zero ht_mem
        have hline : HasDerivAt (fun s : ℝ ↦ (s : ℂ) * u) u t := by
          simpa using (hasDerivAt_id t).ofReal_comp.mul_const u
        have hdg_at : HasDerivAt (fun s : ℝ ↦ deriv g ((s : ℂ) * u))
            (deriv (deriv g) ((t : ℂ) * u) * u) t := by
          have h1 := ((hg'_diff.differentiableAt (isOpen_ball.mem_nhds ht_mem)).hasDerivAt.scomp
            t hline)
          simpa [Function.comp_def, smul_eq_mul, mul_comm] using h1
        have hnorm_at := hasDerivAt_norm_of_hasDerivAt hdg_at hd_ne
        have hlog1 : HasDerivAt (fun s : ℝ ↦ Real.log ‖deriv g ((s : ℂ) * u)‖)
            (((starRingEnd ℂ (deriv g ((t : ℂ) * u)) *
              (deriv (deriv g) ((t : ℂ) * u) * u)).re / ‖deriv g ((t : ℂ) * u)‖) /
              ‖deriv g ((t : ℂ) * u)‖) t :=
          hnorm_at.log (norm_ne_zero_iff.mpr hd_ne)
        have hlog2 : HasDerivAt (fun s : ℝ ↦ 2 * Real.log (1 + s)) (2 / (1 + t)) t := by
          have h1 := ((hasDerivAt_id t).const_add (1 : ℝ)).log (by linarith [ht.1] : 1 + t ≠ 0)
          simpa [div_eq_mul_inv] using h1.const_mul (2 : ℝ)
        exact hlog1.add hlog2
      have hφ_deriv : ∀ t ∈ Set.Ioo (0 : ℝ) ‖z‖, 0 ≤ deriv φ t := by
        intro t ht
        have ht_mem : (t : ℂ) * u ∈ Metric.ball (0 : ℂ) 1 := by
          rw [mem_ball_zero_iff, norm_mul, Complex.norm_real,
            Real.norm_of_nonneg ht.1.le, hu_norm, mul_one]
          exact ht.2.trans hz_lt
        have hd_ne : deriv g ((t : ℂ) * u) ≠ 0 := hg.deriv_ne_zero ht_mem
        rw [(hφ_hasDeriv t ht).deriv]
        have hre_rel :
            ((starRingEnd ℂ (deriv g ((t : ℂ) * u)) *
              (deriv (deriv g) ((t : ℂ) * u) * u)).re / ‖deriv g ((t : ℂ) * u)‖) /
              ‖deriv g ((t : ℂ) * u)‖ =
            ((P ((t : ℂ) * u)).re - 1) / t := by
          have hP_re : (P ((t : ℂ) * u)).re - 1 =
              (((t : ℂ) * u) * deriv (deriv g) ((t : ℂ) * u) / deriv g ((t : ℂ) * u)).re := by
            simp [P]
          rw [hP_re, Complex.div_re, Complex.normSq_eq_norm_sq, div_div, ← sq, add_div]
          have ht_ne : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.1.ne'
          have hconj : starRingEnd ℂ (deriv g ((t : ℂ) * u)) *
              (deriv (deriv g) ((t : ℂ) * u) * u) =
              ((t : ℂ) * u * deriv (deriv g) ((t : ℂ) * u) *
                starRingEnd ℂ (deriv g ((t : ℂ) * u))) / (t : ℂ) := by
            field_simp [ht_ne]
          have hconj_re : (starRingEnd ℂ (deriv g ((t : ℂ) * u)) *
              (deriv (deriv g) ((t : ℂ) * u) * u)).re =
              ((t : ℂ) * u * deriv (deriv g) ((t : ℂ) * u) *
                starRingEnd ℂ (deriv g ((t : ℂ) * u))).re / t := by
            rw [hconj, Complex.div_ofReal_re]
          have hmul_re : ((t : ℂ) * u * deriv (deriv g) ((t : ℂ) * u) *
              starRingEnd ℂ (deriv g ((t : ℂ) * u))).re =
              ((t : ℂ) * u * deriv (deriv g) ((t : ℂ) * u)).re * (deriv g ((t : ℂ) * u)).re +
                ((t : ℂ) * u * deriv (deriv g) ((t : ℂ) * u)).im *
                  (deriv g ((t : ℂ) * u)).im := by
            simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im]
            ring
          rw [hconj_re, hmul_re]
          ring
        rw [hre_rel]
        have hP_lb :=
          (Complex.isNormalizedCaratheodory_iff.mp hP_norm).1.re_zero_mul_one_sub_div_one_add_le_re
            ht_mem
        rw [(Complex.isNormalizedCaratheodory_iff.mp hP_norm).2, Complex.one_re, one_mul,
          norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.1.le, hu_norm, mul_one] at hP_lb
        have h1t_pos : 0 < 1 + t := by linarith [ht.1]
        have hsub_ge : -2 * t / (1 + t) ≤ (P ((t : ℂ) * u)).re - 1 := by
          rw [div_le_iff₀ h1t_pos] at hP_lb ⊢
          linarith
        rw [div_add_div _ _ ht.1.ne' h1t_pos.ne', le_div_iff₀ (mul_pos ht.1 h1t_pos)]
        rw [div_le_iff₀ h1t_pos] at hsub_ge
        nlinarith
      have hmono := monotoneOn_of_deriv_nonneg (convex_Icc 0 ‖z‖) hφ_cont
        (fun t ht ↦ by
          rw [interior_Icc] at ht
          exact (hφ_hasDeriv t ht).differentiableAt.differentiableWithinAt)
        (fun t ht ↦ by rw [interior_Icc] at ht; exact hφ_deriv t ht)
      have hle := hmono ⟨le_rfl, norm_nonneg z⟩ ⟨norm_nonneg z, le_rfl⟩ (norm_nonneg z)
      have hzu : ((‖z‖ : ℝ) : ℂ) * u = z := by
        dsimp [u]
        exact mul_div_cancel₀ z (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz0))
      dsimp [φ] at hle
      simp only [zero_mul, hg.isNormalizedAnalytic.deriv_zero, norm_one,
        Real.log_one, add_zero, mul_zero, hzu] at hle
      have hexp := Real.exp_le_exp.mpr hle
      rw [Real.exp_zero, Real.exp_add,
        Real.exp_log (norm_pos_iff.mpr (hg.deriv_ne_zero hz)),
        show 2 * Real.log (1 + ‖z‖) = Real.log ((1 + ‖z‖) ^ 2) by
          rw [Real.log_pow]; norm_num,
        Real.exp_log (sq_pos_of_pos h1pz_pos)] at hexp
      rw [div_le_iff₀ (sq_pos_of_pos h1pz_pos)]
      linarith
  · have hg'_diff : DifferentiableOn ℂ (deriv g) (Metric.ball 0 1) :=
      hg.isNormalizedAnalytic.differentiableOn.deriv isOpen_ball
    have hsum_g' := Complex.hasSum_taylorCoeffZero_mul_pow hg'_diff hz
    have hsum_geom : HasSum (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) * ‖z‖ ^ n) (1 / (1 - ‖z‖) ^ 2) := by
      have h1 : HasSum (fun n : ℕ ↦ ((n : ℕ) : ℝ) * ‖z‖ ^ n) (‖z‖ / (1 - ‖z‖) ^ 2) :=
        hasSum_coe_mul_geometric_of_norm_lt_one
          (by rw [Real.norm_of_nonneg (norm_nonneg z)]; exact hz_lt)
      by_cases hz0 : z = 0
      · subst hz0
        simpa using (hasSum_single (0 : ℕ)
          (f := fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) * (0 : ℝ) ^ n) fun n hn ↦ by simp [hn])
      · have hnorm_ne : ‖z‖ ≠ 0 := norm_ne_zero_iff.mpr hz0
        have h1' := (hasSum_nat_add_iff' 1).mpr h1
        simp only [Finset.sum_range_one, CharP.cast_eq_zero, zero_mul, sub_zero] at h1'
        have hdiv := h1'.div_const ‖z‖
        rw [div_div, mul_comm ((1 - ‖z‖) ^ 2), ← div_div, div_self hnorm_ne] at hdiv
        refine hdiv.congr_fun fun n ↦ ?_
        rw [pow_succ, ← mul_assoc, mul_div_cancel_right₀ _ hnorm_ne]
    refine le_of_tendsto_of_tendsto hsum_g'.norm hsum_geom
      (Eventually.of_forall fun s ↦ (norm_sum_le _ _).trans (Finset.sum_le_sum fun n _ ↦ ?_))
    rw [norm_mul, norm_pow, taylorCoeffZero_deriv hg.isNormalizedAnalytic.differentiableOn n,
      norm_mul, Complex.norm_natCast]
    have hd_le := norm_taylorCoeffZero_le_one_of_isConvexAnalytic hg (by omega : 1 ≤ n + 1)
    calc ((n + 1 : ℕ) : ℝ) * ‖Complex.taylorCoeffZero g (n + 1)‖ * ‖z‖ ^ n
        ≤ ((n + 1 : ℕ) : ℝ) * 1 * ‖z‖ ^ n :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hd_le (by positivity))
            (pow_nonneg (norm_nonneg z) n)
      _ = ((n + 1 : ℕ) : ℝ) * ‖z‖ ^ n := by ring

/-- **Growth bounds for normalized convex functions:** for `g ∈ Complex.IsConvexAnalytic` and
`z ∈ Metric.ball (0 : ℂ) 1`,
`‖z‖ / (1 + ‖z‖) ≤ ‖g z‖ ≤ ‖z‖ / (1 - ‖z‖)`. -/
theorem norm_bounds_of_isConvexAnalytic {g : ℂ → ℂ}
    (hg : Complex.IsConvexAnalytic g) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    ‖z‖ / (1 + ‖z‖) ≤ ‖g z‖ ∧ ‖g z‖ ≤ ‖z‖ / (1 - ‖z‖) := by
  have hz_lt : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  refine ⟨?_, ?_⟩
  · refine lower_growth_of_deriv_lower_bound
      (m := fun t ↦ 1 / (1 + t) ^ 2) (M := fun t ↦ t / (1 + t))
      hg.isNormalizedAnalytic.differentiableOn hg.isNormalizedAnalytic.map_zero hg.isSchlicht.injOn
      (fun t ht ↦ by
        have h1t : 0 < 1 + t := by linarith [ht.1]
        exact div_pos zero_lt_one (sq_pos_of_pos h1t))
      (by norm_num)
      (fun t ht ↦ ?_)
      (fun w hw ↦ (norm_deriv_bounds_of_isConvexAnalytic hg hw).1) hz
    have h1t : 1 + t ≠ 0 := by linarith [ht.1]
    have hd1 : HasDerivAt (fun s : ℝ ↦ s / (1 + s)) (1 / (1 + t) ^ 2) t := by
      have h := (hasDerivAt_id' t).div ((hasDerivAt_id' t).const_add 1) h1t
      refine h.congr_deriv ?_
      field_simp [h1t]
      ring
    exact hd1
  · have hsum_g :=
      Complex.hasSum_taylorCoeffZero_mul_pow hg.isNormalizedAnalytic.differentiableOn hz
    have hsum_g' := (hasSum_nat_add_iff' 1).mpr hsum_g
    simp only [Finset.sum_range_one, pow_zero, mul_one, Complex.taylorCoeffZero_zero,
      hg.isNormalizedAnalytic.map_zero, sub_zero] at hsum_g'
    have hsum_geom : HasSum (fun n : ℕ ↦ ‖z‖ ^ (n + 1)) (‖z‖ / (1 - ‖z‖)) := by
      have h1 := (hasSum_geometric_of_lt_one (norm_nonneg z) hz_lt).mul_left ‖z‖
      refine h1.congr_fun fun n ↦ ?_
      rw [pow_succ']
    refine le_of_tendsto_of_tendsto hsum_g'.norm hsum_geom
      (Eventually.of_forall fun s ↦ (norm_sum_le _ _).trans (Finset.sum_le_sum fun n _ ↦ ?_))
    rw [norm_mul, norm_pow]
    have hd_le := norm_taylorCoeffZero_le_one_of_isConvexAnalytic hg (by omega : 1 ≤ n + 1)
    calc ‖Complex.taylorCoeffZero g (n + 1)‖ * ‖z‖ ^ (n + 1)
        ≤ 1 * ‖z‖ ^ (n + 1) := mul_le_mul_of_nonneg_right hd_le (pow_nonneg (norm_nonneg z) _)
      _ = ‖z‖ ^ (n + 1) := one_mul _

end ConvexBounds

/-! ### Real power series and unique-root helpers -/

section SeriesAndRoots

/-- Geometric tail series `∑' n, r ^ (n + N) = r ^ N / (1 - r)` for `0 ≤ r < 1`. -/
theorem hasSum_pow_add_of_lt_one {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (N : ℕ) :
    HasSum (fun n : ℕ ↦ r ^ (n + N)) (r ^ N / (1 - r)) := by
  have h1 := (hasSum_geometric_of_lt_one hr0 hr1).mul_right (r ^ N)
  rw [mul_comm, ← div_eq_mul_inv] at h1
  refine h1.congr_fun fun n ↦ ?_
  rw [pow_add]

/-- Logarithmic power series `∑' n, r ^ (n + 1) / (n + 1) = -Real.log (1 - r)` for `|r| < 1`. -/
theorem hasSum_pow_succ_div_log {r : ℝ} (hr : |r| < 1) :
    HasSum (fun n : ℕ ↦ r ^ (n + 1) / ((n + 1 : ℕ) : ℝ)) (-Real.log (1 - r)) :=
  (Real.hasSum_pow_div_log_of_abs_lt_one hr).congr_fun fun n ↦ by push_cast; rfl

/-- Alternating logarithmic power series
`∑' n, (-1 : ℝ) ^ n * r ^ (n + 1) / (n + 1) = Real.log (1 + r)` for `|r| < 1`. -/
theorem hasSum_alt_pow_succ_div_log {r : ℝ} (hr : |r| < 1) :
    HasSum (fun n : ℕ ↦ (-1 : ℝ) ^ n * r ^ (n + 1) / ((n + 1 : ℕ) : ℝ)) (Real.log (1 + r)) := by
  have h1 := hasSum_pow_succ_div_log (r := -r) (by simpa using hr)
  have hneg := h1.neg
  simp only [neg_neg, sub_neg_eq_add] at hneg
  refine hneg.congr_fun fun n ↦ ?_
  rw [neg_pow, pow_succ]
  ring

/-- Series `∑' n, (2 - 1 / (n + 1)) * r ^ (n + 1) = 2 * r / (1 - r) + Real.log (1 - r)` for
`0 ≤ r < 1`. -/
theorem hasSum_two_sub_inv_mul_pow {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    HasSum (fun n : ℕ ↦ (2 - 1 / ((n + 1 : ℕ) : ℝ)) * r ^ (n + 1))
      (2 * r / (1 - r) + Real.log (1 - r)) := by
  have hgeom := (hasSum_pow_add_of_lt_one hr0 hr1 1).mul_left (2 : ℝ)
  have hlog := (hasSum_pow_succ_div_log (r := r) (by rwa [abs_of_nonneg hr0])).neg
  have hsub := hgeom.add hlog
  simp only [pow_one, neg_neg, ← mul_div_assoc] at hsub
  refine hsub.congr_fun fun n ↦ ?_
  rw [add_comm n 1]
  ring

/-- Tail series `∑' n, (2 - 1 / (n + N)) * r ^ (n + N)` is bounded and summable for `0 ≤ r < 1`. -/
theorem summable_two_sub_inv_tail {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (N : ℕ) :
    Summable (fun n : ℕ ↦ (2 - 1 / ((n + N : ℕ) : ℝ)) * r ^ (n + N)) := by
  refine Summable.of_nonneg_of_le (fun n ↦ ?_) (fun n ↦ ?_)
    ((hasSum_pow_add_of_lt_one hr0 hr1 N).summable.mul_left 2)
  · have hpos : (0 : ℝ) ≤ 2 - 1 / ((n + N : ℕ) : ℝ) := by
      rcases Nat.eq_zero_or_pos (n + N) with h0 | hpos
      · simp [h0]
      · have h1 : (1 : ℝ) ≤ ((n + N : ℕ) : ℝ) := by exact_mod_cast hpos
        have : 1 / ((n + N : ℕ) : ℝ) ≤ 1 := div_le_one_of_le₀ h1 (by positivity)
        linarith
    exact mul_nonneg hpos (pow_nonneg hr0 _)
  · have : 2 - 1 / ((n + N : ℕ) : ℝ) ≤ 2 := by
      have : 0 ≤ 1 / ((n + N : ℕ) : ℝ) := by positivity
      linarith
    exact mul_le_mul_of_nonneg_right this (pow_nonneg hr0 _)

/-- Unique root existence on `(0, 1)` from continuity on `Ico 0 1`, strict monotonicity on
`Ico 0 1`, `F 0 < 0`, and `0 < F b` for some `b ∈ (0, 1)`. Also provides `F r ≤ 0` for
`r ∈ Icc 0 r₀`. -/
theorem existsUnique_root_Ioo_of_strictMonoOn {F : ℝ → ℝ} {b : ℝ}
    (hb0 : 0 < b) (hb1 : b < 1)
    (hcont : ContinuousOn F (Set.Ico 0 1))
    (hmono : StrictMonoOn F (Set.Ico 0 1))
    (hF0 : F 0 < 0) (hFb : 0 < F b) :
    (∃! r ∈ Set.Ioo (0 : ℝ) 1, F r = 0) ∧
      ∀ r₀ ∈ Set.Ioo (0 : ℝ) 1, F r₀ = 0 → ∀ r ∈ Set.Icc (0 : ℝ) r₀, F r ≤ 0 := by
  have hsub : Set.Icc (0 : ℝ) b ⊆ Set.Ico 0 1 := fun _ hx ↦ ⟨hx.1, hx.2.trans_lt hb1⟩
  obtain ⟨r₁, hr₁_icc, hFr₁⟩ :=
    intermediate_value_Icc hb0.le (hcont.mono hsub) ⟨hF0.le, hFb.le⟩
  have hr₁_pos : 0 < r₁ := by
    rcases eq_or_lt_of_le hr₁_icc.1 with h0 | hpos
    · rw [← h0] at hFr₁
      exact absurd hFr₁ hF0.ne
    · exact hpos
  have hr₁_ioo : r₁ ∈ Set.Ioo (0 : ℝ) 1 := ⟨hr₁_pos, hr₁_icc.2.trans_lt hb1⟩
  refine ⟨⟨r₁, ⟨hr₁_ioo, hFr₁⟩, fun r₂ ⟨hr₂_ioo, hFr₂⟩ ↦ ?_⟩, ?_⟩
  · rcases lt_trichotomy r₂ r₁ with hlt | rfl | hgt
    · exact absurd (hFr₂.trans hFr₁.symm)
        (hmono ⟨hr₂_ioo.1.le, hr₂_ioo.2⟩ ⟨hr₁_ioo.1.le, hr₁_ioo.2⟩ hlt).ne
    · rfl
    · exact absurd (hFr₁.trans hFr₂.symm)
        (hmono ⟨hr₁_ioo.1.le, hr₁_ioo.2⟩ ⟨hr₂_ioo.1.le, hr₂_ioo.2⟩ hgt).ne
  · intro r₀ hr₀_ioo hFr₀ r hr_icc
    rcases eq_or_lt_of_le hr_icc.2 with rfl | hlt
    · exact hFr₀.le
    · rw [← hFr₀]
      exact (hmono ⟨hr_icc.1, hr_icc.2.trans_lt hr₀_ioo.2⟩
        ⟨hr₀_ioo.1.le, hr₀_ioo.2⟩ hlt).le

end SeriesAndRoots

end Papers.arxiv_2605_22930
