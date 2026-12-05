module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hanchun Wang, Ronojoy Adhikari, Michael E.
   Cates, "Coupling between Phase Separation and Geometry on a Closed Elastic Curve: Free Energy
   Minimization and Dynamics", arXiv:2602.22977 (v2), https://arxiv.org/abs/2602.22977, DOI:
   https://doi.org/10.1063/5.0331589. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_22977.SharpInterface

import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Piecewise Circular-Arc Concatenation, $N = 2$ Non-Genericity, and Equal-Split Closure

This module formalizes the complex-plane circular-arc concatenation model for sharp-interface
minimizers on an inextensible loop, its equivalence with continuous $C^1$ curve reconstruction
(`reconstructedAngle`, `reconstructedTangent`, `reconstructedCurve`), the non-genericity of
$N = 2$ closure across coverage fractions $C \in (0, 1)$, and the regular-$M$-gon equal-split
closure construction for even $N = 2M \ge 4$ from H. Wang, R. Adhikari, and M. E. Cates, *Coupling
between Phase Separation and Geometry on a Closed Elastic Curve: Free Energy Minimization and
Dynamics* (`arXiv:2602.22977v2`), under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2602.22977».arcTurningAngle`, `Papers.«arxiv-2602.22977».cumTurningAngle`,
  `Papers.«arxiv-2602.22977».arcDisplacement`,
  `Papers.«arxiv-2602.22977».IsClosedArcConfiguration`,
  `Papers.«arxiv-2602.22977».piecewiseArcCurvature`,
  `Papers.«arxiv-2602.22977».reconstructedCurve_piecewiseArcCurvature_closed_iff`: discrete arc
  geometry with additive, parity-splitting, and componentwise semantic API, $C^1$ curve
  reconstruction, and exact closure equivalence.
* `Papers.«arxiv-2602.22977».totalArcDisplacement_two_eq_zero_iff_complete`,
  `Papers.«arxiv-2602.22977».finite_twoArcClosed_coverages`,
  `Papers.«arxiv-2602.22977».dense_twoArcNonClosed_coverages`,
  `Papers.«arxiv-2602.22977».not_isClosedArcConfiguration_twoArc_benchmark_43`,
  `Papers.«arxiv-2602.22977».isClosedArcConfiguration_equalSplit`,
  `Papers.«arxiv-2602.22977».equalSplit_piecewiseArcCurvature_closed_c1`,
  `Papers.«arxiv-2602.22977».even_of_alternating_cycle`,
  `Papers.«arxiv-2602.22977».even_of_alternating_curvature`: $N = 2$ non-genericity, $C = 0.43,
  0.5$ benchmarks, equal-split $2M$-arc closure, $N = 4, 6$ cancellations, and evenness of closed
  alternating cycles.

## Source correspondence

* Section III.A–III.C (`sec: analysis`, lines 502–582) and Appendix C (`secapp: sharp`, lines
  1274–1333, 1356–1358): circular-arc model, $C^1$ closure, Proposition C.3 ($N = 2$
  non-genericity), and Proposition C.4 (equal-split closure for even $N = 2M \ge 4$).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2602_22977

open Real MeasureTheory intervalIntegral Complex

/-! ### Section 1: Circular-Arc Concatenation Model in the Complex Plane -/

private theorem filter_val_lt_succ {N k : ℕ} (hk : k < N) :
    Finset.filter (fun j : Fin N ↦ j.1 < k + 1) Finset.univ =
      insert (⟨k, hk⟩ : Fin N) (Finset.filter (fun j : Fin N ↦ j.1 < k) Finset.univ) := by
  ext j
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
  omega

/-- Turning angle $\Delta\theta_i = \kappa_i l_i$ of the $i$-th circular arc. -/
def arcTurningAngle {N : ℕ} (κ l : Fin N → ℝ) (i : Fin N) : ℝ := κ i * l i

/-- Pointwise evaluation of `arcTurningAngle`. -/
theorem arcTurningAngle_apply {N : ℕ} (κ l : Fin N → ℝ) (i : Fin N) :
    arcTurningAngle κ l i = κ i * l i := by rfl

/-- Turning angle of an arc with length $\theta_i / \kappa_i$ equals $\theta_i$ when
$\kappa_i \neq 0$. -/
theorem arcTurningAngle_div_eq {N : ℕ} {κ θ : Fin N → ℝ} (hκ : ∀ i, κ i ≠ 0) (i : Fin N) :
    arcTurningAngle κ (fun j ↦ θ j / κ j) i = θ i := by
  rw [arcTurningAngle_apply, mul_div_cancel₀ _ (hκ i)]

/-- Cumulative turning angle $S_k = \sum_{j < k} \Delta\theta_j$ after the first $k$ arcs. -/
def cumTurningAngle {N : ℕ} (Δθ : Fin N → ℝ) (k : ℕ) : ℝ := ∑ j : Fin N with j.1 < k, Δθ j

/-- At index $0$, the cumulative turning angle vanishes. -/
@[simp, grind =]
theorem cumTurningAngle_zero {N : ℕ} (Δθ : Fin N → ℝ) :
    cumTurningAngle Δθ 0 = 0 := by
  simp [cumTurningAngle]

/-- Inductive step $S_{k+1} = S_k + \Delta\theta_k$ for $k < N$. -/
theorem cumTurningAngle_succ_nat {N : ℕ} (Δθ : Fin N → ℝ) {k : ℕ} (hk : k < N) :
    cumTurningAngle Δθ (k + 1) = cumTurningAngle Δθ k + Δθ ⟨k, hk⟩ := by
  unfold cumTurningAngle
  rw [filter_val_lt_succ hk, Finset.sum_insert (by simp), add_comm]

/-- Inductive step $S_{i+1} = S_i + \Delta\theta_i$ at an arc index $i : \mathrm{Fin}\,N$. -/
@[simp, grind =]
theorem cumTurningAngle_succ {N : ℕ} (Δθ : Fin N → ℝ) (i : Fin N) :
    cumTurningAngle Δθ (i.1 + 1) = cumTurningAngle Δθ i.1 + Δθ i :=
  cumTurningAngle_succ_nat Δθ i.2

/-- Total cumulative turning angle $S_N = \sum_{i=0}^{N-1} \Delta\theta_i$. -/
@[simp, grind =]
theorem cumTurningAngle_last {N : ℕ} (Δθ : Fin N → ℝ) :
    cumTurningAngle Δθ N = ∑ i : Fin N, Δθ i := by
  simp only [cumTurningAngle]
  congr 1
  ext j
  simp

/-- For $N \le k$, advancing $k \mapsto k + 1$ leaves `cumTurningAngle` unchanged. -/
theorem cumTurningAngle_succ_eq_self {N : ℕ} {Δθ : Fin N → ℝ} {k : ℕ} (hk : N ≤ k) :
    cumTurningAngle Δθ (k + 1) = cumTurningAngle Δθ k := by
  unfold cumTurningAngle
  refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext j
  have hj : j.1 < N := j.2
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  omega

/-- Additivity of `cumTurningAngle` with respect to pointwise addition of turning angles. -/
theorem cumTurningAngle_add {N : ℕ} (f g : Fin N → ℝ) (k : ℕ) :
    cumTurningAngle (fun i ↦ f i + g i) k = cumTurningAngle f k + cumTurningAngle g k := by
  unfold cumTurningAngle
  exact Finset.sum_add_distrib

/-- If all turning angles before index $k$ vanish, `cumTurningAngle` vanishes at $k$. -/
theorem cumTurningAngle_eq_zero_of_forall_eq_zero {N : ℕ} {Δθ : Fin N → ℝ} {k : ℕ}
    (h : ∀ j : Fin N, j.1 < k → Δθ j = 0) : cumTurningAngle Δθ k = 0 := by
  unfold cumTurningAngle
  exact Finset.sum_eq_zero fun j hj ↦ h j (Finset.mem_filter.mp hj).2

/-- Complex chord displacement $v_i \in \mathbb{C}$ of the $i$-th circular arc ($0$-indexed). -/
noncomputable def arcDisplacement {N : ℕ} (κ l : Fin N → ℝ) (i : Fin N) : ℂ :=
  let Δθ := arcTurningAngle κ l
  if κ i = 0 then Complex.exp (Complex.I * (cumTurningAngle Δθ i.1 : ℂ)) * (l i : ℂ)
  else (Complex.exp (Complex.I * (cumTurningAngle Δθ (i.1 + 1) : ℂ)) -
      Complex.exp (Complex.I * (cumTurningAngle Δθ i.1 : ℂ))) / (Complex.I * (κ i : ℂ))

/-- Complex chord displacement on a straight segment ($\kappa_i = 0$). -/
theorem arcDisplacement_of_eq_zero {N : ℕ} (κ l : Fin N → ℝ) {i : Fin N} (hκ : κ i = 0) :
    arcDisplacement κ l i =
      Complex.exp (Complex.I * (cumTurningAngle (arcTurningAngle κ l) i.1 : ℂ)) * (l i : ℂ) := by
  unfold arcDisplacement
  simp [hκ]

/-- Complex chord displacement on a curved circular arc ($\kappa_i \neq 0$). -/
theorem arcDisplacement_of_ne_zero {N : ℕ} (κ l : Fin N → ℝ) {i : Fin N} (hκ : κ i ≠ 0) :
    arcDisplacement κ l i =
      (Complex.exp (Complex.I * (cumTurningAngle (arcTurningAngle κ l) (i.1 + 1) : ℂ)) -
        Complex.exp (Complex.I * (cumTurningAngle (arcTurningAngle κ l) i.1 : ℂ))) /
        (Complex.I * (κ i : ℂ)) := by
  unfold arcDisplacement
  simp [hκ]

/-- Arclength integral representation $\int_0^{l_i} e^{i (S_i + \kappa_i s)}\,ds$ of $v_i$. -/
noncomputable def arcDisplacementIntegral {N : ℕ} (κ l : Fin N → ℝ) (i : Fin N) : ℂ :=
  ∫ s in (0 : ℝ)..(l i),
    Complex.exp (Complex.I * ((cumTurningAngle (arcTurningAngle κ l) i.1 + κ i * s : ℝ) : ℂ))

/-- Equivalence between the arclength integral representation `arcDisplacementIntegral` and the
closed-form chord formula `arcDisplacement`. -/
theorem arcDisplacementIntegral_eq_arcDisplacement {N : ℕ} (κ l : Fin N → ℝ) (i : Fin N) :
    arcDisplacementIntegral κ l i = arcDisplacement κ l i := by
  unfold arcDisplacementIntegral arcDisplacement
  dsimp only
  split_ifs with hκ
  · simp [hκ, mul_comm]
  · let S := cumTurningAngle (arcTurningAngle κ l) i.1
    have hc_ne : Complex.I * (κ i : ℂ) ≠ 0 :=
      mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr hκ)
    let F : ℝ → ℂ := fun s ↦
      Complex.exp (Complex.I * ((S + κ i * s : ℝ) : ℂ)) / (Complex.I * (κ i : ℂ))
    have hderiv : ∀ s ∈ Set.uIcc (0 : ℝ) (l i),
        HasDerivAt F (Complex.exp (Complex.I * ((S + κ i * s : ℝ) : ℂ))) s := fun s _ ↦ by
      have h1 : HasDerivAt (fun t : ℝ ↦ (S + κ i * t : ℝ)) (κ i) s := by
        simpa using (hasDerivAt_id s).const_mul (κ i) |>.const_add S
      simpa [F, mul_div_cancel_right₀ _ hc_ne] using
        (h1.ofReal_comp.const_mul Complex.I).cexp.div_const (Complex.I * (κ i : ℂ))
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      (Continuous.intervalIntegrable (by fun_prop) 0 (l i))]
    dsimp [F, S]
    rw [cumTurningAngle_succ, arcTurningAngle_apply, mul_zero, add_zero, sub_div]

/-- Midpoint-angle sine chord formula
$v_i = e^{i(S_i + \Delta\theta_i / 2)}\,(2\sin(\Delta\theta_i / 2)/\kappa_i)$ for
$\kappa_i \neq 0$. -/
theorem arcDisplacement_eq_exp_mul_sin {N : ℕ} (κ l : Fin N → ℝ) (i : Fin N) (hκ : κ i ≠ 0) :
    arcDisplacement κ l i =
      Complex.exp (Complex.I * ((cumTurningAngle (arcTurningAngle κ l) i.1 +
          arcTurningAngle κ l i / 2 : ℝ) : ℂ)) *
        ((2 * Real.sin (arcTurningAngle κ l i / 2) / κ i : ℝ) : ℂ) := by
  rw [arcDisplacement_of_ne_zero κ l hκ, cumTurningAngle_succ]
  set S := cumTurningAngle (arcTurningAngle κ l) i.1
  set d := arcTurningAngle κ l i
  set A : ℂ := ((S + d / 2 : ℝ) : ℂ)
  set B : ℂ := ((d / 2 : ℝ) : ℂ)
  rw [show Complex.I * ((S + d : ℝ) : ℂ) = Complex.I * A + B * Complex.I by
      simp only [A, B]; push_cast; ring,
    show Complex.I * (S : ℂ) = Complex.I * A + (-B) * Complex.I by
      simp only [A, B]; push_cast; ring,
    Complex.exp_add, Complex.exp_add, Complex.exp_mul_I, Complex.exp_mul_I, Complex.cos_neg,
    Complex.sin_neg, (Complex.ofReal_sin (d / 2)).symm, Complex.ofReal_div, Complex.ofReal_mul,
    Complex.ofReal_ofNat]
  field_simp [Complex.I_ne_zero, Complex.ofReal_ne_zero.mpr hκ]
  ring

/-- Total turning angle $\sum_{i=0}^{N-1} \Delta\theta_i$ of an $N$-arc configuration. -/
def totalArcTurning {N : ℕ} (κ l : Fin N → ℝ) : ℝ := ∑ i : Fin N, arcTurningAngle κ l i

/-- Cumulative turning angle after all $N$ arcs equals `totalArcTurning`. -/
theorem cumTurningAngle_arcTurningAngle_last {N : ℕ} (κ l : Fin N → ℝ) :
    cumTurningAngle (arcTurningAngle κ l) N = totalArcTurning κ l := by
  unfold totalArcTurning
  exact cumTurningAngle_last (arcTurningAngle κ l)

/-- Total chord displacement $\sum_{i=0}^{N-1} v_i \in \mathbb{C}$ of an $N$-arc configuration. -/
noncomputable def totalArcDisplacement {N : ℕ} (κ l : Fin N → ℝ) : ℂ :=
  ∑ i : Fin N, arcDisplacement κ l i

/-- Real and imaginary parts of `totalArcDisplacement` equal the sums of the component real and
imaginary parts. -/
theorem totalArcDisplacement_re_im {N : ℕ} (κ l : Fin N → ℝ) :
    (totalArcDisplacement κ l).re = ∑ i : Fin N, (arcDisplacement κ l i).re ∧
      (totalArcDisplacement κ l).im = ∑ i : Fin N, (arcDisplacement κ l i).im := by
  unfold totalArcDisplacement
  exact ⟨Complex.re_sum Finset.univ _, Complex.im_sum Finset.univ _⟩

private theorem sum_range_two_mul {α : Type*} [AddCommMonoid α] (M : ℕ) (f : ℕ → α) :
    ∑ i ∈ Finset.range (2 * M), f i =
      (∑ r ∈ Finset.range M, f (2 * r)) + ∑ r ∈ Finset.range M, f (2 * r + 1) := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [Nat.mul_succ, Finset.sum_range_succ, Finset.sum_range_succ, ih,
      Finset.sum_range_succ, Finset.sum_range_succ]
    abel

/-- Split a finite sum over `Fin (2 * M)` into even- and odd-indexed halves. -/
theorem sum_fin_two_mul {α : Type*} [AddCommMonoid α] (M : ℕ) (f : Fin (2 * M) → α) :
    ∑ i : Fin (2 * M), f i =
      (∑ r : Fin M, f ⟨2 * r.1, by omega⟩) + ∑ r : Fin M, f ⟨2 * r.1 + 1, by omega⟩ := by
  let g : ℕ → α := fun i ↦ if h : i < 2 * M then f ⟨i, h⟩ else 0
  have h1 : ∑ i : Fin (2 * M), f i = ∑ i ∈ Finset.range (2 * M), g i := by
    rw [← Fin.sum_univ_eq_sum_range]
    exact Finset.sum_congr rfl fun i _ ↦ by simp [g, i.2]
  have h2 : (∑ r : Fin M, f ⟨2 * r.1, by omega⟩) = ∑ r ∈ Finset.range M, g (2 * r) := by
    rw [← Fin.sum_univ_eq_sum_range]
    exact Finset.sum_congr rfl fun r _ ↦ by simp [g, show 2 * r.1 < 2 * M by omega]
  have h3 : (∑ r : Fin M, f ⟨2 * r.1 + 1, by omega⟩) = ∑ r ∈ Finset.range M, g (2 * r + 1) := by
    rw [← Fin.sum_univ_eq_sum_range]
    exact Finset.sum_congr rfl fun r _ ↦ by simp [g, show 2 * r.1 + 1 < 2 * M by omega]
  rw [h1, h2, h3, sum_range_two_mul]

/-- Total turning angle of a $2M$-arc configuration split into even- and odd-indexed arcs. -/
theorem totalArcTurning_eq_sum_even_add_odd {M : ℕ} (κ l : Fin (2 * M) → ℝ) :
    totalArcTurning κ l =
      (∑ r : Fin M, arcTurningAngle κ l ⟨2 * r.1, by omega⟩) +
        ∑ r : Fin M, arcTurningAngle κ l ⟨2 * r.1 + 1, by omega⟩ := by
  unfold totalArcTurning
  exact sum_fin_two_mul M (arcTurningAngle κ l)

/-- Total chord displacement of a $2M$-arc configuration split into even- and odd-indexed arcs. -/
theorem totalArcDisplacement_eq_sum_even_add_odd {M : ℕ} (κ l : Fin (2 * M) → ℝ) :
    totalArcDisplacement κ l =
      (∑ r : Fin M, arcDisplacement κ l ⟨2 * r.1, by omega⟩) +
        ∑ r : Fin M, arcDisplacement κ l ⟨2 * r.1 + 1, by omega⟩ := by
  unfold totalArcDisplacement
  exact sum_fin_two_mul M (arcDisplacement κ l)

/-- Closure predicate $\sum_i \Delta\theta_i = 2\pi m$ and $\sum_i v_i = 0$. -/
def IsClosedArcConfiguration {N : ℕ} (m : ℤ) (κ l : Fin N → ℝ) : Prop :=
  totalArcTurning κ l = 2 * Real.pi * (m : ℝ) ∧ totalArcDisplacement κ l = 0

/-- Characterization of `IsClosedArcConfiguration` by total turning angle $2\pi m$ and zero
total chord displacement. -/
theorem isClosedArcConfiguration_iff {N : ℕ} (m : ℤ) (κ l : Fin N → ℝ) :
    IsClosedArcConfiguration m κ l ↔
      totalArcTurning κ l = 2 * Real.pi * (m : ℝ) ∧ totalArcDisplacement κ l = 0 := by rfl

/-- Complex exponential of an integer multiple of $2\pi i$ equals $1$. -/
theorem cexp_I_mul_two_pi_int (m : ℤ) :
    Complex.exp (Complex.I * ((2 * Real.pi * (m : ℝ) : ℝ) : ℂ)) = 1 := by
  rw [show Complex.I * ((2 * Real.pi * (m : ℝ) : ℝ) : ℂ) =
    (m : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) by push_cast; ring,
    Complex.exp_int_mul_two_pi_mul_I]

private theorem cexp_I_mul_eq_one_iff (θ : ℝ) :
    Complex.exp (Complex.I * (θ : ℂ)) = 1 ↔ ∃ k : ℤ, θ = 2 * Real.pi * (k : ℝ) := by
  rw [Complex.exp_eq_one_iff]
  refine ⟨fun ⟨k, hk⟩ ↦ ⟨k, Complex.ofReal_inj.mp (mul_left_cancel₀ Complex.I_ne_zero ?_)⟩,
    fun ⟨k, h⟩ ↦ ⟨k, by subst h; push_cast; ring⟩⟩
  rw [hk]; push_cast; ring

/-! ### Section 2: Equivalence with Continuous $C^1$ Curve Reconstruction -/

/-- Cumulative arclength node $s_k = \sum_{j < k} l_j$ at the start of the $k$-th arc. -/
def cumArcLength {N : ℕ} (l : Fin N → ℝ) (k : ℕ) : ℝ := ∑ j : Fin N with j.1 < k, l j

/-- At index $0$, the cumulative arclength vanishes. -/
@[simp, grind =]
theorem cumArcLength_zero {N : ℕ} (l : Fin N → ℝ) :
    cumArcLength l 0 = 0 := by
  simp [cumArcLength]

/-- Inductive step $s_{k+1} = s_k + l_k$ for $k < N$. -/
theorem cumArcLength_succ_nat {N : ℕ} (l : Fin N → ℝ) {k : ℕ} (hk : k < N) :
    cumArcLength l (k + 1) = cumArcLength l k + l ⟨k, hk⟩ :=
  cumTurningAngle_succ_nat l hk

/-- Inductive step $s_{i+1} = s_i + l_i$ at an arc index $i : \mathrm{Fin}\,N$. -/
@[simp, grind =]
theorem cumArcLength_succ {N : ℕ} (l : Fin N → ℝ) (i : Fin N) :
    cumArcLength l (i.1 + 1) = cumArcLength l i.1 + l i :=
  cumTurningAngle_succ l i

/-- Total cumulative arclength $s_N = \sum_{i=0}^{N-1} l_i$. -/
@[simp, grind =]
theorem cumArcLength_last {N : ℕ} (l : Fin N → ℝ) :
    cumArcLength l N = ∑ i : Fin N, l i :=
  cumTurningAngle_last l

/-- Monotonicity of `cumArcLength` when all segment lengths are nonnegative. -/
theorem cumArcLength_mono {N : ℕ} {l : Fin N → ℝ} (hl : ∀ i : Fin N, 0 ≤ l i)
    {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) : cumArcLength l k₁ ≤ cumArcLength l k₂ :=
  Finset.sum_le_sum_of_subset_of_nonneg
    (fun j hj ↦ by simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢; omega)
    (fun j _ _ ↦ hl j)

/-- Piecewise-constant arclength curvature profile taking value $\kappa_i$ on $(s_i, s_{i+1}]$. -/
noncomputable def piecewiseArcCurvature {N : ℕ} (κ l : Fin N → ℝ) (s : ℝ) : ℝ :=
  ∑ i : Fin N,
    Set.indicator (Set.Ioc (cumArcLength l i.1) (cumArcLength l (i.1 + 1))) (fun _ ↦ κ i) s

/-- Pointwise evaluation of `piecewiseArcCurvature`. -/
theorem piecewiseArcCurvature_apply {N : ℕ} (κ l : Fin N → ℝ) (s : ℝ) :
    piecewiseArcCurvature κ l s = ∑ i : Fin N,
      Set.indicator (Set.Ioc (cumArcLength l i.1) (cumArcLength l (i.1 + 1))) (fun _ ↦ κ i) s :=
  by rfl

/-- On the half-open interval $(s_k, s_{k+1}]$, `piecewiseArcCurvature` evaluates to $\kappa_k$. -/
theorem piecewiseArcCurvature_eq_on_Ioc {N : ℕ} (κ : Fin N → ℝ) {l : Fin N → ℝ}
    (hl : ∀ i : Fin N, 0 ≤ l i) {k : ℕ} (hk : k < N) {s : ℝ}
    (hs : s ∈ Set.Ioc (cumArcLength l k) (cumArcLength l (k + 1))) :
    piecewiseArcCurvature κ l s = κ ⟨k, hk⟩ := by
  rw [piecewiseArcCurvature_apply, Finset.sum_eq_single (⟨k, hk⟩ : Fin N)]
  · exact Set.indicator_of_mem hs _
  · intro j _ hj_ne
    refine Set.indicator_of_notMem (f := fun _ ↦ κ j) fun hmem ↦ ?_
    rcases lt_trichotomy j.1 k with hlt | heq | hgt
    · linarith [cumArcLength_mono hl (show j.1 + 1 ≤ k by omega), hs.1, hmem.2]
    · exact hj_ne (Fin.ext heq)
    · linarith [cumArcLength_mono hl (show k + 1 ≤ j.1 by omega), hs.2, hmem.1]
  · intro hnotmem; exact (hnotmem (Finset.mem_univ _)).elim

/-- Every `piecewiseArcCurvature` profile is interval-integrable on every compact interval. -/
theorem intervalIntegrable_piecewiseArcCurvature {N : ℕ} (κ l : Fin N → ℝ) (a b : ℝ) :
    IntervalIntegrable (piecewiseArcCurvature κ l) volume a b := by
  unfold piecewiseArcCurvature
  rw [show (fun s ↦ ∑ i : Fin N,
      Set.indicator (Set.Ioc (cumArcLength l i.1) (cumArcLength l (i.1 + 1))) (fun _ ↦ κ i) s) =
      ∑ i : Fin N,
        Set.indicator (Set.Ioc (cumArcLength l i.1) (cumArcLength l (i.1 + 1))) (fun _ ↦ κ i) by
    ext s; simp]
  refine IntervalIntegrable.sum Finset.univ fun i _ ↦ intervalIntegrable_iff.mpr ?_
  exact Integrable.indicator (integrableOn_const (hs := measure_Ioc_lt_top.ne)) measurableSet_Ioc

/-- Global $C^1$ smoothness of the reconstructed planar curve for any piecewise-constant
circular-arc curvature profile. -/
@[fun_prop]
theorem contDiff_reconstructedCurve_piecewiseArcCurvature {N : ℕ} (x₀ : ℂ) (θ₀ : ℝ)
    (κ l : Fin N → ℝ) :
    ContDiff ℝ 1 (reconstructedCurve x₀ θ₀ (piecewiseArcCurvature κ l)) :=
  contDiff_reconstructedCurve x₀ θ₀ (intervalIntegrable_piecewiseArcCurvature κ l)

/-- Linear increment of the reconstructed tangent angle along the $k$-th circular arc. -/
theorem reconstructedAngle_piecewiseArcCurvature_add {N : ℕ} (θ₀ : ℝ) (κ : Fin N → ℝ)
    {l : Fin N → ℝ} (hl : ∀ i : Fin N, 0 ≤ l i) {k : ℕ} (hk : k < N) {u : ℝ}
    (hu : u ∈ Set.Icc 0 (l ⟨k, hk⟩)) :
    reconstructedAngle θ₀ (piecewiseArcCurvature κ l) (cumArcLength l k + u) =
      reconstructedAngle θ₀ (piecewiseArcCurvature κ l) (cumArcLength l k) + κ ⟨k, hk⟩ * u := by
  have hle : cumArcLength l k ≤ cumArcLength l k + u := le_add_of_nonneg_right hu.1
  rw [reconstructedAngle_eq_add_integral θ₀ (intervalIntegrable_piecewiseArcCurvature κ l)
      (cumArcLength l k) (cumArcLength l k + u),
    intervalIntegral.integral_of_le hle,
    MeasureTheory.setIntegral_congr_fun measurableSet_Ioc fun t ht ↦
      piecewiseArcCurvature_eq_on_Ioc κ hl hk
        ⟨ht.1, ht.2.trans (by rw [cumArcLength_succ_nat l hk]; linarith [hu.2])⟩,
    ← intervalIntegral.integral_of_le hle, intervalIntegral.integral_const]
  simp only [add_sub_cancel_left, smul_eq_mul]
  ring

/-- Reconstructed tangent angle at the cumulative arclength node $s_k$ equals `cumTurningAngle`
at $k$. -/
theorem reconstructedAngle_piecewiseArcCurvature_cumArcLength {N : ℕ} (κ : Fin N → ℝ)
    {l : Fin N → ℝ} (hl : ∀ i : Fin N, 0 ≤ l i) {k : ℕ} (hk : k ≤ N) :
    reconstructedAngle 0 (piecewiseArcCurvature κ l) (cumArcLength l k) =
      cumTurningAngle (arcTurningAngle κ l) k := by
  induction k with
  | zero => simp only [cumArcLength_zero, reconstructedAngle_zero, cumTurningAngle_zero]
  | succ k ih =>
    have hk_lt : k < N := Nat.lt_of_succ_le hk
    rw [cumArcLength_succ_nat l hk_lt,
      reconstructedAngle_piecewiseArcCurvature_add 0 κ hl hk_lt ⟨hl ⟨k, hk_lt⟩, le_rfl⟩,
      ih hk_lt.le, cumTurningAngle_succ_nat _ hk_lt, arcTurningAngle_apply]

/-- Terminal reconstructed tangent angle at $s_N$ equals `totalArcTurning`. -/
theorem reconstructedAngle_piecewiseArcCurvature_total {N : ℕ} (κ : Fin N → ℝ)
    {l : Fin N → ℝ} (hl : ∀ i : Fin N, 0 ≤ l i) :
    reconstructedAngle 0 (piecewiseArcCurvature κ l) (cumArcLength l N) =
      totalArcTurning κ l := by
  rw [reconstructedAngle_piecewiseArcCurvature_cumArcLength κ hl le_rfl,
    cumTurningAngle_arcTurningAngle_last]

/-- Reconstructed planar position at node $s_k$ equals the initial position plus the partial sum
of chord displacements $v_0 + \dots + v_{k-1}$. -/
theorem reconstructedCurve_piecewiseArcCurvature_cumArcLength {N : ℕ} (x₀ : ℂ) (κ : Fin N → ℝ)
    {l : Fin N → ℝ} (hl : ∀ i : Fin N, 0 ≤ l i) {k : ℕ} (hk : k ≤ N) :
    reconstructedCurve x₀ 0 (piecewiseArcCurvature κ l) (cumArcLength l k) =
      x₀ + ∑ i : Fin N with i.1 < k, arcDisplacement κ l i := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hk_lt : k < N := Nat.lt_of_succ_le hk
    have hseg : ∫ t in (cumArcLength l k)..(cumArcLength l (k + 1)),
        reconstructedTangent 0 (piecewiseArcCurvature κ l) t =
          arcDisplacement κ l ⟨k, hk_lt⟩ := by
      have h0 : cumArcLength l k + 0 = cumArcLength l k := add_zero _
      rw [cumArcLength_succ_nat l hk_lt]
      nth_rw 1 [← h0]
      rw [← intervalIntegral.integral_comp_add_left
          (fun t ↦ reconstructedTangent 0 (piecewiseArcCurvature κ l) t) (cumArcLength l k),
        ← arcDisplacementIntegral_eq_arcDisplacement]
      unfold arcDisplacementIntegral
      refine intervalIntegral.integral_congr fun u hu ↦ ?_
      rw [Set.uIcc_of_le (hl ⟨k, hk_lt⟩)] at hu
      refine reconstructedTangent_eq_cexp_of_angle ?_
      rw [reconstructedAngle_piecewiseArcCurvature_add 0 κ hl hk_lt hu,
        reconstructedAngle_piecewiseArcCurvature_cumArcLength κ hl hk_lt.le]
    rw [reconstructedCurve_eq_add_integral x₀ 0 (intervalIntegrable_piecewiseArcCurvature κ l)
        (cumArcLength l k) (cumArcLength l (k + 1)),
      hseg, ih hk_lt.le, filter_val_lt_succ hk_lt, Finset.sum_insert (by simp)]
    ring

/-- Terminal reconstructed planar position at $s_N$ equals $x_0$ plus `totalArcDisplacement`. -/
theorem reconstructedCurve_piecewiseArcCurvature_total {N : ℕ} (x₀ : ℂ) (κ : Fin N → ℝ)
    {l : Fin N → ℝ} (hl : ∀ i : Fin N, 0 ≤ l i) :
    reconstructedCurve x₀ 0 (piecewiseArcCurvature κ l) (cumArcLength l N) =
      x₀ + totalArcDisplacement κ l := by
  unfold totalArcDisplacement
  rw [reconstructedCurve_piecewiseArcCurvature_cumArcLength x₀ κ hl le_rfl]
  congr 1
  refine Finset.sum_congr ?_ (fun _ _ ↦ rfl)
  ext i
  simp

/-- Exact equivalence between continuous $C^1$ curve closure and `IsClosedArcConfiguration`. -/
theorem reconstructedCurve_piecewiseArcCurvature_closed_iff {N : ℕ} (x₀ : ℂ) (m : ℤ)
    (κ : Fin N → ℝ) {l : Fin N → ℝ} (hl : ∀ i : Fin N, 0 ≤ l i) :
    (reconstructedAngle 0 (piecewiseArcCurvature κ l) (cumArcLength l N) = 2 * Real.pi * (m : ℝ) ∧
      reconstructedCurve x₀ 0 (piecewiseArcCurvature κ l) (cumArcLength l N) = x₀) ↔
      IsClosedArcConfiguration m κ l := by
  rw [reconstructedAngle_piecewiseArcCurvature_total κ hl,
    reconstructedCurve_piecewiseArcCurvature_total x₀ κ hl, isClosedArcConfiguration_iff,
    add_eq_left]

/-- Equality of initial and terminal unit tangents on a closed piecewise circular-arc loop. -/
theorem reconstructedTangent_piecewiseArcCurvature_closed {N : ℕ} {m : ℤ} {κ l : Fin N → ℝ}
    (hl : ∀ i : Fin N, 0 ≤ l i) (hclosed : IsClosedArcConfiguration m κ l) :
    reconstructedTangent 0 (piecewiseArcCurvature κ l) (cumArcLength l N) =
      reconstructedTangent 0 (piecewiseArcCurvature κ l) 0 := by
  have hangle :
      reconstructedAngle 0 (piecewiseArcCurvature κ l) (cumArcLength l N) =
        2 * Real.pi * (m : ℝ) :=
    (reconstructedAngle_piecewiseArcCurvature_total κ hl).trans hclosed.1
  rw [reconstructedTangent_two_pi_int_eq_one hangle, reconstructedTangent_zero]
  simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero]

/-! ### Section 3: Non-Genericity of Two-Arc ($N = 2$) Closure -/

private theorem cumTurningAngle_fin_two_one (Δθ : Fin 2 → ℝ) :
    cumTurningAngle Δθ (1 : Fin 2).1 = Δθ 0 := by
  change cumTurningAngle Δθ ((0 : Fin 2).1 + 1) = _
  rw [cumTurningAngle_succ, show cumTurningAngle Δθ (0 : Fin 2).1 = 0 from cumTurningAngle_zero _,
    zero_add]

/-- Explicit closed form for the total chord displacement of a two-arc configuration with
$\kappa_0, \kappa_1 \neq 0$ and total turning angle $2\pi m$. -/
theorem totalArcDisplacement_two_eq (m : ℤ) (κ l : Fin 2 → ℝ) (hκ0 : κ 0 ≠ 0) (hκ1 : κ 1 ≠ 0)
    (hturn : arcTurningAngle κ l 0 + arcTurningAngle κ l 1 = 2 * Real.pi * (m : ℝ)) :
    totalArcDisplacement κ l = ((1 / (κ 0 : ℂ)) - (1 / (κ 1 : ℂ))) *
      ((Complex.exp (Complex.I * (arcTurningAngle κ l 0 : ℂ)) - 1) / Complex.I) := by
  unfold totalArcDisplacement
  rw [Fin.sum_univ_two, arcDisplacement_of_ne_zero κ l hκ0, arcDisplacement_of_ne_zero κ l hκ1,
    cumTurningAngle_succ, cumTurningAngle_succ]
  rw [show cumTurningAngle (arcTurningAngle κ l) (0 : Fin 2).1 = 0 from cumTurningAngle_zero _,
    cumTurningAngle_fin_two_one, zero_add, hturn, cexp_I_mul_two_pi_int]
  simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero]
  field_simp [Complex.I_ne_zero, Complex.ofReal_ne_zero.mpr hκ0, Complex.ofReal_ne_zero.mpr hκ1]
  ring

/-- Two-arc positional closure criterion for $\kappa_0, \kappa_1 \neq 0$ in terms of
$\kappa_0 = \kappa_1$ or $e^{i\Delta\theta_0} = 1$. -/
theorem totalArcDisplacement_two_eq_zero_iff (m : ℤ) (κ l : Fin 2 → ℝ)
    (hκ0 : κ 0 ≠ 0) (hκ1 : κ 1 ≠ 0)
    (hturn : arcTurningAngle κ l 0 + arcTurningAngle κ l 1 = 2 * Real.pi * (m : ℝ)) :
    totalArcDisplacement κ l = 0 ↔
      κ 0 = κ 1 ∨ Complex.exp (Complex.I * (arcTurningAngle κ l 0 : ℂ)) = 1 := by
  rw [totalArcDisplacement_two_eq m κ l hκ0 hκ1 hturn, mul_eq_zero,
    div_eq_zero_iff, or_iff_left Complex.I_ne_zero, sub_eq_zero, sub_eq_zero]
  refine or_congr ?_ Iff.rfl
  rw [div_eq_div_iff (Complex.ofReal_ne_zero.mpr hκ0) (Complex.ofReal_ne_zero.mpr hκ1),
    one_mul, one_mul, eq_comm, Complex.ofReal_inj]

/-- Integer-winding formulation of two-arc positional closure for $\kappa_0, \kappa_1 \neq 0$. -/
theorem totalArcDisplacement_two_eq_zero_iff_exists_int (m : ℤ) (κ l : Fin 2 → ℝ)
    (hκ0 : κ 0 ≠ 0) (hκ1 : κ 1 ≠ 0)
    (hturn : arcTurningAngle κ l 0 + arcTurningAngle κ l 1 = 2 * Real.pi * (m : ℝ)) :
    totalArcDisplacement κ l = 0 ↔ κ 0 = κ 1 ∨
      ∃ k : ℤ, arcTurningAngle κ l 0 = 2 * Real.pi * (k : ℝ) ∧
        arcTurningAngle κ l 1 = 2 * Real.pi * ((m - k : ℤ) : ℝ) := by
  rw [totalArcDisplacement_two_eq_zero_iff m κ l hκ0 hκ1 hturn, cexp_I_mul_eq_one_iff]
  exact or_congr Iff.rfl
    ⟨fun ⟨k, hk⟩ ↦ ⟨k, hk, by push_cast; linarith⟩, fun ⟨k, hk, _⟩ ↦ ⟨k, hk⟩⟩

/-- Complete characterization of two-arc positional closure for $l_0, l_1 > 0$. -/
theorem totalArcDisplacement_two_eq_zero_iff_complete (m : ℤ) (κ l : Fin 2 → ℝ)
    (hl0 : 0 < l 0) (hl1 : 0 < l 1)
    (hturn : arcTurningAngle κ l 0 + arcTurningAngle κ l 1 = 2 * Real.pi * (m : ℝ)) :
    totalArcDisplacement κ l = 0 ↔ (κ 0 = κ 1 ∧ κ 0 ≠ 0) ∨ (κ 0 ≠ 0 ∧ κ 1 ≠ 0 ∧
      ∃ k : ℤ, arcTurningAngle κ l 0 = 2 * Real.pi * (k : ℝ) ∧
        arcTurningAngle κ l 1 = 2 * Real.pi * ((m - k : ℤ) : ℝ)) := by
  have hS0 : cumTurningAngle (arcTurningAngle κ l) (0 : Fin 2).1 = 0 := cumTurningAngle_zero _
  have hS1 := cumTurningAngle_fin_two_one (arcTurningAngle κ l)
  by_cases hκ0 : κ 0 = 0
  · have hθ0 : arcTurningAngle κ l 0 = 0 := by rw [arcTurningAngle_apply, hκ0, zero_mul]
    simp only [hκ0, ne_eq, not_true_eq_false, and_false, false_and, or_self, iff_false]
    by_cases hκ1 : κ 1 = 0
    · unfold totalArcDisplacement
      rw [Fin.sum_univ_two, arcDisplacement_of_eq_zero κ l hκ0, arcDisplacement_of_eq_zero κ l hκ1]
      simp only [hS0, hS1, hθ0, Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_mul]
      exact_mod_cast (add_pos hl0 hl1).ne'
    · have hθ1 : arcTurningAngle κ l 1 = 2 * Real.pi * (m : ℝ) := by linarith
      unfold totalArcDisplacement
      rw [Fin.sum_univ_two, arcDisplacement_of_eq_zero κ l hκ0, arcDisplacement_of_ne_zero κ l hκ1]
      simp only [cumTurningAngle_succ, hS0, hS1, hθ0, hθ1, zero_add, cexp_I_mul_two_pi_int]
      simp [hl0.ne']
  · by_cases hκ1 : κ 1 = 0
    · have hθ0 : arcTurningAngle κ l 0 = 2 * Real.pi * (m : ℝ) := by
        linarith [show arcTurningAngle κ l 1 = 0 by simp [arcTurningAngle, hκ1]]
      simp only [hκ1, hκ0, ne_eq, not_true_eq_false, false_and, and_false, or_self, iff_false]
      unfold totalArcDisplacement
      rw [Fin.sum_univ_two, arcDisplacement_of_ne_zero κ l hκ0, arcDisplacement_of_eq_zero κ l hκ1]
      simp only [cumTurningAngle_succ, hS0, hS1, hθ0, zero_add, cexp_I_mul_two_pi_int]
      simp [hl1.ne']
    · rw [totalArcDisplacement_two_eq_zero_iff_exists_int m κ l hκ0 hκ1 hturn]; simp [hκ0, hκ1]

/-- Sufficient condition for non-closure of a two-arc configuration with $l_0, l_1 > 0$ and
$\kappa_0 \neq \kappa_1$. -/
theorem totalArcDisplacement_two_ne_zero_of_ne (m : ℤ) (κ l : Fin 2 → ℝ)
    (hl0 : 0 < l 0) (hl1 : 0 < l 1) (hne : κ 0 ≠ κ 1)
    (hturn : arcTurningAngle κ l 0 + arcTurningAngle κ l 1 = 2 * Real.pi * (m : ℝ))
    (hgen : (∀ k : ℤ, arcTurningAngle κ l 0 ≠ 2 * Real.pi * (k : ℝ)) ∨ κ 0 = 0 ∨ κ 1 = 0) :
    totalArcDisplacement κ l ≠ 0 := fun hzero ↦ by
  rcases (totalArcDisplacement_two_eq_zero_iff_complete m κ l hl0 hl1 hturn).mp hzero with
    ⟨heq, _⟩ | ⟨hκ0, hκ1, k, hk, _⟩
  · exact hne heq
  · exact hgen.elim (fun h ↦ h k hk) (Or.elim · hκ0 hκ1)

/-- Optimal two-arc curvature pair $(\kappa_+, \kappa_-)$ at global dense-phase coverage $C$. -/
noncomputable def twoArcOptimalCurvature (L : ℝ) (m : ℤ) (κ₀ C : ℝ) : Fin 2 → ℝ :=
  ![kappaPlus L (2 * Real.pi * (m : ℝ)) κ₀ (C * L),
    kappaMinus L (2 * Real.pi * (m : ℝ)) κ₀ (C * L)]

/-- Component $0$ of `twoArcOptimalCurvature` is the dense-phase optimal curvature $\kappa_+$. -/
@[simp, grind =]
theorem twoArcOptimalCurvature_zero (L : ℝ) (m : ℤ) (κ₀ C : ℝ) :
    twoArcOptimalCurvature L m κ₀ C 0 = kappaPlus L (2 * Real.pi * (m : ℝ)) κ₀ (C * L) := by rfl

/-- Component $1$ of `twoArcOptimalCurvature` is the dilute-phase optimal curvature $\kappa_-$. -/
@[simp, grind =]
theorem twoArcOptimalCurvature_one (L : ℝ) (m : ℤ) (κ₀ C : ℝ) :
    twoArcOptimalCurvature L m κ₀ C 1 = kappaMinus L (2 * Real.pi * (m : ℝ)) κ₀ (C * L) := by rfl

/-- Optimal two-arc phase lengths $(C L, (1 - C) L)$ at coverage fraction $C$. -/
noncomputable def twoArcOptimalLength (L C : ℝ) : Fin 2 → ℝ := ![C * L, (1 - C) * L]

/-- Component $0$ of `twoArcOptimalLength` equals $C L$. -/
@[simp, grind =]
theorem twoArcOptimalLength_zero (L C : ℝ) :
    twoArcOptimalLength L C 0 = C * L := by rfl

/-- Component $1$ of `twoArcOptimalLength` equals $(1 - C) L$. -/
@[simp, grind =]
theorem twoArcOptimalLength_one (L C : ℝ) :
    twoArcOptimalLength L C 1 = (1 - C) * L := by rfl

/-- For $L > 0$ and $\kappa_0 \neq 0$, only finitely many coverages $C \in (0, 1)$ close. -/
theorem finite_twoArcClosed_coverages {L : ℝ} (hL : 0 < L) (m : ℤ) {κ₀ : ℝ} (hκ₀ : κ₀ ≠ 0) :
    {C ∈ Set.Ioo (0 : ℝ) 1 | IsClosedArcConfiguration m
      (twoArcOptimalCurvature L m κ₀ C) (twoArcOptimalLength L C)}.Finite := by
  let R := 2 * Real.pi * |(m : ℝ)| + |κ₀| * L
  let B : ℤ := ⌈R⌉₊
  let a := -κ₀ * L
  let b := 2 * Real.pi * (m : ℝ) + κ₀ * L
  let P : ℤ → Polynomial ℝ := fun k ↦ Polynomial.C a * Polynomial.X ^ 2 +
    Polynomial.C b * Polynomial.X - Polynomial.C (2 * Real.pi * (k : ℝ))
  have hP_ne : ∀ k : ℤ, P k ≠ 0 := fun k hk ↦ by
    have hc2 : (P k).coeff 2 = a := by simp [P]
    rw [hk, Polynomial.coeff_zero] at hc2
    exact mul_ne_zero (neg_ne_zero.mpr hκ₀) hL.ne' hc2.symm
  refine ((Set.finite_Icc (-B) B).biUnion
    (fun k _ ↦ Polynomial.finite_setOfPred_isRoot (hP_ne k))).subset fun C hC ↦ ?_
  rcases hC with ⟨⟨hC0, hC1⟩, hturn, hdisp⟩
  unfold totalArcTurning at hturn
  rw [Fin.sum_univ_two] at hturn
  have hne : twoArcOptimalCurvature L m κ₀ C 0 ≠ twoArcOptimalCurvature L m κ₀ C 1 := by
    rw [twoArcOptimalCurvature_zero, twoArcOptimalCurvature_one]
    exact kappaPlus_ne_kappaMinus_of_ne hκ₀
  rcases (totalArcDisplacement_two_eq_zero_iff_complete m _ _
      (mul_pos hC0 hL) (mul_pos (sub_pos.mpr hC1) hL) hturn).mp hdisp with
    ⟨heq, _⟩ | ⟨_, _, k, hk, _⟩
  · exact (hne heq).elim
  · have hθ0 : arcTurningAngle (twoArcOptimalCurvature L m κ₀ C) (twoArcOptimalLength L C) 0 =
        2 * Real.pi * (m : ℝ) * C + κ₀ * L * (C * (1 - C)) := by
      rw [arcTurningAngle_apply, twoArcOptimalCurvature_zero, twoArcOptimalLength_zero]
      exact kappaPlus_mul_cov hL.ne' m κ₀ C
    rw [hθ0] at hk
    have h2pi_pos : 0 < 2 * Real.pi := by positivity
    have htri : |2 * Real.pi * (k : ℝ)| ≤ R := by
      dsimp [R]
      rw [← hk]
      have h1 := abs_add_le (2 * Real.pi * (m : ℝ) * C) (κ₀ * L * (C * (1 - C)))
      rw [abs_mul, abs_mul, abs_of_pos h2pi_pos, abs_of_pos hC0, abs_mul, abs_mul,
        abs_of_pos hL, abs_of_pos (mul_pos hC0 (sub_pos.mpr hC1))] at h1
      have h2 : 2 * Real.pi * |(m : ℝ)| * C ≤ 2 * Real.pi * |(m : ℝ)| * 1 := by gcongr
      have h3 : |κ₀| * L * (C * (1 - C)) ≤ |κ₀| * L * 1 := by gcongr; nlinarith
      linarith
    rw [abs_mul, abs_of_pos h2pi_pos] at htri
    have hk_le : |(k : ℝ)| ≤ R :=
      (le_mul_of_one_le_left (abs_nonneg _) (by linarith [Real.two_le_pi])).trans htri
    have hcast : ((|k| : ℤ) : ℝ) ≤ (B : ℝ) := by
      rw [Int.cast_abs]; exact hk_le.trans ((Nat.le_ceil R).trans_eq (Int.cast_natCast _).symm)
    refine Set.mem_biUnion (abs_le.mp (Int.cast_le.mp hcast)) ?_
    change (P k).IsRoot C
    simp only [Polynomial.IsRoot.def, P, Polynomial.eval_sub, Polynomial.eval_add,
      Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C]
    dsimp [a, b]
    linarith

/-- Openness of the set of non-closed two-arc coverages in $(0, 1)$ for $L > 0$ and
$\kappa_0 \neq 0$. -/
theorem isOpen_twoArcNonClosed_coverages {L : ℝ} (hL : 0 < L) (m : ℤ) {κ₀ : ℝ} (hκ₀ : κ₀ ≠ 0) :
    IsOpen {C ∈ Set.Ioo (0 : ℝ) 1 | ¬ IsClosedArcConfiguration m
      (twoArcOptimalCurvature L m κ₀ C) (twoArcOptimalLength L C)} := by
  rw [show {C ∈ Set.Ioo (0 : ℝ) 1 | ¬ IsClosedArcConfiguration m (twoArcOptimalCurvature L m κ₀ C)
        (twoArcOptimalLength L C)} = Set.Ioo (0 : ℝ) 1 \ {C ∈ Set.Ioo (0 : ℝ) 1 |
        IsClosedArcConfiguration m (twoArcOptimalCurvature L m κ₀ C) (twoArcOptimalLength L C)} by
    ext C; simp only [Set.mem_sep_iff, Set.mem_sdiff, not_and]; tauto]
  exact isOpen_Ioo.sdiff (finite_twoArcClosed_coverages hL m hκ₀).isClosed

/-- Non-genericity of $N = 2$ closure: non-closed coverages are dense in $(0, 1)$. -/
theorem dense_twoArcNonClosed_coverages {L : ℝ} (hL : 0 < L) (m : ℤ) {κ₀ : ℝ} (hκ₀ : κ₀ ≠ 0) :
    Dense {C : Set.Ioo (0 : ℝ) 1 | ¬ IsClosedArcConfiguration m
      (twoArcOptimalCurvature L m κ₀ C.1) (twoArcOptimalLength L C.1)} := by
  have hfin := finite_twoArcClosed_coverages hL m hκ₀
  intro x
  rw [closure_subtype, show Subtype.val '' {C : Set.Ioo (0 : ℝ) 1 |
      ¬ IsClosedArcConfiguration m (twoArcOptimalCurvature L m κ₀ C.1)
        (twoArcOptimalLength L C.1)} =
      {C ∈ Set.Ioo (0 : ℝ) 1 | ¬ IsClosedArcConfiguration m (twoArcOptimalCurvature L m κ₀ C)
        (twoArcOptimalLength L C)} by
    ext y; exact ⟨fun ⟨⟨y, hy⟩, hnc, h⟩ ↦ h ▸ ⟨hy, hnc⟩, fun ⟨hy, hnc⟩ ↦ ⟨⟨y, hy⟩, hnc, rfl⟩⟩,
    Metric.mem_closure_iff]
  intro ε hε
  rcases ((Set.Ioo_infinite (lt_min x.2.2 (by linarith : x.1 < x.1 + ε))).sdiff hfin).nonempty
    with ⟨y, ⟨hy1, hy2⟩, hy_notS⟩
  have hy_Ioo : y ∈ Set.Ioo (0 : ℝ) 1 := ⟨x.2.1.trans hy1, hy2.trans_le (min_le_left _ _)⟩
  refine ⟨y, ⟨hy_Ioo, fun hc ↦ hy_notS ⟨hy_Ioo, hc⟩⟩, ?_⟩
  rw [Real.dist_eq, abs_sub_comm, abs_of_pos (sub_pos.mpr hy1)]
  linarith [min_le_right 1 (x.1 + ε)]

private theorem not_isClosed_twoArc_of_lt_one_two {C : ℝ} (hC0 : 0 < C) (hC1 : C < 1)
    (hlo : 1 < C + 3 * C * (1 - C)) (hhi : C + 3 * C * (1 - C) < 2) :
    ¬ IsClosedArcConfiguration 1 (twoArcOptimalCurvature (2 * Real.pi) 1 3 C)
      (twoArcOptimalLength (2 * Real.pi) C) := by
  intro ⟨hturn, hdisp⟩
  unfold totalArcTurning at hturn
  rw [Fin.sum_univ_two] at hturn
  have h2pi_pos : 0 < 2 * Real.pi := by positivity
  refine totalArcDisplacement_two_ne_zero_of_ne 1 _ _
    (mul_pos hC0 h2pi_pos) (mul_pos (sub_pos.mpr hC1) h2pi_pos)
    (by rw [twoArcOptimalCurvature_zero, twoArcOptimalCurvature_one]
        exact kappaPlus_ne_kappaMinus_of_ne (by norm_num))
    hturn (Or.inl fun k hk ↦ ?_) hdisp
  have hθ0 : arcTurningAngle (twoArcOptimalCurvature (2 * Real.pi) 1 3 C)
      (twoArcOptimalLength (2 * Real.pi) C) 0 = 2 * Real.pi * (C + 3 * C * (1 - C)) := by
    rw [arcTurningAngle_apply, twoArcOptimalCurvature_zero, twoArcOptimalLength_zero,
      kappaPlus_mul_cov h2pi_pos.ne' 1 3 C]
    simp only [Int.cast_one]
    ring
  have hk_eq := mul_left_cancel₀ h2pi_pos.ne' (hθ0.symm.trans hk)
  have hk1 : (1 : ℤ) < k := by exact_mod_cast (show (1 : ℝ) < (k : ℝ) by linarith)
  have hk2 : k < (2 : ℤ) := by exact_mod_cast (show (k : ℝ) < (2 : ℝ) by linarith)
  omega

/-- Explicit failure of $N = 2$ closure at $L = 2\pi, m = 1, \kappa_0 = 3, C = 43 / 100$. -/
theorem not_isClosedArcConfiguration_twoArc_benchmark_43 :
    ¬ IsClosedArcConfiguration 1 (twoArcOptimalCurvature (2 * Real.pi) 1 3 (43 / 100))
      (twoArcOptimalLength (2 * Real.pi) (43 / 100)) :=
  not_isClosed_twoArc_of_lt_one_two (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- Explicit failure of $N = 2$ closure at $L = 2\pi, m = 1, \kappa_0 = 3, C = 1 / 2$. -/
theorem not_isClosedArcConfiguration_twoArc_benchmark_half :
    ¬ IsClosedArcConfiguration 1 (twoArcOptimalCurvature (2 * Real.pi) 1 3 (1 / 2))
      (twoArcOptimalLength (2 * Real.pi) (1 / 2)) :=
  not_isClosed_twoArc_of_lt_one_two (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-! ### Section 4: Equal-Split Closure Construction for Even $N = 2M \ge 4$ -/

/-- Alternating two-phase curvature $\kappa_i = \kappa_+$ (even $i$) and $\kappa_-$ (odd $i$). -/
def altCurvature (κPlus κMinus : ℝ) (M : ℕ) (i : Fin (2 * M)) : ℝ :=
  if Even i.1 then κPlus else κMinus

/-- Even-indexed arcs carry curvature $\kappa_+$ under `altCurvature`. -/
@[simp, grind =]
theorem altCurvature_even (κPlus κMinus : ℝ) (M : ℕ) {r : ℕ}
    (hr : 2 * r < 2 * M) : altCurvature κPlus κMinus M ⟨2 * r, hr⟩ = κPlus := by
  simp [altCurvature]

/-- Odd-indexed arcs carry curvature $\kappa_-$ under `altCurvature`. -/
@[simp, grind =]
theorem altCurvature_odd (κPlus κMinus : ℝ) (M : ℕ) {r : ℕ}
    (hr : 2 * r + 1 < 2 * M) : altCurvature κPlus κMinus M ⟨2 * r + 1, hr⟩ = κMinus := by
  simp [altCurvature]

/-- Every segment curvature of `altCurvature` is nonzero when $\kappa_+ \neq 0$ and
$\kappa_- \neq 0$. -/
theorem altCurvature_ne_zero {κPlus κMinus : ℝ} (hκP : κPlus ≠ 0) (hκM : κMinus ≠ 0)
    (M : ℕ) (i : Fin (2 * M)) : altCurvature κPlus κMinus M i ≠ 0 := by
  simp only [altCurvature]
  split_ifs <;> assumption

/-- Equal-split arc lengths $L_+ / M$ (even $i$) and $L_- / M$ (odd $i$). -/
noncomputable def equalSplitLength (LPlus LMinus : ℝ) (M : ℕ) (i : Fin (2 * M)) : ℝ :=
  if Even i.1 then LPlus / (M : ℝ) else LMinus / (M : ℝ)

/-- Even-indexed arcs have length $L_+ / M$ under `equalSplitLength`. -/
@[simp, grind =]
theorem equalSplitLength_even (LPlus LMinus : ℝ) (M : ℕ) {r : ℕ}
    (hr : 2 * r < 2 * M) : equalSplitLength LPlus LMinus M ⟨2 * r, hr⟩ = LPlus / (M : ℝ) := by
  simp [equalSplitLength]

/-- Odd-indexed arcs have length $L_- / M$ under `equalSplitLength`. -/
@[simp, grind =]
theorem equalSplitLength_odd (LPlus LMinus : ℝ) (M : ℕ) {r : ℕ}
    (hr : 2 * r + 1 < 2 * M) :
    equalSplitLength LPlus LMinus M ⟨2 * r + 1, hr⟩ = LMinus / (M : ℝ) := by
  simp [equalSplitLength]

/-- Total arclength of the equal-split $2M$-arc partition equals $L_+ + L_-$ for $M > 0$. -/
theorem sum_equalSplitLength_eq (LPlus LMinus : ℝ) {M : ℕ} (hM : 0 < M) :
    ∑ i : Fin (2 * M), equalSplitLength LPlus LMinus M i = LPlus + LMinus := by
  rw [sum_fin_two_mul]
  simp only [equalSplitLength_even, equalSplitLength_odd, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  field_simp [Nat.cast_ne_zero.mpr hM.ne']

/-- Cumulative turning angle after $2r$ equal-split arcs equals $r(\kappa_+ L_+ / M +
\kappa_- L_- / M)$. -/
theorem cumTurningAngle_equalSplit_even (κPlus κMinus LPlus LMinus : ℝ) (M : ℕ)
    {r : ℕ} (hr : r ≤ M) :
    cumTurningAngle (arcTurningAngle (altCurvature κPlus κMinus M)
        (equalSplitLength LPlus LMinus M)) (2 * r) =
      (r : ℝ) * (κPlus * (LPlus / (M : ℝ)) + κMinus * (LMinus / (M : ℝ))) := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [show 2 * (r + 1) = (2 * r + 1) + 1 by omega,
      cumTurningAngle_succ_nat _ (by omega : 2 * r + 1 < 2 * M),
      cumTurningAngle_succ_nat _ (by omega : 2 * r < 2 * M), ih (Nat.le_of_succ_le hr)]
    simp only [arcTurningAngle_apply, altCurvature_even, equalSplitLength_even,
      altCurvature_odd, equalSplitLength_odd, Nat.cast_add, Nat.cast_one]
    ring

/-- Cumulative turning angle after $2r + 1$ equal-split arcs. -/
theorem cumTurningAngle_equalSplit_odd (κPlus κMinus LPlus LMinus : ℝ) (M : ℕ)
    {r : ℕ} (hr : r < M) :
    cumTurningAngle (arcTurningAngle (altCurvature κPlus κMinus M)
        (equalSplitLength LPlus LMinus M)) (2 * r + 1) =
      (r : ℝ) * (κPlus * (LPlus / (M : ℝ)) + κMinus * (LMinus / (M : ℝ))) +
        κPlus * (LPlus / (M : ℝ)) := by
  rw [cumTurningAngle_succ_nat _ (show 2 * r < 2 * M by omega),
    cumTurningAngle_equalSplit_even _ _ _ _ _ hr.le]
  simp [arcTurningAngle_apply]

/-- Total turning angle of the equal-split $2M$-arc configuration equals $\kappa_+ L_+ +
\kappa_- L_-$ for $M > 0$. -/
theorem totalArcTurning_equalSplit_eq (κPlus κMinus LPlus LMinus : ℝ) {M : ℕ} (hM : 0 < M) :
    totalArcTurning (altCurvature κPlus κMinus M) (equalSplitLength LPlus LMinus M) =
      κPlus * LPlus + κMinus * LMinus := by
  rw [← cumTurningAngle_arcTurningAngle_last,
    cumTurningAngle_equalSplit_even _ _ _ _ _ le_rfl]
  field_simp [Nat.cast_ne_zero.mpr hM.ne']

private theorem stepAngle_equalSplit_aux {κPlus κMinus LPlus LMinus : ℝ} (M : ℕ) (m : ℤ)
    (hturn : κPlus * LPlus + κMinus * LMinus = 2 * Real.pi * (m : ℝ)) :
    κPlus * (LPlus / (M : ℝ)) + κMinus * (LMinus / (M : ℝ)) =
      2 * Real.pi * (m : ℝ) / (M : ℝ) := by
  rw [show κPlus * (LPlus / (M : ℝ)) + κMinus * (LMinus / (M : ℝ)) =
      (κPlus * LPlus + κMinus * LMinus) / (M : ℝ) by ring, hturn]

/-- Per-pair turning step $\Delta\theta_0 + \Delta\theta_1 = 2\pi m / M$ in the equal-split
construction. -/
theorem stepAngle_equalSplit {κPlus κMinus LPlus LMinus : ℝ} {M : ℕ} (m : ℤ) (hM : 0 < M)
    (hturn : totalArcTurning (altCurvature κPlus κMinus M) (equalSplitLength LPlus LMinus M) =
      2 * Real.pi * (m : ℝ)) :
    arcTurningAngle (altCurvature κPlus κMinus M)
        (equalSplitLength LPlus LMinus M) ⟨0, by omega⟩ +
      arcTurningAngle (altCurvature κPlus κMinus M)
        (equalSplitLength LPlus LMinus M) ⟨1, by omega⟩ = 2 * Real.pi * (m : ℝ) / (M : ℝ) := by
  rw [totalArcTurning_equalSplit_eq κPlus κMinus LPlus LMinus hM] at hturn
  rw [arcTurningAngle_apply, arcTurningAngle_apply]
  unfold altCurvature equalSplitLength
  simp [stepAngle_equalSplit_aux M m hturn]

private theorem arcDisplacement_rotate {N : ℕ} (κ l : Fin N → ℝ) (i j : Fin N) (θ : ℝ)
    (hκ : κ i = κ j) (hl : l i = l j)
    (hS : cumTurningAngle (arcTurningAngle κ l) i.1 =
      θ + cumTurningAngle (arcTurningAngle κ l) j.1) :
    arcDisplacement κ l i = Complex.exp (Complex.I * (θ : ℂ)) * arcDisplacement κ l j := by
  have hS1 : cumTurningAngle (arcTurningAngle κ l) (i.1 + 1) =
      θ + cumTurningAngle (arcTurningAngle κ l) (j.1 + 1) := by
    rw [cumTurningAngle_succ, cumTurningAngle_succ, hS, arcTurningAngle_apply,
      arcTurningAngle_apply, hκ, hl, add_assoc]
  have hexp : ∀ a : ℝ, Complex.exp (Complex.I * ((θ + a : ℝ) : ℂ)) =
      Complex.exp (Complex.I * (θ : ℂ)) * Complex.exp (Complex.I * (a : ℂ)) := fun a ↦ by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  unfold arcDisplacement
  dsimp only
  rw [hκ, hl, hS, hS1, hexp, hexp]
  split_ifs <;> ring

/-- Rotational $M$-fold symmetry of even-indexed chord displacements in the equal-split
construction. -/
theorem arcDisplacement_equalSplit_even {κPlus κMinus LPlus LMinus : ℝ} {M : ℕ} (m : ℤ)
    (hM : 0 < M) (hturn : κPlus * LPlus + κMinus * LMinus = 2 * Real.pi * (m : ℝ)) (r : Fin M) :
    arcDisplacement (altCurvature κPlus κMinus M) (equalSplitLength LPlus LMinus M)
        ⟨2 * r.1, by omega⟩ =
      Complex.exp (Complex.I * ((2 * Real.pi * (m : ℝ) * (r.1 : ℝ) / (M : ℝ) : ℝ) : ℂ)) *
        arcDisplacement (altCurvature κPlus κMinus M) (equalSplitLength LPlus LMinus M)
          ⟨0, by omega⟩ := by
  refine arcDisplacement_rotate _ _ _ _ _
    ((altCurvature_even _ _ _ _).trans (altCurvature_even _ _ _ (r := 0) (by omega)).symm)
    ((equalSplitLength_even _ _ _ _).trans (equalSplitLength_even _ _ _ (r := 0) (by omega)).symm)
    ?_
  change cumTurningAngle _ (2 * r.1) = _ + cumTurningAngle _ 0
  rw [cumTurningAngle_equalSplit_even _ _ _ _ _ r.2.le, cumTurningAngle_zero,
    stepAngle_equalSplit_aux M m hturn]
  ring

/-- Rotational $M$-fold symmetry of odd-indexed chord displacements in the equal-split
construction. -/
theorem arcDisplacement_equalSplit_odd {κPlus κMinus LPlus LMinus : ℝ} {M : ℕ} (m : ℤ)
    (hM : 0 < M) (hturn : κPlus * LPlus + κMinus * LMinus = 2 * Real.pi * (m : ℝ)) (r : Fin M) :
    arcDisplacement (altCurvature κPlus κMinus M) (equalSplitLength LPlus LMinus M)
        ⟨2 * r.1 + 1, by omega⟩ =
      Complex.exp (Complex.I * ((2 * Real.pi * (m : ℝ) * (r.1 : ℝ) / (M : ℝ) : ℝ) : ℂ)) *
        arcDisplacement (altCurvature κPlus κMinus M) (equalSplitLength LPlus LMinus M)
          ⟨1, by omega⟩ := by
  refine arcDisplacement_rotate _ _ _ _ _
    ((altCurvature_odd _ _ _ _).trans (altCurvature_odd _ _ _ (r := 0) (by omega)).symm)
    ((equalSplitLength_odd _ _ _ _).trans
      (equalSplitLength_odd _ _ _ (r := 0) (by omega)).symm) ?_
  change cumTurningAngle _ (2 * r.1 + 1) = _ + cumTurningAngle _ (2 * 0 + 1)
  rw [cumTurningAngle_equalSplit_odd _ _ _ _ _ r.2, cumTurningAngle_equalSplit_odd _ _ _ _ _ hM,
    stepAngle_equalSplit_aux M m hturn]
  push_cast
  ring

private theorem sum_roots_of_unity_eq_zero {M : ℕ} {m : ℤ}
    (hM : 0 < M) (hndvd : ¬ ((M : ℤ) ∣ m)) :
    ∑ r : Fin M,
      Complex.exp (Complex.I * ((2 * Real.pi * (m : ℝ) * (r.1 : ℝ) / (M : ℝ) : ℝ) : ℂ)) = 0 := by
  let ζ : ℂ := Complex.exp (Complex.I * ((2 * Real.pi * (m : ℝ) / (M : ℝ) : ℝ) : ℂ))
  have hpow : ∀ n : ℕ,
      Complex.exp (Complex.I * ((2 * Real.pi * (m : ℝ) * (n : ℝ) / (M : ℝ) : ℝ) : ℂ)) =
        ζ ^ n := fun n ↦ by dsimp [ζ]; rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
  rw [show (∑ r : Fin M,
      Complex.exp (Complex.I * ((2 * Real.pi * (m : ℝ) * (r.1 : ℝ) / (M : ℝ) : ℝ) : ℂ))) =
      ∑ n ∈ Finset.range M, ζ ^ n by
    rw [← Fin.sum_univ_eq_sum_range]; exact Finset.sum_congr rfl (fun r _ ↦ hpow r.1)]
  have hM_ne : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
  have hζM : ζ ^ M = 1 := by
    rw [← hpow M, show 2 * Real.pi * (m : ℝ) * (M : ℝ) / (M : ℝ) = 2 * Real.pi * (m : ℝ) by
      field_simp [hM_ne], cexp_I_mul_two_pi_int]
  have hζ_ne : ζ - 1 ≠ 0 := fun hsub ↦ by
    rcases (cexp_I_mul_eq_one_iff _).mp (sub_eq_zero.mp hsub) with ⟨k, hk⟩
    have hm_eq : (m : ℝ) = ((M : ℤ) * k : ℤ) := by
      push_cast
      refine mul_left_cancel₀ (mul_ne_zero two_ne_zero Real.pi_ne_zero) ?_
      calc 2 * Real.pi * (m : ℝ) = (2 * Real.pi * (m : ℝ) / (M : ℝ)) * (M : ℝ) := by
            field_simp [hM_ne]
        _ = 2 * Real.pi * ((M : ℝ) * (k : ℝ)) := by rw [hk]; ring
    exact hndvd ⟨k, Int.cast_inj.mp hm_eq⟩
  exact mul_right_cancel₀ hζ_ne (by rw [geom_sum_mul, hζM, sub_self, zero_mul])

/-- Vanishing of the sum of even-indexed equal-split chord displacements when $M \nmid m$. -/
theorem sum_even_arcDisplacement_equalSplit_eq_zero {κPlus κMinus LPlus LMinus : ℝ} {M : ℕ}
    (m : ℤ) (hM : 0 < M) (hndvd : ¬ ((M : ℤ) ∣ m))
    (hturn : κPlus * LPlus + κMinus * LMinus = 2 * Real.pi * (m : ℝ)) :
    ∑ r : Fin M, arcDisplacement (altCurvature κPlus κMinus M) (equalSplitLength LPlus LMinus M)
      ⟨2 * r.1, by omega⟩ = 0 := by
  rw [Finset.sum_congr rfl (fun r _ ↦ arcDisplacement_equalSplit_even m hM hturn r),
    ← Finset.sum_mul, sum_roots_of_unity_eq_zero hM hndvd, zero_mul]

/-- Vanishing of the sum of odd-indexed equal-split chord displacements when $M \nmid m$. -/
theorem sum_odd_arcDisplacement_equalSplit_eq_zero {κPlus κMinus LPlus LMinus : ℝ} {M : ℕ}
    (m : ℤ) (hM : 0 < M) (hndvd : ¬ ((M : ℤ) ∣ m))
    (hturn : κPlus * LPlus + κMinus * LMinus = 2 * Real.pi * (m : ℝ)) :
    ∑ r : Fin M, arcDisplacement (altCurvature κPlus κMinus M) (equalSplitLength LPlus LMinus M)
      ⟨2 * r.1 + 1, by omega⟩ = 0 := by
  rw [Finset.sum_congr rfl (fun r _ ↦ arcDisplacement_equalSplit_odd m hM hturn r),
    ← Finset.sum_mul, sum_roots_of_unity_eq_zero hM hndvd, zero_mul]

/-- Vanishing of total chord displacement for the equal-split $2M$-arc construction when
$M \nmid m$. -/
theorem totalArcDisplacement_equalSplit_eq_zero {κPlus κMinus LPlus LMinus : ℝ} {M : ℕ}
    (m : ℤ) (hM : 0 < M) (hndvd : ¬ ((M : ℤ) ∣ m))
    (hturn : κPlus * LPlus + κMinus * LMinus = 2 * Real.pi * (m : ℝ)) :
    totalArcDisplacement (altCurvature κPlus κMinus M) (equalSplitLength LPlus LMinus M) = 0 := by
  rw [totalArcDisplacement_eq_sum_even_add_odd,
    sum_even_arcDisplacement_equalSplit_eq_zero m hM hndvd hturn,
    sum_odd_arcDisplacement_equalSplit_eq_zero m hM hndvd hturn, add_zero]

/-- Equal-split $2M$-arc closure under $\kappa_+ L_+ + \kappa_- L_- = 2\pi m$ and $M \nmid m$. -/
theorem isClosedArcConfiguration_equalSplit {κPlus κMinus LPlus LMinus : ℝ} {M : ℕ}
    (m : ℤ) (hM : 0 < M) (hndvd : ¬ ((M : ℤ) ∣ m))
    (hturn : κPlus * LPlus + κMinus * LMinus = 2 * Real.pi * (m : ℝ)) :
    IsClosedArcConfiguration m (altCurvature κPlus κMinus M) (equalSplitLength LPlus LMinus M) :=
  ⟨(totalArcTurning_equalSplit_eq κPlus κMinus LPlus LMinus hM).trans hturn,
    totalArcDisplacement_equalSplit_eq_zero m hM hndvd hturn⟩

/-- Unit-winding ($m = 1$) equal-split $2M$-arc closure for every $M \ge 2$. -/
theorem isClosedArcConfiguration_equalSplit_of_two_le {κPlus κMinus LPlus LMinus : ℝ} {M : ℕ}
    (hM : 2 ≤ M) (hturn : κPlus * LPlus + κMinus * LMinus = 2 * Real.pi) :
    IsClosedArcConfiguration 1 (altCurvature κPlus κMinus M) (equalSplitLength LPlus LMinus M) :=
  isClosedArcConfiguration_equalSplit 1 (by omega)
    (fun hdvd ↦ by have hle := Int.le_of_dvd zero_lt_one hdvd; omega) (by simpa using hturn)

/-- End-to-end $C^1$ closed-loop theorem for the equal-split $2M$-arc construction ($M \ge 2$). -/
theorem equalSplit_piecewiseArcCurvature_closed_c1 (x₀ : ℂ) {κPlus κMinus LPlus LMinus : ℝ}
    {M : ℕ} (hLP : 0 ≤ LPlus) (hLM : 0 ≤ LMinus) (hM : 2 ≤ M)
    (hturn : κPlus * LPlus + κMinus * LMinus = 2 * Real.pi) :
    let κ := piecewiseArcCurvature (altCurvature κPlus κMinus M) (equalSplitLength LPlus LMinus M)
    ContDiff ℝ 1 (reconstructedCurve x₀ 0 κ) ∧
      reconstructedAngle 0 κ (LPlus + LMinus) = 2 * Real.pi ∧
      reconstructedCurve x₀ 0 κ (LPlus + LMinus) = x₀ ∧
      reconstructedTangent 0 κ (LPlus + LMinus) = reconstructedTangent 0 κ 0 := by
  intro κ
  have hl : ∀ i : Fin (2 * M), 0 ≤ equalSplitLength LPlus LMinus M i := fun i ↦ by
    unfold equalSplitLength
    split_ifs <;> exact div_nonneg (by assumption) (Nat.cast_nonneg M)
  have hlen : cumArcLength (equalSplitLength LPlus LMinus M) (2 * M) = LPlus + LMinus := by
    rw [cumArcLength_last, sum_equalSplitLength_eq LPlus LMinus (by omega)]
  have hclosed := isClosedArcConfiguration_equalSplit_of_two_le hM hturn
  have hiff := (reconstructedCurve_piecewiseArcCurvature_closed_iff x₀ 1
    (altCurvature κPlus κMinus M) hl).mpr hclosed
  have htan := reconstructedTangent_piecewiseArcCurvature_closed hl hclosed
  rw [hlen, Int.cast_one, mul_one] at hiff
  rw [hlen] at htan
  exact ⟨contDiff_reconstructedCurve_piecewiseArcCurvature x₀ 0 _ _, hiff.1, hiff.2, htan⟩

/-- Pair cancellation $v_0 + v_2 = 0$ for the $N = 4$ ($M = 2$) equal-split configuration. -/
theorem arcDisplacement_four_pair_even_cancel {κPlus κMinus LPlus LMinus : ℝ}
    (hturn : κPlus * LPlus + κMinus * LMinus = 2 * Real.pi) :
    let v := arcDisplacement (altCurvature κPlus κMinus 2) (equalSplitLength LPlus LMinus 2)
    v ⟨0, by decide⟩ + v ⟨2, by decide⟩ = 0 := by
  simpa [Fin.sum_univ_two] using sum_even_arcDisplacement_equalSplit_eq_zero (M := 2) 1
    (by decide) (by decide) (by simpa using hturn)

/-- Pair cancellation $v_1 + v_3 = 0$ for the $N = 4$ ($M = 2$) equal-split configuration. -/
theorem arcDisplacement_four_pair_odd_cancel {κPlus κMinus LPlus LMinus : ℝ}
    (hturn : κPlus * LPlus + κMinus * LMinus = 2 * Real.pi) :
    let v := arcDisplacement (altCurvature κPlus κMinus 2) (equalSplitLength LPlus LMinus 2)
    v ⟨1, by decide⟩ + v ⟨3, by decide⟩ = 0 := by
  simpa [Fin.sum_univ_two] using sum_odd_arcDisplacement_equalSplit_eq_zero (M := 2) 1
    (by decide) (by decide) (by simpa using hturn)

/-- Triad cancellation $v_0 + v_2 + v_4 = 0$ for the $N = 6$ ($M = 3$) equal-split
configuration. -/
theorem arcDisplacement_six_triad_even_cancel {κPlus κMinus LPlus LMinus : ℝ}
    (hturn : κPlus * LPlus + κMinus * LMinus = 2 * Real.pi) :
    let v := arcDisplacement (altCurvature κPlus κMinus 3) (equalSplitLength LPlus LMinus 3)
    v ⟨0, by decide⟩ + v ⟨2, by decide⟩ + v ⟨4, by decide⟩ = 0 := by
  simpa [Fin.sum_univ_three] using sum_even_arcDisplacement_equalSplit_eq_zero (M := 3) 1
    (by decide) (by decide) (by simpa using hturn)

/-- Triad cancellation $v_1 + v_3 + v_5 = 0$ for the $N = 6$ ($M = 3$) equal-split
configuration. -/
theorem arcDisplacement_six_triad_odd_cancel {κPlus κMinus LPlus LMinus : ℝ}
    (hturn : κPlus * LPlus + κMinus * LMinus = 2 * Real.pi) :
    let v := arcDisplacement (altCurvature κPlus κMinus 3) (equalSplitLength LPlus LMinus 3)
    v ⟨1, by decide⟩ + v ⟨3, by decide⟩ + v ⟨5, by decide⟩ = 0 := by
  simpa [Fin.sum_univ_three] using sum_odd_arcDisplacement_equalSplit_eq_zero (M := 3) 1
    (by decide) (by decide) (by simpa using hturn)

/-- Any closed cycle of $N$ domains with alternating two-phase labels has even $N$
(Section III.A, line 502). -/
theorem even_of_alternating_cycle {N : ℕ} (phase : Fin N → Bool)
    (halt : ∀ i : Fin N, phase ⟨(i.1 + 1) % N, Nat.mod_lt _ (Fin.pos i)⟩ ≠ phase i) :
    Even N := by
  by_cases hN : N = 0
  · subst hN; exact Even.zero
  · have hNpos : 0 < N := Nat.pos_of_ne_zero hN
    have hpar : ∀ k (hk : k < N),
        phase ⟨k, hk⟩ = if k % 2 = 0 then phase ⟨0, hNpos⟩ else !(phase ⟨0, hNpos⟩) := by
      intro k; induction k with
      | zero => intro _; simp
      | succ k ih =>
        intro hk
        have hstep := halt ⟨k, by omega⟩
        simp only [Nat.mod_eq_of_lt hk] at hstep
        rw [ih (by omega)] at hstep
        by_cases hk0 : k % 2 = 0
        · have hk1 : ¬ (k + 1) % 2 = 0 := by omega
          simp only [hk0, hk1, ↓reduceIte] at hstep ⊢
          cases h0 : phase ⟨0, hNpos⟩ <;> cases h1 : phase ⟨k + 1, hk⟩ <;>
            simp [h0, h1] at hstep ⊢
        · have hk1 : (k + 1) % 2 = 0 := by omega
          simp only [hk0, hk1, ↓reduceIte] at hstep ⊢
          cases h0 : phase ⟨0, hNpos⟩ <;> cases h1 : phase ⟨k + 1, hk⟩ <;>
            simp [h0, h1] at hstep ⊢
    have hlast := halt ⟨N - 1, by omega⟩
    have hwrap : (N - 1 + 1) % N = 0 := by rw [Nat.sub_add_cancel hNpos, Nat.mod_self]
    simp only [hwrap] at hlast
    rw [hpar (N - 1) (by omega)] at hlast
    rw [Nat.even_iff]
    by_cases hodd : (N - 1) % 2 = 0
    · simp only [hodd, ↓reduceIte, ne_eq, not_true_eq_false] at hlast
    · omega

/-- Any closed alternating two-curvature filament takes an even number of arcs $N$. -/
theorem even_of_alternating_curvature {N : ℕ} {κPlus κMinus : ℝ}
    {κ : Fin N → ℝ} (hval : ∀ i, κ i = κPlus ∨ κ i = κMinus)
    (halt : ∀ i : Fin N, κ ⟨(i.1 + 1) % N, Nat.mod_lt _ (Fin.pos i)⟩ ≠ κ i) : Even N :=
  even_of_alternating_cycle (fun i ↦ decide (κ i = κPlus)) fun i h ↦ by
    have h1 := halt i
    have hj := hval ⟨(i.1 + 1) % N, Nat.mod_lt _ (Fin.pos i)⟩
    rcases hval i with hi | hi <;> rcases hj with hj | hj
    · exact h1 (hj.trans hi.symm)
    · simp [hi, hj] at h; exact h1 (hj.trans (h.trans hi.symm))
    · simp [hi, hj] at h; exact h1 (hj.trans (h.symm.trans hi.symm))
    · exact h1 (hj.trans hi.symm)

end Papers.arxiv_2602_22977
