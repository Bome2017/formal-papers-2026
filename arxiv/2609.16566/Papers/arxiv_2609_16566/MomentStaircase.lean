module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sichen Wang, Zhipeng Lu, "On Completion
   Times under Memoryless Catastrophe", arXiv:2609.16566, https://arxiv.org/abs/2609.16566.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_16566.AffineStructure
public import Mathlib.Probability.Moments.Variance
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Combinatorics.Enumerative.Stirling
import TauCeti.Analysis.Analytic.OfScalars

/-!
# Derivative Reduction Principle, Factorial Moment Recursion, and Complexity Staircase

This module formalizes the derivative reduction principle,
the factorial moment recursion and `(k - 1)`-jet invariance,
closed-form first two factorial moments and variance,
and tightness of the algebraic complexity staircase under standard Lean
axioms (`arXiv:2609.16566`, §§1.3, 2.2, 2.3).

## Main declarations

* `Papers.arxiv_2609_16566.memPgfNum`, `memPgfDen`, `memDrpDelta` — PGF numerator, denominator,
  and derivative difference `Δ_k = N^{(k)}(1) - D^{(k)}(1)`.
* `Papers.arxiv_2609_16566.iteratedDeriv_memPgfNum_one`, `iteratedDeriv_memPgfDen_one`,
  `memDrpDelta_one`, `memDrpDelta_of_two_le`, `memDrpDelta_eq` — Leibniz formulas and the
  derivative reduction principle.
* `Papers.arxiv_2609_16566.memFactorialMoment`, `memFactorialMoment_recursion`,
  `memFactorialMoment_eq_of_memJet_eq`, `integral_pow_memorylessCompletionLaw_eq_of_memJet_eq` —
  factorial moment recursion and `(k - 1)`-jet invariance.
* `Papers.arxiv_2609_16566.memFactorialMoment_one`, `memFactorialMoment_two`,
  `variance_memorylessCompletionLaw` — first two factorial moments and completion-time variance.
* `Papers.arxiv_2609_16566.staircaseMomentPoly`, `staircaseMomentPoly_update_pred`,
  `memJet_pos_of_measure_Ici_pos`, `strict_staircase_of_unbounded_support` — tightness of the
  complexity staircase.

## Source correspondence

* `arXiv:2609.16566`, §1.3, §2.2, §2.3.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2609_16566

open Filter MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped ENNReal NNReal Topology

/-! ### PGF Numerator, Denominator, and the Derivative Reduction Principle -/

/-- Numerator `N(w) = (1 - w * (1 - q)) * g(w * (1 - q))` of the completion-time PGF under
memoryless catastrophe. -/
def memPgfNum (π : Measure ℕ) (q w : ℝ) : ℝ :=
  (1 - w * (1 - q)) * pgf id π (w * (1 - q))

/-- Unapplied defining equation for `memPgfNum`. -/
theorem memPgfNum_def :
    memPgfNum = fun (π : Measure ℕ) (q w : ℝ) ↦ (1 - w * (1 - q)) * pgf id π (w * (1 - q)) := by
  rfl

@[simp]
theorem memPgfNum_apply (π : Measure ℕ) (q w : ℝ) :
    memPgfNum π q w = (1 - w * (1 - q)) * pgf id π (w * (1 - q)) := by rfl

/-- Denominator `D(w) = (1 - w) + q * w * g(w * (1 - q))` of the completion-time PGF under
memoryless catastrophe. -/
def memPgfDen (π : Measure ℕ) (q w : ℝ) : ℝ :=
  (1 - w) + q * w * pgf id π (w * (1 - q))

/-- Unapplied defining equation for `memPgfDen`. -/
theorem memPgfDen_def :
    memPgfDen = fun (π : Measure ℕ) (q w : ℝ) ↦ (1 - w) + q * w * pgf id π (w * (1 - q)) := by
  rfl

@[simp]
theorem memPgfDen_apply (π : Measure ℕ) (q w : ℝ) :
    memPgfDen π q w = (1 - w) + q * w * pgf id π (w * (1 - q)) := by rfl

/-- Derivative difference `Δ_k = N^{(k)}(1) - D^{(k)}(1)` between numerator and denominator of the
memoryless completion-time PGF at `w = 1`. -/
def memDrpDelta (π : Measure ℕ) (q : ℝ) (k : ℕ) : ℝ :=
  iteratedDeriv k (memPgfNum π q) 1 - iteratedDeriv k (memPgfDen π q) 1

/-- Unapplied defining equation for `memDrpDelta`. -/
theorem memDrpDelta_def :
    memDrpDelta = fun (π : Measure ℕ) (q : ℝ) (k : ℕ) ↦
      iteratedDeriv k (memPgfNum π q) 1 - iteratedDeriv k (memPgfDen π q) 1 := by rfl

@[simp]
theorem memDrpDelta_apply (π : Measure ℕ) (q : ℝ) (k : ℕ) :
    memDrpDelta π q k =
      iteratedDeriv k (memPgfNum π q) 1 - iteratedDeriv k (memPgfDen π q) 1 := by rfl

/-- Identification of `memPgfNum` with `affineNum` at `u₀ = 1 - q`, `κ = 1 - q`, `z₀ = 1`. -/
theorem memPgfNum_eq_affineNum (π : Measure ℕ) (q : ℝ) :
    memPgfNum π q = affineNum (fun w ↦ 1 - w * (1 - q)) 0 (pgf id π) (1 - q) (1 - q) 1 := by
  ext w; simp [show (1 - q) + (1 - q) * (w - 1) = w * (1 - q) by ring]

/-- Identification of `memPgfDen` with `affineDen` at `u₀ = 1 - q`, `κ = 1 - q`, `z₀ = 1`. -/
theorem memPgfDen_eq_affineDen (π : Measure ℕ) (q : ℝ) :
    memPgfDen π q =
      affineDen (fun w ↦ q * w) (fun w ↦ 1 - w) (pgf id π) (1 - q) (1 - q) 1 := by
  ext w; simp [show (1 - q) + (1 - q) * (w - 1) = w * (1 - q) by ring, add_comm]

/-- Identification of `memDrpDelta` with `affineDrpDelta` at `u₀ = 1 - q`, `κ = 1 - q`, `z₀ = 1`. -/
theorem memDrpDelta_eq_affineDrpDelta (π : Measure ℕ) (q : ℝ) (k : ℕ) :
    memDrpDelta π q k =
      affineDrpDelta (fun w ↦ 1 - w * (1 - q)) 0 (fun w ↦ q * w) (fun w ↦ 1 - w)
        (pgf id π) (1 - q) (1 - q) 1 k := by
  rw [memDrpDelta_apply, affineDrpDelta_apply, memPgfNum_eq_affineNum, memPgfDen_eq_affineDen]

/-- Local agreement of `pgf id (memorylessCompletionLaw π q)` near `1` with the affine ratio
`memPgfNum π q w / memPgfDen π q w`. -/
theorem pgf_memorylessCompletionLaw_eventuallyEq_ratio {π : Measure ℕ} [IsProbabilityMeasure π]
    (hπ0 : π {0} = 0) {q : ℝ} (hq : q ∈ Set.Ioo (0 : ℝ) 1) :
    pgf id (memorylessCompletionLaw π q) =ᶠ[𝓝 (1 : ℝ)]
      fun w ↦ memPgfNum π q w / memPgfDen π q w := by
  obtain ⟨r₀, hr₀_gt, _, hr₀⟩ := exists_radius_pgf_memorylessCompletionLaw hπ0 hq
  filter_upwards [isOpen_lt continuous_abs continuous_const |>.mem_nhds
    (show |(1 : ℝ)| < r₀ by simpa using hr₀_gt)] with w hw
  rw [(hr₀ w hw).2.2, memPgfNum_apply, memPgfDen_apply, mul_comm]

private lemma contDiffAt_pgf_mul_one_sub (π : Measure ℕ) [IsFiniteMeasure π]
    {q : ℝ} (hq : q ∈ Set.Ioo (0 : ℝ) 1) (k : ℕ) :
    ContDiffAt ℝ k (fun w : ℝ ↦ pgf id π (w * (1 - q))) 1 := by
  have hg : ContDiffAt ℝ k (pgf id π) (1 * (1 - q)) := by
    simpa [one_mul] using
      (analyticOnNhd_pgf π (1 - q) ⟨by linarith [hq.2], by linarith [hq.1]⟩).contDiffAt
  exact hg.comp 1 (contDiffAt_id.mul contDiffAt_const)

private lemma iteratedDeriv_pgf_mul_one_sub (π : Measure ℕ) (q : ℝ) (j : ℕ) :
    iteratedDeriv j (fun w : ℝ ↦ pgf id π (w * (1 - q))) 1 = (1 - q) ^ j * memJet π q j := by
  have hfun : (fun w : ℝ ↦ pgf id π (w * (1 - q))) =
      fun w : ℝ ↦ pgf id π ((1 - q) + (1 - q) * (w - 1)) := by ext w; congr 1; ring
  rw [hfun, iteratedDeriv_comp_affineLinearShift_self, memJet_apply]

private lemma deriv_linear (a b x : ℝ) : deriv (fun w : ℝ ↦ a + b * w) x = b := by
  have hd : HasDerivAt (fun w : ℝ ↦ a + b * w) (0 + b * 1) x :=
    (hasDerivAt_const x a).add ((hasDerivAt_id x).const_mul b)
  rw [hd.deriv]; ring

private lemma contDiffAt_linear (a b : ℝ) (k : ℕ) (x : ℝ) :
    ContDiffAt ℝ k (fun w : ℝ ↦ a + b * w) x :=
  contDiffAt_const.add (contDiffAt_const.mul contDiffAt_id)

private lemma iteratedDeriv_linear_one (a b x : ℝ) :
    iteratedDeriv 1 (fun w : ℝ ↦ a + b * w) x = b := by rw [iteratedDeriv_one, deriv_linear]

private lemma iteratedDeriv_linear_eq_zero_of_two_le (a b : ℝ) {i : ℕ} (hi : 2 ≤ i) (x : ℝ) :
    iteratedDeriv i (fun w : ℝ ↦ a + b * w) x = 0 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hi
  have hd2 : deriv (deriv (fun w : ℝ ↦ a + b * w)) = 0 := by
    rw [funext (deriv_linear a b)]; ext w; exact deriv_const w b
  rw [show m + 2 = m + 1 + 1 from rfl, iteratedDeriv_succ', iteratedDeriv_succ', hd2]; simp

/-- Value of `memPgfNum π q` at `w = 1`. -/
theorem memPgfNum_one (π : Measure ℕ) (q : ℝ) : memPgfNum π q 1 = q * memSuccessProb π q := by
  simp only [memPgfNum_apply, one_mul, memSuccessProb_apply]; ring

/-- Value of `memPgfDen π q` at `w = 1`. -/
theorem memPgfDen_one (π : Measure ℕ) (q : ℝ) : memPgfDen π q 1 = q * memSuccessProb π q := by
  simp only [memPgfDen_apply, sub_self, one_mul, zero_add, memSuccessProb_apply]; ring

/-- Leibniz formula for the `k`-th derivative at `w = 1` of the PGF numerator
`memPgfNum π q` for every `k ≥ 1`. -/
theorem iteratedDeriv_memPgfNum_one (π : Measure ℕ) [IsFiniteMeasure π]
    {q : ℝ} (hq : q ∈ Set.Ioo (0 : ℝ) 1) {k : ℕ} (hk : 1 ≤ k) :
    iteratedDeriv k (memPgfNum π q) 1 =
      q * (1 - q) ^ k * memJet π q k - (k : ℝ) * (1 - q) ^ k * memJet π q (k - 1) := by
  let f₁ : ℝ → ℝ := fun w ↦ 1 + (-(1 - q)) * w
  let g₁ : ℝ → ℝ := fun w ↦ pgf id π (w * (1 - q))
  have hnum : memPgfNum π q = f₁ * g₁ := by
    ext w; simp only [memPgfNum_apply, Pi.mul_apply, f₁, g₁]; ring
  rw [hnum, iteratedDeriv_mul (contDiffAt_linear 1 (-(1 - q)) k 1)
    (contDiffAt_pgf_mul_one_sub π hq k)]
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  rw [Finset.sum_range_succ', Finset.sum_range_succ']
  have htail : ∑ x ∈ Finset.range m, ((m + 1).choose (x + 2) : ℝ) *
      iteratedDeriv (x + 2) f₁ 1 * iteratedDeriv (m + 1 - (x + 2)) g₁ 1 = 0 :=
    Finset.sum_eq_zero fun x _ ↦ by
      rw [iteratedDeriv_linear_eq_zero_of_two_le 1 (-(1 - q)) (by omega) 1]; ring
  rw [htail, zero_add, show iteratedDeriv 0 f₁ 1 = q by simp [f₁], iteratedDeriv_linear_one]
  simp only [zero_add, Nat.choose_zero_right, Nat.choose_one_right, Nat.sub_zero,
    Nat.add_sub_cancel, Nat.cast_one, Nat.cast_add, iteratedDeriv_pgf_mul_one_sub, pow_succ]
  ring

/-- First derivative at `w = 1` of the PGF denominator `memPgfDen π q`. -/
theorem iteratedDeriv_one_memPgfDen_one (π : Measure ℕ) [IsFiniteMeasure π]
    {q : ℝ} (hq : q ∈ Set.Ioo (0 : ℝ) 1) :
    iteratedDeriv 1 (memPgfDen π q) 1 =
      -1 + q * memSuccessProb π q + q * (1 - q) * memJet π q 1 := by
  let f₀ : ℝ → ℝ := fun w ↦ 1 + (-1 : ℝ) * w
  let f₂ : ℝ → ℝ := fun w ↦ 0 + q * w
  let g₁ : ℝ → ℝ := fun w ↦ pgf id π (w * (1 - q))
  have hden : memPgfDen π q = f₀ + f₂ * g₁ := by
    ext w; simp only [memPgfDen_apply, Pi.add_apply, Pi.mul_apply, f₀, f₂, g₁]; ring
  have hg₁_cd : ContDiffAt ℝ (1 : ℕ) g₁ 1 := contDiffAt_pgf_mul_one_sub π hq 1
  have hfg_cd : ContDiffAt ℝ (1 : ℕ) (f₂ * g₁) 1 := (contDiffAt_linear 0 q 1 1).mul hg₁_cd
  rw [hden, iteratedDeriv_add (contDiffAt_linear 1 (-1) 1 1) hfg_cd,
    iteratedDeriv_mul (contDiffAt_linear 0 q 1 1) hg₁_cd,
    Finset.sum_range_succ, Finset.sum_range_one, iteratedDeriv_linear_one,
    iteratedDeriv_linear_one, show iteratedDeriv 0 f₂ 1 = q by simp [f₂]]
  simp only [Nat.choose_zero_right, Nat.choose_self, Nat.sub_zero, Nat.sub_self, Nat.cast_one,
    g₁, iteratedDeriv_pgf_mul_one_sub, memJet_zero, pow_zero, pow_one]; ring

/-- First derivative `deriv (memPgfDen π q) 1`. -/
theorem deriv_memPgfDen_one (π : Measure ℕ) [IsFiniteMeasure π]
    {q : ℝ} (hq : q ∈ Set.Ioo (0 : ℝ) 1) :
    deriv (memPgfDen π q) 1 = -1 + q * memSuccessProb π q + q * (1 - q) * memJet π q 1 := by
  rw [← iteratedDeriv_one, iteratedDeriv_one_memPgfDen_one π hq]

/-- Leibniz formula for the `k`-th derivative at `w = 1` of the PGF denominator
`memPgfDen π q` for every `k ≥ 2`. -/
theorem iteratedDeriv_memPgfDen_one (π : Measure ℕ) [IsFiniteMeasure π]
    {q : ℝ} (hq : q ∈ Set.Ioo (0 : ℝ) 1) {k : ℕ} (hk : 2 ≤ k) :
    iteratedDeriv k (memPgfDen π q) 1 =
      q * (1 - q) ^ k * memJet π q k + (k : ℝ) * q * (1 - q) ^ (k - 1) * memJet π q (k - 1) := by
  let f₀ : ℝ → ℝ := fun w ↦ 1 + (-1 : ℝ) * w
  let f₂ : ℝ → ℝ := fun w ↦ 0 + q * w
  let g₁ : ℝ → ℝ := fun w ↦ pgf id π (w * (1 - q))
  have hden : memPgfDen π q = f₀ + f₂ * g₁ := by
    ext w; simp only [memPgfDen_apply, Pi.add_apply, Pi.mul_apply, f₀, f₂, g₁]; ring
  have hg₁_cd : ContDiffAt ℝ k g₁ 1 := contDiffAt_pgf_mul_one_sub π hq k
  have hfg_cd : ContDiffAt ℝ k (f₂ * g₁) 1 := (contDiffAt_linear 0 q k 1).mul hg₁_cd
  rw [hden, iteratedDeriv_add (contDiffAt_linear 1 (-1) k 1) hfg_cd,
    iteratedDeriv_linear_eq_zero_of_two_le 1 (-1) hk 1, zero_add,
    iteratedDeriv_mul (contDiffAt_linear 0 q k 1) hg₁_cd]
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  rw [Finset.sum_range_succ', Finset.sum_range_succ']
  have htail : ∑ x ∈ Finset.range (m + 1), ((m + 2).choose (x + 1 + 1) : ℝ) *
      iteratedDeriv (x + 1 + 1) f₂ 1 * iteratedDeriv (m + 2 - (x + 1 + 1)) g₁ 1 = 0 :=
    Finset.sum_eq_zero fun x _ ↦ by
      rw [iteratedDeriv_linear_eq_zero_of_two_le 0 q (by omega) 1]; ring
  rw [htail, zero_add, show iteratedDeriv 0 f₂ 1 = q by simp [f₂], iteratedDeriv_linear_one]
  simp only [zero_add, Nat.choose_zero_right, Nat.choose_one_right, Nat.sub_zero,
    show m + 2 - 1 = m + 1 by omega, Nat.cast_one, Nat.cast_add, Nat.cast_ofNat, g₁,
    iteratedDeriv_pgf_mul_one_sub]; ring

/-- Second derivative at `w = 1` of the PGF denominator `memPgfDen π q`. -/
theorem iteratedDeriv_two_memPgfDen_one (π : Measure ℕ) [IsFiniteMeasure π]
    {q : ℝ} (hq : q ∈ Set.Ioo (0 : ℝ) 1) :
    iteratedDeriv 2 (memPgfDen π q) 1 =
      2 * q * (1 - q) * memJet π q 1 + q * (1 - q) ^ 2 * memJet π q 2 := by
  rw [iteratedDeriv_memPgfDen_one π hq le_rfl]; ring

/-- Derivative reduction at `k = 1`:
`Δ_1 = 1 - p`, where `D_1` cancels identically. -/
theorem memDrpDelta_one (π : Measure ℕ) [IsFiniteMeasure π]
    {q : ℝ} (hq : q ∈ Set.Ioo (0 : ℝ) 1) :
    memDrpDelta π q 1 = 1 - memSuccessProb π q := by
  rw [memDrpDelta_apply, iteratedDeriv_memPgfNum_one π hq le_rfl,
    iteratedDeriv_one_memPgfDen_one π hq]
  simp only [Nat.sub_self, memJet_zero, pow_one, Nat.cast_one]; ring

/-- Derivative reduction for `k ≥ 2`:
`Δ_k = -k * (1 - q) ^ (k - 1) * D_{k - 1}`, where the `k`-th jet derivative `D_k` cancels
identically. -/
theorem memDrpDelta_of_two_le (π : Measure ℕ) [IsFiniteMeasure π]
    {q : ℝ} (hq : q ∈ Set.Ioo (0 : ℝ) 1) {k : ℕ} (hk : 2 ≤ k) :
    memDrpDelta π q k = -(k : ℝ) * (1 - q) ^ (k - 1) * memJet π q (k - 1) := by
  rw [memDrpDelta_apply, iteratedDeriv_memPgfNum_one π hq (by omega),
    iteratedDeriv_memPgfDen_one π hq hk]
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  rw [show m + 2 - 1 = m + 1 by omega, pow_succ (1 - q) (m + 1)]; ring

/-- Unified piecewise formula for `memDrpDelta π q k` across all `k ≥ 1`. -/
theorem memDrpDelta_eq (π : Measure ℕ) [IsFiniteMeasure π]
    {q : ℝ} (hq : q ∈ Set.Ioo (0 : ℝ) 1) {k : ℕ} (hk : 1 ≤ k) :
    memDrpDelta π q k =
      if k = 1 then 1 - memSuccessProb π q
      else -(k : ℝ) * (1 - q) ^ (k - 1) * memJet π q (k - 1) := by
  split_ifs with hk1
  · subst hk1; exact memDrpDelta_one π hq
  · exact memDrpDelta_of_two_le π hq (by omega)

/-- `(k - 1)`-jet invariance of `memDrpDelta`: for every `k ≥ 1`, `memDrpDelta π q k` depends on
`π` solely through `{memJet π q j | j < k}` and never on `memJet π q k`. -/
theorem memDrpDelta_eq_of_memJet_eq {π₁ π₂ : Measure ℕ}
    [IsFiniteMeasure π₁] [IsFiniteMeasure π₂]
    {q : ℝ} (hq : q ∈ Set.Ioo (0 : ℝ) 1) {k : ℕ} (hk : 1 ≤ k)
    (hjet : ∀ j < k, memJet π₁ q j = memJet π₂ q j) :
    memDrpDelta π₁ q k = memDrpDelta π₂ q k := by
  rw [memDrpDelta_eq π₁ hq hk, memDrpDelta_eq π₂ hq hk]
  split_ifs with hk1
  · subst hk1; rw [← memJet_zero, ← memJet_zero, hjet 0 Nat.zero_lt_one]
  · rw [hjet (k - 1) (by omega)]

/-! ### Factorial Moment Recursion and `(k - 1)`-Jet Invariance -/

/-- The `k`-th factorial moment `η_k = E[T(T - 1)⋯(T - k + 1)]` of `memorylessCompletionLaw π q`. -/
def memFactorialMoment (π : Measure ℕ) (q : ℝ) (k : ℕ) : ℝ :=
  ∫ n : ℕ, (n.descFactorial k : ℝ) ∂(memorylessCompletionLaw π q)

/-- Unapplied defining equation for `memFactorialMoment`. -/
theorem memFactorialMoment_def :
    memFactorialMoment = fun (π : Measure ℕ) (q : ℝ) (k : ℕ) ↦
      ∫ n : ℕ, (n.descFactorial k : ℝ) ∂(memorylessCompletionLaw π q) := by rfl

@[simp]
theorem memFactorialMoment_apply (π : Measure ℕ) (q : ℝ) (k : ℕ) :
    memFactorialMoment π q k =
      ∫ n : ℕ, (n.descFactorial k : ℝ) ∂(memorylessCompletionLaw π q) := by rfl

/-- Identification of `memFactorialMoment π q k` with the `k`-th derivative at `w = 1` of the
completion-time PGF. -/
theorem memFactorialMoment_eq_iteratedDeriv {π : Measure ℕ} [IsProbabilityMeasure π]
    (hπ0 : π {0} = 0) {q : ℝ} (hq : q ∈ Set.Ioo (0 : ℝ) 1) (k : ℕ) :
    memFactorialMoment π q k = iteratedDeriv k (pgf id (memorylessCompletionLaw π q)) 1 := by
  obtain ⟨δ, hδ, hexp⟩ := exists_pos_integrable_exp_memorylessCompletionLaw hπ0 hq
  exact (iteratedDeriv_pgf_one hδ hexp k).symm

/-- Identification of `memFactorialMoment π q k` with the `k`-th derivative at `1` of the explicit
affine ratio representing `G_T`. -/
theorem memFactorialMoment_eq_iteratedDeriv_affineRatio {π : Measure ℕ} [IsProbabilityMeasure π]
    (hπ0 : π {0} = 0) {q : ℝ} (hq : q ∈ Set.Ioo (0 : ℝ) 1) (k : ℕ) :
    memFactorialMoment π q k =
      iteratedDeriv k
        (affineRatio (fun w ↦ 1 - w * (1 - q)) 0 (fun w ↦ q * w) (fun w ↦ 1 - w)
          (pgf id π) (1 - q) (1 - q) 1) 1 := by
  rw [memFactorialMoment_eq_iteratedDeriv hπ0 hq k]
  have heq : pgf id (memorylessCompletionLaw π q) =ᶠ[𝓝 (1 : ℝ)]
      affineRatio (fun w ↦ 1 - w * (1 - q)) 0 (fun w ↦ q * w) (fun w ↦ 1 - w)
        (pgf id π) (1 - q) (1 - q) 1 := by
    filter_upwards [pgf_memorylessCompletionLaw_eventuallyEq_ratio hπ0 hq] with w hw
    have hN := congrFun (memPgfNum_eq_affineNum π q) w
    have hD := congrFun (memPgfDen_eq_affineDen π q) w
    rw [hw, hN, hD, affineRatio_apply, affineNum_apply, affineDen_apply]
  exact heq.iteratedDeriv_eq k

/-- Zeroth factorial moment `η_0 = 1`. -/
theorem memFactorialMoment_zero {π : Measure ℕ} [IsProbabilityMeasure π]
    (hπ0 : π {0} = 0) {q : ℝ} (hq : q ∈ Set.Ioo (0 : ℝ) 1) :
    memFactorialMoment π q 0 = 1 := by
  let _ : IsProbabilityMeasure (memorylessCompletionLaw π q) :=
    isProbabilityMeasure_memorylessCompletionLaw hπ0 hq
  simp [memFactorialMoment_apply]

/-- Factorial moment recursion: for every
`k ≥ 1`, `η_k = (1 / (p * q)) * (Δ_k - ∑_{j=1}^{k-1} C(k, j) D^{(j)}(1) η_{k - j})`. -/
theorem memFactorialMoment_recursion {π : Measure ℕ} [IsProbabilityMeasure π]
    (hπ0 : π {0} = 0) {q : ℝ} (hq : q ∈ Set.Ioo (0 : ℝ) 1) {k : ℕ} (hk : 1 ≤ k) :
    memFactorialMoment π q k =
      (1 / (memSuccessProb π q * q)) *
        (memDrpDelta π q k -
          ∑ j ∈ Finset.Icc 1 (k - 1),
            (k.choose j : ℝ) * iteratedDeriv j (memPgfDen π q) 1 *
              memFactorialMoment π q (k - j)) := by
  have hp : 0 < memSuccessProb π q := memSuccessProb_pos hπ0 hq
  have hg_cd : ContDiffAt ℝ k (pgf id π) (1 - q) :=
    (analyticOnNhd_pgf π (1 - q) ⟨by linarith [hq.2], by linarith [hq.1]⟩).contDiffAt
  have ha : ContDiffAt ℝ k (fun w : ℝ ↦ 1 - w * (1 - q)) 1 :=
    contDiffAt_const.sub (contDiffAt_id.mul contDiffAt_const)
  have hb : ContDiffAt ℝ k (0 : ℝ → ℝ) 1 := contDiffAt_const
  have hc : ContDiffAt ℝ k (fun w : ℝ ↦ q * w) 1 := contDiffAt_const.mul contDiffAt_id
  have hd : ContDiffAt ℝ k (fun w : ℝ ↦ 1 - w) 1 := contDiffAt_const.sub contDiffAt_id
  have hD0 : affineDen (fun w ↦ q * w) (fun w ↦ 1 - w) (pgf id π) (1 - q) (1 - q) 1 1 ≠ 0 := by
    rw [← memPgfDen_eq_affineDen, memPgfDen_one]; exact mul_ne_zero hq.1.ne' hp.ne'
  rw [memFactorialMoment_eq_iteratedDeriv_affineRatio hπ0 hq k,
    iteratedDeriv_affineRatio_recursion hk ha hb hc hd hg_cd (by ring) (by simp) hD0,
    ← memDrpDelta_eq_affineDrpDelta, ← memPgfDen_eq_affineDen, memPgfDen_one, mul_comm q]
  congr 2
  exact Finset.sum_congr rfl fun j _ ↦ by
    rw [← memFactorialMoment_eq_iteratedDeriv_affineRatio hπ0 hq (k - j)]

/-- `(k - 1)`-jet invariance of the factorial moments: if two positive-integer base laws `π₁,
π₂` have matching
`(k - 1)`-jets at `1 - q`, then `memFactorialMoment π₁ q k = memFactorialMoment π₂ q k`. -/
theorem memFactorialMoment_eq_of_memJet_eq {π₁ π₂ : Measure ℕ}
    [IsProbabilityMeasure π₁] [IsProbabilityMeasure π₂] (hπ₁ : π₁ {0} = 0) (hπ₂ : π₂ {0} = 0)
    {q : ℝ} (hq : q ∈ Set.Ioo (0 : ℝ) 1) {k : ℕ}
    (hjet : ∀ j < k, memJet π₁ q j = memJet π₂ q j) :
    memFactorialMoment π₁ q k = memFactorialMoment π₂ q k := by
  rcases eq_or_ne k 0 with rfl | hk0
  · rw [memFactorialMoment_zero hπ₁ hq, memFactorialMoment_zero hπ₂ hq]
  · have hmem : 1 - q ∈ Set.Ioo (-1 : ℝ) 1 := ⟨by linarith [hq.2], by linarith [hq.1]⟩
    have hD0 : affineDen (fun w ↦ q * w) (fun w ↦ 1 - w) (pgf id π₁) (1 - q) (1 - q) 1 1 ≠ 0 := by
      rw [← memPgfDen_eq_affineDen, memPgfDen_one]
      exact mul_ne_zero hq.1.ne' (memSuccessProb_pos hπ₁ hq).ne'
    rw [memFactorialMoment_eq_iteratedDeriv_affineRatio hπ₁ hq k,
      memFactorialMoment_eq_iteratedDeriv_affineRatio hπ₂ hq k]
    exact iteratedDeriv_affineRatio_eq_of_jet_eq (Nat.one_le_iff_ne_zero.mpr hk0)
      (contDiffAt_const.sub (contDiffAt_id.mul contDiffAt_const)) contDiffAt_const
      (contDiffAt_const.mul contDiffAt_id) (contDiffAt_const.sub contDiffAt_id)
      (analyticOnNhd_pgf π₁ _ hmem).contDiffAt (analyticOnNhd_pgf π₂ _ hmem).contDiffAt
      (by ring) (by simp) hD0 (fun j hj ↦ by simpa only [memJet_apply] using hjet j hj)

private lemma integral_finset_sum_real {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    (∫ x, (∑ i ∈ s, f i x) ∂μ) = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have ha_int : Integrable (f a) μ := hf a (Finset.mem_insert_self a s)
    have hs_int : Integrable (fun x ↦ ∑ i ∈ s, f i x) μ := by
      have := fun i (hi : i ∈ s) ↦ hf i (Finset.mem_insert_of_mem hi); fun_prop
    simp_rw [Finset.sum_insert ha]
    rw [integral_add ha_int hs_int, ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))]

/-- All ordinary power moments `E[T^k]` of `memorylessCompletionLaw π q` are integrable. -/
theorem integrable_pow_memorylessCompletionLaw {π : Measure ℕ} [IsProbabilityMeasure π]
    (hπ0 : π {0} = 0) {q : ℝ} (hq : q ∈ Set.Ioo (0 : ℝ) 1) (k : ℕ) :
    Integrable (fun n : ℕ ↦ (n : ℝ) ^ k) (memorylessCompletionLaw π q) := by
  have hexp_stirling : (fun n : ℕ ↦ (n : ℝ) ^ k) = fun n : ℕ ↦
      ∑ j ∈ Finset.range (k + 1), (Nat.stirlingSecond k j : ℝ) * (n.descFactorial j : ℝ) := by
    ext n; exact_mod_cast Nat.pow_eq_sum_stirlingSecond_mul_descFactorial n k
  have hint := fun j : ℕ ↦ integrable_descFactorial_memorylessCompletionLaw hπ0 hq j
  rw [hexp_stirling]; fun_prop

/-- `(k - 1)`-jet invariance of the ordinary raw moments `E[T^k]`: matching `(k - 1)`-jets at
`1 - q` implies equal `k`-th raw moments via Stirling expansion in falling factorials. -/
theorem integral_pow_memorylessCompletionLaw_eq_of_memJet_eq {π₁ π₂ : Measure ℕ}
    [IsProbabilityMeasure π₁] [IsProbabilityMeasure π₂]
    (hπ₁ : π₁ {0} = 0) (hπ₂ : π₂ {0} = 0)
    {q : ℝ} (hq : q ∈ Set.Ioo (0 : ℝ) 1) {k : ℕ}
    (hjet : ∀ j < k, memJet π₁ q j = memJet π₂ q j) :
    (∫ n : ℕ, (n : ℝ) ^ k ∂(memorylessCompletionLaw π₁ q)) =
      ∫ n : ℕ, (n : ℝ) ^ k ∂(memorylessCompletionLaw π₂ q) := by
  have hpt : (fun n : ℕ ↦ (n : ℝ) ^ k) = fun n : ℕ ↦
      ∑ j ∈ Finset.range (k + 1), (Nat.stirlingSecond k j : ℝ) * (n.descFactorial j : ℝ) := by
    ext n; exact_mod_cast Nat.pow_eq_sum_stirlingSecond_mul_descFactorial n k
  rw [hpt,
    integral_finset_sum_real _ (fun j _ ↦
      (integrable_descFactorial_memorylessCompletionLaw hπ₁ hq j).const_mul _),
    integral_finset_sum_real _ (fun j _ ↦
      (integrable_descFactorial_memorylessCompletionLaw hπ₂ hq j).const_mul _)]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  rw [integral_const_mul, integral_const_mul, ← memFactorialMoment_apply,
    ← memFactorialMoment_apply,
    memFactorialMoment_eq_of_memJet_eq hπ₁ hπ₂ hq (fun i hi ↦ hjet i (lt_of_lt_of_le hi hjk))]

/-! ### First Two Moments and Variance -/

/-- First factorial moment `η_1 = (1 - p) / (p * q)` from the moment recursion. -/
theorem memFactorialMoment_one {π : Measure ℕ} [IsProbabilityMeasure π]
    (hπ0 : π {0} = 0) {q : ℝ} (hq : q ∈ Set.Ioo (0 : ℝ) 1) :
    memFactorialMoment π q 1 = (1 - memSuccessProb π q) / (memSuccessProb π q * q) := by
  rw [memFactorialMoment_recursion hπ0 hq le_rfl, memDrpDelta_one π hq]
  rw [show Finset.Icc (1 : ℕ) (1 - 1) = ∅ by decide, Finset.sum_empty, sub_zero, one_div_mul_eq_div]

/-- Second factorial moment `η_2 = (2(1 - p)(1 - q p) - 2 q (1 - q) D_1) / (p^2 q^2)`. -/
theorem memFactorialMoment_two {π : Measure ℕ} [IsProbabilityMeasure π]
    (hπ0 : π {0} = 0) {q : ℝ} (hq : q ∈ Set.Ioo (0 : ℝ) 1) :
    memFactorialMoment π q 2 =
      (2 * (1 - memSuccessProb π q) * (1 - q * memSuccessProb π q) -
        2 * q * (1 - q) * memJet π q 1) / (memSuccessProb π q ^ 2 * q ^ 2) := by
  have hp : memSuccessProb π q ≠ 0 := (memSuccessProb_pos hπ0 hq).ne'
  have hq0 : q ≠ 0 := hq.1.ne'
  rw [memFactorialMoment_recursion hπ0 hq (by decide : 1 ≤ 2), memDrpDelta_of_two_le π hq le_rfl,
    show Finset.Icc (1 : ℕ) (2 - 1) = {1} by decide, Finset.sum_singleton]
  simp only [Nat.choose_one_right, Nat.cast_ofNat]
  rw [show (2 - 1 : ℕ) = 1 from rfl, pow_one,
    iteratedDeriv_one_memPgfDen_one π hq, memFactorialMoment_one hπ0 hq]
  field_simp [hp, hq0]; ring

/-- Completion-time variance formula:
`Var(T) = ((1 - p)(1 + p(1 - q)) - 2 q (1 - q) D_1) / (p^2 q^2)`, which depends on `p = D_0` and
`D_1 = g'(1 - q)` and never on `D_2`. -/
theorem variance_memorylessCompletionLaw {π : Measure ℕ} [IsProbabilityMeasure π]
    (hπ0 : π {0} = 0) {q : ℝ} (hq : q ∈ Set.Ioo (0 : ℝ) 1) :
    variance (fun n : ℕ ↦ (n : ℝ)) (memorylessCompletionLaw π q) =
      ((1 - memSuccessProb π q) * (1 + memSuccessProb π q * (1 - q)) -
        2 * q * (1 - q) * memJet π q 1) / (memSuccessProb π q ^ 2 * q ^ 2) := by
  let μ := memorylessCompletionLaw π q
  let _ : IsProbabilityMeasure μ := isProbabilityMeasure_memorylessCompletionLaw hπ0 hq
  have hp : memSuccessProb π q ≠ 0 := (memSuccessProb_pos hπ0 hq).ne'
  have hq0 : q ≠ 0 := hq.1.ne'
  have hmemLp : MemLp (fun n : ℕ ↦ (n : ℝ)) 2 μ :=
    (memLp_two_iff_integrable_sq (.of_discrete)).mpr
      (integrable_pow_memorylessCompletionLaw hπ0 hq 2)
  have hsq_eq : (∫ n : ℕ, (n : ℝ) ^ 2 ∂μ) =
      memFactorialMoment π q 2 + memFactorialMoment π q 1 := by
    have hpt : (fun n : ℕ ↦ (n : ℝ) ^ 2) =
        fun n : ℕ ↦ (n.descFactorial 2 : ℝ) + (n.descFactorial 1 : ℝ) := by
      ext n; rcases n with _ | m
      · simp
      · simp [Nat.descFactorial_succ]; ring
    rw [hpt, integral_add (integrable_descFactorial_memorylessCompletionLaw hπ0 hq 2)
      (integrable_descFactorial_memorylessCompletionLaw hπ0 hq 1),
      ← memFactorialMoment_apply, ← memFactorialMoment_apply]
  rw [variance_eq_sub hmemLp]
  change (∫ n : ℕ, (n : ℝ) ^ 2 ∂μ) - (∫ n : ℕ, (n : ℝ) ∂μ) ^ 2 = _
  rw [hsq_eq, show (∫ n : ℕ, (n : ℝ) ∂μ) = memFactorialMoment π q 1 by simp [μ],
    memFactorialMoment_two hπ0 hq, memFactorialMoment_one hπ0 hq]
  field_simp [hp, hq0]; ring

/-- Random-variable completion-time variance under `IsMemorylessCatastropheDecomp`. -/
theorem IsMemorylessCatastropheDecomp.variance_completionTime {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {T₀ : Ω → ℕ}
    {q : ℝ} {N : Ω → ℕ} {A : ℕ → Ω → ℕ} {B T : Ω → ℕ}
    (h : IsMemorylessCatastropheDecomp P T₀ q N A B T) :
    variance (fun ω ↦ (T ω : ℝ)) P =
      ((1 - memSuccessProb (P.map T₀) q) * (1 + memSuccessProb (P.map T₀) q * (1 - q)) -
        2 * q * (1 - q) * memJet (P.map T₀) q 1) /
      (memSuccessProb (P.map T₀) q ^ 2 * q ^ 2) := by
  let _ : IsProbabilityMeasure (P.map T₀) :=
    ⟨by rw [Measure.map_apply_of_aemeasurable h.aemeasurable_base MeasurableSet.univ]; simp⟩
  have hlaw := h.hasLaw_completionTime
  have hcast : Measurable (Nat.cast : ℕ → ℝ) := .of_discrete
  have hid : IdentDistrib (fun ω ↦ (T ω : ℝ)) (fun n : ℕ ↦ (n : ℝ)) P
      (memorylessCompletionLaw (P.map T₀) q) :=
    ⟨hcast.comp_aemeasurable hlaw.aemeasurable, hcast.aemeasurable,
      by rw [show (fun ω ↦ (T ω : ℝ)) = (Nat.cast : ℕ → ℝ) ∘ T from rfl,
        ← AEMeasurable.map_map_of_aemeasurable hcast.aemeasurable hlaw.aemeasurable, hlaw.map_eq]⟩
  rw [hid.variance_eq, variance_memorylessCompletionLaw h.decomp.base_zero h.decomp.rate_mem]

/-! ### Tightness of the Complexity Staircase -/

/-- Algebraic numerator-denominator difference functional `Δ_k(D)` on an abstract jet `D`. -/
def staircaseDelta (q : ℝ) (k : ℕ) (D : ℕ → ℝ) : ℝ :=
  if k = 0 then 0 else if k = 1 then 1 - D 0 else -(k : ℝ) * (1 - q) ^ (k - 1) * D (k - 1)

/-- Unapplied defining equation for `staircaseDelta`. -/
theorem staircaseDelta_def :
    staircaseDelta = fun (q : ℝ) (k : ℕ) (D : ℕ → ℝ) ↦
      if k = 0 then 0 else if k = 1 then 1 - D 0 else -(k : ℝ) * (1 - q) ^ (k - 1) * D (k - 1) := by
  rfl

@[simp]
theorem staircaseDelta_apply (q : ℝ) (k : ℕ) (D : ℕ → ℝ) :
    staircaseDelta q k D =
      if k = 0 then 0 else if k = 1 then 1 - D 0 else -(k : ℝ) * (1 - q) ^ (k - 1) * D (k - 1) := by
  rfl

/-- Algebraic denominator-derivative functional `D^{(j)}(1)` on an abstract jet `D`. -/
def staircaseDenDeriv (q : ℝ) (j : ℕ) (D : ℕ → ℝ) : ℝ :=
  if j = 0 then q * D 0
  else if j = 1 then -1 + q * D 0 + q * (1 - q) * D 1
  else q * (1 - q) ^ j * D j + (j : ℝ) * q * (1 - q) ^ (j - 1) * D (j - 1)

/-- Unapplied defining equation for `staircaseDenDeriv`. -/
theorem staircaseDenDeriv_def :
    staircaseDenDeriv = fun (q : ℝ) (j : ℕ) (D : ℕ → ℝ) ↦
      if j = 0 then q * D 0
      else if j = 1 then -1 + q * D 0 + q * (1 - q) * D 1
      else q * (1 - q) ^ j * D j + (j : ℝ) * q * (1 - q) ^ (j - 1) * D (j - 1) := by rfl

@[simp]
theorem staircaseDenDeriv_apply (q : ℝ) (j : ℕ) (D : ℕ → ℝ) :
    staircaseDenDeriv q j D =
      if j = 0 then q * D 0
      else if j = 1 then -1 + q * D 0 + q * (1 - q) * D 1
      else q * (1 - q) ^ j * D j + (j : ℝ) * q * (1 - q) ^ (j - 1) * D (j - 1) := by rfl

/-- Explicit algebraic moment-recursion functional
mapping a base jet sequence `D = (D_0, D_1, ...)` to the `k`-th factorial moment `η_k`. -/
def staircaseMomentPoly (q : ℝ) : ℕ → (ℕ → ℝ) → ℝ
  | 0, _ => 1
  | k + 1, D => (1 / (D 0 * q)) * (staircaseDelta q (k + 1) D -
      (Finset.Icc 1 k).attach.sum fun j ↦ ((k + 1).choose j.1 : ℝ) * staircaseDenDeriv q j.1 D *
        staircaseMomentPoly q (k + 1 - j.1) D)
termination_by k => k
decreasing_by have hj := (Finset.mem_Icc.mp j.2).1; omega

@[simp]
theorem staircaseMomentPoly_zero (q : ℝ) (D : ℕ → ℝ) : staircaseMomentPoly q 0 D = 1 := by
  rw [staircaseMomentPoly]

/-- Unfolding identity for `staircaseMomentPoly q k D` for `k ≥ 1`. -/
theorem staircaseMomentPoly_of_one_le (q : ℝ) {k : ℕ} (hk : 1 ≤ k) (D : ℕ → ℝ) :
    staircaseMomentPoly q k D =
      (1 / (D 0 * q)) * (staircaseDelta q k D - ∑ j ∈ Finset.Icc 1 (k - 1),
        (k.choose j : ℝ) * staircaseDenDeriv q j D * staircaseMomentPoly q (k - j) D) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  simp only [Nat.add_sub_cancel]
  rw [staircaseMomentPoly, Finset.sum_attach (Finset.Icc 1 m) (fun j ↦
    ((m + 1).choose j : ℝ) * staircaseDenDeriv q j D * staircaseMomentPoly q (m + 1 - j) D)]

/-- Evaluation of `staircaseMomentPoly` at `k = 1`. -/
theorem staircaseMomentPoly_one (q : ℝ) (D : ℕ → ℝ) :
    staircaseMomentPoly q 1 D = (1 - D 0) / (D 0 * q) := by
  rw [staircaseMomentPoly_of_one_le q le_rfl D,
    show Finset.Icc (1 : ℕ) (1 - 1) = ∅ by decide, Finset.sum_empty, sub_zero]
  simp only [staircaseDelta_apply, one_ne_zero, ↓reduceIte]; ring

private lemma iteratedDeriv_memPgfDen_eq_staircaseDenDeriv (π : Measure ℕ) [IsFiniteMeasure π]
    {q : ℝ} (hq : q ∈ Set.Ioo (0 : ℝ) 1) (j : ℕ) :
    iteratedDeriv j (memPgfDen π q) 1 = staircaseDenDeriv q j (memJet π q) := by
  rcases j with _ | _ | m <;>
    [simp; (rw [iteratedDeriv_one_memPgfDen_one π hq]; simp);
     (rw [iteratedDeriv_memPgfDen_one π hq (by omega)]; simp)]

/-- `staircaseMomentPoly q k (memJet π q)` realizes the exact `k`-th factorial moment
`memFactorialMoment π q k`. -/
theorem memFactorialMoment_eq_staircaseMomentPoly {π : Measure ℕ} [IsProbabilityMeasure π]
    (hπ0 : π {0} = 0) {q : ℝ} (hq : q ∈ Set.Ioo (0 : ℝ) 1) (k : ℕ) :
    memFactorialMoment π q k = staircaseMomentPoly q k (memJet π q) := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    rcases eq_or_ne k 0 with rfl | hk0
    · rw [memFactorialMoment_zero hπ0 hq, staircaseMomentPoly_zero]
    · have hk : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr hk0
      rw [memFactorialMoment_recursion hπ0 hq hk, staircaseMomentPoly_of_one_le q hk,
        memJet_zero π q, show memDrpDelta π q k = staircaseDelta q k (memJet π q) by
          rw [memDrpDelta_eq π hq hk, staircaseDelta_apply]; simp [hk0]]
      congr 2
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hj1 := (Finset.mem_Icc.mp hj).1
      rw [iteratedDeriv_memPgfDen_eq_staircaseDenDeriv π hq j, ih (k - j) (by omega)]

/-- `staircaseMomentPoly q k D` depends only on the `(k - 1)`-jet `{D i | i < k}`. -/
theorem staircaseMomentPoly_congr (q : ℝ) (k : ℕ) {D₁ D₂ : ℕ → ℝ}
    (hD : ∀ i < k, D₁ i = D₂ i) :
    staircaseMomentPoly q k D₁ = staircaseMomentPoly q k D₂ := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    rcases eq_or_ne k 0 with rfl | hk0
    · simp
    · have hk : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr hk0
      rw [staircaseMomentPoly_of_one_le q hk D₁, staircaseMomentPoly_of_one_le q hk D₂]
      have h0 : D₁ 0 = D₂ 0 := hD 0 (by omega)
      have hdelta : staircaseDelta q k D₁ = staircaseDelta q k D₂ := by
        simp only [staircaseDelta_apply, hk0, ↓reduceIte]
        split_ifs with hk1 <;> [rw [h0]; rw [hD (k - 1) (by omega)]]
      rw [h0, hdelta]
      congr 2
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      rcases Finset.mem_Icc.mp hj with ⟨hj1, hjk⟩
      have hden : staircaseDenDeriv q j D₁ = staircaseDenDeriv q j D₂ := by
        simp only [staircaseDenDeriv_apply]
        split_ifs with hj0 hj_one
        · rw [h0]
        · subst hj_one; rw [h0, hD 1 (by omega)]
        · rw [hD j (by omega), hD (j - 1) (by omega)]
      rw [hden, ih (k - j) (by omega) (fun i hi ↦ hD i (by omega))]

/-- Proposition 2.10(i): for `k ≥ 2`, `staircaseMomentPoly q k` is
affine-linear in `D (k - 1)` with exact slope `-(k : ℝ) * (1 - q) ^ (k - 1) / (D 0 ^ 2 * q)`. -/
theorem staircaseMomentPoly_update_pred {q : ℝ} (hq0 : q ≠ 0) {k : ℕ} (hk : 2 ≤ k)
    {D : ℕ → ℝ} (hD0 : D 0 ≠ 0) (x : ℝ) :
    staircaseMomentPoly q k (Function.update D (k - 1) x) -
      staircaseMomentPoly q k (Function.update D (k - 1) 0) =
      (-(k : ℝ) * (1 - q) ^ (k - 1) / (D 0 ^ 2 * q)) * x := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  have hsub1 : m + 2 - 1 = m + 1 := by omega
  rw [hsub1]
  let Dx := Function.update D (m + 1) x
  let Dz := Function.update D (m + 1) 0
  have hDx0 : Dx 0 = D 0 := Function.update_of_ne (by omega) x D
  have hDz0 : Dz 0 = D 0 := Function.update_of_ne (by omega) 0 D
  rw [staircaseMomentPoly_of_one_le q (by omega) Dx,
    staircaseMomentPoly_of_one_le q (by omega) Dz, hsub1, hDx0, hDz0]
  have hdelta_x : staircaseDelta q (m + 2) Dx = -((m + 2 : ℕ) : ℝ) * (1 - q) ^ (m + 1) * x := by
    simp [Dx, staircaseDelta_apply, hsub1]
  have hdelta_z : staircaseDelta q (m + 2) Dz = 0 := by simp [Dz, staircaseDelta_apply, hsub1]
  have hsplit_Icc : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
    ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  have hnot_mem : m + 1 ∉ Finset.Icc 1 m := by simp
  rw [hsplit_Icc, Finset.sum_insert hnot_mem, Finset.sum_insert hnot_mem]
  have hlow_eq : (∑ j ∈ Finset.Icc 1 m,
      ((m + 2).choose j : ℝ) * staircaseDenDeriv q j Dx * staircaseMomentPoly q (m + 2 - j) Dx) =
      ∑ j ∈ Finset.Icc 1 m, ((m + 2).choose j : ℝ) * staircaseDenDeriv q j Dz *
        staircaseMomentPoly q (m + 2 - j) Dz := by
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rcases Finset.mem_Icc.mp hj with ⟨hj1, hjm⟩
    have hupd : ∀ i < m + 1, Dx i = Dz i := fun i hi ↦ by
      dsimp [Dx, Dz]; rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
    have hden_j : staircaseDenDeriv q j Dx = staircaseDenDeriv q j Dz := by
      simp only [staircaseDenDeriv_apply]
      split_ifs with hj0 hj_one
      · rw [hupd 0 (by omega)]
      · subst hj_one; rw [hupd 0 (by omega), hupd 1 (by omega)]
      · rw [hupd j (by omega), hupd (j - 1) (by omega)]
    rw [hden_j, staircaseMomentPoly_congr q (m + 2 - j) (fun i hi ↦ hupd i (by omega))]
  have hden_diff : staircaseDenDeriv q (m + 1) Dx - staircaseDenDeriv q (m + 1) Dz =
      q * (1 - q) ^ (m + 1) * x := by
    rcases eq_or_ne m 0 with rfl | hm0
    · simp only [Dx, Dz, zero_add, staircaseDenDeriv_apply, one_ne_zero, ↓reduceIte,
        Function.update_self, Function.update_of_ne (show (0 : ℕ) ≠ 1 by decide), pow_one]; ring
    · simp only [Dx, Dz, staircaseDenDeriv_apply, show m + 1 ≠ 0 by omega,
        show m + 1 ≠ 1 by omega, ↓reduceIte, Nat.add_sub_cancel, Function.update_self,
        Function.update_of_ne (show m ≠ m + 1 by omega)]; ring
  rw [hlow_eq, show m + 2 - (m + 1) = 1 by omega, Nat.choose_succ_self_right (m + 1),
    staircaseMomentPoly_one q Dx, staircaseMomentPoly_one q Dz, hDx0, hDz0, hdelta_x, hdelta_z]
  set S := ∑ j ∈ Finset.Icc 1 m, ((m + 2).choose j : ℝ) * staircaseDenDeriv q j Dz *
    staircaseMomentPoly q (m + 2 - j) Dz
  have hlin : (1 / (D 0 * q)) * (-((m + 2 : ℕ) : ℝ) * (1 - q) ^ (m + 1) * x -
        (((m + 2 : ℕ) : ℝ) * staircaseDenDeriv q (m + 1) Dx * ((1 - D 0) / (D 0 * q)) + S)) -
      (1 / (D 0 * q)) * (0 -
        (((m + 2 : ℕ) : ℝ) * staircaseDenDeriv q (m + 1) Dz * ((1 - D 0) / (D 0 * q)) + S)) =
      (1 / (D 0 * q)) * (-((m + 2 : ℕ) : ℝ) * (1 - q) ^ (m + 1) * x -
        ((m + 2 : ℕ) : ℝ) * (staircaseDenDeriv q (m + 1) Dx - staircaseDenDeriv q (m + 1) Dz) *
          ((1 - D 0) / (D 0 * q))) := by ring
  rw [hlin, hden_diff]; field_simp [hD0, hq0]; ring

/-- Nonvanishing of the `D_{k - 1}` coefficient `-(k : ℝ) * (1 - q) ^ (k - 1) / (p ^ 2 * q)` for
every `q ∈ (0, 1)`, `p ≠ 0`, and `k ≥ 1`. -/
theorem staircaseMomentPoly_coeff_ne_zero {q p : ℝ} (hq : q ∈ Set.Ioo (0 : ℝ) 1) (hp : p ≠ 0)
    {k : ℕ} (hk : 1 ≤ k) :
    -(k : ℝ) * (1 - q) ^ (k - 1) / (p ^ 2 * q) ≠ 0 := by
  have hk_pos : (0 : ℝ) < k := by exact_mod_cast hk
  have hnum_neg : -(k : ℝ) * (1 - q) ^ (k - 1) < 0 :=
    mul_neg_of_neg_of_pos (neg_lt_zero.mpr hk_pos) (pow_pos (sub_pos.mpr hq.2) _)
  exact (div_neg_of_neg_of_pos hnum_neg (mul_pos (sq_pos_of_ne_zero hp) hq.1)).ne

/-- Power-series expansion of `memJet π q m` on `ℕ`. -/
theorem memJet_eq_tsum (π : Measure ℕ) [IsFiniteMeasure π]
    {q : ℝ} (hq : q ∈ Set.Ioo (0 : ℝ) 1) (m : ℕ) :
    memJet π q m = ∑' t : ℕ, (t.descFactorial m : ℝ) * π.real {t} * (1 - q) ^ (t - m) := by
  have hs_ball : ‖1 - q‖ₑ < (1 : ℝ≥0∞) := by
    rw [← ofReal_norm, Real.norm_eq_abs, ENNReal.ofReal_lt_one, abs_of_pos (sub_pos.mpr hq.2)]
    linarith [hq.1]
  rw [memJet_apply,
    (hasFPowerSeriesOnBall_pgf π).iteratedDeriv_eq_tsum_descFactorial_mul_pow hs_ball m]

private lemma summable_memJet_series (π : Measure ℕ) [IsFiniteMeasure π]
    {q : ℝ} (hq : q ∈ Set.Ioo (0 : ℝ) 1) (m : ℕ) :
    Summable (fun t : ℕ ↦ (t.descFactorial m : ℝ) * π.real {t} * (1 - q) ^ (t - m)) := by
  have hs_pos : 0 < 1 - q := sub_pos.mpr hq.2
  have hs_norm : ‖1 - q‖ < 1 := by rw [Real.norm_eq_abs, abs_of_pos hs_pos]; linarith [hq.1]
  refine ((summable_pow_mul_geometric_of_norm_lt_one m hs_norm).mul_left
    (π.real Set.univ / (1 - q) ^ m)).of_nonneg_of_le (fun t ↦ by positivity) (fun t ↦ ?_)
  by_cases htm : m ≤ t
  · have hpow : (1 - q) ^ (t - m) = (1 - q) ^ t / (1 - q) ^ m := by
      rw [eq_div_iff (pow_ne_zero m hs_pos.ne'), ← pow_add, Nat.sub_add_cancel htm]
    have hdesc : (t.descFactorial m : ℝ) ≤ (t : ℝ) ^ m := mod_cast t.descFactorial_le_pow m
    have hpi : π.real {t} ≤ π.real Set.univ := measureReal_mono (Set.subset_univ _)
    rw [hpow, mul_div_assoc', div_le_iff₀ (pow_pos hs_pos m)]
    calc
      (t.descFactorial m : ℝ) * π.real {t} * (1 - q) ^ t
          ≤ (t : ℝ) ^ m * π.real Set.univ * (1 - q) ^ t := by gcongr
      _ = π.real Set.univ / (1 - q) ^ m * ((t : ℝ) ^ m * (1 - q) ^ t) * (1 - q) ^ m := by
          field_simp [pow_ne_zero m hs_pos.ne']
  · rw [Nat.descFactorial_eq_zero_iff_lt.mpr (lt_of_not_ge htm), Nat.cast_zero, zero_mul, zero_mul]
    positivity

/-- Positivity of `D_m = g^{(m)}(1 - q)` whenever `π (Set.Ici m) > 0`. -/
theorem memJet_pos_of_measure_Ici_pos {π : Measure ℕ} [IsFiniteMeasure π]
    {q : ℝ} (hq : q ∈ Set.Ioo (0 : ℝ) 1) {m : ℕ} (hpos : 0 < π (Set.Ici m)) :
    0 < memJet π q m := by
  have hs_pos : 0 < 1 - q := sub_pos.mpr hq.2
  have hex : ∃ t ≥ m, 0 < π.real {t} := by
    by_contra! hall
    have hzero : ∀ t ∈ Set.Ici m, π {t} = 0 := fun t ht ↦
      (measureReal_eq_zero_iff (h := measure_ne_top π {t})).mp
        (le_antisymm (hall t (Set.mem_Ici.mp ht)) measureReal_nonneg)
    have hcov : Set.Ici m = ⋃ t : {x : ℕ // x ∈ Set.Ici m}, ({t.1} : Set ℕ) := by ext x; simp
    have hnull : π (Set.Ici m) = 0 := by
      rw [hcov, measure_iUnion (fun i j hij ↦ by simp [Subtype.ext_iff.not.mp hij])
        (fun _ ↦ measurableSet_singleton _)]; simp [hzero]
    exact hpos.ne' hnull
  obtain ⟨t, htm, ht_pos⟩ := hex
  rw [memJet_eq_tsum π hq m]
  refine (summable_memJet_series π hq m).tsum_pos (fun n ↦ by positivity) t ?_
  exact mul_pos (mul_pos (mod_cast Nat.descFactorial_pos.mpr htm) ht_pos) (pow_pos hs_pos _)

/-- Proposition 2.10(ii): whenever `P(T_0 ≥ k) > 0` for `k ≥ 1`, the jet
derivative `D_{k - 1} = memJet π q (k - 1)` is strictly positive. -/
theorem memJet_pred_pos_of_measure_Ici_pos {π : Measure ℕ} [IsFiniteMeasure π]
    {q : ℝ} (hq : q ∈ Set.Ioo (0 : ℝ) 1) {k : ℕ} (hpos : 0 < π (Set.Ici k)) :
    0 < memJet π q (k - 1) :=
  memJet_pos_of_measure_Ici_pos hq
    (hpos.trans_le (measure_mono fun _ ht ↦ (Nat.sub_le k 1).trans ht))

/-- Proposition 2.10(iii): for any positive-integer probability law `π` with
unbounded support (`∀ k, 0 < π (Set.Ici k)`), every jet derivative `D_m` is strictly positive and
every moment level `k ≥ 2` has a strictly nonzero `D_{k - 1}` contribution in the moment
recursion. -/
theorem strict_staircase_of_unbounded_support {π : Measure ℕ} [IsProbabilityMeasure π]
    (hπ0 : π {0} = 0) {q : ℝ} (hq : q ∈ Set.Ioo (0 : ℝ) 1) (hunb : ∀ k : ℕ, 0 < π (Set.Ici k)) :
    (∀ m : ℕ, 0 < memJet π q m) ∧ (∀ k ≥ 2, memFactorialMoment π q k -
      staircaseMomentPoly q k (Function.update (memJet π q) (k - 1) 0) ≠ 0) := by
  refine ⟨fun m ↦ memJet_pos_of_measure_Ici_pos hq (hunb m), fun k hk ↦ ?_⟩
  have hp : memSuccessProb π q ≠ 0 := (memSuccessProb_pos hπ0 hq).ne'
  rw [memFactorialMoment_eq_staircaseMomentPoly hπ0 hq k]
  nth_rw 1 [(Function.update_eq_self (k - 1) (memJet π q)).symm]
  rw [staircaseMomentPoly_update_pred hq.1.ne' hk (by rwa [memJet_zero]) (memJet π q (k - 1)),
    memJet_zero]
  exact mul_ne_zero (staircaseMomentPoly_coeff_ne_zero hq hp (by omega))
    (memJet_pred_pos_of_measure_Ici_pos hq (hunb k)).ne'

end Papers.arxiv_2609_16566
