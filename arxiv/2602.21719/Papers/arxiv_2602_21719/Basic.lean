module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jouni J. Takalo, "Prime-Weighted
   Interference Patterns Inspired by the Euler Product", arXiv:2602.21719,
   https://arxiv.org/abs/2602.21719. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.NumberTheory.PrimeCounting

/-!
# Prime-Weighted Interference Model: Core Definitions and Crossing API

This module formalizes the foundational definitions, regularity properties, exact derivatives,
and local crossing criterion for the finite prime-weighted oscillatory model of Jouni J. Takalo,
*Prime-Weighted Interference Patterns Inspired by the Euler Product* (`arXiv:2602.21719`),
under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2602_21719.rawPrimeCosSignal`: the finite prime-weighted cosine superposition
  `S_{P,x}(t) = ∑ p ≤ P, p ^ (-x) * cos (t * log p)`.
* `Papers.arxiv_2602_21719.rawPrimeCosSignalSlope`: the exact time derivative `S'_{P,x}(t)`.
* `Papers.arxiv_2602_21719.phaseReferencedSignal`: the phase-referenced variant
  `W_{N,x}(t) = 2 * ∑ p ≤ N, p ^ (-x) * cos (θ t - t * log p)`.
* `Papers.arxiv_2602_21719.IsZeroLikeCrossing`: a point `t₀` where a signal vanishes with
  nonzero derivative, together with strict local sign-change theorems.
* `Papers.arxiv_2602_21719.sqAmplitudeBudget`: the squared-amplitude budget `B_P(x)`.
* `Papers.arxiv_2602_21719.rmsSlopeSq`: the quasi-random mean-square slope expression.

## Source correspondence

* Definition 1 (`rawPrimeCosSignal`), Definition 2 (`phaseReferencedSignal`), and Remark 1
  (`phaseReferencedSignal_zero_phase`, `rawPrimeCosSignal_neg`):
  `Manuscript_1.tex`, Section 2.
* Definition 3 (`IsZeroLikeCrossing`) and local sign-change characterization
  (`IsZeroLikeCrossing.exists_strict_sign_change`):
  `Manuscript_1.tex`, Section 2.
* Squared-amplitude budget `B_P(x)` (`sqAmplitudeBudget`):
  `Manuscript_1.tex`, Section 4.
* Time derivative `S'_{P,x}(t)` (`hasDerivAt_rawPrimeCosSignal`, `rawPrimeCosSignalSlope`) and
  RMS slope square (`rmsSlopeSq`):
  `Manuscript_1.tex`, Section 5.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Finset
open scoped Topology

namespace Papers.arxiv_2602_21719

section RawSignal

/-- The raw prime cosine signal `S_{P,x}(t) = ∑_{p ≤ P} p ^ (-x) * cos (t * log p)` for prime
cutoff `P` and weight exponent `x`. -/
noncomputable def rawPrimeCosSignal (P x t : ℝ) : ℝ :=
  ∑ p ∈ Nat.primesLE ⌊P⌋₊, (p : ℝ) ^ (-x) * Real.cos (t * Real.log (p : ℝ))

/-- Definitional unfolding of `rawPrimeCosSignal`. -/
theorem rawPrimeCosSignal_def (P x t : ℝ) :
    rawPrimeCosSignal P x t =
      ∑ p ∈ Nat.primesLE ⌊P⌋₊, (p : ℝ) ^ (-x) * Real.cos (t * Real.log (p : ℝ)) :=
  rfl

/-- At a natural-number cutoff, `rawPrimeCosSignal` sums over `Nat.primesLE n`. -/
@[simp]
theorem rawPrimeCosSignal_natCast (n : ℕ) (x t : ℝ) :
    rawPrimeCosSignal (n : ℝ) x t =
      ∑ p ∈ Nat.primesLE n, (p : ℝ) ^ (-x) * Real.cos (t * Real.log (p : ℝ)) := by
  rw [rawPrimeCosSignal, Nat.floor_natCast]

private lemma primesLE_floor_eq_empty_of_lt_two {P : ℝ} (hP : P < 2) :
    Nat.primesLE ⌊P⌋₊ = ∅ := by
  have hfloor : ⌊P⌋₊ ≤ 1 := by
    have hlt : ⌊P⌋₊ < 2 := (Nat.floor_lt' (by norm_num)).2 (by norm_num; exact hP)
    omega
  rw [Finset.eq_empty_iff_forall_notMem]
  intro p hp
  have hle := Nat.le_of_mem_primesLE hp
  have hp2 := Nat.two_le_of_mem_primesLE hp
  omega

/-- Below the smallest prime `2`, the raw prime cosine signal vanishes identically. -/
theorem rawPrimeCosSignal_of_lt_two {P : ℝ} (hP : P < 2) (x t : ℝ) :
    rawPrimeCosSignal P x t = 0 := by
  rw [rawPrimeCosSignal, primesLE_floor_eq_empty_of_lt_two hP, Finset.sum_empty]

/-- At time `t = 0`, `rawPrimeCosSignal P x 0` equals the sum of prime weights `p ^ (-x)`. -/
@[simp, grind =]
theorem rawPrimeCosSignal_zero_time (P x : ℝ) :
    rawPrimeCosSignal P x 0 = ∑ p ∈ Nat.primesLE ⌊P⌋₊, (p : ℝ) ^ (-x) := by
  simp [rawPrimeCosSignal]

/-- For cutoff `P ≥ 2`, `rawPrimeCosSignal P x 0` is strictly positive. -/
theorem rawPrimeCosSignal_zero_time_pos {P : ℝ} (hP : 2 ≤ P) (x : ℝ) :
    0 < rawPrimeCosSignal P x 0 := by
  rw [rawPrimeCosSignal_zero_time]
  have h2le : 2 ≤ ⌊P⌋₊ := (Nat.le_floor_iff' (by norm_num)).2 (by norm_num; exact hP)
  have h2mem : 2 ∈ Nat.primesLE ⌊P⌋₊ := Nat.mem_primesLE.mpr ⟨h2le, Nat.prime_two⟩
  exact Finset.sum_pos'
    (fun p hp ↦ Real.rpow_nonneg (Nat.cast_nonneg p) (-x))
    ⟨2, h2mem, Real.rpow_pos_of_pos (by norm_num) (-x)⟩

/-- `rawPrimeCosSignal P x` is an even function of time `t`. -/
@[simp, grind =]
theorem rawPrimeCosSignal_neg (P x t : ℝ) :
    rawPrimeCosSignal P x (-t) = rawPrimeCosSignal P x t := by
  simp [rawPrimeCosSignal]

/-- Triangle-inequality bound `|S_{P,x}(t)| ≤ ∑_{p ≤ P} p ^ (-x)`. -/
theorem abs_rawPrimeCosSignal_le (P x t : ℝ) :
    |rawPrimeCosSignal P x t| ≤ ∑ p ∈ Nat.primesLE ⌊P⌋₊, (p : ℝ) ^ (-x) := by
  rw [rawPrimeCosSignal]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun p _ ↦ ?_)
  rw [abs_mul, abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg p) (-x))]
  exact mul_le_of_le_one_right (Real.rpow_nonneg (Nat.cast_nonneg p) (-x)) (Real.abs_cos_le_one _)

/-- At cutoff `P = 2`, `rawPrimeCosSignal 2 x t` has the single prime mode `p = 2`. -/
theorem rawPrimeCosSignal_two (x t : ℝ) :
    rawPrimeCosSignal 2 x t = (2 : ℝ) ^ (-x) * Real.cos (t * Real.log 2) := by
  have hprimes : Nat.primesLE 2 = {2} := by decide
  rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, rawPrimeCosSignal_natCast, hprimes,
    Finset.sum_singleton, Nat.cast_ofNat]

/-- For fixed cutoff `P` and exponent `x`, `rawPrimeCosSignal P x` is continuous on `ℝ`. -/
theorem continuous_rawPrimeCosSignal (P x : ℝ) : Continuous (rawPrimeCosSignal P x) := by
  rw [show rawPrimeCosSignal P x =
      fun t ↦ ∑ p ∈ Nat.primesLE ⌊P⌋₊, (p : ℝ) ^ (-x) * Real.cos (t * Real.log (p : ℝ)) from rfl]
  refine continuous_finsetSum _ fun p _ ↦ ?_
  exact continuous_const.mul (Real.continuous_cos.comp (continuous_id.mul continuous_const))

/-- For fixed cutoff `P` and exponent `x`, `rawPrimeCosSignal P x` is real-analytic on `ℝ`. -/
theorem analyticOnNhd_rawPrimeCosSignal (P x : ℝ) :
    AnalyticOnNhd ℝ (rawPrimeCosSignal P x) Set.univ := by
  rw [show rawPrimeCosSignal P x =
      fun t ↦ ∑ p ∈ Nat.primesLE ⌊P⌋₊, (p : ℝ) ^ (-x) * Real.cos (t * Real.log (p : ℝ)) from rfl]
  refine Finset.analyticOnNhd_fun_sum _ fun p _ ↦ ?_
  refine analyticOnNhd_const.mul ?_
  exact Real.analyticOnNhd_cos.comp (analyticOnNhd_id.mul analyticOnNhd_const)
    (Set.mapsTo_univ _ _)

/-- For fixed cutoff `P` and exponent `x`, `rawPrimeCosSignal P x` is differentiable on `ℝ`. -/
theorem differentiable_rawPrimeCosSignal (P x : ℝ) : Differentiable ℝ (rawPrimeCosSignal P x) :=
  fun t ↦ (analyticOnNhd_rawPrimeCosSignal P x t (Set.mem_univ t)).differentiableAt

end RawSignal

section Derivative

/-- The exact time derivative `S'_{P,x}(t) = -∑_{p ≤ P} p ^ (-x) * log p * sin (t * log p)`. -/
noncomputable def rawPrimeCosSignalSlope (P x t : ℝ) : ℝ :=
  -∑ p ∈ Nat.primesLE ⌊P⌋₊, (p : ℝ) ^ (-x) * Real.log (p : ℝ) * Real.sin (t * Real.log (p : ℝ))

/-- Definitional unfolding of `rawPrimeCosSignalSlope`. -/
theorem rawPrimeCosSignalSlope_def (P x t : ℝ) :
    rawPrimeCosSignalSlope P x t =
      -∑ p ∈ Nat.primesLE ⌊P⌋₊,
        (p : ℝ) ^ (-x) * Real.log (p : ℝ) * Real.sin (t * Real.log (p : ℝ)) :=
  rfl

/-- Exact pointwise derivative of `rawPrimeCosSignal P x` at `t`. -/
theorem hasDerivAt_rawPrimeCosSignal (P x t : ℝ) :
    HasDerivAt (rawPrimeCosSignal P x) (rawPrimeCosSignalSlope P x t) t := by
  rw [show rawPrimeCosSignal P x =
      fun u ↦ ∑ p ∈ Nat.primesLE ⌊P⌋₊, (p : ℝ) ^ (-x) * Real.cos (u * Real.log (p : ℝ)) from rfl]
  rw [rawPrimeCosSignalSlope, ← Finset.sum_neg_distrib]
  refine HasDerivAt.fun_sum fun p _ ↦ ?_
  have hinner : HasDerivAt (fun u : ℝ ↦ u * Real.log (p : ℝ)) (Real.log (p : ℝ)) t :=
    hasDerivAt_mul_const _
  have hcos : HasDerivAt (fun u : ℝ ↦ Real.cos (u * Real.log (p : ℝ)))
      (-Real.sin (t * Real.log (p : ℝ)) * Real.log (p : ℝ)) t :=
    (Real.hasDerivAt_cos _).comp t hinner
  convert hcos.const_mul ((p : ℝ) ^ (-x)) using 1
  ring

/-- `deriv (rawPrimeCosSignal P x) t` equals `rawPrimeCosSignalSlope P x t`. -/
@[simp, grind =]
theorem deriv_rawPrimeCosSignal (P x t : ℝ) :
    deriv (rawPrimeCosSignal P x) t = rawPrimeCosSignalSlope P x t :=
  (hasDerivAt_rawPrimeCosSignal P x t).deriv

/-- At time `t = 0`, the derivative `rawPrimeCosSignalSlope P x 0` vanishes. -/
@[simp, grind =]
theorem rawPrimeCosSignalSlope_zero_time (P x : ℝ) :
    rawPrimeCosSignalSlope P x 0 = 0 := by
  simp [rawPrimeCosSignalSlope]

/-- For fixed cutoff `P` and exponent `x`, `rawPrimeCosSignalSlope P x` is continuous on `ℝ`. -/
theorem continuous_rawPrimeCosSignalSlope (P x : ℝ) :
    Continuous (rawPrimeCosSignalSlope P x) := by
  rw [show rawPrimeCosSignalSlope P x = fun t ↦
      -∑ p ∈ Nat.primesLE ⌊P⌋₊,
        (p : ℝ) ^ (-x) * Real.log (p : ℝ) * Real.sin (t * Real.log (p : ℝ)) from rfl]
  refine Continuous.neg (continuous_finsetSum _ fun p _ ↦ ?_)
  exact continuous_const.mul (Real.continuous_sin.comp (continuous_id.mul continuous_const))

end Derivative

section PhaseReferenced

/-- The phase-referenced signal `W_{N,x}(t) = 2 * ∑_{p ≤ N} p ^ (-x) * cos (θ t - t * log p)`
with prime cutoff `N`, weight exponent `x`, and phase reference `θ`. -/
noncomputable def phaseReferencedSignal (N x : ℝ) (θ : ℝ → ℝ) (t : ℝ) : ℝ :=
  2 * ∑ p ∈ Nat.primesLE ⌊N⌋₊, (p : ℝ) ^ (-x) * Real.cos (θ t - t * Real.log (p : ℝ))

/-- Definitional unfolding of `phaseReferencedSignal`. -/
theorem phaseReferencedSignal_def (N x : ℝ) (θ : ℝ → ℝ) (t : ℝ) :
    phaseReferencedSignal N x θ t =
      2 * ∑ p ∈ Nat.primesLE ⌊N⌋₊, (p : ℝ) ^ (-x) * Real.cos (θ t - t * Real.log (p : ℝ)) :=
  rfl

/-- Below the smallest prime `2`, the phase-referenced signal vanishes identically. -/
theorem phaseReferencedSignal_of_lt_two {N : ℝ} (hN : N < 2) (x : ℝ) (θ : ℝ → ℝ) (t : ℝ) :
    phaseReferencedSignal N x θ t = 0 := by
  rw [phaseReferencedSignal, primesLE_floor_eq_empty_of_lt_two hN, Finset.sum_empty, mul_zero]

/-- For zero phase reference `0`, `phaseReferencedSignal P x 0 t = 2 * rawPrimeCosSignal P x t`. -/
@[simp, grind =]
theorem phaseReferencedSignal_zero_phase (P x t : ℝ) :
    phaseReferencedSignal P x 0 t = 2 * rawPrimeCosSignal P x t := by
  simp [phaseReferencedSignal, rawPrimeCosSignal]

/-- For constant zero phase reference `fun _ ↦ 0`,
`phaseReferencedSignal P x (fun _ ↦ 0) t = 2 * rawPrimeCosSignal P x t`. -/
theorem phaseReferencedSignal_const_zero (P x t : ℝ) :
    phaseReferencedSignal P x (fun _ ↦ 0) t = 2 * rawPrimeCosSignal P x t :=
  phaseReferencedSignal_zero_phase P x t

/-- Exact pointwise derivative of `phaseReferencedSignal N x θ` assuming `HasDerivAt θ θ' t`. -/
theorem hasDerivAt_phaseReferencedSignal (N x : ℝ) {θ : ℝ → ℝ} {θ' t : ℝ}
    (hθ : HasDerivAt θ θ' t) :
    HasDerivAt (phaseReferencedSignal N x θ)
      (-2 * ∑ p ∈ Nat.primesLE ⌊N⌋₊,
        (p : ℝ) ^ (-x) * (θ' - Real.log (p : ℝ)) * Real.sin (θ t - t * Real.log (p : ℝ)))
      t := by
  rw [show phaseReferencedSignal N x θ =
      fun u ↦ 2 * ∑ p ∈ Nat.primesLE ⌊N⌋₊,
        (p : ℝ) ^ (-x) * Real.cos (θ u - u * Real.log (p : ℝ)) from rfl]
  have hsum : HasDerivAt
      (fun u ↦ ∑ p ∈ Nat.primesLE ⌊N⌋₊,
        (p : ℝ) ^ (-x) * Real.cos (θ u - u * Real.log (p : ℝ)))
      (∑ p ∈ Nat.primesLE ⌊N⌋₊,
        -((p : ℝ) ^ (-x) * (θ' - Real.log (p : ℝ)) * Real.sin (θ t - t * Real.log (p : ℝ))))
      t := by
    refine HasDerivAt.fun_sum fun p _ ↦ ?_
    have harg : HasDerivAt (fun u : ℝ ↦ θ u - u * Real.log (p : ℝ))
        (θ' - Real.log (p : ℝ)) t :=
      hθ.sub (hasDerivAt_mul_const _)
    have hcos : HasDerivAt (fun u : ℝ ↦ Real.cos (θ u - u * Real.log (p : ℝ)))
        (-Real.sin (θ t - t * Real.log (p : ℝ)) * (θ' - Real.log (p : ℝ))) t :=
      (Real.hasDerivAt_cos _).comp t harg
    convert hcos.const_mul ((p : ℝ) ^ (-x)) using 1
    ring
  convert hsum.const_mul 2 using 1
  rw [Finset.sum_neg_distrib]
  ring

end PhaseReferenced

section ZeroLikeCrossing

/-- A zero-like crossing of `f : ℝ → ℝ` at `t₀ : ℝ` is a zero `f t₀ = 0` where `f` has a
nonzero local derivative. -/
def IsZeroLikeCrossing (f : ℝ → ℝ) (t₀ : ℝ) : Prop :=
  f t₀ = 0 ∧ ∃ s : ℝ, s ≠ 0 ∧ HasDerivAt f s t₀

/-- Definitional unfolding of `IsZeroLikeCrossing`. -/
theorem isZeroLikeCrossing_def (f : ℝ → ℝ) (t₀ : ℝ) :
    IsZeroLikeCrossing f t₀ ↔ f t₀ = 0 ∧ ∃ s : ℝ, s ≠ 0 ∧ HasDerivAt f s t₀ :=
  Iff.rfl

/-- Characterization of `IsZeroLikeCrossing f t₀` in terms of `DifferentiableAt` and `deriv`. -/
theorem isZeroLikeCrossing_iff_deriv {f : ℝ → ℝ} {t₀ : ℝ} :
    IsZeroLikeCrossing f t₀ ↔ DifferentiableAt ℝ f t₀ ∧ f t₀ = 0 ∧ deriv f t₀ ≠ 0 := by
  constructor
  · rintro ⟨hf0, s, hs0, hfs⟩
    refine ⟨hfs.differentiableAt, hf0, ?_⟩
    rwa [hfs.deriv]
  · rintro ⟨hdiff, hf0, hderiv⟩
    exact ⟨hf0, deriv f t₀, hderiv, hdiff.hasDerivAt⟩

/-- A point `t₀` is a zero-like crossing of `rawPrimeCosSignal P x` iff the signal vanishes and
its exact slope `rawPrimeCosSignalSlope P x t₀` is nonzero. -/
@[simp, grind =]
theorem isZeroLikeCrossing_rawPrimeCosSignal_iff {P x t₀ : ℝ} :
    IsZeroLikeCrossing (rawPrimeCosSignal P x) t₀ ↔
      rawPrimeCosSignal P x t₀ = 0 ∧ rawPrimeCosSignalSlope P x t₀ ≠ 0 := by
  rw [isZeroLikeCrossing_iff_deriv, deriv_rawPrimeCosSignal]
  exact ⟨fun ⟨_, h0, hs⟩ ↦ ⟨h0, hs⟩,
    fun ⟨h0, hs⟩ ↦ ⟨differentiable_rawPrimeCosSignal P x t₀, h0, hs⟩⟩

/-- Scaling a signal by a nonzero constant preserves zero-like crossings. -/
theorem IsZeroLikeCrossing.const_mul {f : ℝ → ℝ} {t₀ c : ℝ} (hc : c ≠ 0)
    (hf : IsZeroLikeCrossing f t₀) :
    IsZeroLikeCrossing (fun t ↦ c * f t) t₀ := by
  rcases hf with ⟨hf0, s, hs0, hfs⟩
  refine ⟨by simp [hf0], c * s, mul_ne_zero hc hs0, hfs.const_mul c⟩

/-- Zero-like crossings of `phaseReferencedSignal P x 0` coincide with those of
`rawPrimeCosSignal P x`. -/
theorem isZeroLikeCrossing_phaseReferencedSignal_zero_iff {P x t₀ : ℝ} :
    IsZeroLikeCrossing (phaseReferencedSignal P x 0) t₀ ↔
      IsZeroLikeCrossing (rawPrimeCosSignal P x) t₀ := by
  have hfun : phaseReferencedSignal P x 0 = fun t ↦ 2 * rawPrimeCosSignal P x t :=
    funext (phaseReferencedSignal_zero_phase P x)
  rw [hfun]
  constructor
  · intro h
    have hhalf := h.const_mul (c := (2⁻¹ : ℝ)) (by norm_num)
    simpa [← mul_assoc] using hhalf
  · intro h
    exact h.const_mul (c := 2) (by norm_num)

private lemma tendsto_slope_of_isZeroLikeCrossing {f : ℝ → ℝ} {t₀ : ℝ}
    (hf : IsZeroLikeCrossing f t₀) :
    Tendsto (fun t ↦ (t - t₀)⁻¹ * f t) (𝓝[≠] t₀) (𝓝 (deriv f t₀)) := by
  rcases isZeroLikeCrossing_iff_deriv.mp hf with ⟨hdiff, hf0, _⟩
  have hslope := hdiff.hasDerivAt.tendsto_slope
  refine hslope.congr' (Eventually.of_forall fun t ↦ ?_)
  simp [slope_def_field, hf0, div_eq_inv_mul]

/-- At a zero-like crossing with positive derivative, `f` is strictly negative immediately to
the left and strictly positive immediately to the right. -/
theorem IsZeroLikeCrossing.eventually_lt_gt_of_deriv_pos {f : ℝ → ℝ} {t₀ : ℝ}
    (hf : IsZeroLikeCrossing f t₀) (hpos : 0 < deriv f t₀) :
    (∀ᶠ t in 𝓝[<] t₀, f t < 0) ∧ (∀ᶠ t in 𝓝[>] t₀, 0 < f t) := by
  have htend := tendsto_slope_of_isZeroLikeCrossing hf
  have hslope_pos : ∀ᶠ t in 𝓝[≠] t₀, 0 < (t - t₀)⁻¹ * f t :=
    htend.eventually (Ioi_mem_nhds hpos)
  constructor
  · have hleft : ∀ᶠ t in 𝓝[<] t₀, 0 < (t - t₀)⁻¹ * f t :=
      hslope_pos.filter_mono (nhdsLT_le_nhdsNE t₀)
    filter_upwards [hleft, eventually_mem_nhdsWithin] with t hmul (htlt : t < t₀)
    have hneg : t - t₀ < 0 := sub_neg.mpr htlt
    nlinarith [inv_neg''.mpr hneg]
  · have hright : ∀ᶠ t in 𝓝[>] t₀, 0 < (t - t₀)⁻¹ * f t :=
      hslope_pos.filter_mono (nhdsGT_le_nhdsNE t₀)
    filter_upwards [hright, eventually_mem_nhdsWithin] with t hmul (htgt : t₀ < t)
    have hpos_diff : 0 < t - t₀ := sub_pos.mpr htgt
    nlinarith [inv_pos.mpr hpos_diff]

/-- At a zero-like crossing with negative derivative, `f` is strictly positive immediately to
the left and strictly negative immediately to the right. -/
theorem IsZeroLikeCrossing.eventually_gt_lt_of_deriv_neg {f : ℝ → ℝ} {t₀ : ℝ}
    (hf : IsZeroLikeCrossing f t₀) (hneg : deriv f t₀ < 0) :
    (∀ᶠ t in 𝓝[<] t₀, 0 < f t) ∧ (∀ᶠ t in 𝓝[>] t₀, f t < 0) := by
  have htend := tendsto_slope_of_isZeroLikeCrossing hf
  have hslope_neg : ∀ᶠ t in 𝓝[≠] t₀, (t - t₀)⁻¹ * f t < 0 :=
    htend.eventually (Iio_mem_nhds hneg)
  constructor
  · have hleft : ∀ᶠ t in 𝓝[<] t₀, (t - t₀)⁻¹ * f t < 0 :=
      hslope_neg.filter_mono (nhdsLT_le_nhdsNE t₀)
    filter_upwards [hleft, eventually_mem_nhdsWithin] with t hmul (htlt : t < t₀)
    have hneg_diff : t - t₀ < 0 := sub_neg.mpr htlt
    nlinarith [inv_neg''.mpr hneg_diff]
  · have hright : ∀ᶠ t in 𝓝[>] t₀, (t - t₀)⁻¹ * f t < 0 :=
      hslope_neg.filter_mono (nhdsGT_le_nhdsNE t₀)
    filter_upwards [hright, eventually_mem_nhdsWithin] with t hmul (htgt : t₀ < t)
    have hpos_diff : 0 < t - t₀ := sub_pos.mpr htgt
    nlinarith [inv_pos.mpr hpos_diff]

private lemma exists_delta_of_eventually_lt_gt {t₀ : ℝ} {P Q : ℝ → Prop}
    (hL : ∀ᶠ t in 𝓝[<] t₀, P t) (hR : ∀ᶠ t in 𝓝[>] t₀, Q t) :
    ∃ δ > 0, (∀ t ∈ Set.Ioo (t₀ - δ) t₀, P t) ∧ (∀ u ∈ Set.Ioo t₀ (t₀ + δ), Q u) := by
  obtain ⟨a, ha, ha_sub⟩ := mem_nhdsLT_iff_exists_Ioo_subset.mp hL
  obtain ⟨b, hb, hb_sub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hR
  refine ⟨min (t₀ - a) (b - t₀), lt_min (sub_pos.mpr ha) (sub_pos.mpr hb), ?_, ?_⟩
  · intro t ht
    refine ha_sub ⟨?_, ht.2⟩
    linarith [min_le_left (t₀ - a) (b - t₀), ht.1]
  · intro u hu
    refine hb_sub ⟨hu.1, ?_⟩
    linarith [min_le_right (t₀ - a) (b - t₀), hu.2]

/-- Every zero-like crossing induces a strict sign change on a punctured open neighborhood
`(t₀ - δ, t₀) × (t₀, t₀ + δ)`. -/
theorem IsZeroLikeCrossing.exists_strict_sign_change {f : ℝ → ℝ} {t₀ : ℝ}
    (hf : IsZeroLikeCrossing f t₀) :
    ∃ δ > 0, (∀ t ∈ Set.Ioo (t₀ - δ) t₀, ∀ u ∈ Set.Ioo t₀ (t₀ + δ), f t * f u < 0) := by
  have hne : deriv f t₀ ≠ 0 := (isZeroLikeCrossing_iff_deriv.mp hf).2.2
  rcases hne.lt_or_gt with hneg | hpos
  · obtain ⟨hL, hR⟩ := hf.eventually_gt_lt_of_deriv_neg hneg
    obtain ⟨δ, hδ, hP, hQ⟩ := exists_delta_of_eventually_lt_gt hL hR
    exact ⟨δ, hδ, fun t ht u hu ↦ mul_neg_of_pos_of_neg (hP t ht) (hQ u hu)⟩
  · obtain ⟨hL, hR⟩ := hf.eventually_lt_gt_of_deriv_pos hpos
    obtain ⟨δ, hδ, hP, hQ⟩ := exists_delta_of_eventually_lt_gt hL hR
    exact ⟨δ, hδ, fun t ht u hu ↦ mul_neg_of_neg_of_pos (hP t ht) (hQ u hu)⟩

end ZeroLikeCrossing

section BudgetsAndRmsSlope

/-- The squared-amplitude budget `B_P(x) = ∑_{p ≤ P} p ^ (-2x)` for prime cutoff `P` and
weight exponent `x`. -/
noncomputable def sqAmplitudeBudget (P x : ℝ) : ℝ :=
  ∑ p ∈ Nat.primesLE ⌊P⌋₊, (p : ℝ) ^ (-(2 * x))

/-- Definitional unfolding of `sqAmplitudeBudget`. -/
theorem sqAmplitudeBudget_def (P x : ℝ) :
    sqAmplitudeBudget P x = ∑ p ∈ Nat.primesLE ⌊P⌋₊, (p : ℝ) ^ (-(2 * x)) :=
  rfl

/-- `sqAmplitudeBudget P x` coincides with the raw cosine signal at exponent `2 * x` and time
`t = 0`. -/
theorem sqAmplitudeBudget_eq_rawPrimeCosSignal_zero (P x : ℝ) :
    sqAmplitudeBudget P x = rawPrimeCosSignal P (2 * x) 0 := by
  rw [sqAmplitudeBudget, rawPrimeCosSignal_zero_time]

/-- Below the smallest prime `2`, `sqAmplitudeBudget P x` equals `0`. -/
theorem sqAmplitudeBudget_of_lt_two {P : ℝ} (hP : P < 2) (x : ℝ) :
    sqAmplitudeBudget P x = 0 := by
  rw [sqAmplitudeBudget_eq_rawPrimeCosSignal_zero, rawPrimeCosSignal_of_lt_two hP]

/-- `sqAmplitudeBudget P x` is always nonnegative. -/
theorem sqAmplitudeBudget_nonneg (P x : ℝ) : 0 ≤ sqAmplitudeBudget P x :=
  Finset.sum_nonneg fun p _ ↦ Real.rpow_nonneg (Nat.cast_nonneg p) (-(2 * x))

/-- For cutoff `P ≥ 2`, `sqAmplitudeBudget P x` is strictly positive. -/
theorem sqAmplitudeBudget_pos {P : ℝ} (hP : 2 ≤ P) (x : ℝ) :
    0 < sqAmplitudeBudget P x := by
  rw [sqAmplitudeBudget_eq_rawPrimeCosSignal_zero]
  exact rawPrimeCosSignal_zero_time_pos hP (2 * x)

/-- For fixed exponent `x`, `sqAmplitudeBudget · x` is monotone in the cutoff `P`. -/
theorem sqAmplitudeBudget_mono_cutoff (x : ℝ) : Monotone (fun P ↦ sqAmplitudeBudget P x) := by
  intro P Q hPQ
  refine Finset.sum_le_sum_of_subset_of_nonneg (Nat.primesLE_mono (Nat.floor_mono hPQ)) ?_
  intro p _ _
  exact Real.rpow_nonneg (Nat.cast_nonneg p) (-(2 * x))

/-- The quasi-random mean-square slope `(1 / 2) * ∑_{p ≤ P} p ^ (-2x) * (log p) ^ 2`
for prime cutoff `P` and weight exponent `x`. -/
noncomputable def rmsSlopeSq (P x : ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∑ p ∈ Nat.primesLE ⌊P⌋₊, (p : ℝ) ^ (-(2 * x)) * (Real.log (p : ℝ)) ^ 2

/-- Definitional unfolding of `rmsSlopeSq`. -/
theorem rmsSlopeSq_def (P x : ℝ) :
    rmsSlopeSq P x =
      (1 / 2 : ℝ) * ∑ p ∈ Nat.primesLE ⌊P⌋₊, (p : ℝ) ^ (-(2 * x)) * (Real.log (p : ℝ)) ^ 2 :=
  rfl

/-- Below the smallest prime `2`, `rmsSlopeSq P x` equals `0`. -/
theorem rmsSlopeSq_of_lt_two {P : ℝ} (hP : P < 2) (x : ℝ) : rmsSlopeSq P x = 0 := by
  rw [rmsSlopeSq, primesLE_floor_eq_empty_of_lt_two hP, Finset.sum_empty, mul_zero]

/-- `rmsSlopeSq P x` is always nonnegative. -/
theorem rmsSlopeSq_nonneg (P x : ℝ) : 0 ≤ rmsSlopeSq P x := by
  refine mul_nonneg (by norm_num) (Finset.sum_nonneg fun p _ ↦ ?_)
  exact mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg p) (-(2 * x))) (sq_nonneg _)

/-- For cutoff `P ≥ 2`, `rmsSlopeSq P x` is strictly positive. -/
theorem rmsSlopeSq_pos {P : ℝ} (hP : 2 ≤ P) (x : ℝ) : 0 < rmsSlopeSq P x := by
  have h2le : 2 ≤ ⌊P⌋₊ := (Nat.le_floor_iff' (by norm_num)).2 (by norm_num; exact hP)
  have h2mem : 2 ∈ Nat.primesLE ⌊P⌋₊ := Nat.mem_primesLE.mpr ⟨h2le, Nat.prime_two⟩
  refine mul_pos (by norm_num) (Finset.sum_pos' ?_ ⟨2, h2mem, ?_⟩)
  · intro p _
    exact mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg p) (-(2 * x))) (sq_nonneg _)
  · exact mul_pos (Real.rpow_pos_of_pos (by norm_num) (-(2 * x)))
      (sq_pos_of_pos (Real.log_pos (by norm_num)))

/-- For fixed exponent `x`, `rmsSlopeSq · x` is monotone in the cutoff `P`. -/
theorem rmsSlopeSq_mono_cutoff (x : ℝ) : Monotone (fun P ↦ rmsSlopeSq P x) := by
  intro P Q hPQ
  refine mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum_of_subset_of_nonneg (Nat.primesLE_mono (Nat.floor_mono hPQ)) ?_)
    (by norm_num)
  intro p _ _
  exact mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg p) (-(2 * x))) (sq_nonneg _)

end BudgetsAndRmsSlope

end Papers.arxiv_2602_21719
