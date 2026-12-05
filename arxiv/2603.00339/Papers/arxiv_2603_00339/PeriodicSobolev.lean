module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jamel Benameur, Chokri Elhechmi, Gmar
   Benhenda, "Laplace problem with an exponential nonlinear boundary condition",
   arXiv:2603.00339, https://arxiv.org/abs/2603.00339. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2603.00339/README.md.
-/

public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
public import TauCeti.Analysis.Sobolev.Circle.Lp

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import TauCeti.Analysis.Fourier.Uniqueness

/-!
# Periodic Sobolev Spaces and Explicit Embedding Constants

This module formalizes Appendix C of *Laplace problem with an exponential nonlinear boundary
condition* (Jamel Benameur, Chokri Elhechmi, and Gmar Benhenda, `arXiv:2603.00339`), under
standard Lean axioms only.

## Main definitions and results

* `sum_rpow_neg_le`: Lemma C.1 (`\label{lem1}`), bounding `∑_{k=1}^N k^{-θ}` for `θ ∈ (0, 1)`.
* `Lp2Pi`, `lp2PiIncl`, `fourierTransformL2`, `dense_trigPolySubmodule`,
  `fourierCoeff_lp2Pi_one_injective`, `tendsto_fourierCoeff_lp2Pi_one`: Definition C.1 and
  Remark C.1 for `L^p_{2π}` on `AddCircle (2 * π)` with normalized Haar probability measure.
* `PeriodicSobolev2Pi`, `hasSum_norm_sq_periodicSobolev2Pi`, `inner_periodicSobolev2Pi_eq_tsum`,
  `completeSpace_periodicSobolev2Pi`, `periodicSobolev2PiIncl`,
  `dense_trigPoly_periodicSobolev2Pi`: Definition C.2 and Proposition C.1 for `H^s_{2π}`.
* `periodicSobC1`, `periodicSobC2`, `tildeRConst`, `periodicSobolev2Pi_memLp_and_eLpNorm_le`,
  `periodicSobolev2PiToLp`, `opNorm_periodicSobolev2PiToLp_le`: Proposition C.2
  (`\label{th:ineg-sob72}`), the periodic Sobolev embedding `H^s_{2π} ↪ L^p_{2π}` for `p > 2`
  and `1 / p + s = 1 / 2` with explicit universal constants via low/high frequency splitting.
* `periodicSobolev2Pi_half_memLp_and_eLpNorm_le`, `periodicSobolev2Pi_half_memLp_and_norm_le`,
  `periodicSobolev2PiHalfToLp`: Remark C.2, embedding `H^{1/2}_{2π} ↪ L^p_{2π}` for `p ≥ 2`.
-/

public section

noncomputable section

open Filter MeasureTheory Topology
open scoped ENNReal InnerProductSpace Real

namespace Papers.arxiv_2603_00339

local instance instFactTwoPiPos : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩

/-! ### Section 1: Power-Sum Inequality (Lemma C.1) -/

private theorem rpow_neg_le_sub_div {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) {n : ℕ} (hn : 1 ≤ n) :
    ((n + 1 : ℕ) : ℝ) ^ (-θ) ≤
      (((n + 1 : ℕ) : ℝ) ^ (1 - θ) - (n : ℝ) ^ (1 - θ)) / (1 - θ) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hle : (n : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by push_cast; linarith
  have hmono : ∫ _ in (n : ℝ)..((n + 1 : ℕ) : ℝ), ((n + 1 : ℕ) : ℝ) ^ (-θ) ≤
      ∫ t in (n : ℝ)..((n + 1 : ℕ) : ℝ), t ^ (-θ) :=
    intervalIntegral.integral_mono_on hle intervalIntegrable_const
      (intervalIntegral.intervalIntegrable_rpow' (by linarith)) fun t ht ↦
      Real.rpow_le_rpow_of_nonpos (lt_of_lt_of_le hn_pos ht.1) ht.2 (by linarith)
  rw [intervalIntegral.integral_const, smul_eq_mul,
    show ((n + 1 : ℕ) : ℝ) - (n : ℝ) = 1 by push_cast; ring, one_mul,
    integral_rpow (Or.inl (by linarith)), show -θ + 1 = 1 - θ by ring] at hmono
  exact hmono

/-- **Lemma C.1** (`\label{lem1}`): For `θ ∈ (0, 1)` and `N ≥ 1`,
`∑_{k=1}^N k^{-θ} ≤ 1 + N^{1 - θ} / (1 - θ) ≤ 2 N^{1 - θ} / (1 - θ)`. -/
theorem sum_rpow_neg_le {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) {N : ℕ} (hN : 1 ≤ N) :
    (∑ k ∈ Finset.Icc 1 N, (k : ℝ) ^ (-θ)) ≤ 1 + (N : ℝ) ^ (1 - θ) / (1 - θ) ∧
      1 + (N : ℝ) ^ (1 - θ) / (1 - θ) ≤ 2 * (N : ℝ) ^ (1 - θ) / (1 - θ) := by
  have h1θ : 0 < 1 - θ := sub_pos.mpr hθ1
  have hsharp : ∑ k ∈ Finset.Icc 1 N, (k : ℝ) ^ (-θ) ≤
      1 + ((N : ℝ) ^ (1 - θ) - 1) / (1 - θ) := by
    induction N, hN using Nat.le_induction with
    | base => simp
    | succ n hn ih =>
      rw [Finset.sum_Icc_succ_top (by omega)]
      have hstep := rpow_neg_le_sub_div hθ0 hθ1 hn
      have hcomb : ((n : ℝ) ^ (1 - θ) - 1) / (1 - θ) +
          (((n + 1 : ℕ) : ℝ) ^ (1 - θ) - (n : ℝ) ^ (1 - θ)) / (1 - θ) =
          (((n + 1 : ℕ) : ℝ) ^ (1 - θ) - 1) / (1 - θ) := by ring
      linarith
  have hfirst : ∑ k ∈ Finset.Icc 1 N, (k : ℝ) ^ (-θ) ≤ 1 + (N : ℝ) ^ (1 - θ) / (1 - θ) :=
    le_trans hsharp (add_le_add_right (div_le_div_of_nonneg_right (by linarith) h1θ.le) 1)
  have hsecond : 1 + (N : ℝ) ^ (1 - θ) / (1 - θ) ≤ 2 * (N : ℝ) ^ (1 - θ) / (1 - θ) := by
    have hrpow_ge : (1 : ℝ) ≤ (N : ℝ) ^ (1 - θ) :=
      Real.one_le_rpow (by exact_mod_cast hN) h1θ.le
    have h1 : 1 ≤ (N : ℝ) ^ (1 - θ) / (1 - θ) := (le_div_iff₀ h1θ).mpr (by linarith)
    linarith [show 2 * (N : ℝ) ^ (1 - θ) / (1 - θ) =
      (N : ℝ) ^ (1 - θ) / (1 - θ) + (N : ℝ) ^ (1 - θ) / (1 - θ) by ring]
  exact ⟨hfirst, hsecond⟩

/-! ### Section 2: Periodic Lebesgue Spaces `L^p_{2π}` (Definition C.1 & Remark C.1) -/

/-- The periodic Lebesgue space `L^p_{2π}` on `AddCircle (2 * π)` with normalized Haar
probability measure `(2π)⁻¹ dt`. -/
abbrev Lp2Pi (p : ℝ≥0∞) :=
  MeasureTheory.Lp ℂ p (AddCircle.haarAddCircle (T := 2 * Real.pi))

/-- **Remark C.1(1)**: `L^p_{2π}` is complete for every `1 ≤ p ≤ ∞`. -/
theorem completeSpace_lp2Pi (p : ℝ≥0∞) [Fact (1 ≤ p)] : CompleteSpace (Lp2Pi p) :=
  inferInstance

/-- **Remark C.1(3)** (seminorm level): For `p ≤ q`, the Haar `L^p` seminorm is bounded by the
`L^q` seminorm. -/
theorem eLpNorm_haarAddCircle_le_of_le {p q : ℝ≥0∞} (hpq : p ≤ q)
    (f : AddCircle (2 * Real.pi) → ℂ) :
    eLpNorm f p (AddCircle.haarAddCircle (T := 2 * Real.pi)) ≤
      eLpNorm f q (AddCircle.haarAddCircle (T := 2 * Real.pi)) :=
  eLpNorm_le_eLpNorm_of_exponent_le hpq

/-- **Remark C.1(3)**: Continuous linear inclusion `L^q_{2π} ↪ L^p_{2π}` for `1 ≤ p ≤ q ≤ ∞`. -/
def lp2PiIncl {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] (hpq : p ≤ q) :
    Lp2Pi q →L[ℂ] Lp2Pi p :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ ((Lp.memLp f).mono_exponent hpq).toLp f
      map_add' := fun f g ↦ Lp.ext <|
        (MemLp.coeFn_toLp _).trans <| (Lp.coeFn_add f g).trans <|
          ((MemLp.coeFn_toLp _).symm.add (MemLp.coeFn_toLp _).symm).trans (Lp.coeFn_add _ _).symm
      map_smul' := fun c f ↦ Lp.ext <|
        (MemLp.coeFn_toLp _).trans <| (Lp.coeFn_smul c f).trans <|
          ((MemLp.coeFn_toLp _).symm.const_smul c).trans (Lp.coeFn_smul c _).symm }
    1
    (fun f ↦ by
      rw [one_mul, LinearMap.coe_mk, AddHom.coe_mk, Lp.norm_def, Lp.norm_def]
      refine ENNReal.toReal_mono (Lp.eLpNorm_ne_top f) ?_
      rw [eLpNorm_congr_ae (MemLp.coeFn_toLp ((Lp.memLp f).mono_exponent hpq))]
      exact eLpNorm_le_eLpNorm_of_exponent_le hpq)

/-- The inclusion `lp2PiIncl` preserves functions almost everywhere. -/
theorem lp2PiIncl_ae_eq {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] (hpq : p ≤ q)
    (f : Lp2Pi q) :
    (lp2PiIncl hpq f : AddCircle (2 * Real.pi) → ℂ) =ᵐ[AddCircle.haarAddCircle] f :=
  MemLp.coeFn_toLp ((Lp.memLp f).mono_exponent hpq)

/-- **Remark C.1(3)** (norm bound): `‖f‖_{L^p_{2π}} ≤ ‖f‖_{L^q_{2π}}` for `1 ≤ p ≤ q ≤ ∞`. -/
theorem norm_lp2PiIncl_le {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] (hpq : p ≤ q)
    (f : Lp2Pi q) :
    ‖lp2PiIncl hpq f‖ ≤ ‖f‖ :=
  (ContinuousLinearMap.le_opNorm _ f).trans <|
    (mul_le_mul_of_nonneg_right (LinearMap.mkContinuous_norm_le _ zero_le_one _)
      (norm_nonneg f)).trans_eq (one_mul _)

/-- The submodule of trigonometric polynomials in `L^p_{2π}`. -/
def trigPolySubmodule (p : ℝ≥0∞) [Fact (1 ≤ p)] : Submodule ℂ (Lp2Pi p) :=
  Submodule.span ℂ (Set.range (fourierLp (T := 2 * Real.pi) p))

theorem trigPolySubmodule_def (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    trigPolySubmodule p = Submodule.span ℂ (Set.range (fourierLp (T := 2 * Real.pi) p)) :=
  (rfl)

/-- **Remark C.1(4)**: Every Fourier mode `x ↦ e^{inx}` is `C^∞` on `ℝ`. -/
theorem contDiff_fourier_twoPi (n : ℤ) :
    ContDiff ℝ (⊤ : ℕ∞)
      (fun x : ℝ ↦ fourier (T := 2 * Real.pi) n (x : AddCircle (2 * Real.pi))) := by
  have hfun : (fun x : ℝ ↦ fourier (T := 2 * Real.pi) n (x : AddCircle (2 * Real.pi))) =
      fun x : ℝ ↦ Complex.exp ((Complex.I * (n : ℂ)) * (x : ℂ)) := by
    ext x
    rw [fourier_coe_apply]
    congr 1
    have hpi : (2 * Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.two_pi_pos.ne'
    field_simp [hpi]; push_cast; ring
  rw [hfun]
  exact Complex.contDiff_exp.comp (contDiff_const.mul Complex.ofRealCLM.contDiff)

/-- **Remark C.1(5)**: Trigonometric polynomials are dense in `L^p_{2π}` for `1 ≤ p < ∞`. -/
theorem dense_trigPolySubmodule {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞) :
    (trigPolySubmodule p).topologicalClosure = ⊤ :=
  span_fourierLp_closure_eq_top hp

/-- **Remark C.1(7)**: The Fourier transform `L^2_{2π} ≃ₗᵢ[ℂ] ℓ^2(ℤ)` is unitary. -/
def fourierTransformL2 : Lp2Pi 2 ≃ₗᵢ[ℂ] lp (fun _ : ℤ ↦ ℂ) 2 :=
  fourierBasis.repr

@[simp]
theorem fourierTransformL2_apply (f : Lp2Pi 2) (k : ℤ) :
    fourierTransformL2 f k = fourierCoeff f k :=
  fourierBasis_repr f k

/-- Parseval's identity in `L^2_{2π}`: `∑_{k ∈ ℤ} |f̂(k)|^2 = ‖f‖_{L^2_{2π}}^2`. -/
theorem hasSum_sq_fourierCoeff_lp2Pi (f : Lp2Pi 2) :
    HasSum (fun k : ℤ ↦ ‖fourierCoeff f k‖ ^ 2) (‖f‖ ^ 2) := by
  have h := lp.hasSum_norm (p := 2) (by norm_num) (fourierTransformL2 f)
  simpa only [ENNReal.toReal_ofNat, Real.rpow_two, fourierTransformL2_apply,
    LinearIsometryEquiv.norm_map] using h

/-- **Remark C.1(6)** (injectivity): The Fourier transform on `L^1_{2π}` is injective. -/
theorem fourierCoeff_lp2Pi_one_injective :
    Function.Injective (fun f : Lp2Pi 1 ↦ fourierCoeff (T := 2 * Real.pi) f) :=
  fun f g hfg ↦ Lp.ext <| (L1.integrable_coeFn f).ae_eq_of_forall_fourierCoeff_eq
    (L1.integrable_coeFn g) (fun n ↦ congr_fun hfg n)

private theorem norm_fourierCoeff_le_norm_lp2Pi_one (f : Lp2Pi 1) (k : ℤ) :
    ‖fourierCoeff f k‖ ≤ ‖f‖ := by
  have hnorm : ‖fourierCoeff f k‖ ≤
      ∫ t : AddCircle (2 * Real.pi), ‖f t‖ ∂AddCircle.haarAddCircle := by
    refine (norm_integral_le_integral_norm _).trans_eq <|
      integral_congr_ae (Filter.Eventually.of_forall fun t ↦ ?_)
    dsimp only; rw [norm_smul, fourier_apply, Circle.norm_coe, one_mul]
  simpa only [L1.norm_eq_integral_norm] using hnorm

private theorem trigPoly_one_finite_support {p : Lp2Pi 1} (hp : p ∈ trigPolySubmodule 1) :
    ∃ S : Finset ℤ, ∀ k ∉ S, fourierCoeff p k = 0 := by
  rw [trigPolySubmodule_def] at hp
  induction hp using Submodule.span_induction with
  | mem x hx =>
    rcases hx with ⟨n, rfl⟩
    refine ⟨{n}, fun k hk ↦ ?_⟩
    rw [fourierCoeff_congr_ae (coeFn_fourierLp 1 n), fourierCoeff_fourier,
      Pi.single_eq_of_ne (by simpa using hk)]
  | zero =>
    refine ⟨∅, fun k _ ↦ ?_⟩
    rw [fourierCoeff_congr_ae (Lp.coeFn_zero ℂ 1 AddCircle.haarAddCircle)]; simp [fourierCoeff]
  | add x y _ _ hx hy =>
    rcases hx with ⟨Sx, hSx⟩; rcases hy with ⟨Sy, hSy⟩
    refine ⟨Sx ∪ Sy, fun k hk ↦ ?_⟩
    rw [Finset.mem_union, not_or] at hk
    rw [fourierCoeff_congr_ae (Lp.coeFn_add x y),
      fourierCoeff.add (L1.integrable_coeFn x) (L1.integrable_coeFn y),
      Pi.add_apply, hSx k hk.1, hSy k hk.2, add_zero]
  | smul c x _ hx =>
    rcases hx with ⟨Sx, hSx⟩
    refine ⟨Sx, fun k hk ↦ ?_⟩
    rw [fourierCoeff_congr_ae (Lp.coeFn_smul c x), fourierCoeff.const_smul, hSx k hk, smul_zero]

/-- **Remark C.1(6)** (Riemann–Lebesgue): For `f ∈ L^1_{2π}`, `f̂(k) → 0` as `|k| → ∞`. -/
theorem tendsto_fourierCoeff_lp2Pi_one (f : Lp2Pi 1) :
    Tendsto (fun k : ℤ ↦ fourierCoeff f k) cofinite (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hdense : f ∈ closure (trigPolySubmodule 1 : Set (Lp2Pi 1)) := by
    have : f ∈ (trigPolySubmodule 1).topologicalClosure := by
      rw [dense_trigPolySubmodule (by norm_num)]; trivial
    exact this
  obtain ⟨p, hp_mem, hp_dist⟩ := Metric.mem_closure_iff.mp hdense ε hε
  obtain ⟨S, hS⟩ := trigPoly_one_finite_support hp_mem
  have hfin : {k : ℤ | ¬ k ∉ S}.Finite := by simp
  filter_upwards [eventually_cofinite.mpr hfin] with k hk
  rw [dist_zero_right]
  have hsub : fourierCoeff (f - p) k = fourierCoeff f k := by
    have hadd := congr_fun
      (fourierCoeff.add (L1.integrable_coeFn (f - p)) (L1.integrable_coeFn p)) k
    rw [Pi.add_apply, ← fourierCoeff_congr_ae (Lp.coeFn_add (f - p) p), sub_add_cancel,
      hS k hk, add_zero] at hadd
    exact hadd.symm
  rw [← hsub]
  exact lt_of_le_of_lt (norm_fourierCoeff_le_norm_lp2Pi_one (f - p) k)
    (by simpa [dist_eq_norm] using hp_dist)

/-! ### Section 3: Periodic Sobolev Spaces `H^s_{2π}` (Definition C.2 & Proposition C.1) -/

private theorem one_le_one_add_sq (k : ℤ) : (1 : ℝ) ≤ 1 + (k : ℝ) ^ 2 :=
  le_add_of_nonneg_right (sq_nonneg _)

private theorem one_add_sq_pos (k : ℤ) : (0 : ℝ) < 1 + (k : ℝ) ^ 2 :=
  lt_of_lt_of_le zero_lt_one (one_le_one_add_sq k)

/-- **Definition C.2**: The periodic Sobolev space `H^s_{2π}` of index `s`, consisting of
`f ∈ L^2_{2π}` with `∑_{k ∈ ℤ} (1 + k^2)^s |f̂(k)|^2 < ∞`. -/
structure PeriodicSobolev2Pi (s : ℝ) where
  /-- Underlying `L^2_{2π}` function. -/
  toLp : Lp2Pi 2
  /-- Square-summability of the Sobolev-weighted Fourier coefficients. -/
  summable_weighted :
    Summable (fun k : ℤ ↦ (1 + (k : ℝ) ^ 2) ^ s * ‖fourierCoeff toLp k‖ ^ 2)

@[ext]
theorem PeriodicSobolev2Pi.ext {s : ℝ} {f g : PeriodicSobolev2Pi s}
    (h : f.toLp = g.toLp) : f = g := by
  cases f; cases g; congr

theorem PeriodicSobolev2Pi.toLp_injective (s : ℝ) :
    Function.Injective (PeriodicSobolev2Pi.toLp (s := s)) :=
  fun _ _ h ↦ PeriodicSobolev2Pi.ext h

private theorem fourierCoeff_lp2Pi_two_add (f g : Lp2Pi 2) (k : ℤ) :
    fourierCoeff (f + g) k = fourierCoeff f k + fourierCoeff g k := by
  rw [← fourierTransformL2_apply, map_add, lp.coeFn_add, Pi.add_apply,
    fourierTransformL2_apply, fourierTransformL2_apply]

private theorem fourierCoeff_lp2Pi_two_neg (f : Lp2Pi 2) (k : ℤ) :
    fourierCoeff (-f) k = -fourierCoeff f k := by
  rw [← fourierTransformL2_apply, map_neg, lp.coeFn_neg, Pi.neg_apply, fourierTransformL2_apply]

private theorem fourierCoeff_lp2Pi_two_sub (f g : Lp2Pi 2) (k : ℤ) :
    fourierCoeff (f - g) k = fourierCoeff f k - fourierCoeff g k := by
  rw [← fourierTransformL2_apply, map_sub, lp.coeFn_sub, Pi.sub_apply,
    fourierTransformL2_apply, fourierTransformL2_apply]

private theorem fourierCoeff_lp2Pi_two_smul (c : ℂ) (f : Lp2Pi 2) (k : ℤ) :
    fourierCoeff (c • f) k = c * fourierCoeff f k := by
  rw [← fourierTransformL2_apply, map_smul, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul,
    fourierTransformL2_apply]

private theorem fourierCoeff_lp2Pi_two_zero (k : ℤ) :
    fourierCoeff (0 : Lp2Pi 2) k = 0 := by
  rw [← fourierTransformL2_apply, map_zero, lp.coeFn_zero, Pi.zero_apply]

instance (s : ℝ) : Zero (PeriodicSobolev2Pi s) where
  zero := ⟨0, by
    refine summable_zero.congr fun k ↦ ?_
    change 0 = (1 + (k : ℝ) ^ 2) ^ s * ‖fourierCoeff (0 : Lp2Pi 2) k‖ ^ 2
    rw [fourierCoeff_lp2Pi_two_zero]; simp⟩

instance (s : ℝ) : Add (PeriodicSobolev2Pi s) where
  add f g := ⟨f.toLp + g.toLp, by
    refine Summable.of_nonneg_of_le (fun k ↦ mul_nonneg (Real.rpow_nonneg
      (one_add_sq_pos k).le s) (sq_nonneg _)) (fun k ↦ ?_)
      ((f.summable_weighted.add g.summable_weighted).mul_left 2)
    rw [fourierCoeff_lp2Pi_two_add]
    have hw : 0 ≤ (1 + (k : ℝ) ^ 2) ^ s := Real.rpow_nonneg (one_add_sq_pos k).le s
    have htri := norm_add_le (fourierCoeff f.toLp k) (fourierCoeff g.toLp k)
    have hsq : ‖fourierCoeff f.toLp k + fourierCoeff g.toLp k‖ ^ 2 ≤
        2 * (‖fourierCoeff f.toLp k‖ ^ 2 + ‖fourierCoeff g.toLp k‖ ^ 2) := by
      nlinarith [norm_nonneg (fourierCoeff f.toLp k + fourierCoeff g.toLp k),
        norm_nonneg (fourierCoeff f.toLp k), norm_nonneg (fourierCoeff g.toLp k),
        sq_nonneg (‖fourierCoeff f.toLp k‖ - ‖fourierCoeff g.toLp k‖)]
    exact (mul_le_mul_of_nonneg_left hsq hw).trans_eq (by ring)⟩

instance (s : ℝ) : Neg (PeriodicSobolev2Pi s) where
  neg f := ⟨-f.toLp, by
    refine f.summable_weighted.congr fun k ↦ ?_
    rw [fourierCoeff_lp2Pi_two_neg, norm_neg]⟩

instance (s : ℝ) : Sub (PeriodicSobolev2Pi s) where
  sub f g := ⟨f.toLp - g.toLp, by
    have h := (f + -g).summable_weighted
    refine h.congr fun k ↦ ?_
    change (1 + (k : ℝ) ^ 2) ^ s * ‖fourierCoeff (f.toLp + -g.toLp) k‖ ^ 2 =
      (1 + (k : ℝ) ^ 2) ^ s * ‖fourierCoeff (f.toLp - g.toLp) k‖ ^ 2
    rw [sub_eq_add_neg]⟩

instance (s : ℝ) : SMul ℂ (PeriodicSobolev2Pi s) where
  smul c f := ⟨c • f.toLp, by
    refine (f.summable_weighted.mul_left (‖c‖ ^ 2)).congr fun k ↦ ?_
    rw [fourierCoeff_lp2Pi_two_smul, norm_mul, mul_pow]; ring⟩

instance (s : ℝ) : SMul ℕ (PeriodicSobolev2Pi s) := ⟨fun n f ↦ (n : ℂ) • f⟩

instance (s : ℝ) : SMul ℤ (PeriodicSobolev2Pi s) := ⟨fun z f ↦ (z : ℂ) • f⟩

@[simp] theorem PeriodicSobolev2Pi.toLp_zero (s : ℝ) : (0 : PeriodicSobolev2Pi s).toLp = 0 := (rfl)
@[simp] theorem PeriodicSobolev2Pi.toLp_add {s : ℝ} (f g : PeriodicSobolev2Pi s) :
    (f + g).toLp = f.toLp + g.toLp := (rfl)
@[simp] theorem PeriodicSobolev2Pi.toLp_neg {s : ℝ} (f : PeriodicSobolev2Pi s) :
    (-f).toLp = -f.toLp := (rfl)
@[simp] theorem PeriodicSobolev2Pi.toLp_sub {s : ℝ} (f g : PeriodicSobolev2Pi s) :
    (f - g).toLp = f.toLp - g.toLp := (rfl)
@[simp] theorem PeriodicSobolev2Pi.toLp_smul {s : ℝ} (c : ℂ) (f : PeriodicSobolev2Pi s) :
    (c • f).toLp = c • f.toLp := (rfl)

instance (s : ℝ) : AddCommGroup (PeriodicSobolev2Pi s) :=
  (PeriodicSobolev2Pi.toLp_injective s).addCommGroup _ rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl)
    (fun _ _ ↦ rfl)
    (fun f n ↦ by change (n : ℂ) • f.toLp = n • f.toLp; exact Nat.cast_smul_eq_nsmul ℂ n f.toLp)
    (fun f z ↦ by change (z : ℂ) • f.toLp = z • f.toLp; exact Int.cast_smul_eq_zsmul ℂ z f.toLp)

instance (s : ℝ) : Module ℂ (PeriodicSobolev2Pi s) :=
  (PeriodicSobolev2Pi.toLp_injective s).module ℂ
    ⟨⟨PeriodicSobolev2Pi.toLp, rfl⟩, fun _ _ ↦ rfl⟩ (fun _ _ ↦ rfl)

@[simp]
theorem PeriodicSobolev2Pi.toLp_sum {ι : Type*} {s : ℝ} (S : Finset ι)
    (f : ι → PeriodicSobolev2Pi s) :
    (∑ i ∈ S, f i).toLp = ∑ i ∈ S, (f i).toLp := by
  let L : PeriodicSobolev2Pi s →ₗ[ℂ] Lp2Pi 2 :=
    { toFun := PeriodicSobolev2Pi.toLp, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  exact map_sum L f S

private theorem memℓp_weighted_of_summable {s : ℝ} {c : ℤ → ℂ}
    (hc : Summable (fun k : ℤ ↦ (1 + (k : ℝ) ^ 2) ^ s * ‖c k‖ ^ 2)) :
    Memℓp (fun k : ℤ ↦ ((1 + (k : ℝ) ^ 2) ^ (s / 2) : ℝ) • c k) 2 := by
  rw [memℓp_gen_iff (by norm_num)]
  refine hc.congr fun k ↦ ?_
  have hpos := one_add_sq_pos k
  simp only [ENNReal.toReal_ofNat, Real.rpow_two, norm_smul,
    Real.norm_of_nonneg (Real.rpow_nonneg hpos.le _), mul_pow]
  rw [← Real.rpow_natCast ((1 + (k : ℝ) ^ 2) ^ (s / 2)) 2, ← Real.rpow_mul hpos.le]
  norm_num

/-- The isometric embedding `H^s_{2π} →ₗ[ℂ] ℓ^2(ℤ)` multiplying the `k`-th Fourier coefficient by
`(1 + k^2)^{s/2}`. -/
def periodicSobolev2PiToLp2 (s : ℝ) : PeriodicSobolev2Pi s →ₗ[ℂ] lp (fun _ : ℤ ↦ ℂ) 2 where
  toFun f :=
    ⟨fun k ↦ ((1 + (k : ℝ) ^ 2) ^ (s / 2) : ℝ) • fourierCoeff f.toLp k,
      memℓp_weighted_of_summable f.summable_weighted⟩
  map_add' f g := by
    ext k; simp only [lp.coeFn_add, Pi.add_apply, PeriodicSobolev2Pi.toLp_add]
    exact (fourierCoeff_lp2Pi_two_add f.toLp g.toLp k ▸ smul_add _ _ _)
  map_smul' c f := by
    ext k; simp only [lp.coeFn_smul, Pi.smul_apply, RingHom.id_apply, PeriodicSobolev2Pi.toLp_smul]
    rw [fourierCoeff_lp2Pi_two_smul, Complex.real_smul, Complex.real_smul, smul_eq_mul]; ring

@[simp]
theorem periodicSobolev2PiToLp2_apply (s : ℝ) (f : PeriodicSobolev2Pi s) (k : ℤ) :
    periodicSobolev2PiToLp2 s f k =
      ((1 + (k : ℝ) ^ 2) ^ (s / 2) : ℝ) • fourierCoeff f.toLp k :=
  (rfl)

theorem periodicSobolev2PiToLp2_injective (s : ℝ) :
    Function.Injective (periodicSobolev2PiToLp2 s) := by
  intro f g hfg
  apply PeriodicSobolev2Pi.ext
  apply fourierTransformL2.injective
  ext k
  have hk := congr_arg (fun a : lp (fun _ : ℤ ↦ ℂ) 2 ↦ a k) hfg
  simp only [periodicSobolev2PiToLp2_apply, Complex.real_smul] at hk
  have hw : (((1 + (k : ℝ) ^ 2) ^ (s / 2) : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.rpow_pos_of_pos (one_add_sq_pos k) _).ne'
  simpa only [fourierTransformL2_apply] using mul_left_cancel₀ hw hk

instance (s : ℝ) : NormedAddCommGroup (PeriodicSobolev2Pi s) :=
  NormedAddCommGroup.induced _ _ (periodicSobolev2PiToLp2 s) (periodicSobolev2PiToLp2_injective s)

instance (s : ℝ) : NormedSpace ℂ (PeriodicSobolev2Pi s) :=
  NormedSpace.induced ℂ _ _ (periodicSobolev2PiToLp2 s)

/-- **Proposition C.1(1)** (inner product space structure): `H^s_{2π}` is a complex inner product
space. -/
instance (s : ℝ) : InnerProductSpace ℂ (PeriodicSobolev2Pi s) :=
  InnerProductSpace.induced (periodicSobolev2PiToLp2 s)

@[simp]
theorem norm_periodicSobolev2PiToLp2 (s : ℝ) (f : PeriodicSobolev2Pi s) :
    ‖periodicSobolev2PiToLp2 s f‖ = ‖f‖ :=
  (rfl)

/-- The squared `H^s_{2π}` norm is `∑_{k ∈ ℤ} (1 + k^2)^s |f̂(k)|^2`. -/
theorem hasSum_norm_sq_periodicSobolev2Pi (s : ℝ) (f : PeriodicSobolev2Pi s) :
    HasSum (fun k : ℤ ↦ (1 + (k : ℝ) ^ 2) ^ s * ‖fourierCoeff f.toLp k‖ ^ 2) (‖f‖ ^ 2) := by
  have h := lp.hasSum_norm (p := 2) (by norm_num) (periodicSobolev2PiToLp2 s f)
  simp only [ENNReal.toReal_ofNat, Real.rpow_two, norm_periodicSobolev2PiToLp2] at h
  refine h.congr_fun fun k ↦ ?_
  have hpos := one_add_sq_pos k
  simp only [periodicSobolev2PiToLp2_apply, norm_smul,
    Real.norm_of_nonneg (Real.rpow_nonneg hpos.le _), mul_pow]
  rw [← Real.rpow_natCast ((1 + (k : ℝ) ^ 2) ^ (s / 2)) 2, ← Real.rpow_mul hpos.le]
  norm_num

theorem norm_sq_periodicSobolev2Pi_eq_tsum (s : ℝ) (f : PeriodicSobolev2Pi s) :
    ‖f‖ ^ 2 = ∑' k : ℤ, (1 + (k : ℝ) ^ 2) ^ s * ‖fourierCoeff f.toLp k‖ ^ 2 :=
  (hasSum_norm_sq_periodicSobolev2Pi s f).tsum_eq.symm

/-- The `H^s_{2π}` inner product in terms of Fourier coefficients. -/
theorem inner_periodicSobolev2Pi_eq_tsum (s : ℝ) (f g : PeriodicSobolev2Pi s) :
    ⟪f, g⟫_ℂ = ∑' k : ℤ,
      (((1 + (k : ℝ) ^ 2) ^ s : ℝ) : ℂ) * starRingEnd ℂ (fourierCoeff f.toLp k) *
        fourierCoeff g.toLp k := by
  have hlp := lp.hasSum_inner (𝕜 := ℂ) (periodicSobolev2PiToLp2 s f) (periodicSobolev2PiToLp2 s g)
  have hinner : ⟪periodicSobolev2PiToLp2 s f, periodicSobolev2PiToLp2 s g⟫_ℂ = ⟪f, g⟫_ℂ := rfl
  rw [hinner] at hlp
  have h : HasSum (fun k : ℤ ↦
      (((1 + (k : ℝ) ^ 2) ^ s : ℝ) : ℂ) * starRingEnd ℂ (fourierCoeff f.toLp k) *
        fourierCoeff g.toLp k) ⟪f, g⟫_ℂ := by
    refine hlp.congr_fun fun k ↦ ?_
    have hsq : ((1 + (k : ℝ) ^ 2) ^ (s / 2)) * ((1 + (k : ℝ) ^ 2) ^ (s / 2)) =
        (1 + (k : ℝ) ^ 2) ^ s := by rw [← Real.rpow_add (one_add_sq_pos k), add_halves]
    have hsqC : (((1 + (k : ℝ) ^ 2) ^ (s / 2) : ℝ) : ℂ) *
        (((1 + (k : ℝ) ^ 2) ^ (s / 2) : ℝ) : ℂ) = (((1 + (k : ℝ) ^ 2) ^ s : ℝ) : ℂ) := by
      exact_mod_cast hsq
    rw [periodicSobolev2PiToLp2_apply, periodicSobolev2PiToLp2_apply, ← Complex.coe_smul,
      ← Complex.coe_smul, inner_smul_left, inner_smul_right, Complex.conj_ofReal,
      RCLike.inner_apply, ← hsqC]
    ring
  exact h.tsum_eq.symm

/-- For `s ≥ 0`, `H^s_{2π}` is linearly isometrically equivalent to `ℓ^2(ℤ)`. -/
def periodicSobolev2PiToLp2Equiv {s : ℝ} (hs : 0 ≤ s) :
    PeriodicSobolev2Pi s ≃ₗᵢ[ℂ] lp (fun _ : ℤ ↦ ℂ) 2 :=
  { toLinearEquiv := LinearEquiv.ofBijective (periodicSobolev2PiToLp2 s)
      ⟨periodicSobolev2PiToLp2_injective s, fun a ↦ by
        have ha2 : Summable (fun k : ℤ ↦ ‖a k‖ ^ 2) := by
          simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using
            (memℓp_gen_iff (by norm_num)).mp (lp.memℓp a)
        have ha_mem : Memℓp (fun k : ℤ ↦ ((1 + (k : ℝ) ^ 2) ^ (-s / 2) : ℝ) • a k) 2 := by
          rw [memℓp_gen_iff (by norm_num)]
          refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun k ↦ ?_) ha2
          have hw_le : (1 + (k : ℝ) ^ 2) ^ (-s / 2) ≤ 1 :=
            Real.rpow_le_one_of_one_le_of_nonpos (one_le_one_add_sq k) (by linarith)
          have hw_nn := Real.rpow_nonneg (one_add_sq_pos k).le (-s / 2)
          simp only [ENNReal.toReal_ofNat, Real.rpow_two, norm_smul, Real.norm_of_nonneg hw_nn,
            mul_pow]
          have hsq_le : ((1 + (k : ℝ) ^ 2) ^ (-s / 2)) ^ 2 ≤ 1 := by nlinarith
          nlinarith [sq_nonneg ‖a k‖, hsq_le]
        let g : Lp2Pi 2 := fourierTransformL2.symm ⟨_, ha_mem⟩
        have hg_coeff (k : ℤ) : fourierCoeff g k = ((1 + (k : ℝ) ^ 2) ^ (-s / 2) : ℝ) • a k := by
          rw [← fourierTransformL2_apply, LinearIsometryEquiv.apply_symm_apply]
        have hsumm : Summable (fun k : ℤ ↦ (1 + (k : ℝ) ^ 2) ^ s * ‖fourierCoeff g k‖ ^ 2) := by
          refine ha2.congr fun k ↦ ?_
          have hpos := one_add_sq_pos k
          rw [hg_coeff, norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg hpos.le _), mul_pow,
            ← mul_assoc, ← Real.rpow_natCast ((1 + (k : ℝ) ^ 2) ^ (-s / 2)) 2,
            ← Real.rpow_mul hpos.le, ← Real.rpow_add hpos,
            show s + (-s / 2) * (2 : ℕ) = 0 by push_cast; ring, Real.rpow_zero, one_mul]
        refine ⟨⟨g, hsumm⟩, ?_⟩
        ext k
        simp only [periodicSobolev2PiToLp2_apply, hg_coeff, smul_smul,
          ← Real.rpow_add (one_add_sq_pos k), show s / 2 + -s / 2 = 0 by ring,
          Real.rpow_zero, one_smul]⟩
    norm_map' := norm_periodicSobolev2PiToLp2 s }

/-- **Proposition C.1(1)**: For `s ≥ 0`, `H^s_{2π}` is a Hilbert space. -/
theorem completeSpace_periodicSobolev2Pi {s : ℝ} (hs : 0 ≤ s) :
    CompleteSpace (PeriodicSobolev2Pi s) :=
  (periodicSobolev2PiToLp2Equiv hs).toIsometryEquiv.completeSpace_iff.2 inferInstance

instance instCompleteSpacePeriodicSobolev2Pi {s : ℝ} [hs : Fact (0 ≤ s)] :
    CompleteSpace (PeriodicSobolev2Pi s) :=
  completeSpace_periodicSobolev2Pi hs.out

/-- Isometric identification of `H^0_{2π}` with `TauCeti.CircleSobolev 0 ℂ`. -/
def periodicSobolev2PiZeroEquivCircleSobolev :
    PeriodicSobolev2Pi 0 ≃ₗᵢ[ℂ] TauCeti.CircleSobolev 0 ℂ :=
  (periodicSobolev2PiToLp2Equiv le_rfl).trans TauCeti.CircleSobolev.toℓ2ₗᵢ.symm

/-- **Proposition C.1(2)**: Continuous linear inclusion `H^{s₂}_{2π} ↪ H^{s₁}_{2π}` for
`s₁ ≤ s₂`. -/
def periodicSobolev2PiIncl {s₁ s₂ : ℝ} (hs : s₁ ≤ s₂) :
    PeriodicSobolev2Pi s₂ →L[ℂ] PeriodicSobolev2Pi s₁ :=
  LinearMap.mkContinuous
    { toFun := fun f ↦
        ⟨f.toLp, Summable.of_nonneg_of_le
          (fun k ↦ mul_nonneg (Real.rpow_nonneg (one_add_sq_pos k).le _) (sq_nonneg _))
          (fun k ↦ mul_le_mul_of_nonneg_right
            (Real.rpow_le_rpow_of_exponent_le (one_le_one_add_sq k) hs) (sq_nonneg _))
          f.summable_weighted⟩
      map_add' := fun _ _ ↦ PeriodicSobolev2Pi.ext rfl
      map_smul' := fun _ _ ↦ PeriodicSobolev2Pi.ext rfl }
    1
    (fun f ↦ by
      rw [one_mul, LinearMap.coe_mk, AddHom.coe_mk]
      let g : PeriodicSobolev2Pi s₁ := ⟨f.toLp, Summable.of_nonneg_of_le
        (fun k ↦ mul_nonneg (Real.rpow_nonneg (one_add_sq_pos k).le _) (sq_nonneg _))
        (fun k ↦ mul_le_mul_of_nonneg_right
          (Real.rpow_le_rpow_of_exponent_le (one_le_one_add_sq k) hs) (sq_nonneg _))
        f.summable_weighted⟩
      have hsq : ‖g‖ ^ 2 ≤ ‖f‖ ^ 2 := by
        rw [norm_sq_periodicSobolev2Pi_eq_tsum, norm_sq_periodicSobolev2Pi_eq_tsum]
        exact Summable.tsum_le_tsum (fun k ↦ mul_le_mul_of_nonneg_right
          (Real.rpow_le_rpow_of_exponent_le (one_le_one_add_sq k) hs) (sq_nonneg _))
          g.summable_weighted f.summable_weighted
      nlinarith [norm_nonneg g, norm_nonneg f])

@[simp]
theorem periodicSobolev2PiIncl_toLp {s₁ s₂ : ℝ} (hs : s₁ ≤ s₂) (f : PeriodicSobolev2Pi s₂) :
    (periodicSobolev2PiIncl hs f).toLp = f.toLp :=
  (rfl)

/-- **Proposition C.1(2)** (norm bound): `‖f‖_{H^{s₁}_{2π}} ≤ ‖f‖_{H^{s₂}_{2π}}` for `s₁ ≤ s₂`. -/
theorem norm_periodicSobolev2PiIncl_le {s₁ s₂ : ℝ} (hs : s₁ ≤ s₂) (f : PeriodicSobolev2Pi s₂) :
    ‖periodicSobolev2PiIncl hs f‖ ≤ ‖f‖ :=
  (ContinuousLinearMap.le_opNorm _ f).trans <|
    (mul_le_mul_of_nonneg_right (LinearMap.mkContinuous_norm_le _ zero_le_one _)
      (norm_nonneg f)).trans_eq (one_mul _)

/-- For `s ≥ 0`, the `L^2_{2π}` norm is bounded by the `H^s_{2π}` norm. -/
theorem norm_toLp_le_periodicSobolev2Pi {s : ℝ} (hs : 0 ≤ s) (f : PeriodicSobolev2Pi s) :
    ‖f.toLp‖ ≤ ‖f‖ := by
  have h0 : ‖periodicSobolev2PiIncl hs f‖ = ‖f.toLp‖ := by
    have hsq : ‖periodicSobolev2PiIncl hs f‖ ^ 2 = ‖f.toLp‖ ^ 2 := by
      rw [norm_sq_periodicSobolev2Pi_eq_tsum, periodicSobolev2PiIncl_toLp,
        ← (hasSum_sq_fourierCoeff_lp2Pi f.toLp).tsum_eq]
      simp
    nlinarith [norm_nonneg (periodicSobolev2PiIncl hs f), norm_nonneg f.toLp]
  rw [← h0]
  exact norm_periodicSobolev2PiIncl_le hs f

/-- The `k`-th Fourier monomial `e^{ikx}` as an element of `H^s_{2π}`. -/
def periodicSobolev2PiFourierMode (s : ℝ) (k : ℤ) : PeriodicSobolev2Pi s where
  toLp := fourierLp (T := 2 * Real.pi) 2 k
  summable_weighted := by
    refine summable_of_ne_finset_zero (s := {k}) fun m hm ↦ ?_
    have hc : fourierCoeff (fourierLp (T := 2 * Real.pi) 2 k) m = 0 := by
      rw [fourierCoeff_congr_ae (coeFn_fourierLp 2 k), fourierCoeff_fourier,
        Pi.single_eq_of_ne (by simpa using hm)]
    rw [hc, norm_zero, zero_pow (by norm_num), mul_zero]

@[simp]
theorem periodicSobolev2PiFourierMode_toLp (s : ℝ) (k : ℤ) :
    (periodicSobolev2PiFourierMode s k).toLp = fourierLp (T := 2 * Real.pi) 2 k :=
  (rfl)

/-- Symmetric partial Fourier sum `∑_{|k| ≤ N} f̂(k) e^{ikx}` in `H^s_{2π}`. -/
def partialFourierSum {s : ℝ} (f : PeriodicSobolev2Pi s) (N : ℕ) : PeriodicSobolev2Pi s :=
  ∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
    fourierCoeff f.toLp k • periodicSobolev2PiFourierMode s k

private theorem fourierCoeff_partialFourierSum {s : ℝ} (f : PeriodicSobolev2Pi s) (N : ℕ)
    (m : ℤ) :
    fourierCoeff (partialFourierSum f N).toLp m =
      if m ∈ Finset.Icc (-(N : ℤ)) (N : ℤ) then fourierCoeff f.toLp m else 0 := by
  rw [partialFourierSum, PeriodicSobolev2Pi.toLp_sum, ← fourierTransformL2_apply, map_sum,
    lp.coeFn_sum, Finset.sum_apply]
  have hterm (k : ℤ) :
      fourierTransformL2 ((fourierCoeff f.toLp k • periodicSobolev2PiFourierMode s k).toLp) m =
        if k = m then fourierCoeff f.toLp k else 0 := by
    rw [PeriodicSobolev2Pi.toLp_smul, periodicSobolev2PiFourierMode_toLp,
      fourierTransformL2_apply, fourierCoeff_lp2Pi_two_smul,
      fourierCoeff_congr_ae (coeFn_fourierLp 2 k), fourierCoeff_fourier]
    by_cases hkm : k = m
    · subst hkm; simp
    · simp [hkm, Ne.symm hkm]
  simp_rw [hterm]
  exact Finset.sum_ite_eq' (Finset.Icc (-(N : ℤ)) (N : ℤ)) m (fun k ↦ fourierCoeff f.toLp k)

/-- Partial Fourier sums converge to `f` in `H^s_{2π}`. -/
theorem tendsto_partialFourierSum {s : ℝ} (f : PeriodicSobolev2Pi s) :
    Tendsto (fun N ↦ partialFourierSum f N) atTop (𝓝 f) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hhas := hasSum_norm_sq_periodicSobolev2Pi s f
  obtain ⟨F, hF⟩ := Filter.eventually_atTop.mp <|
    hhas.eventually (Ioo_mem_nhds (a := ‖f‖ ^ 2 - ε ^ 2) (b := ‖f‖ ^ 2 + ε ^ 2)
      (by nlinarith) (by nlinarith))
  rw [Filter.eventually_atTop]
  refine ⟨F.sup Int.natAbs, fun N hN ↦ ?_⟩
  have hsub : F ⊆ Finset.Icc (-(N : ℤ)) (N : ℤ) := fun k hk ↦ by
    have hka : k.natAbs ≤ N := le_trans (Finset.le_sup (f := Int.natAbs) hk) hN
    rw [Finset.mem_Icc]; omega
  have hFsum := hF (Finset.Icc (-(N : ℤ)) (N : ℤ)) hsub
  have hsplit : (∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
        (1 + (k : ℝ) ^ 2) ^ s * ‖fourierCoeff f.toLp k‖ ^ 2) +
      ‖partialFourierSum f N - f‖ ^ 2 = ‖f‖ ^ 2 := by
    rw [norm_sq_periodicSobolev2Pi_eq_tsum]
    have hterm : (fun k : ℤ ↦ (1 + (k : ℝ) ^ 2) ^ s *
          ‖fourierCoeff (partialFourierSum f N - f).toLp k‖ ^ 2) =
        fun k : ℤ ↦ if k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ) then 0
          else (1 + (k : ℝ) ^ 2) ^ s * ‖fourierCoeff f.toLp k‖ ^ 2 := by
      ext k
      rw [PeriodicSobolev2Pi.toLp_sub, fourierCoeff_lp2Pi_two_sub, fourierCoeff_partialFourierSum]
      split_ifs <;> simp
    rw [hterm]
    have hadd := Summable.sum_add_tsum_compl (s := Finset.Icc (-(N : ℤ)) (N : ℤ))
      f.summable_weighted
    have hcompl : (∑' k : ℤ, if k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ) then 0
        else (1 + (k : ℝ) ^ 2) ^ s * ‖fourierCoeff f.toLp k‖ ^ 2) =
        ∑' x : ↥((Finset.Icc (-(N : ℤ)) (N : ℤ) : Set ℤ)ᶜ),
          (1 + ((x : ℤ) : ℝ) ^ 2) ^ s * ‖fourierCoeff f.toLp x‖ ^ 2 := by
      rw [← tsum_subtype_eq_of_support_subset (s := ((Finset.Icc (-(N : ℤ)) (N : ℤ) : Set ℤ)ᶜ))]
      · exact tsum_congr fun x ↦ by simp [show (x : ℤ) ∉ Finset.Icc (-(N : ℤ)) (N : ℤ) from x.2]
      · intro k hk; simp only [Function.mem_support, ne_eq] at hk
        by_contra hmem'; rw [Set.mem_compl_iff, Finset.mem_coe, not_not] at hmem'
        exact hk (by simp [hmem'])
    rw [hcompl, hadd, hhas.tsum_eq]
  have hlt_sq : ‖partialFourierSum f N - f‖ ^ 2 < ε ^ 2 := by linarith [hFsum.1]
  rw [dist_eq_norm]
  nlinarith [norm_nonneg (partialFourierSum f N - f), hε]

/-- Trigonometric polynomials are dense in `H^s_{2π}`. -/
theorem dense_trigPoly_periodicSobolev2Pi (s : ℝ) :
    (Submodule.span ℂ (Set.range (periodicSobolev2PiFourierMode s))).topologicalClosure = ⊤ := by
  rw [eq_top_iff]
  intro f _
  change f ∈ closure (Submodule.span ℂ (Set.range (periodicSobolev2PiFourierMode s)) :
    Set (PeriodicSobolev2Pi s))
  rw [Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (Metric.tendsto_nhds.mp
    (tendsto_partialFourierSum f) ε hε)
  refine ⟨partialFourierSum f N, ?_, by simpa [dist_comm] using hN N le_rfl⟩
  exact Submodule.sum_mem _ fun k _ ↦
    Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self k))

/-! ### Section 4: Periodic Sobolev Embedding (Proposition C.2 & Remark C.2) -/

/-- First universal constant in Proposition C.2. -/
def periodicSobC1 : ℝ := 8

/-- Second universal constant in Proposition C.2. -/
def periodicSobC2 : ℝ := 8 * Real.sqrt 2

/-- The explicit Sobolev constant `\tilde{R}_p` from Proposition C.2:
`\tilde{R}_p = (C₁ * (p / (p - 2)) * C₂ ^ (p - 2) * p ^ ((p - 2) / 2)) ^ (1 / p)`. -/
def tildeRConst (C₁ C₂ p : ℝ) : ℝ :=
  (C₁ * (p / (p - 2)) * C₂ ^ (p - 2) * p ^ ((p - 2) / 2)) ^ (1 / p)

theorem tildeRConst_def (C₁ C₂ p : ℝ) :
    tildeRConst C₁ C₂ p = (C₁ * (p / (p - 2)) * C₂ ^ (p - 2) * p ^ ((p - 2) / 2)) ^ (1 / p) :=
  (rfl)

theorem tildeRConst_pos {C₁ C₂ p : ℝ} (hC₁ : 0 < C₁) (hC₂ : 0 < C₂) (hp : 2 < p) :
    0 < tildeRConst C₁ C₂ p := by
  rw [tildeRConst_def]
  have hp0 : 0 < p := by linarith
  have hp2 : 0 < p - 2 := by linarith
  exact Real.rpow_pos_of_pos (by positivity) _

theorem one_le_tildeRConst_periodic {p : ℝ} (hp : 2 < p) :
    1 ≤ tildeRConst periodicSobC1 periodicSobC2 p := by
  rw [tildeRConst_def, periodicSobC1, periodicSobC2]
  have hp0 : 0 < p := by linarith
  have hp2 : 0 < p - 2 := by linarith
  have h1 : 1 ≤ p / (p - 2) := (one_le_div hp2).mpr (by linarith)
  have h2 : 1 ≤ (8 * Real.sqrt 2) ^ (p - 2) := Real.one_le_rpow (by
    have : 1 ≤ Real.sqrt 2 := (Real.le_sqrt (by norm_num) (by norm_num)).mpr (by norm_num)
    linarith) hp2.le
  have h3 : 1 ≤ p ^ ((p - 2) / 2) := Real.one_le_rpow (by linarith) (by linarith)
  have h12 : 1 ≤ 8 * (p / (p - 2)) := by linarith
  have h123 : 1 ≤ 8 * (p / (p - 2)) * (8 * Real.sqrt 2) ^ (p - 2) := by nlinarith
  exact Real.one_le_rpow (by nlinarith) (by positivity)

private theorem sum_inv_weight_Ioo_le {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1 / 2) {N : ℕ}
    (hN : 1 ≤ N) :
    (∑ k ∈ Finset.Ioo (-(N : ℤ)) (N : ℤ), (1 + (k : ℝ) ^ 2) ^ (-s)) ≤
      8 * (N : ℝ) ^ (1 - 2 * s) / (1 - 2 * s) := by
  have h1 : (∑ k ∈ Finset.Ioo (-(N : ℤ)) (N : ℤ), (1 + (k : ℝ) ^ 2) ^ (-s)) ≤
      2 * ∑ j ∈ Finset.range N, (1 + (j : ℝ) ^ 2) ^ (-s) := by
    have hsplit : Finset.Ioo (-(N : ℤ)) (N : ℤ) =
        Finset.Ioo (-(N : ℤ)) 0 ∪ Finset.Ico 0 (N : ℤ) := by
      ext k; simp only [Finset.mem_Ioo, Finset.mem_union, Finset.mem_Ico]; omega
    have hdisj : Disjoint (Finset.Ioo (-(N : ℤ)) 0) (Finset.Ico 0 (N : ℤ)) :=
      Finset.disjoint_left.mpr fun k h1 h2 ↦ by
        rw [Finset.mem_Ioo] at h1; rw [Finset.mem_Ico] at h2; omega
    rw [hsplit, Finset.sum_union hdisj]
    have hpos_sum : ∑ k ∈ Finset.Ico (0 : ℤ) (N : ℤ), (1 + (k : ℝ) ^ 2) ^ (-s) =
        ∑ j ∈ Finset.range N, (1 + (j : ℝ) ^ 2) ^ (-s) :=
      Finset.sum_bij (fun (k : ℤ) _ ↦ k.toNat)
        (fun k hk ↦ Finset.mem_range.mpr (by rw [Finset.mem_Ico] at hk; omega))
        (fun k₁ hk₁ k₂ hk₂ heq ↦ by rw [Finset.mem_Ico] at hk₁ hk₂; omega)
        (fun j hj ↦ ⟨(j : ℤ), Finset.mem_Ico.mpr ⟨by omega, by rw [Finset.mem_range] at hj; omega⟩,
          by simp⟩)
        (fun k hk ↦ by
          have : ((k.toNat : ℕ) : ℝ) = (k : ℝ) := by
            exact_mod_cast Int.toNat_of_nonneg (Finset.mem_Ico.mp hk).1
          rw [this])
    have hneg_sum : ∑ k ∈ Finset.Ioo (-(N : ℤ)) 0, (1 + (k : ℝ) ^ 2) ^ (-s) ≤
        ∑ j ∈ Finset.range N, (1 + (j : ℝ) ^ 2) ^ (-s) := by
      have hneg_eq : ∑ k ∈ Finset.Ioo (-(N : ℤ)) 0, (1 + (k : ℝ) ^ 2) ^ (-s) =
          ∑ j ∈ Finset.Ico 1 N, (1 + (j : ℝ) ^ 2) ^ (-s) :=
        Finset.sum_bij (fun (k : ℤ) _ ↦ (-k).toNat)
          (fun k hk ↦ Finset.mem_Ico.mpr (by rw [Finset.mem_Ioo] at hk; omega))
          (fun k₁ hk₁ k₂ hk₂ heq ↦ by rw [Finset.mem_Ioo] at hk₁ hk₂; omega)
          (fun j hj ↦ ⟨-(j : ℤ), Finset.mem_Ioo.mpr (by rw [Finset.mem_Ico] at hj; omega),
            by simp⟩)
          (fun k hk ↦ by
            have : (((-k).toNat : ℕ) : ℝ) = -(k : ℝ) := by
              exact_mod_cast Int.toNat_of_nonneg (by rw [Finset.mem_Ioo] at hk; omega)
            rw [this, neg_sq])
      rw [hneg_eq]
      exact Finset.sum_le_sum_of_subset_of_nonneg
        (fun j hj ↦ Finset.mem_range.mpr (Finset.mem_Ico.mp hj).2)
        (fun _ _ _ ↦ Real.rpow_nonneg (by positivity) _)
    linarith
  have h2 : ∑ j ∈ Finset.range N, (1 + (j : ℝ) ^ 2) ^ (-s) ≤
      2 * ∑ k ∈ Finset.Icc 1 N, (k : ℝ) ^ (-(2 * s)) := by
    have hbij : ∑ j ∈ Finset.range N, ((j : ℝ) + 1) ^ (-(2 * s)) =
        ∑ k ∈ Finset.Icc 1 N, (k : ℝ) ^ (-(2 * s)) :=
      Finset.sum_bij (fun j _ ↦ j + 1)
        (fun j hj ↦ Finset.mem_Icc.mpr (by rw [Finset.mem_range] at hj; omega))
        (fun _ _ _ _ h ↦ by omega)
        (fun k hk ↦ ⟨k - 1, Finset.mem_range.mpr (by rw [Finset.mem_Icc] at hk; omega),
          by rw [Finset.mem_Icc] at hk; omega⟩)
        (fun _ _ ↦ by push_cast; rfl)
    rw [← hbij, Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    have hj_pos : (0 : ℝ) < (j : ℝ) + 1 := by positivity
    have hrpow1 : (1 + (j : ℝ) ^ 2) ^ (-s) ≤ ((1 / 4 : ℝ) * ((j : ℝ) + 1) ^ 2) ^ (-s) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) (by nlinarith [sq_nonneg ((j : ℝ) - 1)])
        (by linarith)
    have hrpow2 : ((1 / 4 : ℝ) * ((j : ℝ) + 1) ^ 2) ^ (-s) =
        (4 : ℝ) ^ s * ((j : ℝ) + 1) ^ (-(2 * s)) := by
      rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_natCast ((j : ℝ) + 1) 2,
        ← Real.rpow_mul hj_pos.le, one_div, Real.inv_rpow (by norm_num),
        Real.rpow_neg (by norm_num), inv_inv]
      congr 2; push_cast; ring
    have h4s : (4 : ℝ) ^ s ≤ 2 := by
      rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
      exact (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)).trans_eq
        (Real.rpow_one 2)
    rw [hrpow2] at hrpow1
    exact le_trans hrpow1 (mul_le_mul_of_nonneg_right h4s (Real.rpow_nonneg hj_pos.le _))
  have h3 := sum_rpow_neg_le (θ := 2 * s) (by linarith) (by linarith) hN
  have h3' : ∑ k ∈ Finset.Icc 1 N, (k : ℝ) ^ (-(2 * s)) ≤
      2 * (N : ℝ) ^ (1 - 2 * s) / (1 - 2 * s) := le_trans h3.1 h3.2
  calc
    ∑ k ∈ Finset.Ioo (-(N : ℤ)) (N : ℤ), (1 + (k : ℝ) ^ 2) ^ (-s)
      ≤ 2 * (2 * (2 * (N : ℝ) ^ (1 - 2 * s) / (1 - 2 * s))) := by linarith
    _ = 8 * (N : ℝ) ^ (1 - 2 * s) / (1 - 2 * s) := by ring

private def trigPolyFun (F : Finset ℤ) (c : ℤ → ℂ) (x : AddCircle (2 * Real.pi)) : ℂ :=
  ∑ k ∈ F, c k * fourier (T := 2 * Real.pi) k x

private theorem continuous_trigPolyFun (F : Finset ℤ) (c : ℤ → ℂ) :
    Continuous (trigPolyFun F c) := by
  classical
  induction F using Finset.induction_on with
  | empty =>
    have heq : trigPolyFun ∅ c = fun _ ↦ 0 := by ext x; simp [trigPolyFun]
    rw [heq]; exact continuous_const
  | @insert a s ha ih =>
    have heq : trigPolyFun (insert a s) c =
        fun x ↦ c a * fourier (T := 2 * Real.pi) a x + trigPolyFun s c x := by
      ext x; simp [trigPolyFun, Finset.sum_insert ha]
    rw [heq]; exact (continuous_const.mul (fourier a).continuous).add ih

private theorem lp2Pi_coeFn_finset_sum {ι : Type*} (F : Finset ι) (f : ι → Lp2Pi 2) :
    ((∑ k ∈ F, f k : Lp2Pi 2) : AddCircle (2 * Real.pi) → ℂ) =ᵐ[AddCircle.haarAddCircle]
      fun x ↦ ∑ k ∈ F, (f k : AddCircle (2 * Real.pi) → ℂ) x := by
  classical
  induction F using Finset.induction_on with
  | empty =>
    filter_upwards [Lp.coeFn_zero ℂ 2 (AddCircle.haarAddCircle (T := 2 * Real.pi))] with x hx
    simpa only [Finset.sum_empty, Pi.zero_apply] using hx
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    filter_upwards [Lp.coeFn_add (f a) (∑ k ∈ s, f k), ih] with x hadd hih
    rw [hadd, Pi.add_apply, hih]

private theorem lp2Pi_trigPoly_ae_eq (F : Finset ℤ) (c : ℤ → ℂ) :
    ((∑ k ∈ F, c k • fourierLp (T := 2 * Real.pi) 2 k : Lp2Pi 2) :
      AddCircle (2 * Real.pi) → ℂ) =ᵐ[AddCircle.haarAddCircle] trigPolyFun F c := by
  have hterm : ∀ k ∈ F,
      ((c k • fourierLp (T := 2 * Real.pi) 2 k : Lp2Pi 2) : AddCircle (2 * Real.pi) → ℂ)
        =ᵐ[AddCircle.haarAddCircle] fun x ↦ c k * fourier (T := 2 * Real.pi) k x := fun k _ ↦ by
    filter_upwards [Lp.coeFn_smul (c k) (fourierLp (T := 2 * Real.pi) 2 k),
      coeFn_fourierLp (T := 2 * Real.pi) 2 k] with x hsmul hf
    rw [hsmul, Pi.smul_apply, smul_eq_mul, hf]
  filter_upwards [lp2Pi_coeFn_finset_sum F (fun k ↦ c k • fourierLp (T := 2 * Real.pi) 2 k),
    (ae_ball_iff F.countable_toSet).mpr hterm] with x hx1 hx2
  rw [hx1, trigPolyFun]
  exact Finset.sum_congr rfl fun k hk ↦ hx2 k hk

private theorem integral_norm_sq_trigPolyFun (F : Finset ℤ) (c : ℤ → ℂ) :
    ∫ x : AddCircle (2 * Real.pi), ‖trigPolyFun F c x‖ ^ 2 ∂AddCircle.haarAddCircle =
      ∑ k ∈ F, ‖c k‖ ^ 2 := by
  let g : Lp2Pi 2 := ∑ k ∈ F, c k • fourierLp (T := 2 * Real.pi) 2 k
  have hint : ∫ x : AddCircle (2 * Real.pi), ‖trigPolyFun F c x‖ ^ 2 ∂AddCircle.haarAddCircle =
      ∫ x : AddCircle (2 * Real.pi), ‖g x‖ ^ 2 ∂AddCircle.haarAddCircle :=
    integral_congr_ae <| (lp2Pi_trigPoly_ae_eq F c).mono fun _ hx ↦ by
      dsimp only
      change ‖trigPolyFun F c _‖ ^ 2 = ‖((∑ k ∈ F, c k • fourierLp (T := 2 * Real.pi) 2 k :
        Lp2Pi 2) : AddCircle (2 * Real.pi) → ℂ) _‖ ^ 2
      rw [hx]
  rw [hint, ← tsum_sq_fourierCoeff g]
  have hcoeff (m : ℤ) : fourierCoeff g m = if m ∈ F then c m else 0 := by
    rw [← fourierTransformL2_apply, map_sum, lp.coeFn_sum, Finset.sum_apply]
    have ht (k : ℤ) : fourierTransformL2 (c k • fourierLp (T := 2 * Real.pi) 2 k) m =
        if k = m then c k else 0 := by
      rw [fourierTransformL2_apply, fourierCoeff_lp2Pi_two_smul,
        fourierCoeff_congr_ae (coeFn_fourierLp 2 k), fourierCoeff_fourier]
      by_cases hkm : k = m
      · subst hkm; simp
      · simp [hkm, Ne.symm hkm]
    simp_rw [ht]
    exact Finset.sum_ite_eq' F m c
  have htsum : (∑' m : ℤ, ‖fourierCoeff g m‖ ^ 2) = ∑' m : ℤ, if m ∈ F then ‖c m‖ ^ 2 else 0 :=
    tsum_congr fun m ↦ by rw [hcoeff m]; split_ifs <;> simp
  rw [htsum, tsum_eq_sum (s := F) (fun m hm ↦ ite_eq_right_iff.mpr fun h ↦ absurd h hm)]
  exact Finset.sum_congr rfl fun m hm ↦ ite_eq_left_iff.mpr fun h ↦ absurd hm h

private theorem lintegral_finset_sum_meas {α ι : Type*} [MeasurableSpace α] (μ : Measure α)
    (F : Finset ι) (f : ι → α → ℝ≥0∞) (hf : ∀ i ∈ F, Measurable (f i)) :
    ∫⁻ x, ∑ i ∈ F, f i x ∂μ = ∑ i ∈ F, ∫⁻ x, f i x ∂μ := by
  classical
  induction F using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    rw [lintegral_add_left (hf a (Finset.mem_insert_self a s)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

/-- Low-frequency `L^∞` bound (`eq1:ineg-sob`) for trigonometric polynomials. -/
private theorem norm_lowFreq_le {p s : ℝ} (hp : 2 < p) (hs : 1 / p + s = 1 / 2)
    (F : Finset ℤ) (c : ℤ → ℂ) (N : ℕ) (x : AddCircle (2 * Real.pi)) :
    ‖trigPolyFun (F.filter fun k ↦ k.natAbs < N) c x‖ ≤
      4 * (1 - 2 * s) ^ (-(1 / 2 : ℝ)) * (N : ℝ) ^ (1 / p) *
        Real.sqrt (∑ k ∈ F, (1 + (k : ℝ) ^ 2) ^ s * ‖c k‖ ^ 2) := by
  have hp0 : 0 < p := by linarith
  have hs0 : 0 < s := by
    have : 1 / p < 1 / 2 := one_div_lt_one_div_of_lt (by norm_num) hp
    linarith
  have hs1 : s < 1 / 2 := by
    have : 0 < 1 / p := by positivity
    linarith
  have h12s : 0 < 1 - 2 * s := by linarith
  by_cases hN0 : N = 0
  · subst hN0
    have hemp : F.filter (fun k ↦ k.natAbs < 0) = ∅ := by ext k; simp
    rw [hemp, trigPolyFun, Finset.sum_empty, norm_zero]; positivity
  · have hN1 : 1 ≤ N := Nat.pos_of_ne_zero hN0
    have htri : ‖trigPolyFun (F.filter fun k ↦ k.natAbs < N) c x‖ ≤
        ∑ k ∈ F.filter (fun k ↦ k.natAbs < N), ‖c k‖ := by
      unfold trigPolyFun
      refine (norm_sum_le _ _).trans_eq <| Finset.sum_congr rfl fun k _ ↦ ?_
      rw [norm_mul, fourier_apply, Circle.norm_coe, mul_one]
    have hcs : (∑ k ∈ F.filter (fun k ↦ k.natAbs < N), ‖c k‖) ^ 2 ≤
        (∑ k ∈ F.filter (fun k ↦ k.natAbs < N), (1 + (k : ℝ) ^ 2) ^ (-s)) *
          (∑ k ∈ F.filter (fun k ↦ k.natAbs < N), (1 + (k : ℝ) ^ 2) ^ s * ‖c k‖ ^ 2) := by
      have hrew : ∑ k ∈ F.filter (fun k ↦ k.natAbs < N), ‖c k‖ =
          ∑ k ∈ F.filter (fun k ↦ k.natAbs < N),
            ((1 + (k : ℝ) ^ 2) ^ (-s / 2)) * ((1 + (k : ℝ) ^ 2) ^ (s / 2) * ‖c k‖) :=
        Finset.sum_congr rfl fun k _ ↦ by
          rw [← mul_assoc, ← Real.rpow_add (one_add_sq_pos k), show -s / 2 + s / 2 = 0 by ring,
            Real.rpow_zero, one_mul]
      rw [hrew]
      refine (Finset.sum_mul_sq_le_sq_mul_sq _ _ _).trans (mul_le_mul ?_ ?_
        (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
        (Finset.sum_nonneg fun k _ ↦ Real.rpow_nonneg (one_add_sq_pos k).le _))
      · refine Finset.sum_le_sum fun k _ ↦ le_of_eq ?_
        rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (one_add_sq_pos k).le]
        congr 1; push_cast; ring
      · refine Finset.sum_le_sum fun k _ ↦ le_of_eq ?_
        rw [mul_pow, ← Real.rpow_natCast _ 2, ← Real.rpow_mul (one_add_sq_pos k).le]
        congr 2; push_cast; ring
    have hS1 : (∑ k ∈ F.filter (fun k ↦ k.natAbs < N), (1 + (k : ℝ) ^ 2) ^ (-s)) ≤
        8 * (N : ℝ) ^ (1 - 2 * s) / (1 - 2 * s) :=
      (Finset.sum_le_sum_of_subset_of_nonneg
        (fun k hk ↦ Finset.mem_Ioo.mpr (by have := (Finset.mem_filter.mp hk).2; omega))
        fun k _ _ ↦ Real.rpow_nonneg (one_add_sq_pos k).le _).trans
          (sum_inv_weight_Ioo_le hs0 hs1 hN1)
    have hS2 : (∑ k ∈ F.filter (fun k ↦ k.natAbs < N), (1 + (k : ℝ) ^ 2) ^ s * ‖c k‖ ^ 2) ≤
        ∑ k ∈ F, (1 + (k : ℝ) ^ 2) ^ s * ‖c k‖ ^ 2 :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun k _ _ ↦
        mul_nonneg (Real.rpow_nonneg (one_add_sq_pos k).le _) (sq_nonneg _)
    have hM2_nn : 0 ≤ ∑ k ∈ F, (1 + (k : ℝ) ^ 2) ^ s * ‖c k‖ ^ 2 :=
      Finset.sum_nonneg fun k _ ↦
        mul_nonneg (Real.rpow_nonneg (one_add_sq_pos k).le _) (sq_nonneg _)
    have h8_le_16 : 8 * (N : ℝ) ^ (1 - 2 * s) / (1 - 2 * s) ≤
        16 * (N : ℝ) ^ (1 - 2 * s) / (1 - 2 * s) := by
      have hnn : 0 ≤ (N : ℝ) ^ (1 - 2 * s) / (1 - 2 * s) := by positivity
      calc
        8 * (N : ℝ) ^ (1 - 2 * s) / (1 - 2 * s)
          = 8 * ((N : ℝ) ^ (1 - 2 * s) / (1 - 2 * s)) := by ring
        _ ≤ 16 * ((N : ℝ) ^ (1 - 2 * s) / (1 - 2 * s)) := by linarith
        _ = 16 * (N : ℝ) ^ (1 - 2 * s) / (1 - 2 * s) := by ring
    have hsq_bound : (∑ k ∈ F.filter (fun k ↦ k.natAbs < N), ‖c k‖) ^ 2 ≤
        (16 * (N : ℝ) ^ (1 - 2 * s) / (1 - 2 * s)) *
          (∑ k ∈ F, (1 + (k : ℝ) ^ 2) ^ s * ‖c k‖ ^ 2) :=
      hcs.trans (mul_le_mul (hS1.trans h8_le_16) hS2
        (Finset.sum_nonneg fun k _ ↦ mul_nonneg (Real.rpow_nonneg (one_add_sq_pos k).le _)
          (sq_nonneg _)) (by positivity))
    have hrhs_sq : (4 * (1 - 2 * s) ^ (-(1 / 2 : ℝ)) * (N : ℝ) ^ (1 / p) *
        Real.sqrt (∑ k ∈ F, (1 + (k : ℝ) ^ 2) ^ s * ‖c k‖ ^ 2)) ^ 2 =
        (16 * (N : ℝ) ^ (1 - 2 * s) / (1 - 2 * s)) *
          (∑ k ∈ F, (1 + (k : ℝ) ^ 2) ^ s * ‖c k‖ ^ 2) := by
      have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN1
      have h12s_sq : ((1 - 2 * s) ^ (-(1 / 2 : ℝ))) ^ 2 = (1 - 2 * s)⁻¹ := by
        rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul h12s.le]; norm_num
        exact Real.rpow_neg_one (1 - 2 * s)
      have hNp_sq : ((N : ℝ) ^ (1 / p)) ^ 2 = (N : ℝ) ^ (1 - 2 * s) := by
        rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hNpos.le]; congr 1; push_cast; linarith
      rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt hM2_nn, h12s_sq, hNp_sq]; ring
    have hnn1 : 0 ≤ ∑ k ∈ F.filter (fun k ↦ k.natAbs < N), ‖c k‖ :=
      Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
    have hnn2 : 0 ≤ 4 * (1 - 2 * s) ^ (-(1 / 2 : ℝ)) * (N : ℝ) ^ (1 / p) *
        Real.sqrt (∑ k ∈ F, (1 + (k : ℝ) ^ 2) ^ s * ‖c k‖ ^ 2) := by positivity
    exact htri.trans (by nlinarith [hsq_bound, hrhs_sq])

/-- **First Case** of Proposition C.2: For a trigonometric polynomial with zero mean (`0 ∉ F`),
`eLpNorm f p μ ≤ tildeRConst 8 (8√2) p * ‖f‖_{H^s}`. -/
private theorem eLpNorm_trigPolyFun_zeroMean_le {p s : ℝ} (hp : 2 < p) (hs : 1 / p + s = 1 / 2)
    (F : Finset ℤ) (h0 : (0 : ℤ) ∉ F) (c : ℤ → ℂ) :
    eLpNorm (trigPolyFun F c) (ENNReal.ofReal p) (AddCircle.haarAddCircle (T := 2 * Real.pi)) ≤
      ENNReal.ofReal (tildeRConst periodicSobC1 periodicSobC2 p *
        Real.sqrt (∑ k ∈ F, (1 + (k : ℝ) ^ 2) ^ s * ‖c k‖ ^ 2)) := by
  let μ : Measure (AddCircle (2 * Real.pi)) := AddCircle.haarAddCircle (T := 2 * Real.pi)
  let M : ℝ := Real.sqrt (∑ k ∈ F, (1 + (k : ℝ) ^ 2) ^ s * ‖c k‖ ^ 2)
  have hp0 : 0 < p := by linarith
  have hp2 : 0 < p - 2 := by linarith
  have hs0 : 0 < s := by
    have : 1 / p < 1 / 2 := one_div_lt_one_div_of_lt (by norm_num) hp; linarith
  have h12s : 0 < 1 - 2 * s := by
    have hinv : 0 < 1 / p := by positivity
    linarith
  have h12s_eq : 1 - 2 * s = 2 / p := by
    have : 2 * (1 / p) = 2 / p := by ring
    linarith
  have hM_nn : 0 ≤ M := Real.sqrt_nonneg _
  have hM2_nn : 0 ≤ ∑ k ∈ F, (1 + (k : ℝ) ^ 2) ^ s * ‖c k‖ ^ 2 :=
    Finset.sum_nonneg fun k _ ↦ mul_nonneg (Real.rpow_nonneg (one_add_sq_pos k).le _) (sq_nonneg _)
  by_cases hM0 : M = 0
  · have hc0 : ∀ k ∈ F, c k = 0 := by
      have hsum0 : ∑ k ∈ F, (1 + (k : ℝ) ^ 2) ^ s * ‖c k‖ ^ 2 = 0 := by
        have hsq0 : M ^ 2 = 0 := by rw [hM0]; norm_num
        rw [← Real.sq_sqrt hM2_nn]; exact hsq0
      intro k hk
      rcases mul_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg (fun j _ ↦
        mul_nonneg (Real.rpow_nonneg (one_add_sq_pos j).le _) (sq_nonneg _))).mp hsum0 k hk)
        with hw0 | hn0
      · exact absurd hw0 (Real.rpow_pos_of_pos (one_add_sq_pos k) s).ne'
      · exact norm_eq_zero.mp (sq_eq_zero_iff.mp hn0)
    have hfun0 : trigPolyFun F c = 0 := by
      ext x; rw [trigPolyFun, Pi.zero_apply]
      exact Finset.sum_eq_zero fun k hk ↦ by rw [hc0 k hk, zero_mul]
    rw [hfun0, eLpNorm_zero]; exact bot_le
  · have hM_pos : 0 < M := lt_of_le_of_ne hM_nn (Ne.symm hM0)
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr hp0).ne'
      ENNReal.ofReal_ne_top (continuous_trigPolyFun F c).aestronglyMeasurable,
      ENNReal.toReal_ofReal hp0.le]
    have hlint_eq : ∫⁻ x, ‖trigPolyFun F c x‖ₑ ^ p ∂μ =
        ∫⁻ x, ENNReal.ofReal (‖trigPolyFun F c x‖ ^ p) ∂μ :=
      lintegral_congr fun x ↦ by
        rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp0.le]
    rw [hlint_eq, lintegral_rpow_eq_lintegral_meas_lt_mul (μ := μ)
      (f := fun x ↦ ‖trigPolyFun F c x‖)
      (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _)
      (continuous_trigPolyFun F c).norm.aemeasurable hp0]
    let A : ℝ → ℝ := fun t ↦ (t * (1 - 2 * s) ^ (1 / 2 : ℝ) / (16 * M)) ^ p
    let Nt : ℝ → ℕ := fun t ↦ Nat.floor (A t)
    let α : ℤ → ℝ := fun k ↦ 16 * M * (1 - 2 * s) ^ (-(1 / 2 : ℝ)) * (2 * (k.natAbs : ℝ)) ^ (1 / p)
    have hpow12 : (1 - 2 * s) ^ (-(1 / 2 : ℝ)) * (1 - 2 * s) ^ (1 / 2 : ℝ) = 1 := by
      rw [← Real.rpow_add h12s, neg_add_cancel, Real.rpow_zero]
    have htail : ∀ t ∈ Set.Ioi (0 : ℝ),
        μ {x | t < ‖trigPolyFun F c x‖} * ENNReal.ofReal (t ^ (p - 1)) ≤
          ∑ k ∈ F, ENNReal.ofReal (4 * ‖c k‖ ^ 2) *
            Set.indicator (Set.Ioc 0 (α k)) (fun u ↦ ENNReal.ofReal (u ^ (p - 3))) t := by
      intro t ht
      have ht_pos : 0 < t := ht
      have hA_pos : 0 < A t := by dsimp only [A]; positivity
      let F1 := F.filter (fun k ↦ k.natAbs < Nt t)
      let F2 := F.filter (fun k ↦ ¬ k.natAbs < Nt t)
      have hA_rpow : (A t) ^ (1 / p) = t * (1 - 2 * s) ^ (1 / 2 : ℝ) / (16 * M) := by
        dsimp only [A]
        rw [← Real.rpow_mul (by positivity), mul_one_div_cancel hp0.ne', Real.rpow_one]
      have hlow (x : AddCircle (2 * Real.pi)) : ‖trigPolyFun F1 c x‖ ≤ t / 4 := by
        have h1 := norm_lowFreq_le hp hs F c (Nt t) x
        have hrpow_le : (Nt t : ℝ) ^ (1 / p) ≤ (A t) ^ (1 / p) :=
          Real.rpow_le_rpow (Nat.cast_nonneg _) (Nat.floor_le hA_pos.le) (by positivity)
        have hstep : 4 * (1 - 2 * s) ^ (-(1 / 2 : ℝ)) * (Nt t : ℝ) ^ (1 / p) * M ≤
            4 * (1 - 2 * s) ^ (-(1 / 2 : ℝ)) * (A t) ^ (1 / p) * M := by gcongr
        have hcancel : 4 * (1 - 2 * s) ^ (-(1 / 2 : ℝ)) * (A t) ^ (1 / p) * M = t / 4 := by
          rw [hA_rpow]
          have hMne := hM_pos.ne'
          calc
            4 * (1 - 2 * s) ^ (-(1 / 2 : ℝ)) * (t * (1 - 2 * s) ^ (1 / 2 : ℝ) / (16 * M)) * M
              = ((1 - 2 * s) ^ (-(1 / 2 : ℝ)) * (1 - 2 * s) ^ (1 / 2 : ℝ)) *
                  (4 * t / 16) * (M / M) := by ring
            _ = t / 4 := by rw [hpow12, div_self hMne]; ring
        exact h1.trans (hstep.trans_eq hcancel)
      have hsubset : {x | t < ‖trigPolyFun F c x‖} ⊆ {x | t / 2 < ‖trigPolyFun F2 c x‖} := by
        intro x hx
        have hsplit : trigPolyFun F c x = trigPolyFun F1 c x + trigPolyFun F2 c x := by
          unfold trigPolyFun
          exact (Finset.sum_filter_add_sum_filter_not F _ _).symm
        have htri : ‖trigPolyFun F c x‖ ≤ ‖trigPolyFun F1 c x‖ + ‖trigPolyFun F2 c x‖ := by
          rw [hsplit]; exact norm_add_le _ _
        have hx' : t < ‖trigPolyFun F c x‖ := hx
        change t / 2 < ‖trigPolyFun F2 c x‖
        linarith [hlow x]
      have hcheb : μ {x | t / 2 < ‖trigPolyFun F2 c x‖} ≤
          ENNReal.ofReal (4 / t ^ 2 * ∑ k ∈ F2, ‖c k‖ ^ 2) := by
        have hmeas_set : MeasurableSet {x | t / 2 < ‖trigPolyFun F2 c x‖} :=
          measurableSet_lt measurable_const (continuous_trigPolyFun F2 c).norm.measurable
        have hle_lint : ENNReal.ofReal ((t / 2) ^ 2) * μ {x | t / 2 < ‖trigPolyFun F2 c x‖} ≤
            ENNReal.ofReal (∑ k ∈ F2, ‖c k‖ ^ 2) := by
          have hint_f2 : Integrable (fun x ↦ ‖trigPolyFun F2 c x‖ ^ 2) μ :=
            ((continuous_trigPolyFun F2 c).norm.pow 2).integrable_of_hasCompactSupport
              (HasCompactSupport.of_compactSpace _)
          rw [← integral_norm_sq_trigPolyFun F2 c,
            ofReal_integral_eq_lintegral_ofReal hint_f2
              (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _), ← setLIntegral_const]
          exact (setLIntegral_mono' hmeas_set fun x hx ↦ ENNReal.ofReal_le_ofReal (by
            have hx' : t / 2 < ‖trigPolyFun F2 c x‖ := hx
            nlinarith [norm_nonneg (trigPolyFun F2 c x)])).trans (setLIntegral_le_lintegral _ _)
        have hmul : ENNReal.ofReal (4 / t ^ 2) *
              (ENNReal.ofReal ((t / 2) ^ 2) * μ {x | t / 2 < ‖trigPolyFun F2 c x‖}) ≤
            ENNReal.ofReal (4 / t ^ 2) * ENNReal.ofReal (∑ k ∈ F2, ‖c k‖ ^ 2) := by gcongr
        have hinv : ENNReal.ofReal (4 / t ^ 2) * ENNReal.ofReal ((t / 2) ^ 2) = 1 := by
          rw [← ENNReal.ofReal_mul (by positivity),
            show 4 / t ^ 2 * (t / 2) ^ 2 = 1 by field_simp [ht_pos.ne']; norm_num]
          exact ENNReal.ofReal_one
        rwa [← mul_assoc, hinv, one_mul, ← ENNReal.ofReal_mul (by positivity)] at hmul
      have hstep1 : μ {x | t < ‖trigPolyFun F c x‖} * ENNReal.ofReal (t ^ (p - 1)) ≤
          ENNReal.ofReal (4 / t ^ 2 * ∑ k ∈ F2, ‖c k‖ ^ 2) * ENNReal.ofReal (t ^ (p - 1)) := by
        have hm := (measure_mono hsubset).trans hcheb; gcongr
      refine hstep1.trans ?_
      rw [← ENNReal.ofReal_mul (by positivity)]
      have htp : 4 / t ^ 2 * (∑ k ∈ F2, ‖c k‖ ^ 2) * t ^ (p - 1) =
          ∑ k ∈ F2, 4 * ‖c k‖ ^ 2 * t ^ (p - 3) := by
        rw [Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        have hpow : t ^ (p - 1) / t ^ 2 = t ^ (p - 3) := by
          rw [← Real.rpow_natCast t 2, ← Real.rpow_sub ht_pos]; congr 1; push_cast; ring
        calc
          4 / t ^ 2 * ‖c k‖ ^ 2 * t ^ (p - 1) = 4 * ‖c k‖ ^ 2 * (t ^ (p - 1) / t ^ 2) := by ring
          _ = 4 * ‖c k‖ ^ 2 * t ^ (p - 3) := by rw [hpow]
      rw [htp, ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ by positivity)]
      refine (Finset.sum_le_sum fun k hk ↦ ?_).trans
        (Finset.sum_le_sum_of_subset (Finset.filter_subset _ _))
      rw [Finset.mem_filter] at hk
      have hk_ge : 1 ≤ k.natAbs := Int.natAbs_pos.mpr fun hkz ↦ h0 (hkz ▸ hk.1)
      have hA_lt : A t < 2 * (k.natAbs : ℝ) := by
        have hlt : A t < (Nt t : ℝ) + 1 := Nat.lt_floor_add_one (A t)
        have hle1 : (Nt t : ℝ) ≤ (k.natAbs : ℝ) := by exact_mod_cast le_of_not_gt hk.2
        have hle2 : (1 : ℝ) ≤ (k.natAbs : ℝ) := by exact_mod_cast hk_ge
        linarith
      have ht_le_α : t ≤ α k := by
        have h1 : (A t) ^ (1 / p) ≤ (2 * (k.natAbs : ℝ)) ^ (1 / p) :=
          Real.rpow_le_rpow hA_pos.le hA_lt.le (by positivity)
        rw [hA_rpow, div_le_iff₀ (by positivity)] at h1
        have h2 := mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg h12s.le (-(1 / 2 : ℝ)))
        dsimp only [α]
        calc
          t = ((1 - 2 * s) ^ (-(1 / 2 : ℝ)) * (1 - 2 * s) ^ (1 / 2 : ℝ)) * t := by
            rw [hpow12, one_mul]
          _ = (1 - 2 * s) ^ (-(1 / 2 : ℝ)) * (t * (1 - 2 * s) ^ (1 / 2 : ℝ)) := by ring
          _ ≤ (1 - 2 * s) ^ (-(1 / 2 : ℝ)) * ((2 * (k.natAbs : ℝ)) ^ (1 / p) * (16 * M)) := h2
          _ = 16 * M * (1 - 2 * s) ^ (-(1 / 2 : ℝ)) * (2 * (k.natAbs : ℝ)) ^ (1 / p) := by ring
      have hmem : t ∈ Set.Ioc 0 (α k) := ⟨ht_pos, ht_le_α⟩
      rw [Set.indicator_of_mem hmem, ENNReal.ofReal_mul (by positivity)]
    have hlint_bound :
        ∫⁻ t in Set.Ioi (0 : ℝ), μ {x | t < ‖trigPolyFun F c x‖} * ENNReal.ofReal (t ^ (p - 1)) ≤
          ∑ k ∈ F, ENNReal.ofReal (4 * ‖c k‖ ^ 2) *
            ENNReal.ofReal ((α k) ^ (p - 2) / (p - 2)) := by
      have hmeas_ind (k : ℤ) : Measurable (fun t : ℝ ↦
          Set.indicator (Set.Ioc 0 (α k)) (fun u ↦ ENNReal.ofReal (u ^ (p - 3))) t) :=
        ((measurable_id.pow_const (p - 3)).ennreal_ofReal).indicator measurableSet_Ioc
      calc
        ∫⁻ t in Set.Ioi (0 : ℝ), μ {x | t < ‖trigPolyFun F c x‖} * ENNReal.ofReal (t ^ (p - 1))
          ≤ ∫⁻ t in Set.Ioi (0 : ℝ), ∑ k ∈ F, ENNReal.ofReal (4 * ‖c k‖ ^ 2) *
              Set.indicator (Set.Ioc 0 (α k)) (fun u ↦ ENNReal.ofReal (u ^ (p - 3))) t :=
            lintegral_mono_ae (ae_restrict_of_forall_mem measurableSet_Ioi htail)
        _ = ∑ k ∈ F, ∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal (4 * ‖c k‖ ^ 2) *
              Set.indicator (Set.Ioc 0 (α k)) (fun u ↦ ENNReal.ofReal (u ^ (p - 3))) t :=
            lintegral_finset_sum_meas _ F _ (fun k _ ↦ measurable_const.mul (hmeas_ind k))
        _ = ∑ k ∈ F, ENNReal.ofReal (4 * ‖c k‖ ^ 2) *
              ENNReal.ofReal ((α k) ^ (p - 2) / (p - 2)) := by
            refine Finset.sum_congr rfl fun k hk ↦ ?_
            have hα_pos : 0 < α k := by
              have : (0 : ℝ) < (k.natAbs : ℝ) :=
                Nat.cast_pos.mpr (Int.natAbs_pos.mpr fun hkz ↦ h0 (hkz ▸ hk))
              dsimp only [α]; positivity
            rw [lintegral_const_mul _ (hmeas_ind k)]
            congr 1
            rw [lintegral_indicator measurableSet_Ioc, Measure.restrict_restrict measurableSet_Ioc,
              Set.inter_eq_left.mpr Set.Ioc_subset_Ioi_self]
            have hint_on : IntegrableOn (fun u : ℝ ↦ u ^ (p - 3)) (Set.Ioc 0 (α k)) volume :=
              (intervalIntegrable_iff_integrableOn_Ioc_of_le hα_pos.le).mp
                (intervalIntegral.intervalIntegrable_rpow' (by linarith))
            rw [← ofReal_integral_eq_lintegral_ofReal hint_on
              (ae_restrict_of_forall_mem measurableSet_Ioc fun u hu ↦ Real.rpow_nonneg hu.1.le _),
              ← intervalIntegral.integral_of_le hα_pos.le, integral_rpow (Or.inl (by linarith)),
              show p - 3 + 1 = p - 2 by ring, Real.zero_rpow hp2.ne', sub_zero]
    have hC1_pos : (0 : ℝ) < periodicSobC1 := by rw [periodicSobC1]; norm_num
    have hC2_pos : (0 : ℝ) < periodicSobC2 := by rw [periodicSobC2]; positivity
    have halg : ENNReal.ofReal p *
        (∑ k ∈ F, ENNReal.ofReal (4 * ‖c k‖ ^ 2) * ENNReal.ofReal ((α k) ^ (p - 2) / (p - 2))) ≤
        ENNReal.ofReal ((tildeRConst periodicSobC1 periodicSobC2 p * M) ^ p) := by
      have hterm_le : ∀ k ∈ F, 4 * ‖c k‖ ^ 2 * ((α k) ^ (p - 2) / (p - 2)) ≤
          (8 / (p - 2)) * (periodicSobC2 ^ (p - 2) * p ^ ((p - 2) / 2)) * M ^ (p - 2) *
            ((1 + (k : ℝ) ^ 2) ^ s * ‖c k‖ ^ 2) := by
        intro k hk
        have hk_pos : (0 : ℝ) < (k.natAbs : ℝ) :=
          Nat.cast_pos.mpr (Int.natAbs_pos.mpr fun hkz ↦ h0 (hkz ▸ hk))
        have h16_eq : 16 * (1 - 2 * s) ^ (-(1 / 2 : ℝ)) = periodicSobC2 * p ^ (1 / 2 : ℝ) := by
          rw [h12s_eq, periodicSobC2, Real.div_rpow (by norm_num) hp0.le,
            Real.rpow_neg (by norm_num), Real.rpow_neg hp0.le, div_inv_eq_mul,
            ← Real.sqrt_eq_rpow]
          have hsq2 : (16 : ℝ) * (Real.sqrt 2)⁻¹ = 8 * Real.sqrt 2 := by
            have h2ne : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
            field_simp [h2ne]; nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]
          rw [← mul_assoc, hsq2]
        have hα_pow : (α k) ^ (p - 2) = periodicSobC2 ^ (p - 2) * p ^ ((p - 2) / 2) * M ^ (p - 2) *
            (2 ^ ((p - 2) / p) * (k.natAbs : ℝ) ^ (2 * s)) := by
          have hα_eq : α k = periodicSobC2 * p ^ (1 / 2 : ℝ) * M *
              (2 ^ (1 / p) * (k.natAbs : ℝ) ^ (1 / p)) := by
            dsimp only [α]
            rw [Real.mul_rpow (by norm_num) hk_pos.le,
              show 16 * M * (1 - 2 * s) ^ (-(1 / 2 : ℝ)) =
                (16 * (1 - 2 * s) ^ (-(1 / 2 : ℝ))) * M by ring, h16_eq]
          rw [hα_eq, Real.mul_rpow (by positivity) (by positivity),
            Real.mul_rpow (by positivity) hM_pos.le, Real.mul_rpow hC2_pos.le (by positivity),
            Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hp0.le,
            ← Real.rpow_mul (by norm_num), ← Real.rpow_mul hk_pos.le,
            show (1 / 2 : ℝ) * (p - 2) = (p - 2) / 2 by ring,
            show (1 / p) * (p - 2) = (p - 2) / p by ring]
          have h2s : (p - 2) / p = 2 * s := by
            have : (p - 2) / p = 1 - 2 / p := by field_simp [hp0.ne']
            linarith
          rw [← h2s]
        have h2pow : (2 : ℝ) ^ ((p - 2) / p) ≤ 2 := by
          have hle : (p - 2) / p ≤ 1 := (div_le_one hp0).mpr (by linarith)
          exact (Real.rpow_le_rpow_of_exponent_le (by norm_num) hle).trans_eq (Real.rpow_one 2)
        have hkpow : (k.natAbs : ℝ) ^ (2 * s) ≤ (1 + (k : ℝ) ^ 2) ^ s := by
          have hsq : (k.natAbs : ℝ) ^ 2 = (k : ℝ) ^ 2 := by
            rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs, sq_abs]
          rw [show (2 * s : ℝ) = (2 : ℕ) * s by push_cast; ring, Real.rpow_mul hk_pos.le,
            Real.rpow_natCast, hsq]
          exact Real.rpow_le_rpow (sq_nonneg _) (by linarith) hs0.le
        have hprod_le : 2 ^ ((p - 2) / p) * (k.natAbs : ℝ) ^ (2 * s) ≤
            2 * (1 + (k : ℝ) ^ 2) ^ s := mul_le_mul h2pow hkpow (by positivity) (by norm_num)
        rw [hα_pow]
        let A₀ := 4 * ‖c k‖ ^ 2 *
          (periodicSobC2 ^ (p - 2) * p ^ ((p - 2) / 2) * M ^ (p - 2) / (p - 2))
        have hcoeff_nn : 0 ≤ A₀ := by dsimp only [A₀]; positivity
        calc
          4 * ‖c k‖ ^ 2 * (periodicSobC2 ^ (p - 2) * p ^ ((p - 2) / 2) * M ^ (p - 2) *
              (2 ^ ((p - 2) / p) * (k.natAbs : ℝ) ^ (2 * s)) / (p - 2))
            = A₀ * (2 ^ ((p - 2) / p) * (k.natAbs : ℝ) ^ (2 * s)) := by dsimp only [A₀]; ring
          _ ≤ A₀ * (2 * (1 + (k : ℝ) ^ 2) ^ s) := mul_le_mul_of_nonneg_left hprod_le hcoeff_nn
          _ = 8 / (p - 2) * (periodicSobC2 ^ (p - 2) * p ^ ((p - 2) / 2)) * M ^ (p - 2) *
                ((1 + (k : ℝ) ^ 2) ^ s * ‖c k‖ ^ 2) := by dsimp only [A₀]; ring
      have hsum_real : p * ∑ k ∈ F, 4 * ‖c k‖ ^ 2 * ((α k) ^ (p - 2) / (p - 2)) ≤
          (tildeRConst periodicSobC1 periodicSobC2 p * M) ^ p := by
        have hsum1 : ∑ k ∈ F, 4 * ‖c k‖ ^ 2 * ((α k) ^ (p - 2) / (p - 2)) ≤
            8 / (p - 2) * (periodicSobC2 ^ (p - 2) * p ^ ((p - 2) / 2)) * M ^ (p - 2) * M ^ 2 := by
          rw [show M ^ 2 = ∑ k ∈ F, (1 + (k : ℝ) ^ 2) ^ s * ‖c k‖ ^ 2 from Real.sq_sqrt hM2_nn,
            Finset.mul_sum]
          exact Finset.sum_le_sum hterm_le
        have hMp : M ^ (p - 2) * M ^ 2 = M ^ p := by
          rw [← Real.rpow_natCast M 2, ← Real.rpow_add hM_pos]; congr 1; push_cast; ring
        have hrhs : (tildeRConst periodicSobC1 periodicSobC2 p * M) ^ p =
            8 * (p / (p - 2)) * periodicSobC2 ^ (p - 2) * p ^ ((p - 2) / 2) * M ^ p := by
          rw [Real.mul_rpow (tildeRConst_pos hC1_pos hC2_pos hp).le hM_pos.le, tildeRConst_def,
            ← Real.rpow_mul (by positivity), one_div_mul_cancel hp0.ne', Real.rpow_one,
            periodicSobC1]
        rw [hrhs]
        refine (mul_le_mul_of_nonneg_left hsum1 hp0.le).trans_eq ?_
        calc
          p * (8 / (p - 2) * (periodicSobC2 ^ (p - 2) * p ^ ((p - 2) / 2)) * M ^ (p - 2) * M ^ 2)
            = 8 * (p / (p - 2)) * periodicSobC2 ^ (p - 2) * p ^ ((p - 2) / 2) *
                (M ^ (p - 2) * M ^ 2) := by ring
          _ = 8 * (p / (p - 2)) * periodicSobC2 ^ (p - 2) * p ^ ((p - 2) / 2) * M ^ p := by
              rw [hMp]
      have hlhs_eq : ENNReal.ofReal p *
          (∑ k ∈ F, ENNReal.ofReal (4 * ‖c k‖ ^ 2) * ENNReal.ofReal ((α k) ^ (p - 2) / (p - 2))) =
          ENNReal.ofReal (p * ∑ k ∈ F, 4 * ‖c k‖ ^ 2 * ((α k) ^ (p - 2) / (p - 2))) := by
        rw [ENNReal.ofReal_mul hp0.le,
          ENNReal.ofReal_sum_of_nonneg (fun k hk ↦ by
            have : (0 : ℝ) < (k.natAbs : ℝ) :=
              Nat.cast_pos.mpr (Int.natAbs_pos.mpr fun hkz ↦ h0 (hkz ▸ hk))
            have hα_nn : 0 ≤ α k := by dsimp only [α]; positivity
            positivity)]
        congr 1
        exact Finset.sum_congr rfl fun k _ ↦ (ENNReal.ofReal_mul (by positivity)).symm
      rw [hlhs_eq]
      exact ENNReal.ofReal_le_ofReal hsum_real
    have hpow_le : ENNReal.ofReal p * ∫⁻ t in Set.Ioi (0 : ℝ),
        μ {x | t < ‖trigPolyFun F c x‖} * ENNReal.ofReal (t ^ (p - 1)) ≤
        ENNReal.ofReal ((tildeRConst periodicSobC1 periodicSobC2 p * M) ^ p) :=
      (by gcongr : ENNReal.ofReal p * _ ≤ _).trans halg
    have hnn : 0 ≤ tildeRConst periodicSobC1 periodicSobC2 p * M :=
      mul_nonneg (tildeRConst_pos hC1_pos hC2_pos hp).le hM_nn
    calc
      (ENNReal.ofReal p * ∫⁻ t in Set.Ioi (0 : ℝ),
          μ {x | t < ‖trigPolyFun F c x‖} * ENNReal.ofReal (t ^ (p - 1))) ^ (1 / p)
        ≤ (ENNReal.ofReal ((tildeRConst periodicSobC1 periodicSobC2 p * M) ^ p)) ^ (1 / p) :=
          ENNReal.rpow_le_rpow hpow_le (by positivity)
      _ = ENNReal.ofReal (tildeRConst periodicSobC1 periodicSobC2 p * M) := by
          rw [← ENNReal.ofReal_rpow_of_nonneg hnn hp0.le, ← ENNReal.rpow_mul,
            mul_one_div_cancel hp0.ne', ENNReal.rpow_one]

/-- **Second Case** of Proposition C.2: For an arbitrary trigonometric polynomial,
`eLpNorm f p μ ≤ 2 * tildeRConst 8 (8√2) p * ‖f‖_{H^s}`. -/
private theorem eLpNorm_trigPolyFun_le {p s : ℝ} (hp : 2 < p) (hs : 1 / p + s = 1 / 2)
    (F : Finset ℤ) (c : ℤ → ℂ) :
    eLpNorm (trigPolyFun F c) (ENNReal.ofReal p) (AddCircle.haarAddCircle (T := 2 * Real.pi)) ≤
      ENNReal.ofReal (2 * tildeRConst periodicSobC1 periodicSobC2 p *
        Real.sqrt (∑ k ∈ F, (1 + (k : ℝ) ^ 2) ^ s * ‖c k‖ ^ 2)) := by
  let μ : Measure (AddCircle (2 * Real.pi)) := AddCircle.haarAddCircle (T := 2 * Real.pi)
  let F' : Finset ℤ := F.erase 0
  let c0 : ℂ := if (0 : ℤ) ∈ F then c 0 else 0
  have hp0 : 0 < p := by linarith
  have hp1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := ENNReal.one_le_ofReal.mpr (by linarith)
  have hdecomp : trigPolyFun F c = trigPolyFun F' c + fun _ ↦ c0 := by
    ext x; rw [Pi.add_apply, trigPolyFun, trigPolyFun]
    by_cases h0 : (0 : ℤ) ∈ F
    · simp only [F', c0, h0, ↓reduceIte]
      rw [← Finset.add_sum_erase F _ h0, fourier_zero, mul_one, add_comm]
    · simp only [F', c0, h0, ↓reduceIte, Finset.erase_eq_of_notMem h0, add_zero]
  have htri : eLpNorm (trigPolyFun F c) (ENNReal.ofReal p) μ ≤
      eLpNorm (trigPolyFun F' c) (ENNReal.ofReal p) μ +
        eLpNorm (fun _ : AddCircle (2 * Real.pi) ↦ c0) (ENNReal.ofReal p) μ := by
    rw [hdecomp]; exact eLpNorm_add_le hp1
  have hfirst := eLpNorm_trigPolyFun_zeroMean_le hp hs F' (Finset.notMem_erase 0 F) c
  have hconst : eLpNorm (fun _ : AddCircle (2 * Real.pi) ↦ c0) (ENNReal.ofReal p) μ =
      ENNReal.ofReal ‖c0‖ := by
    rw [eLpNorm_const c0 (ENNReal.ofReal_pos.mpr hp0).ne' (IsProbabilityMeasure.ne_zero μ),
      measure_univ, ENNReal.one_rpow, mul_one, ofReal_norm]
  let M : ℝ := Real.sqrt (∑ k ∈ F, (1 + (k : ℝ) ^ 2) ^ s * ‖c k‖ ^ 2)
  let M' : ℝ := Real.sqrt (∑ k ∈ F', (1 + (k : ℝ) ^ 2) ^ s * ‖c k‖ ^ 2)
  have hM'_le : M' ≤ M := Real.sqrt_le_sqrt (Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.erase_subset 0 F) fun k _ _ ↦ mul_nonneg (Real.rpow_nonneg (one_add_sq_pos k).le _)
      (sq_nonneg _))
  have hc0_le : ‖c0‖ ≤ M := by
    by_cases h0 : (0 : ℤ) ∈ F
    · simp only [c0, h0, ↓reduceIte]
      rw [← Real.sqrt_sq (norm_nonneg (c 0))]
      refine Real.sqrt_le_sqrt ?_
      simpa using Finset.single_le_sum (f := fun k : ℤ ↦ (1 + (k : ℝ) ^ 2) ^ s * ‖c k‖ ^ 2)
        (fun k _ ↦ mul_nonneg (Real.rpow_nonneg (one_add_sq_pos k).le _) (sq_nonneg _)) h0
    · simp only [c0, h0, ↓reduceIte, norm_zero]; exact Real.sqrt_nonneg _
  have hR1 : 1 ≤ tildeRConst periodicSobC1 periodicSobC2 p := one_le_tildeRConst_periodic hp
  have hR_nn : 0 ≤ tildeRConst periodicSobC1 periodicSobC2 p := by linarith
  calc
    eLpNorm (trigPolyFun F c) (ENNReal.ofReal p) μ
      ≤ ENNReal.ofReal (tildeRConst periodicSobC1 periodicSobC2 p * M') + ENNReal.ofReal ‖c0‖ := by
        rw [← hconst]; exact htri.trans (add_le_add_left hfirst _)
    _ = ENNReal.ofReal (tildeRConst periodicSobC1 periodicSobC2 p * M' + ‖c0‖) :=
        (ENNReal.ofReal_add (mul_nonneg hR_nn (Real.sqrt_nonneg _)) (norm_nonneg _)).symm
    _ ≤ ENNReal.ofReal (2 * tildeRConst periodicSobC1 periodicSobC2 p * M) := by
        refine ENNReal.ofReal_le_ofReal ?_
        have h1 := mul_le_mul_of_nonneg_left hM'_le hR_nn
        have h2 := hc0_le.trans (le_mul_of_one_le_left (Real.sqrt_nonneg _) hR1)
        linarith

/-- **Proposition C.2** (`\label{th:ineg-sob72}`): For `p > 2` and `1 / p + s = 1 / 2`, every
`f ∈ H^s_{2π}` belongs to `L^p_{2π}` and satisfies
`‖f‖_{L^p_{2π}} ≤ 2 * tildeRConst periodicSobC1 periodicSobC2 p * ‖f‖_{H^s_{2π}}`. -/
theorem periodicSobolev2Pi_memLp_and_eLpNorm_le {p s : ℝ} (hp : 2 < p)
    (hs : 1 / p + s = 1 / 2) (f : PeriodicSobolev2Pi s) :
    MemLp f.toLp (ENNReal.ofReal p) (AddCircle.haarAddCircle (T := 2 * Real.pi)) ∧
      (eLpNorm f.toLp (ENNReal.ofReal p) (AddCircle.haarAddCircle (T := 2 * Real.pi))).toReal ≤
        2 * tildeRConst periodicSobC1 periodicSobC2 p * ‖f‖ := by
  let μ : Measure (AddCircle (2 * Real.pi)) := AddCircle.haarAddCircle (T := 2 * Real.pi)
  have hp0 : 0 < p := by linarith
  have hs0 : 0 < s := by
    have : 1 / p < 1 / 2 := one_div_lt_one_div_of_lt (by norm_num) hp; linarith
  have hp_ne_zero : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp0).ne'
  have hp_ne_top : ENNReal.ofReal p ≠ ∞ := ENNReal.ofReal_ne_top
  let P : ℕ → AddCircle (2 * Real.pi) → ℂ := fun N ↦
    trigPolyFun (Finset.Icc (-(N : ℤ)) (N : ℤ)) (fourierCoeff f.toLp)
  have hP_ae (N : ℕ) :
      ((partialFourierSum f N).toLp : AddCircle (2 * Real.pi) → ℂ) =ᵐ[μ] P N := by
    rw [partialFourierSum, PeriodicSobolev2Pi.toLp_sum]
    exact lp2Pi_trigPoly_ae_eq (Finset.Icc (-(N : ℤ)) (N : ℤ)) (fourierCoeff f.toLp)
  have htend_L2 : Tendsto (fun N ↦ eLpNorm (P N - (f.toLp : AddCircle (2 * Real.pi) → ℂ)) 2 μ)
      atTop (𝓝 0) := by
    have hnorm0 : Tendsto (fun N ↦ ‖(partialFourierSum f N - f).toLp‖) atTop (𝓝 0) :=
      squeeze_zero (fun _ ↦ norm_nonneg _)
        (fun N ↦ norm_toLp_le_periodicSobolev2Pi hs0.le (partialFourierSum f N - f))
        (tendsto_iff_norm_sub_tendsto_zero.mp (tendsto_partialFourierSum f))
    have hofReal : Tendsto (fun N ↦ ENNReal.ofReal ‖(partialFourierSum f N - f).toLp‖)
        atTop (𝓝 0) := by
      simpa only [Function.comp_def, ENNReal.ofReal_zero] using
        (ENNReal.continuous_ofReal.tendsto 0).comp hnorm0
    refine hofReal.congr fun N ↦ ?_
    have hsub_ae : (P N - (f.toLp : AddCircle (2 * Real.pi) → ℂ)) =ᵐ[μ]
        ((partialFourierSum f N - f).toLp : AddCircle (2 * Real.pi) → ℂ) := by
      filter_upwards [hP_ae N, Lp.coeFn_sub (partialFourierSum f N).toLp f.toLp] with x hx hsub
      change P N x - (f.toLp : AddCircle (2 * Real.pi) → ℂ) x =
        (((partialFourierSum f N).toLp - f.toLp : Lp2Pi 2) : AddCircle (2 * Real.pi) → ℂ) x
      rw [hsub, Pi.sub_apply, hx]
    rw [eLpNorm_congr_ae hsub_ae, Lp.norm_def, ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top _)]
  obtain ⟨ns, _, hns_ae⟩ :=
    (tendstoInMeasure_of_tendsto_eLpNorm (by norm_num) htend_L2).exists_seq_tendsto_ae
  let C : ℝ := 2 * tildeRConst periodicSobC1 periodicSobC2 p * ‖f‖
  have hR_nn : 0 ≤ tildeRConst periodicSobC1 periodicSobC2 p :=
    zero_le_one.trans (one_le_tildeRConst_periodic hp)
  have hC_nn : 0 ≤ C := by dsimp only [C]; positivity
  have hP_bound (N : ℕ) : ∫⁻ x, ‖P N x‖ₑ ^ p ∂μ ≤ ENNReal.ofReal (C ^ p) := by
    have hM_le : Real.sqrt (∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
        (1 + (k : ℝ) ^ 2) ^ s * ‖fourierCoeff f.toLp k‖ ^ 2) ≤ ‖f‖ := by
      rw [← Real.sqrt_sq (norm_nonneg f)]
      refine Real.sqrt_le_sqrt ?_
      rw [norm_sq_periodicSobolev2Pi_eq_tsum]
      exact Summable.sum_le_tsum _
        (fun k _ ↦ mul_nonneg (Real.rpow_nonneg (one_add_sq_pos k).le _) (sq_nonneg _))
        f.summable_weighted
    have hbound2 : eLpNorm (P N) (ENNReal.ofReal p) μ ≤ ENNReal.ofReal C :=
      (eLpNorm_trigPolyFun_le hp hs (Finset.Icc (-(N : ℤ)) (N : ℤ))
        (fourierCoeff f.toLp)).trans (ENNReal.ofReal_le_ofReal (by dsimp only [C]; gcongr))
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp_ne_zero hp_ne_top
      (continuous_trigPolyFun _ _).aestronglyMeasurable, ENNReal.toReal_ofReal hp0.le] at hbound2
    have hr := ENNReal.rpow_le_rpow hbound2 hp0.le
    rw [← ENNReal.rpow_mul, one_div_mul_cancel hp0.ne', ENNReal.rpow_one] at hr
    rw [← ENNReal.ofReal_rpow_of_nonneg hC_nn hp0.le]
    exact hr
  have hfatou : ∫⁻ x, ‖f.toLp x‖ₑ ^ p ∂μ ≤ ENNReal.ofReal (C ^ p) := by
    have hliminf_ae : (fun x ↦ ‖f.toLp x‖ₑ ^ p) =ᵐ[μ]
        fun x ↦ liminf (fun i ↦ ‖P (ns i) x‖ₑ ^ p) atTop := by
      filter_upwards [hns_ae] with x hx
      have hcont : Continuous (fun z : ℂ ↦ ‖z‖ₑ ^ p) :=
        (ENNReal.continuous_rpow_const (y := p)).comp continuous_eNorm
      exact ((hcont.tendsto (f.toLp x)).comp hx).liminf_eq.symm
    rw [lintegral_congr_ae hliminf_ae]
    exact (lintegral_liminf_le fun i ↦
      (continuous_trigPolyFun _ _).measurable.eNorm.pow_const p).trans
      (liminf_le_of_frequently_le' (Filter.Frequently.of_forall fun i ↦ hP_bound (ns i)))
  have heLp_le : eLpNorm f.toLp (ENNReal.ofReal p) μ ≤ ENNReal.ofReal C := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp_ne_zero hp_ne_top
      (Lp.aestronglyMeasurable f.toLp), ENNReal.toReal_ofReal hp0.le]
    calc
      (∫⁻ x, ‖f.toLp x‖ₑ ^ p ∂μ) ^ (1 / p)
        ≤ (ENNReal.ofReal (C ^ p)) ^ (1 / p) := ENNReal.rpow_le_rpow hfatou (by positivity)
      _ = ENNReal.ofReal C := by
        rw [← ENNReal.ofReal_rpow_of_nonneg hC_nn hp0.le, ← ENNReal.rpow_mul,
          mul_one_div_cancel hp0.ne', ENNReal.rpow_one]
  refine ⟨lt_of_le_of_lt heLp_le ENNReal.ofReal_lt_top, ?_⟩
  have htoReal := ENNReal.toReal_mono ENNReal.ofReal_ne_top heLp_le
  rwa [ENNReal.toReal_ofReal hC_nn] at htoReal

/-- **Proposition C.2** (`\label{th:ineg-sob72}`): Continuous linear Sobolev embedding
`H^s_{2π} →L[ℂ] L^p_{2π}` for `p > 2` and `1 / p + s = 1 / 2`. -/
def periodicSobolev2PiToLp {p s : ℝ} (hp : 2 < p) (hs : 1 / p + s = 1 / 2)
    [Fact (1 ≤ ENNReal.ofReal p)] :
    PeriodicSobolev2Pi s →L[ℂ] Lp2Pi (ENNReal.ofReal p) :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ (periodicSobolev2Pi_memLp_and_eLpNorm_le hp hs f).1.toLp f.toLp
      map_add' := fun f g ↦ Lp.ext <|
        (MemLp.coeFn_toLp _).trans <| (Lp.coeFn_add f.toLp g.toLp).trans <|
          ((MemLp.coeFn_toLp _).symm.add (MemLp.coeFn_toLp _).symm).trans (Lp.coeFn_add _ _).symm
      map_smul' := fun c f ↦ Lp.ext <|
        (MemLp.coeFn_toLp _).trans <| (Lp.coeFn_smul c f.toLp).trans <|
          ((MemLp.coeFn_toLp _).symm.const_smul c).trans (Lp.coeFn_smul c _).symm }
    (2 * tildeRConst periodicSobC1 periodicSobC2 p)
    (fun f ↦ by
      rw [LinearMap.coe_mk, AddHom.coe_mk, Lp.norm_def,
        eLpNorm_congr_ae (MemLp.coeFn_toLp (periodicSobolev2Pi_memLp_and_eLpNorm_le hp hs f).1)]
      exact (periodicSobolev2Pi_memLp_and_eLpNorm_le hp hs f).2)

/-- The embedding `periodicSobolev2PiToLp` agrees with `f.toLp` almost everywhere. -/
theorem periodicSobolev2PiToLp_ae_eq {p s : ℝ} (hp : 2 < p) (hs : 1 / p + s = 1 / 2)
    [Fact (1 ≤ ENNReal.ofReal p)] (f : PeriodicSobolev2Pi s) :
    (periodicSobolev2PiToLp hp hs f : AddCircle (2 * Real.pi) → ℂ) =ᵐ[AddCircle.haarAddCircle]
      f.toLp :=
  MemLp.coeFn_toLp (periodicSobolev2Pi_memLp_and_eLpNorm_le hp hs f).1

/-- Operator norm bound for `periodicSobolev2PiToLp`:
`‖periodicSobolev2PiToLp hp hs‖ ≤ 2 * tildeRConst periodicSobC1 periodicSobC2 p`. -/
theorem opNorm_periodicSobolev2PiToLp_le {p s : ℝ} (hp : 2 < p) (hs : 1 / p + s = 1 / 2)
    [Fact (1 ≤ ENNReal.ofReal p)] :
    ‖periodicSobolev2PiToLp hp hs‖ ≤ 2 * tildeRConst periodicSobC1 periodicSobC2 p :=
  LinearMap.mkContinuous_norm_le _ (by linarith [one_le_tildeRConst_periodic hp]) _

/-- **Remark C.2** (`p > 2`): Every `f ∈ H^{1/2}_{2π}` lies in `L^p_{2π}` with
`‖f‖_{L^p_{2π}} ≤ 2 * tildeRConst periodicSobC1 periodicSobC2 p * ‖f‖_{H^{1/2}_{2π}}`. -/
theorem periodicSobolev2Pi_half_memLp_and_eLpNorm_le {p : ℝ} (hp : 2 < p)
    (f : PeriodicSobolev2Pi (1 / 2)) :
    MemLp f.toLp (ENNReal.ofReal p) (AddCircle.haarAddCircle (T := 2 * Real.pi)) ∧
      (eLpNorm f.toLp (ENNReal.ofReal p) (AddCircle.haarAddCircle (T := 2 * Real.pi))).toReal ≤
        2 * tildeRConst periodicSobC1 periodicSobC2 p * ‖f‖ := by
  let s : ℝ := 1 / 2 - 1 / p
  have hs_le : s ≤ 1 / 2 := by
    have : 0 < 1 / p := by positivity
    dsimp only [s]; linarith
  have hmem := periodicSobolev2Pi_memLp_and_eLpNorm_le hp
    (show 1 / p + s = 1 / 2 by dsimp [s]; ring) (periodicSobolev2PiIncl hs_le f)
  rw [periodicSobolev2PiIncl_toLp] at hmem
  exact ⟨hmem.1, hmem.2.trans <| mul_le_mul_of_nonneg_left (norm_periodicSobolev2PiIncl_le hs_le f)
    (by linarith [one_le_tildeRConst_periodic hp])⟩

/-- **Remark C.2** (`p ≥ 2`): Every `f ∈ H^{1/2}_{2π}` lies in `L^p_{2π}`, with constant `1` for
`p = 2` and `2 * tildeRConst periodicSobC1 periodicSobC2 p` for `p > 2`. -/
theorem periodicSobolev2Pi_half_memLp_and_norm_le {p : ℝ} (hp : 2 ≤ p)
    (f : PeriodicSobolev2Pi (1 / 2)) :
    MemLp f.toLp (ENNReal.ofReal p) (AddCircle.haarAddCircle (T := 2 * Real.pi)) ∧
      (eLpNorm f.toLp (ENNReal.ofReal p) (AddCircle.haarAddCircle (T := 2 * Real.pi))).toReal ≤
        (if p = 2 then 1 else 2 * tildeRConst periodicSobC1 periodicSobC2 p) * ‖f‖ := by
  rcases eq_or_lt_of_le hp with rfl | hgt
  · simp only [↓reduceIte, one_mul, ENNReal.ofReal_ofNat]
    refine ⟨Lp.memLp f.toLp, ?_⟩
    rw [← Lp.norm_def]
    exact norm_toLp_le_periodicSobolev2Pi (by norm_num) f
  · simp only [ne_of_gt hgt, ↓reduceIte]
    exact periodicSobolev2Pi_half_memLp_and_eLpNorm_le hgt f

/-- **Remark C.2**: Continuous linear Sobolev embedding `H^{1/2}_{2π} →L[ℂ] L^p_{2π}` for
`p > 2`. -/
def periodicSobolev2PiHalfToLp {p : ℝ} (hp : 2 < p) [Fact (1 ≤ ENNReal.ofReal p)] :
    PeriodicSobolev2Pi (1 / 2) →L[ℂ] Lp2Pi (ENNReal.ofReal p) :=
  have hs_le : 1 / 2 - 1 / p ≤ 1 / 2 := by
    have : 0 < 1 / p := by positivity
    linarith
  (periodicSobolev2PiToLp (s := 1 / 2 - 1 / p) hp (by ring)).comp
    (periodicSobolev2PiIncl hs_le)

theorem opNorm_periodicSobolev2PiHalfToLp_le {p : ℝ} (hp : 2 < p) [Fact (1 ≤ ENNReal.ofReal p)] :
    ‖periodicSobolev2PiHalfToLp hp‖ ≤ 2 * tildeRConst periodicSobC1 periodicSobC2 p := by
  have hs_le : 1 / 2 - 1 / p ≤ 1 / 2 := by
    have : 0 < 1 / p := by positivity
    linarith
  calc
    ‖periodicSobolev2PiHalfToLp hp‖
      ≤ ‖periodicSobolev2PiToLp (s := 1 / 2 - 1 / p) hp (by ring)‖ *
          ‖periodicSobolev2PiIncl hs_le‖ := ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ (2 * tildeRConst periodicSobC1 periodicSobC2 p) * 1 :=
        mul_le_mul (opNorm_periodicSobolev2PiToLp_le hp (by ring))
          (ContinuousLinearMap.opNorm_le_bound _ zero_le_one
            (fun f ↦ by simpa only [one_mul] using norm_periodicSobolev2PiIncl_le hs_le f))
          (norm_nonneg _) (by linarith [one_le_tildeRConst_periodic hp])
    _ = 2 * tildeRConst periodicSobC1 periodicSobC2 p := mul_one _

end Papers.arxiv_2603_00339

end
