module

public import PaperLib.Analysis.SequenceSpace.WeightedLp
public import TauCeti.Analysis.SpecialFunctions.Hermite.Function.Parseval

import PaperLib.Analysis.SpecialFunctions.HermiteAsymptotics.ZeroValues
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Definitions for Diagonal Recovery from Noisy Fourier--Hermite Coefficients

This module formalizes the foundational objects, weighted Wiener classes, exponent families,
summation methods of class `S^\theta`, and minimax/diagonal recovery errors for the uniform
recovery of functions on `ℝ` from `ℓ^p`-perturbed Fourier--Hermite coefficients.

## Main declarations

* **Hermite coefficients and finite-support approximations**:
  `Papers.arxiv_2610_15610.hermiteCoeff`, `Papers.arxiv_2610_15610.hermiteCoeff_eq_integral`,
  `Papers.arxiv_2610_15610.hermiteSeq`, `Papers.arxiv_2610_15610.lpFromFiniteSupport`,
  `Papers.arxiv_2610_15610.coeFn_lpFromFiniteSupport`.
* **Polynomial weight and weighted Wiener classes `W_s^\mu`**:
  `Papers.arxiv_2610_15610.polyWeight`, `Papers.arxiv_2610_15610.memWeightedWienerSpace`,
  `Papers.arxiv_2610_15610.toWeightedLp`, `Papers.arxiv_2610_15610.weightedWienerNorm`,
  `Papers.arxiv_2610_15610.weightedWienerBall`.
* **Critical exponents, logarithmic factors, and optimal truncation**:
  `Papers.arxiv_2610_15610.aExp`, `Papers.arxiv_2610_15610.bExp`,
  `Papers.arxiv_2610_15610.barAExp`, `Papers.arxiv_2610_15610.aPlusExp`,
  `Papers.arxiv_2610_15610.logFactor`, `Papers.arxiv_2610_15610.betaExp`,
  `Papers.arxiv_2610_15610.rhoExp`, `Papers.arxiv_2610_15610.trExp`,
  `Papers.arxiv_2610_15610.optTruncation`.
* **Summation methods `S^\theta`, diagonal methods, and recovery errors**:
  `Papers.arxiv_2610_15610.IsThetaMethod`, `Papers.arxiv_2610_15610.fourierMultiplier`,
  `Papers.arxiv_2610_15610.zygmundMultiplier`, `Papers.arxiv_2610_15610.fullCoeffInclusion`,
  `Papers.arxiv_2610_15610.noiseInclusion`, `Papers.arxiv_2610_15610.diagMethod`,
  `Papers.arxiv_2610_15610.summationMethod`, `Papers.arxiv_2610_15610.diagMethodOp`,
  `Papers.arxiv_2610_15610.recoveryError`, `Papers.arxiv_2610_15610.minimaxError`,
  `Papers.arxiv_2610_15610.diagError`, `Papers.arxiv_2610_15610.two_point_recoveryError_lower`.
* **Continuous `L^\infty` bridge and intended-domain witnesses**:
  `Papers.arxiv_2610_15610.eLpNorm_continuous_eq_iSup`,
  `Papers.arxiv_2610_15610.enorm_le_eLpNorm_of_continuous`,
  `Papers.arxiv_2610_15610.ofReal_abs_le_eLpNorm_of_continuous`,
  `Papers.arxiv_2610_15610.eLpNorm_continuous_le_of_forall_abs_le`,
  `Papers.arxiv_2610_15610.ofReal_abs_le_eLpNorm_of_ae_eq`,
  `Papers.arxiv_2610_15610.ofReal_abs_le_eLpNorm_sub_of_ae_eq`,
  `Papers.arxiv_2610_15610.eLpNorm_sub_le_of_ae_eq`,
  `Papers.arxiv_2610_15610.hermiteFunctionLp_zero_mem_weightedWienerBall`,
  `Papers.arxiv_2610_15610.eLpNorm_hermiteFunction_zero`,
  `Papers.arxiv_2610_15610.eLpNorm_hermiteFunctionLp_zero`.

## Source correspondence

* `HerMin_20261011_en.tex` (`arXiv:2610.15610v1`):
  - Section 2: `hermiteCoeff`, `hermiteSeq`, `eLpNorm_continuous_eq_iSup`,
    `polyWeight`, `memWeightedWienerSpace`, `toWeightedLp`, `weightedWienerNorm`,
    `weightedWienerBall`, `aExp`, `bExp`, `barAExp`, `aPlusExp`, `logFactor`, `IsThetaMethod`,
    `fourierMultiplier`, `zygmundMultiplier`, `summationMethod`, `betaExp`, `rhoExp`, `trExp`,
    `optTruncation`.
  - Section 3: `diagMethod`, `diagMethodOp`, `diagError`,
    `recoveryError`, `minimaxError`.
  - Section 5 (two-point estimate): `two_point_recoveryError_lower`,
    `two_point_minimaxError_lower`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set
open scoped ENNReal BigOperators

namespace Papers.arxiv_2610_15610

/-! ### 1. Hermite coefficients, Hilbert-basis sequences, and finite expansions -/

/-- The `k`-th Fourier--Hermite coefficient `a_k(f) = ⟪h_k, f⟫` of `f ∈ L²(ℝ)`. -/
def hermiteCoeff (f : Lp ℝ 2 (volume : Measure ℝ)) (k : ℕ) : ℝ :=
  inner ℝ (TauCeti.hermiteFunctionLp ℝ k) f

/-- Definitional formula for `hermiteCoeff`. -/
theorem hermiteCoeff_def (f : Lp ℝ 2 (volume : Measure ℝ)) (k : ℕ) :
    hermiteCoeff f k = inner ℝ (TauCeti.hermiteFunctionLp ℝ k) f := rfl

/-- Integral representation `a_k(f) = ∫ x, f(x) * h_k(x) dx` of `hermiteCoeff`. -/
theorem hermiteCoeff_eq_integral (f : Lp ℝ 2 (volume : Measure ℝ)) (k : ℕ) :
    hermiteCoeff f k = ∫ x : ℝ, (f : ℝ → ℝ) x * TauCeti.hermiteFunction k x := by
  rw [hermiteCoeff_def, MeasureTheory.L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [TauCeti.coeFn_hermiteFunctionLp_real k] with x hx
  rw [hx, RCLike.inner_apply, conj_trivial]

@[simp]
theorem hermiteCoeff_zero (k : ℕ) : hermiteCoeff 0 k = 0 := by
  rw [hermiteCoeff_def, inner_zero_right]

@[simp]
theorem hermiteCoeff_add (f g : Lp ℝ 2 (volume : Measure ℝ)) (k : ℕ) :
    hermiteCoeff (f + g) k = hermiteCoeff f k + hermiteCoeff g k := by
  rw [hermiteCoeff_def, inner_add_right, hermiteCoeff_def, hermiteCoeff_def]

@[simp]
theorem hermiteCoeff_neg (f : Lp ℝ 2 (volume : Measure ℝ)) (k : ℕ) :
    hermiteCoeff (-f) k = -hermiteCoeff f k := by
  rw [hermiteCoeff_def, inner_neg_right, hermiteCoeff_def]

@[simp]
theorem hermiteCoeff_sub (f g : Lp ℝ 2 (volume : Measure ℝ)) (k : ℕ) :
    hermiteCoeff (f - g) k = hermiteCoeff f k - hermiteCoeff g k := by
  rw [hermiteCoeff_def, inner_sub_right, hermiteCoeff_def, hermiteCoeff_def]

@[simp]
theorem hermiteCoeff_smul (c : ℝ) (f : Lp ℝ 2 (volume : Measure ℝ)) (k : ℕ) :
    hermiteCoeff (c • f) k = c * hermiteCoeff f k := by
  rw [hermiteCoeff_def, real_inner_smul_right, hermiteCoeff_def]

@[simp]
theorem hermiteCoeff_finset_sum {ι : Type*} (S : Finset ι)
    (F : ι → Lp ℝ 2 (volume : Measure ℝ)) (k : ℕ) :
    hermiteCoeff (∑ i ∈ S, F i) k = ∑ i ∈ S, hermiteCoeff (F i) k := by
  rw [hermiteCoeff_def, inner_sum]
  rfl

@[simp]
theorem hermiteCoeff_hermiteFunctionLp (n k : ℕ) :
    hermiteCoeff (TauCeti.hermiteFunctionLp ℝ n) k = if k = n then 1 else 0 := by
  rw [hermiteCoeff_def, TauCeti.inner_hermiteFunctionLp (𝕜 := ℝ) k n]

/-- Square-summability of Fourier--Hermite coefficients for `f ∈ L²(ℝ)`. -/
theorem summable_sq_hermiteCoeff (f : Lp ℝ 2 (volume : Measure ℝ)) :
    Summable fun k : ℕ ↦ (hermiteCoeff f k) ^ 2 := by
  simpa [hermiteCoeff_def, Real.norm_eq_abs, sq_abs] using
    TauCeti.summable_norm_sq_inner_hermiteFunctionLp (𝕜 := ℝ) f

/-- Parseval's identity in terms of `hermiteCoeff`: `∑' k, a_k(f)² = ‖f‖²`. -/
theorem tsum_sq_hermiteCoeff (f : Lp ℝ 2 (volume : Measure ℝ)) :
    ∑' k : ℕ, (hermiteCoeff f k) ^ 2 = ‖f‖ ^ 2 := by
  simpa [hermiteCoeff_def, Real.norm_eq_abs, sq_abs] using
    TauCeti.tsum_norm_sq_inner_hermiteFunctionLp (𝕜 := ℝ) f

/-- Norm-convergent Fourier--Hermite expansion in `L²(ℝ)`. -/
theorem hasSum_hermiteCoeff_hermiteFunctionLp (f : Lp ℝ 2 (volume : Measure ℝ)) :
    HasSum (fun k : ℕ ↦ hermiteCoeff f k • TauCeti.hermiteFunctionLp ℝ k) f := by
  simpa only [hermiteCoeff_def] using TauCeti.hasSum_hermiteFunctionLp_expansion (𝕜 := ℝ) f

/-- Completeness of the Hermite basis: `f ∈ L²(ℝ)` vanishes if all its coefficients vanish. -/
theorem eq_zero_of_forall_hermiteCoeff_eq_zero {f : Lp ℝ 2 (volume : Measure ℝ)}
    (hf : ∀ k, hermiteCoeff f k = 0) : f = 0 := by
  have hsum := hasSum_hermiteCoeff_hermiteFunctionLp f
  have hzero : (fun k : ℕ ↦ hermiteCoeff f k • TauCeti.hermiteFunctionLp ℝ k) = 0 := by
    ext k; simp [hf k]
  rw [hzero] at hsum
  exact hsum.unique hasSum_zero

/-- Two `L²(ℝ)` functions with identical Fourier--Hermite coefficients are equal. -/
theorem eq_of_forall_hermiteCoeff_eq {f g : Lp ℝ 2 (volume : Measure ℝ)}
    (hfg : ∀ k, hermiteCoeff f k = hermiteCoeff g k) : f = g :=
  sub_eq_zero.mp <| eq_zero_of_forall_hermiteCoeff_eq_zero fun k ↦ by simp [hfg k]

/-- The full Fourier--Hermite coefficient sequence `G f ∈ ℓ²(ℕ, ℝ)` of `f ∈ L²(ℝ)`. -/
def hermiteSeq (f : Lp ℝ 2 (volume : Measure ℝ)) : lp (fun _ : ℕ ↦ ℝ) 2 :=
  (TauCeti.hermiteHilbertBasis ℝ).repr f

/-- Definitional formula for `hermiteSeq`. -/
theorem hermiteSeq_def (f : Lp ℝ 2 (volume : Measure ℝ)) :
    hermiteSeq f = (TauCeti.hermiteHilbertBasis ℝ).repr f := rfl

@[simp, grind =]
theorem hermiteSeq_apply (f : Lp ℝ 2 (volume : Measure ℝ)) (k : ℕ) :
    hermiteSeq f k = hermiteCoeff f k := by
  rw [hermiteSeq_def, TauCeti.hermiteHilbertBasis_repr_apply, hermiteCoeff_def]

@[simp]
theorem norm_hermiteSeq (f : Lp ℝ 2 (volume : Measure ℝ)) : ‖hermiteSeq f‖ = ‖f‖ :=
  (TauCeti.hermiteHilbertBasis ℝ).repr.norm_map f

@[simp]
theorem hermiteSeq_zero : hermiteSeq 0 = 0 :=
  (TauCeti.hermiteHilbertBasis ℝ).repr.map_zero

@[simp]
theorem hermiteSeq_add (f g : Lp ℝ 2 (volume : Measure ℝ)) :
    hermiteSeq (f + g) = hermiteSeq f + hermiteSeq g :=
  (TauCeti.hermiteHilbertBasis ℝ).repr.map_add f g

@[simp]
theorem hermiteSeq_neg (f : Lp ℝ 2 (volume : Measure ℝ)) : hermiteSeq (-f) = -hermiteSeq f :=
  (TauCeti.hermiteHilbertBasis ℝ).repr.map_neg f

@[simp]
theorem hermiteSeq_sub (f g : Lp ℝ 2 (volume : Measure ℝ)) :
    hermiteSeq (f - g) = hermiteSeq f - hermiteSeq g :=
  (TauCeti.hermiteHilbertBasis ℝ).repr.map_sub f g

@[simp]
theorem hermiteSeq_smul (c : ℝ) (f : Lp ℝ 2 (volume : Measure ℝ)) :
    hermiteSeq (c • f) = c • hermiteSeq f :=
  (TauCeti.hermiteHilbertBasis ℝ).repr.map_smul c f

/-- Finite Hermite linear combination `∑ k ∈ S, c k • h_k` in `L²(ℝ)`. -/
def lpFromFiniteSupport (S : Finset ℕ) (c : ℕ → ℝ) : Lp ℝ 2 (volume : Measure ℝ) :=
  ∑ k ∈ S, c k • TauCeti.hermiteFunctionLp ℝ k

/-- Definitional formula for `lpFromFiniteSupport`. -/
theorem lpFromFiniteSupport_def (S : Finset ℕ) (c : ℕ → ℝ) :
    lpFromFiniteSupport S c = ∑ k ∈ S, c k • TauCeti.hermiteFunctionLp ℝ k := rfl

@[simp]
theorem hermiteCoeff_lpFromFiniteSupport (S : Finset ℕ) (c : ℕ → ℝ) (k : ℕ) :
    hermiteCoeff (lpFromFiniteSupport S c) k = if k ∈ S then c k else 0 := by
  classical
  rw [lpFromFiniteSupport_def, hermiteCoeff_finset_sum]
  simp only [hermiteCoeff_smul, hermiteCoeff_hermiteFunctionLp, mul_ite, mul_one, mul_zero]
  by_cases hk : k ∈ S <;> simp [hk]

/-- Almost-everywhere representative of `lpFromFiniteSupport S c` as a finite pointwise sum of
Hermite functions. -/
theorem coeFn_lpFromFiniteSupport (S : Finset ℕ) (c : ℕ → ℝ) :
    (⇑(lpFromFiniteSupport S c) : ℝ → ℝ) =ᵐ[volume]
      fun x ↦ ∑ k ∈ S, c k * TauCeti.hermiteFunction k x := by
  classical
  rw [lpFromFiniteSupport_def]
  induction S using Finset.induction with
  | empty =>
    simp only [Finset.sum_empty]
    filter_upwards [Lp.coeFn_zero ℝ 2 (volume : Measure ℝ)] with x hx
    exact hx
  | insert a S ha ih =>
    simp only [Finset.sum_insert ha]
    have hadd := Lp.coeFn_add (c a • TauCeti.hermiteFunctionLp ℝ a)
      (∑ k ∈ S, c k • TauCeti.hermiteFunctionLp ℝ k)
    have hsmul := Lp.coeFn_smul (c a) (TauCeti.hermiteFunctionLp ℝ a)
    have ha_coe := TauCeti.coeFn_hermiteFunctionLp_real a
    filter_upwards [hadd, hsmul, ha_coe, ih] with x hx1 hx2 hx3 hx4
    rw [hx1, Pi.add_apply, hx2, Pi.smul_apply, smul_eq_mul, hx3, hx4]

/-! ### 2. Polynomial weight and weighted Wiener classes `W_s^\mu` -/

/-- The polynomial weight `k̲^μ = (max 1 k)^μ` used in the Wiener norm `‖·‖_{s,μ}`. -/
def polyWeight (μ : ℝ) (k : ℕ) : ℝ := ((max 1 k : ℕ) : ℝ) ^ μ

/-- Definitional formula for `polyWeight`. -/
theorem polyWeight_def (μ : ℝ) (k : ℕ) : polyWeight μ k = ((max 1 k : ℕ) : ℝ) ^ μ := rfl

/-- Strict positivity of `polyWeight μ k` for all `μ : ℝ` and `k : ℕ`. -/
theorem polyWeight_pos (μ : ℝ) (k : ℕ) : 0 < polyWeight μ k := by
  rw [polyWeight_def]
  exact Real.rpow_pos_of_pos
    (by exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one (le_max_left 1 k)) μ

@[simp]
theorem polyWeight_zero (μ : ℝ) : polyWeight μ 0 = 1 := by
  rw [polyWeight_def]; simp

/-- For `0 < k`, `polyWeight μ k = (k : ℝ) ^ μ`. -/
theorem polyWeight_eq_of_pos (μ : ℝ) {k : ℕ} (hk : 0 < k) : polyWeight μ k = (k : ℝ) ^ μ := by
  rw [polyWeight_def, Nat.max_eq_right hk]

/-- For `0 ≤ μ`, `1 ≤ polyWeight μ k`. -/
theorem polyWeight_one_le {μ : ℝ} (hμ : 0 ≤ μ) (k : ℕ) : 1 ≤ polyWeight μ k := by
  rw [polyWeight_def]
  exact Real.one_le_rpow (by exact_mod_cast le_max_left 1 k) hμ

/-- Monotonicity of `polyWeight μ` in `k` when `0 ≤ μ`. -/
theorem polyWeight_mono {μ : ℝ} (hμ : 0 ≤ μ) {j k : ℕ} (hjk : j ≤ k) :
    polyWeight μ j ≤ polyWeight μ k := by
  rw [polyWeight_def, polyWeight_def]
  exact Real.rpow_le_rpow (by positivity) (by exact_mod_cast max_le_max_left 1 hjk) hμ

/-- Membership in the weighted Wiener space `W_s^μ`: `(polyWeight μ k * |a_k(f)|)_k ∈ ℓ^s`. -/
def memWeightedWienerSpace (s : ℝ≥0∞) (μ : ℝ) (f : Lp ℝ 2 (volume : Measure ℝ)) : Prop :=
  Memℓp (fun k ↦ polyWeight μ k * |hermiteCoeff f k|) s

theorem memWeightedWienerSpace_def (s : ℝ≥0∞) (μ : ℝ) (f : Lp ℝ 2 (volume : Measure ℝ)) :
    memWeightedWienerSpace s μ f ↔ Memℓp (fun k ↦ polyWeight μ k * |hermiteCoeff f k|) s :=
  Iff.rfl

/-- `0` belongs to `memWeightedWienerSpace s μ`. -/
theorem memWeightedWienerSpace_zero (s : ℝ≥0∞) (μ : ℝ) : memWeightedWienerSpace s μ 0 := by
  rw [memWeightedWienerSpace_def]
  simpa using (zero_mem_ℓp' : Memℓp (fun _ : ℕ ↦ (0 : ℝ)) s)

/-- Closure of `memWeightedWienerSpace s μ` under addition. -/
theorem memWeightedWienerSpace.add {s : ℝ≥0∞} {μ : ℝ} {f g : Lp ℝ 2 (volume : Measure ℝ)}
    (hf : memWeightedWienerSpace s μ f) (hg : memWeightedWienerSpace s μ g) :
    memWeightedWienerSpace s μ (f + g) := by
  rw [memWeightedWienerSpace_def] at hf hg ⊢
  refine (hf.add hg).mono fun k ↦ ?_
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (polyWeight_pos μ k), abs_abs, Pi.add_apply,
    hermiteCoeff_add]
  calc
    polyWeight μ k * |hermiteCoeff f k + hermiteCoeff g k|
      ≤ polyWeight μ k * (|hermiteCoeff f k| + |hermiteCoeff g k|) :=
        mul_le_mul_of_nonneg_left (abs_add_le _ _) (polyWeight_pos μ k).le
    _ = polyWeight μ k * |hermiteCoeff f k| + polyWeight μ k * |hermiteCoeff g k| :=
        mul_add _ _ _

/-- Closure of `memWeightedWienerSpace s μ` under negation. -/
theorem memWeightedWienerSpace.neg {s : ℝ≥0∞} {μ : ℝ} {f : Lp ℝ 2 (volume : Measure ℝ)}
    (hf : memWeightedWienerSpace s μ f) : memWeightedWienerSpace s μ (-f) := by
  rw [memWeightedWienerSpace_def] at hf ⊢
  simpa [hermiteCoeff_neg, abs_neg] using hf

theorem memWeightedWienerSpace_neg_iff {s : ℝ≥0∞} {μ : ℝ} {f : Lp ℝ 2 (volume : Measure ℝ)} :
    memWeightedWienerSpace s μ (-f) ↔ memWeightedWienerSpace s μ f :=
  ⟨fun h ↦ by simpa using h.neg, memWeightedWienerSpace.neg⟩

/-- Closure of `memWeightedWienerSpace s μ` under subtraction. -/
theorem memWeightedWienerSpace.sub {s : ℝ≥0∞} {μ : ℝ} {f g : Lp ℝ 2 (volume : Measure ℝ)}
    (hf : memWeightedWienerSpace s μ f) (hg : memWeightedWienerSpace s μ g) :
    memWeightedWienerSpace s μ (f - g) := by
  rw [sub_eq_add_neg]; exact hf.add hg.neg

/-- Closure of `memWeightedWienerSpace s μ` under scalar multiplication. -/
theorem memWeightedWienerSpace.smul {s : ℝ≥0∞} {μ : ℝ} (c : ℝ)
    {f : Lp ℝ 2 (volume : Measure ℝ)} (hf : memWeightedWienerSpace s μ f) :
    memWeightedWienerSpace s μ (c • f) := by
  rw [memWeightedWienerSpace_def] at hf ⊢
  have hpt : (fun k ↦ polyWeight μ k * |hermiteCoeff (c • f) k|) =
      fun k ↦ |c| * (polyWeight μ k * |hermiteCoeff f k|) := by
    ext k; rw [hermiteCoeff_smul, abs_mul]; ring
  rw [hpt]
  exact hf.const_mul |c|

private lemma memWeightedWienerSpace_of_finite_support {s : ℝ≥0∞} {μ : ℝ}
    {f : Lp ℝ 2 (volume : Measure ℝ)} (S : Finset ℕ) (hS : ∀ k ∉ S, hermiteCoeff f k = 0) :
    memWeightedWienerSpace s μ f := by
  rw [memWeightedWienerSpace_def]
  refine (memℓp_zero (S.finite_toSet.subset fun k hk ↦ ?_)).of_exponent_ge bot_le
  rw [Set.mem_ofPred_eq] at hk
  by_contra hkS
  exact hk (by simp [hS k hkS])

/-- Every finite Hermite linear combination belongs to `memWeightedWienerSpace s μ`. -/
theorem memWeightedWienerSpace_lpFromFiniteSupport (s : ℝ≥0∞) (μ : ℝ) (S : Finset ℕ)
    (c : ℕ → ℝ) : memWeightedWienerSpace s μ (lpFromFiniteSupport S c) :=
  memWeightedWienerSpace_of_finite_support S fun k hk ↦ by simp [hk]

/-- Series summability characterization of `memWeightedWienerSpace` for `0 < s.toReal`. -/
theorem memWeightedWienerSpace_iff_summable {s : ℝ≥0∞} (hs : 0 < s.toReal) {μ : ℝ}
    {f : Lp ℝ 2 (volume : Measure ℝ)} :
    memWeightedWienerSpace s μ f ↔
      Summable fun k : ℕ ↦ (polyWeight μ k * |hermiteCoeff f k|) ^ s.toReal := by
  rw [memWeightedWienerSpace_def, memℓp_gen_iff hs]
  refine summable_congr fun k ↦ ?_
  rw [Real.norm_of_nonneg (mul_nonneg (polyWeight_pos μ k).le (abs_nonneg _))]

/-- Boundedness characterization of `memWeightedWienerSpace ⊤ μ`. -/
theorem memWeightedWienerSpace_top_iff {μ : ℝ} {f : Lp ℝ 2 (volume : Measure ℝ)} :
    memWeightedWienerSpace ⊤ μ f ↔
      BddAbove (Set.range fun k : ℕ ↦ polyWeight μ k * |hermiteCoeff f k|) := by
  rw [memWeightedWienerSpace_def, memℓp_infty_iff]
  have hrange : (Set.range fun k : ℕ ↦ ‖polyWeight μ k * |hermiteCoeff f k|‖) =
      Set.range fun k : ℕ ↦ polyWeight μ k * |hermiteCoeff f k| := by
    ext r; simp [Real.norm_of_nonneg (mul_nonneg (polyWeight_pos μ _).le (abs_nonneg _))]
  rw [hrange]

/-- View `f ∈ W_s^μ` as an element of `SequenceSpace.WeightedLp s (polyWeight μ)`. -/
def toWeightedLp (s : ℝ≥0∞) (μ : ℝ) (f : Lp ℝ 2 (volume : Measure ℝ))
    (hf : memWeightedWienerSpace s μ f) :
    SequenceSpace.WeightedLp s (polyWeight μ) (polyWeight_pos μ) ℝ :=
  SequenceSpace.WeightedLp.ofMemℓp (hermiteCoeff f) (by
    simpa only [memWeightedWienerSpace_def, Real.norm_eq_abs] using hf)

theorem toWeightedLp_def (s : ℝ≥0∞) (μ : ℝ) (f : Lp ℝ 2 (volume : Measure ℝ))
    (hf : memWeightedWienerSpace s μ f) :
    toWeightedLp s μ f hf = SequenceSpace.WeightedLp.ofMemℓp (hermiteCoeff f) (by
      simpa only [memWeightedWienerSpace_def, Real.norm_eq_abs] using hf) := rfl

@[simp, grind =]
theorem toWeightedLp_apply (s : ℝ≥0∞) (μ : ℝ) (f : Lp ℝ 2 (volume : Measure ℝ))
    (hf : memWeightedWienerSpace s μ f) (k : ℕ) :
    toWeightedLp s μ f hf k = hermiteCoeff f k := rfl

/-- The weighted Wiener norm `‖f‖_{s,μ}` (totalized to `0` outside `W_s^μ`). -/
def weightedWienerNorm (s : ℝ≥0∞) (μ : ℝ) (f : Lp ℝ 2 (volume : Measure ℝ)) : ℝ :=
  by classical exact if h : memWeightedWienerSpace s μ f then ‖toWeightedLp s μ f h‖ else 0

theorem weightedWienerNorm_def (s : ℝ≥0∞) (μ : ℝ) (f : Lp ℝ 2 (volume : Measure ℝ)) :
    weightedWienerNorm s μ f =
      by classical exact if h : memWeightedWienerSpace s μ f then ‖toWeightedLp s μ f h‖ else 0 :=
  rfl

/-- Inside `W_s^μ`, `weightedWienerNorm s μ f` equals `‖toWeightedLp s μ f hf‖`. -/
theorem weightedWienerNorm_eq_norm_toWeightedLp {s : ℝ≥0∞} {μ : ℝ}
    {f : Lp ℝ 2 (volume : Measure ℝ)} (hf : memWeightedWienerSpace s μ f) :
    weightedWienerNorm s μ f = ‖toWeightedLp s μ f hf‖ := by
  classical rw [weightedWienerNorm_def, dite_eq_left]

/-- Outside `W_s^μ`, `weightedWienerNorm s μ f = 0`. -/
theorem weightedWienerNorm_eq_zero_of_not_mem {s : ℝ≥0∞} {μ : ℝ}
    {f : Lp ℝ 2 (volume : Measure ℝ)} (hf : ¬memWeightedWienerSpace s μ f) :
    weightedWienerNorm s μ f = 0 := by
  classical rw [weightedWienerNorm_def, dite_eq_right]; exact fun h ↦ (hf h).elim

/-- Nonnegativity of `weightedWienerNorm`. -/
theorem weightedWienerNorm_nonneg (s : ℝ≥0∞) (μ : ℝ) (f : Lp ℝ 2 (volume : Measure ℝ)) :
    0 ≤ weightedWienerNorm s μ f := by
  by_cases hf : memWeightedWienerSpace s μ f
  · rw [weightedWienerNorm_eq_norm_toWeightedLp hf]
    exact SequenceSpace.WeightedLp.norm_nonneg' _
  · rw [weightedWienerNorm_eq_zero_of_not_mem hf]

@[simp]
theorem weightedWienerNorm_zero (s : ℝ≥0∞) (μ : ℝ) : weightedWienerNorm s μ 0 = 0 := by
  rw [weightedWienerNorm_eq_norm_toWeightedLp (memWeightedWienerSpace_zero s μ)]
  have h0 : toWeightedLp s μ 0 (memWeightedWienerSpace_zero s μ) = 0 := by
    ext k; simp [toWeightedLp_apply]
  rw [h0]
  exact lp.norm_zero

/-- Negation invariance of `weightedWienerNorm`. -/
theorem weightedWienerNorm_neg (s : ℝ≥0∞) (μ : ℝ) (f : Lp ℝ 2 (volume : Measure ℝ)) :
    weightedWienerNorm s μ (-f) = weightedWienerNorm s μ f := by
  by_cases hf : memWeightedWienerSpace s μ f
  · have hneg : memWeightedWienerSpace s μ (-f) := hf.neg
    rw [weightedWienerNorm_eq_norm_toWeightedLp hneg, weightedWienerNorm_eq_norm_toWeightedLp hf]
    have heq : (toWeightedLp s μ (-f) hneg).toLp = -(toWeightedLp s μ f hf).toLp := by
      ext k; change toWeightedLp s μ (-f) hneg k = -(toWeightedLp s μ f hf k)
      simp [toWeightedLp_apply]
    change ‖(toWeightedLp s μ (-f) hneg).toLp‖ = ‖(toWeightedLp s μ f hf).toLp‖
    rw [heq, lp.norm_neg]
  · have hneg : ¬memWeightedWienerSpace s μ (-f) := by rwa [memWeightedWienerSpace_neg_iff]
    rw [weightedWienerNorm_eq_zero_of_not_mem hneg, weightedWienerNorm_eq_zero_of_not_mem hf]

/-- Homogeneity of `weightedWienerNorm` for `s ≠ 0`. -/
theorem weightedWienerNorm_smul {s : ℝ≥0∞} (hs : s ≠ 0) (μ c : ℝ)
    (f : Lp ℝ 2 (volume : Measure ℝ)) :
    weightedWienerNorm s μ (c • f) = |c| * weightedWienerNorm s μ f := by
  by_cases hc : c = 0
  · subst hc; simp
  · by_cases hf : memWeightedWienerSpace s μ f
    · have hcf : memWeightedWienerSpace s μ (c • f) := hf.smul c
      rw [weightedWienerNorm_eq_norm_toWeightedLp hcf, weightedWienerNorm_eq_norm_toWeightedLp hf]
      have heq : (toWeightedLp s μ (c • f) hcf).toLp = c • (toWeightedLp s μ f hf).toLp := by
        ext k; change toWeightedLp s μ (c • f) hcf k = c * toWeightedLp s μ f hf k
        simp [toWeightedLp_apply]
      change ‖(toWeightedLp s μ (c • f) hcf).toLp‖ = |c| * ‖(toWeightedLp s μ f hf).toLp‖
      rw [heq, lp.norm_const_smul hs, Real.norm_eq_abs]
    · have hcf : ¬memWeightedWienerSpace s μ (c • f) := fun hmem ↦
        hf (by simpa [inv_smul_smul₀ hc] using hmem.smul c⁻¹)
      rw [weightedWienerNorm_eq_zero_of_not_mem hcf, weightedWienerNorm_eq_zero_of_not_mem hf,
        mul_zero]

/-- Series formula for `weightedWienerNorm` when `0 < s.toReal` (equivalently `0 < s < ⊤`). -/
theorem weightedWienerNorm_eq_tsum_rpow {s : ℝ≥0∞} (hs : 0 < s.toReal) {μ : ℝ}
    {f : Lp ℝ 2 (volume : Measure ℝ)} (hf : memWeightedWienerSpace s μ f) :
    weightedWienerNorm s μ f =
      (∑' k : ℕ, (polyWeight μ k * |hermiteCoeff f k|) ^ s.toReal) ^ (1 / s.toReal) := by
  rw [weightedWienerNorm_eq_norm_toWeightedLp hf, SequenceSpace.WeightedLp.norm_eq_tsum_rpow_mul hs]
  rfl

/-- Supremum formula for `weightedWienerNorm ⊤`. -/
theorem weightedWienerNorm_eq_ciSup {μ : ℝ} {f : Lp ℝ 2 (volume : Measure ℝ)}
    (hf : memWeightedWienerSpace ⊤ μ f) :
    weightedWienerNorm ⊤ μ f = ⨆ k : ℕ, polyWeight μ k * |hermiteCoeff f k| := by
  rw [weightedWienerNorm_eq_norm_toWeightedLp hf, SequenceSpace.WeightedLp.norm_eq_ciSup_mul]
  rfl

/-- Upper bound on `weightedWienerNorm ⊤` from a uniform weighted coefficient bound. -/
theorem weightedWienerNorm_le_of_forall_mul_le {μ : ℝ} {f : Lp ℝ 2 (volume : Measure ℝ)}
    {C : ℝ} (hC : 0 ≤ C) (h : ∀ k : ℕ, polyWeight μ k * |hermiteCoeff f k| ≤ C) :
    weightedWienerNorm ⊤ μ f ≤ C := by
  have hf : memWeightedWienerSpace ⊤ μ f :=
    memWeightedWienerSpace_top_iff.mpr ⟨C, by rintro _ ⟨k, rfl⟩; exact h k⟩
  rw [weightedWienerNorm_eq_norm_toWeightedLp hf]
  refine SequenceSpace.WeightedLp.norm_le_of_forall_mul_le _ hC fun k ↦ ?_
  simpa only [toWeightedLp_apply, Real.norm_eq_abs] using h k

/-- Each weighted coefficient is bounded by `weightedWienerNorm s μ f` when `s ≠ 0`. -/
theorem norm_mul_hermiteCoeff_le_weightedWienerNorm {s : ℝ≥0∞} (hs : s ≠ 0) {μ : ℝ}
    {f : Lp ℝ 2 (volume : Measure ℝ)} (hf : memWeightedWienerSpace s μ f) (k : ℕ) :
    polyWeight μ k * |hermiteCoeff f k| ≤ weightedWienerNorm s μ f := by
  rw [weightedWienerNorm_eq_norm_toWeightedLp hf]
  simpa only [toWeightedLp_apply, Real.norm_eq_abs] using
    SequenceSpace.WeightedLp.norm_mul_apply_le_norm hs (toWeightedLp s μ f hf) k

/-- Exact finite-sum formula for `weightedWienerNorm` of `lpFromFiniteSupport S c` when
`0 < s.toReal`. -/
theorem weightedWienerNorm_lpFromFiniteSupport_eq_sum {s : ℝ≥0∞} (hs : 0 < s.toReal) (μ : ℝ)
    (S : Finset ℕ) (c : ℕ → ℝ) :
    weightedWienerNorm s μ (lpFromFiniteSupport S c) =
      (∑ k ∈ S, (polyWeight μ k * |c k|) ^ s.toReal) ^ (1 / s.toReal) := by
  rw [weightedWienerNorm_eq_tsum_rpow hs (memWeightedWienerSpace_lpFromFiniteSupport s μ S c)]
  have hsupp : ∀ k ∉ S, (polyWeight μ k * |hermiteCoeff (lpFromFiniteSupport S c) k|) ^ s.toReal =
      0 := fun k hk ↦ by simp [hk, Real.zero_rpow hs.ne']
  rw [tsum_eq_sum hsupp]
  congr 1
  exact Finset.sum_congr rfl fun k hk ↦ by simp [hk]

/-- Unified weighted Wiener norm bound for finite-support Hermite combinations:
`‖lpFromFiniteSupport S c‖_{s,μ} ≤ C * |S|^{1/s}` for `0 < s ≤ ⊤`. -/
theorem weightedWienerNorm_lpFromFiniteSupport_le {s : ℝ≥0∞} (hs : 0 < s) {μ : ℝ}
    (S : Finset ℕ) (c : ℕ → ℝ) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ k ∈ S, polyWeight μ k * |c k| ≤ C) :
    weightedWienerNorm s μ (lpFromFiniteSupport S c) ≤ C * (S.card : ℝ) ^ (s⁻¹).toReal := by
  rcases eq_or_ne s ⊤ with rfl | hs_top
  · simp only [ENNReal.inv_top, ENNReal.toReal_zero, Real.rpow_zero, mul_one]
    refine weightedWienerNorm_le_of_forall_mul_le hC fun k ↦ ?_
    rw [hermiteCoeff_lpFromFiniteSupport]
    split_ifs with hk
    · exact h k hk
    · simpa using hC
  · have hs0 : 0 < s.toReal := ENNReal.toReal_pos hs.ne' hs_top
    rw [weightedWienerNorm_lpFromFiniteSupport_eq_sum hs0 μ S c]
    have hsum : ∑ k ∈ S, (polyWeight μ k * |c k|) ^ s.toReal ≤ (S.card : ℝ) * C ^ s.toReal := by
      calc
        ∑ k ∈ S, (polyWeight μ k * |c k|) ^ s.toReal
          ≤ ∑ _k ∈ S, C ^ s.toReal := Finset.sum_le_sum fun k hk ↦
              Real.rpow_le_rpow (mul_nonneg (polyWeight_pos μ k).le (abs_nonneg _)) (h k hk) hs0.le
        _ = (S.card : ℝ) * C ^ s.toReal := by rw [Finset.sum_const, nsmul_eq_mul]
    have hsum_nn : 0 ≤ ∑ k ∈ S, (polyWeight μ k * |c k|) ^ s.toReal :=
      Finset.sum_nonneg fun k _ ↦
        Real.rpow_nonneg (mul_nonneg (polyWeight_pos μ k).le (abs_nonneg _)) _
    calc
      (∑ k ∈ S, (polyWeight μ k * |c k|) ^ s.toReal) ^ (1 / s.toReal)
        ≤ ((S.card : ℝ) * C ^ s.toReal) ^ (1 / s.toReal) :=
          Real.rpow_le_rpow hsum_nn hsum (one_div_nonneg.mpr hs0.le)
      _ = (S.card : ℝ) ^ (1 / s.toReal) * (C ^ s.toReal) ^ (1 / s.toReal) :=
          Real.mul_rpow (Nat.cast_nonneg _) (Real.rpow_nonneg hC _)
      _ = C * (S.card : ℝ) ^ (s⁻¹).toReal := by
          rw [← Real.rpow_mul hC, mul_one_div_cancel hs0.ne', Real.rpow_one,
            ENNReal.toReal_inv, one_div, mul_comm]

/-- The unit ball `{f ∈ W_s^μ : ‖f‖_{s,μ} ≤ 1}` of the weighted Wiener space. -/
def weightedWienerBall (s : ℝ≥0∞) (μ : ℝ) : Set (Lp ℝ 2 (volume : Measure ℝ)) :=
  {f | ∃ h : memWeightedWienerSpace s μ f, ‖toWeightedLp s μ f h‖ ≤ 1}

theorem mem_weightedWienerBall_iff {s : ℝ≥0∞} {μ : ℝ} {f : Lp ℝ 2 (volume : Measure ℝ)} :
    f ∈ weightedWienerBall s μ ↔ memWeightedWienerSpace s μ f ∧ weightedWienerNorm s μ f ≤ 1 := by
  constructor
  · rintro ⟨h, hnorm⟩; exact ⟨h, (weightedWienerNorm_eq_norm_toWeightedLp h).symm ▸ hnorm⟩
  · rintro ⟨h, hnorm⟩; exact ⟨h, (weightedWienerNorm_eq_norm_toWeightedLp h) ▸ hnorm⟩

/-- `0` lies in `weightedWienerBall s μ`. -/
theorem zero_mem_weightedWienerBall (s : ℝ≥0∞) (μ : ℝ) :
    (0 : Lp ℝ 2 (volume : Measure ℝ)) ∈ weightedWienerBall s μ :=
  mem_weightedWienerBall_iff.mpr ⟨memWeightedWienerSpace_zero s μ, by simp⟩

/-- `weightedWienerBall s μ` is symmetric under negation. -/
theorem neg_mem_weightedWienerBall {s : ℝ≥0∞} {μ : ℝ} {f : Lp ℝ 2 (volume : Measure ℝ)}
    (hf : f ∈ weightedWienerBall s μ) : -f ∈ weightedWienerBall s μ := by
  rw [mem_weightedWienerBall_iff] at hf ⊢
  exact ⟨hf.1.neg, by simpa [weightedWienerNorm_neg] using hf.2⟩

/-- `weightedWienerBall s μ` is closed under scaling by `|c| ≤ 1` when `s ≠ 0`. -/
theorem smul_mem_weightedWienerBall {s : ℝ≥0∞} (hs : s ≠ 0) {μ c : ℝ} (hc : |c| ≤ 1)
    {f : Lp ℝ 2 (volume : Measure ℝ)} (hf : f ∈ weightedWienerBall s μ) :
    c • f ∈ weightedWienerBall s μ := by
  rw [mem_weightedWienerBall_iff] at hf ⊢
  refine ⟨hf.1.smul c, ?_⟩
  rw [weightedWienerNorm_smul hs]
  simpa using mul_le_mul hc hf.2 (weightedWienerNorm_nonneg s μ f) zero_le_one

/-! ### 3. Exponents, logarithmic factors, and optimal truncation level -/

/-- The exponent `a(s) = 3/4 - 1/s` (with `1/∞ = 0`). -/
def aExp (s : ℝ≥0∞) : ℝ := 3 / 4 - (s⁻¹).toReal

theorem aExp_def (s : ℝ≥0∞) : aExp s = 3 / 4 - (s⁻¹).toReal := rfl

/-- The exponent `b(s) = 1/4 - 1/(3s)` (with `1/∞ = 0`). -/
def bExp (s : ℝ≥0∞) : ℝ := 1 / 4 - (s⁻¹).toReal / 3

theorem bExp_def (s : ℝ≥0∞) : bExp s = 1 / 4 - (s⁻¹).toReal / 3 := rfl

/-- The combined class exponent `\bar a(s) = max(a(s), b(s))`. -/
def barAExp (s : ℝ≥0∞) : ℝ := max (aExp s) (bExp s)

theorem barAExp_def (s : ℝ≥0∞) : barAExp s = max (aExp s) (bExp s) := rfl

/-- The positive noise exponent `a_+(p) = max(3/4 - 1/p, 0)`. -/
def aPlusExp (p : ℝ≥0∞) : ℝ := max (aExp p) 0

theorem aPlusExp_def (p : ℝ≥0∞) : aPlusExp p = max (aExp p) 0 := rfl

/-- Identity `b(s) = a(s) / 3`. -/
theorem bExp_eq_aExp_div_three (s : ℝ≥0∞) : bExp s = aExp s / 3 := by
  rw [bExp_def, aExp_def]; ring

private lemma inv_toReal_four_thirds : (((4 / 3 : ℝ≥0∞)⁻¹)).toReal = 3 / 4 := by
  have h : (4 / 3 : ℝ≥0∞)⁻¹ = 3 / 4 := ENNReal.inv_div (Or.inl (by norm_num)) (Or.inl (by norm_num))
  rw [h, ENNReal.toReal_div]; norm_num

private lemma four_thirds_ne_zero : (4 / 3 : ℝ≥0∞) ≠ 0 := by norm_num

/-- At `s = 4/3`, `a(4/3) = 0`. -/
theorem aExp_four_thirds : aExp (4 / 3 : ℝ≥0∞) = 0 := by
  rw [aExp_def, inv_toReal_four_thirds]; norm_num

/-- At `s = 4/3`, `b(4/3) = 0`. -/
theorem bExp_four_thirds : bExp (4 / 3 : ℝ≥0∞) = 0 := by
  rw [bExp_eq_aExp_div_three, aExp_four_thirds, zero_div]

@[simp]
theorem barAExp_four_thirds : barAExp (4 / 3 : ℝ≥0∞) = 0 := by
  rw [barAExp_def, aExp_four_thirds, bExp_four_thirds, max_self]

/-- For `4/3 < s`, `0 < a(s)`. -/
theorem aExp_pos {s : ℝ≥0∞} (hs : (4 / 3 : ℝ≥0∞) < s) : 0 < aExp s := by
  have htoReal : (s⁻¹).toReal < 3 / 4 := by
    simpa only [inv_toReal_four_thirds] using
      ENNReal.toReal_strict_mono (ENNReal.inv_ne_top.mpr four_thirds_ne_zero)
        (ENNReal.inv_lt_inv.mpr hs)
  rw [aExp_def]; linarith

/-- For `4/3 ≤ s`, `0 ≤ a(s)`. -/
theorem aExp_nonneg {s : ℝ≥0∞} (hs : (4 / 3 : ℝ≥0∞) ≤ s) : 0 ≤ aExp s := by
  have htoReal : (s⁻¹).toReal ≤ 3 / 4 := by
    simpa only [inv_toReal_four_thirds] using
      ENNReal.toReal_mono (ENNReal.inv_ne_top.mpr four_thirds_ne_zero) (ENNReal.inv_le_inv.mpr hs)
  rw [aExp_def]; linarith

/-- For `0 < s ≤ 4/3`, `a(s) ≤ 0`. -/
theorem aExp_nonpos {s : ℝ≥0∞} (hs0 : 0 < s) (hs : s ≤ (4 / 3 : ℝ≥0∞)) : aExp s ≤ 0 := by
  have htoReal : 3 / 4 ≤ (s⁻¹).toReal := by
    simpa only [inv_toReal_four_thirds] using
      ENNReal.toReal_mono (ENNReal.inv_ne_top.mpr hs0.ne') (ENNReal.inv_le_inv.mpr hs)
  rw [aExp_def]; linarith

/-- For `0 < s < 4/3`, `a(s) < 0`. -/
theorem aExp_neg {s : ℝ≥0∞} (hs0 : 0 < s) (hs : s < (4 / 3 : ℝ≥0∞)) : aExp s < 0 := by
  have htoReal : 3 / 4 < (s⁻¹).toReal := by
    simpa only [inv_toReal_four_thirds] using
      ENNReal.toReal_strict_mono (ENNReal.inv_ne_top.mpr hs0.ne') (ENNReal.inv_lt_inv.mpr hs)
  rw [aExp_def]; linarith

/-- For `4/3 ≤ s`, `\bar a(s) = a(s)`. -/
theorem barAExp_eq_aExp {s : ℝ≥0∞} (hs : (4 / 3 : ℝ≥0∞) ≤ s) : barAExp s = aExp s := by
  rw [barAExp_def, bExp_eq_aExp_div_three]; exact max_eq_left (by linarith [aExp_nonneg hs])

/-- For `0 < s ≤ 4/3`, `\bar a(s) = b(s)`. -/
theorem barAExp_eq_bExp {s : ℝ≥0∞} (hs0 : 0 < s) (hs : s ≤ (4 / 3 : ℝ≥0∞)) :
    barAExp s = bExp s := by
  rw [barAExp_def, bExp_eq_aExp_div_three]; exact max_eq_right (by linarith [aExp_nonpos hs0 hs])

/-- For `4/3 < s`, `0 < \bar a(s)`. -/
theorem barAExp_pos {s : ℝ≥0∞} (hs : (4 / 3 : ℝ≥0∞) < s) : 0 < barAExp s := by
  rw [barAExp_eq_aExp hs.le]; exact aExp_pos hs

/-- For `0 < s < 4/3`, `\bar a(s) < 0`. -/
theorem barAExp_neg {s : ℝ≥0∞} (hs0 : 0 < s) (hs : s < (4 / 3 : ℝ≥0∞)) : barAExp s < 0 := by
  rw [barAExp_eq_bExp hs0 hs.le, bExp_eq_aExp_div_three]; linarith [aExp_neg hs0 hs]

/-- For `4/3 ≤ p`, `a_+(p) = a(p)`. -/
theorem aPlusExp_eq_aExp {p : ℝ≥0∞} (hp : (4 / 3 : ℝ≥0∞) ≤ p) : aPlusExp p = aExp p := by
  rw [aPlusExp_def]; exact max_eq_left (aExp_nonneg hp)

/-- For `0 < p ≤ 4/3`, `a_+(p) = 0`. -/
theorem aPlusExp_eq_zero {p : ℝ≥0∞} (hp0 : 0 < p) (hp : p ≤ (4 / 3 : ℝ≥0∞)) : aPlusExp p = 0 := by
  rw [aPlusExp_def]; exact max_eq_right (aExp_nonpos hp0 hp)

/-- Nonnegativity of `aPlusExp p`. -/
theorem aPlusExp_nonneg (p : ℝ≥0∞) : 0 ≤ aPlusExp p := by
  rw [aPlusExp_def]; exact le_max_right _ _

/-- For `4/3 < p`, `0 < a_+(p)`. -/
theorem aPlusExp_pos {p : ℝ≥0∞} (hp : (4 / 3 : ℝ≥0∞) < p) : 0 < aPlusExp p := by
  rw [aPlusExp_eq_aExp hp.le]; exact aExp_pos hp

/-- Reciprocal relation `1 / q = 1 - 1 / s` in `.toReal` for `q = ENNReal.conjExponent s`. -/
theorem inv_toReal_conjExponent {s : ℝ≥0∞} (hs : 1 ≤ s) :
    ((ENNReal.conjExponent s)⁻¹).toReal = 1 - (s⁻¹).toReal := by
  have hconj := ENNReal.HolderConjugate.conjExponent hs
  have hs_ne : s⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.mpr (zero_lt_one.trans_le hs).ne'
  have hq_ne : (ENNReal.conjExponent s)⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.mpr hconj.symm.ne_zero
  have hsum_real : (s⁻¹).toReal + ((ENNReal.conjExponent s)⁻¹).toReal = 1 := by
    rw [← ENNReal.toReal_add hs_ne hq_ne, hconj.inv_add_inv_eq_one, ENNReal.toReal_one]
  linarith

private lemma conjExponent_ne_top {s : ℝ≥0∞} (hs : 1 < s) : ENNReal.conjExponent s ≠ ⊤ := by
  rw [ENNReal.conjExponent]
  exact ENNReal.add_ne_top.mpr ⟨ENNReal.one_ne_top, ENNReal.inv_ne_top.mpr (tsub_pos_of_lt hs).ne'⟩

/-- For `1 < s`, `q * a(s) = 1 - q / 4` where `q = ENNReal.conjExponent s`. -/
theorem toReal_conjExponent_mul_aExp {s : ℝ≥0∞} (hs : 1 < s) :
    (ENNReal.conjExponent s).toReal * aExp s = 1 - (ENNReal.conjExponent s).toReal / 4 := by
  have hconj := ENNReal.HolderConjugate.conjExponent hs.le
  have hq_pos : 0 < (ENNReal.conjExponent s).toReal :=
    ENNReal.toReal_pos hconj.symm.ne_zero (conjExponent_ne_top hs)
  have hinv := inv_toReal_conjExponent hs.le
  rw [ENNReal.toReal_inv] at hinv
  rw [aExp_def, show (s⁻¹).toReal = 1 - ((ENNReal.conjExponent s).toReal)⁻¹ by linarith]
  field_simp [hq_pos.ne']; ring

/-- For `1 < s`, `q * b(s) = (4 - q) / 12` where `q = ENNReal.conjExponent s`. -/
theorem toReal_conjExponent_mul_bExp {s : ℝ≥0∞} (hs : 1 < s) :
    (ENNReal.conjExponent s).toReal * bExp s = (4 - (ENNReal.conjExponent s).toReal) / 12 := by
  rw [bExp_eq_aExp_div_three, ← mul_div_assoc, toReal_conjExponent_mul_aExp hs]; ring

/-- Critical logarithmic factor `L_s(N)`: `(log(2 + N))^{1/4}` for `s = 4/3`, `1` otherwise. -/
def logFactor (s : ℝ≥0∞) (N : ℕ) : ℝ :=
  by classical exact if s = (4 / 3 : ℝ≥0∞) then (Real.log (2 + (N : ℝ))) ^ (1 / 4 : ℝ) else 1

theorem logFactor_def (s : ℝ≥0∞) (N : ℕ) :
    logFactor s N =
      by classical exact if s = (4 / 3 : ℝ≥0∞) then (Real.log (2 + (N : ℝ))) ^ (1 / 4 : ℝ) else 1 :=
  rfl

@[simp]
theorem logFactor_four_thirds (N : ℕ) :
    logFactor (4 / 3 : ℝ≥0∞) N = (Real.log (2 + (N : ℝ))) ^ (1 / 4 : ℝ) := by
  classical rw [logFactor_def, ite_eq_left rfl]

/-- Away from `s = 4/3`, `logFactor s N = 1`. -/
theorem logFactor_of_ne {s : ℝ≥0∞} (hs : s ≠ (4 / 3 : ℝ≥0∞)) (N : ℕ) : logFactor s N = 1 := by
  classical rw [logFactor_def, ite_eq_right]; exact fun h ↦ (hs h).elim

/-- Strict positivity of `logFactor s N` for every `N : ℕ`. -/
theorem logFactor_pos (s : ℝ≥0∞) (N : ℕ) : 0 < logFactor s N := by
  by_cases hs : s = (4 / 3 : ℝ≥0∞)
  · subst hs; rw [logFactor_four_thirds]
    exact Real.rpow_pos_of_pos (Real.log_pos (by linarith [Nat.cast_nonneg (α := ℝ) N])) _
  · rw [logFactor_of_ne hs]; exact zero_lt_one

/-- For `1 ≤ N`, `1 ≤ logFactor s N` (since `log 3 > 1`). -/
theorem logFactor_ge_one (s : ℝ≥0∞) {N : ℕ} (hN : 1 ≤ N) : 1 ≤ logFactor s N := by
  by_cases hs : s = (4 / 3 : ℝ≥0∞)
  · subst hs; rw [logFactor_four_thirds]
    have h3 : Real.exp 1 ≤ 2 + (N : ℝ) := by
      have hN' : (1 : ℝ) ≤ N := by exact_mod_cast hN
      linarith [Real.exp_one_lt_three]
    have hlog : 1 ≤ Real.log (2 + (N : ℝ)) := by
      rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) h3
    exact Real.one_le_rpow hlog (by norm_num)
  · rw [logFactor_of_ne hs]

/-- Monotonicity of `logFactor s N` in `N`. -/
theorem logFactor_mono (s : ℝ≥0∞) {M N : ℕ} (hMN : M ≤ N) : logFactor s M ≤ logFactor s N := by
  by_cases hs : s = (4 / 3 : ℝ≥0∞)
  · subst hs; simp only [logFactor_four_thirds]
    have hlogM : 0 ≤ Real.log (2 + (M : ℝ)) :=
      (Real.log_pos (by linarith [Nat.cast_nonneg (α := ℝ) M])).le
    exact Real.rpow_le_rpow hlogM (Real.log_le_log (by positivity) (by gcongr)) (by norm_num)
  · simp [logFactor_of_ne hs]

/-- Doubling bound `L_s(N + 1) ≤ 2 * L_s(N)` for all `N : ℕ`. -/
theorem logFactor_add_one_le (s : ℝ≥0∞) (N : ℕ) : logFactor s (N + 1) ≤ 2 * logFactor s N := by
  by_cases hs : s = (4 / 3 : ℝ≥0∞)
  · subst hs; simp only [logFactor_four_thirds]
    have hlog_pos : 0 < Real.log (2 + (N : ℝ)) :=
      Real.log_pos (by linarith [Nat.cast_nonneg (α := ℝ) N])
    have hsq : 2 + ((N + 1 : ℕ) : ℝ) ≤ (2 + (N : ℝ)) ^ 2 := by
      push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) N]
    have hlog : Real.log (2 + ((N + 1 : ℕ) : ℝ)) ≤ 2 * Real.log (2 + (N : ℝ)) := by
      calc
        Real.log (2 + ((N + 1 : ℕ) : ℝ)) ≤ Real.log ((2 + (N : ℝ)) ^ 2) :=
          Real.log_le_log (by positivity) hsq
        _ = 2 * Real.log (2 + (N : ℝ)) := by rw [Real.log_pow]; norm_num
    have hlog1_nn : 0 ≤ Real.log (2 + ((N + 1 : ℕ) : ℝ)) :=
      (Real.log_pos (by linarith [Nat.cast_nonneg (α := ℝ) (N + 1)])).le
    have hrpow := Real.rpow_le_rpow hlog1_nn hlog (by norm_num : (0 : ℝ) ≤ 1 / 4)
    rw [Real.mul_rpow zero_le_two hlog_pos.le] at hrpow
    have h2 : (2 : ℝ) ^ (1 / 4 : ℝ) ≤ 2 := by
      simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
        (by norm_num : (1 / 4 : ℝ) ≤ 1)
    exact hrpow.trans (mul_le_mul_of_nonneg_right h2 (Real.rpow_nonneg hlog_pos.le _))
  · simp [logFactor_of_ne hs]

/-- The smoothness exponent `β = μ - \bar a(s)`. -/
def betaExp (s : ℝ≥0∞) (μ : ℝ) : ℝ := μ - barAExp s

theorem betaExp_def (s : ℝ≥0∞) (μ : ℝ) : betaExp s μ = μ - barAExp s := rfl

/-- The balancing exponent `ρ = β + a_+(p)`. -/
def rhoExp (s p : ℝ≥0∞) (μ : ℝ) : ℝ := betaExp s μ + aPlusExp p

theorem rhoExp_def (s p : ℝ≥0∞) (μ : ℝ) : rhoExp s p μ = betaExp s μ + aPlusExp p := rfl

/-- The diagonal error exponent `e_{\mathrm{tr}} = β / ρ`. -/
def trExp (s p : ℝ≥0∞) (μ : ℝ) : ℝ := betaExp s μ / rhoExp s p μ

theorem trExp_def (s p : ℝ≥0∞) (μ : ℝ) : trExp s p μ = betaExp s μ / rhoExp s p μ := rfl

/-- The optimal truncation level `N_* = ⌈δ^{-1/ρ}⌉`. -/
def optTruncation (s p : ℝ≥0∞) (μ δ : ℝ) : ℕ := Nat.ceil (δ ^ (-(1 / rhoExp s p μ)))

theorem optTruncation_def (s p : ℝ≥0∞) (μ δ : ℝ) :
    optTruncation s p μ δ = Nat.ceil (δ ^ (-(1 / rhoExp s p μ))) := rfl

/-- Positivity of `betaExp s μ` when `\bar a(s) < μ`. -/
theorem betaExp_pos {s : ℝ≥0∞} {μ : ℝ} (hμ : barAExp s < μ) : 0 < betaExp s μ :=
  sub_pos.mpr hμ

/-- Positivity of `rhoExp s p μ` when `\bar a(s) < μ`. -/
theorem rhoExp_pos {s p : ℝ≥0∞} {μ : ℝ} (hμ : barAExp s < μ) : 0 < rhoExp s p μ :=
  add_pos_of_pos_of_nonneg (betaExp_pos hμ) (aPlusExp_nonneg p)

/-- Positivity of `trExp s p μ` when `\bar a(s) < μ`. -/
theorem trExp_pos {s p : ℝ≥0∞} {μ : ℝ} (hμ : barAExp s < μ) : 0 < trExp s p μ :=
  div_pos (betaExp_pos hμ) (rhoExp_pos hμ)

/-- Upper bound `trExp s p μ ≤ 1` when `\bar a(s) < μ`. -/
theorem trExp_le_one {s p : ℝ≥0∞} {μ : ℝ} (hμ : barAExp s < μ) : trExp s p μ ≤ 1 := by
  rw [trExp_def, div_le_one (rhoExp_pos hμ), rhoExp_def]
  linarith [aPlusExp_nonneg p]

/-- For `0 < p ≤ 4/3`, `trExp s p μ = 1`. -/
theorem trExp_eq_one_of_le {s p : ℝ≥0∞} (hp0 : 0 < p) (hp : p ≤ (4 / 3 : ℝ≥0∞)) {μ : ℝ}
    (hμ : barAExp s < μ) : trExp s p μ = 1 := by
  rw [trExp_def, rhoExp_def, aPlusExp_eq_zero hp0 hp, add_zero]
  exact div_self (betaExp_pos hμ).ne'

/-- Balancing identity `1 - a_+(p) / ρ = e_{\mathrm{tr}}`. -/
theorem one_sub_aPlusExp_div_rhoExp {s p : ℝ≥0∞} {μ : ℝ} (hμ : barAExp s < μ) :
    1 - aPlusExp p / rhoExp s p μ = trExp s p μ := by
  have hρ : rhoExp s p μ ≠ 0 := (rhoExp_pos hμ).ne'
  rw [trExp_def]
  have hdef : rhoExp s p μ = betaExp s μ + aPlusExp p := rhoExp_def s p μ
  field_simp [hρ]; linarith

private lemma one_le_delta_inv_rpow {s p : ℝ≥0∞} {μ δ : ℝ} (hμ : barAExp s < μ)
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) : 1 ≤ δ ^ (-(1 / rhoExp s p μ)) :=
  Real.one_le_rpow_of_pos_of_le_one_of_nonpos hδ0 hδ1
    (neg_nonpos.mpr (one_div_nonneg.mpr (rhoExp_pos hμ).le))

/-- `1 ≤ optTruncation s p μ δ` for `0 < δ ≤ 1` and `\bar a(s) < μ`. -/
theorem one_le_optTruncation {s p : ℝ≥0∞} {μ δ : ℝ} (hμ : barAExp s < μ)
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) : 1 ≤ optTruncation s p μ δ := by
  rw [optTruncation_def, Nat.one_le_ceil_iff]
  exact zero_lt_one.trans_le (one_le_delta_inv_rpow hμ hδ0 hδ1)

/-- Strict positivity `0 < optTruncation s p μ δ` for `0 < δ ≤ 1` and `\bar a(s) < μ`. -/
theorem optTruncation_pos {s p : ℝ≥0∞} {μ δ : ℝ} (hμ : barAExp s < μ)
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) : 0 < optTruncation s p μ δ :=
  one_le_optTruncation hμ hδ0 hδ1

/-- Lower bound `δ^{-1/ρ} ≤ optTruncation s p μ δ`. -/
theorem inv_rpow_le_optTruncation (s p : ℝ≥0∞) (μ δ : ℝ) :
    δ ^ (-(1 / rhoExp s p μ)) ≤ (optTruncation s p μ δ : ℝ) :=
  Nat.le_ceil _

/-- Upper bound `optTruncation s p μ δ ≤ 2 * δ^{-1/ρ}` for `0 < δ ≤ 1` and `\bar a(s) < μ`. -/
theorem optTruncation_le_two_mul {s p : ℝ≥0∞} {μ δ : ℝ} (hμ : barAExp s < μ)
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    (optTruncation s p μ δ : ℝ) ≤ 2 * δ ^ (-(1 / rhoExp s p μ)) := by
  have ht := one_le_delta_inv_rpow (p := p) hμ hδ0 hδ1
  have hceil : (optTruncation s p μ δ : ℝ) < δ ^ (-(1 / rhoExp s p μ)) + 1 :=
    Nat.ceil_lt_add_one (zero_le_one.trans ht)
  linarith

/-- Upper bound `optTruncation s p μ δ + 1 ≤ 3 * δ^{-1/ρ}` for `0 < δ ≤ 1` and `\bar a(s) < μ`. -/
theorem optTruncation_add_one_le {s p : ℝ≥0∞} {μ δ : ℝ} (hμ : barAExp s < μ)
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    (optTruncation s p μ δ : ℝ) + 1 ≤ 3 * δ ^ (-(1 / rhoExp s p μ)) := by
  linarith [one_le_delta_inv_rpow (p := p) hμ hδ0 hδ1,
    optTruncation_le_two_mul (s := s) (p := p) hμ hδ0 hδ1]

/-! ### 4. Summation methods `S^\theta`, diagonal methods, and recovery errors -/

/-- A triangular array `ν : ℕ → ℕ → ℝ` belongs to `S^\theta` (`θ > 0`, `Cν > 0`) if
`|1 - ν N k| ≤ Cν (k / N)^θ` for all `1 ≤ N` and `k ≤ N`. -/
def IsThetaMethod (θ Cν : ℝ) (ν : ℕ → ℕ → ℝ) : Prop :=
  0 < θ ∧ 0 < Cν ∧ ∀ N, 1 ≤ N → ∀ k ≤ N, |1 - ν N k| ≤ Cν * ((k : ℝ) / N) ^ θ

theorem isThetaMethod_iff (θ Cν : ℝ) (ν : ℕ → ℕ → ℝ) :
    IsThetaMethod θ Cν ν ↔
      0 < θ ∧ 0 < Cν ∧ ∀ N, 1 ≤ N → ∀ k ≤ N, |1 - ν N k| ≤ Cν * ((k : ℝ) / N) ^ θ :=
  Iff.rfl

/-- Decay bound `|1 - ν N k| ≤ Cν * (k / N)^θ` extracted from `IsThetaMethod`. -/
theorem abs_one_sub_le_of_isThetaMethod {θ Cν : ℝ} {ν : ℕ → ℕ → ℝ}
    (h : IsThetaMethod θ Cν ν) {N k : ℕ} (hN : 1 ≤ N) (hk : k ≤ N) :
    |1 - ν N k| ≤ Cν * ((k : ℝ) / N) ^ θ :=
  ((isThetaMethod_iff θ Cν ν).mp h).2.2 N hN k hk

/-- Uniform multiplier deviation bound `|1 - ν N k| ≤ Cν` for `1 ≤ N` and `k ≤ N`. -/
theorem abs_sub_one_le_of_isThetaMethod {θ Cν : ℝ} {ν : ℕ → ℕ → ℝ}
    (h : IsThetaMethod θ Cν ν) {N k : ℕ} (hN : 1 ≤ N) (hk : k ≤ N) : |1 - ν N k| ≤ Cν := by
  obtain ⟨hθ, hC, hbd⟩ := (isThetaMethod_iff θ Cν ν).mp h
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  have hrpow : ((k : ℝ) / N) ^ θ ≤ 1 :=
    Real.rpow_le_one (by positivity) ((div_le_one hNpos).mpr (by exact_mod_cast hk)) hθ.le
  calc
    |1 - ν N k| ≤ Cν * ((k : ℝ) / N) ^ θ := hbd N hN k hk
    _ ≤ Cν * 1 := mul_le_mul_of_nonneg_left hrpow hC.le
    _ = Cν := mul_one Cν

/-- Uniform multiplier bound `|ν N k| ≤ 1 + Cν` for `1 ≤ N` and `k ≤ N`. -/
theorem abs_le_one_add_of_isThetaMethod {θ Cν : ℝ} {ν : ℕ → ℕ → ℝ}
    (h : IsThetaMethod θ Cν ν) {N k : ℕ} (hN : 1 ≤ N) (hk : k ≤ N) : |ν N k| ≤ 1 + Cν := by
  have htri : |ν N k| ≤ 1 + |1 - ν N k| := by
    calc
      |ν N k| = |1 - (1 - ν N k)| := by ring_nf
      _ ≤ |1| + |1 - ν N k| := abs_sub 1 (1 - ν N k)
      _ = 1 + |1 - ν N k| := by rw [abs_one]
  linarith [abs_sub_one_le_of_isThetaMethod h hN hk]

/-- Every method in `S^\theta` preserves the zeroth coefficient: `ν N 0 = 1` for `1 ≤ N`. -/
theorem zero_eq_one_of_isThetaMethod {θ Cν : ℝ} {ν : ℕ → ℕ → ℝ}
    (h : IsThetaMethod θ Cν ν) {N : ℕ} (hN : 1 ≤ N) : ν N 0 = 1 := by
  obtain ⟨hθ, _, hbd⟩ := (isThetaMethod_iff θ Cν ν).mp h
  have h0 := hbd N hN 0 (Nat.zero_le N)
  simp only [Nat.cast_zero, zero_div, Real.zero_rpow hθ.ne', mul_zero] at h0
  linarith [abs_nonpos_iff.mp h0]

/-- The Fourier truncation multiplier `ν_k^N = 1`. -/
def fourierMultiplier (_ _ : ℕ) : ℝ := 1

theorem fourierMultiplier_def (N k : ℕ) : fourierMultiplier N k = 1 := rfl

@[simp]
theorem fourierMultiplier_apply (N k : ℕ) : fourierMultiplier N k = 1 := rfl

/-- The Fourier multiplier belongs to `S^\theta` for every `θ > 0` and `Cν > 0`. -/
theorem isThetaMethod_fourierMultiplier {θ Cν : ℝ} (hθ : 0 < θ) (hC : 0 < Cν) :
    IsThetaMethod θ Cν fourierMultiplier := by
  refine (isThetaMethod_iff θ Cν fourierMultiplier).mpr ⟨hθ, hC, fun N _ k _ ↦ ?_⟩
  rw [fourierMultiplier_apply, sub_self, abs_zero]
  exact mul_nonneg hC.le (Real.rpow_nonneg (by positivity) θ)

/-- The Zygmund multiplier `ν_k^N = 1 - (k / N)^θ` of order `θ`. -/
def zygmundMultiplier (θ : ℝ) (N k : ℕ) : ℝ := 1 - ((k : ℝ) / N) ^ θ

theorem zygmundMultiplier_def (θ : ℝ) (N k : ℕ) :
    zygmundMultiplier θ N k = 1 - ((k : ℝ) / N) ^ θ := rfl

/-- The Zygmund multiplier of order `θ > 0` belongs to `S^\theta` with constant `1`. -/
theorem isThetaMethod_zygmundMultiplier {θ : ℝ} (hθ : 0 < θ) :
    IsThetaMethod θ 1 (zygmundMultiplier θ) := by
  refine (isThetaMethod_iff θ 1 (zygmundMultiplier θ)).mpr ⟨hθ, one_pos, fun N _ k _ ↦ ?_⟩
  rw [zygmundMultiplier_def, sub_sub_cancel, one_mul,
    abs_of_nonneg (Real.rpow_nonneg (by positivity) θ)]

/-- Canonical linear inclusion `ℓ²(ℕ, ℝ) → ℓ^{\max(p, 2)}(ℕ, ℝ)` for exact coefficients. -/
def fullCoeffInclusion (p : ℝ≥0∞) :
    lp (fun _ : ℕ ↦ ℝ) 2 →ₗ[ℝ] lp (fun _ : ℕ ↦ ℝ) (max p 2) :=
  lp.linearMapOfLE ℝ (fun _ : ℕ ↦ ℝ) (le_max_right p 2)

theorem fullCoeffInclusion_def (p : ℝ≥0∞) :
    fullCoeffInclusion p = lp.linearMapOfLE ℝ (fun _ : ℕ ↦ ℝ) (le_max_right p 2) := rfl

@[simp, grind =]
theorem fullCoeffInclusion_apply (p : ℝ≥0∞) (x : lp (fun _ : ℕ ↦ ℝ) 2) (k : ℕ) :
    fullCoeffInclusion p x k = x k :=
  congrFun (lp.coe_linearMapOfLE_apply (le_max_right p 2) x) k

/-- Canonical linear inclusion `ℓ^p(ℕ, ℝ) → ℓ^{\max(p, 2)}(ℕ, ℝ)` for perturbation sequences. -/
def noiseInclusion (p : ℝ≥0∞) :
    lp (fun _ : ℕ ↦ ℝ) p →ₗ[ℝ] lp (fun _ : ℕ ↦ ℝ) (max p 2) :=
  lp.linearMapOfLE ℝ (fun _ : ℕ ↦ ℝ) (le_max_left p 2)

theorem noiseInclusion_def (p : ℝ≥0∞) :
    noiseInclusion p = lp.linearMapOfLE ℝ (fun _ : ℕ ↦ ℝ) (le_max_left p 2) := rfl

@[simp, grind =]
theorem noiseInclusion_apply (p : ℝ≥0∞) (ξ : lp (fun _ : ℕ ↦ ℝ) p) (k : ℕ) :
    noiseInclusion p ξ k = ξ k :=
  congrFun (lp.coe_linearMapOfLE_apply (le_max_left p 2) ξ) k

/-- Coordinatewise formula for the noisy coefficient datum `G f + ξ`. -/
theorem coe_fullCoeffInclusion_add_noiseInclusion (p : ℝ≥0∞) (f : Lp ℝ 2 (volume : Measure ℝ))
    (ξ : lp (fun _ : ℕ ↦ ℝ) p) (k : ℕ) :
    (fullCoeffInclusion p (hermiteSeq f) + noiseInclusion p ξ) k = hermiteCoeff f k + ξ k := by
  simp

/-- Finite diagonal recovery method `ψ_ν(y)(x) = ∑ k ∈ Ω, ν k * y k * h_k(x)` in `C(ℝ, ℝ)`. -/
def diagMethod (Ω : Finset ℕ) (ν : ℕ → ℝ) (y : ℕ → ℝ) : C(ℝ, ℝ) where
  toFun x := ∑ k ∈ Ω, ν k * y k * TauCeti.hermiteFunction k x
  continuous_toFun :=
    continuous_finsetSum Ω fun k _ ↦ continuous_const.mul (TauCeti.continuous_hermiteFunction k)

@[simp, grind =]
theorem diagMethod_apply (Ω : Finset ℕ) (ν y : ℕ → ℝ) (x : ℝ) :
    diagMethod Ω ν y x = ∑ k ∈ Ω, ν k * y k * TauCeti.hermiteFunction k x := rfl

/-- Additivity of `diagMethod` in the input sequence. -/
theorem diagMethod_add_right (Ω : Finset ℕ) (ν y₁ y₂ : ℕ → ℝ) :
    diagMethod Ω ν (y₁ + y₂) = diagMethod Ω ν y₁ + diagMethod Ω ν y₂ := by
  ext x; simp [mul_add, add_mul, Finset.sum_add_distrib]

/-- Subtractivity of `diagMethod` in the input sequence. -/
theorem diagMethod_sub_right (Ω : Finset ℕ) (ν y₁ y₂ : ℕ → ℝ) :
    diagMethod Ω ν (y₁ - y₂) = diagMethod Ω ν y₁ - diagMethod Ω ν y₂ := by
  ext x; simp [mul_sub, sub_mul, Finset.sum_sub_distrib]

/-- `diagMethod` sends the zero sequence to `0 : C(ℝ, ℝ)`. -/
theorem diagMethod_zero_right (Ω : Finset ℕ) (ν : ℕ → ℝ) : diagMethod Ω ν 0 = 0 := by
  ext x; simp

/-- Homogeneity of `diagMethod` in the input sequence. -/
theorem diagMethod_smul_right (Ω : Finset ℕ) (ν : ℕ → ℝ) (c : ℝ) (y : ℕ → ℝ) :
    diagMethod Ω ν (c • y) = c • diagMethod Ω ν y := by
  ext x
  simp only [diagMethod_apply, ContinuousMap.smul_apply, Pi.smul_apply, smul_eq_mul,
    Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ ↦ by ring

/-- Triangular summation method `S_N^\nu(y) = ∑_{k=0}^N ν k * y k * h_k` in `C(ℝ, ℝ)`. -/
def summationMethod (N : ℕ) (ν : ℕ → ℝ) (y : ℕ → ℝ) : C(ℝ, ℝ) :=
  diagMethod (Finset.range (N + 1)) ν y

theorem summationMethod_def (N : ℕ) (ν y : ℕ → ℝ) :
    summationMethod N ν y = diagMethod (Finset.range (N + 1)) ν y := rfl

@[simp]
theorem summationMethod_apply (N : ℕ) (ν y : ℕ → ℝ) (x : ℝ) :
    summationMethod N ν y x =
      ∑ k ∈ Finset.range (N + 1), ν k * y k * TauCeti.hermiteFunction k x := by
  rw [summationMethod_def, diagMethod_apply]

/-- View a finite diagonal method as a recovery operator `ℓ^{\max(p, 2)} → C(ℝ, ℝ)`. -/
def diagMethodOp (p : ℝ≥0∞) (Ω : Finset ℕ) (ν : ℕ → ℝ) :
    lp (fun _ : ℕ ↦ ℝ) (max p 2) → C(ℝ, ℝ) :=
  fun y ↦ diagMethod Ω ν y

theorem diagMethodOp_def (p : ℝ≥0∞) (Ω : Finset ℕ) (ν : ℕ → ℝ) :
    diagMethodOp p Ω ν = fun y : lp (fun _ : ℕ ↦ ℝ) (max p 2) ↦ diagMethod Ω ν y := rfl

@[simp, grind =]
theorem diagMethodOp_apply (p : ℝ≥0∞) (Ω : Finset ℕ) (ν : ℕ → ℝ)
    (y : lp (fun _ : ℕ ↦ ℝ) (max p 2)) : diagMethodOp p Ω ν y = diagMethod Ω ν y := rfl

/-- Worst-case `L^\infty` recovery error `e_\delta(W_s^\mu, \psi G, C(\mathbb{R}), \ell_p)` in
`ℝ≥0∞` for a recovery operator `ψ : ℓ^{\max(p,2)} → C(ℝ, ℝ)`. -/
def recoveryError (s p : ℝ≥0∞) (μ δ : ℝ)
    (ψ : lp (fun _ : ℕ ↦ ℝ) (max p 2) → C(ℝ, ℝ)) : ℝ≥0∞ :=
  ⨆ f : weightedWienerBall s μ,
    ⨆ ξ : {ξ : lp (fun _ : ℕ ↦ ℝ) p // ‖ξ‖ ≤ δ},
      eLpNorm (fun x : ℝ ↦
        (f.1 : ℝ → ℝ) x - ψ (fullCoeffInclusion p (hermiteSeq f.1) + noiseInclusion p ξ.1) x)
        ⊤ volume

theorem recoveryError_def (s p : ℝ≥0∞) (μ δ : ℝ)
    (ψ : lp (fun _ : ℕ ↦ ℝ) (max p 2) → C(ℝ, ℝ)) :
    recoveryError s p μ δ ψ =
      ⨆ f : weightedWienerBall s μ,
        ⨆ ξ : {ξ : lp (fun _ : ℕ ↦ ℝ) p // ‖ξ‖ ≤ δ},
          eLpNorm (fun x : ℝ ↦
            (f.1 : ℝ → ℝ) x -
              ψ (fullCoeffInclusion p (hermiteSeq f.1) + noiseInclusion p ξ.1) x)
            ⊤ volume := rfl

/-- Minimax recovery error `\mathcal{E}_\delta(W_s^\mu, \Psi, C(\mathbb{R}), \ell_p)` over all
recovery operators `ψ : ℓ^{\max(p,2)} → C(ℝ, ℝ)`. -/
def minimaxError (s p : ℝ≥0∞) (μ δ : ℝ) : ℝ≥0∞ :=
  ⨅ ψ : lp (fun _ : ℕ ↦ ℝ) (max p 2) → C(ℝ, ℝ), recoveryError s p μ δ ψ

theorem minimaxError_def (s p : ℝ≥0∞) (μ δ : ℝ) :
    minimaxError s p μ δ =
      ⨅ ψ : lp (fun _ : ℕ ↦ ℝ) (max p 2) → C(ℝ, ℝ), recoveryError s p μ δ ψ := rfl

/-- Worst-case `L^\infty` error `e_\delta(W_s^\mu, \psi_\nu G_\Omega, C(\mathbb{R}), \ell_p)` of
a finite diagonal method. -/
def diagError (s p : ℝ≥0∞) (μ δ : ℝ) (Ω : Finset ℕ) (ν : ℕ → ℝ) : ℝ≥0∞ :=
  recoveryError s p μ δ (diagMethodOp p Ω ν)

theorem diagError_def (s p : ℝ≥0∞) (μ δ : ℝ) (Ω : Finset ℕ) (ν : ℕ → ℝ) :
    diagError s p μ δ Ω ν = recoveryError s p μ δ (diagMethodOp p Ω ν) := rfl

/-- Explicit `⨆`-form of `diagError` in terms of `diagMethod` on noisy coefficients. -/
theorem diagError_eq_iSup (s p : ℝ≥0∞) (μ δ : ℝ) (Ω : Finset ℕ) (ν : ℕ → ℝ) :
    diagError s p μ δ Ω ν =
      ⨆ f : weightedWienerBall s μ,
        ⨆ ξ : {ξ : lp (fun _ : ℕ ↦ ℝ) p // ‖ξ‖ ≤ δ},
          eLpNorm (fun x : ℝ ↦
            (f.1 : ℝ → ℝ) x - diagMethod Ω ν (fun k ↦ hermiteCoeff f.1 k + ξ.1 k) x)
            ⊤ volume := by
  rw [diagError_def, recoveryError_def]
  refine iSup_congr fun f ↦ iSup_congr fun ξ ↦ ?_
  congr 1; ext x
  rw [diagMethodOp_apply]; congr 1
  rw [diagMethod_apply, diagMethod_apply]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [coe_fullCoeffInclusion_add_noiseInclusion]

/-- The minimax error is bounded above by the error of any recovery operator. -/
theorem minimaxError_le_recoveryError (s p : ℝ≥0∞) (μ δ : ℝ)
    (ψ : lp (fun _ : ℕ ↦ ℝ) (max p 2) → C(ℝ, ℝ)) :
    minimaxError s p μ δ ≤ recoveryError s p μ δ ψ :=
  iInf_le (fun φ ↦ recoveryError s p μ δ φ) ψ

/-- The minimax error is bounded above by the error of any finite diagonal method. -/
theorem minimaxError_le_diagError (s p : ℝ≥0∞) (μ δ : ℝ) (Ω : Finset ℕ) (ν : ℕ → ℝ) :
    minimaxError s p μ δ ≤ diagError s p μ δ Ω ν :=
  (minimaxError_le_recoveryError s p μ δ (diagMethodOp p Ω ν)).trans_eq
    (diagError_def s p μ δ Ω ν).symm

/-- Any admissible `(f, ξ)` pair bounds `recoveryError` from below. -/
theorem le_recoveryError_of_mem {s p : ℝ≥0∞} {μ δ : ℝ}
    (ψ : lp (fun _ : ℕ ↦ ℝ) (max p 2) → C(ℝ, ℝ))
    {f : Lp ℝ 2 (volume : Measure ℝ)} (hf : f ∈ weightedWienerBall s μ)
    {ξ : lp (fun _ : ℕ ↦ ℝ) p} (hξ : ‖ξ‖ ≤ δ) :
    eLpNorm (fun x : ℝ ↦
      (f : ℝ → ℝ) x - ψ (fullCoeffInclusion p (hermiteSeq f) + noiseInclusion p ξ) x)
      ⊤ volume ≤ recoveryError s p μ δ ψ := by
  rw [recoveryError_def]
  exact le_iSup_of_le ⟨f, hf⟩ (le_iSup (fun η : {η : lp (fun _ : ℕ ↦ ℝ) p // ‖η‖ ≤ δ} ↦
    eLpNorm (fun x : ℝ ↦
      (f : ℝ → ℝ) x - ψ (fullCoeffInclusion p (hermiteSeq f) + noiseInclusion p η.1) x)
      ⊤ volume) ⟨ξ, hξ⟩)

/-- Any admissible `(f, ξ)` pair bounds `diagError` from below. -/
theorem le_diagError_of_mem {s p : ℝ≥0∞} {μ δ : ℝ} (Ω : Finset ℕ) (ν : ℕ → ℝ)
    {f : Lp ℝ 2 (volume : Measure ℝ)} (hf : f ∈ weightedWienerBall s μ)
    {ξ : lp (fun _ : ℕ ↦ ℝ) p} (hξ : ‖ξ‖ ≤ δ) :
    eLpNorm (fun x : ℝ ↦
      (f : ℝ → ℝ) x - diagMethod Ω ν (fun k ↦ hermiteCoeff f k + ξ k) x)
      ⊤ volume ≤ diagError s p μ δ Ω ν := by
  rw [diagError_eq_iSup]
  exact le_iSup_of_le ⟨f, hf⟩ (le_iSup (fun η : {η : lp (fun _ : ℕ ↦ ℝ) p // ‖η‖ ≤ δ} ↦
    eLpNorm (fun x : ℝ ↦
      (f : ℝ → ℝ) x - diagMethod Ω ν (fun k ↦ hermiteCoeff f k + η.1 k) x)
      ⊤ volume) ⟨ξ, hξ⟩)

/-- Uniform upper bound for `recoveryError` over all admissible `(f, ξ)`. -/
theorem recoveryError_le_of_forall {s p : ℝ≥0∞} {μ δ : ℝ}
    {ψ : lp (fun _ : ℕ ↦ ℝ) (max p 2) → C(ℝ, ℝ)} {C : ℝ≥0∞}
    (hC : ∀ f ∈ weightedWienerBall s μ, ∀ ξ : lp (fun _ : ℕ ↦ ℝ) p, ‖ξ‖ ≤ δ →
      eLpNorm (fun x : ℝ ↦
        (f : ℝ → ℝ) x - ψ (fullCoeffInclusion p (hermiteSeq f) + noiseInclusion p ξ) x)
        ⊤ volume ≤ C) :
    recoveryError s p μ δ ψ ≤ C := by
  rw [recoveryError_def]; exact iSup_le fun f ↦ iSup_le fun ξ ↦ hC f.1 f.2 ξ.1 ξ.2

/-- Uniform upper bound for `diagError` over all admissible `(f, ξ)`. -/
theorem diagError_le_of_forall {s p : ℝ≥0∞} {μ δ : ℝ} {Ω : Finset ℕ} {ν : ℕ → ℝ} {C : ℝ≥0∞}
    (hC : ∀ f ∈ weightedWienerBall s μ, ∀ ξ : lp (fun _ : ℕ ↦ ℝ) p, ‖ξ‖ ≤ δ →
      eLpNorm (fun x : ℝ ↦
        (f : ℝ → ℝ) x - diagMethod Ω ν (fun k ↦ hermiteCoeff f k + ξ k) x)
        ⊤ volume ≤ C) :
    diagError s p μ δ Ω ν ≤ C := by
  rw [diagError_eq_iSup]; exact iSup_le fun f ↦ iSup_le fun ξ ↦ hC f.1 f.2 ξ.1 ξ.2

/-- Monotonicity of `recoveryError` in the noise bound `δ`. -/
theorem recoveryError_mono_delta {s p : ℝ≥0∞} {μ δ₁ δ₂ : ℝ} (hδ : δ₁ ≤ δ₂)
    (ψ : lp (fun _ : ℕ ↦ ℝ) (max p 2) → C(ℝ, ℝ)) :
    recoveryError s p μ δ₁ ψ ≤ recoveryError s p μ δ₂ ψ :=
  recoveryError_le_of_forall fun _ hf _ hξ ↦ le_recoveryError_of_mem ψ hf (hξ.trans hδ)

/-- Monotonicity of `minimaxError` in the noise bound `δ`. -/
theorem minimaxError_mono_delta {s p : ℝ≥0∞} {μ δ₁ δ₂ : ℝ} (hδ : δ₁ ≤ δ₂) :
    minimaxError s p μ δ₁ ≤ minimaxError s p μ δ₂ := by
  rw [minimaxError_def, minimaxError_def]
  exact iInf_mono fun ψ ↦ recoveryError_mono_delta hδ ψ

/-- Monotonicity of `diagError` in the noise bound `δ`. -/
theorem diagError_mono_delta {s p : ℝ≥0∞} {μ δ₁ δ₂ : ℝ} (hδ : δ₁ ≤ δ₂)
    (Ω : Finset ℕ) (ν : ℕ → ℝ) :
    diagError s p μ δ₁ Ω ν ≤ diagError s p μ δ₂ Ω ν := by
  rw [diagError_def, diagError_def]
  exact recoveryError_mono_delta hδ (diagMethodOp p Ω ν)

/-- Two-point lower bound: if `g ∈ W_s^μ` has `Gg ∈ ℓ^p` of norm `≤ δ`, then every recovery
operator has error at least `‖g‖_\infty`. -/
theorem two_point_recoveryError_lower {s p : ℝ≥0∞} {μ δ : ℝ}
    (ψ : lp (fun _ : ℕ ↦ ℝ) (max p 2) → C(ℝ, ℝ))
    {g : Lp ℝ 2 (volume : Measure ℝ)} (hg : g ∈ weightedWienerBall s μ)
    {ξ : lp (fun _ : ℕ ↦ ℝ) p} (hξ_eq : ∀ k, ξ k = hermiteCoeff g k) (hξ : ‖ξ‖ ≤ δ) :
    eLpNorm (g : ℝ → ℝ) ⊤ volume ≤ recoveryError s p μ δ ψ := by
  have hdata1 : fullCoeffInclusion p (hermiteSeq g) + noiseInclusion p (-ξ) = 0 := by
    ext k; simp [hξ_eq k]
  have hdata2 : fullCoeffInclusion p (hermiteSeq (-g)) + noiseInclusion p ξ = 0 := by
    ext k; simp [hξ_eq k]
  have h1 : eLpNorm (fun x : ℝ ↦ (g : ℝ → ℝ) x - ψ 0 x) ⊤ volume ≤ recoveryError s p μ δ ψ := by
    have hle := le_recoveryError_of_mem (s := s) (p := p) (μ := μ) (δ := δ) ψ hg (ξ := -ξ)
      (by simpa only [lp.norm_neg] using hξ)
    simpa only [hdata1] using hle
  have h2 : eLpNorm (fun x : ℝ ↦ ((-g : Lp ℝ 2 (volume : Measure ℝ)) : ℝ → ℝ) x - ψ 0 x)
      ⊤ volume ≤ recoveryError s p μ δ ψ := by
    have hle := le_recoveryError_of_mem (s := s) (p := p) (μ := μ) (δ := δ) ψ
      (neg_mem_weightedWienerBall hg) (ξ := ξ) hξ
    simpa only [hdata2] using hle
  let f₁ : ℝ → ℝ := fun x ↦ (g : ℝ → ℝ) x - ψ 0 x
  let f₂ : ℝ → ℝ := fun x ↦ (g : ℝ → ℝ) x + ψ 0 x
  have h2' : eLpNorm f₂ ⊤ volume ≤ recoveryError s p μ δ ψ := by
    have hneg_ae : f₂ =ᵐ[volume] -fun x : ℝ ↦
        ((-g : Lp ℝ 2 (volume : Measure ℝ)) : ℝ → ℝ) x - ψ 0 x := by
      filter_upwards [Lp.coeFn_neg g] with x hx
      dsimp only [f₂, Pi.neg_apply]
      rw [hx, Pi.neg_apply]
      ring
    rw [eLpNorm_congr_ae hneg_ae, eLpNorm_neg]
    exact h2
  have htwo : (2 : ℝ) • (g : ℝ → ℝ) = f₁ + f₂ := by
    ext x; simp [f₁, f₂]; ring
  have hsum_le : (2 : ℝ≥0∞) * eLpNorm (g : ℝ → ℝ) ⊤ volume ≤ 2 * recoveryError s p μ δ ψ := by
    calc
      (2 : ℝ≥0∞) * eLpNorm (g : ℝ → ℝ) ⊤ volume
        = eLpNorm ((2 : ℝ) • (g : ℝ → ℝ)) ⊤ volume := by
            rw [eLpNorm_const_smul, Real.eNorm_eq_ofReal_abs]
            norm_num
      _ = eLpNorm (f₁ + f₂) ⊤ volume := by rw [htwo]
      _ ≤ eLpNorm f₁ ⊤ volume + eLpNorm f₂ ⊤ volume := eLpNorm_add_le le_top
      _ ≤ recoveryError s p μ δ ψ + recoveryError s p μ δ ψ := add_le_add h1 h2'
      _ = 2 * recoveryError s p μ δ ψ := (two_mul _).symm
  exact (ENNReal.mul_le_mul_iff_right (by norm_num) (by norm_num)).mp hsum_le

/-- Two-point lower bound on the minimax error `minimaxError`. -/
theorem two_point_minimaxError_lower {s p : ℝ≥0∞} {μ δ : ℝ}
    {g : Lp ℝ 2 (volume : Measure ℝ)} (hg : g ∈ weightedWienerBall s μ)
    {ξ : lp (fun _ : ℕ ↦ ℝ) p} (hξ_eq : ∀ k, ξ k = hermiteCoeff g k) (hξ : ‖ξ‖ ≤ δ) :
    eLpNorm (g : ℝ → ℝ) ⊤ volume ≤ minimaxError s p μ δ :=
  le_iInf fun ψ ↦ two_point_recoveryError_lower ψ hg hξ_eq hξ

/-! ### 5. Continuous `L^\infty` bridge and intended-domain non-vacuity witnesses -/

/-- For continuous `g : ℝ → ℝ`, `eLpNorm g ⊤ volume = ⨆ x : ℝ, ‖g x‖ₑ`. -/
theorem eLpNorm_continuous_eq_iSup {g : ℝ → ℝ} (hg : Continuous g) :
    eLpNorm g ⊤ volume = ⨆ x : ℝ, ‖g x‖ₑ := by
  rw [MeasureTheory.eLpNorm_exponent_top hg.aestronglyMeasurable]
  refine (_root_.iSup_eq_essSup fun x a ha ↦ ?_).symm
  exact (isOpen_Ioi.preimage (continuous_eNorm.comp hg)).measure_ne_zero volume ⟨x, ha⟩

/-- Pointwise extended-norm bound `‖g x‖ₑ ≤ eLpNorm g ⊤ volume` for continuous `g`. -/
theorem enorm_le_eLpNorm_of_continuous {g : ℝ → ℝ} (hg : Continuous g) (x : ℝ) :
    ‖g x‖ₑ ≤ eLpNorm g ⊤ volume := by
  rw [eLpNorm_continuous_eq_iSup hg]; exact le_iSup (fun y : ℝ ↦ ‖g y‖ₑ) x

/-- Pointwise modulus bound `ENNReal.ofReal |g x| ≤ eLpNorm g ⊤ volume` for continuous `g`. -/
theorem ofReal_abs_le_eLpNorm_of_continuous {g : ℝ → ℝ} (hg : Continuous g) (x : ℝ) :
    ENNReal.ofReal |g x| ≤ eLpNorm g ⊤ volume := by
  simpa only [Real.eNorm_eq_ofReal_abs] using enorm_le_eLpNorm_of_continuous hg x

/-- Uniform upper bound `eLpNorm g ⊤ volume ≤ ENNReal.ofReal C` for continuous `g` satisfying
`∀ x, |g x| ≤ C`. -/
theorem eLpNorm_continuous_le_of_forall_abs_le {g : ℝ → ℝ} (hg : Continuous g) {C : ℝ}
    (hC : ∀ x : ℝ, |g x| ≤ C) : eLpNorm g ⊤ volume ≤ ENNReal.ofReal C := by
  rw [eLpNorm_continuous_eq_iSup hg]
  refine iSup_le fun x ↦ ?_
  rw [Real.eNorm_eq_ofReal_abs]; exact ENNReal.ofReal_le_ofReal (hC x)

/-- Pointwise lower bound `ENNReal.ofReal |g x| ≤ eLpNorm (f : ℝ → ℝ) ⊤ volume` when
`(f : ℝ → ℝ) =ᵐ[volume] g` and `g` is continuous. -/
theorem ofReal_abs_le_eLpNorm_of_ae_eq {f : Lp ℝ 2 (volume : Measure ℝ)} {g : ℝ → ℝ}
    (hg : Continuous g) (hfg : (f : ℝ → ℝ) =ᵐ[volume] g) (x : ℝ) :
    ENNReal.ofReal |g x| ≤ eLpNorm (f : ℝ → ℝ) ⊤ volume := by
  rw [eLpNorm_congr_ae hfg]; exact ofReal_abs_le_eLpNorm_of_continuous hg x

/-- Pointwise lower bound `ENNReal.ofReal |g x - u x| ≤ eLpNorm (fun y ↦ f y - u y) ⊤ volume`
when `f =ᵐ[volume] g` and `g`, `u` are continuous. -/
theorem ofReal_abs_le_eLpNorm_sub_of_ae_eq {f : Lp ℝ 2 (volume : Measure ℝ)} {g u : ℝ → ℝ}
    (hg : Continuous g) (hu : Continuous u) (hfg : (f : ℝ → ℝ) =ᵐ[volume] g) (x : ℝ) :
    ENNReal.ofReal |g x - u x| ≤ eLpNorm (fun y : ℝ ↦ (f : ℝ → ℝ) y - u y) ⊤ volume := by
  have hsub : (fun y : ℝ ↦ (f : ℝ → ℝ) y - u y) =ᵐ[volume] fun y ↦ g y - u y :=
    hfg.mono fun _ hy ↦ by dsimp only; rw [hy]
  rw [eLpNorm_congr_ae hsub]; exact ofReal_abs_le_eLpNorm_of_continuous (hg.sub hu) x

/-- Uniform upper bound `eLpNorm (fun y ↦ f y - u y) ⊤ volume ≤ ENNReal.ofReal C` when
`f =ᵐ[volume] g`, `g` and `u` are continuous, and `∀ x, |g x - u x| ≤ C`. -/
theorem eLpNorm_sub_le_of_ae_eq {f : Lp ℝ 2 (volume : Measure ℝ)} {g u : ℝ → ℝ}
    (hg : Continuous g) (hu : Continuous u) (hfg : (f : ℝ → ℝ) =ᵐ[volume] g) {C : ℝ}
    (hC : ∀ x : ℝ, |g x - u x| ≤ C) :
    eLpNorm (fun y : ℝ ↦ (f : ℝ → ℝ) y - u y) ⊤ volume ≤ ENNReal.ofReal C := by
  have hsub : (fun y : ℝ ↦ (f : ℝ → ℝ) y - u y) =ᵐ[volume] fun y ↦ g y - u y :=
    hfg.mono fun _ hy ↦ by dsimp only; rw [hy]
  rw [eLpNorm_congr_ae hsub]; exact eLpNorm_continuous_le_of_forall_abs_le (hg.sub hu) hC

private lemma memWeightedWienerSpace_hermiteFunctionLp_zero (s : ℝ≥0∞) (μ : ℝ) :
    memWeightedWienerSpace s μ (TauCeti.hermiteFunctionLp ℝ 0) :=
  memWeightedWienerSpace_of_finite_support {0} fun k hk ↦ by
    simp only [Finset.mem_singleton] at hk; simp [hk]

/-- The zeroth Hermite function has weighted Wiener norm `1` for every `s : ℝ≥0∞` and `μ : ℝ`. -/
theorem weightedWienerNorm_hermiteFunctionLp_zero (s : ℝ≥0∞) (μ : ℝ) :
    weightedWienerNorm s μ (TauCeti.hermiteFunctionLp ℝ 0) = 1 := by
  have hmem := memWeightedWienerSpace_hermiteFunctionLp_zero s μ
  rcases s.trichotomy with rfl | rfl | hs0
  · rw [weightedWienerNorm_eq_norm_toWeightedLp hmem]
    change ‖(toWeightedLp 0 μ (TauCeti.hermiteFunctionLp ℝ 0) hmem).toLp‖ = 1
    rw [lp.norm_eq_card_dsupport]
    have hfin : (lp.memℓp
        (toWeightedLp 0 μ (TauCeti.hermiteFunctionLp ℝ 0) hmem).toLp).finite_dsupport.toFinset =
        {0} := by
      ext k
      simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, Finset.mem_singleton, ne_eq,
        SequenceSpace.ScaledNorm.ext_iff, SequenceSpace.ScaledNorm.val_zero]
      change toWeightedLp 0 μ (TauCeti.hermiteFunctionLp ℝ 0) hmem k ≠ 0 ↔ k = 0
      rw [toWeightedLp_apply, hermiteCoeff_hermiteFunctionLp]
      split_ifs with hk <;> simp [hk]
    rw [hfin, Finset.card_singleton, Nat.cast_one]
  · rw [weightedWienerNorm_eq_ciSup hmem]
    have hpt : (fun k : ℕ ↦ polyWeight μ k * |hermiteCoeff (TauCeti.hermiteFunctionLp ℝ 0) k|) =
        fun k : ℕ ↦ if k = 0 then (1 : ℝ) else 0 := by
      ext k; rw [hermiteCoeff_hermiteFunctionLp]
      split_ifs with hk <;> [subst hk; skip] <;> simp
    rw [hpt]
    exact ciSup_eq_of_forall_le_of_forall_lt_exists_gt
      (fun k ↦ by split_ifs <;> norm_num) (fun y hy ↦ ⟨0, by simpa using hy⟩)
  · rw [weightedWienerNorm_eq_tsum_rpow hs0 hmem,
      tsum_eq_single 0 (fun k hk ↦ by simp [hk, Real.zero_rpow hs0.ne'])]
    simp

/-- Intended-domain witness: `TauCeti.hermiteFunctionLp ℝ 0` lies in `weightedWienerBall s μ` for
every `s : ℝ≥0∞` and `μ : ℝ`. -/
theorem hermiteFunctionLp_zero_mem_weightedWienerBall (s : ℝ≥0∞) (μ : ℝ) :
    TauCeti.hermiteFunctionLp ℝ 0 ∈ weightedWienerBall s μ :=
  mem_weightedWienerBall_iff.mpr
    ⟨memWeightedWienerSpace_hermiteFunctionLp_zero s μ,
      (weightedWienerNorm_hermiteFunctionLp_zero s μ).le⟩

/-- Exact uniform norm `eLpNorm (TauCeti.hermiteFunction 0) ⊤ volume = π^{-1/4}` of `h_0`. -/
theorem eLpNorm_hermiteFunction_zero :
    eLpNorm (TauCeti.hermiteFunction 0) ⊤ volume = ENNReal.ofReal (Real.pi ^ (-(1 / 4 : ℝ))) := by
  have hpi : (Real.sqrt (Real.sqrt Real.pi))⁻¹ = Real.pi ^ (-(1 / 4 : ℝ)) := by
    rw [Real.rpow_neg Real.pi_pos.le, Real.sqrt_eq_rpow, Real.sqrt_eq_rpow,
      ← Real.rpow_mul Real.pi_pos.le]
    norm_num
  have h0 : |TauCeti.hermiteFunction 0 0| = Real.pi ^ (-(1 / 4 : ℝ)) := by
    rw [Real.abs_hermiteFunction_two_mul_zero 0]; simp [Real.centralBinomHalf_def]
  have hle : ∀ x : ℝ, |TauCeti.hermiteFunction 0 x| ≤ Real.pi ^ (-(1 / 4 : ℝ)) := fun x ↦ by
    rw [TauCeti.hermiteFunction_zero, abs_div, abs_of_pos (Real.exp_pos _),
      abs_of_pos (Real.sqrt_pos.mpr (Real.sqrt_pos.mpr Real.pi_pos)), div_eq_mul_inv, hpi]
    have hexp : Real.exp (-(x ^ 2 / 2)) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [sq_nonneg x])
    simpa using mul_le_mul_of_nonneg_right hexp (Real.rpow_nonneg Real.pi_pos.le _)
  refine le_antisymm
    (eLpNorm_continuous_le_of_forall_abs_le (TauCeti.continuous_hermiteFunction 0) hle) ?_
  simpa only [h0] using ofReal_abs_le_eLpNorm_of_continuous (TauCeti.continuous_hermiteFunction 0) 0

/-- Exact uniform norm `eLpNorm (⇑(TauCeti.hermiteFunctionLp ℝ 0)) ⊤ volume = π^{-1/4}`. -/
theorem eLpNorm_hermiteFunctionLp_zero :
    eLpNorm (⇑(TauCeti.hermiteFunctionLp ℝ 0)) ⊤ volume =
      ENNReal.ofReal (Real.pi ^ (-(1 / 4 : ℝ))) := by
  rw [eLpNorm_congr_ae (TauCeti.coeFn_hermiteFunctionLp_real 0), eLpNorm_hermiteFunction_zero]

end Papers.arxiv_2610_15610
