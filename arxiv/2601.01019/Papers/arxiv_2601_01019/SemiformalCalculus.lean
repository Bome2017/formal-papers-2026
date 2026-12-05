module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Martin Klazar, "The transcendence of
   $\mathrm{e}$ via formal power series", arXiv:2601.01019, https://arxiv.org/abs/2601.01019.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.RingTheory.PowerSeries.Exp
public import TauCeti.RingTheory.MvPowerSeries.Primitive.Basic
public import TauCeti.RingTheory.PowerSeries.Entire.Taylor
public import TauCeti.RingTheory.PowerSeries.Radius

import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Order.Filter.AtTopBot.Archimedean

/-!
# Semiformal Calculus of Convergent Formal Power Series

This module formalizes under standard Lean axioms the semiformal calculus of convergent formal
power series developed in Section 1 and Section 3 of Martin Klazar's paper *"The transcendence
of $\mathrm{e}$ via formal power series"* (`arXiv:2601.01019v8`):

1. **Convergent power series $K\{x\}$ and constant inner products**:
   characterizations of `PowerSeries.IsEntire` via coefficient decay `‖aₙ cⁿ‖ → 0` for all
   `c : K` (`isEntire_iff_tendsto_coeff_mul_pow`) and infinite radius `f.radius = ⊤`
   (`isEntire_iff_infinite_radius`), plus linearity and entireness preservation of rescaling
   $f(x) \mapsto f(ax)$ (`rescale_linear_comb`, `isEntire_rescale`).
2. **Formal derivative and formal primitive**:
   linearity, Leibniz rule, rescaling equivariance, preservation of entireness under
   differentiation (`isEntire_derivative`, `isEntire_derivative_real`) and formal integration
   (`1 ≤ ‖(n + 1 : K)‖`, `ℝ`, `ℂ`), plus `d⁄dX (MvPowerSeries.primitive () f) = f` and
   `MvPowerSeries.primitive () (d⁄dX f) = f - C (constantCoeff f)`.
3. **Formal exponential**:
   `formalExp` ($\mathrm{Exp}(x) = \sum_{n \ge 0} \frac{1}{n!} x^n$), its entireness, derivative,
   formal primitive, evaluation `formalExp.evalAt x = Real.exp x`, and rescaled evaluation.
4. **Taylor shifts and semiformal identities**:
   `shift b f` ($f(x + b)$), its series expansion, preservation of entireness, compatibility with
   polynomials and differentiation, repeated shift `shift d (shift c f) = shift (c + d) f`,
   multiplicativity `shift c (f * g) = shift c f * shift c g`, and the shift-rescaling exponential
   identity `shift (b / a) (rescale a formalExp) = Real.exp b • rescale a formalExp`.
5. **Newton integral and transformations**:
   `newtonInt f u v` ($\int_u^v f = (\int f)(v) - (\int f)(u)$), series expansion, fundamental
   theorem of semiformal calculus `newtonInt (d⁄dX f) u v = f.evalAt v - f.evalAt u`, linearity,
   interval additivity, interval shift `newtonInt (shift b f) u v = newtonInt f (u + b) (v + b)`,
   and benchmark evaluations for `formalExp` and `rescale (-1) formalExp`.
6. **Improper Newton integral and transformations**:
   `HasImproperNewtonInt`, `ImproperNewtonIntExists`, and `improperNewtonInt`
   ($\int_u^{+\infty} f$), sequential convergence characterization via arbitrary sequences
   `b : ℕ → ℝ` tending to `+∞`, and improper linearity, interval additivity, and interval shift
   transformations.

## Main declarations

* `Papers.arxiv_2601_01019.isEntire_iff_tendsto_coeff_mul_pow`,
  `Papers.arxiv_2601_01019.isEntire_iff_infinite_radius`,
  `Papers.arxiv_2601_01019.rescale_linear_comb`, `Papers.arxiv_2601_01019.isEntire_rescale`.
* `Papers.arxiv_2601_01019.derivative_linear_comb`,
  `Papers.arxiv_2601_01019.derivative_mul_leibniz`,
  `Papers.arxiv_2601_01019.derivative_rescale_smul`,
  `Papers.arxiv_2601_01019.constantCoeff_primitive`,
  `Papers.arxiv_2601_01019.coeff_primitive_succ`, `Papers.arxiv_2601_01019.coeff_primitive_eq`,
  `Papers.arxiv_2601_01019.primitive_linear_comb`,
  `Papers.arxiv_2601_01019.primitive_rescale_inv`,
  `Papers.arxiv_2601_01019.isEntire_derivative`,
  `Papers.arxiv_2601_01019.isEntire_derivative_real`,
  `Papers.arxiv_2601_01019.isEntire_primitive`,
  `Papers.arxiv_2601_01019.isEntire_primitive_real`,
  `Papers.arxiv_2601_01019.isEntire_primitive_complex`,
  `Papers.arxiv_2601_01019.derivative_primitive_eq`,
  `Papers.arxiv_2601_01019.primitive_derivative_eq`.
* `Papers.arxiv_2601_01019.formalExp`, `Papers.arxiv_2601_01019.isEntire_formalExp`,
  `Papers.arxiv_2601_01019.derivative_formalExp`,
  `Papers.arxiv_2601_01019.primitive_formalExp`, `Papers.arxiv_2601_01019.evalAt_formalExp`,
  `Papers.arxiv_2601_01019.evalAt_rescale_formalExp`.
* `Papers.arxiv_2601_01019.shift`, `Papers.arxiv_2601_01019.coeff_shift_eq_tsum`,
  `Papers.arxiv_2601_01019.isEntire_shift`, `Papers.arxiv_2601_01019.shift_zero`,
  `Papers.arxiv_2601_01019.evalAt_shift`, `Papers.arxiv_2601_01019.derivative_shift`,
  `Papers.arxiv_2601_01019.shift_polynomial`,
  `Papers.arxiv_2601_01019.shift_polynomial_eq_comp`,
  `Papers.arxiv_2601_01019.shift_linear_comb`, `Papers.arxiv_2601_01019.shift_shift`,
  `Papers.arxiv_2601_01019.shift_mul`, `Papers.arxiv_2601_01019.shift_rescale_formalExp`.
* `Papers.arxiv_2601_01019.newtonInt`, `Papers.arxiv_2601_01019.evalAt_primitive`,
  `Papers.arxiv_2601_01019.newtonInt_eq_tsum_sub`,
  `Papers.arxiv_2601_01019.newtonInt_self`, `Papers.arxiv_2601_01019.newtonInt_derivative`,
  `Papers.arxiv_2601_01019.newtonInt_linear_comb`,
  `Papers.arxiv_2601_01019.newtonInt_add_adjacent`, `Papers.arxiv_2601_01019.newtonInt_shift`,
  `Papers.arxiv_2601_01019.newtonInt_formalExp`,
  `Papers.arxiv_2601_01019.primitive_rescale_neg_one_formalExp`.
* `Papers.arxiv_2601_01019.HasImproperNewtonInt`,
  `Papers.arxiv_2601_01019.ImproperNewtonIntExists`,
  `Papers.arxiv_2601_01019.improperNewtonInt`,
  `Papers.arxiv_2601_01019.hasImproperNewtonInt_iff_forall_seq`,
  `Papers.arxiv_2601_01019.improperNewtonIntExists_iff_forall_seq_converges`,
  `Papers.arxiv_2601_01019.hasImproperNewtonInt_linear_comb`,
  `Papers.arxiv_2601_01019.improperNewtonIntExists_linear_comb`,
  `Papers.arxiv_2601_01019.improperNewtonInt_linear_comb`,
  `Papers.arxiv_2601_01019.hasImproperNewtonInt_add_adjacent_iff`,
  `Papers.arxiv_2601_01019.improperNewtonIntExists_add_adjacent_iff`,
  `Papers.arxiv_2601_01019.improperNewtonInt_add_adjacent`,
  `Papers.arxiv_2601_01019.hasImproperNewtonInt_shift_iff`,
  `Papers.arxiv_2601_01019.improperNewtonIntExists_shift_iff`,
  `Papers.arxiv_2601_01019.improperNewtonInt_shift`.

## Source correspondence

`SFtwoP.tex` (`arXiv:2601.01019v8`):

* Section 1 & Section 3 convergent power series $K\{x\}$ (lines 185–190 and 488–492):
  `isEntire_iff_tendsto_coeff_mul_pow`, `isEntire_iff_infinite_radius`.
* Section 3 (lines 494–871):
  * Constant inner products $f(ax)$ (lines 494–508): `PowerSeries.rescale`,
    `rescale_linear_comb`, `isEntire_rescale`.
  * Proposition `\ref{prop_formDeri}` (lines 522–531): `derivative_linear_comb`,
    `derivative_mul_leibniz`, `derivative_rescale_smul`, `constantCoeff_primitive`,
    `coeff_primitive_succ`, `coeff_primitive_eq`, `primitive_linear_comb`, `primitive_rescale_inv`,
    `isEntire_derivative`, `isEntire_derivative_real`, `isEntire_primitive`,
    `isEntire_primitive_real`, `isEntire_primitive_complex`, `derivative_primitive_eq`,
    `primitive_derivative_eq`.
  * Definition `\ref{def_formExp}` (lines 535–547): `formalExp`, `isEntire_formalExp`,
    `derivative_formalExp`, `primitive_formalExp`, `evalAt_formalExp`, `evalAt_rescale_formalExp`.
  * Definition `\ref{def_formShif}` (lines 555–573): `shift`, `coeff_shift_eq_tsum`,
    `isEntire_shift`, `shift_zero`, `shift_polynomial`, `shift_polynomial_eq_comp`,
    `shift_linear_comb`.
  * Proposition `\ref{prop_repeAdd}` (lines 574–610): `shift_shift`.
  * Proposition `\ref{prop_AddaSoucin}` (lines 612–653): `shift_mul`.
  * Proposition `\ref{prop_expIdenForm}` (lines 657–684): `shift_rescale_formalExp`.
  * Definition `\ref{def_NewtonInt}` (lines 691–704): `newtonInt`, `evalAt_primitive`,
    `newtonInt_eq_tsum_sub`, `newtonInt_self`, `newtonInt_derivative`.
  * Proposition `\ref{prop_lineInte3}` (lines 709–719): `newtonInt_linear_comb`.
  * Proposition `\ref{prop_addiInte3}` (lines 721–735): `newtonInt_add_adjacent`.
  * Proposition `\ref{prop_shifInte3}` (lines 739–775): `newtonInt_shift`.
  * Definition `\ref{def_imprNewtonInt}` (lines 780–793): `HasImproperNewtonInt`,
    `ImproperNewtonIntExists`, `improperNewtonInt`, `hasImproperNewtonInt_iff_forall_seq`,
    `improperNewtonIntExists_iff_forall_seq_converges`.
  * Proposition `\ref{prop_linInt4}` (lines 800–811): `hasImproperNewtonInt_linear_comb`,
    `improperNewtonIntExists_linear_comb`, `improperNewtonInt_linear_comb`.
  * Proposition `\ref{prop_addiInte4}` (lines 813–838): `hasImproperNewtonInt_add_adjacent_iff`,
    `improperNewtonIntExists_add_adjacent_iff`, `improperNewtonInt_add_adjacent`.
  * Proposition `\ref{prop_shift4}` (lines 840–871): `hasImproperNewtonInt_shift_iff`,
    `improperNewtonIntExists_shift_iff`, `improperNewtonInt_shift`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2601_01019

open Filter Topology
open scoped Nat Polynomial PowerSeries

/-! ### 1. Convergent formal power series and constant inner products -/

/-- A formal power series $f = \sum_{n \ge 0} a_n X^n$ over a normed field $K$ is entire
(belongs to $K\{x\}$) if and only if $a_n c^n \to 0$ as $n \to \infty$ for every $c \in K$. -/
theorem isEntire_iff_tendsto_coeff_mul_pow {K : Type*} [NormedField K] (f : K⟦X⟧) :
    f.IsEntire ↔
      ∀ c : K, Tendsto (fun n ↦ PowerSeries.coeff n f * c ^ n) atTop (𝓝 0) := by
  refine ⟨fun hf c ↦ ?_, fun hc ↦ PowerSeries.isEntire_iff.mpr fun r ↦ ?_⟩
  · have hr := (PowerSeries.isRestricted_iff' ‖c‖ f).mp (hf.isRestricted ‖c‖)
    exact tendsto_zero_iff_norm_tendsto_zero.mpr (by simpa [norm_mul, norm_pow] using hr)
  · by_cases hnt : ∃ x : K, 1 < ‖x‖
    · obtain ⟨x, hx⟩ := hnt
      obtain ⟨k, hk⟩ := (tendsto_pow_atTop_atTop_of_one_lt hx).eventually_ge_atTop |r| |>.exists
      have hres : f.IsRestricted ‖x ^ k‖ := by
        rw [PowerSeries.isRestricted_iff']
        simpa [norm_mul, norm_pow] using tendsto_zero_iff_norm_tendsto_zero.mp (hc (x ^ k))
      exact TauCeti.PowerSeries.isRestricted_of_abs_le hres (by simpa [norm_pow] using hk)
    · push Not at hnt
      have h1 : Tendsto (fun n ↦ ‖PowerSeries.coeff n f‖) atTop (𝓝 0) := by
        simpa using tendsto_zero_iff_norm_tendsto_zero.mp (hc 1)
      obtain ⟨N, hN⟩ := eventually_atTop.mp (h1.eventually (Iio_mem_nhds one_pos))
      refine TauCeti.PowerSeries.isRestricted_of_forall_coeff_eq_zero (n := N) fun n hn ↦ ?_
      by_contra ha
      have hlt : ‖PowerSeries.coeff n f‖ < 1 := hN n hn
      have hinv : ‖(PowerSeries.coeff n f)⁻¹‖ ≤ 1 := hnt _
      have hone : (1 : ℝ) = ‖PowerSeries.coeff n f‖ * ‖(PowerSeries.coeff n f)⁻¹‖ := by
        rw [← norm_mul, mul_inv_cancel₀ ha, norm_one]
      linarith [mul_le_mul_of_nonneg_left hinv (norm_nonneg (PowerSeries.coeff n f))]

/-- A formal power series over a normed ring is entire if and only if its radius of convergence is
infinite (`⊤`). -/
theorem isEntire_iff_infinite_radius {R : Type*} [NormedRing R] (f : R⟦X⟧) :
    f.IsEntire ↔ f.radius = ⊤ :=
  PowerSeries.radius_eq_top_iff.symm

/-- Constant inner products $f(x) \mapsto f(c x)$ preserve linear combinations. -/
theorem rescale_linear_comb {R : Type*} [CommRing R] (a b c : R) (f g : R⟦X⟧) :
    PowerSeries.rescale c (a • f + b • g) =
      a • PowerSeries.rescale c f + b • PowerSeries.rescale c g := by
  ext n
  simp only [map_add, PowerSeries.coeff_rescale, PowerSeries.coeff_smul, smul_eq_mul]
  ring

/-- Constant inner products $f(x) \mapsto f(c x)$ preserve entireness. -/
theorem isEntire_rescale {R : Type*} [NormedCommRing R] (c : R) {f : R⟦X⟧} (hf : f.IsEntire) :
    (PowerSeries.rescale c f).IsEntire := hf.rescale c

/-! ### 2. Formal derivative and formal primitive -/

private lemma derivative_smul_eq {R : Type*} [CommRing R] (a : R) (f : R⟦X⟧) :
    d⁄dX (a • f) = a • d⁄dX f := by
  rw [PowerSeries.smul_eq_C_mul, Derivation.leibniz, PowerSeries.derivative_C, smul_zero,
    add_zero, smul_eq_mul, ← PowerSeries.smul_eq_C_mul]

/-- The formal derivative is linear with respect to linear combinations. -/
theorem derivative_linear_comb {R : Type*} [CommRing R] (a b : R) (f g : R⟦X⟧) :
    d⁄dX (a • f + b • g) = a • d⁄dX f + b • d⁄dX g := by
  rw [map_add, derivative_smul_eq, derivative_smul_eq]

/-- The formal derivative satisfies the Leibniz product rule. -/
theorem derivative_mul_leibniz {R : Type*} [CommRing R] (f g : R⟦X⟧) :
    d⁄dX (f * g) = f * d⁄dX g + d⁄dX f * g := by
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, mul_comm g]

/-- Differentiating a rescaled power series $f(ax)$ yields $a f'(ax)$. -/
theorem derivative_rescale_smul {R : Type*} [CommRing R] (a : R) (f : R⟦X⟧) :
    d⁄dX (PowerSeries.rescale a f) = a • PowerSeries.rescale a (d⁄dX f) := by
  ext n
  simp only [PowerSeries.coeff_derivative, PowerSeries.coeff_rescale, PowerSeries.coeff_smul,
    smul_eq_mul]
  ring

/-- The constant term of `MvPowerSeries.primitive () f` is `0`. -/
theorem constantCoeff_primitive {R : Type*} [CommRing R] [Algebra ℚ R] (f : R⟦X⟧) :
    PowerSeries.constantCoeff (MvPowerSeries.primitive () f) = 0 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, ← PowerSeries.coeff_coeToMvPowerSeries]
  exact MvPowerSeries.coeff_primitive_of_eq_zero () f (by simp)

/-- The `(n + 1)`-th coefficient of `MvPowerSeries.primitive () f` is
`algebraMap ℚ R ((n : ℚ) + 1)⁻¹ * PowerSeries.coeff n f`. -/
theorem coeff_primitive_succ {R : Type*} [CommRing R] [Algebra ℚ R] (f : R⟦X⟧) (n : ℕ) :
    PowerSeries.coeff (n + 1) (MvPowerSeries.primitive () f) =
      algebraMap ℚ R ((n : ℚ) + 1)⁻¹ * PowerSeries.coeff n f := by
  rw [← PowerSeries.coeff_coeToMvPowerSeries, Finsupp.single_add,
    MvPowerSeries.coeff_add_single_primitive, Finsupp.single_eq_same,
    PowerSeries.coeff_coeToMvPowerSeries, Algebra.smul_def]

/-- Coefficient formula for `MvPowerSeries.primitive () f`. -/
theorem coeff_primitive_eq {R : Type*} [CommRing R] [Algebra ℚ R] (f : R⟦X⟧) (n : ℕ) :
    PowerSeries.coeff n (MvPowerSeries.primitive () f) =
      if n = 0 then 0 else algebraMap ℚ R (n : ℚ)⁻¹ * PowerSeries.coeff (n - 1) f := by
  cases n with
  | zero => simp [PowerSeries.coeff_zero_eq_constantCoeff_apply, constantCoeff_primitive]
  | succ m =>
    simp only [Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
    exact coeff_primitive_succ f m

/-- Differentiating the formal primitive recovers the original series. -/
theorem derivative_primitive_eq {R : Type*} [CommRing R] [Algebra ℚ R] (f : R⟦X⟧) :
    d⁄dX (MvPowerSeries.primitive () f) = f :=
  MvPowerSeries.pderiv_primitive () f

/-- Taking the formal primitive of the formal derivative subtracts the constant term. -/
theorem primitive_derivative_eq {R : Type*} [CommRing R] [Algebra ℚ R] (f : R⟦X⟧) :
    MvPowerSeries.primitive () (d⁄dX f) = f - PowerSeries.C (PowerSeries.constantCoeff f) := by
  refine (MvPowerSeries.eq_primitive_iff.mpr ⟨?_, fun n hn ↦ ?_⟩).symm
  · change d⁄dX (f - PowerSeries.C (PowerSeries.constantCoeff f)) = d⁄dX f
    rw [map_sub, PowerSeries.derivative_C, sub_zero]
  · rw [← PowerSeries.coeff_def hn]; simp

/-- The formal primitive is linear with respect to linear combinations. -/
theorem primitive_linear_comb {R : Type*} [CommRing R] [Algebra ℚ R] (a b : R)
    (f g : R⟦X⟧) :
    MvPowerSeries.primitive () (a • f + b • g) =
      a • MvPowerSeries.primitive () f + b • MvPowerSeries.primitive () g := by
  rw [map_add, map_smul, map_smul]

/-- The formal primitive of a rescaled series $f(ax)$ ($a \ne 0$) equals
$a^{-1} (\int f)(ax)$. -/
theorem primitive_rescale_inv {K : Type*} [Field K] [CharZero K] {a : K} (ha : a ≠ 0)
    (f : K⟦X⟧) :
    MvPowerSeries.primitive () (PowerSeries.rescale a f) =
      a⁻¹ • PowerSeries.rescale a (MvPowerSeries.primitive () f) := by
  refine (MvPowerSeries.eq_primitive_iff.mpr ⟨?_, fun n hn ↦ ?_⟩).symm
  · change d⁄dX (a⁻¹ • PowerSeries.rescale a (MvPowerSeries.primitive () f)) =
      PowerSeries.rescale a f
    rw [derivative_smul_eq, derivative_rescale_smul, derivative_primitive_eq,
      smul_smul, inv_mul_cancel₀ ha, one_smul]
  · rw [← PowerSeries.coeff_def hn, PowerSeries.smul_eq_C_mul,
      PowerSeries.coeff_zero_eq_constantCoeff_apply, map_mul, PowerSeries.constantCoeff_C,
      ← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_rescale, pow_zero,
      one_mul, PowerSeries.coeff_zero_eq_constantCoeff_apply, constantCoeff_primitive, mul_zero]

/-- The formal derivative of an entire power series is entire. -/
theorem isEntire_derivative {R : Type*} [NormedCommRing R] {f : R⟦X⟧} (hf : f.IsEntire) :
    (d⁄dX f).IsEntire := hf.derivative

/-- The formal derivative of an entire real power series is entire. -/
theorem isEntire_derivative_real {f : ℝ⟦X⟧} (hf : f.IsEntire) :
    (d⁄dX f).IsEntire := hf.derivative

/-- Over a characteristic-zero normed field satisfying `1 ≤ ‖(n + 1 : K)‖` for all `n`, the
formal primitive of an entire series is entire. -/
theorem isEntire_primitive {K : Type*} [NormedField K] [CharZero K]
    (hnorm : ∀ n : ℕ, 1 ≤ ‖(n + 1 : K)‖) {f : K⟦X⟧} (hf : f.IsEntire) :
    PowerSeries.IsEntire (MvPowerSeries.primitive () f) := by
  refine PowerSeries.isEntire_iff.mpr fun r ↦ ?_
  rw [← PowerSeries.isRestricted_abs_iff, PowerSeries.isRestricted_iff',
    ← tendsto_add_atTop_iff_nat 1]
  have hlim : Tendsto (fun n ↦ ‖PowerSeries.coeff n f‖ * |r| ^ n * |r|) atTop (𝓝 0) := by
    simpa using ((PowerSeries.isRestricted_iff' |r| f).mp (hf.isRestricted |r|)).mul_const |r|
  refine squeeze_zero (fun _ ↦ by positivity) (fun n ↦ ?_) hlim
  have hcast : ((n : K) + 1) = algebraMap ℚ K ((n : ℚ) + 1) := by rw [map_add, map_natCast, map_one]
  rw [coeff_primitive_succ, map_inv₀, ← hcast, norm_mul, norm_inv, pow_succ]
  have hinv : ‖(n : K) + 1‖⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (hnorm n)
  calc
    ‖(n : K) + 1‖⁻¹ * ‖PowerSeries.coeff n f‖ * (|r| ^ n * |r|)
        ≤ 1 * ‖PowerSeries.coeff n f‖ * (|r| ^ n * |r|) := by gcongr
    _ = ‖PowerSeries.coeff n f‖ * |r| ^ n * |r| := by ring

/-- The formal primitive of an entire real power series is entire. -/
theorem isEntire_primitive_real {f : ℝ⟦X⟧} (hf : f.IsEntire) :
    PowerSeries.IsEntire (MvPowerSeries.primitive () f) :=
  isEntire_primitive (fun n ↦ by
    rw [Real.norm_eq_abs, abs_of_pos (by positivity)]
    exact le_add_of_nonneg_left (Nat.cast_nonneg n)) hf

/-- The formal primitive of an entire complex power series is entire. -/
theorem isEntire_primitive_complex {f : ℂ⟦X⟧} (hf : f.IsEntire) :
    PowerSeries.IsEntire (MvPowerSeries.primitive () f) :=
  isEntire_primitive (fun n ↦ by
    have hcast : (n : ℂ) + 1 = (((n + 1 : ℕ) : ℝ) : ℂ) := by push_cast; rfl
    rw [hcast, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
    exact_mod_cast Nat.succ_pos n) hf

/-! ### 3. Formal exponential -/

/-- The formal exponential power series $\mathrm{Exp}(x) = \sum_{n \ge 0} \frac{1}{n!} x^n$ over
$\mathbb{R}$. -/
noncomputable def formalExp : ℝ⟦X⟧ := PowerSeries.exp ℝ

/-- Unfolding lemma for `formalExp`. -/
theorem formalExp_def : formalExp = PowerSeries.exp ℝ := rfl

/-- The `n`-th coefficient of `formalExp` is `(n ! : ℝ)⁻¹`. -/
@[simp]
theorem coeff_formalExp (n : ℕ) : PowerSeries.coeff n formalExp = (n ! : ℝ)⁻¹ := by
  rw [formalExp_def, PowerSeries.coeff_exp]; simp

/-- The constant term of `formalExp` is `1`. -/
@[simp]
theorem constantCoeff_formalExp : PowerSeries.constantCoeff formalExp = 1 := by
  rw [formalExp_def, PowerSeries.constantCoeff_exp]

/-- The formal exponential `formalExp` is entire. -/
theorem isEntire_formalExp : formalExp.IsEntire := by
  rw [isEntire_iff_tendsto_coeff_mul_pow]
  intro c
  refine (Real.summable_pow_div_factorial c).tendsto_atTop_zero.congr fun n ↦ ?_
  rw [coeff_formalExp, div_eq_inv_mul]

/-- The formal derivative of `formalExp` equals `formalExp`. -/
theorem derivative_formalExp : d⁄dX formalExp = formalExp := by
  rw [formalExp_def, PowerSeries.derivative_exp]

/-- The formal primitive of `formalExp` equals `formalExp - 1`. -/
theorem primitive_formalExp : MvPowerSeries.primitive () formalExp = formalExp - 1 := by
  nth_rw 1 [← derivative_formalExp]
  rw [primitive_derivative_eq, constantCoeff_formalExp, map_one]

/-- Evaluating `formalExp` at `x : ℝ` gives `Real.exp x`. -/
@[simp]
theorem evalAt_formalExp (x : ℝ) : formalExp.evalAt x = Real.exp x := by
  rw [PowerSeries.evalAt_def, Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum ℝ]
  simp [smul_eq_mul]

/-- Evaluating the rescaled formal exponential `PowerSeries.rescale a formalExp` at `x : ℝ`
gives `Real.exp (a * x)`. -/
theorem evalAt_rescale_formalExp (a x : ℝ) :
    (PowerSeries.rescale a formalExp).evalAt x = Real.exp (a * x) := by
  rw [PowerSeries.evalAt_rescale, smul_eq_mul, evalAt_formalExp]

/-! ### 4. Taylor shifts and semiformal identities -/

/-- The Taylor shift $f(x + b)$ of a formal power series $f \in \mathbb{R}\llbracket X \rrbracket$
by $b \in \mathbb{R}$. -/
noncomputable def shift (b : ℝ) (f : ℝ⟦X⟧) : ℝ⟦X⟧ := PowerSeries.taylor b f

/-- Unfolding lemma for `shift`. -/
theorem shift_def (b : ℝ) (f : ℝ⟦X⟧) : shift b f = PowerSeries.taylor b f := rfl

/-- The `n`-th coefficient of `shift b f` is the value of the `n`-th Hasse derivative of `f` at
`b`. -/
@[simp]
theorem coeff_shift (b : ℝ) (f : ℝ⟦X⟧) (n : ℕ) :
    PowerSeries.coeff n (shift b f) = (PowerSeries.hasseDeriv n f).evalAt b := by
  rw [shift_def, PowerSeries.coeff_taylor]

/-- Series expansion for the coefficients of `shift b f`:
$[X^n] f(X + b) = \sum_{m = 0}^\infty \binom{m + n}{n} ([X^{m + n}] f) b^m$. -/
theorem coeff_shift_eq_tsum (b : ℝ) (f : ℝ⟦X⟧) (n : ℕ) :
    PowerSeries.coeff n (shift b f) =
      ∑' m : ℕ, ((m + n).choose n : ℝ) * PowerSeries.coeff (m + n) f * b ^ m := by
  rw [coeff_shift, PowerSeries.evalAt_def]; refine tsum_congr fun m ↦ ?_
  simp only [PowerSeries.coeff_hasseDeriv, smul_eq_mul]

/-- The shift of an entire real power series is entire. -/
theorem isEntire_shift {b : ℝ} {f : ℝ⟦X⟧} (hf : f.IsEntire) : (shift b f).IsEntire := by
  rw [shift_def]; exact hf.taylor b

/-- Shifting by `0` leaves any power series unchanged. -/
@[simp]
theorem shift_zero (f : ℝ⟦X⟧) : shift 0 f = f := by rw [shift_def, PowerSeries.taylor_zero]

/-- Evaluating the shift `shift b f` of an entire series at `x` gives `f.evalAt (x + b)`. -/
@[simp]
theorem evalAt_shift {b : ℝ} {f : ℝ⟦X⟧} (hf : f.IsEntire) (x : ℝ) :
    (shift b f).evalAt x = f.evalAt (x + b) := by
  rw [shift_def, hf.evalAt_taylor]

/-- Differentiation commutes with shifting on entire power series. -/
theorem derivative_shift {f : ℝ⟦X⟧} (hf : f.IsEntire) (b : ℝ) :
    d⁄dX (shift b f) = shift b (d⁄dX f) := by
  rw [shift_def, shift_def, ← PowerSeries.hasseDeriv_one_apply,
    ← PowerSeries.hasseDeriv_one_apply, hf.hasseDeriv_taylor b 1]

/-- On polynomials, `shift b` agrees with `Polynomial.taylor b`. -/
theorem shift_polynomial (b : ℝ) (p : ℝ[X]) :
    shift b (p : ℝ⟦X⟧) = (Polynomial.taylor b p : ℝ⟦X⟧) := by
  rw [shift_def, PowerSeries.taylor_coe]

/-- On polynomials, `shift b` arises from polynomial substitution $p(X + b)$. -/
theorem shift_polynomial_eq_comp (b : ℝ) (p : ℝ[X]) :
    shift b (p : ℝ⟦X⟧) = ((p.comp (Polynomial.X + Polynomial.C b) : ℝ[X]) : ℝ⟦X⟧) := by
  rw [shift_polynomial, Polynomial.taylor_apply]

/-- Shifting preserves linear combinations of entire power series. -/
theorem shift_linear_comb {f g : ℝ⟦X⟧} (hf : f.IsEntire) (hg : g.IsEntire) (a b c : ℝ) :
    shift c (a • f + b • g) = a • shift c f + b • shift c g := by
  rw [shift_def, shift_def, shift_def, (hf.smul a).taylor_add (hg.smul b) c,
    hf.taylor_smul a c, hg.taylor_smul b c]

/-- Repeated shifts compose additively on entire power series:
$f((x + c) + d) = f(x + (c + d))$. -/
theorem shift_shift {f : ℝ⟦X⟧} (hf : f.IsEntire) (c d : ℝ) :
    shift d (shift c f) = shift (c + d) f := by
  rw [shift_def, shift_def, shift_def, hf.taylor_taylor, add_comm d c]

/-- Shifting distributes over multiplication of entire power series:
$(f \cdot g)(x + c) = f(x + c) \cdot g(x + c)$. -/
theorem shift_mul {f g : ℝ⟦X⟧} (hf : f.IsEntire) (hg : g.IsEntire) (c : ℝ) :
    shift c (f * g) = shift c f * shift c g := by
  rw [shift_def, shift_def, shift_def, hf.taylor_mul hg c]

/-- Exponential shift-rescaling identity: for $a \ne 0$ and $b \in \mathbb{R}$,
$\mathrm{Exp}((ax) + b / a) = \mathrm{e}^b \cdot \mathrm{Exp}(ax)$. -/
theorem shift_rescale_formalExp {a b : ℝ} (ha : a ≠ 0) :
    shift (b / a) (PowerSeries.rescale a formalExp) =
      Real.exp b • PowerSeries.rescale a formalExp := by
  ext n
  rw [coeff_shift_eq_tsum, PowerSeries.coeff_smul, PowerSeries.coeff_rescale, coeff_formalExp,
    smul_eq_mul, Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum ℝ]
  dsimp only
  rw [← tsum_mul_right]
  refine tsum_congr fun m ↦ ?_
  rw [PowerSeries.coeff_rescale, coeff_formalExp, smul_eq_mul]
  have hchoose : ((m + n).choose n : ℝ) = ((m + n)! : ℝ) / ((n ! : ℝ) * (m ! : ℝ)) := by
    have hnat : (m + n).choose n * (n ! * m !) = (m + n)! := by
      have h1 := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_left n m)
      rw [Nat.add_sub_cancel] at h1; linarith
    have hcast : ((m + n).choose n : ℝ) * ((n ! : ℝ) * (m ! : ℝ)) = ((m + n)! : ℝ) := by
      exact_mod_cast hnat
    exact eq_div_of_mul_eq (by positivity) hcast
  have hfac : ((m + n)! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have ham : a ^ m ≠ 0 := pow_ne_zero m ha
  rw [hchoose, pow_add, div_pow]; field_simp

/-! ### 5. Newton integral of formal power series -/

/-- The Newton integral $\int_u^v f = (\int f)(v) - (\int f)(u)$ of a formal power series
$f \in \mathbb{R}\llbracket X \rrbracket$ from $u$ to $v$. -/
noncomputable def newtonInt (f : ℝ⟦X⟧) (u v : ℝ) : ℝ :=
  PowerSeries.evalAt (MvPowerSeries.primitive () f) v -
    PowerSeries.evalAt (MvPowerSeries.primitive () f) u

/-- Unfolding lemma for `newtonInt`. -/
theorem newtonInt_def (f : ℝ⟦X⟧) (u v : ℝ) :
    newtonInt f u v =
      PowerSeries.evalAt (MvPowerSeries.primitive () f) v -
        PowerSeries.evalAt (MvPowerSeries.primitive () f) u :=
  rfl

/-- Evaluation of the zero-constant-term formal primitive as an infinite series
$\sum_{n = 0}^\infty a_n \frac{x^{n + 1}}{n + 1}$. -/
theorem evalAt_primitive (f : ℝ⟦X⟧) (x : ℝ) :
    PowerSeries.evalAt (MvPowerSeries.primitive () f) x =
      ∑' n : ℕ, PowerSeries.coeff n f * (x ^ (n + 1) / (n + 1 : ℝ)) := by
  rw [PowerSeries.evalAt_def]
  set g : ℕ → ℝ := fun n ↦ PowerSeries.coeff n (MvPowerSeries.primitive () f) • x ^ n
  have h01 : ∑' n : ℕ, g n = ∑' n : ℕ, g (n + 1) := by
    by_cases hg : Summable g
    · have hg0 : g 0 = 0 := by
        simp [g, PowerSeries.coeff_zero_eq_constantCoeff_apply, constantCoeff_primitive]
      rw [hg.tsum_eq_zero_add, hg0, zero_add]
    · have hg1 : ¬ Summable (fun n ↦ g (n + 1)) := mt (summable_nat_add_iff 1).mp hg
      rw [tsum_eq_zero_of_not_summable hg, tsum_eq_zero_of_not_summable hg1]
  rw [h01]
  refine tsum_congr fun n ↦ ?_
  simp only [g, coeff_primitive_succ, map_inv₀, map_add, map_natCast, map_one, smul_eq_mul]
  ring

/-- Series formula for the Newton integral:
$\int_u^v f = \sum_{n \ge 0} a_n \frac{v^{n + 1}}{n + 1} -
\sum_{n \ge 0} a_n \frac{u^{n + 1}}{n + 1}$. -/
theorem newtonInt_eq_tsum_sub (f : ℝ⟦X⟧) (u v : ℝ) :
    newtonInt f u v =
      (∑' n : ℕ, PowerSeries.coeff n f * (v ^ (n + 1) / (n + 1 : ℝ))) -
        (∑' n : ℕ, PowerSeries.coeff n f * (u ^ (n + 1) / (n + 1 : ℝ))) := by
  rw [newtonInt_def, evalAt_primitive, evalAt_primitive]

/-- The Newton integral over a degenerate interval $[u, u]$ vanishes. -/
@[simp]
theorem newtonInt_self (f : ℝ⟦X⟧) (u : ℝ) : newtonInt f u u = 0 := sub_self _

/-- Fundamental theorem of semiformal calculus: for any entire series $f \in \mathbb{R}\{x\}$,
$\int_u^v f' = f(v) - f(u)$. -/
theorem newtonInt_derivative {f : ℝ⟦X⟧} (hf : f.IsEntire) (u v : ℝ) :
    newtonInt (d⁄dX f) u v = f.evalAt v - f.evalAt u := by
  rw [newtonInt_def, primitive_derivative_eq]
  have hc : (PowerSeries.C (PowerSeries.constantCoeff f)).IsEntire := PowerSeries.isEntire_C _
  rw [hf.evalAt_sub hc v, hf.evalAt_sub hc u, PowerSeries.evalAt_C, PowerSeries.evalAt_C]
  simp

/-- Linearity of the Newton integral:
$\int_u^v (af + bg) = a \int_u^v f + b \int_u^v g$. -/
theorem newtonInt_linear_comb {f g : ℝ⟦X⟧} (hf : f.IsEntire) (hg : g.IsEntire)
    (u v a b : ℝ) :
    newtonInt (a • f + b • g) u v = a * newtonInt f u v + b * newtonInt g u v := by
  rw [newtonInt_def, primitive_linear_comb]
  have hF : PowerSeries.IsEntire (MvPowerSeries.primitive () f) := isEntire_primitive_real hf
  have hG : PowerSeries.IsEntire (MvPowerSeries.primitive () g) := isEntire_primitive_real hg
  rw [(hF.smul a).evalAt_add (hG.smul b) v, (hF.smul a).evalAt_add (hG.smul b) u,
    hF.evalAt_smul a v, hG.evalAt_smul b v, hF.evalAt_smul a u, hG.evalAt_smul b u,
    smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul, newtonInt_def, newtonInt_def]
  ring

/-- Additive decomposition of the Newton integral across adjacent intervals:
$\int_u^w f = \int_u^v f + \int_v^w f$. -/
theorem newtonInt_add_adjacent (f : ℝ⟦X⟧) (u v w : ℝ) :
    newtonInt f u w = newtonInt f u v + newtonInt f v w := by
  rw [newtonInt_def, newtonInt_def, newtonInt_def]; ring

/-- Shift of the integration interval for the Newton integral:
$\int_u^v f(x + b) = \int_{u + b}^{v + b} f(x)$. -/
theorem newtonInt_shift {f : ℝ⟦X⟧} (hf : f.IsEntire) (u v b : ℝ) :
    newtonInt (shift b f) u v = newtonInt f (u + b) (v + b) := by
  have hF : PowerSeries.IsEntire (MvPowerSeries.primitive () f) := isEntire_primitive_real hf
  have hderiv : d⁄dX (shift b (MvPowerSeries.primitive () f)) = shift b f := by
    rw [derivative_shift hF b, derivative_primitive_eq]
  rw [← hderiv, newtonInt_derivative (isEntire_shift hF) u v, evalAt_shift hF v,
    evalAt_shift hF u, newtonInt_def]

/-! ### 6. Improper Newton integral and transformations -/

/-- Predicate asserting that the improper Newton integral $\int_u^{+\infty} f$ exists and equals
$L \in \mathbb{R}$. -/
def HasImproperNewtonInt (f : ℝ⟦X⟧) (u L : ℝ) : Prop :=
  Tendsto (fun b : ℝ ↦ newtonInt f u b) atTop (𝓝 L)

/-- Unfolding lemma for `HasImproperNewtonInt`. -/
theorem hasImproperNewtonInt_def (f : ℝ⟦X⟧) (u L : ℝ) :
    HasImproperNewtonInt f u L = Tendsto (fun b : ℝ ↦ newtonInt f u b) atTop (𝓝 L) := rfl

/-- Characterization of `HasImproperNewtonInt`. -/
@[simp, grind =]
theorem hasImproperNewtonInt_iff (f : ℝ⟦X⟧) (u L : ℝ) :
    HasImproperNewtonInt f u L ↔ Tendsto (fun b : ℝ ↦ newtonInt f u b) atTop (𝓝 L) := Iff.rfl

/-- Predicate asserting that the improper Newton integral $\int_u^{+\infty} f$ exists. -/
def ImproperNewtonIntExists (f : ℝ⟦X⟧) (u : ℝ) : Prop :=
  ∃ L : ℝ, HasImproperNewtonInt f u L

/-- Unfolding lemma for `ImproperNewtonIntExists`. -/
theorem improperNewtonIntExists_def (f : ℝ⟦X⟧) (u : ℝ) :
    ImproperNewtonIntExists f u = ∃ L : ℝ, HasImproperNewtonInt f u L := rfl

/-- Characterization of `ImproperNewtonIntExists`. -/
@[simp, grind =]
theorem improperNewtonIntExists_iff (f : ℝ⟦X⟧) (u : ℝ) :
    ImproperNewtonIntExists f u ↔ ∃ L : ℝ, HasImproperNewtonInt f u L := Iff.rfl

/-- Value $\int_u^{+\infty} f \in \mathbb{R}$ of the improper Newton integral of $f$ from $u$ to
$+\infty$. -/
noncomputable def improperNewtonInt (f : ℝ⟦X⟧) (u : ℝ) : ℝ :=
  limUnder atTop (fun b : ℝ ↦ newtonInt f u b)

/-- Unfolding lemma for `improperNewtonInt`. -/
theorem improperNewtonInt_def (f : ℝ⟦X⟧) (u : ℝ) :
    improperNewtonInt f u = limUnder atTop (fun b : ℝ ↦ newtonInt f u b) := rfl

/-- Uniqueness of the limit of an improper Newton integral. -/
theorem HasImproperNewtonInt.unique {f : ℝ⟦X⟧} {u L₁ L₂ : ℝ}
    (h₁ : HasImproperNewtonInt f u L₁) (h₂ : HasImproperNewtonInt f u L₂) : L₁ = L₂ :=
  tendsto_nhds_unique h₁ h₂

/-- If `HasImproperNewtonInt f u L` holds, then `improperNewtonInt f u = L`. -/
theorem HasImproperNewtonInt.improperNewtonInt_eq {f : ℝ⟦X⟧} {u L : ℝ}
    (h : HasImproperNewtonInt f u L) : improperNewtonInt f u = L :=
  h.limUnder_eq

/-- If `HasImproperNewtonInt f u L` holds, then `ImproperNewtonIntExists f u` holds. -/
theorem HasImproperNewtonInt.exists {f : ℝ⟦X⟧} {u L : ℝ}
    (h : HasImproperNewtonInt f u L) : ImproperNewtonIntExists f u :=
  ⟨L, h⟩

/-- If `ImproperNewtonIntExists f u` holds, then `improperNewtonInt f u` is the improper limit. -/
theorem ImproperNewtonIntExists.hasImproperNewtonInt {f : ℝ⟦X⟧} {u : ℝ}
    (h : ImproperNewtonIntExists f u) : HasImproperNewtonInt f u (improperNewtonInt f u) := by
  obtain ⟨L, hL⟩ := h; rwa [hL.improperNewtonInt_eq]

/-- Sequential characterization of `HasImproperNewtonInt`: the improper Newton integral equals $L$
if and only if $\int_u^{b_n} f \to L$ for every real sequence $(b_n)$ tending to $+\infty$. -/
theorem hasImproperNewtonInt_iff_forall_seq (f : ℝ⟦X⟧) (u L : ℝ) :
    HasImproperNewtonInt f u L ↔
      ∀ b : ℕ → ℝ, Tendsto b atTop atTop →
        Tendsto (fun n ↦ newtonInt f u (b n)) atTop (𝓝 L) :=
  tendsto_iff_seq_tendsto

/-- Sequential characterization of `ImproperNewtonIntExists`: if
$\lim_{n \to \infty} \int_u^{b_n} f$ exists in $\mathbb{R}$ for every real sequence $(b_n)$ tending
to $+\infty$, then the limit is independent of $(b_n)$ and `ImproperNewtonIntExists f u` holds. -/
theorem improperNewtonIntExists_iff_forall_seq_converges (f : ℝ⟦X⟧) (u : ℝ) :
    ImproperNewtonIntExists f u ↔
      ∀ b : ℕ → ℝ, Tendsto b atTop atTop →
        ∃ L : ℝ, Tendsto (fun n ↦ newtonInt f u (b n)) atTop (𝓝 L) := by
  refine ⟨fun ⟨L, hL⟩ b hb ↦ ⟨L, hL.comp hb⟩, fun h ↦ ?_⟩
  let b₀ : ℕ → ℝ := fun n ↦ (n : ℝ)
  have hb₀ : Tendsto b₀ atTop atTop := tendsto_natCast_atTop_atTop
  obtain ⟨L, hL⟩ := h b₀ hb₀
  refine ⟨L, (hasImproperNewtonInt_iff_forall_seq f u L).mpr fun b hb ↦ ?_⟩
  obtain ⟨L_b, hLb⟩ := h b hb
  let c : ℕ → ℝ := fun n ↦ if Even n then b₀ (n / 2) else b (n / 2)
  have hc : Tendsto c atTop atTop := by
    rw [tendsto_atTop_atTop] at hb₀ hb ⊢
    intro M
    obtain ⟨N₀, hN₀⟩ := hb₀ M; obtain ⟨N₁, hN₁⟩ := hb M
    refine ⟨2 * max N₀ N₁, fun n hn ↦ ?_⟩
    have hdiv0 : N₀ ≤ n / 2 := le_trans (le_max_left N₀ N₁) (by omega)
    have hdiv1 : N₁ ≤ n / 2 := le_trans (le_max_right N₀ N₁) (by omega)
    dsimp only [c]; split_ifs
    · exact hN₀ (n / 2) hdiv0
    · exact hN₁ (n / 2) hdiv1
  obtain ⟨L_c, hLc⟩ := h c hc
  have h2k : Tendsto (fun k : ℕ ↦ 2 * k) atTop atTop :=
    tendsto_atTop_atTop.mpr fun m ↦ ⟨m, fun k hk ↦ by omega⟩
  have h2k1 : Tendsto (fun k : ℕ ↦ 2 * k + 1) atTop atTop :=
    tendsto_atTop_atTop.mpr fun m ↦ ⟨m, fun k hk ↦ by omega⟩
  have hL_eq : L = L_c := by
    have hsub0 : Tendsto (fun k : ℕ ↦ newtonInt f u (b₀ k)) atTop (𝓝 L_c) := by
      refine (hLc.comp h2k).congr fun k ↦ ?_; simp [c]
    exact tendsto_nhds_unique hL hsub0
  have hLb_eq : L_b = L_c := by
    have hsub1 : Tendsto (fun k : ℕ ↦ newtonInt f u (b k)) atTop (𝓝 L_c) := by
      refine (hLc.comp h2k1).congr fun k ↦ ?_
      simp [c, show (2 * k + 1) / 2 = k by omega]
    exact tendsto_nhds_unique hLb hsub1
  rwa [hLb_eq, ← hL_eq] at hLb

/-- Linearity of improper Newton integrals (limit form). -/
theorem hasImproperNewtonInt_linear_comb {f g : ℝ⟦X⟧} (hf : f.IsEntire) (hg : g.IsEntire)
    {u L₁ L₂ : ℝ} (a b : ℝ) (h₁ : HasImproperNewtonInt f u L₁)
    (h₂ : HasImproperNewtonInt g u L₂) :
    HasImproperNewtonInt (a • f + b • g) u (a * L₁ + b * L₂) := by
  rw [hasImproperNewtonInt_def]; simp_rw [newtonInt_linear_comb hf hg u _ a b]
  exact (h₁.const_mul a).add (h₂.const_mul b)

/-- Linearity of existence of improper Newton integrals. -/
theorem improperNewtonIntExists_linear_comb {f g : ℝ⟦X⟧} (hf : f.IsEntire) (hg : g.IsEntire)
    {u : ℝ} (a b : ℝ) (h₁ : ImproperNewtonIntExists f u)
    (h₂ : ImproperNewtonIntExists g u) :
    ImproperNewtonIntExists (a • f + b • g) u := by
  obtain ⟨L₁, hL₁⟩ := h₁; obtain ⟨L₂, hL₂⟩ := h₂
  exact (hasImproperNewtonInt_linear_comb hf hg a b hL₁ hL₂).exists

/-- Linearity of improper Newton integrals:
$\int_u^{+\infty} (af + bg) = a \int_u^{+\infty} f + b \int_u^{+\infty} g$. -/
theorem improperNewtonInt_linear_comb {f g : ℝ⟦X⟧} (hf : f.IsEntire) (hg : g.IsEntire)
    {u : ℝ} (a b : ℝ) (h₁ : ImproperNewtonIntExists f u)
    (h₂ : ImproperNewtonIntExists g u) :
    improperNewtonInt (a • f + b • g) u =
      a * improperNewtonInt f u + b * improperNewtonInt g u := by
  obtain ⟨L₁, hL₁⟩ := h₁; obtain ⟨L₂, hL₂⟩ := h₂
  rw [hL₁.improperNewtonInt_eq, hL₂.improperNewtonInt_eq,
    (hasImproperNewtonInt_linear_comb hf hg a b hL₁ hL₂).improperNewtonInt_eq]

/-- Additive decomposition of improper Newton integrals (limit equivalence). -/
theorem hasImproperNewtonInt_add_adjacent_iff (f : ℝ⟦X⟧) (u v L : ℝ) :
    HasImproperNewtonInt f u (newtonInt f u v + L) ↔ HasImproperNewtonInt f v L := by
  rw [hasImproperNewtonInt_def, hasImproperNewtonInt_def]
  have heq :
      (fun b : ℝ ↦ newtonInt f u b) = fun b : ℝ ↦ newtonInt f u v + newtonInt f v b :=
    funext (newtonInt_add_adjacent f u v)
  rw [heq]
  refine ⟨fun h ↦ ?_, fun h ↦ tendsto_const_nhds.add h⟩
  have hsub := h.sub (tendsto_const_nhds (x := newtonInt f u v))
  convert hsub using 1
  · ext b; ring
  · congr 1; ring

/-- Equivalence of existence of improper Newton integrals under changing the lower endpoint. -/
theorem improperNewtonIntExists_add_adjacent_iff (f : ℝ⟦X⟧) (u v : ℝ) :
    ImproperNewtonIntExists f u ↔ ImproperNewtonIntExists f v := by
  refine ⟨fun ⟨L, hL⟩ ↦ ⟨L - newtonInt f u v, ?_⟩,
    fun ⟨L, hL⟩ ↦ ⟨newtonInt f u v + L, (hasImproperNewtonInt_add_adjacent_iff f u v L).mpr hL⟩⟩
  rw [← hasImproperNewtonInt_add_adjacent_iff f u v (L - newtonInt f u v), add_sub_cancel]
  exact hL

/-- Additive decomposition of improper Newton integrals:
$\int_u^{+\infty} f = \int_u^v f + \int_v^{+\infty} f$ whenever one of the two improper Newton
integrals exists. -/
theorem improperNewtonInt_add_adjacent (f : ℝ⟦X⟧) (u v : ℝ)
    (h : ImproperNewtonIntExists f u ∨ ImproperNewtonIntExists f v) :
    improperNewtonInt f u = newtonInt f u v + improperNewtonInt f v := by
  have hv : ImproperNewtonIntExists f v :=
    h.elim (fun hu ↦ (improperNewtonIntExists_add_adjacent_iff f u v).mp hu) id
  obtain ⟨L, hL⟩ := hv
  rw [hL.improperNewtonInt_eq,
    ((hasImproperNewtonInt_add_adjacent_iff f u v L).mpr hL).improperNewtonInt_eq]

/-- Shift invariance of improper Newton integrals (limit equivalence). -/
theorem hasImproperNewtonInt_shift_iff {f : ℝ⟦X⟧} (hf : f.IsEntire) (u b L : ℝ) :
    HasImproperNewtonInt (shift b f) u L ↔ HasImproperNewtonInt f (u + b) L := by
  rw [hasImproperNewtonInt_def, hasImproperNewtonInt_def]
  simp_rw [newtonInt_shift hf u _ b]
  change Tendsto ((fun c : ℝ ↦ newtonInt f (u + b) c) ∘ (fun c : ℝ ↦ c + b)) atTop (𝓝 L) ↔ _
  rw [← tendsto_map'_iff, map_add_atTop_eq b]

/-- Equivalence of existence of improper Newton integrals under shifting the integrand. -/
theorem improperNewtonIntExists_shift_iff {f : ℝ⟦X⟧} (hf : f.IsEntire) (u b : ℝ) :
    ImproperNewtonIntExists (shift b f) u ↔ ImproperNewtonIntExists f (u + b) := by
  simp only [improperNewtonIntExists_def, hasImproperNewtonInt_shift_iff hf]

/-- Shift invariance of improper Newton integrals:
$\int_u^{+\infty} f(x + b) = \int_{u + b}^{+\infty} f(x)$ whenever one of the two improper Newton
integrals exists. -/
theorem improperNewtonInt_shift {f : ℝ⟦X⟧} (hf : f.IsEntire) (u b : ℝ)
    (h : ImproperNewtonIntExists (shift b f) u ∨ ImproperNewtonIntExists f (u + b)) :
    improperNewtonInt (shift b f) u = improperNewtonInt f (u + b) := by
  have hR : ImproperNewtonIntExists f (u + b) :=
    h.elim (fun hL ↦ (improperNewtonIntExists_shift_iff hf u b).mp hL) id
  obtain ⟨L, hL⟩ := hR
  rw [hL.improperNewtonInt_eq,
    ((hasImproperNewtonInt_shift_iff hf u b L).mpr hL).improperNewtonInt_eq]

/-! ### 7. Benchmark exponential integrals -/

/-- Exact Newton integral of the formal exponential:
$\int_u^v \mathrm{Exp}(x) = \mathrm{e}^v - \mathrm{e}^u$. -/
theorem newtonInt_formalExp (u v : ℝ) :
    newtonInt formalExp u v = Real.exp v - Real.exp u := by
  rw [newtonInt_def, primitive_formalExp,
    isEntire_formalExp.evalAt_sub PowerSeries.isEntire_one v,
    isEntire_formalExp.evalAt_sub PowerSeries.isEntire_one u,
    evalAt_formalExp, evalAt_formalExp, PowerSeries.evalAt_one, PowerSeries.evalAt_one]
  ring

/-- Formal primitive of $\mathrm{Exp}(-x)$: $\int \mathrm{Exp}(-x) = 1 - \mathrm{Exp}(-x)$. -/
theorem primitive_rescale_neg_one_formalExp :
    MvPowerSeries.primitive () (PowerSeries.rescale (-1) formalExp) =
      1 - PowerSeries.rescale (-1) formalExp := by
  rw [primitive_rescale_inv (by norm_num : (-1 : ℝ) ≠ 0) formalExp, primitive_formalExp,
    map_sub, map_one, inv_neg, inv_one, neg_one_smul]
  ring

/-- Exact Newton integral of $\mathrm{Exp}(-x)$:
$\int_u^v \mathrm{Exp}(-x) = \mathrm{e}^{-u} - \mathrm{e}^{-v}$. -/
theorem newtonInt_rescale_neg_one_formalExp (u v : ℝ) :
    newtonInt (PowerSeries.rescale (-1) formalExp) u v = Real.exp (-u) - Real.exp (-v) := by
  rw [newtonInt_def, primitive_rescale_neg_one_formalExp]
  have hexp : (PowerSeries.rescale (-1) formalExp).IsEntire := isEntire_formalExp.rescale (-1)
  rw [PowerSeries.isEntire_one.evalAt_sub hexp v, PowerSeries.isEntire_one.evalAt_sub hexp u,
    PowerSeries.evalAt_one v, PowerSeries.evalAt_one u,
    evalAt_rescale_formalExp, evalAt_rescale_formalExp, neg_one_mul, neg_one_mul]
  ring

/-- Improper Newton integral of $\mathrm{Exp}(-x)$ on $[0, +\infty)$:
$\int_0^{+\infty} \mathrm{Exp}(-x) = 1$. -/
theorem hasImproperNewtonInt_rescale_neg_one_formalExp :
    HasImproperNewtonInt (PowerSeries.rescale (-1) formalExp) 0 1 := by
  rw [hasImproperNewtonInt_def]; simp_rw [newtonInt_rescale_neg_one_formalExp, neg_zero,
    Real.exp_zero]
  have hlim : Tendsto (fun b : ℝ ↦ Real.exp (-b)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot
  simpa using tendsto_const_nhds.sub hlim

end Papers.arxiv_2601_01019
