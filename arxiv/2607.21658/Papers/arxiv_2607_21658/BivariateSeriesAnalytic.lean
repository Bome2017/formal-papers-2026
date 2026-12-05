module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammad F. Marashdeh, "A phase transition
   in the directional growth of lamplighter groups", arXiv:2607.21658 (v1),
   https://arxiv.org/abs/2607.21658v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_21658.BivariateSeries
public import Papers.arxiv_2607_21658.PhaseTransition
public import Papers.arxiv_2607_21658.ExactCount
public import Papers.arxiv_2607_21658.Tropical
public import PaperLib.GroupTheory.Amenable.Coamenable
public import PaperLib.GroupTheory.Amenable.Elementary
public import TauCeti.Analysis.Convex.Conjugate
public import Mathlib.Analysis.Meromorphic.Basic
public import Mathlib.Analysis.Meromorphic.Order
public import Mathlib.Analysis.Meromorphic.NormalForm
public import Mathlib.Data.ZMod.Basic

import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Analytic.Linear
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Topology.Algebra.InfiniteSum.Ring

/-!
# Complex Bivariate Growth Series, Singularities, Legendre Transform, and Growth Gap

Establishes the analytic half of Theorem `\label{thm:series}` and Corollary `\label{cor:gap}`
for `L_F = F ≀ ℤ`:

1. **Complex rational continuation and absolute convergence**: defines the
   complex rational functions `frozenDenomC`, `movingArgC`, `extRat`, and `bivariateRat`, proves
   absolute convergence (`HasSum`) of both the spherical and elementwise bivariate series on the
   open polydisk `|s|^2 (1 + r |s|) < 1`, `|s| (1 + r |s|) max(|y|, |y|⁻¹) < 1`, and characterizes
   the real radii of convergence via `1 / rho r` and `1 / omega r`.
2. **Meromorphic continuation, Case-1 removable singularities at `s = ±1`, and polar locus**:
   proves meromorphicity on `ℂ`, analyticity of `bivariateRat r · y` at `s = 1` (for all
   `r > 0`, `y ≠ 0`) and at `s = -1` (for all `r > 0`, `y ≠ 0` away from the exceptional double
   cancellation `r = 1/2, y ∈ {-2, -1/2}` where `bivariateRat` has a removable discontinuity
   with `meromorphicOrderAt ≥ 0` and `lim_{s → -1} = 8`), determines the exact polar locus
   `meromorphicOrderAt < 0`, and solves for the positive moving root `movingRootPos r y`.
3. **Legendre–Fenchel transform via `TauCeti.fenchelConjugate`**: evaluates the Fenchel conjugate
   of the dominant unilateral log-singularity curves `domLogRatePos` on `[0, 1]` and
   `domLogRateNeg` on `[-1, 0]` to `-spectrum r β`, separating the frozen subballistic phase from
   the moving ballistic phase, and proves strict dominance of the frozen curve for
   `β ∈ [0, betaStar r)`.
4. **Relative growth gap and co-amenability**: proves `baseSubgroup F` is
   co-amenable and `Lamplighter F` is elementary amenable (as theorems, never global
   instances), computes `lim_{n → ∞} relBallGrowth^{1/n} = lim_{n → ∞} relSphericalGrowth^{1/n}`
   `= rho r < omega r`, and exhibits the unbounded growth-deficiency family
   `Multiplicative (ZMod (k + 2))`.

## Source correspondence

Corresponds to Theorem `\label{thm:series}` (lines 116–126, 334–351) and Corollary
`\label{cor:gap}` (lines 129–135, 353–355) of `arXiv:2607.21658v1`.

## Formalization Notes

* `analyticAt_bivariateRat_one`, `analyticAt_bivariateRat_neg_one_of_ne_half`, and
  `meromorphicOrderAt_bivariateRat_lt_zero_iff`: contrary to `\label{thm:series}` (lines 124 and
  348–349), the factors `1 - s (1 + r s) y^{±1}` can vanish at `s = ±1` (e.g., at `s = 1` for
  `y = (1 + r)^{±1}` and at `s = -1` for integer `r ≥ 2` and `y = (r - 1)^{±1}`), yet the
  pre-factor `(1 - s^2)^2 (1 - M(s)^2)` cancels these zeros so `s = ±1` are removable
  singularities (analytic for all integer `r ≥ 1` and `y ≠ 0`), never poles.
-/

public section

open Filter Set
open scoped Topology BigOperators

namespace Papers.arxiv_2607_21658

/-! ### 1. Complex Rational Continuation and Absolute Convergence -/

section ComplexSeries

/-- The complex frozen denominator `1 - s^2 (1 + r s)`. -/
def frozenDenomC (r s : ℂ) : ℂ := 1 - s ^ 2 * (1 + r * s)

/-- Definitional unfolding of `frozenDenomC`. -/
theorem frozenDenomC_def (r s : ℂ) : frozenDenomC r s = 1 - s ^ 2 * (1 + r * s) := by rfl

/-- The complex moving argument `s (1 + r s)`. -/
def movingArgC (r s : ℂ) : ℂ := s * (1 + r * s)

/-- Definitional unfolding of `movingArgC`. -/
theorem movingArgC_def (r s : ℂ) : movingArgC r s = s * (1 + r * s) := by rfl

/-- Complex rational continuation `(1 - s^2) / (1 - s^2 (1 + r s))` of `extSeries r`. -/
noncomputable def extRat (r s : ℂ) : ℂ := (1 - s ^ 2) / frozenDenomC r s

/-- Definitional unfolding of `extRat`. -/
theorem extRat_def (r s : ℂ) : extRat r s = (1 - s ^ 2) / frozenDenomC r s := by rfl

/-- Complex bivariate rational growth function `W(s, y)`. -/
noncomputable def bivariateRat (r s y : ℂ) : ℂ :=
  extRat r s ^ 2 * (1 + r * s) * (1 - movingArgC r s ^ 2) /
    ((1 - movingArgC r s * y) * (1 - movingArgC r s * y⁻¹))

/-- Definitional unfolding of `bivariateRat`. -/
theorem bivariateRat_def (r s y : ℂ) :
    bivariateRat r s y =
      extRat r s ^ 2 * (1 + r * s) * (1 - movingArgC r s ^ 2) /
        ((1 - movingArgC r s * y) * (1 - movingArgC r s * y⁻¹)) := by rfl

/-- Additive representation `extRat r s = 1 + r s^3 / (1 - s^2 (1 + r s))`. -/
theorem extRat_eq_one_add {r s : ℂ} (h : frozenDenomC r s ≠ 0) :
    extRat r s = 1 + r * s ^ 3 / frozenDenomC r s := by
  rw [extRat_def, one_add_div h, frozenDenomC_def]; congr 1; ring

/-- Geometric-sum decomposition of `bivariateRat r s y`. -/
theorem bivariateRat_eq_sum_geom {r s y : ℂ} (hy : y ≠ 0) (h1 : 1 - movingArgC r s * y ≠ 0)
    (h2 : 1 - movingArgC r s * y⁻¹ ≠ 0) :
    bivariateRat r s y =
      extRat r s ^ 2 * (1 + r * s) *
        ((1 - movingArgC r s * y)⁻¹ + (1 - movingArgC r s * y⁻¹)⁻¹ - 1) := by
  rw [bivariateRat_def]; set M := movingArgC r s
  have h2' : y - M ≠ 0 := fun h ↦ h2 (by rw [← sub_eq_zero.mp h, mul_inv_cancel₀ hy, sub_self])
  rw [show (1 - M * y)⁻¹ + (1 - M * y⁻¹)⁻¹ - 1 = (1 - M ^ 2) / ((1 - M * y) * (1 - M * y⁻¹))
    by field_simp [h1, h2, h2', hy]; ring]; ring

private lemma omega_pos_of_nonneg {r : ℝ} (hr : 0 ≤ r) : 0 < omega r := by
  rw [omega_def]; have := Real.sqrt_nonneg (1 + 4 * r); positivity

/-- Real frozen-root convergence radius characterization: `s₀^2 (1 + r s₀) < 1 ↔ s₀ < (rho r)⁻¹`
for `r > 0` and `s₀ ≥ 0`. -/
theorem norm_sq_mul_one_add_lt_one_iff {r s₀ : ℝ} (hr : 0 < r) (hs : 0 ≤ s₀) :
    s₀ ^ 2 * (1 + r * s₀) < 1 ↔ s₀ < (rho r)⁻¹ := by
  have hc : (rho r)⁻¹ ^ 2 * (1 + r * (rho r)⁻¹) = 1 := by
    field_simp [(rho_pos hr).ne']; linarith [rho_cube hr]
  have hfac : s₀ ^ 2 * (1 + r * s₀) - 1 = (s₀ - (rho r)⁻¹) *
      (s₀ + (rho r)⁻¹ + r * (s₀ ^ 2 + s₀ * (rho r)⁻¹ + (rho r)⁻¹ ^ 2)) := by nth_rw 2 [← hc]; ring
  have hp : 0 < s₀ + (rho r)⁻¹ + r * (s₀ ^ 2 + s₀ * (rho r)⁻¹ + (rho r)⁻¹ ^ 2) := by
    have := inv_pos.mpr (rho_pos hr); positivity
  exact ⟨fun h ↦ sub_lt_zero.mp (neg_of_mul_neg_left (hfac ▸ sub_lt_zero.mpr h) hp.le),
    fun h ↦ sub_lt_zero.mp (hfac ▸ mul_neg_of_neg_of_pos (sub_lt_zero.mpr h) hp)⟩

/-- Real moving-root convergence radius characterization: `s₀ (1 + r s₀) < 1 ↔ s₀ < (omega r)⁻¹`
for `r ≥ 0` and `s₀ ≥ 0`. -/
theorem norm_mul_one_add_lt_one_iff {r s₀ : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s₀) :
    s₀ * (1 + r * s₀) < 1 ↔ s₀ < (omega r)⁻¹ := by
  have hc : (omega r)⁻¹ * (1 + r * (omega r)⁻¹) = 1 := by
    field_simp [(omega_pos_of_nonneg hr).ne']; linarith [omega_sq hr]
  have hfac : s₀ * (1 + r * s₀) - 1 =
      (s₀ - (omega r)⁻¹) * (1 + r * (s₀ + (omega r)⁻¹)) := by nth_rw 2 [← hc]; ring
  have hp : 0 < 1 + r * (s₀ + (omega r)⁻¹) := by
    have := inv_nonneg.mpr (omega_pos_of_nonneg hr).le; positivity
  exact ⟨fun h ↦ sub_lt_zero.mp (neg_of_mul_neg_left (hfac ▸ sub_lt_zero.mpr h) hp.le),
    fun h ↦ sub_lt_zero.mp (hfac ▸ mul_neg_of_neg_of_pos (sub_lt_zero.mpr h) hp)⟩

private def hasPSum (𝕜 : Type*) [NormedCommRing 𝕜] (P : PowerSeries ℤ)
    (x a : 𝕜) : Prop :=
  HasSum (fun n : ℕ ↦ ((PowerSeries.coeff n P : ℤ) : 𝕜) * x ^ n) a ∧
    Summable (fun n : ℕ ↦ ‖((PowerSeries.coeff n P : ℤ) : 𝕜) * x ^ n‖)

private lemma hasPSum_mul {𝕜 : Type*} [NormedCommRing 𝕜] [CompleteSpace 𝕜] {P Q : PowerSeries ℤ}
    {x a b : 𝕜} (hP : hasPSum 𝕜 P x a) (hQ : hasPSum 𝕜 Q x b) : hasPSum 𝕜 (P * Q) x (a * b) := by
  have hanti (n : ℕ) : (∑ kl ∈ Finset.antidiagonal n, (((PowerSeries.coeff kl.1 P : ℤ) : 𝕜) *
        x ^ kl.1) * (((PowerSeries.coeff kl.2 Q : ℤ) : 𝕜) * x ^ kl.2)) =
      ((PowerSeries.coeff n (P * Q) : ℤ) : 𝕜) * x ^ n := by
    rw [PowerSeries.coeff_mul, Int.cast_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun kl hkl ↦ by
      push_cast; rw [← Finset.mem_antidiagonal.mp hkl, pow_add]; ring
  have hnorm := (summable_norm_sum_mul_antidiagonal_of_summable_norm hP.2 hQ.2).congr fun n ↦
    congrArg norm (hanti n)
  have htsum := tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hP.2 hQ.2
  rw [hP.1.tsum_eq, hQ.1.tsum_eq, tsum_congr hanti] at htsum
  exact ⟨htsum ▸ (Summable.of_norm hnorm).hasSum, hnorm⟩

private lemma hasPSum_fin {𝕜 : Type*} [NormedCommRing 𝕜] (P : PowerSeries ℤ)
    (x a : 𝕜) (N : ℕ) (hN : ∀ n, N ≤ n → PowerSeries.coeff n P = 0)
    (ha : (∑ n ∈ Finset.range N, ((PowerSeries.coeff n P : ℤ) : 𝕜) * x ^ n) = a) :
    hasPSum 𝕜 P x a :=
  have hz (n : ℕ) : ((PowerSeries.coeff (n + N) P : ℤ) : 𝕜) * x ^ (n + N) = 0 := by
    rw [hN (n + N) (Nat.le_add_left N n), Int.cast_zero, zero_mul]
  ha ▸ ⟨(hasSum_nat_add_iff' N).mp (by simp_rw [hz, sub_self]; exact hasSum_zero),
    (summable_nat_add_iff N).mp (by simp_rw [hz, norm_zero]; exact summable_zero)⟩

private lemma hasPSum_pow {𝕜 : Type*} [NormedCommRing 𝕜] [CompleteSpace 𝕜] {P : PowerSeries ℤ}
    {x a : 𝕜} (hP : hasPSum 𝕜 P x a) : ∀ k : ℕ, hasPSum 𝕜 (P ^ k) x (a ^ k)
  | 0 => by simpa [pow_zero] using hasPSum_fin 1 x (1 : 𝕜) 1 (fun n hn ↦ by
      rw [PowerSeries.coeff_one]; split_ifs <;> omega) (by simp)
  | k + 1 => by rw [pow_succ, pow_succ]; exact hasPSum_mul (hasPSum_pow hP k) hP

private lemma hasPSum_one_add_C_mul_X {𝕜 : Type*} [NormedCommRing 𝕜] (r : ℕ) (x : 𝕜) :
    hasPSum 𝕜 (1 + PowerSeries.C (r : ℤ) * PowerSeries.X) x (1 + (r : 𝕜) * x) :=
  hasPSum_fin _ x _ 2 (fun n hn ↦ by
    rw [map_add, PowerSeries.coeff_one, PowerSeries.coeff_C_mul, PowerSeries.coeff_X]
    split_ifs <;> omega) (by simp [Finset.sum_range_succ])

private lemma coeff_extSeries_nonneg (r n : ℕ) : 0 ≤ PowerSeries.coeff n (extSeries r) := by
  rw [coeff_extSeries]; split_ifs
  exacts [zero_le_one, Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> positivity]

private lemma coeff_extSeries_rec (r k : ℕ) :
    PowerSeries.coeff (k + 3) (extSeries r) =
      PowerSeries.coeff (k + 1) (extSeries r) + (r : ℤ) * PowerSeries.coeff k (extSeries r) := by
  have h := congrArg (PowerSeries.coeff (k + 3)) (frozenDenom_mul_extSeries r)
  rw [PowerSeries.coeff_mul, map_sub, PowerSeries.coeff_one, PowerSeries.coeff_X_pow,
    ite_eq_right_iff.mpr (by omega), ite_eq_right_iff.mpr (by omega), sub_self,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun a b ↦ PowerSeries.coeff a (frozenDenom r) * PowerSeries.coeff b (extSeries r)),
    show (k + 3).succ = 4 + k by omega, Finset.sum_range_add, Finset.sum_eq_zero
      (s := Finset.range k) (fun x _ ↦ by rw [coeff_frozenDenom]; split_ifs <;> omega),
    add_zero] at h
  simp only [Finset.sum_range_succ, coeff_frozenDenom, Nat.sub_zero,
    show k + 3 - 2 = k + 1 by omega, show k + 3 - 3 = k by omega] at h; norm_num at h; linarith

private lemma summable_real_extSeries (r : ℕ) {s₀ : ℝ} (hs₀ : 0 ≤ s₀)
    (hf : s₀ ^ 2 * (1 + (r : ℝ) * s₀) < 1) :
    Summable (fun n : ℕ ↦ ((PowerSeries.coeff n (extSeries r) : ℤ) : ℝ) * s₀ ^ n) := by
  let f : ℕ → ℝ := fun n ↦ ((PowerSeries.coeff n (extSeries r) : ℤ) : ℝ) * s₀ ^ n
  let S : ℕ → ℝ := fun M ↦ ∑ n ∈ Finset.range M, f n
  have hf_nn (n) : 0 ≤ f n :=
    mul_nonneg (by exact_mod_cast coeff_extSeries_nonneg r n) (pow_nonneg hs₀ n)
  refine summable_of_sum_range_le hf_nn (c := (1 - s₀ ^ 2 * (1 + (r : ℝ) * s₀))⁻¹) fun N ↦ ?_
  have hsub {a b : ℕ} (hab : a ≤ b) : S a ≤ S b :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hab) fun _ _ _ ↦ hf_nn _
  have hsplit : S (N + 3) = 1 + s₀ ^ 2 * ∑ k ∈ Finset.range N, f (k + 1) +
      (r : ℝ) * s₀ ^ 3 * ∑ k ∈ Finset.range N, f k := by
    rw [show S (N + 3) = ∑ n ∈ Finset.range (3 + N), f n by simp [S, add_comm],
      Finset.sum_range_add, show ∑ i ∈ Finset.range 3, f i = 1 by
        simp [Finset.sum_range_succ, f, coeff_extSeries]]
    simp_rw [show ∀ k, f (3 + k) = s₀ ^ 2 * f (k + 1) + (r : ℝ) * s₀ ^ 3 * f k from fun k ↦ by
      dsimp [f]; rw [add_comm 3 k, coeff_extSeries_rec]; push_cast
      simp_rw [pow_add, pow_one]; ring, Finset.sum_add_distrib, ← Finset.mul_sum]; ring
  have hle1 : ∑ k ∈ Finset.range N, f (k + 1) ≤ S (N + 3) :=
    le_trans (by dsimp [S]; rw [Finset.sum_range_succ']; linarith [hf_nn 0])
      (hsub (by omega : N + 1 ≤ N + 3))
  exact (hsub (by omega : N ≤ N + 3)).trans (((le_inv_mul_iff₀ (sub_pos.mpr hf)).mpr (by
    nlinarith [hsub (by omega : N ≤ N + 3), sq_nonneg s₀,
      mul_nonneg (Nat.cast_nonneg r) (pow_nonneg hs₀ 3)])).trans_eq (mul_one _))

private lemma hasPSum_extSeries_of_summable {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]
    (r : ℕ) {s : 𝕜}
    (hnorm : Summable (fun n : ℕ ↦ ‖((PowerSeries.coeff n (extSeries r) : ℤ) : 𝕜) * s ^ n‖))
    (hden : (1 - s ^ 2 * (1 + (r : 𝕜) * s)) ≠ 0) :
    hasPSum 𝕜 (extSeries r) s ((1 - s ^ 2) / (1 - s ^ 2 * (1 + (r : 𝕜) * s))) := by
  have ha : hasPSum 𝕜 (extSeries r) s _ := ⟨(Summable.of_norm hnorm).hasSum, hnorm⟩
  have hprod := hasPSum_mul (hasPSum_fin (frozenDenom r) s (1 - s ^ 2 * (1 + (r : 𝕜) * s)) 4
    (fun n hn ↦ by rw [coeff_frozenDenom]; split_ifs <;> omega)
    (by simp [Finset.sum_range_succ, coeff_frozenDenom]; ring)) ha
  rw [frozenDenom_mul_extSeries] at hprod
  exact (eq_div_of_mul_eq hden ((mul_comm _ _).trans (hprod.1.unique (hasPSum_fin
    (1 - PowerSeries.X ^ 2) s (1 - s ^ 2) 3 (fun n hn ↦ by
      rw [map_sub, PowerSeries.coeff_one, PowerSeries.coeff_X_pow]; split_ifs <;> omega)
    (by simp [Finset.sum_range_succ, sub_eq_add_neg])).1))) ▸ ha

private lemma hasPSum_complex_extSeries (r : ℕ) {s : ℂ}
    (hf : ‖s‖ ^ 2 * (1 + (r : ℝ) * ‖s‖) < 1) :
    hasPSum ℂ (extSeries r) s (extRat (r : ℂ) s) := by
  have hnorm : Summable (fun n : ℕ ↦ ‖((PowerSeries.coeff n (extSeries r) : ℤ) : ℂ) * s ^ n‖) :=
    (summable_real_extSeries r (norm_nonneg s) hf).congr fun n ↦ by
      rw [norm_mul, norm_pow, Complex.norm_intCast,
        abs_of_nonneg (by exact_mod_cast coeff_extSeries_nonneg r n)]
  have hden : 1 - s ^ 2 * (1 + (r : ℂ) * s) ≠ 0 := fun h0 ↦ by
    have h1 : (1 : ℝ) = ‖s‖ ^ 2 * ‖1 + (r : ℂ) * s‖ := by
      rw [← norm_pow, ← norm_mul, ← sub_eq_zero.mp h0, norm_one]
    have h2 : ‖1 + (r : ℂ) * s‖ ≤ 1 + (r : ℝ) * ‖s‖ := (norm_add_le _ _).trans_eq (by simp)
    nlinarith [sq_nonneg ‖s‖]
  simpa [extRat_def, frozenDenomC_def] using hasPSum_extSeries_of_summable r hnorm hden

private noncomputable def lamplighterSphereEquiv (F : Type*) [Group F] [Fintype F]
    [DecidableEq (Lamplighter F)] :
    Lamplighter F ≃ Σ p : ℤ × ℕ, ↥(sphereFiberFinset (stdGenFinset F) cursorHom p.1 p.2) where
  toFun x := ⟨(cursor x, Group.wordLength (stdGenFinset F : Set (Lamplighter F)) x),
    ⟨x, mem_sphereFiberFinset_iff.mpr
      ⟨(closure_stdGenFinset_eq_top (F := F)).symm ▸ Subgroup.mem_top x, rfl,
        by rw [toAdd_cursorHom]⟩⟩⟩
  invFun p := p.2.1; left_inv _ := rfl
  right_inv := fun ⟨⟨_, _⟩, ⟨_, hx⟩⟩ ↦ by
    rw [mem_sphereFiberFinset_iff, toAdd_cursorHom] at hx
    rcases hx with ⟨_, hlen, hcur⟩; subst hlen hcur; rfl

private lemma hasSum_int_geom {𝕜 : Type*} [NormedField 𝕜] (pref M y : 𝕜)
    (hm1 : ‖M * y‖ < 1) (hm2 : ‖M * y⁻¹‖ < 1) :
    HasSum (fun j : ℤ ↦ pref * M ^ j.natAbs * y ^ j)
      (pref * ((1 - M * y)⁻¹ + (1 - M * y⁻¹)⁻¹ - 1)) := by
  let e : ℕ ⊕ ℕ ≃ ℤ :=
    ⟨fun | Sum.inl k => k | Sum.inr k => -((k + 1 : ℕ) : ℤ),
     fun j ↦ if 0 ≤ j then Sum.inl j.toNat else Sum.inr (-j - 1).toNat,
     fun | Sum.inl _ => by simp | Sum.inr _ => by simp; omega,
     fun j ↦ by by_cases hj : 0 ≤ j <;> simp [hj]; omega⟩
  have hq1 : 1 - M * y⁻¹ ≠ 0 := fun h ↦ by
    linarith [show ‖M * y⁻¹‖ = 1 by rw [← sub_eq_zero.mp h, norm_one]]
  refine (Equiv.hasSum_iff e).mp ?_
  rw [show pref * ((1 - M * y)⁻¹ + (1 - M * y⁻¹)⁻¹ - 1) =
      pref * (1 - M * y)⁻¹ + pref * (M * y⁻¹ * (1 - M * y⁻¹)⁻¹) by
    generalize M * y⁻¹ = q at hq1 ⊢; field_simp [hq1]; ring]
  exact HasSum.sum (((hasSum_geometric_of_norm_lt_one hm1).mul_left pref).congr_fun fun k ↦ by
      change pref * M ^ (k : ℤ).natAbs * y ^ (k : ℤ) = pref * (M * y) ^ k
      rw [Int.natAbs_natCast, zpow_natCast, mul_pow, mul_assoc])
    ((((hasSum_geometric_of_norm_lt_one hm2).mul_left (M * y⁻¹)).mul_left pref).congr_fun
      fun k ↦ by
      change pref * M ^ (-((k + 1 : ℕ) : ℤ)).natAbs * y ^ (-((k + 1 : ℕ) : ℤ)) =
        pref * (M * y⁻¹ * (M * y⁻¹) ^ k)
      rw [Int.natAbs_neg, Int.natAbs_natCast, zpow_neg, zpow_natCast, ← inv_pow,
        ← pow_succ', mul_pow]; ring)

private lemma hasSum_sphereFiber {𝕜 : Type*} [NormedField 𝕜] (F : Type*) [Group F] [Fintype F]
    [DecidableEq (Lamplighter F)] (s y : 𝕜) (p : ℤ × ℕ) :
    HasSum (fun x : ↥(sphereFiberFinset (stdGenFinset F) cursorHom p.1 p.2) ↦
        s ^ Group.wordLength (stdGenFinset F : Set (Lamplighter F)) x.1 * y ^ cursor x.1)
      ((sphereFiberCount (stdGenFinset F) cursorHom p.1 p.2 : 𝕜) * s ^ p.2 * y ^ p.1) :=
  (show (∑ x : ↥(sphereFiberFinset (stdGenFinset F) cursorHom p.1 p.2),
        s ^ Group.wordLength (stdGenFinset F : Set (Lamplighter F)) x.1 * y ^ cursor x.1) =
      (sphereFiberCount (stdGenFinset F) cursorHom p.1 p.2 : 𝕜) * s ^ p.2 * y ^ p.1 by
    rw [Finset.sum_congr rfl fun x _ ↦ show s ^ Group.wordLength
          (stdGenFinset F : Set (Lamplighter F)) x.1 * y ^ cursor x.1 = s ^ p.2 * y ^ p.1 by
        have hx := mem_sphereFiberFinset_iff.mp x.2; rw [toAdd_cursorHom] at hx
        rw [hx.2.1, hx.2.2],
      Finset.sum_const, Finset.card_univ, Fintype.card_coe, card_sphereFiberFinset,
      nsmul_eq_mul]; ring) ▸ hasSum_fintype _

private lemma hasSum_fiberRow {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜] (F : Type*) [Group F]
    [Fintype F] {s y extVal : 𝕜} (hext : hasPSum 𝕜 (extSeries (Fintype.card F - 1)) s extVal)
    (j : ℤ) :
    HasSum (fun n : ℕ ↦ (sphereFiberCount (stdGenFinset F) cursorHom j n : 𝕜) * s ^ n * y ^ j)
      (extVal ^ 2 * (1 + ((Fintype.card F - 1 : ℕ) : 𝕜) * s) *
        (s * (1 + ((Fintype.card F - 1 : ℕ) : 𝕜) * s)) ^ j.natAbs * y ^ j) := by
  let r : ℕ := Fintype.card F - 1
  have hP := hasPSum_mul (hasPSum_mul (hasPSum_pow hext 2) (hasPSum_one_add_C_mul_X r s))
    (hasPSum_pow (hasPSum_mul (hasPSum_fin PowerSeries.X s s 2 (fun n hn ↦ by
      rw [PowerSeries.coeff_X]; split_ifs <;> omega) (by simp [Finset.sum_range_succ]))
      (hasPSum_one_add_C_mul_X r s)) j.natAbs)
  rw [show (fun n : ℕ ↦ (sphereFiberCount (stdGenFinset F) cursorHom j n : 𝕜) * s ^ n * y ^ j) =
      fun n ↦ (((PowerSeries.coeff n (extSeries r ^ 2 * (1 + PowerSeries.C (r : ℤ) *
        PowerSeries.X) * (PowerSeries.X * (1 + PowerSeries.C (r : ℤ) *
        PowerSeries.X)) ^ j.natAbs) : ℤ) : 𝕜) * s ^ n) * y ^ j from funext fun n ↦ by
    rw [← Int.cast_natCast (sphereFiberCount _ _ _ _), coe_sphereFiberCount_eq_coeff]]
  dsimp only [r] at hP ⊢; simpa only [mul_assoc] using hP.1.mul_right (y ^ j)

/-- **Absolute convergence of the bivariate growth series** over `L_F`
to `bivariateRat (Fintype.card F - 1) s y`. -/
theorem hasSum_bivariateRat {F : Type*} [Group F] [Fintype F] {s y : ℂ} (hy : y ≠ 0)
    (hf : ‖s‖ ^ 2 * (1 + ((Fintype.card F - 1 : ℕ) : ℝ) * ‖s‖) < 1)
    (hm : ‖s‖ * (1 + ((Fintype.card F - 1 : ℕ) : ℝ) * ‖s‖) * max ‖y‖ ‖y‖⁻¹ < 1) :
    HasSum (fun x : Lamplighter F ↦
        s ^ Group.wordLength (stdGenFinset F : Set (Lamplighter F)) x * y ^ cursor x)
      (bivariateRat ((Fintype.card F - 1 : ℕ) : ℂ) s y) := by
  classical
  let r : ℕ := Fintype.card F - 1
  let φ : ℤ × ℕ → ℝ := fun p ↦
    (sphereFiberCount (stdGenFinset F) cursorHom p.1 p.2 : ℝ) * ‖s‖ ^ p.2 * ‖y‖ ^ p.1
  have hrow := fun j ↦ hasSum_fiberRow (𝕜 := ℝ) F (y := ‖y‖)
    (hasPSum_extSeries_of_summable r ((summable_real_extSeries r (norm_nonneg s) hf).congr fun n ↦
      (Real.norm_of_nonneg (mul_nonneg (by exact_mod_cast coeff_extSeries_nonneg r n)
        (pow_nonneg (norm_nonneg s) n))).symm) (sub_ne_zero.mpr hf.ne')) j
  have hm_b {w : ℝ} (hw : 0 ≤ w) (hwm : w ≤ max ‖y‖ ‖y‖⁻¹) :
      ‖‖s‖ * (1 + (r : ℝ) * ‖s‖) * w‖ < 1 := (Real.norm_of_nonneg (by positivity)).trans_lt
    ((mul_le_mul_of_nonneg_left hwm (by positivity)).trans_lt hm)
  have hsum := Summable.of_norm (show Summable (fun x : Lamplighter F ↦
      ‖s ^ Group.wordLength (stdGenFinset F : Set (Lamplighter F)) x * y ^ cursor x‖) by
    rw [← Equiv.summable_iff (lamplighterSphereEquiv F).symm]; dsimp only [Function.comp_def]
    refine (summable_sigma_of_nonneg (fun _ ↦ norm_nonneg _)).mpr ⟨fun _ ↦ Summable.of_finite, ?_⟩
    rw [show (fun p : ℤ × ℕ ↦ ∑' x : ↥(sphereFiberFinset (stdGenFinset F) cursorHom p.1 p.2),
        ‖s ^ Group.wordLength (stdGenFinset F : Set (Lamplighter F))
          ((lamplighterSphereEquiv F).symm ⟨p, x⟩) *
          y ^ cursor ((lamplighterSphereEquiv F).symm ⟨p, x⟩)‖) = φ from funext fun p ↦
      ((hasSum_sphereFiber (𝕜 := ℝ) F ‖s‖ ‖y‖ p).congr_fun fun x ↦ by
        rw [norm_mul, norm_pow, norm_zpow]; rfl).tsum_eq]
    refine (Equiv.summable_iff (Equiv.sigmaEquivProd ℤ ℕ)).mp ((summable_sigma_of_nonneg
      (fun p ↦ by change 0 ≤ φ (p.1, p.2); dsimp [φ]; positivity)).mpr
      ⟨fun j ↦ (hrow j).summable, ?_⟩)
    exact (hasSum_int_geom _ _ _ (hm_b (norm_nonneg y) (le_max_left _ _))
      (hm_b (inv_nonneg.mpr (norm_nonneg y)) (le_max_right _ _))).summable.congr fun j ↦
      (hrow j).tsum_eq.symm)
  have hg_hasSum := (((Equiv.hasSum_iff (lamplighterSphereEquiv F).symm).mpr
    hsum.hasSum).congr_fun fun _ ↦ rfl).sigma (hasSum_sphereFiber F s y)
  have hM : ‖movingArgC (r : ℂ) s‖ ≤ ‖s‖ * (1 + (r : ℝ) * ‖s‖) :=
    (movingArgC_def (r : ℂ) s ▸ norm_mul _ _).trans_le
      (mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans_eq (by simp)) (norm_nonneg s))
  have hMb {w : ℂ} (hw : ‖w‖ ≤ max ‖y‖ ‖y‖⁻¹) : ‖movingArgC (r : ℂ) s * w‖ < 1 :=
    (norm_mul _ _).trans_lt ((mul_le_mul hM hw (norm_nonneg w) (by positivity)).trans_lt hm)
  have hM1 := hMb (le_max_left _ _); have hM2 := hMb (by rw [norm_inv]; exact le_max_right _ _)
  have h1ne {w : ℂ} (hw : ‖movingArgC (r : ℂ) s * w‖ < 1) : 1 - movingArgC (r : ℂ) s * w ≠ 0 :=
    fun h ↦ by linarith [show ‖movingArgC (r : ℂ) s * w‖ = 1 by rw [← sub_eq_zero.mp h, norm_one]]
  have hZ_hasSum : HasSum (fun j : ℤ ↦ extRat (r : ℂ) s ^ 2 * (1 + (r : ℂ) * s) *
      movingArgC (r : ℂ) s ^ j.natAbs * y ^ j) (bivariateRat (r : ℂ) s y) := by
    rw [bivariateRat_eq_sum_geom hy (h1ne hM1) (h1ne hM2)]; exact hasSum_int_geom _ _ y hM1 hM2
  exact ((((Equiv.hasSum_iff (Equiv.sigmaEquivProd ℤ ℕ)).mpr hg_hasSum).sigma fun j ↦ by
    rw [movingArgC_def]; exact hasSum_fiberRow (𝕜 := ℂ) F (hasPSum_complex_extSeries r hf) j
    ).unique hZ_hasSum) ▸ hsum.hasSum

/-- **Absolute convergence of the spherical bivariate growth series** over
`L_F` to `bivariateRat (Fintype.card F - 1) s y`. -/
theorem hasSum_spherical_bivariateRat {F : Type*} [Group F] [Fintype F]
    [DecidableEq (Lamplighter F)] {s y : ℂ} (hy : y ≠ 0)
    (hf : ‖s‖ ^ 2 * (1 + ((Fintype.card F - 1 : ℕ) : ℝ) * ‖s‖) < 1)
    (hm : ‖s‖ * (1 + ((Fintype.card F - 1 : ℕ) : ℝ) * ‖s‖) * max ‖y‖ ‖y‖⁻¹ < 1) :
    HasSum (fun n : ℕ ↦ ∑ x ∈ Group.wordSphereFinset (stdGenFinset F) n, s ^ n * y ^ cursor x)
      (bivariateRat ((Fintype.card F - 1 : ℕ) : ℂ) s y) := by
  let l : Lamplighter F → ℕ := Group.wordLength (stdGenFinset F : Set (Lamplighter F))
  refine ((hasSum_bivariateRat (F := F) hy hf hm).tsum_fiberwise l).congr_fun fun n ↦ ?_
  let e : ↥(l ⁻¹' {n}) ≃ ↥(Group.wordSphereFinset (stdGenFinset F) n) :=
    ⟨fun ⟨x, hx⟩ ↦ ⟨x, Group.mem_wordSphereFinset_iff.mpr
        ⟨(closure_stdGenFinset_eq_top (F := F)).symm ▸ Subgroup.mem_top x, hx⟩⟩,
     fun ⟨x, hx⟩ ↦ ⟨x, (Group.mem_wordSphereFinset_iff.mp hx).2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
  rw [← Equiv.tsum_eq e.symm, tsum_fintype, Finset.univ_eq_attach, ← Finset.sum_attach
    (Group.wordSphereFinset (stdGenFinset F) n) fun x ↦ s ^ n * y ^ cursor x]
  exact Finset.sum_congr rfl fun x _ ↦ show s ^ n * y ^ cursor x.1 = s ^ l x.1 * y ^ cursor x.1 by
    dsimp [l]; rw [(Group.mem_wordSphereFinset_iff.mp x.2).2]

end ComplexSeries

/-! ### 2. Meromorphic Continuation, Case-1 Removable Singularities, and Polar Locus -/

section MeromorphicAndRoots

private lemma div_cancel_at (x : ℂ) {a b c d : ℂ} (ha : a = x * c) (hb : b = x * d)
    (hz : x = 0 → c / d = 0) : a / b = c / d := by
  by_cases hx : x = 0 <;> [simp [ha, hb, hx, hz hx]; rw [ha, hb, mul_div_mul_left _ _ hx]]

/-- `extRat r` is meromorphic on all of `ℂ`. -/
theorem meromorphicOn_extRat (r : ℂ) : MeromorphicOn (fun s ↦ extRat r s) Set.univ := fun s _ ↦ by
  simp only [extRat_def, frozenDenomC_def]
  exact (by fun_prop : AnalyticAt ℂ (fun z : ℂ ↦ 1 - z ^ 2) s).meromorphicAt.div
    (by fun_prop : AnalyticAt ℂ (fun z : ℂ ↦ 1 - z ^ 2 * (1 + r * z)) s).meromorphicAt

private lemma meromorphic_num_den {r : ℂ} (s : ℂ) :
    AnalyticAt ℂ (fun z ↦ (1 - z ^ 2) ^ 2 * (1 + r * z) * (1 - movingArgC r z ^ 2)) s := by
  simp only [movingArgC_def]; fun_prop

private lemma bivariateRat_eq_num_div_den (r s y : ℂ) :
    bivariateRat r s y = ((1 - s ^ 2) ^ 2 * (1 + r * s) * (1 - movingArgC r s ^ 2)) /
      (frozenDenomC r s ^ 2 * (1 - movingArgC r s * y) * (1 - movingArgC r s * y⁻¹)) := by
  rw [bivariateRat_def, extRat_def, div_pow, div_mul_eq_mul_div, div_mul_eq_mul_div, div_div]
  congr 1; ring

private lemma bivariateRat_den_analytic (r y s : ℂ) :
    AnalyticAt ℂ (fun z ↦ frozenDenomC r z ^ 2 *
      (1 - movingArgC r z * y) * (1 - movingArgC r z * y⁻¹)) s := by
  simp only [frozenDenomC_def, movingArgC_def]; fun_prop

/-- `bivariateRat r · y` is meromorphic on all of `ℂ`. -/
theorem meromorphicOn_bivariateRat (r y : ℂ) :
    MeromorphicOn (fun s ↦ bivariateRat r s y) Set.univ := fun s _ ↦ by
  simp_rw [bivariateRat_eq_num_div_den]
  exact (meromorphic_num_den s).meromorphicAt.div (bivariateRat_den_analytic r y s).meromorphicAt

private lemma bivariateRat_inv (r s y : ℂ) : bivariateRat r s y⁻¹ = bivariateRat r s y := by
  simp only [bivariateRat_def, inv_inv]; ring

private lemma analyticAt_bivariateRat_of_ne_zero {r : ℝ} {s₀ y : ℂ}
    (hfr : frozenDenomC (r : ℂ) s₀ ≠ 0) (h1 : 1 - movingArgC (r : ℂ) s₀ * y ≠ 0)
    (h2 : 1 - movingArgC (r : ℂ) s₀ * y⁻¹ ≠ 0) :
    AnalyticAt ℂ (fun s ↦ bivariateRat (r : ℂ) s y) s₀ := by
  simp_rw [bivariateRat_eq_num_div_den]
  exact (meromorphic_num_den s₀).div (bivariateRat_den_analytic _ y s₀)
    (mul_ne_zero (mul_ne_zero (pow_ne_zero 2 hfr) h1) h2)

private lemma analyticAt_bivariateRat_pm_one {r : ℝ} (hr : 0 < r) {σ y : ℂ}
    (hσ : σ = 1 ∨ σ = -1) (h2r : 1 + 2 * σ * (r : ℂ) ≠ 0)
    (h1 : 1 - movingArgC (r : ℂ) σ * y = 0) (h2 : 1 - movingArgC (r : ℂ) σ * y⁻¹ ≠ 0) :
    AnalyticAt ℂ (fun s ↦ bivariateRat (r : ℂ) s y) σ := by
  have hfr : frozenDenomC (r : ℂ) σ ≠ 0 := by
    rw [frozenDenomC_def]; rcases hσ with rfl | rfl <;> ring_nf <;> simp [hr.ne']
  have h1ry : 1 + σ * (r : ℂ) * y * σ ≠ 0 := fun hz ↦ h2r <| by
    rw [movingArgC_def] at h1; rcases hσ with rfl | rfl <;>
      [linear_combination (1 + (r : ℂ)) * hz + (r : ℂ) * h1;
       linear_combination (1 - (r : ℂ)) * hz - (r : ℂ) * h1]
  rw [show (fun s ↦ bivariateRat (r : ℂ) s y) = fun s ↦
      ((1 - σ * s) * (1 + σ * s) ^ 2 * (1 + (r : ℂ) * s) * (1 - movingArgC (r : ℂ) s ^ 2)) /
        (frozenDenomC (r : ℂ) s ^ 2 * (1 + σ * (r : ℂ) * y * s) *
          (1 - movingArgC (r : ℂ) s * y⁻¹)) from funext fun s ↦ by
    rw [bivariateRat_eq_num_div_den, show 1 - s ^ 2 = (1 - σ * s) * (1 + σ * s) by
        rcases hσ with rfl | rfl <;> ring,
      show 1 - movingArgC (r : ℂ) s * y = (1 - σ * s) * (1 + σ * (r : ℂ) * y * s) by
        rw [movingArgC_def] at h1 ⊢
        rcases hσ with rfl | rfl <;> [linear_combination s * h1; linear_combination -s * h1]]
    exact div_cancel_at (1 - σ * s) (by ring) (by ring) fun hz ↦ by simp [hz]]
  exact AnalyticAt.div (by simp only [movingArgC_def]; fun_prop)
    (by simp only [frozenDenomC_def, movingArgC_def]; fun_prop)
    (mul_ne_zero (mul_ne_zero (pow_ne_zero 2 hfr) h1ry) h2)

private lemma real_sq_eq_one_of_mul {a : ℝ} {w : ℂ} (hw : w ≠ 0)
    (h1 : 1 - (a : ℂ) * w = 0) (h2 : 1 - (a : ℂ) * w⁻¹ = 0) : a ^ 2 = 1 :=
  Complex.ofReal_injective <| by
    push_cast; calc (a : ℂ) ^ 2 = ((a : ℂ) * w) * ((a : ℂ) * w⁻¹) := by field_simp [hw]
      _ = 1 := by rw [(sub_eq_zero.mp h1).symm, (sub_eq_zero.mp h2).symm, one_mul]

/-- **Case-1 source erratum at `s = 1`**: for all `r > 0` and `y ≠ 0`, `bivariateRat r · y` is
analytic at `s = 1`, even when `y = (1 + r)⁻¹` or `y = 1 + r` causes one denominator factor to
vanish (`(1 - s^2)^2` cancels the simple zero). -/
theorem analyticAt_bivariateRat_one {r : ℝ} (hr : 0 < r) {y : ℂ} (hy : y ≠ 0) :
    AnalyticAt ℂ (fun s ↦ bivariateRat (r : ℂ) s y) 1 := by
  have hM1 : movingArgC (r : ℂ) 1 = 1 + (r : ℂ) := by rw [movingArgC_def]; ring
  have h2r : 1 + 2 * (1 : ℂ) * (r : ℂ) ≠ 0 := by
    exact_mod_cast (by linarith : (0 : ℝ) < 1 + 2 * 1 * r).ne'
  by_cases h1 : 1 - (1 + (r : ℂ)) * y = 0
  · refine analyticAt_bivariateRat_pm_one hr (Or.inl rfl) h2r (by rwa [hM1]) fun h2 ↦ ?_
    nlinarith [real_sq_eq_one_of_mul (a := 1 + r) hy (by push_cast; exact h1)
      (by push_cast; rwa [← hM1])]
  · by_cases h2 : 1 - (1 + (r : ℂ)) * y⁻¹ = 0
    · rw [show (fun s ↦ bivariateRat (r : ℂ) s y) = fun s ↦ bivariateRat (r : ℂ) s y⁻¹ from
        funext fun s ↦ (bivariateRat_inv _ s y).symm]
      exact analyticAt_bivariateRat_pm_one hr (Or.inl rfl) h2r (by rwa [hM1])
        (by rwa [hM1, inv_inv])
    · exact analyticAt_bivariateRat_of_ne_zero
        (by rw [frozenDenomC_def]; ring_nf; simp [hr.ne']) (by rwa [hM1]) (by rwa [hM1])

/-- **Case-1 source erratum at `s = -1`**: for `r > 0` and `y ≠ 0` away from the double
cancellation `r = 1 / 2, y ∈ {-2, -1/2}`, `bivariateRat r · y` is analytic at `s = -1`
(including at `r = 2, y = 1` where both denominator factors vanish and `1 - M(s)^2` provides the
extra `(1 + s)` factor). -/
theorem analyticAt_bivariateRat_neg_one {r : ℝ} (hr : 0 < r) {y : ℂ} (hy : y ≠ 0)
    (hne : r ≠ 1 / 2 ∨ (y ≠ -2 ∧ y ≠ -(1 / 2 : ℂ))) :
    AnalyticAt ℂ (fun s ↦ bivariateRat (r : ℂ) s y) (-1) := by
  have hM : movingArgC (r : ℂ) (-1) = (r : ℂ) - 1 := by rw [movingArgC_def]; ring
  have h2r_of {w : ℂ} (hw : 1 - ((r : ℂ) - 1) * w = 0)
      (hwn : r ≠ 1 / 2 ∨ (w ≠ -2 ∧ w ≠ -(1 / 2 : ℂ))) : 1 + 2 * (-1 : ℂ) * r ≠ 0 := fun h2z ↦ by
    have hr12 : r = 1 / 2 := Complex.ofReal_injective (by push_cast; linear_combination -h2z / 2)
    rw [show (r : ℂ) - 1 = -(1 / 2 : ℂ) by rw [hr12]; push_cast; norm_num] at hw
    rcases hwn with h | ⟨h, _⟩ <;> [exact h hr12; exact h (by linear_combination 2 * hw)]
  by_cases h1 : 1 - ((r : ℂ) - 1) * y = 0 <;> by_cases h2 : 1 - ((r : ℂ) - 1) * y⁻¹ = 0
  · have hsq := real_sq_eq_one_of_mul (a := r - 1) hy
      (by push_cast; exact h1) (by push_cast; exact h2)
    have hrC2 : (r : ℂ) = 2 := by rw [show r = 2 by nlinarith]; norm_num
    have hy1 : y = 1 := by rw [hrC2] at h1; linear_combination -h1
    rw [show (fun s ↦ bivariateRat (r : ℂ) s y) = fun s ↦
        ((1 - s) ^ 2 * (1 + s) * (1 + 2 * s) * (1 - 2 * s) * (1 + movingArgC 2 s)) /
          (frozenDenomC 2 s ^ 2 * (1 - 2 * s) ^ 2) from funext fun s ↦ by
      rw [hrC2, hy1, bivariateRat_eq_num_div_den, inv_one, mul_one,
        show 1 - movingArgC 2 s ^ 2 = (1 + s) * (1 - 2 * s) * (1 + movingArgC 2 s) by
          rw [movingArgC_def]; ring,
        show 1 - movingArgC 2 s = (1 + s) * (1 - 2 * s) by rw [movingArgC_def]; ring]
      exact div_cancel_at ((1 + s) ^ 2) (by ring) (by ring) fun h ↦ by
        rw [show s = -1 by linear_combination sq_eq_zero_iff.mp h]; simp]
    simp only [frozenDenomC_def, movingArgC_def]
    exact AnalyticAt.div (by fun_prop) (by fun_prop) (by norm_num)
  · exact analyticAt_bivariateRat_pm_one hr (Or.inr rfl)
      (h2r_of h1 hne) (by rwa [hM]) (by rwa [hM])
  · rw [show (fun s ↦ bivariateRat (r : ℂ) s y) = fun s ↦ bivariateRat (r : ℂ) s y⁻¹ from
      funext fun s ↦ (bivariateRat_inv _ s y).symm]
    exact analyticAt_bivariateRat_pm_one hr (Or.inr rfl) (h2r_of h2 (hne.imp id fun ⟨ha, hb⟩ ↦
      ⟨fun h ↦ hb (by rw [← inv_inv y, h]; norm_num),
       fun h ↦ ha (by rw [← inv_inv y, h]; norm_num)⟩)) (by rwa [hM]) (by rwa [hM, inv_inv])
  · exact analyticAt_bivariateRat_of_ne_zero
      (by rw [frozenDenomC_def]; ring_nf; simp [hr.ne']) (by rwa [hM]) (by rwa [hM])

/-- For every `r > 0` with `r ≠ 1 / 2` (in particular for all positive integers `r`) and `y ≠ 0`,
`bivariateRat r · y` is analytic at `s = -1`. -/
theorem analyticAt_bivariateRat_neg_one_of_ne_half {r : ℝ} (hr : 0 < r) (hr2 : r ≠ 1 / 2)
    {y : ℂ} (hy : y ≠ 0) :
    AnalyticAt ℂ (fun s ↦ bivariateRat (r : ℂ) s y) (-1) :=
  analyticAt_bivariateRat_neg_one hr hy (Or.inl hr2)

/-- **Exceptional removable singularity at `r = 1 / 2`, `s = -1`, `y ∈ {-2, -1/2}`**:
`(1 + s)^2` cancels completely against `1 - M(s) * (-2) = (1 + s)^2`, so `bivariateRat` has
punctured limit `8 ≠ 0 = bivariateRat (1 / 2) (-1) y` and fails to be continuous/analytic at `-1`,
even though `meromorphicOrderAt = 0`. -/
theorem not_analyticAt_bivariateRat_neg_one_half {y : ℂ} (hy : y = -2 ∨ y = -(1 / 2 : ℂ)) :
    Tendsto (fun s ↦ bivariateRat ((1 / 2 : ℝ) : ℂ) s y) (𝓝[≠] (-1)) (𝓝 8) ∧
      bivariateRat ((1 / 2 : ℝ) : ℂ) (-1) y = 0 ∧
      ¬ AnalyticAt ℂ (fun s ↦ bivariateRat ((1 / 2 : ℝ) : ℂ) s y) (-1) := by
  let g : ℂ → ℂ := fun s ↦ ((1 - s) ^ 2 * (1 + s / 2) * (1 - (s * (1 + s / 2)) ^ 2)) /
    ((1 - s ^ 2 * (1 + s / 2)) ^ 2 * (1 + s * (1 + s / 2) / 2))
  have hev : (fun s ↦ bivariateRat ((1 / 2 : ℝ) : ℂ) s y) =ᶠ[𝓝[≠] (-1)] g := by
    filter_upwards [self_mem_nhdsWithin] with s hs
    rw [show bivariateRat ((1 / 2 : ℝ) : ℂ) s y = bivariateRat ((1 / 2 : ℝ) : ℂ) s (-2) by
        rcases hy with rfl | rfl <;>
          [rfl; rw [show -(1 / 2 : ℂ) = (-2 : ℂ)⁻¹ by norm_num, bivariateRat_inv]],
      bivariateRat_eq_num_div_den, show (-2 : ℂ)⁻¹ = -(1 / 2 : ℂ) by norm_num,
      show 1 - movingArgC ((1 / 2 : ℝ) : ℂ) s * (-2) = (1 + s) ^ 2 by
        rw [movingArgC_def]; push_cast; ring]
    simp only [g, frozenDenomC_def, movingArgC_def]; push_cast
    exact div_cancel_at ((1 + s) ^ 2) (by ring) (by ring) fun h ↦
      absurd (show s = -1 by linear_combination sq_eq_zero_iff.mp h) hs
  have ht : Tendsto (fun s ↦ bivariateRat ((1 / 2 : ℝ) : ℂ) s y) (𝓝[≠] (-1)) (𝓝 8) :=
    ((show AnalyticAt ℂ g (-1) from AnalyticAt.div (by fun_prop) (by fun_prop)
      (by norm_num)).continuousAt.continuousWithinAt.tendsto.congr' hev.symm).trans
      (by rw [show g (-1) = 8 by dsimp only [g]; norm_num])
  have hzero : bivariateRat ((1 / 2 : ℝ) : ℂ) (-1) y = 0 := by simp [bivariateRat_def, extRat_def]
  exact ⟨ht, hzero, fun hA ↦ absurd (tendsto_nhds_unique ht
    (hzero ▸ hA.continuousAt.continuousWithinAt.tendsto)) (by norm_num)⟩

/-- At `s = -1`, `bivariateRat r · y` is never singular (`0 ≤ meromorphicOrderAt`) for all
`r > 0` and `y ≠ 0`. -/
theorem meromorphicOrderAt_bivariateRat_nonneg_neg_one {r : ℝ} (hr : 0 < r) {y : ℂ}
    (hy : y ≠ 0) :
    0 ≤ meromorphicOrderAt (fun s ↦ bivariateRat (r : ℂ) s y) (-1) := by
  by_cases hne : r ≠ 1 / 2 ∨ (y ≠ -2 ∧ y ≠ -(1 / 2 : ℂ))
  · exact (analyticAt_bivariateRat_neg_one hr hy hne).meromorphicOrderAt_nonneg
  · push Not at hne; rcases hne with ⟨rfl, hy2⟩
    exact (tendsto_nhds_iff_meromorphicOrderAt_nonneg
      (meromorphicOn_bivariateRat ((1 / 2 : ℝ) : ℂ) y (-1) (Set.mem_univ _))).mp
      ⟨8, (not_analyticAt_bivariateRat_neg_one_half (by tauto)).1⟩

private lemma meromorphicOrderAt_div_lt_zero {P Q : ℂ → ℂ} {s₀ : ℂ}
    (hPA : AnalyticAt ℂ P s₀) (hP0 : P s₀ ≠ 0) (hQA : ∀ z, AnalyticAt ℂ Q z)
    (hQ0 : Q 0 ≠ 0) (hQs : Q s₀ = 0) : meromorphicOrderAt (P / Q) s₀ < 0 := by
  have h0 : meromorphicOrderAt Q 0 ≠ ⊤ := by
    rw [(hQA 0).meromorphicNFAt.meromorphicOrderAt_eq_zero_iff.mpr hQ0]; exact WithTop.coe_ne_top
  obtain ⟨k, hk⟩ := WithTop.ne_top_iff_exists.mp
    (MeromorphicOn.meromorphicOrderAt_ne_top_of_isPreconnected (fun z _ ↦ (hQA z).meromorphicAt)
      isPreconnected_univ (Set.mem_univ 0) (Set.mem_univ s₀) h0)
  have hk_pos : 0 < k := lt_of_le_of_ne
    (by exact_mod_cast (hk ▸ (hQA s₀).meromorphicOrderAt_nonneg : (0 : WithTop ℤ) ≤ k))
    fun h ↦ (hQA s₀).meromorphicNFAt.meromorphicOrderAt_eq_zero_iff.mp
      (hk.symm.trans (congrArg _ h.symm)) hQs
  rw [meromorphicOrderAt_div hPA.meromorphicAt (hQA s₀).meromorphicAt,
    hPA.meromorphicNFAt.meromorphicOrderAt_eq_zero_iff.mpr hP0, ← hk, zero_sub]
  change ((-k : ℤ) : WithTop ℤ) < 0; rw [WithTop.coe_lt_zero]; omega

/-- **Exact polar locus of `bivariateRat r · y` on `ℂ`**: `s₀` is a pole iff `s₀ ∉ {1, -1}` and
at least one of `frozenDenomC r s₀`, `1 - movingArgC r s₀ * y`, or `1 - movingArgC r s₀ * y⁻¹`
vanishes. -/
theorem meromorphicOrderAt_bivariateRat_lt_zero_iff {r : ℝ} (hr : 0 < r) {y : ℂ} (hy : y ≠ 0)
    (s₀ : ℂ) :
    meromorphicOrderAt (fun s ↦ bivariateRat (r : ℂ) s y) s₀ < 0 ↔
      s₀ ≠ 1 ∧ s₀ ≠ -1 ∧
        (frozenDenomC (r : ℂ) s₀ = 0 ∨
          1 - movingArgC (r : ℂ) s₀ * y = 0 ∨
          1 - movingArgC (r : ℂ) s₀ * y⁻¹ = 0) := by
  refine ⟨fun hlt ↦ ⟨?_, ?_, ?_⟩, fun ⟨hs1, hsn1, hzero⟩ ↦ ?_⟩
  · rintro rfl; exact hlt.not_ge (analyticAt_bivariateRat_one hr hy).meromorphicOrderAt_nonneg
  · rintro rfl; exact hlt.not_ge (meromorphicOrderAt_bivariateRat_nonneg_neg_one hr hy)
  · by_contra hno; push Not at hno; exact hlt.not_ge
      (analyticAt_bivariateRat_of_ne_zero hno.1 hno.2.1 hno.2.2).meromorphicOrderAt_nonneg
  · have h1s : 1 - s₀ ^ 2 ≠ 0 := fun h ↦ by
      rcases sq_eq_one_iff.mp (sub_eq_zero.mp h).symm with rfl | rfl <;> contradiction
    have h1r : 1 + (r : ℂ) * s₀ ≠ 0 := fun h ↦ by
      rcases hzero with h' | h' | h' <;> simp_all [frozenDenomC_def, movingArgC_def]
    by_cases hMsq : 1 - movingArgC (r : ℂ) s₀ ^ 2 ≠ 0
    · rw [show (fun s ↦ bivariateRat (r : ℂ) s y) = _ from
        funext fun s ↦ bivariateRat_eq_num_div_den (r : ℂ) s y]
      exact meromorphicOrderAt_div_lt_zero (meromorphic_num_den s₀)
        (mul_ne_zero (mul_ne_zero (pow_ne_zero 2 h1s) h1r) hMsq)
        (bivariateRat_den_analytic (r : ℂ) y)
        (by rw [frozenDenomC_def, movingArgC_def]; norm_num)
        (by rcases hzero with h | h | h <;> simp [h])
    · push Not at hMsq; let ε : ℂ := movingArgC (r : ℂ) s₀
      have hε2 : ε ^ 2 = 1 := (sub_eq_zero.mp hMsq).symm
      have hfr_ne : frozenDenomC (r : ℂ) s₀ ≠ 0 := fun hfr ↦ by
        rw [show frozenDenomC (r : ℂ) s₀ = 1 - s₀ * ε by
          dsimp [ε]; rw [frozenDenomC_def, movingArgC_def]; ring, sub_eq_zero] at hfr
        rcases sq_eq_one_iff.mp hε2 with h | h <;> rw [h] at hfr <;>
          [exact hs1 (by linear_combination -hfr); exact hsn1 (by linear_combination hfr)]
      have hy_eq : y = ε := hzero.elim (fun h ↦ absurd h hfr_ne) (·.elim
        (fun h ↦ by change 1 - ε * y = 0 at h; linear_combination -ε * h - y * hε2)
        (fun h ↦ by
          change 1 - ε * y⁻¹ = 0 at h; linear_combination y * h + ε * mul_inv_cancel₀ hy))
      rw [show (fun s ↦ bivariateRat (r : ℂ) s y) = (fun s ↦
          (1 - s ^ 2) ^ 2 * (1 + (r : ℂ) * s) * (1 + ε * movingArgC (r : ℂ) s)) /
            (fun s ↦ frozenDenomC (r : ℂ) s ^ 2 * (1 - ε * movingArgC (r : ℂ) s)) from
        funext fun s ↦ by
          rw [bivariateRat_eq_num_div_den, hy_eq,
            inv_eq_of_mul_eq_one_right (by simpa [sq] using hε2)]
          exact div_cancel_at (1 - ε * movingArgC (r : ℂ) s)
            (by linear_combination (1 - s ^ 2) ^ 2 * (1 + (r : ℂ) * s) *
              movingArgC (r : ℂ) s ^ 2 * hε2) (by ring) fun h ↦ by simp [h]]
      exact meromorphicOrderAt_div_lt_zero (by simp only [movingArgC_def]; fun_prop)
        (mul_ne_zero (mul_ne_zero (pow_ne_zero 2 h1s) h1r)
          (by change 1 + ε * ε ≠ 0; rw [← sq, hε2]; norm_num))
        (fun z ↦ by simp only [frozenDenomC_def, movingArgC_def]; fun_prop)
        (by rw [frozenDenomC_def, movingArgC_def]; norm_num)
        (by change frozenDenomC (r : ℂ) s₀ ^ 2 * (1 - ε * ε) = 0; rw [← sq, hε2]; ring)

/-- The reciprocal cubic growth rate `(rho r)⁻¹` solves the frozen singularity equation
`1 - s^2 (1 + r s) = 0`. -/
theorem frozenDenom_inv_rho {r : ℝ} (hr : 0 < r) :
    1 - (rho r)⁻¹ ^ 2 * (1 + r * (rho r)⁻¹) = 0 := by
  field_simp [(rho_pos hr).ne']; linarith [rho_cube hr]

/-- `(rho r)⁻¹` is the unique positive root of `1 - s^2 (1 + r s) = 0`. -/
theorem frozenDenom_inv_rho_unique {r s : ℝ} (hr : 0 < r) (hs : 0 < s)
    (heq : 1 - s ^ 2 * (1 + r * s) = 0) : s = (rho r)⁻¹ := by
  have hmul : s ^ 2 * (1 + r * s) = 1 := (sub_eq_zero.mp heq).symm
  have hs2 : s ^ 2 < 1 := by nlinarith [hmul, sq_pos_of_pos hs, mul_pos hr hs]
  have hcube : (s⁻¹) ^ 3 = s⁻¹ + r := by field_simp [hs.ne'] at hmul ⊢; linarith
  rw [← rho_unique hr (one_lt_inv_iff₀.mpr ⟨hs, by nlinarith⟩) hcube, inv_inv]

/-- The reciprocal quadratic growth rate `(omega r)⁻¹` solves `s (1 + r s) = 1`. -/
theorem movingArg_inv_omega {r : ℝ} (hr : 0 ≤ r) :
    (omega r)⁻¹ * (1 + r * (omega r)⁻¹) = 1 := by
  field_simp [(omega_pos_of_nonneg hr).ne']; linarith [omega_sq hr]

/-- `(omega r)⁻¹` is the unique positive root of `s (1 + r s) = 1`. -/
theorem movingArg_inv_omega_unique {r s : ℝ} (hr : 0 < r) (hs : 0 < s)
    (heq : s * (1 + r * s) = 1) : s = (omega r)⁻¹ := by
  have hsq : (s⁻¹) ^ 2 = s⁻¹ + r := by field_simp [hs.ne'] at heq ⊢; linarith
  rw [← omega_unique hr (inv_pos.mpr hs) hsq, inv_inv]

/-- Positive real root `s_+(r, y)` of the moving singularity `s (1 + r s) y = 1` for `y > 0`. -/
noncomputable def movingRootPos (r y : ℝ) : ℝ := 2 / (y + Real.sqrt (y ^ 2 + 4 * r * y))

/-- Definitional unfolding of `movingRootPos`. -/
theorem movingRootPos_def (r y : ℝ) :
    movingRootPos r y = 2 / (y + Real.sqrt (y ^ 2 + 4 * r * y)) := by rfl

/-- Positivity of `movingRootPos r y` for `r ≥ 0` and `y > 0`. -/
theorem movingRootPos_pos {r y : ℝ} (hr : 0 ≤ r) (hy : 0 < y) : 0 < movingRootPos r y := by
  rw [movingRootPos_def]; positivity

/-- `movingRootPos r y` satisfies `s (1 + r s) y = 1`. -/
theorem movingArg_movingRootPos {r y : ℝ} (hr : 0 ≤ r) (hy : 0 < y) :
    movingRootPos r y * (1 + r * movingRootPos r y) * y = 1 := by
  rw [movingRootPos_def]; set D : ℝ := Real.sqrt (y ^ 2 + 4 * r * y)
  have hden : y + D ≠ 0 := by have := Real.sqrt_nonneg (y ^ 2 + 4 * r * y); linarith
  field_simp [hden]; nlinarith [Real.sq_sqrt (by positivity : 0 ≤ y ^ 2 + 4 * r * y)]

/-- `movingRootPos r y` is the unique positive root of `s (1 + r s) y = 1`. -/
theorem movingRootPos_eq_iff {r y s : ℝ} (hr : 0 ≤ r) (hy : 0 < y) (hs : 0 < s) :
    s * (1 + r * s) * y = 1 ↔ s = movingRootPos r y := by
  refine ⟨fun heq ↦ ?_, fun h ↦ h ▸ movingArg_movingRootPos hr hy⟩
  set s₀ := movingRootPos r y; have hm := movingArg_movingRootPos hr hy
  have hs₀ := movingRootPos_pos hr hy
  exact sub_eq_zero.mp ((mul_eq_zero.mp (by linarith :
    (s - s₀) * (y * (1 + r * (s + s₀))) = 0)).resolve_right (mul_pos hy (by nlinarith)).ne')

/-- At `y = 1`, `movingRootPos r 1 = (omega r)⁻¹`. -/
theorem movingRootPos_one {r : ℝ} (hr : 0 ≤ r) : movingRootPos r 1 = (omega r)⁻¹ :=
  ((movingRootPos_eq_iff hr zero_lt_one (inv_pos.mpr (omega_pos_of_nonneg hr))).mp
    (by rw [mul_one]; exact movingArg_inv_omega hr)).symm

private lemma movingArg_inv_rho {r : ℝ} (hr : 0 < r) :
    (rho r)⁻¹ * (1 + r * (rho r)⁻¹) = rho r := by
  field_simp [(rho_pos hr).ne']; linarith [rho_cube hr]

/-- Dominance crossover between the moving root and frozen root:
`movingRootPos r (exp t) ≤ (rho r)⁻¹ ↔ -log (rho r) ≤ t`. -/
theorem movingRootPos_le_inv_rho_iff {r t : ℝ} (hr : 0 < r) :
    movingRootPos r (Real.exp t) ≤ (rho r)⁻¹ ↔ -Real.log (rho r) ≤ t := by
  have hρ := rho_pos hr; have hs := movingRootPos_pos hr.le (Real.exp_pos t)
  set s := movingRootPos r (Real.exp t)
  have hmov : s * (1 + r * s) = Real.exp (-t) := Real.exp_neg t ▸
    eq_inv_of_mul_eq_one_left (by linarith [movingArg_movingRootPos hr.le (Real.exp_pos t)])
  rw [show s ≤ (rho r)⁻¹ ↔ s * (1 + r * s) ≤ (rho r)⁻¹ * (1 + r * (rho r)⁻¹) from
    ⟨fun h ↦ mul_le_mul h (add_le_add le_rfl (mul_le_mul_of_nonneg_left h hr.le)) (by positivity)
      (by positivity),
     fun h ↦ le_of_not_gt fun hgt ↦ by
      have := mul_pos (sub_pos.mpr hgt) (by positivity : 0 < 1 + r * (s + (rho r)⁻¹))
      linarith⟩, hmov, movingArg_inv_rho hr]
  nth_rw 1 [← Real.exp_log hρ]; rw [Real.exp_le_exp, neg_le]

/-- Exact equality of the moving and frozen roots occurs iff `t = -log (rho r)`. -/
theorem movingRootPos_eq_inv_rho_iff {r t : ℝ} (hr : 0 < r) :
    movingRootPos r (Real.exp t) = (rho r)⁻¹ ↔ t = -Real.log (rho r) := by
  have hρ := rho_pos hr
  rw [eq_comm, ← movingRootPos_eq_iff hr.le (Real.exp_pos t) (inv_pos.mpr hρ),
    movingArg_inv_rho hr]
  exact ⟨fun h ↦ Real.exp_injective (by rw [eq_inv_of_mul_eq_one_right h, Real.exp_neg,
    Real.exp_log hρ]), fun h ↦ by rw [h, Real.exp_neg, Real.exp_log hρ, mul_inv_cancel₀ hρ.ne']⟩

end MeromorphicAndRoots

/-! ### 3. Legendre–Fenchel Transform via `TauCeti.fenchelConjugate` -/

section LegendreTransform

/-- Frozen log-singularity rate `log (rho r)` for the unilateral generating function. -/
noncomputable def frozenLogRate (r _t : ℝ) : ℝ := Real.log (rho r)

/-- Definitional unfolding of `frozenLogRate`. -/
theorem frozenLogRate_def (r t : ℝ) : frozenLogRate r t = Real.log (rho r) := by rfl

/-- Moving log-singularity rate `-log (movingRootPos r (exp t))` for the positive branch. -/
noncomputable def movingLogRate (r t : ℝ) : ℝ := -Real.log (movingRootPos r (Real.exp t))

/-- Definitional unfolding of `movingLogRate`. -/
theorem movingLogRate_def (r t : ℝ) :
    movingLogRate r t = -Real.log (movingRootPos r (Real.exp t)) := by rfl

/-- Dominant positive log-singularity rate `max (log (rho r)) (movingLogRate r t)`. -/
noncomputable def domLogRatePos (r t : ℝ) : ℝ := max (Real.log (rho r)) (movingLogRate r t)

/-- Definitional unfolding of `domLogRatePos`. -/
theorem domLogRatePos_def (r t : ℝ) :
    domLogRatePos r t = max (Real.log (rho r)) (movingLogRate r t) := by rfl

/-- Dominant negative log-singularity rate `domLogRatePos r (-t)` by cursor symmetry. -/
noncomputable def domLogRateNeg (r t : ℝ) : ℝ := domLogRatePos r (-t)

/-- Definitional unfolding of `domLogRateNeg`. -/
theorem domLogRateNeg_def (r t : ℝ) : domLogRateNeg r t = domLogRatePos r (-t) := by rfl

private noncomputable def phi (r β s : ℝ) : ℝ :=
  (1 - β) * Real.log s - β * Real.log (1 + r * s)

private lemma phi_eq_legendre {r : ℝ} (hr : 0 < r) (β t : ℝ) :
    t * β - movingLogRate r t = phi r β (movingRootPos r (Real.exp t)) := by
  set s := movingRootPos r (Real.exp t); have hs := movingRootPos_pos hr.le (Real.exp_pos t)
  have ht : t = -(Real.log s + Real.log (1 + r * s)) := by
    rw [← Real.log_exp t, eq_inv_of_mul_eq_one_right (movingArg_movingRootPos hr.le
      (Real.exp_pos t)), Real.log_inv, Real.log_mul hs.ne' (by positivity)]
  change t * β - (-Real.log s) = _; rw [ht, phi]; ring

private lemma exists_t_movingRootPos {r s : ℝ} (hr : 0 < r) (hs : 0 < s) :
    ∃ t : ℝ, movingRootPos r (Real.exp t) = s :=
  ⟨-Real.log (s * (1 + r * s)), ((movingRootPos_eq_iff hr.le (Real.exp_pos _) hs).mp (by
    have hp : 0 < s * (1 + r * s) := mul_pos hs (by positivity)
    rw [Real.exp_neg, Real.exp_log hp, mul_inv_cancel₀ hp.ne'])).symm⟩

private lemma phi_inv_rho {r : ℝ} (hr : 0 < r) (β : ℝ) :
    phi r β (rho r)⁻¹ = -((1 + β) * Real.log (rho r)) := by
  have h1r : 1 + r * (rho r)⁻¹ = rho r ^ 2 := by
    field_simp [(rho_pos hr).ne']; linarith [rho_cube hr]
  rw [phi, Real.log_inv, h1r, Real.log_pow]; ring

private lemma hasDerivAt_phi {r : ℝ} (_hr : 0 < r) (β : ℝ) {s : ℝ} (hs : 0 < s) :
    HasDerivAt (phi r β) ((1 - β + r * (1 - 2 * β) * s) / (s * (1 + r * s))) s := by
  have h1rs : 1 + r * s ≠ 0 := by positivity
  exact ((((hasDerivAt_id s).log hs.ne').const_mul (1 - β)).sub
    (((((hasDerivAt_id s).const_mul r).const_add 1).log h1rs).const_mul β)).congr_deriv
    (by simp only [id]; field_simp [hs.ne', h1rs]; ring)

private lemma continuousOn_phi {r : ℝ} (hr : 0 < r) (β : ℝ) : ContinuousOn (phi r β) (Ioi 0) :=
  (continuousOn_const.mul (Real.continuousOn_log.mono fun _ (hx : _ ∈ Ioi 0) ↦ hx.ne')).sub
    (continuousOn_const.mul (Real.continuousOn_log.comp (by fun_prop)
      fun _ (hx : _ ∈ Ioi 0) ↦ (add_pos one_pos (mul_pos hr hx)).ne'))

private lemma monotoneOn_phi {r β a : ℝ} (hr : 0 < r)
    (hderiv : ∀ x ∈ Ioo 0 a, 0 ≤ 1 - β + r * (1 - 2 * β) * x) :
    MonotoneOn (phi r β) (Ioc 0 a) :=
  monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ioc 0 a)
    ((continuousOn_phi hr β).mono Set.Ioc_subset_Ioi_self)
    (fun _ hx ↦ by rw [interior_Ioc] at hx; exact (hasDerivAt_phi hr β hx.1).hasDerivWithinAt)
    (fun x hx ↦ by
      rw [interior_Ioc] at hx
      exact div_nonneg (hderiv x hx) (mul_pos hx.1 (add_pos one_pos (mul_pos hr hx.1))).le)

private lemma domLogRatePos_eq_of_ge {r t : ℝ} (hr : 0 < r) (ht : -Real.log (rho r) ≤ t) :
    domLogRatePos r t = movingLogRate r t := max_eq_right <| by
  rw [movingLogRate_def, le_neg, ← Real.log_inv (rho r)]
  exact Real.log_le_log (movingRootPos_pos hr.le (Real.exp_pos t))
    ((movingRootPos_le_inv_rho_iff hr).mpr ht)

private lemma domLogRatePos_eq_of_lt {r t : ℝ} (hr : 0 < r) (ht : t < -Real.log (rho r)) :
    domLogRatePos r t = Real.log (rho r) := max_eq_left <| by
  rw [movingLogRate_def, neg_le, ← Real.log_inv (rho r)]
  exact (Real.log_lt_log (inv_pos.mpr (rho_pos hr))
    (lt_of_not_ge fun h ↦ ht.not_ge ((movingRootPos_le_inv_rho_iff hr).mp h))).le

private lemma phi_derivNum_at_inv_rho {r : ℝ} (hr : 0 < r) (β : ℝ) :
    rho r * (1 - β + r * (1 - 2 * β) * (rho r)⁻¹) = (2 * r + rho r) * (betaStar r - β) := by
  have hρ := rho_pos hr; have hcb := rho_cube hr
  rw [betaStar_eq_rho_cube hr, show rho r ^ 3 + r = 2 * r + rho r by linarith]
  field_simp [hρ.ne', (by positivity : 2 * r + rho r ≠ 0)]; rw [hcb]; ring

private lemma phi_le_fenchelConjugate_domLogRatePos {r β s : ℝ} (hr : 0 < r) (hs0 : 0 < s)
    (hs : s ≤ (rho r)⁻¹) :
    (phi r β s : EReal) ≤ TauCeti.fenchelConjugate (LinearMap.mul ℝ ℝ)
      (fun t : ℝ ↦ (domLogRatePos r t : EReal)) β := by
  obtain ⟨t, ht⟩ := exists_t_movingRootPos hr hs0
  have hsub := TauCeti.sub_le_fenchelConjugate (LinearMap.mul ℝ ℝ)
    (fun u : ℝ ↦ (domLogRatePos r u : EReal)) t β
  rwa [LinearMap.mul_apply', ← EReal.coe_sub, domLogRatePos_eq_of_ge hr
    ((movingRootPos_le_inv_rho_iff hr).mp (ht ▸ hs)), phi_eq_legendre hr, ht] at hsub

/-- In the subballistic phase `0 ≤ β ≤ betaStar r`, the Fenchel conjugate of `domLogRatePos r`
equals `-((1 + β) * log (rho r))`, attained at the frozen threshold `t = -log (rho r)`. -/
theorem fenchelConjugate_domLogRatePos_subballistic {r β : ℝ} (hr : 0 < r)
    (hβ : β ∈ Icc (0 : ℝ) (betaStar r)) :
    TauCeti.fenchelConjugate (LinearMap.mul ℝ ℝ) (fun t : ℝ ↦ (domLogRatePos r t : EReal)) β =
      ((-((1 + β) * Real.log (rho r)) : ℝ) : EReal) := by
  have hρ := rho_pos hr
  have hN : 0 ≤ 1 - β + r * (1 - 2 * β) * (rho r)⁻¹ := nonneg_of_mul_nonneg_right
    ((phi_derivNum_at_inv_rho hr β).symm ▸ mul_nonneg (by positivity) (sub_nonneg.mpr hβ.2)) hρ
  have hmono := monotoneOn_phi hr (a := (rho r)⁻¹) fun x hx ↦ nonneg_of_mul_nonneg_right
    (by linear_combination mul_nonneg hx.1.le hN +
      mul_nonneg (sub_nonneg.mpr hx.2.le) (sub_nonneg.mpr (hβ.2.trans (betaStar_lt_one hr).le)) :
      0 ≤ (rho r)⁻¹ * (1 - β + r * (1 - 2 * β) * x)) (inv_pos.mpr hρ)
  refine le_antisymm (TauCeti.fenchelConjugate_le _ fun t ↦ ?_)
    (phi_inv_rho hr β ▸ phi_le_fenchelConjugate_domLogRatePos hr (inv_pos.mpr hρ) le_rfl)
  rw [LinearMap.mul_apply', ← EReal.coe_sub, EReal.coe_le_coe_iff]
  by_cases ht : -Real.log (rho r) ≤ t
  · rw [domLogRatePos_eq_of_ge hr ht, phi_eq_legendre hr]
    have hs := (movingRootPos_le_inv_rho_iff hr).mpr ht
    exact (hmono ⟨movingRootPos_pos hr.le (Real.exp_pos t), hs⟩ ⟨inv_pos.mpr hρ, le_rfl⟩
      hs).trans_eq (phi_inv_rho hr β)
  · push Not at ht; rw [domLogRatePos_eq_of_lt hr ht]
    linarith [mul_le_mul_of_nonneg_right ht.le hβ.1]

private lemma phi_sCrit_eq {r β : ℝ} (hr : 0 < r) (hβ : β ∈ Ico (betaStar r) 1) :
    phi r β ((1 - β) / (r * (2 * β - 1))) = -(β * lampEntropy r ((1 - β) / β)) := by
  have hβ0 : 0 < β := by linarith [(half_lt_betaStar hr).trans_le hβ.1]
  have h2β : 0 < 2 * β - 1 := by linarith [(half_lt_betaStar hr).trans_le hβ.1]
  set u := (1 - β) / β; have hu0 : 0 < u := div_pos (sub_pos.mpr hβ.2) hβ0
  have h1u : 1 - u = (2 * β - 1) / β := by dsimp [u]; field_simp [hβ0.ne']; ring
  have h1rs : 1 + r * ((1 - β) / (r * (2 * β - 1))) = (1 - u)⁻¹ := by
    rw [h1u, inv_div, ← mul_div_assoc, mul_div_mul_left _ _ hr.ne', one_add_div h2β.ne']
    congr 1; ring
  rw [phi, h1rs, show (1 - β) / (r * (2 * β - 1)) = u / (r * (1 - u)) by
      rw [h1u]; dsimp [u]; field_simp [hr.ne', hβ0.ne', h2β.ne'],
    Real.log_div hu0.ne' (by rw [h1u]; positivity), Real.log_mul hr.ne' (by rw [h1u]; positivity),
    Real.log_inv, lampEntropy_eq_neg_mul_log,
    show 1 - β = β * u by dsimp [u]; field_simp [hβ0.ne']]; ring

/-- In the ballistic phase `betaStar r ≤ β < 1`, the Fenchel conjugate of `domLogRatePos r` is
governed by the moving singularity, equaling `-(β * lampEntropy r ((1 - β) / β))`. -/
theorem fenchelConjugate_domLogRatePos_ballistic {r β : ℝ} (hr : 0 < r)
    (hβ : β ∈ Ico (betaStar r) 1) :
    TauCeti.fenchelConjugate (LinearMap.mul ℝ ℝ) (fun t : ℝ ↦ (domLogRatePos r t : EReal)) β =
      ((-(β * lampEntropy r ((1 - β) / β)) : ℝ) : EReal) := by
  have hρ := rho_pos hr
  have h2β : 0 < 2 * β - 1 := by linarith [(half_lt_betaStar hr).trans_le hβ.1]
  set sCrit := (1 - β) / (r * (2 * β - 1))
  have hsCrit_pos : 0 < sCrit := div_pos (sub_pos.mpr hβ.2) (mul_pos hr h2β)
  have hid (x : ℝ) : 1 - β + r * (1 - 2 * β) * x = r * (2 * β - 1) * (sCrit - x) := by
    dsimp [sCrit]; rw [mul_sub (r * (2 * β - 1)), mul_div_cancel₀ _ (by positivity)]; ring
  have hsCrit_le : sCrit ≤ (rho r)⁻¹ := by
    have := nonpos_of_mul_nonpos_right ((phi_derivNum_at_inv_rho hr β).symm ▸
      mul_nonpos_of_nonneg_of_nonpos (by positivity) (sub_nonpos.mpr hβ.1)) hρ
    have := hid (rho r)⁻¹; nlinarith [mul_pos hr h2β]
  have hmono := monotoneOn_phi hr (a := sCrit) fun x hx ↦
    hid x ▸ mul_nonneg (mul_pos hr h2β).le (sub_nonneg.mpr hx.2.le)
  have hanti : AntitoneOn (phi r β) (Icc sCrit (rho r)⁻¹) :=
    antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc sCrit (rho r)⁻¹)
      ((continuousOn_phi hr β).mono fun _ hx ↦ hsCrit_pos.trans_le hx.1)
      (fun _ hx ↦ by rw [interior_Icc] at hx
                     exact (hasDerivAt_phi hr β (hsCrit_pos.trans hx.1)).hasDerivWithinAt)
      (fun x hx ↦ by
        rw [interior_Icc] at hx; have hx0 := hsCrit_pos.trans hx.1
        exact div_nonpos_of_nonpos_of_nonneg (hid x ▸ mul_nonpos_of_nonneg_of_nonpos
          (mul_pos hr h2β).le (sub_nonpos.mpr hx.1.le)) (by positivity))
  have hphi_le {s : ℝ} (hs : s ∈ Ioc 0 (rho r)⁻¹) : phi r β s ≤ phi r β sCrit :=
    if hsl : s ≤ sCrit then hmono ⟨hs.1, hsl⟩ ⟨hsCrit_pos, le_rfl⟩ hsl
    else hanti ⟨le_rfl, hsCrit_le⟩ ⟨(not_le.mp hsl).le, hs.2⟩ (not_le.mp hsl).le
  refine le_antisymm (TauCeti.fenchelConjugate_le _ fun t ↦ ?_)
    (phi_sCrit_eq hr hβ ▸ phi_le_fenchelConjugate_domLogRatePos hr hsCrit_pos hsCrit_le)
  rw [LinearMap.mul_apply', ← EReal.coe_sub, EReal.coe_le_coe_iff, ← phi_sCrit_eq hr hβ]
  by_cases ht : -Real.log (rho r) ≤ t
  · rw [domLogRatePos_eq_of_ge hr ht, phi_eq_legendre hr]
    exact hphi_le ⟨movingRootPos_pos hr.le (Real.exp_pos t),
      (movingRootPos_le_inv_rho_iff hr).mpr ht⟩
  · push Not at ht; rw [domLogRatePos_eq_of_lt hr ht]
    have := mul_le_mul_of_nonneg_right ht.le (by linarith : 0 ≤ β)
    exact (by linarith : t * β - Real.log (rho r) ≤ -((1 + β) * Real.log (rho r))).trans
      ((phi_inv_rho hr β).symm.trans_le (hphi_le ⟨inv_pos.mpr hρ, le_rfl⟩))

/-- On `0 ≤ β ≤ 1`, the Legendre–Fenchel transform of `domLogRatePos r` equals `-spectrum r β`. -/
theorem fenchelConjugate_domLogRatePos_eq_neg_spectrum {r β : ℝ} (hr : 0 < r)
    (hβ : β ∈ Icc (0 : ℝ) 1) :
    TauCeti.fenchelConjugate (LinearMap.mul ℝ ℝ) (fun t : ℝ ↦ (domLogRatePos r t : EReal)) β =
      ((-spectrum r β : ℝ) : EReal) := by
  by_cases hsub : β ≤ betaStar r
  · rw [spectrum_affine_subballistic_pos ⟨hβ.1, hsub⟩]
    exact fenchelConjugate_domLogRatePos_subballistic hr ⟨hβ.1, hsub⟩
  · push Not at hsub; by_cases hlt1 : β < 1
    · rw [spectrum_of_betaStar_le_abs hr (by rw [abs_of_nonneg hβ.1]; exact hsub.le),
        abs_of_nonneg hβ.1]
      exact fenchelConjugate_domLogRatePos_ballistic hr ⟨hsub.le, hlt1⟩
    · obtain rfl : β = 1 := le_antisymm hβ.2 (not_lt.mp hlt1); rw [spectrum_one hr, neg_zero]
      refine le_antisymm (TauCeti.fenchelConjugate_le _ fun t ↦ ?_) (le_of_tendsto
        (EReal.tendsto_coe.mpr <| by simpa using ((by fun_prop : ContinuousAt
          (fun s : ℝ ↦ 1 + r * s) 0).log (by norm_num)).continuousWithinAt.tendsto.neg)
        (Filter.eventually_of_mem (Ioo_mem_nhdsGT (inv_pos.mpr (rho_pos hr))) fun s hs ↦ by
          simpa [phi] using phi_le_fenchelConjugate_domLogRatePos (β := 1) hr hs.1 hs.2.le))
      rw [LinearMap.mul_apply', ← EReal.coe_sub, EReal.coe_le_coe_iff]
      by_cases ht : -Real.log (rho r) ≤ t
      · rw [domLogRatePos_eq_of_ge hr ht, phi_eq_legendre hr, phi]
        have := movingRootPos_pos hr.le (Real.exp_pos t)
        linarith [Real.log_nonneg (by linarith [mul_pos hr this] :
          1 ≤ 1 + r * movingRootPos r (Real.exp t))]
      · push Not at ht; rw [domLogRatePos_eq_of_lt hr ht]; linarith [log_rho_pos hr]

/-- On `-1 ≤ β ≤ 0`, the Legendre–Fenchel transform of `domLogRateNeg r` equals
`-spectrum r β`. -/
theorem fenchelConjugate_domLogRateNeg_eq_neg_spectrum {r β : ℝ} (hr : 0 < r)
    (hβ : β ∈ Icc (-1 : ℝ) 0) :
    TauCeti.fenchelConjugate (LinearMap.mul ℝ ℝ) (fun t : ℝ ↦ (domLogRateNeg r t : EReal)) β =
      ((-spectrum r β : ℝ) : EReal) := by
  have heq : TauCeti.fenchelConjugate (LinearMap.mul ℝ ℝ)
      (fun t : ℝ ↦ (domLogRateNeg r t : EReal)) β =
      TauCeti.fenchelConjugate (LinearMap.mul ℝ ℝ)
        (fun t : ℝ ↦ (domLogRatePos r t : EReal)) (-β) :=
    le_antisymm (TauCeti.fenchelConjugate_le _ fun t ↦ by
      simpa only [LinearMap.mul_apply', domLogRateNeg_def, mul_neg, neg_mul, neg_neg] using
        TauCeti.sub_le_fenchelConjugate (LinearMap.mul ℝ ℝ)
          (fun u : ℝ ↦ (domLogRatePos r u : EReal)) (-t) (-β))
      (TauCeti.fenchelConjugate_le _ fun u ↦ by
        simpa only [LinearMap.mul_apply', domLogRateNeg_def, mul_neg, neg_mul, neg_neg] using
          TauCeti.sub_le_fenchelConjugate (LinearMap.mul ℝ ℝ)
            (fun t : ℝ ↦ (domLogRateNeg r t : EReal)) (-u) β)
  rw [heq, ← spectrum_neg r β]
  exact fenchelConjugate_domLogRatePos_eq_neg_spectrum hr ⟨by linarith [hβ.2], by linarith [hβ.1]⟩

/-- Strict separation of the moving and frozen Legendre transforms on `[0, betaStar r)`: the
conjugate of `movingLogRate r` alone is strictly larger than `-spectrum r β` (so the frozen
singularity strictly governs the subballistic affine stretch). -/
theorem lt_fenchelConjugate_movingLogRate_subballistic {r β : ℝ} (hr : 0 < r)
    (hβ : β ∈ Ico (0 : ℝ) (betaStar r)) :
    ((-spectrum r β : ℝ) : EReal) <
      TauCeti.fenchelConjugate (LinearMap.mul ℝ ℝ)
        (fun t : ℝ ↦ (movingLogRate r t : EReal)) β := by
  have hρ := rho_pos hr; set s₀ := (rho r)⁻¹
  have hd_pos : 0 < (1 - β + r * (1 - 2 * β) * s₀) / (s₀ * (1 + r * s₀)) :=
    div_pos (pos_of_mul_pos_right ((phi_derivNum_at_inv_rho hr β).symm ▸
      mul_pos (by positivity) (sub_pos.mpr hβ.2)) hρ.le)
      (mul_pos (inv_pos.mpr hρ) (by positivity))
  obtain ⟨h, hh_pos, hh_slope⟩ := (Filter.Eventually.and (self_mem_nhdsWithin (s := Ioi (0 : ℝ)))
    ((hasDerivAt_phi hr β (inv_pos.mpr hρ)).tendsto_slope_zero_right
      (Ioi_mem_nhds hd_pos))).exists
  obtain ⟨t₁, ht₁⟩ := exists_t_movingRootPos hr (add_pos (inv_pos.mpr hρ) hh_pos)
  refine lt_of_lt_of_le ?_ (TauCeti.sub_le_fenchelConjugate (LinearMap.mul ℝ ℝ) _ t₁ β)
  rw [LinearMap.mul_apply', ← EReal.coe_sub, EReal.coe_lt_coe_iff, phi_eq_legendre hr, ht₁,
    spectrum_affine_subballistic_pos ⟨hβ.1, hβ.2.le⟩, ← phi_inv_rho hr β]
  have hmul := mul_pos hh_pos (by simpa only [Set.mem_Ioi, smul_eq_mul] using hh_slope :
    0 < h⁻¹ * (phi r β (s₀ + h) - phi r β s₀))
  rw [mul_inv_cancel_left₀ hh_pos.ne'] at hmul; linarith

end LegendreTransform

/-! ### 4. Relative Growth Gap and Co-Amenability -/

section RelativeGrowthGap

private lemma isMulCommutative_quotientBaseSubgroup (F : Type*) [Group F] :
    IsMulCommutative (Lamplighter F ⧸ baseSubgroup F) :=
  ⟨⟨fun a b ↦ quotientBaseSubgroupEquiv.injective (by rw [map_mul, map_mul, mul_comm])⟩⟩

/-- The base subgroup `B_F = ⨁_ℤ F` is co-amenable in `L_F`. -/
theorem isCoamenable_baseSubgroup {F : Type*} [Group F] : (baseSubgroup F).IsCoamenable :=
  (Subgroup.isCoamenable_normal_iff_hasFoelnerSets _).mpr
    (@Group.IsElementaryAmenable.of_comm _ _
      (isMulCommutative_quotientBaseSubgroup F)).hasFoelnerSets

private lemma baseSubgroup_right_eq_one {F : Type*} [Group F] (x : baseSubgroup F) :
    x.1.right = 1 :=
  Multiplicative.toAdd.injective (by simpa [cursor_def] using mem_baseSubgroup_iff.mp x.2)

/-- Every finite-lamp lamplighter group `L_F` is elementary amenable (as a theorem, never a global
instance). -/
theorem isElementaryAmenable_lamplighter {F : Type*} [Group F] [Finite F] :
    Group.IsElementaryAmenable (Lamplighter F) := by
  refine Group.IsElementaryAmenable.of_extension (baseSubgroup F) ?_
    (@Group.IsElementaryAmenable.of_comm _ _ (isMulCommutative_quotientBaseSubgroup F))
  let H : Finset (Multiplicative ℤ) → Subgroup (baseSubgroup F) := fun S ↦
    { carrier := {x | x.1.left.support ⊆ S}, one_mem' := by simp [RestrictedBase.support_one]
      mul_mem' := fun {x y} hx hy i hi ↦ by
        rw [RestrictedBase.mem_support_iff, Subgroup.coe_mul,
          RestrictedWreathProduct.mul_left_apply, baseSubgroup_right_eq_one x, inv_one,
          one_smul] at hi
        by_cases hxi : (x.1.left : Multiplicative ℤ → F) i = 1 <;>
          [exact hy (RestrictedBase.mem_support_iff.mpr (by rwa [hxi, one_mul] at hi));
           exact hx (RestrictedBase.mem_support_iff.mpr hxi)]
      inv_mem' := fun {x} hx i hi ↦ hx <| RestrictedBase.mem_support_iff.mpr <| by
        simpa [RestrictedBase.mem_support_iff, baseSubgroup_right_eq_one x] using hi }
  refine @Group.IsElementaryAmenable.of_directed_iSup (baseSubgroup F) _ _ _ H
    (fun S₁ S₂ ↦ ⟨S₁ ∪ S₂, fun _ h ↦ h.trans Finset.subset_union_left,
      fun _ h ↦ h.trans Finset.subset_union_right⟩)
    (eq_top_iff.mpr fun x _ ↦ le_iSup H x.1.left.support Subset.rfl) fun S ↦
    @Group.IsElementaryAmenable.of_finite _ _ (Finite.of_injective
      (fun x (i : S) ↦ (x.1.1.left : Multiplicative ℤ → F) i.1) fun x y hxy ↦
        Subtype.ext <| Subtype.ext <| SemidirectProduct.ext (RestrictedBase.ext fun i ↦
          if hi : i ∈ S then congrFun hxy ⟨i, hi⟩ else
            (not_not.mp (mt RestrictedBase.mem_support_iff.mpr fun m ↦ hi (x.2 m))).trans
              (not_not.mp (mt RestrictedBase.mem_support_iff.mpr fun m ↦ hi (y.2 m))).symm)
          ((baseSubgroup_right_eq_one x.1).trans (baseSubgroup_right_eq_one y.1).symm))

/-- `Lamplighter F` admits Følner sets for every finite group `F`. -/
theorem hasFoelnerSets_lamplighter {F : Type*} [Group F] [Finite F] :
    TauCeti.HasFoelnerSets (Lamplighter F) :=
  (isElementaryAmenable_lamplighter (F := F)).hasFoelnerSets

/-- `Lamplighter F` is amenable under every topological group topology for every finite group `F`.
-/
theorem amenable_lamplighter (F : Type*) [Group F] [Finite F]
    [TopologicalSpace (Lamplighter F)] [IsTopologicalGroup (Lamplighter F)] :
    TauCeti.Amenable (Lamplighter F) :=
  (isElementaryAmenable_lamplighter (F := F)).amenable

/-- Analytic series convergence for the relative spherical growth of `B_F` in `L_F` to
`(1 + r s) * extRat r s ^ 2` inside `|s|^2 (1 + r |s|) < 1`. -/
theorem hasSum_relSphericalGrowth_baseSubgroup {F : Type*} [Group F] [Fintype F] {s : ℂ}
    (hf : ‖s‖ ^ 2 * (1 + ((Fintype.card F - 1 : ℕ) : ℝ) * ‖s‖) < 1) :
    HasSum (fun n : ℕ ↦ (relSphericalGrowth (stdGenFinset F) (baseSubgroup F) n : ℂ) * s ^ n)
      ((1 + ((Fintype.card F - 1 : ℕ) : ℂ) * s) *
        extRat ((Fintype.card F - 1 : ℕ) : ℂ) s ^ 2) := by
  have hrow := hasSum_fiberRow (𝕜 := ℂ) F (y := (1 : ℂ))
    (hasPSum_complex_extSeries (Fintype.card F - 1) hf) 0
  simp only [Int.natAbs_zero, pow_zero, zpow_zero, mul_one] at hrow
  rw [mul_comm (1 + ((Fintype.card F - 1 : ℕ) : ℂ) * s)]
  exact hrow.congr_fun fun n ↦ by rw [relSphericalGrowth_baseSubgroup]

private lemma tendsto_const_mul_natAddOne_rpow_inv {C : ℝ} (hC : 0 < C) (p : ℕ) :
    Tendsto (fun n : ℕ ↦ (C * (n + 1 : ℝ) ^ p) ^ (n : ℝ)⁻¹) atTop (𝓝 1) := by
  have h1 : Tendsto (fun n : ℕ ↦ (n + 1 : ℝ) ^ (n : ℝ)⁻¹) atTop (𝓝 1) :=
    ((tendsto_rpow_div_mul_add 1 1 (-1) one_ne_zero.symm).comp
      (tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop)).congr'
      ((eventually_ge_atTop 1).mono fun n hn ↦ by
        dsimp; congr 1; field_simp [(by positivity : (n : ℝ) ≠ 0)]; ring)
  have hC1 : Tendsto (fun n : ℕ ↦ C ^ (n : ℝ)⁻¹) atTop (𝓝 1) :=
    Real.rpow_zero C ▸ (Real.continuousAt_const_rpow hC.ne').tendsto.comp
      (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
  simpa only [one_mul, one_pow] using (hC1.mul (h1.pow p)).congr'
    ((eventually_ge_atTop 1).mono fun n _ ↦ by
      rw [← Real.rpow_natCast (_ ^ _), ← Real.rpow_mul (by positivity), mul_comm ((n : ℝ)⁻¹),
        Real.rpow_mul (by positivity), Real.rpow_natCast, ← Real.mul_rpow hC.le (by positivity)])

private lemma tendsto_relSpherical_and_relBall_growth {F : Type*} [Group F] [Fintype F]
    [Nontrivial F] :
    Tendsto (fun n : ℕ ↦ (relSphericalGrowth (stdGenFinset F) (baseSubgroup F) n : ℝ) ^
        (n : ℝ)⁻¹) atTop (𝓝 (rho ((Fintype.card F - 1 : ℕ) : ℝ))) ∧
    Tendsto (fun n : ℕ ↦ (relBallGrowth (stdGenFinset F) (baseSubgroup F) n : ℝ) ^
        (n : ℝ)⁻¹) atTop (𝓝 (rho ((Fintype.card F - 1 : ℕ) : ℝ))) := by
  let r : ℕ := Fintype.card F - 1; let u₀ : ℝ := uCrit (r : ℝ)
  have hr1 : 1 ≤ r := one_le_card_sub_one; have hr : (0 : ℝ) < r := by positivity
  have hρ := rho_pos hr; have hu0 := uCrit_pos hr; have h2u0 : 0 < 2 + u₀ := by linarith
  let E : ℕ → ℕ := fun n ↦ ⌊(n : ℝ) / (2 + u₀)⌋₊
  have hE_div : Tendsto (fun n : ℕ ↦ (E n : ℝ) / n) atTop (𝓝 (2 + u₀)⁻¹) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' (sub_zero (2 + u₀)⁻¹ ▸ tendsto_const_nhds.sub
      (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)) tendsto_const_nhds
      ((eventually_ge_atTop 1).mono fun n hn ↦ by
        have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
        have := Nat.lt_floor_add_one ((n : ℝ) / (2 + u₀)); dsimp only [Function.comp_apply]
        rw [le_div_iff₀ hn0]; nlinarith [mul_inv_cancel₀ hn0.ne',
          show (n : ℝ) / (2 + u₀) = (2 + u₀)⁻¹ * n by ring])
      ((eventually_ge_atTop 1).mono fun n hn ↦ (div_le_iff₀ (by exact_mod_cast hn)).mpr
        ((Nat.floor_le (by positivity)).trans_eq (by ring)))
  have hE_atTop : Tendsto (fun n : ℕ ↦ (E n : ℝ)) atTop atTop :=
    (hE_div.pos_mul_atTop (inv_pos.mpr h2u0) tendsto_natCast_atTop_atTop).congr'
      ((eventually_ge_atTop 1).mono fun n hn ↦ div_mul_cancel₀ (E n : ℝ) (by positivity))
  have hE_ge1 : ∀ᶠ n : ℕ in atTop, 1 ≤ E n :=
    (hE_atTop.eventually_ge_atTop 1).mono fun _ hn ↦ by exact_mod_cast hn
  have h2E_lt : ∀ᶠ n : ℕ in atTop, 2 * E n + 1 ≤ n :=
    (eventually_ge_atTop ⌈(2 + u₀) / u₀⌉₊).mono fun n hn ↦ by
      have := (div_le_iff₀ hu0).mp ((Nat.le_ceil _).trans ((Nat.cast_le (α := ℝ)).mpr hn))
      have := (le_div_iff₀ h2u0).mp (Nat.floor_le (by positivity) : (E n : ℝ) ≤ _)
      exact_mod_cast (by nlinarith : (2 : ℝ) * E n + 1 ≤ n)
  have hk_div : Tendsto (fun n : ℕ ↦ ((n - (2 * E n + 1) : ℕ) : ℝ) / E n) atTop (𝓝 u₀) :=
    ((show 2 + u₀ - 2 - 0 = u₀ by ring) ▸ (((inv_inv (2 + u₀) ▸ hE_div.inv₀
      (inv_pos.mpr h2u0).ne').congr fun n ↦ inv_div (E n : ℝ) n).sub tendsto_const_nhds).sub
      (tendsto_inv_atTop_zero.comp hE_atTop)).congr' (by
      filter_upwards [hE_ge1, h2E_lt] with n hE h2E
      dsimp only [Function.comp_apply]; rw [Nat.cast_sub h2E]; push_cast
      field_simp [(by positivity : (E n : ℝ) ≠ 0)]; ring)
  have hk_le : ∀ᶠ n : ℕ in atTop, n - (2 * E n + 1) ≤ E n :=
    ((hk_div.eventually (gt_mem_nhds (uCrit_lt_one hr))).and hE_ge1).mono fun n ⟨hn, hE⟩ ↦
      by exact_mod_cast ((div_lt_one (by exact_mod_cast hE : (0 : ℝ) < E n)).mp hn).le
  let low : ℕ → ℝ := fun n ↦ Real.exp (((E n : ℝ) / n) *
    lampEntropy (r : ℝ) (((n - (2 * E n + 1) : ℕ) : ℝ) / E n)) * ((n + 1 : ℝ) ^ (n : ℝ)⁻¹)⁻¹
  have hlow_tend : Tendsto low atTop (𝓝 (rho (r : ℝ))) :=
    mul_one (rho (r : ℝ)) ▸ (Real.exp_log hρ ▸ Real.continuous_exp.continuousAt.tendsto.comp
      ((by dsimp [u₀]; rw [lampEntropy_uCrit hr, inv_mul_cancel_left₀ h2u0.ne'] :
        (2 + u₀)⁻¹ * lampEntropy (r : ℝ) u₀ = Real.log (rho (r : ℝ))) ▸ hE_div.mul
        ((continuous_lampEntropy (r : ℝ)).continuousAt.tendsto.comp hk_div))).mul
      (by simpa using (tendsto_const_mul_natAddOne_rpow_inv one_pos 1).inv₀ one_ne_zero)
  have hlow_le : ∀ᶠ n : ℕ in atTop,
      low n ≤ (relSphericalGrowth (stdGenFinset F) (baseSubgroup F) n : ℝ) ^ (n : ℝ)⁻¹ := by
    filter_upwards [hE_ge1, h2E_lt, hk_le, eventually_ge_atTop 1] with n hE h2E hk hn1
    have hf_eq : forcedEndCount 0 (E n) = 1 := by
      rw [forcedEndCount_apply, ite_eq_right_iff.mpr (by omega), ite_eq_left_iff.mpr (by omega)]
    have hterm := le_sphereFiberCount_of_fiberTerm (F := F) (j := 0) (eMinus := 0) (ePlus := E n)
      (k := n - (2 * E n + 1)) (n := n) (by rw [hf_eq]; omega) (by rw [hf_eq]; omega)
    simp only [Nat.cast_zero, zero_add, hf_eq, add_tsub_cancel_right] at hterm
    refine le_trans (le_of_eq ?_) (Real.rpow_le_rpow (by positivity)
      ((div_le_div_of_nonneg_left (Real.exp_pos _).le (by positivity)
        (by exact_mod_cast (by omega : E n + 1 ≤ n + 1) : (E n : ℝ) + 1 ≤ n + 1)).trans
        ((exp_lampEntropy_div_le_choose_mul_pow hr1 hE hk).trans (by
          rw [relSphericalGrowth_baseSubgroup]
          exact_mod_cast (Nat.le_mul_of_pos_left _ hr1).trans
            (by simpa [pow_one] using hterm)))) (by positivity))
    rw [Real.div_rpow (Real.exp_pos _).le (by positivity), div_eq_mul_inv, ← Real.exp_mul,
      mul_comm ((E n : ℝ) * _) (n : ℝ)⁻¹, ← mul_assoc, ← div_eq_inv_mul (E n : ℝ) n]
  let upp : ℕ → ℝ := fun n ↦
    ((r : ℝ) ^ 2 * rho (r : ℝ) ^ 2 * (n + 1 : ℝ) ^ 3) ^ (n : ℝ)⁻¹ * rho (r : ℝ)
  have hupp_tend : Tendsto upp atTop (𝓝 (rho (r : ℝ))) := by
    simpa only [one_mul] using (tendsto_const_mul_natAddOne_rpow_inv
      (by positivity : 0 < (r : ℝ) ^ 2 * rho (r : ℝ) ^ 2) 3).mul_const (rho (r : ℝ))
  have hupp_ge : ∀ᶠ n : ℕ in atTop,
      (relBallGrowth (stdGenFinset F) (baseSubgroup F) n : ℝ) ^ (n : ℝ)⁻¹ ≤ upp n := by
    filter_upwards [eventually_ge_atTop 1] with n hn1
    have hfc := fiberCount_cast_le_exp_spectrum (F := F) 0 n
    simp only [Nat.cast_zero, zero_div, show (Fintype.card F - 1 : ℕ) = r from rfl,
      spectrum_zero hr, show (n + 2 : ℝ) * Real.log (rho (r : ℝ)) =
        ((2 : ℕ) : ℝ) * Real.log (rho (r : ℝ)) + (n : ℝ) * Real.log (rho (r : ℝ)) by
        push_cast; ring, Real.exp_add, Real.exp_nat_mul, Real.exp_log hρ] at hfc
    refine (Real.rpow_le_rpow (by positivity) (by rw [relBallGrowth_baseSubgroup]; nlinarith :
      (relBallGrowth (stdGenFinset F) (baseSubgroup F) n : ℝ) ≤
        ((r : ℝ) ^ 2 * rho (r : ℝ) ^ 2 * (n + 1 : ℝ) ^ 3) * (rho (r : ℝ)) ^ n)
      (by positivity)).trans_eq ?_
    rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_natCast (rho (r : ℝ)) n,
      ← Real.rpow_mul hρ.le, mul_inv_cancel₀ (by positivity), Real.rpow_one]
  have hmid (n : ℕ) : (relSphericalGrowth (stdGenFinset F) (baseSubgroup F) n : ℝ) ^ (n : ℝ)⁻¹ ≤
      (relBallGrowth (stdGenFinset F) (baseSubgroup F) n : ℝ) ^ (n : ℝ)⁻¹ :=
    Real.rpow_le_rpow (by positivity) (by exact_mod_cast (relSphericalGrowth_baseSubgroup F n ▸
      relBallGrowth_baseSubgroup F n ▸ sphereFiberCount_le_fiberCount _ cursorHom 0 n))
      (by positivity)
  exact ⟨tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow_tend hupp_tend hlow_le
      (hupp_ge.mono fun _ hn ↦ (hmid _).trans hn), tendsto_of_tendsto_of_tendsto_of_le_of_le'
      hlow_tend hupp_tend (hlow_le.mono fun _ hn ↦ hn.trans (hmid _)) hupp_ge⟩

/-- Exponential relative ball growth rate of `B_F` in `L_F` equals `rho r`. -/
theorem tendsto_relBallGrowth_baseSubgroup_rpow_inv {F : Type*} [Group F] [Fintype F]
    [Nontrivial F] :
    Tendsto (fun n : ℕ ↦ (relBallGrowth (stdGenFinset F) (baseSubgroup F) n : ℝ) ^ (n : ℝ)⁻¹)
      atTop (𝓝 (rho ((Fintype.card F - 1 : ℕ) : ℝ))) :=
  tendsto_relSpherical_and_relBall_growth.2

/-- Exponential relative spherical growth rate of `B_F` in `L_F` equals `rho r`. -/
theorem tendsto_relSphericalGrowth_baseSubgroup_rpow_inv {F : Type*} [Group F] [Fintype F]
    [Nontrivial F] :
    Tendsto (fun n : ℕ ↦
        (relSphericalGrowth (stdGenFinset F) (baseSubgroup F) n : ℝ) ^ (n : ℝ)⁻¹)
      atTop (𝓝 (rho ((Fintype.card F - 1 : ℕ) : ℝ))) :=
  tendsto_relSpherical_and_relBall_growth.1

/-- Strict growth gap `rho r < omega r` and positive deficiency `log (omega r) - log (rho r) > 0`
for every nontrivial finite lamp group `F`. -/
theorem rho_lt_omega_lamplighter {F : Type*} [Fintype F] [Nontrivial F] :
    rho ((Fintype.card F - 1 : ℕ) : ℝ) < omega ((Fintype.card F - 1 : ℕ) : ℝ) ∧
      0 < Real.log (omega ((Fintype.card F - 1 : ℕ) : ℝ)) -
        Real.log (rho ((Fintype.card F - 1 : ℕ) : ℝ)) := by
  have hr : (0 : ℝ) < (Fintype.card F - 1 : ℕ) := by exact_mod_cast one_le_card_sub_one (F := F)
  exact ⟨rho_lt_omega hr, sub_pos.mpr (log_rho_lt_log_omega hr)⟩

/-- Co-amenability witness for `baseSubgroup` along the cyclic family `ZMod (k + 2)`. -/
theorem isCoamenable_baseSubgroup_zmod (k : ℕ) :
    (baseSubgroup (Multiplicative (ZMod (k + 2)))).IsCoamenable :=
  isCoamenable_baseSubgroup

/-- Elementary amenability witness for `Lamplighter` along the cyclic family `ZMod (k + 2)`. -/
theorem isElementaryAmenable_lamplighter_zmod (k : ℕ) :
    Group.IsElementaryAmenable (Lamplighter (Multiplicative (ZMod (k + 2)))) :=
  isElementaryAmenable_lamplighter

/-- Unbounded growth deficiency `log (omega r) - log (rho r) → ∞` along the co-amenable cyclic
family `Multiplicative (ZMod (k + 2))`. -/
theorem growthGap_zmod_tendsto_atTop :
    Tendsto (fun k : ℕ ↦
        Real.log (omega ((Fintype.card (Multiplicative (ZMod (k + 2))) - 1 : ℕ) : ℝ)) -
          Real.log (rho ((Fintype.card (Multiplicative (ZMod (k + 2))) - 1 : ℕ) : ℝ)))
      atTop atTop := by
  have hcard (k : ℕ) : ((Fintype.card (Multiplicative (ZMod (k + 2))) - 1 : ℕ) : ℝ) = k + 1 := by
    rw [Fintype.card_multiplicative, ZMod.card]; exact_mod_cast (by omega : k + 2 - 1 = k + 1)
  simp_rw [hcard]
  exact tendsto_log_omega_sub_log_rho_atTop.comp
    (tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop)

end RelativeGrowthGap

end Papers.arxiv_2607_21658
