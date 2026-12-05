module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nathan Grieve, "Seshadri slope
   $\K$-semistability for the blow-up of projective space along a linear subspace",
   arXiv:2609.12319, https://arxiv.org/abs/2609.12319. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2609_12319.BundleGeometry
public import Papers.arxiv_2609_12319.SlopeInvariants

import Mathlib.Algebra.Field.Rat
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Seshadri Slope Semistability and Vanishing Donaldson–Futaki Invariant

This module proves the main slope stability and Donaldson–Futaki vanishing results for the
tautological big and nef line bundle $L_0 = \mathcal{O}_{\mathbb{P}(\mathcal{E})}(1)$ on the split
projective bundle $\mathbb{P}(\mathcal{E}) \to \mathbb{P}^s$, where
$\mathcal{E} = \mathcal{O}_{\mathbb{P}^s}^{\oplus r} \oplus \mathcal{O}_{\mathbb{P}^s}(1)$
models the blow-up $\mathrm{Bl}_{\mathbb{P}^{r-1}}(\mathbb{P}^{r+s})$ along the exceptional
divisor $E$ at Seshadri nef threshold $c = \epsilon(L_0; E) = 1$:

- Evaluation of $\alpha_0(0)$, $\alpha_1(0)$, and the total slope
  $\mu(L_0) = \frac{(r + s + 1)(r + s)}{2}$.
- Evaluation of the unit-interval integrals of $\alpha_0(t)$, $\alpha_1(t)$, and
  $\alpha_0'(t) / 2$ for $a = 1$, $\epsilon = 0$.
- Exact slope cancellation $\mu_1(L_0; E) - \mu(L_0) = 0$, proving Seshadri slope
  $\mathrm{K}$-semistability and failure of strict Seshadri slope $\mathrm{K}$-stability.
- Vanishing of the deformation to the normal cone Donaldson–Futaki invariant and Paul–Tian
  Chow–Mumford degree at $c = \epsilon(L_0; E) = 1$, together with a scheme-level bundle statement,
  a numerical-class corollary, a joint non-vacuity witness on
  $\mathrm{Bl}_{\mathbb{P}^1}(\mathbb{P}^3)$, and compiling counterexamples documenting two
  typographical errata in the source preprint.

All results are proved under standard Lean axioms.
-/

public section

universe u

namespace Papers.arxiv_2609_12319

open MeasureTheory AlgebraicGeometry TauCeti.AlgebraicGeometry

/-! ## Total Slope Evaluation for $a = 1$, $\epsilon = 0$ -/

/-- For `a = 1` and `ε = 0`, the leading volume coefficient at `t = 0` is `1 / (r + s)!`. -/
theorem alpha0_one_zero (r s : ℕ) :
    alpha0 r s 1 0 0 = 1 / ((r + s).factorial : ℝ) := by
  rw [alpha0_eq_sum]
  have hsum :
      (∑ i ∈ Finset.Icc r (r + s),
          ((r + s).choose i : ℝ) * (1 - 0 - 0) ^ i * (0 + 0) ^ (r + s - i) *
            ((1 : ℤ) : ℝ) ^ (i - r)) = 1 := by
    rw [Finset.sum_eq_single (r + s)]
    · simp
    · intro i hi hne
      have hle : i ≤ r + s := (Finset.mem_Icc.mp hi).2
      have hsub : r + s - i ≠ 0 := by omega
      simp [zero_pow hsub]
    · intro hnot
      exact absurd (Finset.mem_Icc.mpr ⟨Nat.le_add_right r s, le_rfl⟩) hnot
  rw [hsum, mul_one]

/-- For `1 ≤ r`, `a = 1`, and `ε = 0`, the subleading canonical coefficient at `t = 0` is
`(r + s + 1) / (2 * (r + s - 1)!)`. -/
theorem alpha1_one_zero {r s : ℕ} (hr : 1 ≤ r) :
    alpha1 r s 1 0 0 = ((r + s + 1 : ℕ) : ℝ) / (2 * ((r + s - 1).factorial : ℝ)) := by
  rw [alpha1_eq_sum hr]
  have hsum1 :
      (∑ i ∈ Finset.Icc (r - 1) (r + s - 1),
          ((r + s - 1).choose i : ℝ) * (1 - 0 - 0) ^ i * (0 + 0) ^ (r + s - 1 - i) *
            ((1 : ℤ) : ℝ) ^ (i + 1 - r)) = 1 := by
    rw [Finset.sum_eq_single (r + s - 1)]
    · simp
    · intro i hi hne
      have hle : i ≤ r + s - 1 := (Finset.mem_Icc.mp hi).2
      have hsub : r + s - 1 - i ≠ 0 := by omega
      simp [zero_pow hsub]
    · intro hnot
      exact absurd (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩) hnot
  have hterm2 :
      ((((s + 1 : ℤ) - 1 : ℤ) : ℝ) *
          ∑ i ∈ Finset.Icc r (r + s - 1),
            ((r + s - 1).choose i : ℝ) * (1 - 0 - 0) ^ i * (0 + 0) ^ (r + s - 1 - i) *
              ((1 : ℤ) : ℝ) ^ (i - r)) = (s : ℝ) := by
    cases s with
    | zero => simp
    | succ s' =>
      have hsum2 :
          (∑ i ∈ Finset.Icc r (r + (s' + 1) - 1),
              ((r + (s' + 1) - 1).choose i : ℝ) * (1 - 0 - 0) ^ i *
                (0 + 0) ^ (r + (s' + 1) - 1 - i) * ((1 : ℤ) : ℝ) ^ (i - r)) = 1 := by
        rw [Finset.sum_eq_single (r + (s' + 1) - 1)]
        · simp
        · intro i hi hne
          have hle : i ≤ r + (s' + 1) - 1 := (Finset.mem_Icc.mp hi).2
          simp only [sub_zero, zero_add, one_pow, mul_one, Int.cast_one]
          rw [zero_pow (by omega), mul_zero]
        · intro hnot
          exact absurd (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩) hnot
      rw [hsum2, mul_one]
      push_cast
      ring
  rw [hsum1, hterm2]
  push_cast
  ring

/-- For `1 ≤ r`, the total slope of `L₀ = 𝒪_{ℙ(ℰ)}(1)` when `a = 1` equals
`(r + s + 1) * (r + s) / 2`. -/
theorem lemma_epsilon_zero_big_nef_slope {r s : ℕ} (hr : 1 ≤ r) :
    slopeMu r s 1 0 = ((r + s + 1 : ℕ) : ℝ) * ((r + s : ℕ) : ℝ) / 2 := by
  rw [slopeMu_def, alpha1_one_zero hr, alpha0_one_zero]
  have hrs : 1 ≤ r + s := by omega
  have hfac_nat : (r + s).factorial = (r + s) * (r + s - 1).factorial := by
    conv_lhs => rw [← Nat.sub_add_cancel hrs, Nat.factorial_succ, Nat.sub_add_cancel hrs]
  have hfac : ((r + s).factorial : ℝ) = ((r + s : ℕ) : ℝ) * ((r + s - 1).factorial : ℝ) := by
    exact_mod_cast hfac_nat
  have hfac_ne : ((r + s - 1).factorial : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  rw [hfac]
  field_simp [hfac_ne]

/-! ## Unit-Interval Slope Integrals for $a = 1$, $\epsilon = 0$ -/

/-- Closed-form integral `∫₀¹ α₀(L₀; E, t) dt = (s + 1) / (r + s + 1)!` for `a = 1`. -/
theorem lemma_slope_invariants_i (r s : ℕ) :
    (∫ t in (0 : ℝ)..1, alpha0 r s 1 0 t) =
      ((s + 1 : ℕ) : ℝ) / ((r + s + 1).factorial : ℝ) := by
  rw [integral_alpha0_zero]
  have hsum : (∑ i ∈ Finset.Icc r (r + s), ((1 : ℤ) : ℝ) ^ (i - r)) = ((s + 1 : ℕ) : ℝ) := by
    simp only [Int.cast_one, one_pow, Finset.sum_const, Nat.card_Icc, nsmul_eq_mul, mul_one]
    congr 1
    omega
  rw [hsum, one_div_mul_eq_div]

/-- Closed-form integral `∫₀¹ α₁(L₀; E, t) dt = ((s + 1)(r + 1) + s²) / (2 (r + s)!)`
for `1 ≤ r` and `a = 1`. -/
theorem lemma_slope_invariants_ii {r s : ℕ} (hr : 1 ≤ r) :
    (∫ t in (0 : ℝ)..1, alpha1 r s 1 0 t) =
      (((s + 1 : ℕ) : ℝ) * ((r + 1 : ℕ) : ℝ) + ((s : ℕ) : ℝ) ^ 2) /
        (2 * ((r + s).factorial : ℝ)) := by
  rw [integral_alpha1_zero hr]
  have hsum1 :
      (∑ i ∈ Finset.Icc (r - 1) (r + s - 1), ((1 : ℤ) : ℝ) ^ (i + 1 - r)) =
        ((s + 1 : ℕ) : ℝ) := by
    simp only [Int.cast_one, one_pow, Finset.sum_const, Nat.card_Icc, nsmul_eq_mul, mul_one]
    congr 1
    omega
  have hsum2 :
      (∑ i ∈ Finset.Icc r (r + s - 1), ((1 : ℤ) : ℝ) ^ (i - r)) = ((s : ℕ) : ℝ) := by
    simp only [Int.cast_one, one_pow, Finset.sum_const, Nat.card_Icc, nsmul_eq_mul, mul_one]
    congr 1
    omega
  rw [hsum1, hsum2]
  push_cast
  ring

/-- Closed-form integral `∫₀¹ (α₀'(L₀; E, t) / 2) dt = -1 / (2 (r + s)!)`
for `1 ≤ r` and `a = 1`. -/
theorem lemma_slope_invariants_iii {r s : ℕ} (hr : 1 ≤ r) :
    (∫ t in (0 : ℝ)..1, deriv (alpha0 r s 1 0) t / 2) =
      -1 / (2 * ((r + s).factorial : ℝ)) := by
  rw [integral_half_deriv_alpha0_zero hr]
  have hsum1 :
      (∑ i ∈ Finset.Icc (r - 1) (r + s - 1), ((1 : ℤ) : ℝ) ^ (i + 1 - r)) =
        ((s + 1 : ℕ) : ℝ) := by
    simp only [Int.cast_one, one_pow, Finset.sum_const, Nat.card_Icc, nsmul_eq_mul, mul_one]
    congr 1
    omega
  have hsum2 :
      (∑ i ∈ Finset.Icc r (r + s - 1), ((1 : ℤ) : ℝ) ^ (i - r)) = ((s : ℕ) : ℝ) := by
    simp only [Int.cast_one, one_pow, Finset.sum_const, Nat.card_Icc, nsmul_eq_mul, mul_one]
    congr 1
    omega
  rw [hsum1, hsum2]
  push_cast
  ring

/-- Combined unit-interval integral formulas for `α₀`, `α₁`, and `α₀' / 2` when `1 ≤ r` and
`a = 1`. -/
theorem lemma_slope_invariants {r s : ℕ} (hr : 1 ≤ r) :
    (∫ t in (0 : ℝ)..1, alpha0 r s 1 0 t) =
        ((s + 1 : ℕ) : ℝ) / ((r + s + 1).factorial : ℝ) ∧
      (∫ t in (0 : ℝ)..1, alpha1 r s 1 0 t) =
        (((s + 1 : ℕ) : ℝ) * ((r + 1 : ℕ) : ℝ) + ((s : ℕ) : ℝ) ^ 2) /
          (2 * ((r + s).factorial : ℝ)) ∧
      (∫ t in (0 : ℝ)..1, deriv (alpha0 r s 1 0) t / 2) =
        -1 / (2 * ((r + s).factorial : ℝ)) :=
  ⟨lemma_slope_invariants_i r s, lemma_slope_invariants_ii hr, lemma_slope_invariants_iii hr⟩

/-! ## Exact Slope Cancellation and Seshadri Slope Semistability -/

/-- Closed-form formula for the slope along `E` at threshold `c = 1` when `1 ≤ r` and `a = 1`:
`μ₁(L₀; E) = ((r + s + 1) / 2) * ((r + 1) + (s² - 1) / (s + 1))`. -/
theorem slopeMuAlong_one_zero {r s : ℕ} (hr : 1 ≤ r) :
    slopeMuAlong r s 1 0 1 =
      (((r + s + 1 : ℕ) : ℝ) / 2) *
        (((r + 1 : ℕ) : ℝ) + (((s : ℕ) : ℝ) ^ 2 - 1) / ((s + 1 : ℕ) : ℝ)) := by
  have hrs : 1 ≤ r + s := by omega
  rw [slopeMuAlong_def,
    intervalIntegral.integral_add (intervalIntegrable_alpha1 r s 1 0 0 1)
      ((intervalIntegrable_deriv_alpha0 hrs 1 0 0 1).div_const 2),
    lemma_slope_invariants_i, lemma_slope_invariants_ii hr, lemma_slope_invariants_iii hr]
  have hfac_nat : (r + s + 1).factorial = (r + s + 1) * (r + s).factorial :=
    Nat.factorial_succ (r + s)
  have hfac : ((r + s + 1).factorial : ℝ) = ((r + s + 1 : ℕ) : ℝ) * ((r + s).factorial : ℝ) := by
    exact_mod_cast hfac_nat
  have hfac_ne : ((r + s).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hs1_ne : ((s + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero s)
  rw [hfac]
  field_simp [hfac_ne, hs1_ne]
  ring

/-- Polynomial cancellation identity `(s + 1)(r + 1) + s² - (r + s)(s + 1) - 1 = 0`. -/
theorem slope_cancellation_identity (r s : ℕ) :
    ((s + 1 : ℕ) : ℝ) * ((r + 1 : ℕ) : ℝ) + ((s : ℕ) : ℝ) ^ 2 -
      ((r + s : ℕ) : ℝ) * ((s + 1 : ℕ) : ℝ) - 1 = 0 := by
  push_cast
  ring

/-- Exact vanishing of the Seshadri slope difference `μ₁(L₀; E) - μ(L₀) = 0` for `1 ≤ r` and
`a = 1`. -/
theorem theorem_seshadri_slope_key_eqn {r s : ℕ} (hr : 1 ≤ r) :
    slopeMuAlong r s 1 0 1 - slopeMu r s 1 0 = 0 := by
  rw [slopeMuAlong_one_zero hr, lemma_epsilon_zero_big_nef_slope hr]
  have hs1_ne : ((s + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero s)
  have hident := slope_cancellation_identity r s
  have hrew :
      (((r + s + 1 : ℕ) : ℝ) / 2) *
          (((r + 1 : ℕ) : ℝ) + (((s : ℕ) : ℝ) ^ 2 - 1) / ((s + 1 : ℕ) : ℝ)) -
        ((r + s + 1 : ℕ) : ℝ) * ((r + s : ℕ) : ℝ) / 2 =
      (((r + s + 1 : ℕ) : ℝ) / (2 * ((s + 1 : ℕ) : ℝ))) *
        (((s + 1 : ℕ) : ℝ) * ((r + 1 : ℕ) : ℝ) + ((s : ℕ) : ℝ) ^ 2 -
          ((r + s : ℕ) : ℝ) * ((s + 1 : ℕ) : ℝ) - 1) := by
    field_simp [hs1_ne]
    ring
  rw [hrew, hident, mul_zero]

/-- For `1 ≤ r` and `a = 1`, `L₀ = 𝒪_{ℙ(ℰ)}(1)` is Seshadri slope `K`-semistable along `E` at
threshold `c = 1`, and is not strictly Seshadri slope `K`-stable. -/
theorem theorem_seshadri_slope_semistable {r s : ℕ} (hr : 1 ≤ r) :
    IsSeshadriSlopeKSemistable r s 1 0 1 ∧ ¬ IsSeshadriSlopeKStable r s 1 0 1 := by
  have heq : slopeMuAlong r s 1 0 1 = slopeMu r s 1 0 :=
    sub_eq_zero.mp (theorem_seshadri_slope_key_eqn hr)
  rw [isSeshadriSlopeKSemistable_iff, isSeshadriSlopeKStable_iff, heq]
  exact ⟨le_rfl, lt_irrefl _⟩

/-! ## Vanishing Donaldson–Futaki Invariant and Numerical-Class Corollary -/

/-- The deformation to the normal cone Donaldson–Futaki invariant vanishes at `c = 1` for
`1 ≤ r` and `a = 1`. -/
theorem dncDonaldsonFutaki_one_zero {r s : ℕ} (hr : 1 ≤ r) :
    dncDonaldsonFutaki r s 1 0 1 = 0 := by
  have hrs : 1 ≤ r + s := by omega
  have hα0 : 0 < alpha0 r s 1 0 0 := alpha0_zero_pos le_rfl le_rfl zero_lt_one
  have hI0 : 0 < ∫ t in (0 : ℝ)..1, alpha0 r s 1 0 t := by
    simpa only [sub_zero] using
      integral_alpha0_pos (r := r) (s := s) (a := 1) (ε := 0) le_rfl le_rfl zero_lt_one
  exact (dncDonaldsonFutaki_eq_zero_iff hrs hα0 hI0).mpr (theorem_seshadri_slope_key_eqn hr)

/-- The deformation to the normal cone Paul–Tian Chow–Mumford degree vanishes at `c = 1` for
`1 ≤ r` and `a = 1`. -/
theorem dncCmDegree_one_zero {r s : ℕ} (hr : 1 ≤ r) :
    dncCmDegree r s 1 0 1 = 0 := by
  have hrs : 1 ≤ r + s := by omega
  have hα0 : 0 < alpha0 r s 1 0 0 := alpha0_zero_pos le_rfl le_rfl zero_lt_one
  have hI0 : 0 < ∫ t in (0 : ℝ)..1, alpha0 r s 1 0 t := by
    simpa only [sub_zero] using
      integral_alpha0_pos (r := r) (s := s) (a := 1) (ε := 0) le_rfl le_rfl zero_lt_one
  exact (dncCmDegree_eq_zero_iff hrs hα0 hI0).mpr (theorem_seshadri_slope_key_eqn hr)

/-- At the Seshadri nef threshold `c = ε(L₀; E) = 1`, the deformation to the normal cone test
configuration for `L₀ = 𝒪_{ℙ(ℰ)}(1)` along `E` has vanishing Donaldson–Futaki invariant. -/
theorem theorem_big_and_nef_blow_up_PP_n {r s : ℕ} (hr : 1 ≤ r) :
    dncDonaldsonFutaki r s 1 0 (seshadriNefThreshold nsClassM nsClassE) = 0 := by
  rw [seshadriNefThreshold_nsClassM_nsClassE]
  exact dncDonaldsonFutaki_one_zero hr

/-- Bundled scheme-level and numerical statement for the split projective bundle
`π : ℙ(𝒪_{ℙˢ}^{⊕ r} ⊕ 𝒪_{ℙˢ}(1)) → ℙˢ` over any commutative ring `R`: properness of `π`,
closed immersion of the exceptional subscheme, Picard relation `E · N = [𝒪_{ℙ(ℰ)}(1)]`,
Seshadri nef threshold `ε(M; E) = 1`, and vanishing of both the Donaldson–Futaki invariant and
the Paul–Tian Chow–Mumford degree. -/
theorem theorem_big_and_nef_blow_up_PP_n_bundle (R : Type u) [CommRing R] {r s : ℕ}
    (hr : 1 ≤ r) :
    IsProper (splitProjBundleToBase R r s 1) ∧
      IsClosedImmersion (exceptionalSubschemeι R r s 1) ∧
      exceptionalPicardClass R r s 1 * basePullbackPicardClass R r s 1 =
        LineBundleClass.mk (tautologicalLineBundle R r s 1) ∧
      seshadriNefThreshold nsClassM nsClassE = 1 ∧
      dncDonaldsonFutaki r s 1 0 (seshadriNefThreshold nsClassM nsClassE) = 0 ∧
      dncCmDegree r s 1 0 (seshadriNefThreshold nsClassM nsClassE) = 0 := by
  refine ⟨isProper_splitProjBundleToBase R r s 1,
    isClosedImmersion_exceptionalSubschemeι R r s 1, ?_,
    seshadriNefThreshold_nsClassM_nsClassE,
    theorem_big_and_nef_blow_up_PP_n hr, ?_⟩
  · rw [exceptionalPicardClass_mul_basePullbackPicardClass, tautologicalPicardClass_def]
  · rw [seshadriNefThreshold_nsClassM_nsClassE]
    exact dncCmDegree_one_zero hr

/-- At the level of numerical classes, for `1 ≤ r` and `a = 1`, the tautological class `M` is big
and nef with Seshadri nef threshold `1` along `E`, is Seshadri slope `K`-semistable with respect
to `E`, and is not strictly Seshadri slope `K`-stable. -/
theorem corollary_big_and_nef_blow_up_PP_n {r s : ℕ} (hr : 1 ≤ r) :
    nsClassM ∈ bundleNefCone ∧
      0 < topDegree ℝ r s 1 (classM ℝ r s 1 ^ (r + s)) ∧
      seshadriNefThreshold nsClassM nsClassE = 1 ∧
      IsSeshadriSlopeKSemistable r s 1 0 (seshadriNefThreshold nsClassM nsClassE) ∧
      ¬ IsSeshadriSlopeKStable r s 1 0 (seshadriNefThreshold nsClassM nsClassE) := by
  refine ⟨nsClassM_mem_bundleNefCone, topDegree_classM_pow_pos le_rfl,
    seshadriNefThreshold_nsClassM_nsClassE, ?_, ?_⟩
  · rw [seshadriNefThreshold_nsClassM_nsClassE]
    exact (theorem_seshadri_slope_semistable hr).1
  · rw [seshadriNefThreshold_nsClassM_nsClassE]
    exact (theorem_seshadri_slope_semistable hr).2

/-! ## Joint Non-Vacuity Witness and Compiled Source Discrepancy Counterexamples -/

/-- Joint non-vacuity witness on `Bl_{ℙ¹}(ℙ³) ≃ ℙ(𝒪_{ℙ¹}^{⊕ 2} ⊕ 𝒪_{ℙ¹}(1))` over `ℚ`
(`r = 2, s = 1, a = 1`), simultaneously realizing the scheme-theoretic bundle, its proper
projection and exceptional closed immersion, big-and-nef positivity of `M`, Seshadri nef
threshold `1`, vanishing Donaldson–Futaki invariant and Chow–Mumford degree, Seshadri slope
`K`-semistability, and failure of strict Seshadri slope `K`-stability. -/
theorem joint_nonvacuity_blow_up_P3_along_P1 :
    IsProper (splitProjBundleToBase ℚ 2 1 1) ∧
      IsClosedImmersion (exceptionalSubschemeι ℚ 2 1 1) ∧
      exceptionalPicardClass ℚ 2 1 1 * basePullbackPicardClass ℚ 2 1 1 =
        LineBundleClass.mk (tautologicalLineBundle ℚ 2 1 1) ∧
      nsClassM ∈ bundleNefCone ∧
      0 < topDegree ℝ 2 1 1 (classM ℝ 2 1 1 ^ 3) ∧
      seshadriNefThreshold nsClassM nsClassE = 1 ∧
      dncDonaldsonFutaki 2 1 1 0 1 = 0 ∧
      dncCmDegree 2 1 1 0 1 = 0 ∧
      IsSeshadriSlopeKSemistable 2 1 1 0 1 ∧
      ¬ IsSeshadriSlopeKStable 2 1 1 0 1 := by
  have hr : (1 : ℕ) ≤ 2 := by omega
  have hbundle := theorem_big_and_nef_blow_up_PP_n_bundle ℚ (r := 2) (s := 1) hr
  have hcor := corollary_big_and_nef_blow_up_PP_n (r := 2) (s := 1) hr
  rw [seshadriNefThreshold_nsClassM_nsClassE] at hbundle hcor
  exact ⟨hbundle.1, hbundle.2.1, hbundle.2.2.1, hcor.1, hcor.2.1,
    seshadriNefThreshold_nsClassM_nsClassE,
    hbundle.2.2.2.2.1, hbundle.2.2.2.2.2, hcor.2.2.2.1, hcor.2.2.2.2⟩

/-- Counterexample showing that replacing `α₁(t)` by `α₀(t)` in the numerator of `μ₁(L₀; E)` is
false under the standing assumptions `r, s, a ∈ ℤ_{>0}`: for `r = 1, s = 1, a = 1`, the misprinted
quotient evaluates to `1 / 4`, whereas `μ₁(L₀; E) = 3`. -/
theorem erratum_eq_big_nef_slope_counterexample :
    ((∫ t in (0 : ℝ)..1, (alpha0 1 1 1 0 t + deriv (alpha0 1 1 1 0) t / 2)) /
        (∫ t in (0 : ℝ)..1, alpha0 1 1 1 0 t)) = 1 / 4 ∧
      slopeMuAlong 1 1 1 0 1 = 3 ∧
      ((∫ t in (0 : ℝ)..1, (alpha0 1 1 1 0 t + deriv (alpha0 1 1 1 0) t / 2)) /
        (∫ t in (0 : ℝ)..1, alpha0 1 1 1 0 t)) ≠ slopeMuAlong 1 1 1 0 1 := by
  have hI0 : (∫ t in (0 : ℝ)..1, alpha0 1 1 1 0 t) = 1 / 3 := by
    rw [lemma_slope_invariants_i]
    norm_num [Nat.factorial]
  have hI0' : (∫ t in (0 : ℝ)..1, deriv (alpha0 1 1 1 0) t / 2) = -1 / 4 := by
    rw [lemma_slope_invariants_iii (by omega)]
    norm_num [Nat.factorial]
  have hmisprint :
      ((∫ t in (0 : ℝ)..1, (alpha0 1 1 1 0 t + deriv (alpha0 1 1 1 0) t / 2)) /
          (∫ t in (0 : ℝ)..1, alpha0 1 1 1 0 t)) = 1 / 4 := by
    rw [intervalIntegral.integral_add (intervalIntegrable_alpha0 1 1 1 0 0 1)
        ((intervalIntegrable_deriv_alpha0 (by omega) 1 0 0 1).div_const 2),
      hI0, hI0']
    norm_num
  have hmu : slopeMuAlong 1 1 1 0 1 = 3 := by
    rw [slopeMuAlong_one_zero (by omega)]
    norm_num
  refine ⟨hmisprint, hmu, ?_⟩
  rw [hmisprint, hmu]
  norm_num

/-- Counterexample showing that for all `1 ≤ r`, the projective bundle
`ℙ(𝒪_{ℙˢ}^{⊕ r} ⊕ 𝒪_{ℙˢ}(1))` has dimension `r + s ≠ s` (matching `Bl_{ℙ^{r-1}}(ℙ^{r+s})`,
not `Bl_{ℙ^{r-1}}(ℙˢ)`): the `s`-th power `Mˢ` has zero top degree while `M^(r + s)` has strictly
positive top degree; in particular at `r = 2, s = 1`, the dimension is `3 ≠ 1`. -/
theorem erratum_blow_up_dim_counterexample {r s : ℕ} (hr : 1 ≤ r) :
    r + s ≠ s ∧
      topDegree ℝ r s 1 (classM ℝ r s 1 ^ s) = 0 ∧
      0 < topDegree ℝ r s 1 (classM ℝ r s 1 ^ (r + s)) ∧
      ((2 : ℕ) + 1 = 3 ∧ (2 : ℕ) + 1 ≠ 1) := by
  refine ⟨by omega, ?_, topDegree_classM_pow_pos le_rfl, ⟨rfl, by omega⟩⟩
  have hmul : classM ℝ r s 1 ^ s = classM ℝ r s 1 ^ s * classN ℝ r s 1 ^ 0 := by
    rw [pow_zero, mul_one]
  rw [hmul]
  rcases lt_or_ge s r with hlt | hge
  · exact topDegree_classM_pow_mul_classN_pow_of_lt ℝ r s 1 hlt
  · rw [topDegree_classM_pow_mul_classN_pow ℝ r s 1 hge,
      ite_eq_right_iff.mpr fun h ↦ by omega]

end Papers.arxiv_2609_12319
