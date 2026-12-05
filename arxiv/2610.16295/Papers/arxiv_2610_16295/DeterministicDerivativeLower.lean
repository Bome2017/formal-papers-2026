module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Huanjian Zhou, Taiji Suzuki, "On the
   Complexity of Finding Stationary Points of p-th Order Hölder Smooth Functions in One
   Dimension", arXiv:2610.16295 (v1), https://arxiv.org/abs/2610.16295. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2610_16295.Defs
public import Papers.arxiv_2610_16295.Mollifier
public import Papers.arxiv_2610_16295.QueryProg

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Support
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Deterministic Derivative-Only Query Lower Bound

This module formalizes the deterministic derivative-only query complexity lower bound under
standard Lean axioms from Section 4 and Appendix C (`lmm:derivative-hard-family` and
`thm:deterministic-derivative-jet-lower`) of Huanjian Zhou and Taiji Suzuki, *On the Complexity
of Finding Stationary Points of $p$-th Order Hölder Smooth Functions in One Dimension*
(`arXiv:2610.16295v1`, `arxiv.tex`).

## Main declarations

- `detHardMConst`, `detHardK`, `detHardStep`: mollifier `L¹` derivative bound `M_p`, scaling
  constant `K_{p,β}`, and step length `h`.
- `detHardSet`, `mollifierPhiScaled`, `detHardPsi`, `detHardFun`: neighborhood union `E_S`,
  rescaled smooth mollifier `φ_h`, convolved bump `ψ_S = 1_{E_S} * φ_h`, and hard-instance
  objective `f_S(x) = Δ - 2 * ε * ∫ t in 0..x, ψ_S(t)`.
- `detHardFamily_properties` and `detHardFamily_properties_Icc`: `C^∞` smoothness, monotonicity,
  boundedness below, initial value gap bound `≤ 4 * ε * h * |S|`, simultaneous Hölder membership
  `MemHolderSmoothClass`, origin slope `f_S'(0) = -2 * ε`, and flat derivative jet responses on
  `(s - h / 2, s + h / 2)` for every `s ∈ S`.
- `deterministic_derivative_lower_bound_general`,
  `deterministic_derivative_lower_bound_general_toReal`,
  `deterministic_derivative_lower_bound`, and
  `deterministic_derivative_lower_bound_toReal`: deterministic query complexity lower bounds
  against `oracle1ToP p` and `oracle1`.

## Source correspondence

- `arxiv.tex`:
  - Section 4.1 Hard Family (lines 1063–1099): `detHardMConst`, `detHardK`, `detHardStep`,
    `detHardSet`, `mollifierPhiScaled`, `detHardPsi`, `detHardFun`.
  - Section 4.2 Lemma `lmm:derivative-hard-family` (lines 1104–1120) and Appendix C.1
    (lines 2077–2187): `detHardFamily_properties`, `detHardFamily_properties_Icc`.
  - Section 4 Theorem `thm:deterministic-derivative-jet-lower` (lines 1031–1049) and Appendix C.2
    (lines 2191–2258): `deterministic_derivative_lower_bound_general`,
    `deterministic_derivative_lower_bound`.

## Formalization Notes

None.
-/

public section

open MeasureTheory Set Filter
open scoped ContDiff Topology

namespace Papers.arxiv_2610_16295

/-! ### Part 1: Scaling Constants, Neighborhood Set, and Rescaled Mollifier -/

section ScalingAndKernel

/-- Uniform `L¹` derivative bound `M_p ≥ 1` on `iteratedDeriv k mollifierPhi` for `0 ≤ k ≤ p`. -/
noncomputable def detHardMConst (p : ℕ) : ℝ :=
  (exists_mollifierPhi_L1_bound p).choose

/-- Definitional unfolding of `detHardMConst`. -/
theorem detHardMConst_def (p : ℕ) :
    detHardMConst p = (exists_mollifierPhi_L1_bound p).choose := by rfl

/-- The mollifier `L¹` derivative bound `detHardMConst p` is at least `1` and bounds all
derivatives of `mollifierPhi` up to order `p` in `L¹(ℝ)`. -/
theorem detHardMConst_spec (p : ℕ) :
    1 ≤ detHardMConst p ∧ ∀ k ≤ p, (∫ t, |iteratedDeriv k mollifierPhi t|) ≤ detHardMConst p :=
  (exists_mollifierPhi_L1_bound p).choose_spec

private lemma detHardMConst_pos (p : ℕ) : 0 < detHardMConst p :=
  lt_of_lt_of_le zero_lt_one (detHardMConst_spec p).1

/-- Smoothness-adapted scaling factor
`K_{p,ℐ,β} := max 1 (max_{r ∈ ℐ} (4 * M_p)^{1 / (ν_r - 1)})` (defaulting to `1` when `ℐ = ∅`). -/
noncomputable def detHardK (p : ℕ) (ℐ : Finset ℕ) (β : ℕ → ℝ) : ℝ :=
  if hℐ : ℐ.Nonempty then
    max 1 (ℐ.sup' hℐ fun r ↦ (4 * detHardMConst p) ^ (1 / (nu β r - 1)))
  else 1

/-- Definitional unfolding of `detHardK`. -/
theorem detHardK_def (p : ℕ) (ℐ : Finset ℕ) (β : ℕ → ℝ) :
    detHardK p ℐ β =
      if hℐ : ℐ.Nonempty then
        max 1 (ℐ.sup' hℐ fun r ↦ (4 * detHardMConst p) ^ (1 / (nu β r - 1)))
      else 1 := by rfl

/-- Evaluation of `detHardK` on a nonempty active index set `ℐ`. -/
@[simp, grind =]
theorem detHardK_of_nonempty (p : ℕ) {ℐ : Finset ℕ} (hℐ : ℐ.Nonempty) (β : ℕ → ℝ) :
    detHardK p ℐ β = max 1 (ℐ.sup' hℐ fun r ↦ (4 * detHardMConst p) ^ (1 / (nu β r - 1))) := by
  simp [detHardK_def, hℐ]

/-- Evaluation of `detHardK` on the empty index set. -/
@[simp, grind =]
theorem detHardK_empty (p : ℕ) (β : ℕ → ℝ) : detHardK p ∅ β = 1 := by simp [detHardK_def]

/-- The scaling constant `detHardK p ℐ β` is always at least `1`. -/
theorem one_le_detHardK (p : ℕ) (ℐ : Finset ℕ) (β : ℕ → ℝ) : 1 ≤ detHardK p ℐ β := by
  rw [detHardK_def]; split_ifs; exacts [le_max_left 1 _, le_rfl]

private lemma detHardK_pos (p : ℕ) (ℐ : Finset ℕ) (β : ℕ → ℝ) : 0 < detHardK p ℐ β :=
  lt_of_lt_of_le zero_lt_one (one_le_detHardK p ℐ β)

/-- Key lower bound `4 * M_p ≤ K_{p,ℐ,β} ^ (ν_r - 1)` for `r ∈ ℐ` with `1 ≤ r` and `0 < β r`. -/
theorem four_mul_detHardMConst_le_detHardK_rpow (p : ℕ) {ℐ : Finset ℕ} {β : ℕ → ℝ} {r : ℕ}
    (hr : r ∈ ℐ) (hr1 : 1 ≤ r) (hβ0 : 0 < β r) :
    4 * detHardMConst p ≤ (detHardK p ℐ β) ^ (nu β r - 1) := by
  have hν : 0 < nu β r - 1 := sub_pos.mpr (one_lt_nu hr1 hβ0)
  have hM0 : 0 < detHardMConst p := detHardMConst_pos p
  have h4M : 0 ≤ 4 * detHardMConst p := by positivity
  have hbase : (4 * detHardMConst p) ^ (1 / (nu β r - 1)) ≤ detHardK p ℐ β := by
    rw [detHardK_of_nonempty p ⟨r, hr⟩ β]
    exact (Finset.le_sup' (fun j ↦ (4 * detHardMConst p) ^ (1 / (nu β j - 1))) hr).trans
      (le_max_right 1 _)
  have hpow := Real.rpow_le_rpow (Real.rpow_nonneg h4M _) hbase hν.le
  rwa [← Real.rpow_mul h4M, one_div_mul_cancel hν.ne', Real.rpow_one] at hpow

/-- Hard-family step length `h := K_{p,ℐ,β} * max_{r ∈ ℐ} (ε / L_r)^{1 / (ν_r - 1)}`. -/
noncomputable def detHardStep (p : ℕ) (ℐ : Finset ℕ) (β L : ℕ → ℝ) (ε : ℝ) : ℝ :=
  if hℐ : ℐ.Nonempty then
    detHardK p ℐ β * ℐ.sup' hℐ fun r ↦ (ε / L r) ^ (1 / (nu β r - 1))
  else detHardK p ℐ β

/-- Definitional unfolding of `detHardStep`. -/
theorem detHardStep_def (p : ℕ) (ℐ : Finset ℕ) (β L : ℕ → ℝ) (ε : ℝ) :
    detHardStep p ℐ β L ε =
      if hℐ : ℐ.Nonempty then
        detHardK p ℐ β * ℐ.sup' hℐ fun r ↦ (ε / L r) ^ (1 / (nu β r - 1))
      else detHardK p ℐ β := by rfl

/-- Evaluation of `detHardStep` on a nonempty active index set `ℐ`. -/
@[simp, grind =]
theorem detHardStep_of_nonempty (p : ℕ) {ℐ : Finset ℕ} (hℐ : ℐ.Nonempty) (β L : ℕ → ℝ)
    (ε : ℝ) :
    detHardStep p ℐ β L ε =
      detHardK p ℐ β * ℐ.sup' hℐ fun r ↦ (ε / L r) ^ (1 / (nu β r - 1)) := by
  simp [detHardStep_def, hℐ]

/-- Evaluation of `detHardStep` on the empty index set. -/
@[simp, grind =]
theorem detHardStep_empty (p : ℕ) (β L : ℕ → ℝ) (ε : ℝ) :
    detHardStep p ∅ β L ε = detHardK p ∅ β := by simp [detHardStep_def]

/-- Positivity of `detHardStep` for nonempty `ℐ` when `L r > 0` on `ℐ` and `ε > 0`. -/
theorem detHardStep_pos (p : ℕ) {ℐ : Finset ℕ} (hℐ : ℐ.Nonempty) (β : ℕ → ℝ) {L : ℕ → ℝ}
    (hL : ∀ r ∈ ℐ, 0 < L r) {ε : ℝ} (hε : 0 < ε) :
    0 < detHardStep p ℐ β L ε := by
  rw [detHardStep_of_nonempty p hℐ β L ε]
  obtain ⟨r₀, hr₀⟩ := hℐ
  exact mul_pos (detHardK_pos p ℐ β) (lt_of_lt_of_le
    (Real.rpow_pos_of_pos (div_pos hε (hL r₀ hr₀)) _)
    (Finset.le_sup' (fun r ↦ (ε / L r) ^ (1 / (nu β r - 1))) hr₀))

/-- Union of radius-`h` closed intervals `E_S := ⋃ s ∈ S, [s - h, s + h]` around `S ⊂ ℝ`. -/
def detHardSet (S : Finset ℝ) (h : ℝ) : Set ℝ :=
  ⋃ s ∈ S, Set.Icc (s - h) (s + h)

/-- Definitional unfolding of `detHardSet`. -/
theorem detHardSet_def (S : Finset ℝ) (h : ℝ) :
    detHardSet S h = ⋃ s ∈ S, Set.Icc (s - h) (s + h) := by rfl

/-- Membership characterization for `detHardSet`. -/
@[simp, grind =]
theorem mem_detHardSet_iff {S : Finset ℝ} {h x : ℝ} :
    x ∈ detHardSet S h ↔ ∃ s ∈ S, s - h ≤ x ∧ x ≤ s + h := by
  simp only [detHardSet_def, Set.mem_iUnion, Set.mem_Icc, exists_prop]

private lemma isCompact_detHardSet (S : Finset ℝ) (h : ℝ) : IsCompact (detHardSet S h) :=
  S.isCompact_biUnion fun _ _ ↦ isCompact_Icc

private lemma measurableSet_detHardSet (S : Finset ℝ) (h : ℝ) : MeasurableSet (detHardSet S h) :=
  (isCompact_detHardSet S h).isClosed.measurableSet

/-- For `0 ≤ h`, the real Lebesgue measure of `detHardSet S h` is at most `2 * h * S.card`. -/
theorem volume_real_detHardSet_le (S : Finset ℝ) {h : ℝ} (hh : 0 ≤ h) :
    volume.real (detHardSet S h) ≤ 2 * h * (S.card : ℝ) := by
  have hvol : volume (detHardSet S h) ≤ ENNReal.ofReal (2 * h * (S.card : ℝ)) := by
    calc volume (detHardSet S h)
        ≤ ∑ s ∈ S, volume (Set.Icc (s - h) (s + h)) := measure_biUnion_finset_le S _
      _ = ∑ _s ∈ S, ENNReal.ofReal (2 * h) := Finset.sum_congr rfl fun s _ ↦ by
          rw [Real.volume_Icc, show (s + h) - (s - h) = 2 * h by ring]
      _ = (S.card : ENNReal) * ENNReal.ofReal (2 * h) := by simp
      _ = ENNReal.ofReal (2 * h * (S.card : ℝ)) := by
          rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _), mul_comm]
  rw [measureReal_def]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hvol).trans
    (ENNReal.toReal_ofReal (by positivity)).le

/-- Rescaled smooth mollifier kernel `φ_h(t) := h⁻¹ * φ(t / h)`. -/
noncomputable def mollifierPhiScaled (h t : ℝ) : ℝ :=
  h⁻¹ * mollifierPhi (t / h)

/-- Definitional unfolding of `mollifierPhiScaled`. -/
theorem mollifierPhiScaled_def (h : ℝ) :
    mollifierPhiScaled h = fun t ↦ h⁻¹ * mollifierPhi (t / h) := by rfl

/-- Pointwise evaluation of `mollifierPhiScaled`. -/
@[simp, grind =]
theorem mollifierPhiScaled_apply (h t : ℝ) :
    mollifierPhiScaled h t = h⁻¹ * mollifierPhi (t / h) := by rfl

/-- `mollifierPhiScaled h` is `C^∞` on `ℝ` for every `h : ℝ`. -/
theorem contDiff_mollifierPhiScaled (h : ℝ) : ContDiff ℝ ∞ (mollifierPhiScaled h) := by
  have heq : mollifierPhiScaled h = fun t ↦ h⁻¹ * mollifierPhi (h⁻¹ * t) := by
    ext t; simp [mollifierPhiScaled_apply, div_eq_inv_mul]
  rw [heq]
  exact contDiff_const.mul (contDiff_mollifierPhi.comp (contDiff_const.mul contDiff_id))

/-- `mollifierPhiScaled h` is nonnegative whenever `0 ≤ h`. -/
theorem mollifierPhiScaled_nonneg {h : ℝ} (hh : 0 ≤ h) (t : ℝ) :
    0 ≤ mollifierPhiScaled h t :=
  mul_nonneg (inv_nonneg.mpr hh) (mollifierPhi_nonneg (t / h))

private lemma mollifierPhiScaled_eq_zero_of_ge {h t : ℝ} (hh : 0 < h) (ht : h / 2 ≤ |t|) :
    mollifierPhiScaled h t = 0 := by
  rw [mollifierPhiScaled_apply, mollifierPhi_eq_zero_of_abs_ge_half, mul_zero]
  rw [abs_div, abs_of_pos hh]
  exact (div_le_div_iff₀ (by norm_num) hh).mpr (by linarith)

private lemma hasCompactSupport_mollifierPhiScaled (h : ℝ) :
    HasCompactSupport (mollifierPhiScaled h) := by
  refine (isCompact_Icc : IsCompact (Set.Icc (-(|h| / 2)) (|h| / 2))).of_isClosed_subset
    (isClosed_tsupport _) (closure_minimal ?_ isClosed_Icc)
  intro t ht
  rw [Function.mem_support, mollifierPhiScaled_apply] at ht
  by_cases hh0 : h = 0
  · subst hh0; simp at ht
  · have hphi_ne : mollifierPhi (t / h) ≠ 0 := right_ne_zero_of_mul ht
    have hlt : |t / h| < 1 / 2 := by
      by_contra hge
      exact hphi_ne (mollifierPhi_eq_zero_of_abs_ge_half (not_lt.mp hge))
    rw [abs_div] at hlt
    have htle : |t| ≤ |h| / 2 := by
      have := (div_lt_div_iff₀ (abs_pos.mpr hh0) (by norm_num : (0 : ℝ) < 2)).mp hlt
      linarith
    exact abs_le.mp htle

private lemma integrable_mollifierPhiScaled (h : ℝ) : Integrable (mollifierPhiScaled h) :=
  (contDiff_mollifierPhiScaled h).continuous.integrable_of_hasCompactSupport
    (hasCompactSupport_mollifierPhiScaled h)

/-- For `0 < h`, `mollifierPhiScaled h` integrates to `1` on `ℝ`. -/
theorem integral_mollifierPhiScaled {h : ℝ} (hh : 0 < h) :
    ∫ t, mollifierPhiScaled h t = 1 := by
  calc ∫ t, mollifierPhiScaled h t
      = h⁻¹ * ∫ t, mollifierPhi (t / h) := integral_const_mul _ _
    _ = h⁻¹ * (|h| • ∫ u, mollifierPhi u) := by rw [Measure.integral_comp_div mollifierPhi h]
    _ = h⁻¹ * (h * 1) := by rw [abs_of_pos hh, smul_eq_mul, integral_mollifierPhi]
    _ = 1 := by field_simp [hh.ne']

/-- Exact derivative scaling formula for `mollifierPhiScaled h`. -/
theorem iteratedDeriv_mollifierPhiScaled (k : ℕ) (h t : ℝ) :
    iteratedDeriv k (mollifierPhiScaled h) t =
      iteratedDeriv k mollifierPhi (t / h) / h ^ (k + 1) := by
  have heq : mollifierPhiScaled h = fun x ↦ h⁻¹ * mollifierPhi (h⁻¹ * x) := by
    ext x; simp [mollifierPhiScaled_apply, div_eq_inv_mul]
  rw [heq, iteratedDeriv_const_mul_field,
    congrFun (iteratedDeriv_comp_const_mul (contDiff_mollifierPhi.of_le (by simp)) h⁻¹) t,
    show h⁻¹ * t = t / h by ring, pow_succ', inv_pow]
  ring

/-- For `0 < h` and `k ≤ p`, `∫ t, |iteratedDeriv k (mollifierPhiScaled h) t|` is at most
`detHardMConst p / h ^ k`. -/
theorem integral_abs_iteratedDeriv_mollifierPhiScaled_le (p : ℕ) {h : ℝ} (hh : 0 < h) {k : ℕ}
    (hk : k ≤ p) :
    (∫ t, |iteratedDeriv k (mollifierPhiScaled h) t|) ≤ detHardMConst p / h ^ k := by
  have hpow_pos : 0 < h ^ (k + 1) := pow_pos hh (k + 1)
  have hfun : (fun t ↦ |iteratedDeriv k (mollifierPhiScaled h) t|) =
      fun t ↦ (h ^ (k + 1))⁻¹ * |iteratedDeriv k mollifierPhi (t / h)| := by
    ext t
    rw [iteratedDeriv_mollifierPhiScaled, abs_div, abs_of_pos hpow_pos, div_eq_inv_mul]
  have hscale : (∫ t, |iteratedDeriv k (mollifierPhiScaled h) t|) =
      (∫ u, |iteratedDeriv k mollifierPhi u|) / h ^ k := by
    rw [hfun, integral_const_mul,
      Measure.integral_comp_div (fun u ↦ |iteratedDeriv k mollifierPhi u|) h,
      abs_of_pos hh, smul_eq_mul, pow_succ]
    field_simp [hh.ne']
  rw [hscale]
  exact div_le_div_of_nonneg_right ((detHardMConst_spec p).2 k hk) (pow_nonneg hh.le k)

end ScalingAndKernel

/-! ### Part 2: Convolved Indicator Bump `detHardPsi` -/

section ConvolvedBump

/-- Convolved indicator bump `ψ_S(x) := (1_{E_S} * φ_h)(x) = ∫ u in E_S, φ_h(x - u)`. -/
noncomputable def detHardPsi (S : Finset ℝ) (h x : ℝ) : ℝ :=
  ∫ u in detHardSet S h, mollifierPhiScaled h (x - u)

/-- Definitional unfolding of `detHardPsi`. -/
theorem detHardPsi_def (S : Finset ℝ) (h : ℝ) :
    detHardPsi S h = fun x ↦ ∫ u in detHardSet S h, mollifierPhiScaled h (x - u) := by rfl

/-- Pointwise evaluation of `detHardPsi`. -/
@[simp, grind =]
theorem detHardPsi_apply (S : Finset ℝ) (h x : ℝ) :
    detHardPsi S h x = ∫ u in detHardSet S h, mollifierPhiScaled h (x - u) := by rfl

private lemma exists_norm_bound_of_hasCompactSupport {g : ℝ → ℝ} (hg : Continuous g)
    (hsupp : HasCompactSupport g) : ∃ B : ℝ, ∀ t, ‖g t‖ ≤ B := by
  obtain ⟨B, hB⟩ := hsupp.exists_bound_of_continuousOn hg.continuousOn
  refine ⟨max 0 B, fun t ↦ ?_⟩
  by_cases ht : t ∈ tsupport g
  · exact (hB t ht).trans (le_max_right 0 B)
  · rw [Function.notMem_support.mp fun hmem ↦ ht (subset_tsupport g hmem), norm_zero]
    exact le_max_left 0 B

private lemma hasDerivAt_setIntegral_sub {E : Set ℝ} (hE : IsCompact E) {g : ℝ → ℝ}
    (hg : ContDiff ℝ ∞ g) (hsupp : HasCompactSupport g) (x₀ : ℝ) :
    HasDerivAt (fun x ↦ ∫ u in E, g (x - u)) (∫ u in E, deriv g (x₀ - u)) x₀ := by
  have hg' : ContDiff ℝ ∞ (deriv g) := (contDiff_infty_iff_deriv.mp hg).2
  obtain ⟨B, hB⟩ := exists_norm_bound_of_hasCompactSupport hg'.continuous hsupp.deriv
  have hcont_sub : Continuous (fun u : ℝ ↦ g (x₀ - u)) :=
    hg.continuous.comp (continuous_const.sub continuous_id)
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume.restrict E) (s := Set.univ) (x₀ := x₀)
    (F := fun x u ↦ g (x - u)) (F' := fun x u ↦ deriv g (x - u)) (bound := fun _ ↦ B)
    Filter.univ_mem
    (Filter.Eventually.of_forall fun x ↦
      (hg.continuous.comp (continuous_const.sub continuous_id)).aestronglyMeasurable)
    (hcont_sub.continuousOn.integrableOn_compact hE)
    ((hg'.continuous.comp (continuous_const.sub continuous_id)).aestronglyMeasurable)
    (Filter.Eventually.of_forall fun u x _ ↦ hB (x - u))
    (integrableOn_const (hs := hE.measure_lt_top.ne))
    (Filter.Eventually.of_forall fun u x _ ↦ by
      simpa [Function.comp_def, one_smul] using
        (hg.differentiable (by simp) (x - u)).hasDerivAt.scomp x
          ((hasDerivAt_id x).sub_const u))).2

private lemma deriv_setIntegral_sub {E : Set ℝ} (hE : IsCompact E) {g : ℝ → ℝ}
    (hg : ContDiff ℝ ∞ g) (hsupp : HasCompactSupport g) :
    deriv (fun x ↦ ∫ u in E, g (x - u)) = fun x ↦ ∫ u in E, deriv g (x - u) :=
  funext fun x ↦ (hasDerivAt_setIntegral_sub hE hg hsupp x).deriv

private lemma contDiff_nat_setIntegral_sub {E : Set ℝ} (hE : IsCompact E) :
    ∀ (n : ℕ) {g : ℝ → ℝ}, ContDiff ℝ ∞ g → HasCompactSupport g →
      ContDiff ℝ n (fun x ↦ ∫ u in E, g (x - u))
  | 0, g, hg, hsupp =>
    contDiff_zero.mpr (Differentiable.continuous fun x ↦
      (hasDerivAt_setIntegral_sub hE hg hsupp x).differentiableAt)
  | n + 1, g, hg, hsupp => by
    rw [Nat.cast_succ, contDiff_succ_iff_deriv]
    refine ⟨fun x ↦ (hasDerivAt_setIntegral_sub hE hg hsupp x).differentiableAt, by simp, ?_⟩
    rw [deriv_setIntegral_sub hE hg hsupp]
    exact contDiff_nat_setIntegral_sub hE n (contDiff_infty_iff_deriv.mp hg).2 hsupp.deriv

private lemma iteratedDeriv_setIntegral_sub {E : Set ℝ} (hE : IsCompact E) :
    ∀ (k : ℕ) {g : ℝ → ℝ}, ContDiff ℝ ∞ g → HasCompactSupport g → ∀ x : ℝ,
      iteratedDeriv k (fun y ↦ ∫ u in E, g (y - u)) x = ∫ u in E, iteratedDeriv k g (x - u)
  | 0, _, _, _, _ => by simp
  | k + 1, g, hg, hsupp, x => by
    rw [iteratedDeriv_succ', deriv_setIntegral_sub hE hg hsupp,
      iteratedDeriv_setIntegral_sub hE k (contDiff_infty_iff_deriv.mp hg).2 hsupp.deriv x]
    simp only [iteratedDeriv_succ']

/-- `detHardPsi S h` is `C^∞` on `ℝ`. -/
theorem contDiff_detHardPsi (S : Finset ℝ) (h : ℝ) : ContDiff ℝ ∞ (detHardPsi S h) :=
  contDiff_infty.mpr fun n ↦
    contDiff_nat_setIntegral_sub (isCompact_detHardSet S h) n
      (contDiff_mollifierPhiScaled h) (hasCompactSupport_mollifierPhiScaled h)

/-- Differentiation under the integral sign for all iterated derivatives of `detHardPsi S h`. -/
theorem iteratedDeriv_detHardPsi (S : Finset ℝ) (h : ℝ) (k : ℕ) (x : ℝ) :
    iteratedDeriv k (detHardPsi S h) x =
      ∫ u in detHardSet S h, iteratedDeriv k (mollifierPhiScaled h) (x - u) :=
  iteratedDeriv_setIntegral_sub (isCompact_detHardSet S h) k
    (contDiff_mollifierPhiScaled h) (hasCompactSupport_mollifierPhiScaled h) x

private lemma integral_sub_left_real (φ : ℝ → ℝ) (x : ℝ) :
    (∫ t : ℝ, φ (x - t)) = ∫ u : ℝ, φ u := by
  have h1 : (fun t : ℝ ↦ φ (x - t)) = fun t : ℝ ↦ φ (x + (-1 : ℝ) * t) := by ext t; ring_nf
  rw [h1, Measure.integral_comp_mul_left (fun y ↦ φ (x + y)) (-1)]
  norm_num [integral_add_left_eq_self]

private lemma setIntegral_sub_eq_integral_indicator_mul {E : Set ℝ} (hE : MeasurableSet E)
    (g : ℝ → ℝ) (x : ℝ) :
    (∫ u in E, g (x - u)) = ∫ t, E.indicator (fun _ ↦ (1 : ℝ)) (x - t) * g t := by
  calc ∫ u in E, g (x - u)
      = ∫ u, E.indicator (fun u ↦ g (x - u)) u := (integral_indicator hE).symm
    _ = ∫ t, E.indicator (fun u ↦ g (x - u)) (x - t) :=
        (integral_sub_left_real (fun u ↦ E.indicator (fun u ↦ g (x - u)) u) x).symm
    _ = ∫ t, E.indicator (fun _ ↦ (1 : ℝ)) (x - t) * g t := by
        refine congrArg (integral volume) (funext fun t ↦ ?_)
        by_cases ht : x - t ∈ E <;> simp [ht]

private lemma integrable_indicator_sub_mul {E : Set ℝ} (hE : MeasurableSet E) {g : ℝ → ℝ}
    (hg : Integrable g) (x : ℝ) :
    Integrable (fun t ↦ E.indicator (fun _ ↦ (1 : ℝ)) (x - t) * g t) := by
  have hmeas : Measurable (fun t ↦ E.indicator (fun _ ↦ (1 : ℝ)) (x - t)) :=
    (measurable_const.indicator hE).comp (measurable_const.sub measurable_id)
  refine Integrable.mono' hg.norm (hmeas.aestronglyMeasurable.mul hg.aestronglyMeasurable) ?_
  filter_upwards with t
  rw [norm_mul]
  by_cases ht : x - t ∈ E <;> simp [ht]

/-- For `0 < h`, `detHardPsi S h` takes values in `[0, 1]` everywhere on `ℝ`. -/
theorem detHardPsi_mem_Icc (S : Finset ℝ) {h : ℝ} (hh : 0 < h) (x : ℝ) :
    detHardPsi S h x ∈ Set.Icc (0 : ℝ) 1 := by
  refine ⟨setIntegral_nonneg (measurableSet_detHardSet S h) fun u _ ↦
    mollifierPhiScaled_nonneg hh.le (x - u), ?_⟩
  have hmeas := measurableSet_detHardSet S h
  rw [detHardPsi_apply, setIntegral_sub_eq_integral_indicator_mul hmeas]
  conv_rhs => rw [← integral_mollifierPhiScaled hh]
  refine integral_mono
    (integrable_indicator_sub_mul hmeas (integrable_mollifierPhiScaled h) x)
    (integrable_mollifierPhiScaled h) fun t ↦ ?_
  by_cases ht : x - t ∈ detHardSet S h
  · simp [Set.indicator_of_mem ht]
  · simp only [Set.indicator_of_notMem ht, zero_mul]
    exact mollifierPhiScaled_nonneg hh.le t

private lemma detHardPsi_nonneg (S : Finset ℝ) {h : ℝ} (hh : 0 ≤ h) (x : ℝ) :
    0 ≤ detHardPsi S h x :=
  setIntegral_nonneg (measurableSet_detHardSet S h) fun u _ ↦
    mollifierPhiScaled_nonneg hh (x - u)

/-- Uniform `L^∞` bound `|ψ_S^{(k)}(x)| ≤ M_p / h ^ k` for `0 < h` and `k ≤ p`. -/
theorem abs_iteratedDeriv_detHardPsi_le (p : ℕ) (S : Finset ℝ) {h : ℝ} (hh : 0 < h) {k : ℕ}
    (hk : k ≤ p) (x : ℝ) :
    |iteratedDeriv k (detHardPsi S h) x| ≤ detHardMConst p / h ^ k := by
  have hmeas := measurableSet_detHardSet S h
  have hg_cont : Continuous (iteratedDeriv k (mollifierPhiScaled h)) :=
    (contDiff_mollifierPhiScaled h).continuous_iteratedDeriv k (by simp)
  have hg_supp : ∀ j : ℕ, HasCompactSupport (iteratedDeriv j (mollifierPhiScaled h)) := fun j ↦ by
    induction j with
    | zero => simpa using hasCompactSupport_mollifierPhiScaled h
    | succ j ih => rw [iteratedDeriv_succ]; exact ih.deriv
  have hg_int : Integrable (iteratedDeriv k (mollifierPhiScaled h)) :=
    hg_cont.integrable_of_hasCompactSupport (hg_supp k)
  rw [iteratedDeriv_detHardPsi, setIntegral_sub_eq_integral_indicator_mul hmeas]
  calc |∫ t, (detHardSet S h).indicator (fun _ ↦ (1 : ℝ)) (x - t) *
          iteratedDeriv k (mollifierPhiScaled h) t|
      ≤ ∫ t, |(detHardSet S h).indicator (fun _ ↦ (1 : ℝ)) (x - t) *
          iteratedDeriv k (mollifierPhiScaled h) t| := abs_integral_le_integral_abs
    _ ≤ ∫ t, |iteratedDeriv k (mollifierPhiScaled h) t| := by
        refine integral_mono
          (integrable_indicator_sub_mul hmeas hg_int x).abs hg_int.abs fun t ↦ ?_
        by_cases ht : x - t ∈ detHardSet S h <;> simp [ht]
    _ ≤ detHardMConst p / h ^ k := integral_abs_iteratedDeriv_mollifierPhiScaled_le p hh hk

private lemma integrable_prod_mollifierPhiScaled (S : Finset ℝ) {h : ℝ} (hh : 0 < h) :
    Integrable (fun p : ℝ × ℝ ↦ mollifierPhiScaled h (p.1 - p.2))
      (volume.prod (volume.restrict (detHardSet S h))) := by
  have hcont : Continuous (fun p : ℝ × ℝ ↦ mollifierPhiScaled h (p.1 - p.2)) :=
    (contDiff_mollifierPhiScaled h).continuous.comp (continuous_fst.sub continuous_snd)
  rw [integrable_prod_iff' hcont.aestronglyMeasurable]
  refine ⟨Filter.Eventually.of_forall fun u ↦
    (integrable_mollifierPhiScaled h).comp_sub_right u, ?_⟩
  have hnorm_eq : (fun u : ℝ ↦ ∫ x, ‖mollifierPhiScaled h (x - u)‖) = fun _ ↦ (1 : ℝ) := by
    ext u
    have hpt : (fun x ↦ ‖mollifierPhiScaled h (x - u)‖) =
        fun x ↦ mollifierPhiScaled h (x - u) :=
      funext fun x ↦ Real.norm_of_nonneg (mollifierPhiScaled_nonneg hh.le (x - u))
    rw [hpt, integral_sub_right_eq_self (mollifierPhiScaled h) u,
      integral_mollifierPhiScaled hh]
  rw [hnorm_eq]
  exact integrableOn_const (hs := (isCompact_detHardSet S h).measure_lt_top.ne)

/-- For `0 < h`, `detHardPsi S h` is integrable with integral `volume.real (detHardSet S h)`,
which is at most `2 * h * S.card`. -/
theorem integral_detHardPsi_spec (S : Finset ℝ) {h : ℝ} (hh : 0 < h) :
    Integrable (detHardPsi S h) ∧
      (∫ x, detHardPsi S h x) = volume.real (detHardSet S h) ∧
      (∫ x, detHardPsi S h x) ≤ 2 * h * (S.card : ℝ) := by
  have hprod := integrable_prod_mollifierPhiScaled S hh
  have heq : (∫ x, detHardPsi S h x) = volume.real (detHardSet S h) := by
    have hswap := integral_integral_swap (μ := volume)
      (ν := volume.restrict (detHardSet S h))
      (f := fun x u ↦ mollifierPhiScaled h (x - u)) hprod
    change (∫ x, ∫ u in detHardSet S h, mollifierPhiScaled h (x - u)) =
      volume.real (detHardSet S h)
    rw [hswap]
    have hinner : (fun u : ℝ ↦ ∫ x, mollifierPhiScaled h (x - u)) = fun _ ↦ (1 : ℝ) :=
      funext fun u ↦ by
        rw [integral_sub_right_eq_self (mollifierPhiScaled h) u, integral_mollifierPhiScaled hh]
    rw [hinner, setIntegral_const, smul_eq_mul, mul_one]
  exact ⟨hprod.integral_prod_left, heq, heq.le.trans (volume_real_detHardSet_le S hh.le)⟩

private lemma detHardPsi_eq_one_of_abs_sub_lt_half {S : Finset ℝ} {h s x : ℝ} (hh : 0 < h)
    (hs : s ∈ S) (hx : |x - s| < h / 2) :
    detHardPsi S h x = 1 := by
  have hmeas := measurableSet_detHardSet S h
  rw [detHardPsi_apply, setIntegral_sub_eq_integral_indicator_mul hmeas]
  conv_rhs => rw [← integral_mollifierPhiScaled hh]
  refine congrArg (integral volume) (funext fun t ↦ ?_)
  by_cases ht : h / 2 ≤ |t|
  · rw [mollifierPhiScaled_eq_zero_of_ge hh ht, mul_zero]
  · push Not at ht
    have hmem : x - t ∈ detHardSet S h := by
      rw [mem_detHardSet_iff]
      exact ⟨s, hs, by linarith [abs_lt.mp hx, abs_lt.mp ht],
        by linarith [abs_lt.mp hx, abs_lt.mp ht]⟩
    simp [Set.indicator_of_mem hmem]

private lemma iteratedDeriv_detHardPsi_eq_zero_of_abs_sub_lt_half {S : Finset ℝ} {h s x : ℝ}
    (hh : 0 < h) (hs : s ∈ S) (hx : |x - s| < h / 2) {q : ℕ} (hq : 1 ≤ q) :
    iteratedDeriv q (detHardPsi S h) x = 0 := by
  have hx_lt := abs_lt.mp hx
  have hev : detHardPsi S h =ᶠ[𝓝 x] (fun _ ↦ (1 : ℝ)) := by
    filter_upwards [Ioo_mem_nhds (by linarith : s - h / 2 < x)
      (by linarith : x < s + h / 2)] with y hy
    exact detHardPsi_eq_one_of_abs_sub_lt_half hh hs
      (abs_lt.mpr ⟨by linarith [hy.1], by linarith [hy.2]⟩)
  rw [hev.iteratedDeriv_eq q, iteratedDeriv_const, ite_eq_right_iff.mpr fun _ ↦ by omega]

end ConvolvedBump

/-! ### Part 3: Hard-Family Objective `detHardFun` and Regularity/Oracle Properties -/

section HardFamilyObjective

/-- Hard-family objective `f_S(x) := Δ - 2 * ε * ∫ t in 0..x, ψ_S(t)`. -/
noncomputable def detHardFun (S : Finset ℝ) (h Δ ε x : ℝ) : ℝ :=
  Δ - 2 * ε * ∫ t in (0 : ℝ)..x, detHardPsi S h t

/-- Definitional unfolding of `detHardFun`. -/
theorem detHardFun_def (S : Finset ℝ) (h Δ ε : ℝ) :
    detHardFun S h Δ ε = fun x ↦ Δ - 2 * ε * ∫ t in (0 : ℝ)..x, detHardPsi S h t := by rfl

/-- Pointwise evaluation of `detHardFun`. -/
@[simp, grind =]
theorem detHardFun_apply (S : Finset ℝ) (h Δ ε x : ℝ) :
    detHardFun S h Δ ε x = Δ - 2 * ε * ∫ t in (0 : ℝ)..x, detHardPsi S h t := by rfl

/-- At `0`, `detHardFun S h Δ ε` equals `Δ`. -/
theorem detHardFun_zero (S : Finset ℝ) (h Δ ε : ℝ) :
    detHardFun S h Δ ε 0 = Δ := by simp

private lemma hasDerivAt_detHardFun (S : Finset ℝ) (h Δ ε x : ℝ) :
    HasDerivAt (detHardFun S h Δ ε) (-2 * ε * detHardPsi S h x) x := by
  have hcont : Continuous (detHardPsi S h) := (contDiff_detHardPsi S h).continuous
  have hint : HasDerivAt (fun y ↦ ∫ t in (0 : ℝ)..y, detHardPsi S h t) (detHardPsi S h x) x :=
    intervalIntegral.integral_hasDerivAt_right (a := (0 : ℝ)) (b := x)
      (hcont.intervalIntegrable 0 x) (hcont.stronglyMeasurableAtFilter _ _) hcont.continuousAt
  rw [detHardFun_def]
  simpa only [neg_mul] using (hint.const_mul (2 * ε)).const_sub Δ

/-- First derivative of `detHardFun S h Δ ε`. -/
theorem deriv_detHardFun (S : Finset ℝ) (h Δ ε x : ℝ) :
    deriv (detHardFun S h Δ ε) x = -2 * ε * detHardPsi S h x :=
  (hasDerivAt_detHardFun S h Δ ε x).deriv

private lemma deriv_detHardFun_fun (S : Finset ℝ) (h Δ ε : ℝ) :
    deriv (detHardFun S h Δ ε) = fun x ↦ -2 * ε * detHardPsi S h x :=
  funext (deriv_detHardFun S h Δ ε)

/-- `detHardFun S h Δ ε` is `C^∞` on `ℝ`. -/
theorem contDiff_detHardFun (S : Finset ℝ) (h Δ ε : ℝ) :
    ContDiff ℝ ∞ (detHardFun S h Δ ε) := by
  rw [contDiff_infty_iff_deriv, deriv_detHardFun_fun]
  exact ⟨fun x ↦ (hasDerivAt_detHardFun S h Δ ε x).differentiableAt,
    contDiff_const.mul (contDiff_detHardPsi S h)⟩

private lemma iteratedDeriv_succ_detHardFun (S : Finset ℝ) (h Δ ε : ℝ) (k : ℕ) (x : ℝ) :
    iteratedDeriv (k + 1) (detHardFun S h Δ ε) x =
      -2 * ε * iteratedDeriv k (detHardPsi S h) x := by
  rw [iteratedDeriv_succ', deriv_detHardFun_fun, iteratedDeriv_const_mul_field]

private lemma antitone_detHardFun (S : Finset ℝ) {h : ℝ} (hh : 0 ≤ h) (Δ : ℝ) {ε : ℝ}
    (hε : 0 ≤ ε) :
    Antitone (detHardFun S h Δ ε) := by
  refine antitone_of_deriv_nonpos
    (fun x ↦ (hasDerivAt_detHardFun S h Δ ε x).differentiableAt) fun x ↦ ?_
  rw [deriv_detHardFun]
  nlinarith [detHardPsi_nonneg S hh x]

private lemma detHardFun_zero_sub_le (S : Finset ℝ) {h : ℝ} (hh : 0 < h) (Δ : ℝ) {ε : ℝ}
    (hε : 0 ≤ ε) (x : ℝ) :
    detHardFun S h Δ ε 0 - detHardFun S h Δ ε x ≤ 4 * ε * h * (S.card : ℝ) := by
  rcases le_or_gt x 0 with hx | hx
  · linarith [antitone_detHardFun S hh.le Δ hε hx,
      show 0 ≤ 4 * ε * h * (S.card : ℝ) by positivity]
  · rw [detHardFun_zero, detHardFun_apply,
      show Δ - (Δ - 2 * ε * ∫ t in (0 : ℝ)..x, detHardPsi S h t) =
        2 * ε * ∫ t in (0 : ℝ)..x, detHardPsi S h t by ring,
      intervalIntegral.integral_of_le hx.le]
    have hspec := integral_detHardPsi_spec S hh
    have hset_le := (setIntegral_le_integral (s := Set.Ioc 0 x) hspec.1
      (Filter.Eventually.of_forall (detHardPsi_nonneg S hh.le))).trans hspec.2.2
    nlinarith

private lemma four_mul_detHardMConst_mul_eps_div_rpow_le (p : ℕ) {ℐ : Finset ℕ}
    {β L : ℕ → ℝ} {ε : ℝ} {r : ℕ} (hr : r ∈ ℐ) (hr1 : 1 ≤ r) (hβ0 : 0 < β r)
    (hLr : 0 < L r) (hε : 0 < ε) :
    4 * detHardMConst p * ε / (detHardStep p ℐ β L ε) ^ (nu β r - 1) ≤ L r := by
  set K : ℝ := detHardK p ℐ β
  set h : ℝ := detHardStep p ℐ β L ε
  have hν : 0 < nu β r - 1 := sub_pos.mpr (one_lt_nu hr1 hβ0)
  have hK0 : 0 ≤ K := (detHardK_pos p ℐ β).le
  have hquot0 : 0 ≤ ε / L r := div_nonneg hε.le hLr.le
  have hstep_ge : K * (ε / L r) ^ (1 / (nu β r - 1)) ≤ h := by
    rw [show h = detHardStep p ℐ β L ε from rfl, detHardStep_of_nonempty p ⟨r, hr⟩ β L ε]
    exact mul_le_mul_of_nonneg_left
      (Finset.le_sup' (fun j ↦ (ε / L j) ^ (1 / (nu β j - 1))) hr) hK0
  have hh0 : 0 < h := lt_of_lt_of_le
    (mul_pos (detHardK_pos p ℐ β) (Real.rpow_pos_of_pos (div_pos hε hLr) _)) hstep_ge
  have hpow_ge : K ^ (nu β r - 1) * (ε / L r) ≤ h ^ (nu β r - 1) := by
    have hp1 := Real.rpow_le_rpow (mul_nonneg hK0 (Real.rpow_nonneg hquot0 _)) hstep_ge hν.le
    rwa [Real.mul_rpow hK0 (Real.rpow_nonneg hquot0 _), ← Real.rpow_mul hquot0,
      one_div_mul_cancel hν.ne', Real.rpow_one] at hp1
  have hprod : 4 * detHardMConst p * (ε / L r) ≤ h ^ (nu β r - 1) :=
    (mul_le_mul_of_nonneg_right (four_mul_detHardMConst_le_detHardK_rpow p hr hr1 hβ0)
      hquot0).trans hpow_ge
  rw [div_le_iff₀ (Real.rpow_pos_of_pos hh0 _)]
  have hmul := mul_le_mul_of_nonneg_right hprod hLr.le
  rwa [show 4 * detHardMConst p * (ε / L r) * L r = 4 * detHardMConst p * ε by
    field_simp [hLr.ne'], mul_comm (h ^ (nu β r - 1)) (L r)] at hmul

private lemma holder_iteratedDeriv_detHardFun (p : ℕ) {ℐ : Finset ℕ} (hℐ : ℐ ⊆ Finset.Icc 1 p)
    {β L : ℕ → ℝ} (hβ : ∀ r ∈ ℐ, 0 < β r ∧ β r ≤ 1) (hL : ∀ r ∈ ℐ, 0 < L r)
    (S : Finset ℝ) (Δ : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ r ∈ ℐ, ∀ x y : ℝ,
      |iteratedDeriv r (detHardFun S (detHardStep p ℐ β L ε) Δ ε) x -
        iteratedDeriv r (detHardFun S (detHardStep p ℐ β L ε) Δ ε) y| ≤
      L r * |x - y| ^ β r := by
  intro r hr x y
  have hM0 : 0 < detHardMConst p := detHardMConst_pos p
  have hrIcc := Finset.mem_Icc.mp (hℐ hr)
  have hr1 : 1 ≤ r := hrIcc.1
  have hrp : r ≤ p := hrIcc.2
  have hβ0 : 0 < β r := (hβ r hr).1
  have hβ1 : β r ≤ 1 := (hβ r hr).2
  set h : ℝ := detHardStep p ℐ β L ε
  have hh : 0 < h := detHardStep_pos p ⟨r, hr⟩ β hL hε
  set f : ℝ → ℝ := detHardFun S h Δ ε
  by_cases hxy0 : x = y
  · subst hxy0; simp [Real.zero_rpow hβ0.ne']
  have hd_pos : 0 < |x - y| := abs_sub_pos.mpr hxy0
  have hsup_r : ∀ z : ℝ, |iteratedDeriv r f z| ≤ 2 * ε * (detHardMConst p / h ^ (r - 1)) := by
    intro z
    rw [show r = (r - 1) + 1 by omega, iteratedDeriv_succ_detHardFun, abs_mul,
      show |-2 * ε| = 2 * ε by rw [neg_mul, abs_neg, abs_of_pos (by positivity)]]
    exact mul_le_mul_of_nonneg_left
      (abs_iteratedDeriv_detHardPsi_le p S hh (by omega) z) (by positivity)
  have hsup_r1 : ∀ z : ℝ,
      |iteratedDeriv (r + 1) f z| ≤ 2 * ε * (detHardMConst p / h ^ r) := by
    intro z
    rw [iteratedDeriv_succ_detHardFun, abs_mul,
      show |-2 * ε| = 2 * ε by rw [neg_mul, abs_neg, abs_of_pos (by positivity)]]
    exact mul_le_mul_of_nonneg_left
      (abs_iteratedDeriv_detHardPsi_le p S hh hrp z) (by positivity)
  have hinc_min : |iteratedDeriv r f x - iteratedDeriv r f y| ≤
      (4 * detHardMConst p * ε / h ^ (r - 1)) * (|x - y| / h) ^ β r := by
    by_cases hdh : |x - y| ≤ h
    · have hcd_r1 : ContDiff ℝ (r + 1 : ℕ) f := (contDiff_detHardFun S h Δ ε).of_le (by simp)
      have hdiff : ∀ z ∈ (Set.univ : Set ℝ), DifferentiableAt ℝ (iteratedDeriv r f) z :=
        fun z _ ↦ (hcd_r1.differentiable_iteratedDeriv r
          (Nat.cast_lt.mpr (Nat.lt_succ_self r))).differentiableAt
      have hdbound : ∀ z ∈ (Set.univ : Set ℝ),
          ‖deriv (iteratedDeriv r f) z‖ ≤ 2 * ε * (detHardMConst p / h ^ r) := fun z _ ↦ by
        rw [← iteratedDeriv_succ, Real.norm_eq_abs]; exact hsup_r1 z
      have hmvt := convex_univ.norm_image_sub_le_of_norm_deriv_le hdiff hdbound
        (Set.mem_univ y) (Set.mem_univ x)
      simp only [Real.norm_eq_abs] at hmvt
      have hlin : 2 * ε * (detHardMConst p / h ^ r) * |x - y| ≤
          (4 * detHardMConst p * ε / h ^ (r - 1)) * (|x - y| / h) := by
        have hreq : h ^ r = h ^ (r - 1) * h := by
          conv_lhs => rw [← Nat.sub_add_cancel hr1, pow_succ]
        have hpow_pos : 0 < h ^ (r - 1) := pow_pos hh (r - 1)
        rw [hreq, show 2 * ε * (detHardMConst p / (h ^ (r - 1) * h)) * |x - y| =
            (2 * detHardMConst p * ε / h ^ (r - 1)) * (|x - y| / h) by
          field_simp [hh.ne', hpow_pos.ne']]
        exact mul_le_mul_of_nonneg_right
          (div_le_div_of_nonneg_right (by nlinarith) hpow_pos.le) (div_nonneg hd_pos.le hh.le)
      have hrpow : |x - y| / h ≤ (|x - y| / h) ^ β r := by
        simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge'
          (div_nonneg hd_pos.le hh.le) ((div_le_one hh).mpr hdh) hβ0.le hβ1
      exact (hmvt.trans hlin).trans (mul_le_mul_of_nonneg_left hrpow (by positivity))
    · push Not at hdh
      have htri : |iteratedDeriv r f x - iteratedDeriv r f y| ≤
          4 * detHardMConst p * ε / h ^ (r - 1) :=
        (abs_sub _ _).trans ((add_le_add (hsup_r x) (hsup_r y)).trans_eq (by ring))
      have hrpow1 : 1 ≤ (|x - y| / h) ^ β r :=
        Real.one_le_rpow ((one_le_div hh).mpr hdh.le) hβ0.le
      calc |iteratedDeriv r f x - iteratedDeriv r f y|
          ≤ (4 * detHardMConst p * ε / h ^ (r - 1)) * 1 := by rw [mul_one]; exact htri
        _ ≤ (4 * detHardMConst p * ε / h ^ (r - 1)) * (|x - y| / h) ^ β r :=
            mul_le_mul_of_nonneg_left hrpow1 (by positivity)
  have hpow_comb : h ^ (r - 1) * h ^ β r = h ^ (nu β r - 1) := by
    rw [← Real.rpow_natCast h (r - 1), ← Real.rpow_add hh]
    congr 1; rw [Nat.cast_sub hr1, Nat.cast_one, nu_def]; ring
  have hrewrite : (4 * detHardMConst p * ε / h ^ (r - 1)) * (|x - y| / h) ^ β r =
      (4 * detHardMConst p * ε / h ^ (nu β r - 1)) * |x - y| ^ β r := by
    rw [Real.div_rpow hd_pos.le hh.le, ← hpow_comb]
    have hp1 : h ^ (r - 1) ≠ 0 := (pow_pos hh _).ne'
    have hp2 : h ^ β r ≠ 0 := (Real.rpow_pos_of_pos hh _).ne'
    field_simp [hp1, hp2]
  rw [hrewrite] at hinc_min
  exact hinc_min.trans (mul_le_mul_of_nonneg_right
    (four_mul_detHardMConst_mul_eps_div_rpow_le p hr hr1 hβ0 (hL r hr) hε)
    (Real.rpow_nonneg hd_pos.le _))

/-- Regularity, initial value gap, Hölder class membership, origin slope, and local derivative jet
properties of the deterministic hard-instance family `detHardFun`. -/
theorem detHardFamily_properties {p : ℕ} {ℐ : Finset ℕ} (hℐne : ℐ.Nonempty)
    (hℐ : ℐ ⊆ Finset.Icc 1 p) {β L : ℕ → ℝ} (hβ : ∀ r ∈ ℐ, 0 < β r ∧ β r ≤ 1)
    (hL : ∀ r ∈ ℐ, 0 < L r) {Δ ε : ℝ} (hε : 0 < ε) {S : Finset ℝ} (h0S : 0 ∈ S)
    (hS_gap : 4 * ε * detHardStep p ℐ β L ε * (S.card : ℝ) ≤ Δ) :
    let h := detHardStep p ℐ β L ε
    let fS := detHardFun S h Δ ε
    ContDiff ℝ ∞ fS ∧
      Antitone fS ∧
      BddBelow (Set.range fS) ∧
      fS 0 = Δ ∧
      deriv fS 0 = -2 * ε ∧
      fS 0 - sInf (Set.range fS) ≤ 4 * ε * h * (S.card : ℝ) ∧
      MemHolderSmoothClass p ℐ β L Δ fS ∧
      (∀ s ∈ S, ∀ x : ℝ, |x - s| < h / 2 →
        deriv fS x = -2 * ε ∧
        (∀ j, 2 ≤ j → j ≤ p → iteratedDeriv j fS x = 0) ∧
        oracle1ToP p fS x = fun i ↦ if i.1 = 0 then -2 * ε else 0) := by
  dsimp only
  set h : ℝ := detHardStep p ℐ β L ε
  have hh : 0 < h := detHardStep_pos p hℐne β hL hε
  have hcd : ContDiff ℝ ∞ (detHardFun S h Δ ε) := contDiff_detHardFun S h Δ ε
  have hbdd : BddBelow (Set.range (detHardFun S h Δ ε)) := by
    refine ⟨Δ - 4 * ε * h * (S.card : ℝ), ?_⟩
    rintro y ⟨x, rfl⟩
    have hsub := detHardFun_zero_sub_le S hh Δ hε.le x
    rw [detHardFun_zero] at hsub; linarith
  have hgap : detHardFun S h Δ ε 0 - sInf (Set.range (detHardFun S h Δ ε)) ≤
      4 * ε * h * (S.card : ℝ) := by
    have hinf : detHardFun S h Δ ε 0 - 4 * ε * h * (S.card : ℝ) ≤
        sInf (Set.range (detHardFun S h Δ ε)) := by
      refine le_csInf (Set.range_nonempty _) ?_
      rintro y ⟨x, rfl⟩
      linarith [detHardFun_zero_sub_le S hh Δ hε.le x]
    linarith
  have horac : ∀ s ∈ S, ∀ x : ℝ, |x - s| < h / 2 →
      deriv (detHardFun S h Δ ε) x = -2 * ε ∧
      (∀ j, 2 ≤ j → j ≤ p → iteratedDeriv j (detHardFun S h Δ ε) x = 0) ∧
      oracle1ToP p (detHardFun S h Δ ε) x = fun i ↦ if i.1 = 0 then -2 * ε else 0 := by
    intro s hs x hx
    have hd1 : deriv (detHardFun S h Δ ε) x = -2 * ε := by
      rw [deriv_detHardFun, detHardPsi_eq_one_of_abs_sub_lt_half hh hs hx, mul_one]
    have hdj : ∀ j, 2 ≤ j → j ≤ p → iteratedDeriv j (detHardFun S h Δ ε) x = 0 := by
      intro j hj2 _hjp
      obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
      rw [iteratedDeriv_succ_detHardFun,
        iteratedDeriv_detHardPsi_eq_zero_of_abs_sub_lt_half hh hs hx (by omega), mul_zero]
    refine ⟨hd1, hdj, funext fun i ↦ ?_⟩
    rw [oracle1ToP_apply]
    by_cases hi0 : i.1 = 0
    · simp [hi0, hd1]
    · simp only [hi0, ↓reduceIte]
      exact hdj (i.1 + 1) (by omega) (Nat.succ_le_of_lt i.isLt)
  have hd0 : deriv (detHardFun S h Δ ε) 0 = -2 * ε :=
    (horac 0 h0S 0 (by rw [sub_self, abs_zero]; linarith)).1
  exact ⟨hcd, antitone_detHardFun S hh.le Δ hε.le, hbdd, detHardFun_zero S h Δ ε, hd0, hgap,
    ⟨hcd.of_le (by simp), holder_iteratedDeriv_detHardFun p hℐ hβ hL S Δ hε, hbdd,
      hgap.trans hS_gap⟩, horac⟩

/-- Specialization of `detHardFamily_properties` to the full derivative-order set
`ℐ = Finset.Icc 1 p` (`1 ≤ p`). -/
theorem detHardFamily_properties_Icc {p : ℕ} (hp : 1 ≤ p) {β L : ℕ → ℝ}
    (hβ : ∀ r ∈ Finset.Icc 1 p, 0 < β r ∧ β r ≤ 1)
    (hL : ∀ r ∈ Finset.Icc 1 p, 0 < L r) {Δ ε : ℝ} (hε : 0 < ε) {S : Finset ℝ} (h0S : 0 ∈ S)
    (hS_gap : 4 * ε * detHardStep p (Finset.Icc 1 p) β L ε * (S.card : ℝ) ≤ Δ) :
    let h := detHardStep p (Finset.Icc 1 p) β L ε
    let fS := detHardFun S h Δ ε
    ContDiff ℝ ∞ fS ∧
      Antitone fS ∧
      BddBelow (Set.range fS) ∧
      fS 0 = Δ ∧
      deriv fS 0 = -2 * ε ∧
      fS 0 - sInf (Set.range fS) ≤ 4 * ε * h * (S.card : ℝ) ∧
      MemHolderSmoothClass p (Finset.Icc 1 p) β L Δ fS ∧
      (∀ s ∈ S, ∀ x : ℝ, |x - s| < h / 2 →
        deriv fS x = -2 * ε ∧
        (∀ j, 2 ≤ j → j ≤ p → iteratedDeriv j fS x = 0) ∧
        oracle1ToP p fS x = fun i ↦ if i.1 = 0 then -2 * ε else 0) :=
  detHardFamily_properties (Finset.nonempty_Icc.mpr hp) Finset.Subset.rfl hβ hL hε h0S hS_gap

end HardFamilyObjective

/-! ### Part 4: Deterministic Derivative-Only Lower Bounds -/

section DeterministicLowerBound

/-- Antitonicity of `detQueryComplexity` in the active smoothness-constraint set `ℐ ⊆ ℐ'`. -/
theorem detQueryComplexity_mono_subset {Y : Type*} (p : ℕ) {ℐ ℐ' : Finset ℕ}
    (hsub : ℐ ⊆ ℐ') (β L : ℕ → ℝ) (Δ ε : ℝ) (𝒪 : (ℝ → ℝ) → (ℝ → Y)) :
    detQueryComplexity p ℐ' β L Δ ε 𝒪 ≤ detQueryComplexity p ℐ β L Δ ε 𝒪 :=
  le_detQueryComplexity_of_forall fun _ A hA ↦
    detQueryComplexity_le_nat_of_exists ⟨A, fun f hf ↦ hA f (hf.mono_ℐ hsub)⟩

private lemma toReal_or_eq_top_of_ofReal_le_enat {b : ℝ} {k : ℕ∞}
    (h : ENNReal.ofReal b ≤ (k : ENNReal)) :
    b ≤ (k : ENNReal).toReal ∨ k = ⊤ := by
  cases k with
  | top => exact Or.inr rfl
  | coe n => exact Or.inl (by simpa using ofReal_le_coe_enat_iff.mp h n rfl)

private lemma eps_mul_detHardStep_le_div_sixteen (p : ℕ) {ℐ : Finset ℕ} (hℐne : ℐ.Nonempty)
    (hℐ : ∀ r ∈ ℐ, 1 ≤ r ∧ r ≤ p) {β L : ℕ → ℝ} (hβ : ∀ r ∈ ℐ, 0 < β r ∧ β r ≤ 1)
    (hL : ∀ r ∈ ℐ, 0 < L r) {Δ ε : ℝ} (hΔ : 0 < Δ) (hε0 : 0 < ε)
    (hε_ub : ε ≤ (16 * detHardK p ℐ β)⁻¹ *
      ℐ.inf' hℐne (fun r ↦ L r ^ (1 / nu β r) * Δ ^ ((nu β r - 1) / nu β r))) :
    ε * detHardStep p ℐ β L ε ≤ Δ / 16 := by
  set K : ℝ := detHardK p ℐ β
  set c : ℝ := (16 * K)⁻¹
  have hK1 : 1 ≤ K := one_le_detHardK p ℐ β
  have hK0 : 0 < K := detHardK_pos p ℐ β
  have hc0 : 0 < c := by positivity
  have hc_le1 : c ≤ 1 := by dsimp [c]; rw [inv_le_one_iff₀]; right; linarith
  have hterm : ∀ r ∈ ℐ, (ε / L r) ^ (1 / (nu β r - 1)) ≤ c * Δ / ε := by
    intro r hr
    set ν : ℝ := nu β r
    have hν_gt1 : 1 < ν := one_lt_nu (hℐ r hr).1 (hβ r hr).1
    have hν0 : 0 < ν := lt_trans zero_lt_one hν_gt1
    have hν1 : 0 < ν - 1 := sub_pos.mpr hν_gt1
    have hLr : 0 < L r := hL r hr
    have hε_r : ε ≤ c * (L r ^ (1 / ν) * Δ ^ ((ν - 1) / ν)) :=
      hε_ub.trans (mul_le_mul_of_nonneg_left
        (Finset.inf'_le (fun j ↦ L j ^ (1 / nu β j) * Δ ^ ((nu β j - 1) / nu β j)) hr) hc0.le)
    have hexp_ge1 : 1 ≤ ν / (ν - 1) := (one_le_div hν1).mpr (by linarith)
    have hpow := Real.rpow_le_rpow hε0.le hε_r (zero_le_one.trans hexp_ge1)
    have hlhs_eq : ε ^ (ν / (ν - 1)) = ε * ε ^ (1 / (ν - 1)) := by
      rw [show ν / (ν - 1) = 1 + 1 / (ν - 1) by field_simp [hν1.ne']; ring,
        Real.rpow_add hε0, Real.rpow_one]
    have hrhs_eq : (c * (L r ^ (1 / ν) * Δ ^ ((ν - 1) / ν))) ^ (ν / (ν - 1)) =
        c ^ (ν / (ν - 1)) * (L r ^ (1 / (ν - 1)) * Δ) := by
      have hLpow0 : 0 ≤ L r ^ (1 / ν) := Real.rpow_nonneg hLr.le _
      have hΔpow0 : 0 ≤ Δ ^ ((ν - 1) / ν) := Real.rpow_nonneg hΔ.le _
      rw [Real.mul_rpow hc0.le (mul_nonneg hLpow0 hΔpow0), Real.mul_rpow hLpow0 hΔpow0,
        ← Real.rpow_mul hLr.le, ← Real.rpow_mul hΔ.le,
        show 1 / ν * (ν / (ν - 1)) = 1 / (ν - 1) by field_simp [hν0.ne', hν1.ne'],
        show (ν - 1) / ν * (ν / (ν - 1)) = 1 by field_simp [hν0.ne', hν1.ne'],
        Real.rpow_one]
    rw [hlhs_eq, hrhs_eq] at hpow
    have hc_pow : c ^ (ν / (ν - 1)) ≤ c := by
      simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge hc0 hc_le1 hexp_ge1
    have hpow' : ε * ε ^ (1 / (ν - 1)) ≤ c * (L r ^ (1 / (ν - 1)) * Δ) :=
      hpow.trans (mul_le_mul_of_nonneg_right hc_pow
        (mul_nonneg (Real.rpow_nonneg hLr.le _) hΔ.le))
    rw [Real.div_rpow hε0.le hLr.le, div_le_div_iff₀ (Real.rpow_pos_of_pos hLr _) hε0]
    linarith
  rw [detHardStep_of_nonempty p hℐne β L ε]
  calc ε * (K * ℐ.sup' hℐne (fun r ↦ (ε / L r) ^ (1 / (nu β r - 1))))
      = (ε * K) * ℐ.sup' hℐne (fun r ↦ (ε / L r) ^ (1 / (nu β r - 1))) := by ring
    _ ≤ (ε * K) * (c * Δ / ε) :=
        mul_le_mul_of_nonneg_left (Finset.sup'_le hℐne _ hterm) (mul_nonneg hε0.le hK0.le)
    _ = Δ / 16 := by dsimp [c]; field_simp [hε0.ne', hK0.ne']

private lemma inf_rate_le_div_sixteen_eps_step (p : ℕ) {ℐ : Finset ℕ} (hℐne : ℐ.Nonempty)
    (hℐ : ∀ r ∈ ℐ, 1 ≤ r ∧ r ≤ p) {β L : ℕ → ℝ} (hβ : ∀ r ∈ ℐ, 0 < β r ∧ β r ≤ 1)
    (hL : ∀ r ∈ ℐ, 0 < L r) {Δ ε : ℝ} (hΔ : 0 < Δ) (hε0 : 0 < ε) :
    (16 * detHardK p ℐ β)⁻¹ *
      ℐ.inf' hℐne (fun r ↦ L r ^ (1 / (nu β r - 1)) * Δ * ε ^ (-(nu β r / (nu β r - 1)))) ≤
      Δ / (16 * ε * detHardStep p ℐ β L ε) := by
  set K : ℝ := detHardK p ℐ β
  have hK0 : 0 < K := detHardK_pos p ℐ β
  obtain ⟨r₀, hr₀, hsup_eq⟩ :=
    Finset.exists_mem_eq_sup' hℐne (fun r ↦ (ε / L r) ^ (1 / (nu β r - 1)))
  set ν₀ : ℝ := nu β r₀
  have hν₀1 : 0 < ν₀ - 1 := sub_pos.mpr (one_lt_nu (hℐ r₀ hr₀).1 (hβ r₀ hr₀).1)
  have hLr₀ : 0 < L r₀ := hL r₀ hr₀
  have hstep_eq : detHardStep p ℐ β L ε = K * (ε ^ (1 / (ν₀ - 1)) / L r₀ ^ (1 / (ν₀ - 1))) := by
    rw [detHardStep_of_nonempty p hℐne β L ε, hsup_eq, Real.div_rpow hε0.le hLr₀.le]
  have heps_pow : ε * ε ^ (1 / (ν₀ - 1)) = ε ^ (ν₀ / (ν₀ - 1)) := by
    rw [show ν₀ / (ν₀ - 1) = 1 + 1 / (ν₀ - 1) by field_simp [hν₀1.ne']; ring,
      Real.rpow_add hε0, Real.rpow_one]
  have hrhs_eq : Δ / (16 * ε * detHardStep p ℐ β L ε) =
      (16 * K)⁻¹ * (L r₀ ^ (1 / (ν₀ - 1)) * Δ * ε ^ (-(ν₀ / (ν₀ - 1)))) := by
    rw [hstep_eq, Real.rpow_neg hε0.le]
    have hLpos : L r₀ ^ (1 / (ν₀ - 1)) ≠ 0 := (Real.rpow_pos_of_pos hLr₀ _).ne'
    have he2 : ε ^ (ν₀ / (ν₀ - 1)) ≠ 0 := (Real.rpow_pos_of_pos hε0 _).ne'
    rw [show 16 * ε * (K * (ε ^ (1 / (ν₀ - 1)) / L r₀ ^ (1 / (ν₀ - 1)))) =
        16 * K * ε ^ (ν₀ / (ν₀ - 1)) / L r₀ ^ (1 / (ν₀ - 1)) by rw [← heps_pow]; ring]
    field_simp [hK0.ne', hLpos, he2, hΔ.ne']
  rw [hrhs_eq]
  exact mul_le_mul_of_nonneg_left
    (Finset.inf'_le (fun r ↦ L r ^ (1 / (nu β r - 1)) * Δ * ε ^ (-(nu β r / (nu β r - 1)))) hr₀)
    (by positivity)

private lemma div_sixteen_eps_step_le_of_detSucceedsIn {p : ℕ} {ℐ : Finset ℕ}
    (hℐne : ℐ.Nonempty) (hℐ : ∀ r ∈ ℐ, 1 ≤ r ∧ r ≤ p) {β L : ℕ → ℝ}
    (hβ : ∀ r ∈ ℐ, 0 < β r ∧ β r ≤ 1) (hL : ∀ r ∈ ℐ, 0 < L r)
    {Δ ε : ℝ} (hΔ : 0 < Δ) (hε0 : 0 < ε)
    (hεh : ε * detHardStep p ℐ β L ε ≤ Δ / 16)
    {Q : ℕ} {A : QueryAlgorithm (Fin p → ℝ)}
    (hA : DetSucceedsIn A (oracle1ToP p) p ℐ β L Δ ε Q) :
    Δ / (16 * ε * detHardStep p ℐ β L ε) ≤ (Q : ℝ) := by
  by_contra hlt
  push Not at hlt
  classical
  set h : ℝ := detHardStep p ℐ β L ε
  have hh : 0 < h := detHardStep_pos p hℐne β hL hε0
  let oConst : ℝ → (Fin p → ℝ) := fun _ i ↦ if i.1 = 0 then -2 * ε else 0
  let qs : List ℝ := queriesAux A oConst Q []
  let S₀ : Finset ℝ := insert 0 qs.toFinset
  have hS₀_card : S₀.card ≤ Q + 1 :=
    (Finset.card_insert_le 0 qs.toFinset).trans
      (Nat.add_le_add_right ((List.toFinset_card_le qs).trans
        (queriesAux_length_le A oConst Q [])) 1)
  let S : Finset ℝ :=
    match execAux A oConst Q [] with
    | none => S₀
    | some xHat => insert xHat S₀
  have h0S : (0 : ℝ) ∈ S := by
    dsimp only [S]
    cases hsim : execAux A oConst Q [] with
    | none => exact Finset.mem_insert_self 0 _
    | some _ => exact Finset.mem_insert_of_mem (Finset.mem_insert_self 0 _)
  have hqs_sub : ∀ q ∈ qs, q ∈ S := fun q hq ↦ by
    have hq0 : q ∈ S₀ := Finset.mem_insert_of_mem (List.mem_toFinset.mpr hq)
    dsimp only [S]
    cases hsim : execAux A oConst Q [] with
    | none => exact hq0
    | some _ => exact Finset.mem_insert_of_mem hq0
  have hS_card : S.card ≤ Q + 2 := by
    dsimp only [S]
    cases hsim : execAux A oConst Q [] with
    | none => dsimp only; omega
    | some xHat => exact (Finset.card_insert_le xHat S₀).trans (Nat.add_le_add_right hS₀_card 1)
  have hS_gap : 4 * ε * h * (S.card : ℝ) ≤ Δ := by
    have hpos16 : 0 < 16 * ε * h := by positivity
    have hQ_bound : (Q : ℝ) * (16 * ε * h) < Δ := (lt_div_iff₀ hpos16).mp hlt
    have hcard_r : (S.card : ℝ) ≤ (Q : ℝ) + 2 := by exact_mod_cast hS_card
    have h1 : 4 * ε * h * (S.card : ℝ) ≤ 4 * ε * h * ((Q : ℝ) + 2) :=
      mul_le_mul_of_nonneg_left hcard_r (by positivity)
    nlinarith
  have hℐ_sub : ℐ ⊆ Finset.Icc 1 p := fun r hr ↦ Finset.mem_Icc.mpr (hℐ r hr)
  obtain ⟨_, _, _, _, _, _, hfS_mem, hfS_orac⟩ :=
    detHardFamily_properties hℐne hℐ_sub hβ hL hε0 h0S hS_gap
  let fS : ℝ → ℝ := detHardFun S h Δ ε
  have heqOn : Set.EqOn oConst (oracle1ToP p fS) {q | q ∈ queriesAux A oConst Q []} := by
    intro q hq
    exact (hfS_orac q (hqs_sub q hq) q (by rw [sub_self, abs_zero]; linarith)).2.2.symm
  obtain ⟨xOut, hxOut_exec, hxOut_stat⟩ := hA fS hfS_mem
  rw [← execAux_eq_of_eqOn A heqOn] at hxOut_exec
  cases hsim : execAux A oConst Q [] with
  | none => rw [hsim] at hxOut_exec; cases hxOut_exec
  | some xHat =>
    rw [hsim, Option.some.injEq] at hxOut_exec
    subst hxOut_exec
    have hxHat_S : xHat ∈ S := by
      dsimp only [S]; rw [hsim]; exact Finset.mem_insert_self xHat S₀
    have hd : deriv fS xHat = -2 * ε :=
      (hfS_orac xHat hxHat_S xHat (by rw [sub_self, abs_zero]; linarith)).1
    rw [isEpsStationary_iff, hd, neg_mul, abs_neg, abs_of_pos (by positivity)] at hxOut_stat
    linarith

/-- Deterministic derivative-only query complexity lower bound for general nonempty active
smoothness index sets `ℐ ⊆ {1, ..., p}`, stated in `ENNReal` (`ℝ≥0∞`) form for both `oracle1ToP p`
and `oracle1`. -/
theorem deterministic_derivative_lower_bound_general {p : ℕ} (hp : 1 ≤ p) {ℐ : Finset ℕ}
    (hℐne : ℐ.Nonempty) (hℐ : ∀ r ∈ ℐ, 1 ≤ r ∧ r ≤ p) {β : ℕ → ℝ}
    (hβ : ∀ r ∈ ℐ, 0 < β r ∧ β r ≤ 1) :
    ∃ c : ℝ, 0 < c ∧
      ∀ {L : ℕ → ℝ}, (∀ r ∈ ℐ, 0 < L r) →
      ∀ {Δ ε : ℝ}, 0 < Δ → 0 < ε →
      ε ≤ c * ℐ.inf' hℐne (fun r ↦ L r ^ (1 / nu β r) * Δ ^ ((nu β r - 1) / nu β r)) →
      ENNReal.ofReal (c * ℐ.inf' hℐne
          (fun r ↦ L r ^ (1 / (nu β r - 1)) * Δ * ε ^ (-(nu β r / (nu β r - 1))))) ≤
        (detQueryComplexity p ℐ β L Δ ε (oracle1ToP p) : ENNReal) ∧
      ENNReal.ofReal (c * ℐ.inf' hℐne
          (fun r ↦ L r ^ (1 / (nu β r - 1)) * Δ * ε ^ (-(nu β r / (nu β r - 1))))) ≤
        (detQueryComplexity p ℐ β L Δ ε oracle1 : ENNReal) := by
  have hK0 : 0 < detHardK p ℐ β := detHardK_pos p ℐ β
  refine ⟨(16 * detHardK p ℐ β)⁻¹, by positivity, ?_⟩
  intro L hL Δ ε hΔ hε0 hε_ub
  have hεh := eps_mul_detHardStep_le_div_sixteen p hℐne hℐ hβ hL hΔ hε0 hε_ub
  have hrate := inf_rate_le_div_sixteen_eps_step p hℐne hℐ hβ hL hΔ hε0
  have h1ToP : ENNReal.ofReal ((16 * detHardK p ℐ β)⁻¹ * ℐ.inf' hℐne
      (fun r ↦ L r ^ (1 / (nu β r - 1)) * Δ * ε ^ (-(nu β r / (nu β r - 1))))) ≤
      (detQueryComplexity p ℐ β L Δ ε (oracle1ToP p) : ENNReal) :=
    ofReal_le_detQueryComplexity_of_forall fun _ _ hA ↦
      hrate.trans (div_sixteen_eps_step_le_of_detSucceedsIn hℐne hℐ hβ hL hΔ hε0 hεh hA)
  have hfactor : detQueryComplexity p ℐ β L Δ ε (oracle1ToP p) ≤
      detQueryComplexity p ℐ β L Δ ε oracle1 :=
    detQueryComplexity_le_of_factor (fun v : Fin p → ℝ ↦ v ⟨0, hp⟩)
      fun f _ ↦ oracle1_eq_comp_oracle1ToP hp f
  exact ⟨h1ToP, h1ToP.trans (by exact_mod_cast hfactor)⟩

/-- Real-valued (`.toReal ∨ = ⊤`) form of `deterministic_derivative_lower_bound_general` for both
`oracle1ToP p` and `oracle1`. -/
theorem deterministic_derivative_lower_bound_general_toReal {p : ℕ} (hp : 1 ≤ p)
    {ℐ : Finset ℕ} (hℐne : ℐ.Nonempty) (hℐ : ∀ r ∈ ℐ, 1 ≤ r ∧ r ≤ p) {β : ℕ → ℝ}
    (hβ : ∀ r ∈ ℐ, 0 < β r ∧ β r ≤ 1) :
    ∃ c : ℝ, 0 < c ∧
      ∀ {L : ℕ → ℝ}, (∀ r ∈ ℐ, 0 < L r) →
      ∀ {Δ ε : ℝ}, 0 < Δ → 0 < ε →
      ε ≤ c * ℐ.inf' hℐne (fun r ↦ L r ^ (1 / nu β r) * Δ ^ ((nu β r - 1) / nu β r)) →
      (c * ℐ.inf' hℐne
          (fun r ↦ L r ^ (1 / (nu β r - 1)) * Δ * ε ^ (-(nu β r / (nu β r - 1)))) ≤
          (detQueryComplexity p ℐ β L Δ ε (oracle1ToP p) : ENNReal).toReal ∨
        detQueryComplexity p ℐ β L Δ ε (oracle1ToP p) = ⊤) ∧
      (c * ℐ.inf' hℐne
          (fun r ↦ L r ^ (1 / (nu β r - 1)) * Δ * ε ^ (-(nu β r / (nu β r - 1)))) ≤
          (detQueryComplexity p ℐ β L Δ ε oracle1 : ENNReal).toReal ∨
        detQueryComplexity p ℐ β L Δ ε oracle1 = ⊤) := by
  obtain ⟨c, hc0, hmain⟩ := deterministic_derivative_lower_bound_general hp hℐne hℐ hβ
  refine ⟨c, hc0, fun {L} hL {Δ ε} hΔ hε0 hε_ub ↦ ?_⟩
  obtain ⟨h1, h2⟩ := hmain hL hΔ hε0 hε_ub
  exact ⟨toReal_or_eq_top_of_ofReal_le_enat h1, toReal_or_eq_top_of_ofReal_le_enat h2⟩

/-- Deterministic derivative-only query complexity lower bound under simultaneous Hölder
smoothness conditions: there exists `c > 0` depending only on `p` and `β` such that for every
`ℐ ⊆ {1, ..., p}`, positive `L_1, ..., L_p, Δ > 0`, and sufficiently small `ε > 0`, both
`detQueryComplexity p ℐ β L Δ ε (oracle1ToP p)` and `detQueryComplexity p ℐ β L Δ ε oracle1`
are bounded below by `c * min_{1 ≤ r ≤ p} L_r^{1 / (ν_r - 1)} * Δ * ε^{-ν_r / (ν_r - 1)}`. -/
theorem deterministic_derivative_lower_bound {p : ℕ} (hp : 1 ≤ p) {β : ℕ → ℝ}
    (hβ : ∀ r ∈ Finset.Icc 1 p, 0 < β r ∧ β r ≤ 1) :
    ∃ c : ℝ, 0 < c ∧
      ∀ {ℐ : Finset ℕ}, ℐ ⊆ Finset.Icc 1 p →
      ∀ {L : ℕ → ℝ}, (∀ r ∈ Finset.Icc 1 p, 0 < L r) →
      ∀ {Δ ε : ℝ}, 0 < Δ → 0 < ε →
      ε ≤ c * (Finset.Icc 1 p).inf' (Finset.nonempty_Icc.mpr hp)
        (fun r ↦ L r ^ (1 / nu β r) * Δ ^ ((nu β r - 1) / nu β r)) →
      ENNReal.ofReal (c * (Finset.Icc 1 p).inf' (Finset.nonempty_Icc.mpr hp)
          (fun r ↦ L r ^ (1 / (nu β r - 1)) * Δ * ε ^ (-(nu β r / (nu β r - 1))))) ≤
        (detQueryComplexity p ℐ β L Δ ε (oracle1ToP p) : ENNReal) ∧
      ENNReal.ofReal (c * (Finset.Icc 1 p).inf' (Finset.nonempty_Icc.mpr hp)
          (fun r ↦ L r ^ (1 / (nu β r - 1)) * Δ * ε ^ (-(nu β r / (nu β r - 1))))) ≤
        (detQueryComplexity p ℐ β L Δ ε oracle1 : ENNReal) := by
  have hIcc_ne : (Finset.Icc 1 p).Nonempty := Finset.nonempty_Icc.mpr hp
  have hIcc_mem : ∀ r ∈ Finset.Icc 1 p, 1 ≤ r ∧ r ≤ p := fun _ hr ↦ Finset.mem_Icc.mp hr
  obtain ⟨c, hc0, hgen⟩ := deterministic_derivative_lower_bound_general hp hIcc_ne hIcc_mem hβ
  refine ⟨c, hc0, fun {ℐ} hℐ {L} hL {Δ ε} hΔ hε0 hε_ub ↦ ?_⟩
  obtain ⟨h1, h2⟩ := hgen hL hΔ hε0 hε_ub
  have hmono1 := detQueryComplexity_mono_subset p hℐ β L Δ ε (oracle1ToP p)
  have hmono2 := detQueryComplexity_mono_subset p hℐ β L Δ ε oracle1
  exact ⟨h1.trans (by exact_mod_cast hmono1), h2.trans (by exact_mod_cast hmono2)⟩

/-- Real-valued (`.toReal ∨ = ⊤`) form of `deterministic_derivative_lower_bound` for both
`oracle1ToP p` and `oracle1`. -/
theorem deterministic_derivative_lower_bound_toReal {p : ℕ} (hp : 1 ≤ p) {β : ℕ → ℝ}
    (hβ : ∀ r ∈ Finset.Icc 1 p, 0 < β r ∧ β r ≤ 1) :
    ∃ c : ℝ, 0 < c ∧
      ∀ {ℐ : Finset ℕ}, ℐ ⊆ Finset.Icc 1 p →
      ∀ {L : ℕ → ℝ}, (∀ r ∈ Finset.Icc 1 p, 0 < L r) →
      ∀ {Δ ε : ℝ}, 0 < Δ → 0 < ε →
      ε ≤ c * (Finset.Icc 1 p).inf' (Finset.nonempty_Icc.mpr hp)
        (fun r ↦ L r ^ (1 / nu β r) * Δ ^ ((nu β r - 1) / nu β r)) →
      (c * (Finset.Icc 1 p).inf' (Finset.nonempty_Icc.mpr hp)
          (fun r ↦ L r ^ (1 / (nu β r - 1)) * Δ * ε ^ (-(nu β r / (nu β r - 1)))) ≤
          (detQueryComplexity p ℐ β L Δ ε (oracle1ToP p) : ENNReal).toReal ∨
        detQueryComplexity p ℐ β L Δ ε (oracle1ToP p) = ⊤) ∧
      (c * (Finset.Icc 1 p).inf' (Finset.nonempty_Icc.mpr hp)
          (fun r ↦ L r ^ (1 / (nu β r - 1)) * Δ * ε ^ (-(nu β r / (nu β r - 1)))) ≤
          (detQueryComplexity p ℐ β L Δ ε oracle1 : ENNReal).toReal ∨
        detQueryComplexity p ℐ β L Δ ε oracle1 = ⊤) := by
  obtain ⟨c, hc0, hmain⟩ := deterministic_derivative_lower_bound hp hβ
  refine ⟨c, hc0, fun {ℐ} hℐ {L} hL {Δ ε} hΔ hε0 hε_ub ↦ ?_⟩
  obtain ⟨h1, h2⟩ := hmain hℐ hL hΔ hε0 hε_ub
  exact ⟨toReal_or_eq_top_of_ofReal_le_enat h1, toReal_or_eq_top_of_ofReal_le_enat h2⟩

end DeterministicLowerBound

end Papers.arxiv_2610_16295

end
