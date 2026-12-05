module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sheheryar Mehmood, Florian Knoll, Peter
   Ochs, "Understanding the Curse of Unrolling", arXiv:2602.19733 (v1),
   https://arxiv.org/abs/2602.19733. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Order.Filter.Extr
public import Papers.arxiv_2602_19733.FixedPointIFT

import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.Finset.Max
import Mathlib.Topology.Order.Compact

/-!
# The Curse of Unrolling, Truncation Budget Reallocation, and Optimal Truncation Convexity

Formalization of Sections 3 and 4 (and the proof of Lemma 11 in Appendix A) of
`arXiv:2602.19733v1` (*Understanding the Curse of Unrolling*):

1. **Extremal finite-horizon AD error indices** (`ssec:curse:forward`, `ssec:curse:reverse`,
   `rem:AD:conv:Late:Start` (ii)): existence of the worst-case forward-mode error index
   `kDot ∈ {0, …, K}` maximizing `fwdErr` and the best-case reverse-mode truncation index
   `kBar ∈ {0, …, K}` minimizing `revErr` (in particular improving upon full reverse-mode
   unrolling `k = 0`).
2. **Transient curse factor and late-start attenuation** (`sec:curse`, `thm:AD:conv:Late:Start`,
   `rem:AD:conv:Late:Start` (i)): algebraic, monotonicity, peak-bound, and asymptotic properties
   of `curseFactor ρ k = k * ρ^(k - 1)`, exact step-growth vs decay thresholds, convergence to `0`
   for `ρ ∈ [0, 1)`, and the non-asymptotic upper bound `adUpperBound` with multiplicative
   late-start attenuation `ρ ^ T'` and monotonicity in `(ρ, Γ, e₀)` and `T'`.
3. **Computational budget reallocation** (`ssec:truncation:realloc`): fixed-budget unrolling cost
   `unrollingCost`, reallocated total algorithm iterations `K' = K + ω T`, idle pre-truncation
   iterations `T' = T + ω T`, budget invariance, and the concrete `K = 500, T = 100, ω = 3`
   reallocation example.
4. **Optimal truncation optimization problem** (`prob:optimal:T`,
   `lem:optimal:T:strictly:convex:problem`): continuous relaxation `truncationObj` on `[0, K]`,
   agreement with `adUpperBound` at integer truncation indices, exponential representation,
   closed-form first and second derivatives, convexity and strict convexity on `[0, K]`,
   existence and uniqueness of the relaxed optimal truncation index `T* ∈ [0, K]`, and discrete
   floor/ceiling rounding feasibility and objective comparison.

## Source correspondence

- `ssec:curse:forward`, `ssec:curse:reverse`, `rem:AD:conv:Late:Start` (ii)
  (`main.tex:306-310, 362`): `exists_max_fwdErr_index`, `exists_min_revErr_index`,
  `exists_revErr_le_fullSweep`.
- `sec:curse` Sections 3.3–3.4 & `rem:AD:conv:Late:Start` (i) (`main.tex:310-327, 353-361`):
  `curseFactor`, `curseFactor_lt_succ_iff`, `curseFactor_one_lt_two_of_gt_half`,
  `curseFactor_succ_le_iff`, `tendsto_curseFactor_zero`, `curseFactor_mono_rho`,
  `curseFactor_le_peak`, `curseFactor_peak_mono`, `adUpperBound`, `adUpperBound_eq_attenuated`,
  `adUpperBound_mono`, `adUpperBound_anti_lateStart`, `tendsto_adUpperBound_lateStart`.
- `ssec:truncation:realloc` (`main.tex:388-395`): `unrollingCost`, `reallocAlgIters`,
  `reallocIdleIters`, `unrollingCost_realloc_eq`, `reallocIdleIters_eq_sub`,
  `example_budget_reallocation`.
- `prob:optimal:T`, `lem:optimal:T:strictly:convex:problem` (`main.tex:397-409, 495-510`):
  `truncationObj`, `truncationObj_nat_eq_adUpperBound`, `exists_min_discrete_truncationObj`,
  `truncationObj_eq_exp`, `hasDerivAt_truncationObj`, `deriv_truncationObj`,
  `hasDerivAt_deriv_truncationObj`, `iteratedDeriv_two_truncationObj`,
  `convexOn_truncationObj`, `strictConvexOn_truncationObj`, `convexOn_optimalTruncation`,
  `strictConvexOn_optimalTruncation`, `existsUnique_min_truncationObj`,
  `existsUnique_min_optimalTruncation`, `truncationObj_min_le_floor`,
  `truncationObj_discrete_rounding_feasible`.

## Formalization notes

None in this module (under standard Lean axioms).
-/

public section

open Filter Topology

namespace Papers.arxiv_2602_19733

section ExtremalErrorIndices

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
variable {U : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]

/-- Over any finite unrolling horizon `{0, …, K}`, there exists an iteration index `kDot ≤ K` at
which the forward-mode derivative error `fwdErr` attains its finite-horizon maximum. -/
theorem exists_max_fwdErr_index {A : X → U → X} (x₀ : U → X) (Xdot₀ : U → (U →L[ℝ] X))
    {ρ : U → ℝ} (hA : IsC1Contraction A ρ) (K : ℕ) (u : U) :
    ∃ kDot ≤ K, ∀ k ≤ K, fwdErr A x₀ Xdot₀ ρ hA k u ≤ fwdErr A x₀ Xdot₀ ρ hA kDot u := by
  have hne : (Finset.range (K + 1)).Nonempty :=
    Finset.nonempty_range_iff.mpr (Nat.succ_ne_zero K)
  obtain ⟨kDot, hkDot_mem, hkDot_max⟩ :=
    Finset.exists_max_image (Finset.range (K + 1)) (fun k ↦ fwdErr A x₀ Xdot₀ ρ hA k u) hne
  refine ⟨kDot, Nat.lt_succ_iff.mp (Finset.mem_range.mp hkDot_mem), fun k hk ↦ ?_⟩
  exact hkDot_max k (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))

/-- Over any finite unrolling horizon `{0, …, K}`, there exists a truncation index `kBar ≤ K` at
which the reverse-mode derivative error `revErr` attains its finite-horizon minimum. -/
theorem exists_min_revErr_index {A : X → U → X} (x₀ : U → X) {ρ : U → ℝ}
    (hA : IsC1Contraction A ρ) (K : ℕ) (u : U) :
    ∃ kBar ≤ K, ∀ k ≤ K, revErr A x₀ ρ hA K kBar u ≤ revErr A x₀ ρ hA K k u := by
  have hne : (Finset.range (K + 1)).Nonempty :=
    Finset.nonempty_range_iff.mpr (Nat.succ_ne_zero K)
  obtain ⟨kBar, hkBar_mem, hkBar_min⟩ :=
    Finset.exists_max_image (Finset.range (K + 1)) (fun k ↦ -revErr A x₀ ρ hA K k u) hne
  refine ⟨kBar, Nat.lt_succ_iff.mp (Finset.mem_range.mp hkBar_mem), fun k hk ↦ ?_⟩
  exact neg_le_neg_iff.mp (hkBar_min k (Finset.mem_range.mpr (Nat.lt_succ_of_le hk)))

/-- Truncating reverse-mode AD at the optimal index `kBar ≤ K` yields a derivative error no
larger than propagating the backward sweep all the way to `k = 0`. -/
theorem exists_revErr_le_fullSweep {A : X → U → X} (x₀ : U → X) {ρ : U → ℝ}
    (hA : IsC1Contraction A ρ) (K : ℕ) (u : U) :
    ∃ kBar ≤ K,
      (∀ k ≤ K, revErr A x₀ ρ hA K kBar u ≤ revErr A x₀ ρ hA K k u) ∧
        revErr A x₀ ρ hA K kBar u ≤ revErr A x₀ ρ hA K 0 u := by
  obtain ⟨kBar, hkBar, hmin⟩ := exists_min_revErr_index x₀ hA K u
  exact ⟨kBar, hkBar, hmin, hmin 0 (Nat.zero_le K)⟩

end ExtremalErrorIndices

section CurseFactorAndAttenuation

/-- Transient curse-of-unrolling factor `k * ρ^(k - 1)` governing the growing-then-decaying
accumulated iterate-error contribution in non-asymptotic AD error bounds. -/
noncomputable def curseFactor (ρ : ℝ) (k : ℕ) : ℝ :=
  (k : ℝ) * ρ ^ (k - 1)

/-- Definitional unfolding of `curseFactor`. -/
theorem curseFactor_def (ρ : ℝ) (k : ℕ) :
    curseFactor ρ k = (k : ℝ) * ρ ^ (k - 1) := by rfl

/-- At `k = 0`, the transient curse factor vanishes. -/
@[simp]
theorem curseFactor_zero (ρ : ℝ) : curseFactor ρ 0 = 0 := by
  simp [curseFactor_def]

/-- At `k = 1`, the transient curse factor equals `1`. -/
@[simp]
theorem curseFactor_one (ρ : ℝ) : curseFactor ρ 1 = 1 := by
  simp [curseFactor_def]

/-- Evaluation of `curseFactor` at a successor index `k + 1`. -/
theorem curseFactor_succ (ρ : ℝ) (k : ℕ) :
    curseFactor ρ (k + 1) = ((k : ℝ) + 1) * ρ ^ k := by
  rw [curseFactor_def]
  simp

/-- Nonnegativity of `curseFactor ρ k` for `0 ≤ ρ`. -/
theorem curseFactor_nonneg {ρ : ℝ} (hρ : 0 ≤ ρ) (k : ℕ) : 0 ≤ curseFactor ρ k := by
  rw [curseFactor_def]
  exact mul_nonneg (Nat.cast_nonneg k) (pow_nonneg hρ _)

/-- Exact characterization of strict one-step growth of `curseFactor`: for `0 < ρ`,
`curseFactor ρ k < curseFactor ρ (k + 1)` holds if and only if `k * (1 - ρ) < ρ`. -/
theorem curseFactor_lt_succ_iff {ρ : ℝ} (hρ : 0 < ρ) {k : ℕ} :
    curseFactor ρ k < curseFactor ρ (k + 1) ↔ (k : ℝ) * (1 - ρ) < ρ := by
  cases k with
  | zero =>
    simp [hρ]
  | succ m =>
    rw [curseFactor_succ, curseFactor_succ, pow_succ]
    have hpow : 0 < ρ ^ m := pow_pos hρ m
    rw [show (((m + 1 : ℕ) : ℝ) + 1) * (ρ ^ m * ρ) = (((m : ℝ) + 2) * ρ) * ρ ^ m by
      push_cast; ring]
    rw [mul_lt_mul_iff_left₀ hpow]
    push_cast
    constructor <;> intro h <;> linarith

/-- Whenever `1 / 2 < ρ`, the transient curse factor strictly increases from `k = 1` to
`k = 2`. -/
theorem curseFactor_one_lt_two_of_gt_half {ρ : ℝ} (hρ : 1 / 2 < ρ) :
    curseFactor ρ 1 < curseFactor ρ 2 := by
  have hρ_pos : 0 < ρ := by linarith
  rw [curseFactor_lt_succ_iff hρ_pos]
  norm_num
  linarith

/-- Exact characterization of one-step weak decay of `curseFactor`: for `0 < ρ`,
`curseFactor ρ (k + 1) ≤ curseFactor ρ k` holds if and only if `ρ ≤ k * (1 - ρ)`. -/
theorem curseFactor_succ_le_iff {ρ : ℝ} (hρ : 0 < ρ) {k : ℕ} :
    curseFactor ρ (k + 1) ≤ curseFactor ρ k ↔ ρ ≤ (k : ℝ) * (1 - ρ) := by
  rw [← not_lt, curseFactor_lt_succ_iff hρ, not_lt]

/-- For any contraction factor `ρ ∈ [0, 1)`, the transient curse factor `k * ρ^(k - 1)` converges
to `0` as `k → ∞`. -/
theorem tendsto_curseFactor_zero {ρ : ℝ} (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ < 1) :
    Tendsto (curseFactor ρ) atTop (𝓝 0) := by
  rw [← tendsto_add_atTop_iff_nat 1]
  have h1 : Tendsto (fun m : ℕ ↦ (m : ℝ) ^ 1 * ρ ^ m) atTop (𝓝 0) :=
    tendsto_pow_const_mul_const_pow_of_lt_one 1 hρ₀ hρ₁
  have h2 : Tendsto (fun m : ℕ ↦ ρ ^ m) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one hρ₀ hρ₁
  have hsum : Tendsto (fun m : ℕ ↦ (m : ℝ) ^ 1 * ρ ^ m + ρ ^ m) atTop (𝓝 (0 + 0)) :=
    h1.add h2
  rw [add_zero] at hsum
  refine hsum.congr fun m ↦ ?_
  rw [curseFactor_succ]
  ring

/-- Monotonicity of the transient curse factor `k * ρ^(k - 1)` in the contraction rate
`ρ ≥ 0`. -/
theorem curseFactor_mono_rho {ρ₁ ρ₂ : ℝ} (hρ₁ : 0 ≤ ρ₁) (hρ : ρ₁ ≤ ρ₂) (k : ℕ) :
    curseFactor ρ₁ k ≤ curseFactor ρ₂ k := by
  rw [curseFactor_def, curseFactor_def]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hρ₁ hρ _) (Nat.cast_nonneg k)

/-- Global unimodal upper bound on the transient curse factor: for `ρ ∈ (0, 1)`,
`curseFactor ρ k` attains its global maximum over `ℕ` at `⌈ρ / (1 - ρ)⌉₊`. -/
theorem curseFactor_le_peak {ρ : ℝ} (hρ₀ : 0 < ρ) (hρ₁ : ρ < 1) (k : ℕ) :
    curseFactor ρ k ≤ curseFactor ρ (Nat.ceil (ρ / (1 - ρ))) := by
  set kPeak := Nat.ceil (ρ / (1 - ρ))
  rcases le_total k kPeak with hk | hk
  · have hdown : ∀ d : ℕ, ∀ m ≤ kPeak, kPeak - m = d →
        curseFactor ρ m ≤ curseFactor ρ kPeak := by
      intro d
      induction d with
      | zero =>
        intro m hm hd
        have heq : m = kPeak := by omega
        subst heq
        exact le_rfl
      | succ d ih =>
        intro m hm hd
        have hm_lt : m < kPeak := by omega
        have hstep : curseFactor ρ m < curseFactor ρ (m + 1) := by
          rw [curseFactor_lt_succ_iff hρ₀]
          have hceil : (m : ℝ) < ρ / (1 - ρ) := Nat.lt_ceil.mp hm_lt
          exact (lt_div_iff₀ (sub_pos.mpr hρ₁)).mp hceil
        exact le_of_lt (lt_of_lt_of_le hstep (ih (m + 1) (by omega) (by omega)))
    exact hdown (kPeak - k) k hk rfl
  · have hup : ∀ d : ℕ, ∀ m : ℕ, kPeak ≤ m → m - kPeak = d →
        curseFactor ρ m ≤ curseFactor ρ kPeak := by
      intro d
      induction d with
      | zero =>
        intro m hm hd
        have heq : m = kPeak := by omega
        subst heq
        exact le_rfl
      | succ d ih =>
        intro m hm hd
        obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
        have hm'_ge : kPeak ≤ m' := by omega
        have hstep : curseFactor ρ (m' + 1) ≤ curseFactor ρ m' := by
          rw [curseFactor_succ_le_iff hρ₀]
          have hceil : ρ / (1 - ρ) ≤ (m' : ℝ) := Nat.ceil_le.mp hm'_ge
          exact (div_le_iff₀ (sub_pos.mpr hρ₁)).mp hceil
        exact le_trans hstep (ih m' hm'_ge (by omega))
    exact hup (k - kPeak) k hk rfl

/-- Monotonicity of the peak transient-growth index `⌈ρ / (1 - ρ)⌉₊` in `ρ ∈ (0, 1)`. -/
theorem curseFactor_peak_mono {ρ₁ ρ₂ : ℝ} (_hρ₁ : 0 < ρ₁) (hρ : ρ₁ ≤ ρ₂) (hρ₂ : ρ₂ < 1) :
    Nat.ceil (ρ₁ / (1 - ρ₁)) ≤ Nat.ceil (ρ₂ / (1 - ρ₂)) := by
  apply Nat.ceil_mono
  have h1 : 0 < 1 - ρ₁ := by linarith
  have h2 : 0 < 1 - ρ₂ := by linarith
  rw [div_le_div_iff₀ h1 h2]
  nlinarith

/-- Non-asymptotic upper bound `ρ^k * d₀ + k * ρ^(k + T' - 1) * Γ * e₀` on the late-started
AD derivative error after `T'` idle iterations and `k` differentiated iterations. -/
noncomputable def adUpperBound (ρ d₀ Γ e₀ : ℝ) (T' k : ℕ) : ℝ :=
  ρ ^ k * d₀ + (k : ℝ) * ρ ^ (k + T' - 1) * Γ * e₀

/-- Definitional unfolding of `adUpperBound`. -/
theorem adUpperBound_def (ρ d₀ Γ e₀ : ℝ) (T' k : ℕ) :
    adUpperBound ρ d₀ Γ e₀ T' k = ρ ^ k * d₀ + (k : ℝ) * ρ ^ (k + T' - 1) * Γ * e₀ := by rfl

/-- At `k = 0` differentiated iterations, `adUpperBound` reduces to the initial derivative error
`d₀`. -/
@[simp]
theorem adUpperBound_zero (ρ d₀ Γ e₀ : ℝ) (T' : ℕ) :
    adUpperBound ρ d₀ Γ e₀ T' 0 = d₀ := by
  simp [adUpperBound_def]

/-- Factorization of `adUpperBound` showing that late-starting after `T'` idle iterations
multiplies the transient curse term `curseFactor ρ k * Γ * e₀` by the attenuation factor
`ρ ^ T'`. -/
theorem adUpperBound_eq_attenuated (ρ d₀ Γ e₀ : ℝ) (T' k : ℕ) :
    adUpperBound ρ d₀ Γ e₀ T' k = ρ ^ k * d₀ + ρ ^ T' * (curseFactor ρ k * Γ * e₀) := by
  cases k with
  | zero =>
    simp [adUpperBound_def]
  | succ m =>
    rw [adUpperBound_def, curseFactor_succ]
    have hexp : m + 1 + T' - 1 = m + T' := by omega
    rw [hexp, pow_add]
    push_cast
    ring

/-- Monotonicity of `adUpperBound` with respect to the contraction modulus `ρ`, derivative
Lipschitz factor `Γ`, and initial iterate error `e₀`. -/
theorem adUpperBound_mono {ρ₁ ρ₂ d₀ Γ₁ Γ₂ e₁ e₂ : ℝ}
    (hρ₁ : 0 ≤ ρ₁) (hρ : ρ₁ ≤ ρ₂) (hd₀ : 0 ≤ d₀)
    (hΓ₁ : 0 ≤ Γ₁) (hΓ : Γ₁ ≤ Γ₂) (he₁ : 0 ≤ e₁) (he : e₁ ≤ e₂)
    (T' k : ℕ) :
    adUpperBound ρ₁ d₀ Γ₁ e₁ T' k ≤ adUpperBound ρ₂ d₀ Γ₂ e₂ T' k := by
  rw [adUpperBound_def, adUpperBound_def]
  have hρ₂ : 0 ≤ ρ₂ := hρ₁.trans hρ
  have hΓ₂ : 0 ≤ Γ₂ := hΓ₁.trans hΓ
  have hterm1 : ρ₁ ^ k * d₀ ≤ ρ₂ ^ k * d₀ :=
    mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hρ₁ hρ k) hd₀
  have hk_pow : (k : ℝ) * ρ₁ ^ (k + T' - 1) ≤ (k : ℝ) * ρ₂ ^ (k + T' - 1) :=
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hρ₁ hρ _) (Nat.cast_nonneg k)
  have hk_Γ : (k : ℝ) * ρ₁ ^ (k + T' - 1) * Γ₁ ≤ (k : ℝ) * ρ₂ ^ (k + T' - 1) * Γ₂ :=
    mul_le_mul hk_pow hΓ hΓ₁ (mul_nonneg (Nat.cast_nonneg k) (pow_nonneg hρ₂ _))
  have hterm2 :
      (k : ℝ) * ρ₁ ^ (k + T' - 1) * Γ₁ * e₁ ≤ (k : ℝ) * ρ₂ ^ (k + T' - 1) * Γ₂ * e₂ :=
    mul_le_mul hk_Γ he he₁
      (mul_nonneg (mul_nonneg (Nat.cast_nonneg k) (pow_nonneg hρ₂ _)) hΓ₂)
  exact add_le_add hterm1 hterm2

/-- Increasing the late-start horizon `T'` monotonically decreases `adUpperBound` whenever
`ρ ∈ [0, 1]` and `Γ, e₀ ≥ 0`. -/
theorem adUpperBound_anti_lateStart {ρ d₀ Γ e₀ : ℝ}
    (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ ≤ 1) (hΓ : 0 ≤ Γ) (he₀ : 0 ≤ e₀)
    {T₁' T₂' : ℕ} (hT' : T₁' ≤ T₂') (k : ℕ) :
    adUpperBound ρ d₀ Γ e₀ T₂' k ≤ adUpperBound ρ d₀ Γ e₀ T₁' k := by
  rw [adUpperBound_eq_attenuated, adUpperBound_eq_attenuated]
  have hcf_nonneg : 0 ≤ curseFactor ρ k * Γ * e₀ :=
    mul_nonneg (mul_nonneg (curseFactor_nonneg hρ₀ k) hΓ) he₀
  have hpow : ρ ^ T₂' ≤ ρ ^ T₁' := pow_le_pow_of_le_one hρ₀ hρ₁ hT'
  exact add_le_add_right (mul_le_mul_of_nonneg_right hpow hcf_nonneg) (ρ ^ k * d₀)

/-- As the number of idle pre-truncation iterations `T' → ∞` with `ρ ∈ [0, 1)`, the transient
curse contribution in `adUpperBound` vanishes and the bound converges to pure contraction
`ρ ^ k * d₀`. -/
theorem tendsto_adUpperBound_lateStart {ρ : ℝ} (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ < 1)
    (d₀ Γ e₀ : ℝ) (k : ℕ) :
    Tendsto (fun T' : ℕ ↦ adUpperBound ρ d₀ Γ e₀ T' k) atTop (𝓝 (ρ ^ k * d₀)) := by
  have hpow : Tendsto (fun T' : ℕ ↦ ρ ^ T') atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one hρ₀ hρ₁
  have hatt := (hpow.mul_const (curseFactor ρ k * Γ * e₀)).const_add (ρ ^ k * d₀)
  rw [zero_mul, add_zero] at hatt
  exact hatt.congr fun T' ↦ (adUpperBound_eq_attenuated ρ d₀ Γ e₀ T' k).symm

end CurseFactorAndAttenuation

section BudgetReallocation

/-- Combined computational cost `algIters + ω * derivIters` of running `algIters` primal algorithm
steps and `derivIters` AD sweep steps at relative AD step-cost multiplier `ω`. -/
noncomputable def unrollingCost (ω algIters derivIters : ℝ) : ℝ :=
  algIters + ω * derivIters

/-- Definitional unfolding of `unrollingCost`. -/
theorem unrollingCost_def (ω algIters derivIters : ℝ) :
    unrollingCost ω algIters derivIters = algIters + ω * derivIters := by rfl

/-- Total number of primal algorithm iterations `K' = K + ω * T` obtained by reallocating the
budget saved from truncating `T` derivative steps into additional primal steps. -/
noncomputable def reallocAlgIters (K T ω : ℝ) : ℝ :=
  K + ω * T

/-- Definitional unfolding of `reallocAlgIters`. -/
theorem reallocAlgIters_def (K T ω : ℝ) :
    reallocAlgIters K T ω = K + ω * T := by rfl

/-- Number of idle (undifferentiated) primal algorithm iterations `T' = T + ω * T` executed prior
to starting the truncated derivative recursion under fixed-budget reallocation. -/
noncomputable def reallocIdleIters (T ω : ℝ) : ℝ :=
  T + ω * T

/-- Definitional unfolding of `reallocIdleIters`. -/
theorem reallocIdleIters_def (T ω : ℝ) :
    reallocIdleIters T ω = T + ω * T := by rfl

/-- Fixed-budget invariance: running `reallocAlgIters K T ω` primal iterations and `K - T`
differentiated iterations incurs the exact same computational cost as running `K` primal and `K`
differentiated iterations without truncation. -/
theorem unrollingCost_realloc_eq (K T ω : ℝ) :
    unrollingCost ω (reallocAlgIters K T ω) (K - T) = unrollingCost ω K K := by
  rw [unrollingCost_def, unrollingCost_def, reallocAlgIters_def]
  ring

/-- Identity relating total reallocated primal iterations, differentiated iterations `K - T`, and
idle pre-truncation iterations `reallocIdleIters T ω`. -/
theorem reallocIdleIters_eq_sub (K T ω : ℝ) :
    reallocAlgIters K T ω - (K - T) = reallocIdleIters T ω := by
  rw [reallocAlgIters_def, reallocIdleIters_def]
  ring

/-- Concrete computational budget reallocation verification for baseline horizon `K = 500`, `20%`
derivative reduction (`T = 100`, leaving `400` derivative steps), and reverse-mode cost factor
`ω = 3` (`K' = 800` total primal steps, `T' = 400` idle steps, and invariant budget `2000`). -/
theorem example_budget_reallocation :
    (500 : ℝ) - 100 = 0.8 * 500 ∧
      (500 : ℝ) - 100 = 400 ∧
      reallocAlgIters 500 100 3 = 800 ∧
      reallocIdleIters 100 3 = 400 ∧
      unrollingCost 3 (reallocAlgIters 500 100 3) (500 - 100) = 2000 ∧
      unrollingCost 3 500 500 = 2000 := by
  rw [reallocAlgIters_def, reallocIdleIters_def, unrollingCost_def, unrollingCost_def]
  norm_num

end BudgetReallocation

section OptimalTruncation

/-- Continuous objective `ρ^(K - T) * d₀ + (K - T) * ρ^(K + ω T - 1) * Γ * e₀` of the relaxed
optimal truncation problem for `T ∈ [0, K]`. -/
noncomputable def truncationObj (ρ d₀ Γ e₀ ω : ℝ) (K : ℕ) (T : ℝ) : ℝ :=
  ρ ^ ((K : ℝ) - T) * d₀ + ((K : ℝ) - T) * ρ ^ ((K : ℝ) + ω * T - 1) * Γ * e₀

/-- Definitional unfolding of `truncationObj`. -/
theorem truncationObj_def (ρ d₀ Γ e₀ ω : ℝ) (K : ℕ) (T : ℝ) :
    truncationObj ρ d₀ Γ e₀ ω K T =
      ρ ^ ((K : ℝ) - T) * d₀ + ((K : ℝ) - T) * ρ ^ ((K : ℝ) + ω * T - 1) * Γ * e₀ := by rfl

/-- At `T = K` (zero differentiated steps), `truncationObj` evaluates to `d₀`. -/
@[simp]
theorem truncationObj_at_horizon (ρ d₀ Γ e₀ ω : ℝ) (K : ℕ) :
    truncationObj ρ d₀ Γ e₀ ω K (K : ℝ) = d₀ := by
  rw [truncationObj_def]
  simp

/-- At any integer truncation index `T ≤ K` and integer cost factor `ω : ℕ`, the continuous
relaxation `truncationObj` coincides with the discrete late-start upper bound `adUpperBound` at
`T' = T + ω * T` idle steps and `k = K - T` differentiated steps. -/
theorem truncationObj_nat_eq_adUpperBound (ρ d₀ Γ e₀ : ℝ) (ω : ℕ) {T K : ℕ} (hTK : T ≤ K) :
    truncationObj ρ d₀ Γ e₀ (ω : ℝ) K (T : ℝ) =
      adUpperBound ρ d₀ Γ e₀ (T + ω * T) (K - T) := by
  rcases eq_or_lt_of_le hTK with rfl | hlt
  · simp
  · rw [truncationObj_def, adUpperBound_def]
    have hsub : (K : ℝ) - (T : ℝ) = ((K - T : ℕ) : ℝ) := (Nat.cast_sub hTK).symm
    have hexp : (K : ℝ) + (ω : ℝ) * (T : ℝ) - 1 = ((K - T + (T + ω * T) - 1 : ℕ) : ℝ) := by
      have hsum : K - T + (T + ω * T) = K + ω * T := by omega
      have hpos : 1 ≤ K + ω * T := by omega
      rw [hsum, Nat.cast_sub hpos]
      push_cast
      ring
    rw [hsub, hexp, Real.rpow_natCast, Real.rpow_natCast]

/-- Existence of a discrete optimal truncation index `TStar ∈ {0, …, K}` minimizing
`truncationObj` over integer truncation choices. -/
theorem exists_min_discrete_truncationObj (ρ d₀ Γ e₀ ω : ℝ) (K : ℕ) :
    ∃ TStar ≤ K, ∀ T ≤ K,
      truncationObj ρ d₀ Γ e₀ ω K (TStar : ℝ) ≤ truncationObj ρ d₀ Γ e₀ ω K (T : ℝ) := by
  have hne : (Finset.range (K + 1)).Nonempty :=
    Finset.nonempty_range_iff.mpr (Nat.succ_ne_zero K)
  obtain ⟨TStar, hmem, hmax⟩ :=
    Finset.exists_max_image (Finset.range (K + 1))
      (fun T : ℕ ↦ -truncationObj ρ d₀ Γ e₀ ω K (T : ℝ)) hne
  refine ⟨TStar, Nat.lt_succ_iff.mp (Finset.mem_range.mp hmem), fun T hT ↦ ?_⟩
  exact neg_le_neg_iff.mp (hmax T (Finset.mem_range.mpr (Nat.lt_succ_of_le hT)))

/-- Exponential representation `A e^(δ T) + B (K - T) e^(-ω δ T)` of `truncationObj` for `0 < ρ`,
with `A = ρ^K d₀`, `B = ρ^(K - 1) Γ e₀`, and `δ = -log ρ`. -/
theorem truncationObj_eq_exp {ρ : ℝ} (hρ : 0 < ρ) (d₀ Γ e₀ ω : ℝ) (K : ℕ) (T : ℝ) :
    let A := ρ ^ K * d₀
    let B := ρ ^ ((K : ℝ) - 1) * Γ * e₀
    let δ := -Real.log ρ
    truncationObj ρ d₀ Γ e₀ ω K T =
      A * Real.exp (δ * T) + B * ((K : ℝ) - T) * Real.exp (-ω * δ * T) := by
  dsimp only
  rw [truncationObj_def]
  have h1 : ρ ^ ((K : ℝ) - T) = ρ ^ K * Real.exp (-Real.log ρ * T) := by
    rw [sub_eq_add_neg, Real.rpow_add hρ, Real.rpow_natCast, Real.rpow_def_of_pos hρ (-T)]
    ring_nf
  have h2 : ρ ^ ((K : ℝ) + ω * T - 1) =
      ρ ^ ((K : ℝ) - 1) * Real.exp (-ω * -Real.log ρ * T) := by
    rw [show (K : ℝ) + ω * T - 1 = ((K : ℝ) - 1) + ω * T by ring,
      Real.rpow_add hρ, Real.rpow_def_of_pos hρ (ω * T)]
    ring_nf
  rw [h1, h2]
  ring

/-- First derivative of `truncationObj` at `T` in exponential form:
`h'(T) = A δ e^(δ T) + B e^(-ω δ T) (-1 - ω δ (K - T))`. -/
theorem hasDerivAt_truncationObj {ρ : ℝ} (hρ : 0 < ρ) (d₀ Γ e₀ ω : ℝ) (K : ℕ) (T : ℝ) :
    let A := ρ ^ K * d₀
    let B := ρ ^ ((K : ℝ) - 1) * Γ * e₀
    let δ := -Real.log ρ
    HasDerivAt (truncationObj ρ d₀ Γ e₀ ω K)
      (A * δ * Real.exp (δ * T) + B * Real.exp (-ω * δ * T) * (-1 - ω * δ * ((K : ℝ) - T)))
      T := by
  set A := ρ ^ K * d₀
  set B := ρ ^ ((K : ℝ) - 1) * Γ * e₀
  set δ := -Real.log ρ
  have hfun : truncationObj ρ d₀ Γ e₀ ω K =
      fun t ↦ A * Real.exp (δ * t) + B * ((K : ℝ) - t) * Real.exp (-ω * δ * t) := by
    ext t
    exact truncationObj_eq_exp hρ d₀ Γ e₀ ω K t
  rw [hfun]
  have hexp1 : HasDerivAt (fun t : ℝ ↦ Real.exp (δ * t)) (Real.exp (δ * T) * (δ * 1)) T :=
    (Real.hasDerivAt_exp (δ * T)).comp T ((hasDerivAt_id T).const_mul δ)
  have hterm1 : HasDerivAt (fun t : ℝ ↦ A * Real.exp (δ * t))
      (A * (Real.exp (δ * T) * (δ * 1))) T :=
    hexp1.const_mul A
  have hlin : HasDerivAt (fun t : ℝ ↦ B * ((K : ℝ) - t)) (B * (0 - 1)) T :=
    ((hasDerivAt_const T (K : ℝ)).sub (hasDerivAt_id T)).const_mul B
  have hexp2 : HasDerivAt (fun t : ℝ ↦ Real.exp (-ω * δ * t))
      (Real.exp (-ω * δ * T) * (-ω * δ * 1)) T :=
    (Real.hasDerivAt_exp (-ω * δ * T)).comp T ((hasDerivAt_id T).const_mul (-ω * δ))
  have hterm2 := hlin.mul hexp2
  convert hterm1.add hterm2 using 1
  ring

/-- Closed-form expression for `deriv (truncationObj ρ d₀ Γ e₀ ω K) T` when `0 < ρ`. -/
theorem deriv_truncationObj {ρ : ℝ} (hρ : 0 < ρ) (d₀ Γ e₀ ω : ℝ) (K : ℕ) (T : ℝ) :
    let A := ρ ^ K * d₀
    let B := ρ ^ ((K : ℝ) - 1) * Γ * e₀
    let δ := -Real.log ρ
    deriv (truncationObj ρ d₀ Γ e₀ ω K) T =
      A * δ * Real.exp (δ * T) + B * Real.exp (-ω * δ * T) * (-1 - ω * δ * ((K : ℝ) - T)) :=
  (hasDerivAt_truncationObj hρ d₀ Γ e₀ ω K T).deriv

/-- Second derivative of `truncationObj` at `T` in exponential form:
`h''(T) = A δ^2 e^(δ T) + B ω δ e^(-ω δ T) (2 + ω δ (K - T))`. -/
theorem hasDerivAt_deriv_truncationObj {ρ : ℝ} (hρ : 0 < ρ) (d₀ Γ e₀ ω : ℝ) (K : ℕ) (T : ℝ) :
    let A := ρ ^ K * d₀
    let B := ρ ^ ((K : ℝ) - 1) * Γ * e₀
    let δ := -Real.log ρ
    HasDerivAt (deriv (truncationObj ρ d₀ Γ e₀ ω K))
      (A * δ ^ 2 * Real.exp (δ * T) +
        B * ω * δ * Real.exp (-ω * δ * T) * (2 + ω * δ * ((K : ℝ) - T)))
      T := by
  set A := ρ ^ K * d₀
  set B := ρ ^ ((K : ℝ) - 1) * Γ * e₀
  set δ := -Real.log ρ
  have hfun : deriv (truncationObj ρ d₀ Γ e₀ ω K) = fun t ↦
      A * δ * Real.exp (δ * t) + B * Real.exp (-ω * δ * t) * (-1 - ω * δ * ((K : ℝ) - t)) := by
    ext t
    exact deriv_truncationObj hρ d₀ Γ e₀ ω K t
  rw [hfun]
  have hexp1 : HasDerivAt (fun t : ℝ ↦ Real.exp (δ * t)) (Real.exp (δ * T) * (δ * 1)) T :=
    (Real.hasDerivAt_exp (δ * T)).comp T ((hasDerivAt_id T).const_mul δ)
  have hterm1 : HasDerivAt (fun t : ℝ ↦ A * δ * Real.exp (δ * t))
      (A * δ * (Real.exp (δ * T) * (δ * 1))) T :=
    hexp1.const_mul (A * δ)
  have hexp2 : HasDerivAt (fun t : ℝ ↦ B * Real.exp (-ω * δ * t))
      (B * (Real.exp (-ω * δ * T) * (-ω * δ * 1))) T :=
    ((Real.hasDerivAt_exp (-ω * δ * T)).comp T
      ((hasDerivAt_id T).const_mul (-ω * δ))).const_mul B
  have hlin : HasDerivAt (fun t : ℝ ↦ -1 - ω * δ * ((K : ℝ) - t))
      (0 - ω * δ * (0 - 1)) T :=
    (hasDerivAt_const T (-1 : ℝ)).sub
      (((hasDerivAt_const T (K : ℝ)).sub (hasDerivAt_id T)).const_mul (ω * δ))
  have hterm2 := hexp2.mul hlin
  convert hterm1.add hterm2 using 1
  ring

/-- Closed-form expression for the second iterated derivative `iteratedDeriv 2` of
`truncationObj` when `0 < ρ`. -/
theorem iteratedDeriv_two_truncationObj {ρ : ℝ} (hρ : 0 < ρ) (d₀ Γ e₀ ω : ℝ) (K : ℕ) (T : ℝ) :
    let A := ρ ^ K * d₀
    let B := ρ ^ ((K : ℝ) - 1) * Γ * e₀
    let δ := -Real.log ρ
    iteratedDeriv 2 (truncationObj ρ d₀ Γ e₀ ω K) T =
      A * δ ^ 2 * Real.exp (δ * T) +
        B * ω * δ * Real.exp (-ω * δ * T) * (2 + ω * δ * ((K : ℝ) - T)) := by
  rw [iteratedDeriv_succ, iteratedDeriv_one]
  exact (hasDerivAt_deriv_truncationObj hρ d₀ Γ e₀ ω K T).deriv

private lemma deriv2_truncationObj_eq {ρ : ℝ} (hρ : 0 < ρ) (d₀ Γ e₀ ω : ℝ) (K : ℕ) (T : ℝ) :
    (deriv^[2] (truncationObj ρ d₀ Γ e₀ ω K)) T =
      (ρ ^ K * d₀) * (-Real.log ρ) ^ 2 * Real.exp (-Real.log ρ * T) +
        (ρ ^ ((K : ℝ) - 1) * Γ * e₀) * ω * (-Real.log ρ) *
          Real.exp (-ω * (-Real.log ρ) * T) * (2 + ω * (-Real.log ρ) * ((K : ℝ) - T)) := by
  change deriv (deriv (truncationObj ρ d₀ Γ e₀ ω K)) T = _
  exact (hasDerivAt_deriv_truncationObj hρ d₀ Γ e₀ ω K T).deriv

/-- Convexity of the relaxed optimal truncation objective `truncationObj` on `[0, K]` for
`ρ ∈ (0, 1)` and nonnegative problem constants `d₀, Γ, e₀, ω ≥ 0`. -/
theorem convexOn_truncationObj {ρ d₀ Γ e₀ ω : ℝ}
    (hρ₀ : 0 < ρ) (hρ₁ : ρ < 1) (hd₀ : 0 ≤ d₀) (hΓ : 0 ≤ Γ) (he₀ : 0 ≤ e₀) (hω : 0 ≤ ω)
    (K : ℕ) :
    ConvexOn ℝ (Set.Icc 0 (K : ℝ)) (truncationObj ρ d₀ Γ e₀ ω K) := by
  have hdf : Differentiable ℝ (truncationObj ρ d₀ Γ e₀ ω K) := fun T ↦
    (hasDerivAt_truncationObj hρ₀ d₀ Γ e₀ ω K T).differentiableAt
  have hddf : Differentiable ℝ (deriv (truncationObj ρ d₀ Γ e₀ ω K)) := fun T ↦
    (hasDerivAt_deriv_truncationObj hρ₀ d₀ Γ e₀ ω K T).differentiableAt
  refine convexOn_of_deriv2_nonneg' (convex_Icc 0 (K : ℝ)) hdf.differentiableOn
    hddf.differentiableOn fun T hT ↦ ?_
  rw [deriv2_truncationObj_eq hρ₀ d₀ Γ e₀ ω K T]
  have hδ : 0 < -Real.log ρ := neg_pos.mpr (Real.log_neg hρ₀ hρ₁)
  have hA : 0 ≤ ρ ^ K * d₀ := mul_nonneg (pow_nonneg hρ₀.le K) hd₀
  have hB : 0 ≤ ρ ^ ((K : ℝ) - 1) * Γ * e₀ :=
    mul_nonneg (mul_nonneg (Real.rpow_pos_of_pos hρ₀ _).le hΓ) he₀
  have hKT : 0 ≤ (K : ℝ) - T := sub_nonneg.mpr hT.2
  have h1 : 0 ≤ (ρ ^ K * d₀) * (-Real.log ρ) ^ 2 * Real.exp (-Real.log ρ * T) :=
    mul_nonneg (mul_nonneg hA (sq_nonneg _)) (Real.exp_pos _).le
  have h2_inner : 0 ≤ 2 + ω * (-Real.log ρ) * ((K : ℝ) - T) := by
    have hmul : 0 ≤ ω * (-Real.log ρ) * ((K : ℝ) - T) :=
      mul_nonneg (mul_nonneg hω hδ.le) hKT
    linarith
  have h2 : 0 ≤ (ρ ^ ((K : ℝ) - 1) * Γ * e₀) * ω * (-Real.log ρ) *
      Real.exp (-ω * (-Real.log ρ) * T) * (2 + ω * (-Real.log ρ) * ((K : ℝ) - T)) :=
    mul_nonneg
      (mul_nonneg (mul_nonneg (mul_nonneg hB hω) hδ.le) (Real.exp_pos _).le)
      h2_inner
  exact add_nonneg h1 h2

/-- Strict convexity of the relaxed optimal truncation objective `truncationObj` on `[0, K]` for
`ρ ∈ (0, 1)`, `d₀, Γ, e₀ ≥ 0`, `ω > 0`, and `d₀ > 0 ∨ (e₀ > 0 ∧ Γ > 0)`. -/
theorem strictConvexOn_truncationObj {ρ d₀ Γ e₀ ω : ℝ}
    (hρ₀ : 0 < ρ) (hρ₁ : ρ < 1) (hd₀ : 0 ≤ d₀) (hΓ : 0 ≤ Γ) (he₀ : 0 ≤ e₀) (hω : 0 < ω)
    (hpos : 0 < d₀ ∨ 0 < e₀ ∧ 0 < Γ) (K : ℕ) :
    StrictConvexOn ℝ (Set.Icc 0 (K : ℝ)) (truncationObj ρ d₀ Γ e₀ ω K) := by
  have hdf : Differentiable ℝ (truncationObj ρ d₀ Γ e₀ ω K) := fun T ↦
    (hasDerivAt_truncationObj hρ₀ d₀ Γ e₀ ω K T).differentiableAt
  refine strictConvexOn_of_deriv2_pos (convex_Icc 0 (K : ℝ)) hdf.continuous.continuousOn
    fun T hT_int ↦ ?_
  have hT : T ∈ Set.Icc (0 : ℝ) (K : ℝ) := interior_subset hT_int
  rw [deriv2_truncationObj_eq hρ₀ d₀ Γ e₀ ω K T]
  have hδ : 0 < -Real.log ρ := neg_pos.mpr (Real.log_neg hρ₀ hρ₁)
  have hKT : 0 ≤ (K : ℝ) - T := sub_nonneg.mpr hT.2
  have h2_inner : 0 < 2 + ω * (-Real.log ρ) * ((K : ℝ) - T) := by
    have hmul : 0 ≤ ω * (-Real.log ρ) * ((K : ℝ) - T) :=
      mul_nonneg (mul_nonneg hω.le hδ.le) hKT
    linarith
  rcases hpos with hd₀_pos | ⟨he₀_pos, hΓ_pos⟩
  · have hA_pos : 0 < ρ ^ K * d₀ := mul_pos (pow_pos hρ₀ K) hd₀_pos
    have h1_pos : 0 < (ρ ^ K * d₀) * (-Real.log ρ) ^ 2 * Real.exp (-Real.log ρ * T) :=
      mul_pos (mul_pos hA_pos (sq_pos_of_pos hδ)) (Real.exp_pos _)
    have hB : 0 ≤ ρ ^ ((K : ℝ) - 1) * Γ * e₀ :=
      mul_nonneg (mul_nonneg (Real.rpow_pos_of_pos hρ₀ _).le hΓ) he₀
    have h2_nonneg : 0 ≤ (ρ ^ ((K : ℝ) - 1) * Γ * e₀) * ω * (-Real.log ρ) *
        Real.exp (-ω * (-Real.log ρ) * T) * (2 + ω * (-Real.log ρ) * ((K : ℝ) - T)) :=
      mul_nonneg
        (mul_nonneg (mul_nonneg (mul_nonneg hB hω.le) hδ.le) (Real.exp_pos _).le)
        h2_inner.le
    exact add_pos_of_pos_of_nonneg h1_pos h2_nonneg
  · have hA : 0 ≤ ρ ^ K * d₀ := mul_nonneg (pow_nonneg hρ₀.le K) hd₀
    have h1_nonneg : 0 ≤ (ρ ^ K * d₀) * (-Real.log ρ) ^ 2 * Real.exp (-Real.log ρ * T) :=
      mul_nonneg (mul_nonneg hA (sq_nonneg _)) (Real.exp_pos _).le
    have hB_pos : 0 < ρ ^ ((K : ℝ) - 1) * Γ * e₀ :=
      mul_pos (mul_pos (Real.rpow_pos_of_pos hρ₀ _) hΓ_pos) he₀_pos
    have h2_pos : 0 < (ρ ^ ((K : ℝ) - 1) * Γ * e₀) * ω * (-Real.log ρ) *
        Real.exp (-ω * (-Real.log ρ) * T) * (2 + ω * (-Real.log ρ) * ((K : ℝ) - T)) :=
      mul_pos
        (mul_pos (mul_pos (mul_pos hB_pos hω) hδ) (Real.exp_pos _))
        h2_inner
    exact add_pos_of_nonneg_of_pos h1_nonneg h2_pos

/-- Existence and uniqueness of the optimal truncation index `TStar ∈ [0, K]` minimizing the
relaxed objective `truncationObj` under the strict convexity conditions. -/
theorem existsUnique_min_truncationObj {ρ d₀ Γ e₀ ω : ℝ}
    (hρ₀ : 0 < ρ) (hρ₁ : ρ < 1) (hd₀ : 0 ≤ d₀) (hΓ : 0 ≤ Γ) (he₀ : 0 ≤ e₀) (hω : 0 < ω)
    (hpos : 0 < d₀ ∨ 0 < e₀ ∧ 0 < Γ) (K : ℕ) :
    ∃! TStar : ℝ, TStar ∈ Set.Icc (0 : ℝ) (K : ℝ) ∧
      IsMinOn (truncationObj ρ d₀ Γ e₀ ω K) (Set.Icc 0 (K : ℝ)) TStar := by
  have hdf : Differentiable ℝ (truncationObj ρ d₀ Γ e₀ ω K) := fun T ↦
    (hasDerivAt_truncationObj hρ₀ d₀ Γ e₀ ω K T).differentiableAt
  have hne : (Set.Icc (0 : ℝ) (K : ℝ)).Nonempty := Set.nonempty_Icc.mpr (Nat.cast_nonneg K)
  obtain ⟨TStar, hmem, hmin⟩ :=
    isCompact_Icc.exists_isMinOn hne hdf.continuous.continuousOn
  have hsc : StrictConvexOn ℝ (Set.Icc 0 (K : ℝ)) (truncationObj ρ d₀ Γ e₀ ω K) :=
    strictConvexOn_truncationObj hρ₀ hρ₁ hd₀ hΓ he₀ hω hpos K
  refine ⟨TStar, ⟨hmem, hmin⟩, fun T' ⟨hmem', hmin'⟩ ↦ ?_⟩
  exact hsc.eq_of_isMinOn hmin' hmin hmem' hmem

section PaperCarrierOptimalTruncation

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
variable {U : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]

/-- Convexity of the relaxed optimal truncation problem instantiated at parameter `u : U` for a
parametric `C^1` contraction map `A` with Lipschitz partial derivatives when `ρ(u) ∈ (0, 1)`. -/
theorem convexOn_optimalTruncation {A : X → U → X} (x₀ : U → X) (Xdot₀ : U → (U →L[ℝ] X))
    {ρ Mx Mu κ : U → ℝ} (hA : IsC1Contraction A ρ) (hL : IsLipschitzDeriv A Mx Mu κ)
    {u : U} (hρ_pos : 0 < ρ u) {ω : ℝ} (hω : 0 ≤ ω) (K : ℕ) :
    ConvexOn ℝ (Set.Icc 0 (K : ℝ))
      (truncationObj (ρ u) (fwdErr A x₀ Xdot₀ ρ hA 0 u) (gammaBound ρ Mx Mu κ u)
        (itrErr A x₀ ρ hA 0 u) ω K) :=
  convexOn_truncationObj hρ_pos (hA.lt_one u) (fwdErr_nonneg A x₀ Xdot₀ ρ hA 0 u)
    (gammaBound_nonneg hA hL u) (itrErr_nonneg A x₀ ρ hA 0 u) hω K

/-- Strict convexity of the relaxed optimal truncation problem instantiated at parameter `u : U`
for a parametric `C^1` contraction map `A` with Lipschitz partial derivatives when
`ρ(u) ∈ (0, 1)`, `ω > 0`, and either `fwdErr … 0 u > 0` or both `itrErr … 0 u > 0` and
`gammaBound … u > 0`. -/
theorem strictConvexOn_optimalTruncation {A : X → U → X} (x₀ : U → X)
    (Xdot₀ : U → (U →L[ℝ] X)) {ρ Mx Mu κ : U → ℝ} (hA : IsC1Contraction A ρ)
    (hL : IsLipschitzDeriv A Mx Mu κ) {u : U} (hρ_pos : 0 < ρ u) {ω : ℝ} (hω : 0 < ω)
    (hpos : 0 < fwdErr A x₀ Xdot₀ ρ hA 0 u ∨
      0 < itrErr A x₀ ρ hA 0 u ∧ 0 < gammaBound ρ Mx Mu κ u)
    (K : ℕ) :
    StrictConvexOn ℝ (Set.Icc 0 (K : ℝ))
      (truncationObj (ρ u) (fwdErr A x₀ Xdot₀ ρ hA 0 u) (gammaBound ρ Mx Mu κ u)
        (itrErr A x₀ ρ hA 0 u) ω K) :=
  strictConvexOn_truncationObj hρ_pos (hA.lt_one u) (fwdErr_nonneg A x₀ Xdot₀ ρ hA 0 u)
    (gammaBound_nonneg hA hL u) (itrErr_nonneg A x₀ ρ hA 0 u) hω hpos K

/-- Existence and uniqueness of the relaxed optimal truncation index `TStar ∈ [0, K]` for a
parametric `C^1` contraction map `A` with Lipschitz partial derivatives under the strict
convexity conditions. -/
theorem existsUnique_min_optimalTruncation {A : X → U → X} (x₀ : U → X)
    (Xdot₀ : U → (U →L[ℝ] X)) {ρ Mx Mu κ : U → ℝ} (hA : IsC1Contraction A ρ)
    (hL : IsLipschitzDeriv A Mx Mu κ) {u : U} (hρ_pos : 0 < ρ u) {ω : ℝ} (hω : 0 < ω)
    (hpos : 0 < fwdErr A x₀ Xdot₀ ρ hA 0 u ∨
      0 < itrErr A x₀ ρ hA 0 u ∧ 0 < gammaBound ρ Mx Mu κ u)
    (K : ℕ) :
    ∃! TStar : ℝ, TStar ∈ Set.Icc (0 : ℝ) (K : ℝ) ∧
      IsMinOn (truncationObj (ρ u) (fwdErr A x₀ Xdot₀ ρ hA 0 u) (gammaBound ρ Mx Mu κ u)
        (itrErr A x₀ ρ hA 0 u) ω K) (Set.Icc 0 (K : ℝ)) TStar :=
  existsUnique_min_truncationObj hρ_pos (hA.lt_one u) (fwdErr_nonneg A x₀ Xdot₀ ρ hA 0 u)
    (gammaBound_nonneg hA hL u) (itrErr_nonneg A x₀ ρ hA 0 u) hω hpos K

/-- Discrete floor-rounding feasibility (`⌊TStar⌋₊ ≤ K`) and objective comparison for a
continuous minimizer `TStar ∈ [0, K]` of the relaxed optimal truncation problem. -/
theorem truncationObj_min_le_floor {A : X → U → X} (x₀ : U → X)
    (Xdot₀ : U → (U →L[ℝ] X)) {ρ Mx Mu κ : U → ℝ} (hA : IsC1Contraction A ρ)
    (_hL : IsLipschitzDeriv A Mx Mu κ) {u : U} {ω : ℝ} {K : ℕ} {TStar : ℝ}
    (hTStar_mem : TStar ∈ Set.Icc (0 : ℝ) (K : ℝ))
    (hTStar_min : IsMinOn (truncationObj (ρ u) (fwdErr A x₀ Xdot₀ ρ hA 0 u)
      (gammaBound ρ Mx Mu κ u) (itrErr A x₀ ρ hA 0 u) ω K) (Set.Icc 0 (K : ℝ)) TStar) :
    Nat.floor TStar ≤ K ∧
      truncationObj (ρ u) (fwdErr A x₀ Xdot₀ ρ hA 0 u) (gammaBound ρ Mx Mu κ u)
        (itrErr A x₀ ρ hA 0 u) ω K TStar ≤
      truncationObj (ρ u) (fwdErr A x₀ Xdot₀ ρ hA 0 u) (gammaBound ρ Mx Mu κ u)
        (itrErr A x₀ ρ hA 0 u) ω K (Nat.floor TStar : ℝ) := by
  have hfloor_le : Nat.floor TStar ≤ K := Nat.floor_le_of_le hTStar_mem.2
  exact ⟨hfloor_le, hTStar_min ⟨Nat.cast_nonneg _, Nat.cast_le.mpr hfloor_le⟩⟩

/-- Discrete floor- and ceiling-rounding feasibility (`⌊TStar⌋₊ ≤ K` and `⌈TStar⌉₊ ≤ K`)
together with the floor objective comparison for a continuous minimizer `TStar ∈ [0, K]` of the
relaxed optimal truncation problem. -/
theorem truncationObj_discrete_rounding_feasible {A : X → U → X} (x₀ : U → X)
    (Xdot₀ : U → (U →L[ℝ] X)) {ρ Mx Mu κ : U → ℝ} (hA : IsC1Contraction A ρ)
    (_hL : IsLipschitzDeriv A Mx Mu κ) {u : U} {ω : ℝ} {K : ℕ} {TStar : ℝ}
    (hTStar_mem : TStar ∈ Set.Icc (0 : ℝ) (K : ℝ))
    (hTStar_min : IsMinOn (truncationObj (ρ u) (fwdErr A x₀ Xdot₀ ρ hA 0 u)
      (gammaBound ρ Mx Mu κ u) (itrErr A x₀ ρ hA 0 u) ω K) (Set.Icc 0 (K : ℝ)) TStar) :
    Nat.floor TStar ≤ K ∧ Nat.ceil TStar ≤ K ∧
      truncationObj (ρ u) (fwdErr A x₀ Xdot₀ ρ hA 0 u) (gammaBound ρ Mx Mu κ u)
        (itrErr A x₀ ρ hA 0 u) ω K TStar ≤
      truncationObj (ρ u) (fwdErr A x₀ Xdot₀ ρ hA 0 u) (gammaBound ρ Mx Mu κ u)
        (itrErr A x₀ ρ hA 0 u) ω K (Nat.floor TStar : ℝ) := by
  have hfloor_le : Nat.floor TStar ≤ K := Nat.floor_le_of_le hTStar_mem.2
  have hceil_le : Nat.ceil TStar ≤ K := Nat.ceil_le.mpr hTStar_mem.2
  exact ⟨hfloor_le, hceil_le, hTStar_min ⟨Nat.cast_nonneg _, Nat.cast_le.mpr hfloor_le⟩⟩

end PaperCarrierOptimalTruncation

end OptimalTruncation

end Papers.arxiv_2602_19733
