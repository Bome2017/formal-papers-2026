module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhicheng Liu, Liuquan Yao, Guiying Yan,
   Zhiming Ma, Zechun Hu, "Reliability-Dependent Scaling Laws of Deterministic Identification
   over Binary Symmetric Channels", arXiv:2608.03282 (v1), https://arxiv.org/abs/2608.03282.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_03282.Defs
public import Papers.arxiv_2608_03282.CodingBounds
public import Papers.arxiv_2608_03282.Achievability
public import Papers.arxiv_2608_03282.Converse

import Mathlib.Order.LiminfLimsup

/-!
# Main Rate–Reliability Theorems and Capacity Corollaries for `arXiv:2608.03282v1`

Headline rate–reliability bounds (Theorem 1, ), rate-backoff
asymptotics in the subexponential regime and exponential rate penalty (Remark 1), first-order DID
capacity of the binary symmetric channel (`C_DID(BSC(δ), λ₁, λ₂) = 1`) and strict separation above
Shannon capacity `1 - h₂(δ)`, and concrete non-vacuity witnesses across all three reliability
regimes (`α = 0`, `α = 1 / 2`, `α = 1`) for deterministic identification over `BSC(δ)`.

All declarations in this module are proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2608_03282.maxDIDCard_eq_sSup_of_add_lt_one`:
  Equivalence of `maxDIDCard W n λ₁ λ₂` with the unrestricted supremum over all
  `(λ₁, λ₂)`-achievable DID codes whenever `λ₁ + λ₂ < 1`.
- `Papers.arxiv_2608_03282.theorem_second_order_asymptotics`:
  Theorem 1 across all polynomial reliability exponents
  `α ∈ [0, 1]`, yielding uniform constants `C₁, C₂ > 0` (independent of `ε`, `λ₁`, `λ₂`) such
  that eventually `C₁ / n^((1 - α) / 2) < 1 / 2`, `C₂ / n^(1 - α) < 1 / 2`, and
  `1 - h₂(C₁ / n^((1 - α) / 2)) ≤ R*(BSC(δ), n, λ_{1,n}, λ_{2,n}) ≤ 1 - h₂(C₂ / n^(1 - α))`.
- `Papers.arxiv_2608_03282.theorem_second_order_asymptotics_subexponential`:
  Subexponential specialization for `α ∈ [0, 1)` holding for arbitrary reliability constants
  `0 < c_lo ≤ c_hi`.
- `Papers.arxiv_2608_03282.optimalDIDRate_tendsto_one_of_subexponential`:
  Convergence `R*(BSC(δ), n, λ_{1,n}, λ_{2,n}) → 1` across the subexponential regime `α ∈ [0, 1)`.
- `Papers.arxiv_2608_03282.firstOrderDIDCapacity_bsc_eq_one`:
  First-order DID capacity `C_DID(BSC(δ), λ₁, λ₂) = 1` for all constant error bounds `0 < λ₁, λ₂`
  (Ahlswede–Cai, Section II-A, L227–230).
- `Papers.arxiv_2608_03282.infoCapacity_bsc_lt_firstOrderDIDCapacity`:
  Strict separation `C(BSC(δ)) < C_DID(BSC(δ), λ₁, λ₂)` between Shannon transmission capacity and
  first-order DID capacity (Section II-A, L227–239).
- `Papers.arxiv_2608_03282.didReliabilityExponent`:
  Normalized reliability exponent `E(n) = (-ln η_n) / n` from Remark 1 (L345–353).
- `Papers.arxiv_2608_03282.remark_rate_backoff_asymptotics`:
  Remark 1 rate-backoff sandwich `K₂ E(n) ln(1 / E(n)) ≤ 1 - R_m(n) ≤ K₁ √E(n) ln(1 / E(n))`
  for `α ∈ [0, 1)` with uniform constants `K₁, K₂ > 0`.
- `Papers.arxiv_2608_03282.remark_exponential_rate_penalty`:
  Strict non-vanishing capacity gap `0 < γ ≤ 1 - R_m(n)` in the exponential regime `α = 1` with
  uniform constant `γ > 0`.
- `Papers.arxiv_2608_03282.exists_second_order_did_witness`,
  `Papers.arxiv_2608_03282.exists_second_order_did_witness_const`,
  `Papers.arxiv_2608_03282.exists_second_order_did_witness_exp`:
  Concrete joint non-vacuity witnesses on `BSC(1 / 4)` covering all three regimes `α = 1 / 2`,
  `α = 0`, and `α = 1`.

## Source correspondence

In `arXiv:2608.03282v1`:
- Section II-A, L140–167 (Definition 1, `maxDIDCard`): `maxDIDCard_eq_sSup_of_add_lt_one`.
- Section II-A, L227–239 (`C_DID(W, λ₁, λ₂) = 1` and `C(BSC(δ)) < C_DID(BSC(δ), λ₁, λ₂)`):
  `firstOrderDIDCapacity_bsc_eq_one`, `infoCapacity_bsc_lt_firstOrderDIDCapacity`.
- Section III, Theorem 1 (, L323–343):
  `theorem_second_order_asymptotics`, `theorem_second_order_asymptotics_subexponential`.
- Section III, Remark 1 (L345–353):
  `didReliabilityExponent`, `remark_rate_backoff_asymptotics`, `remark_exponential_rate_penalty`.

## Formalization Notes

See `README.md#formalization-notes` for the explicit non-degeneracy condition
`λ_{1,n} + λ_{2,n} ≤ 1 - ε` (which prevents trivial overlapping decoding regions with
`R_m(n) = 1`) and the small-exponent condition `c_hi < (1 - 2 δ)^2 / 32` in the exponential
regime `α = 1` (ensuring `C₁ < 1 / 2` lies inside the non-trivial binary-entropy domain).
-/

@[expose] public section

namespace Papers.arxiv_2608_03282

open InformationTheory MeasureTheory ProbabilityTheory Filter Finset Set
open scoped BigOperators Topology

/-! ### 1. Theorem 1: Second-Order Rate–Reliability Bounds -/

section SecondOrderTheorem

/-- Whenever `lam1 + lam2 < 1`, every `(lam1, lam2)`-achievable DID code automatically has
injective codewords, so `maxDIDCard W n lam1 lam2` coincides with the unrestricted supremum over
all `(lam1, lam2)`-achievable DID codes. -/
theorem maxDIDCard_eq_sSup_of_add_lt_one {X Y : Type*} [Fintype Y]
    (W : DiscreteChannel X Y) (n : ℕ) {lam1 lam2 : ℝ} (hsum : lam1 + lam2 < 1) :
    maxDIDCard W n lam1 lam2 =
      sSup {N : ℕ | ∃ C : DIDCode X Y n N, IsAchievableDID W C lam1 lam2} := by
  rw [maxDIDCard_def]
  congr 1
  ext N
  constructor
  · rintro ⟨C, _, hC⟩
    exact ⟨C, hC⟩
  · rintro ⟨C, hC⟩
    exact ⟨C, injective_codewords_of_isAchievableDID hsum hC, hC⟩

/-- **Second-Order Rate–Reliability Bounds over the Binary Symmetric Channel**:
for `0 < δ < 1 / 2`, reliability scaling exponent `α ∈ [0, 1]`, and multiplicative scaling
constants `0 < c_lo ≤ c_hi` (satisfying `c_hi < (1 - 2 δ)^2 / 32` when `α = 1`), there exist
constants `C₁ > 0` and `C₂ > 0` (depending only on `δ`, `α`, `c_lo`, and `c_hi`) such that for
every separation margin `0 < ε` and all sequences `λ_{1,n}, λ_{2,n}` eventually satisfying
`0 < λ_{1,n}`, `0 < λ_{2,n}`, `λ_{1,n} + λ_{2,n} ≤ 1 - ε`, and
`c_lo n^α ≤ -ln η_n ≤ c_hi n^α` for `η_n = min(λ_{1,n}, λ_{2,n})`, eventually
`C₁ / n^((1 - α) / 2) < 1 / 2`, `C₂ / n^(1 - α) < 1 / 2`, and
`1 - h₂(C₁ / n^((1 - α) / 2)) ≤ R*(BSC(δ), n, λ_{1,n}, λ_{2,n}) ≤ 1 - h₂(C₂ / n^(1 - α))`. -/
theorem theorem_second_order_asymptotics (δ : ℝ) (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2)
    {α c_lo c_hi : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1)
    (hc_lo : 0 < c_lo) (hc_hi : c_lo ≤ c_hi)
    (hc_small : α = 1 → c_hi < (1 - 2 * δ) ^ 2 / 32) :
    ∃ C₁ > 0, ∃ C₂ > 0, ∀ {ε : ℝ}, 0 < ε → ∀ {lam1 lam2 : ℕ → ℝ},
      (∀ᶠ n : ℕ in Filter.atTop, 0 < lam1 n ∧ 0 < lam2 n ∧ lam1 n + lam2 n ≤ 1 - ε) →
      (∀ᶠ n : ℕ in Filter.atTop,
        c_lo * (n : ℝ) ^ α ≤ -Real.log (reliabilityParam lam1 lam2 n) ∧
          -Real.log (reliabilityParam lam1 lam2 n) ≤ c_hi * (n : ℝ) ^ α) →
      ∀ᶠ n : ℕ in Filter.atTop,
        C₁ / (n : ℝ) ^ ((1 - α) / 2) < 1 / 2 ∧
          C₂ / (n : ℝ) ^ (1 - α) < 1 / 2 ∧
          1 - Real.qaryEntropyBase 2 (C₁ / (n : ℝ) ^ ((1 - α) / 2)) ≤
            optimalDIDRate (bsc δ hδ0 hδ1) n (lam1 n) (lam2 n) ∧
          optimalDIDRate (bsc δ hδ0 hδ1) n (lam1 n) (lam2 n) ≤
            1 - Real.qaryEntropyBase 2 (C₂ / (n : ℝ) ^ (1 - α)) := by
  have hc_hi_pos : 0 < c_hi := hc_lo.trans_le hc_hi
  obtain ⟨C₁, hC₁_pos, hach⟩ :=
    achievability_second_order_asymptotics δ hδ0 hδ1 hα hc_hi_pos hc_small
  obtain ⟨C₂, hC₂_pos, hC₂_lt, hconv⟩ := converse_rate_bound δ hδ0 hδ1 hα hc_lo
  refine ⟨C₁, hC₁_pos, C₂, hC₂_pos, fun {ε} hε0 {lam1 lam2} hlam hrel ↦ ?_⟩
  have hpos : ∀ᶠ n : ℕ in Filter.atTop, 0 < reliabilityParam lam1 lam2 n :=
    hlam.mono fun _ h ↦ lt_min h.1 h.2.1
  filter_upwards [Filter.eventually_ge_atTop 1,
    hach hpos (hrel.mono fun _ h ↦ h.2),
    hconv hε0 hlam (hrel.mono fun _ h ↦ h.1)] with n hn1 h₁ h₂
  have hC₂_div : C₂ / (n : ℝ) ^ (1 - α) < 1 / 2 :=
    (div_le_self hC₂_pos.le
      (Real.one_le_rpow (Nat.one_le_cast.mpr hn1) (by linarith [hα.2]))).trans_lt hC₂_lt
  exact ⟨h₁.1, hC₂_div, h₁.2, h₂⟩

/-- Subexponential specialization of `theorem_second_order_asymptotics` (`α ∈ [0, 1)`), holding
unconditionally for all multiplicative constants `0 < c_lo ≤ c_hi` without any smallness
restriction on `c_hi`, with uniform constants `C₁, C₂ > 0`. -/
theorem theorem_second_order_asymptotics_subexponential (δ : ℝ) (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2)
    {α c_lo c_hi : ℝ} (hα : α ∈ Set.Ico (0 : ℝ) 1)
    (hc_lo : 0 < c_lo) (hc_hi : c_lo ≤ c_hi) :
    ∃ C₁ > 0, ∃ C₂ > 0, ∀ {ε : ℝ}, 0 < ε → ∀ {lam1 lam2 : ℕ → ℝ},
      (∀ᶠ n : ℕ in Filter.atTop, 0 < lam1 n ∧ 0 < lam2 n ∧ lam1 n + lam2 n ≤ 1 - ε) →
      (∀ᶠ n : ℕ in Filter.atTop,
        c_lo * (n : ℝ) ^ α ≤ -Real.log (reliabilityParam lam1 lam2 n) ∧
          -Real.log (reliabilityParam lam1 lam2 n) ≤ c_hi * (n : ℝ) ^ α) →
      ∀ᶠ n : ℕ in Filter.atTop,
        C₁ / (n : ℝ) ^ ((1 - α) / 2) < 1 / 2 ∧
          C₂ / (n : ℝ) ^ (1 - α) < 1 / 2 ∧
          1 - Real.qaryEntropyBase 2 (C₁ / (n : ℝ) ^ ((1 - α) / 2)) ≤
            optimalDIDRate (bsc δ hδ0 hδ1) n (lam1 n) (lam2 n) ∧
          optimalDIDRate (bsc δ hδ0 hδ1) n (lam1 n) (lam2 n) ≤
            1 - Real.qaryEntropyBase 2 (C₂ / (n : ℝ) ^ (1 - α)) :=
  theorem_second_order_asymptotics δ hδ0 hδ1 ⟨hα.1, hα.2.le⟩ hc_lo hc_hi
    (fun h1 ↦ False.elim (hα.2.ne h1))

end SecondOrderTheorem

/-! ### 2. Convergence to Capacity and First-Order DID Capacity of the BSC -/

section FirstOrderCapacity

/-- In the subexponential reliability regime `α ∈ [0, 1)`, if `η_n = min(λ_{1,n}, λ_{2,n})` is
eventually positive with `-ln η_n ≤ c_hi n^α` and `0 ≤ λ_{1,n}`, then the optimal finite-length
DID rate `R*(BSC(δ), n, λ_{1,n}, λ_{2,n})` converges to `1` as `n → ∞`. -/
theorem optimalDIDRate_tendsto_one_of_subexponential (δ : ℝ) (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2)
    {α c_hi : ℝ} (hα : α ∈ Set.Ico (0 : ℝ) 1) (hc_hi : 0 < c_hi)
    {lam1 lam2 : ℕ → ℝ}
    (hlam1 : ∀ᶠ n : ℕ in Filter.atTop, 0 ≤ lam1 n)
    (hpos : ∀ᶠ n : ℕ in Filter.atTop, 0 < reliabilityParam lam1 lam2 n)
    (hrel : ∀ᶠ n : ℕ in Filter.atTop,
      -Real.log (reliabilityParam lam1 lam2 n) ≤ c_hi * (n : ℝ) ^ α) :
    Tendsto (fun n : ℕ ↦ optimalDIDRate (bsc δ hδ0 hδ1) n (lam1 n) (lam2 n))
      Filter.atTop (𝓝 1) := by
  obtain ⟨C₁, _, hach⟩ :=
    achievability_second_order_asymptotics_lt_one δ hδ0 hδ1 hα hc_hi
  have hexp_pos : 0 < (1 - α) / 2 := by linarith [hα.2]
  have harg_zero : Tendsto (fun n : ℕ ↦ C₁ / (n : ℝ) ^ ((1 - α) / 2)) Filter.atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop
      ((tendsto_rpow_atTop hexp_pos).comp tendsto_natCast_atTop_atTop)
  have hent_zero : Tendsto (fun n : ℕ ↦ Real.qaryEntropyBase 2 (C₁ / (n : ℝ) ^ ((1 - α) / 2)))
      Filter.atTop (𝓝 0) := by
    rw [← Real.qaryEntropyBase_zero 2]
    exact (Real.qaryEntropyBase_continuous 2).continuousAt.tendsto.comp harg_zero
  have hlow_one : Tendsto
      (fun n : ℕ ↦ 1 - Real.qaryEntropyBase 2 (C₁ / (n : ℝ) ^ ((1 - α) / 2)))
      Filter.atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.sub hent_zero
  have hup : ∀ᶠ n : ℕ in Filter.atTop,
      optimalDIDRate (bsc δ hδ0 hδ1) n (lam1 n) (lam2 n) ≤ 1 := by
    filter_upwards [Filter.eventually_ge_atTop 1, hlam1] with n hn1 h1
    have hcard := optimalDIDRate_le_logb_card (bsc δ hδ0 hδ1) hn1 h1 (lam2 n)
    simpa [Fintype.card_bool, Real.logb_self_eq_one one_lt_two] using hcard
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow_one tendsto_const_nhds
    ((hach hpos hrel).mono fun _ h ↦ h.2) hup

/-- **Ahlswede–Cai First-Order DID Capacity of the Binary Symmetric Channel**:
for any `0 < δ < 1 / 2` and constant error thresholds `0 < λ₁` and `0 < λ₂`,
`firstOrderDIDCapacity (bsc δ hδ0 hδ1) λ₁ λ₂ = 1`. -/
theorem firstOrderDIDCapacity_bsc_eq_one (δ : ℝ) (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2)
    {lam1 lam2 : ℝ} (h1 : 0 < lam1) (h2 : 0 < lam2) :
    firstOrderDIDCapacity (bsc δ hδ0 hδ1) lam1 lam2 = 1 := by
  let lam1' : ℝ := min lam1 (1 / 3)
  let lam2' : ℝ := min lam2 (1 / 3)
  have h1' : 0 < lam1' := lt_min h1 (by norm_num)
  have h2' : 0 < lam2' := lt_min h2 (by norm_num)
  have hη_pos : 0 < min lam1' lam2' := lt_min h1' h2'
  have hη_lt1 : min lam1' lam2' < 1 := by
    have : lam1' ≤ 1 / 3 := min_le_right _ _
    linarith [min_le_left lam1' lam2']
  let c_hi : ℝ := -Real.log (min lam1' lam2') + 1
  have hc_hi_pos : 0 < c_hi := by
    have hlog_neg : Real.log (min lam1' lam2') < 0 := Real.log_neg hη_pos hη_lt1
    dsimp [c_hi]; linarith
  have htend' : Tendsto (fun n : ℕ ↦ optimalDIDRate (bsc δ hδ0 hδ1) n lam1' lam2')
      Filter.atTop (𝓝 1) := by
    refine optimalDIDRate_tendsto_one_of_subexponential δ hδ0 hδ1
      (α := 0) ⟨le_rfl, zero_lt_one⟩ hc_hi_pos
      (Filter.Eventually.of_forall fun _ ↦ h1'.le)
      (Filter.Eventually.of_forall fun _ ↦ hη_pos)
      (Filter.Eventually.of_forall fun _ ↦ ?_)
    simp only [reliabilityParam_apply, Real.rpow_zero, mul_one, c_hi]
    linarith
  have htend : Tendsto (fun n : ℕ ↦ optimalDIDRate (bsc δ hδ0 hδ1) n lam1 lam2)
      Filter.atTop (𝓝 1) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' htend' tendsto_const_nhds ?_ ?_
    · filter_upwards [Filter.eventually_ge_atTop 1] with n hn1
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
      have hcard_pos : (0 : ℝ) < maxDIDCard (bsc δ hδ0 hδ1) n lam1' lam2' :=
        Nat.cast_pos.mpr (one_le_maxDIDCard (bsc δ hδ0 hδ1) n h1'.le lam2')
      have hmono : maxDIDCard (bsc δ hδ0 hδ1) n lam1' lam2' ≤
          maxDIDCard (bsc δ hδ0 hδ1) n lam1 lam2 :=
        maxDIDCard_mono (bsc δ hδ0 hδ1) n (min_le_left _ _) (min_le_left _ _)
      rw [optimalDIDRate_def, optimalDIDRate_def]
      exact div_le_div_of_nonneg_right
        (Real.logb_le_logb_of_le one_lt_two hcard_pos (Nat.cast_le.mpr hmono)) hn_pos.le
    · filter_upwards [Filter.eventually_ge_atTop 1] with n hn1
      have hcard := optimalDIDRate_le_logb_card (bsc δ hδ0 hδ1) hn1 h1.le lam2
      simpa [Fintype.card_bool, Real.logb_self_eq_one one_lt_two] using hcard
  rw [firstOrderDIDCapacity_def]
  exact htend.liminf_eq

/-- For every nontrivial binary symmetric channel `BSC(δ)` (`0 < δ < 1 / 2`) and constant error
thresholds `0 < λ₁, λ₂`, the Shannon transmission capacity `1 - h₂(δ)` is strictly less than the
first-order DID capacity `1`. -/
theorem infoCapacity_bsc_lt_firstOrderDIDCapacity (δ : ℝ) (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2)
    {lam1 lam2 : ℝ} (h1 : 0 < lam1) (h2 : 0 < lam2) :
    InformationTheory.infoCapacity (bsc δ hδ0 hδ1) <
      firstOrderDIDCapacity (bsc δ hδ0 hδ1) lam1 lam2 := by
  rw [firstOrderDIDCapacity_bsc_eq_one δ hδ0 hδ1 h1 h2,
    InformationTheory.infoCapacity_binarySymmetricChannel δ hδ0.le (by linarith)]
  have hent_pos : 0 < Real.qaryEntropyBase 2 δ :=
    Real.qaryEntropyBase_pos (by decide) hδ0 (by linarith)
  linarith

end FirstOrderCapacity

/-! ### 3. Remark 1: Rate-Backoff Asymptotics & Exponential Rate Penalty -/

section RateBackoffRemark

/-- Normalized reliability exponent `E(n) = (-ln η_n) / n` of an identification error sequence. -/
noncomputable def didReliabilityExponent (lam1 lam2 : ℕ → ℝ) (n : ℕ) : ℝ :=
  -Real.log (reliabilityParam lam1 lam2 n) / (n : ℝ)

/-- Definitional expansion of `didReliabilityExponent`. -/
lemma didReliabilityExponent_def (lam1 lam2 : ℕ → ℝ) (n : ℕ) :
    didReliabilityExponent lam1 lam2 n =
      -Real.log (reliabilityParam lam1 lam2 n) / (n : ℝ) := rfl

private lemma qaryEntropyBase_two_bounds_of_pos_le_inv_exp {x : ℝ}
    (hx0 : 0 < x) (hx1 : x ≤ Real.exp (-1)) :
    (1 / Real.log 2) * x * Real.log (1 / x) ≤ Real.qaryEntropyBase 2 x ∧
      Real.qaryEntropyBase 2 x ≤ (2 / Real.log 2) * x * Real.log (1 / x) := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hx_lt1 : x < 1 := by
    have hexp_lt1 : Real.exp (-1) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
    linarith
  rw [qaryEntropyBase_two_eq_binEntropy_div_log,
    Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub]
  simp only [Real.negMulLog_def, one_div]
  have hlog_inv : Real.log x⁻¹ = -Real.log x := Real.log_inv x
  have hneg_nonneg : 0 ≤ -(1 - x) * Real.log (1 - x) := by
    have hlog1x : Real.log (1 - x) ≤ 0 := Real.log_nonpos (by linarith) (by linarith)
    nlinarith
  have hlogx_ge1 : 1 ≤ -Real.log x := by
    have h := Real.log_le_log hx0 hx1
    rw [Real.log_exp] at h
    linarith
  have h1x_bound : -(1 - x) * Real.log (1 - x) ≤ x * (-Real.log x) := by
    have hlog_sub : -Real.log (1 - x) ≤ x / (1 - x) := by
      have h := Real.log_le_sub_one_of_pos (show 0 < (1 - x)⁻¹ by positivity)
      rw [Real.log_inv] at h
      have hsub : (1 - x)⁻¹ - 1 = x / (1 - x) := by
        field_simp [show 1 - x ≠ 0 by linarith]; ring
      linarith
    have hmul : (1 - x) * (-Real.log (1 - x)) ≤ x := by
      have := mul_le_mul_of_nonneg_left hlog_sub (show 0 ≤ 1 - x by linarith)
      rwa [mul_div_cancel₀ _ (by linarith : 1 - x ≠ 0)] at this
    nlinarith
  constructor
  · rw [le_div_iff₀ hlog2_pos, hlog_inv]
    have hsimp : (Real.log 2)⁻¹ * x * -Real.log x * Real.log 2 = -x * Real.log x := by
      field_simp [hlog2_pos.ne']
    linarith
  · rw [div_le_iff₀ hlog2_pos, hlog_inv]
    have hsimp : 2 / Real.log 2 * x * -Real.log x * Real.log 2 = 2 * (-x * Real.log x) := by
      field_simp [hlog2_pos.ne']
    linarith

/-- **Subexponential Rate-Backoff Asymptotics**:
for `0 < δ < 1 / 2`, `α ∈ [0, 1)`, and constants `0 < c_lo ≤ c_hi`, let
`E(n) = (-ln η_n) / n`. There exist uniform constants `K₁ > 0` and `K₂ > 0` (depending only on
`δ`, `α`, `c_lo`, and `c_hi`) such that for every separation margin `0 < ε` and all sequences
`λ_{1,n}, λ_{2,n}` eventually satisfying `0 < λ_{1,n}`, `0 < λ_{2,n}`,
`λ_{1,n} + λ_{2,n} ≤ 1 - ε`, and `c_lo n^α ≤ -ln η_n ≤ c_hi n^α`, eventually
`K₂ * E(n) * ln (1 / E(n)) ≤ 1 - R_m(n) ≤ K₁ * √E(n) * ln (1 / E(n))`. -/
theorem remark_rate_backoff_asymptotics (δ : ℝ) (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2)
    {α c_lo c_hi : ℝ} (hα : α ∈ Set.Ico (0 : ℝ) 1)
    (hc_lo : 0 < c_lo) (hc_hi : c_lo ≤ c_hi) :
    ∃ K₁ > 0, ∃ K₂ > 0, ∀ {ε : ℝ}, 0 < ε → ∀ {lam1 lam2 : ℕ → ℝ},
      (∀ᶠ n : ℕ in Filter.atTop, 0 < lam1 n ∧ 0 < lam2 n ∧ lam1 n + lam2 n ≤ 1 - ε) →
      (∀ᶠ n : ℕ in Filter.atTop,
        c_lo * (n : ℝ) ^ α ≤ -Real.log (reliabilityParam lam1 lam2 n) ∧
          -Real.log (reliabilityParam lam1 lam2 n) ≤ c_hi * (n : ℝ) ^ α) →
      ∀ᶠ n : ℕ in Filter.atTop,
        K₂ * didReliabilityExponent lam1 lam2 n *
            Real.log (1 / didReliabilityExponent lam1 lam2 n) ≤
          1 - optimalDIDRate (bsc δ hδ0 hδ1) n (lam1 n) (lam2 n) ∧
        1 - optimalDIDRate (bsc δ hδ0 hδ1) n (lam1 n) (lam2 n) ≤
          K₁ * Real.sqrt (didReliabilityExponent lam1 lam2 n) *
            Real.log (1 / didReliabilityExponent lam1 lam2 n) := by
  have hc_hi_pos : 0 < c_hi := hc_lo.trans_le hc_hi
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have h1α_pos : 0 < 1 - α := by linarith [hα.2]
  have hhalf_pos : 0 < (1 - α) / 2 := by positivity
  obtain ⟨C₁, hC₁_pos, C₂, hC₂_pos, hthm⟩ :=
    theorem_second_order_asymptotics_subexponential δ hδ0 hδ1 hα hc_lo hc_hi
  let K₁ : ℝ := 2 * C₁ / (Real.log 2 * Real.sqrt c_lo)
  let K₂ : ℝ := C₂ / (2 * Real.log 2 * c_hi)
  refine ⟨K₁, by positivity, K₂, by positivity, fun {ε} hε0 {lam1 lam2} hlam hrel ↦ ?_⟩
  have htend_n1α : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (1 - α)) Filter.atTop Filter.atTop :=
    (tendsto_rpow_atTop h1α_pos).comp tendsto_natCast_atTop_atTop
  have htend_nhalf : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ ((1 - α) / 2)) Filter.atTop Filter.atTop :=
    (tendsto_rpow_atTop hhalf_pos).comp tendsto_natCast_atTop_atTop
  let M₁ : ℝ := max (C₁ * Real.exp 1)
    (max (Real.sqrt c_hi * Real.exp 1) (c_hi / C₁))
  let M₂ : ℝ := max (C₂ * Real.exp 1) (C₂ ^ 2 / c_lo)
  filter_upwards [hthm hε0 hlam hrel, hrel, Filter.eventually_ge_atTop 1,
    htend_nhalf.eventually_ge_atTop M₁, htend_n1α.eventually_ge_atTop M₂]
    with n ⟨_, _, hrate_lo, hrate_hi⟩ hn_rel hn1 hn_half hn_1α
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
  have hrpow_pos_1α : 0 < (n : ℝ) ^ (1 - α) := Real.rpow_pos_of_pos hn_pos (1 - α)
  have hrpow_pos_half : 0 < (n : ℝ) ^ ((1 - α) / 2) := Real.rpow_pos_of_pos hn_pos ((1 - α) / 2)
  have hrpow_sub : (n : ℝ) ^ α / (n : ℝ) = 1 / (n : ℝ) ^ (1 - α) := by
    have hadd : (n : ℝ) ^ α * (n : ℝ) ^ (1 - α) = (n : ℝ) := by
      rw [← Real.rpow_add hn_pos, add_sub_cancel, Real.rpow_one]
    rw [div_eq_iff hn_pos.ne', one_div, inv_mul_eq_div, eq_div_iff hrpow_pos_1α.ne']
    linarith
  set E := didReliabilityExponent lam1 lam2 n
  have hE_lo : c_lo / (n : ℝ) ^ (1 - α) ≤ E := by
    dsimp [E, didReliabilityExponent]
    calc c_lo / (n : ℝ) ^ (1 - α) = c_lo * ((n : ℝ) ^ α / (n : ℝ)) := by rw [hrpow_sub]; ring
      _ = (c_lo * (n : ℝ) ^ α) / (n : ℝ) := by ring
      _ ≤ -Real.log (reliabilityParam lam1 lam2 n) / (n : ℝ) :=
          div_le_div_of_nonneg_right hn_rel.1 hn_pos.le
  have hE_hi : E ≤ c_hi / (n : ℝ) ^ (1 - α) := by
    dsimp [E, didReliabilityExponent]
    calc -Real.log (reliabilityParam lam1 lam2 n) / (n : ℝ)
        ≤ (c_hi * (n : ℝ) ^ α) / (n : ℝ) := div_le_div_of_nonneg_right hn_rel.2 hn_pos.le
      _ = c_hi * ((n : ℝ) ^ α / (n : ℝ)) := by ring
      _ = c_hi / (n : ℝ) ^ (1 - α) := by rw [hrpow_sub]; ring
  have hE_pos : 0 < E := (by positivity : 0 < c_lo / (n : ℝ) ^ (1 - α)).trans_le hE_lo
  set x₁ := C₁ / (n : ℝ) ^ ((1 - α) / 2)
  set x₂ := C₂ / (n : ℝ) ^ (1 - α)
  have hx₁_pos : 0 < x₁ := by positivity
  have hx₂_pos : 0 < x₂ := by positivity
  have hx₁_le : x₁ ≤ Real.exp (-1) := by
    have hge : C₁ * Real.exp 1 ≤ (n : ℝ) ^ ((1 - α) / 2) := (le_max_left _ _).trans hn_half
    dsimp only [x₁]
    rw [div_le_iff₀ hrpow_pos_half, Real.exp_neg, inv_mul_eq_div,
      le_div_iff₀ (Real.exp_pos 1)]
    exact hge
  have hx₂_le : x₂ ≤ Real.exp (-1) := by
    have hge : C₂ * Real.exp 1 ≤ (n : ℝ) ^ (1 - α) := (le_max_left _ _).trans hn_1α
    dsimp only [x₂]
    rw [div_le_iff₀ hrpow_pos_1α, Real.exp_neg, inv_mul_eq_div,
      le_div_iff₀ (Real.exp_pos 1)]
    exact hge
  have hent₁ := (qaryEntropyBase_two_bounds_of_pos_le_inv_exp hx₁_pos hx₁_le).2
  have hent₂ := (qaryEntropyBase_two_bounds_of_pos_le_inv_exp hx₂_pos hx₂_le).1
  have hsq_rpow : Real.sqrt ((n : ℝ) ^ (1 - α)) = (n : ℝ) ^ ((1 - α) / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hn_pos.le, show (1 - α) * (1 / 2) = (1 - α) / 2 by ring]
  have hhalf_sq : (n : ℝ) ^ ((1 - α) / 2) * (n : ℝ) ^ ((1 - α) / 2) = (n : ℝ) ^ (1 - α) := by
    rw [← Real.rpow_add hn_pos, show (1 - α) / 2 + (1 - α) / 2 = 1 - α by ring]
  have hsqE_lo : Real.sqrt c_lo / (n : ℝ) ^ ((1 - α) / 2) ≤ Real.sqrt E := by
    calc Real.sqrt c_lo / (n : ℝ) ^ ((1 - α) / 2)
        = Real.sqrt (c_lo / (n : ℝ) ^ (1 - α)) := by rw [Real.sqrt_div hc_lo.le, hsq_rpow]
      _ ≤ Real.sqrt E := Real.sqrt_le_sqrt hE_lo
  have hE_lt1 : E < 1 := by
    have hge : Real.sqrt c_hi * Real.exp 1 ≤ (n : ℝ) ^ ((1 - α) / 2) :=
      ((le_max_left _ _).trans (le_max_right _ _)).trans hn_half
    have hmul := mul_self_le_mul_self (by positivity) hge
    have hsq1 : (Real.sqrt c_hi * Real.exp 1) * (Real.sqrt c_hi * Real.exp 1) =
        c_hi * Real.exp 2 := by
      rw [show (Real.sqrt c_hi * Real.exp 1) * (Real.sqrt c_hi * Real.exp 1) =
        (Real.sqrt c_hi * Real.sqrt c_hi) * (Real.exp 1 * Real.exp 1) by ring,
        Real.mul_self_sqrt hc_hi_pos.le, ← Real.exp_add]
      norm_num
    have hexp2_gt1 : (1 : ℝ) < Real.exp 2 := Real.one_lt_exp_iff.mpr (by norm_num)
    have hlt : c_hi < (n : ℝ) ^ (1 - α) := by nlinarith [hhalf_sq]
    have hdiv_lt1 : c_hi / (n : ℝ) ^ (1 - α) < 1 := (div_lt_one hrpow_pos_1α).mpr hlt
    linarith
  have hlogE_pos : 0 < Real.log (1 / E) :=
    Real.log_pos ((one_lt_div hE_pos).mpr hE_lt1)
  constructor
  · have hx₂_ge_E : (C₂ / c_hi) * E ≤ x₂ := by
      have h1 := mul_le_mul_of_nonneg_left hE_hi (by positivity : 0 ≤ C₂ / c_hi)
      have h2 : (C₂ / c_hi) * (c_hi / (n : ℝ) ^ (1 - α)) = x₂ := by
        dsimp [x₂]; field_simp [hc_hi_pos.ne']
      linarith
    have hx₂_sq_le_E : x₂ ^ 2 ≤ E := by
      have hge : C₂ ^ 2 / c_lo ≤ (n : ℝ) ^ (1 - α) := (le_max_right _ _).trans hn_1α
      have h1 : C₂ ^ 2 ≤ c_lo * (n : ℝ) ^ (1 - α) := by
        rwa [div_le_iff₀ hc_lo, mul_comm] at hge
      have h2 : x₂ ^ 2 ≤ c_lo / (n : ℝ) ^ (1 - α) := by
        dsimp [x₂]
        rw [div_pow, div_le_div_iff₀ (pow_pos hrpow_pos_1α 2) hrpow_pos_1α]
        calc C₂ ^ 2 * (n : ℝ) ^ (1 - α)
            ≤ (c_lo * (n : ℝ) ^ (1 - α)) * (n : ℝ) ^ (1 - α) :=
              mul_le_mul_of_nonneg_right h1 hrpow_pos_1α.le
          _ = c_lo * ((n : ℝ) ^ (1 - α)) ^ 2 := by ring
      exact h2.trans hE_lo
    have hinv_le : 1 / E ≤ (1 / x₂) ^ 2 := by
      rw [one_div_pow, one_div_le_one_div hE_pos (pow_pos hx₂_pos 2)]
      exact hx₂_sq_le_E
    have hlog_le : (1 / 2 : ℝ) * Real.log (1 / E) ≤ Real.log (1 / x₂) := by
      have h := Real.log_le_log (one_div_pos.mpr hE_pos) hinv_le
      rw [Real.log_pow] at h
      push_cast at h; linarith
    have hprod_le : K₂ * E * Real.log (1 / E) ≤
        (1 / Real.log 2) * x₂ * Real.log (1 / x₂) := by
      have hmul1 : (1 / Real.log 2) * ((C₂ / c_hi) * E) * ((1 / 2 : ℝ) * Real.log (1 / E)) ≤
          (1 / Real.log 2) * x₂ * Real.log (1 / x₂) := by
        have ha : (1 / Real.log 2) * ((C₂ / c_hi) * E) ≤ (1 / Real.log 2) * x₂ :=
          mul_le_mul_of_nonneg_left hx₂_ge_E (by positivity)
        exact mul_le_mul ha hlog_le (by positivity) (by positivity)
      have heq : K₂ * E * Real.log (1 / E) =
          (1 / Real.log 2) * ((C₂ / c_hi) * E) * ((1 / 2 : ℝ) * Real.log (1 / E)) := by
        dsimp [K₂]; ring
      linarith
    linarith [hrate_hi, hent₂]
  · have hx₁_le_sqE : x₁ ≤ (C₁ / Real.sqrt c_lo) * Real.sqrt E := by
      have h1 := mul_le_mul_of_nonneg_left hsqE_lo (by positivity : 0 ≤ C₁ / Real.sqrt c_lo)
      have h2 : (C₁ / Real.sqrt c_lo) * (Real.sqrt c_lo / (n : ℝ) ^ ((1 - α) / 2)) = x₁ := by
        dsimp [x₁]; field_simp [(Real.sqrt_pos.mpr hc_lo).ne']
      linarith
    have hE_le_x₁ : E ≤ x₁ := by
      have hge : c_hi / C₁ ≤ (n : ℝ) ^ ((1 - α) / 2) :=
        ((le_max_right _ _).trans (le_max_right _ _)).trans hn_half
      have h1 : c_hi ≤ C₁ * (n : ℝ) ^ ((1 - α) / 2) := by
        rwa [div_le_iff₀ hC₁_pos, mul_comm] at hge
      have h2 : c_hi / (n : ℝ) ^ (1 - α) ≤ x₁ := by
        dsimp [x₁]
        rw [div_le_div_iff₀ hrpow_pos_1α hrpow_pos_half, ← hhalf_sq]
        calc c_hi * (n : ℝ) ^ ((1 - α) / 2)
            ≤ (C₁ * (n : ℝ) ^ ((1 - α) / 2)) * (n : ℝ) ^ ((1 - α) / 2) :=
              mul_le_mul_of_nonneg_right h1 hrpow_pos_half.le
          _ = C₁ * ((n : ℝ) ^ ((1 - α) / 2) * (n : ℝ) ^ ((1 - α) / 2)) := by ring
      exact hE_hi.trans h2
    have hlog_x₁_le : Real.log (1 / x₁) ≤ Real.log (1 / E) :=
      Real.log_le_log (one_div_pos.mpr hx₁_pos)
        (one_div_le_one_div hx₁_pos hE_pos |>.mpr hE_le_x₁)
    have hlog_x₁_nonneg : 0 ≤ Real.log (1 / x₁) := by
      have hx₁_lt1 : x₁ < 1 := hx₁_le.trans_lt (Real.exp_lt_one_iff.mpr (by norm_num))
      exact Real.log_nonneg ((one_le_div hx₁_pos).mpr hx₁_lt1.le)
    have hprod_le : (2 / Real.log 2) * x₁ * Real.log (1 / x₁) ≤
        K₁ * Real.sqrt E * Real.log (1 / E) := by
      have ha : (2 / Real.log 2) * x₁ ≤
          (2 / Real.log 2) * ((C₁ / Real.sqrt c_lo) * Real.sqrt E) :=
        mul_le_mul_of_nonneg_left hx₁_le_sqE (by positivity)
      have hmul1 : (2 / Real.log 2) * x₁ * Real.log (1 / x₁) ≤
          (2 / Real.log 2) * ((C₁ / Real.sqrt c_lo) * Real.sqrt E) * Real.log (1 / E) :=
        mul_le_mul ha hlog_x₁_le hlog_x₁_nonneg (by positivity)
      have heq : (2 / Real.log 2) * ((C₁ / Real.sqrt c_lo) * Real.sqrt E) * Real.log (1 / E) =
          K₁ * Real.sqrt E * Real.log (1 / E) := by
        dsimp [K₁]; ring
      linarith
    linarith [hrate_lo, hent₁]

/-- **Exponential-Regime Rate Penalty**:
in the large-deviation regime `α = 1`, for any `0 < δ < 1 / 2` and `0 < c_lo`, there exists a
uniform asymptotic rate penalty `γ > 0` (depending only on `δ` and `c_lo`) such that for every
separation margin `0 < ε` and all DID error sequences eventually satisfying `0 < λ_{1,n}`,
`0 < λ_{2,n}`, `λ_{1,n} + λ_{2,n} ≤ 1 - ε`, and `-ln η_n ≥ c_lo n`, eventually
`γ ≤ 1 - R*(BSC(δ), n, λ_{1,n}, λ_{2,n})`. -/
theorem remark_exponential_rate_penalty (δ : ℝ) (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2)
    {c_lo : ℝ} (hc_lo : 0 < c_lo) :
    ∃ γ > 0, ∀ {ε : ℝ}, 0 < ε → ∀ {lam1 lam2 : ℕ → ℝ},
      (∀ᶠ n : ℕ in Filter.atTop, 0 < lam1 n ∧ 0 < lam2 n ∧ lam1 n + lam2 n ≤ 1 - ε) →
      (∀ᶠ n : ℕ in Filter.atTop,
        c_lo * (n : ℝ) ≤ -Real.log (reliabilityParam lam1 lam2 n)) →
      ∀ᶠ n : ℕ in Filter.atTop,
        γ ≤ 1 - optimalDIDRate (bsc δ hδ0 hδ1) n (lam1 n) (lam2 n) := by
  obtain ⟨C₂, hC₂_pos, hC₂_lt, hconv⟩ := converse_rate_bound δ hδ0 hδ1
    (α := 1) ⟨zero_le_one, le_rfl⟩ hc_lo
  have hent_pos : 0 < Real.qaryEntropyBase 2 C₂ :=
    Real.qaryEntropyBase_pos (by decide) hC₂_pos (by linarith)
  refine ⟨Real.qaryEntropyBase 2 C₂, hent_pos, fun {ε} hε0 {lam1 lam2} hlam hrel ↦ ?_⟩
  filter_upwards [hconv hε0 hlam (by filter_upwards [hrel] with n hn; simpa using hn)] with n hn
  have hn' : optimalDIDRate (bsc δ hδ0 hδ1) n (lam1 n) (lam2 n) ≤
      1 - Real.qaryEntropyBase 2 C₂ := by
    simpa using hn
  linarith

end RateBackoffRemark

/-! ### 4. Concrete Joint Non-Vacuity Witnesses Across All Three Regimes -/

section NonVacuity

private lemma exp_neg_two_lt_quarter : Real.exp (-2) < 1 / 4 := by
  have h1 : (2 : ℝ) < Real.exp 1 := by linarith [Real.add_one_lt_exp one_ne_zero]
  have h2 : (4 : ℝ) < Real.exp 2 := by
    have : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
    nlinarith
  have hprod : Real.exp (-2) * Real.exp 2 = 1 := by rw [← Real.exp_add]; norm_num
  have hpos : 0 < Real.exp (-2) := Real.exp_pos (-2)
  nlinarith

/-- **Joint non-vacuity witness for `theorem_second_order_asymptotics` (moderate-deviation regime
`α = 1 / 2`)**: on `BSC(1 / 4)` with `λ_{1,n} = λ_{2,n} = exp(-√n)`, all hypotheses of
`theorem_second_order_asymptotics` hold simultaneously with `ε = 1 / 2` and `c_lo = c_hi = 1`,
yielding genuine positive constants `C₁, C₂ > 0` with both binary-entropy arguments strictly below
`1 / 2` and bounding `optimalDIDRate` away from `0` and `1`. -/
theorem exists_second_order_did_witness :
    let δ : ℝ := 1 / 4
    let hδ0 : 0 < δ := by norm_num
    let hδ1 : δ < 1 / 2 := by norm_num
    let lam : ℕ → ℝ := fun n ↦ Real.exp (-Real.sqrt (n : ℝ))
    ∃ C₁ > 0, ∃ C₂ > 0, ∀ᶠ n : ℕ in Filter.atTop,
      C₁ / (n : ℝ) ^ ((1 - (1 / 2 : ℝ)) / 2) < 1 / 2 ∧
        C₂ / (n : ℝ) ^ (1 - (1 / 2 : ℝ)) < 1 / 2 ∧
        1 - Real.qaryEntropyBase 2 (C₁ / (n : ℝ) ^ ((1 - (1 / 2 : ℝ)) / 2)) ≤
          optimalDIDRate (bsc δ hδ0 hδ1) n (lam n) (lam n) ∧
        optimalDIDRate (bsc δ hδ0 hδ1) n (lam n) (lam n) ≤
          1 - Real.qaryEntropyBase 2 (C₂ / (n : ℝ) ^ (1 - (1 / 2 : ℝ))) := by
  dsimp only
  let δ : ℝ := 1 / 4
  have hδ0 : 0 < δ := by norm_num
  have hδ1 : δ < 1 / 2 := by norm_num
  let lam : ℕ → ℝ := fun n ↦ Real.exp (-Real.sqrt (n : ℝ))
  have hlam : ∀ᶠ n : ℕ in Filter.atTop,
      0 < lam n ∧ 0 < lam n ∧ lam n + lam n ≤ 1 - (1 / 2 : ℝ) := by
    filter_upwards [Filter.eventually_ge_atTop 4] with n hn4
    have hsq : (2 : ℝ) ≤ Real.sqrt (n : ℝ) := by
      have h4 : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn4
      calc (2 : ℝ) = Real.sqrt (2 ^ 2) := (Real.sqrt_sq zero_le_two).symm
        _ = Real.sqrt 4 := by norm_num
        _ ≤ Real.sqrt (n : ℝ) := Real.sqrt_le_sqrt h4
    have hle : lam n ≤ Real.exp (-2) := Real.exp_le_exp.mpr (by linarith)
    exact ⟨Real.exp_pos _, Real.exp_pos _, by linarith [exp_neg_two_lt_quarter]⟩
  have hrel : ∀ᶠ n : ℕ in Filter.atTop,
      (1 : ℝ) * (n : ℝ) ^ (1 / 2 : ℝ) ≤ -Real.log (reliabilityParam lam lam n) ∧
        -Real.log (reliabilityParam lam lam n) ≤ (1 : ℝ) * (n : ℝ) ^ (1 / 2 : ℝ) := by
    refine Filter.Eventually.of_forall fun n ↦ ?_
    simp only [reliabilityParam_apply, min_self, lam, Real.log_exp, neg_neg, one_mul,
      ← Real.sqrt_eq_rpow]
    exact ⟨le_rfl, le_rfl⟩
  obtain ⟨C₁, hC₁, C₂, hC₂, hthm⟩ := theorem_second_order_asymptotics δ hδ0 hδ1
    (α := 1 / 2) (c_lo := 1) (c_hi := 1) ⟨by norm_num, by norm_num⟩
    (by norm_num) le_rfl (fun h ↦ by norm_num at h)
  exact ⟨C₁, hC₁, C₂, hC₂, hthm (ε := 1 / 2) (by norm_num) hlam hrel⟩

/-- **Joint non-vacuity witness for `theorem_second_order_asymptotics` (constant-error regime
`α = 0`)**: on `BSC(1 / 4)` with constant error thresholds `λ_{1,n} = λ_{2,n} = 1 / 4`, all
hypotheses of `theorem_second_order_asymptotics` hold simultaneously with `ε = 1 / 2`, `c_lo = 1`,
and `c_hi = 2`, yielding genuine positive constants `C₁, C₂ > 0` for the `1 / √n` achievability
and `1 / n` converse rate-backoff bounds. -/
theorem exists_second_order_did_witness_const :
    let δ : ℝ := 1 / 4
    let hδ0 : 0 < δ := by norm_num
    let hδ1 : δ < 1 / 2 := by norm_num
    let lam : ℕ → ℝ := fun _ ↦ (1 / 4 : ℝ)
    ∃ C₁ > 0, ∃ C₂ > 0, ∀ᶠ n : ℕ in Filter.atTop,
      C₁ / Real.sqrt (n : ℝ) < 1 / 2 ∧
        C₂ / (n : ℝ) < 1 / 2 ∧
        1 - Real.qaryEntropyBase 2 (C₁ / Real.sqrt (n : ℝ)) ≤
          optimalDIDRate (bsc δ hδ0 hδ1) n (lam n) (lam n) ∧
        optimalDIDRate (bsc δ hδ0 hδ1) n (lam n) (lam n) ≤
          1 - Real.qaryEntropyBase 2 (C₂ / (n : ℝ)) := by
  dsimp only
  let δ : ℝ := 1 / 4
  have hδ0 : 0 < δ := by norm_num
  have hδ1 : δ < 1 / 2 := by norm_num
  let lam : ℕ → ℝ := fun _ ↦ (1 / 4 : ℝ)
  have hlam : ∀ᶠ n : ℕ in Filter.atTop,
      0 < lam n ∧ 0 < lam n ∧ lam n + lam n ≤ 1 - (1 / 2 : ℝ) :=
    Filter.Eventually.of_forall fun _ ↦ by norm_num [lam]
  have hlog4_gt1 : (1 : ℝ) < Real.log 4 := by
    have hhalf : (1 / 2 : ℝ) < Real.exp (-1 / 2) := by
      linarith [Real.add_one_lt_exp (show (-1 / 2 : ℝ) ≠ 0 by norm_num)]
    have hprod : Real.exp (-1 / 2) * Real.exp (1 / 2) = 1 := by rw [← Real.exp_add]; norm_num
    have hexp_half : Real.exp (1 / 2) < 2 := by
      have hpos : 0 < Real.exp (1 / 2) := Real.exp_pos _
      nlinarith
    have hexp1 : Real.exp 1 < 4 := by
      have h1 : Real.exp 1 = Real.exp (1 / 2) * Real.exp (1 / 2) := by
        rw [← Real.exp_add]; norm_num
      have hpos : 0 < Real.exp (1 / 2) := Real.exp_pos _
      nlinarith
    have h := Real.log_lt_log (Real.exp_pos 1) hexp1
    rwa [Real.log_exp] at h
  have hlog4_lt2 : Real.log 4 < 2 := by
    have hexp2 : (4 : ℝ) < Real.exp 2 := by
      have hprod : Real.exp (-2) * Real.exp 2 = 1 := by rw [← Real.exp_add]; norm_num
      nlinarith [exp_neg_two_lt_quarter, Real.exp_pos 2]
    have h := Real.log_lt_log (by norm_num) hexp2
    rwa [Real.log_exp] at h
  have hrel : ∀ᶠ n : ℕ in Filter.atTop,
      (1 : ℝ) * (n : ℝ) ^ (0 : ℝ) ≤ -Real.log (reliabilityParam lam lam n) ∧
        -Real.log (reliabilityParam lam lam n) ≤ (2 : ℝ) * (n : ℝ) ^ (0 : ℝ) := by
    refine Filter.Eventually.of_forall fun n ↦ ?_
    simp only [reliabilityParam_apply, min_self, lam, Real.rpow_zero, mul_one, one_div,
      Real.log_inv, neg_neg]
    exact ⟨hlog4_gt1.le, hlog4_lt2.le⟩
  obtain ⟨C₁, hC₁, C₂, hC₂, hthm⟩ := theorem_second_order_asymptotics δ hδ0 hδ1
    (α := 0) (c_lo := 1) (c_hi := 2) ⟨le_rfl, zero_le_one⟩
    (by norm_num) (by norm_num) (fun h ↦ by norm_num at h)
  refine ⟨C₁, hC₁, C₂, hC₂, ?_⟩
  filter_upwards [hthm (ε := 1 / 2) (by norm_num) hlam hrel] with n hn
  simpa [δ, lam, Real.sqrt_eq_rpow] using hn

/-- **Joint non-vacuity witness for `theorem_second_order_asymptotics` (exponential-decay regime
`α = 1`)**: on `BSC(1 / 4)` with `λ_{1,n} = λ_{2,n} = exp(-n / 256)`, all hypotheses of
`theorem_second_order_asymptotics` hold simultaneously with `ε = 1 / 2` and
`c_lo = c_hi = 1 / 256 < (1 - 2 * (1 / 4))^2 / 32 = 1 / 128`, yielding genuine positive constants
`C₁, C₂ ∈ (0, 1 / 2)` with `1 - h₂(C₁) ≤ R*(BSC(1 / 4), n, λ_n, λ_n) ≤ 1 - h₂(C₂)`. -/
theorem exists_second_order_did_witness_exp :
    let δ : ℝ := 1 / 4
    let hδ0 : 0 < δ := by norm_num
    let hδ1 : δ < 1 / 2 := by norm_num
    let lam : ℕ → ℝ := fun n ↦ Real.exp (-(1 / 256 : ℝ) * (n : ℝ))
    ∃ C₁ > 0, ∃ C₂ > 0, ∀ᶠ n : ℕ in Filter.atTop,
      C₁ < 1 / 2 ∧
        C₂ < 1 / 2 ∧
        1 - Real.qaryEntropyBase 2 C₁ ≤
          optimalDIDRate (bsc δ hδ0 hδ1) n (lam n) (lam n) ∧
        optimalDIDRate (bsc δ hδ0 hδ1) n (lam n) (lam n) ≤
          1 - Real.qaryEntropyBase 2 C₂ := by
  dsimp only
  let δ : ℝ := 1 / 4
  have hδ0 : 0 < δ := by norm_num
  have hδ1 : δ < 1 / 2 := by norm_num
  let lam : ℕ → ℝ := fun n ↦ Real.exp (-(1 / 256 : ℝ) * (n : ℝ))
  have hlam : ∀ᶠ n : ℕ in Filter.atTop,
      0 < lam n ∧ 0 < lam n ∧ lam n + lam n ≤ 1 - (1 / 2 : ℝ) := by
    filter_upwards [Filter.eventually_ge_atTop 512] with n hn512
    have hn_ge : (512 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn512
    have hle : lam n ≤ Real.exp (-2) := Real.exp_le_exp.mpr (by linarith)
    exact ⟨Real.exp_pos _, Real.exp_pos _, by linarith [exp_neg_two_lt_quarter]⟩
  have hrel : ∀ᶠ n : ℕ in Filter.atTop,
      (1 / 256 : ℝ) * (n : ℝ) ^ (1 : ℝ) ≤ -Real.log (reliabilityParam lam lam n) ∧
        -Real.log (reliabilityParam lam lam n) ≤ (1 / 256 : ℝ) * (n : ℝ) ^ (1 : ℝ) := by
    refine Filter.Eventually.of_forall fun n ↦ ?_
    simp only [reliabilityParam_apply, min_self, lam, Real.log_exp, Real.rpow_one]
    exact ⟨by linarith, by linarith⟩
  obtain ⟨C₁, hC₁, C₂, hC₂, hthm⟩ := theorem_second_order_asymptotics δ hδ0 hδ1
    (α := 1) (c_lo := 1 / 256) (c_hi := 1 / 256) ⟨zero_le_one, le_rfl⟩
    (by norm_num) le_rfl (fun _ ↦ by dsimp [δ]; norm_num)
  refine ⟨C₁, hC₁, C₂, hC₂, ?_⟩
  filter_upwards [hthm (ε := 1 / 2) (by norm_num) hlam hrel] with n hn
  simpa [δ, lam] using hn

end NonVacuity

end Papers.arxiv_2608_03282
