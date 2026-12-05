module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gye Jin Lee, Sunghyeon Jo, "Fidelity
   Estimation to a Known Quantum State Is Nearly Quadratic in the Smaller Rank",
   arXiv:2608.01770, https://arxiv.org/abs/2608.01770. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Fintype.Fin
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2608_01770.BarycentricMoments
import Papers.arxiv_2608_01770.PacketCorrection

/-!
# Exact Spectral Moment Twins (Proposition 3.1)

This module proves Proposition 3.1 (`prop:moment-twins`) of *Fidelity Estimation to a Known
Quantum State Is Nearly Quadratic in the Smaller Rank* (`arXiv:2608.01770`, Gye Jin Lee and
Sunghyeon Jo), combining `BarycentricMoments` and `PacketCorrection`.

## Main results

* `exact_moment_twins`: exact spectral moment twins (`prop:moment-twins`), including the
  parametric arbitrary-small-`α` variant keeping `β ≥ 1/2`, `c₀ = 1/4`, `c₁ = 4`.
-/

public section

open Filter
open scoped BigOperators NNReal Topology

namespace Papers.arxiv_2608_01770

section MomentTwins

private lemma exists_moment_twins_threshold {C_pc C₀ τ : ℝ} (hC₀ : 0 < C₀) (hτ : 0 < τ) :
    ∃ r₀ : ℕ, 16 ≤ r₀ ∧ ∀ r : ℕ, r₀ ≤ r →
      (1 < Real.log (Real.log (r : ℝ))) ∧
      (Real.log (2 * C_pc ^ 5) + Real.log (τ⁻¹) ≤ Real.log (Real.log (r : ℝ))) ∧
      ((C₀ * (Real.log (r : ℝ) / Real.log (Real.log (r : ℝ))) + 2) ≤ τ * (r : ℝ) / 2) ∧
      (4 * (C₀ * (Real.log (r : ℝ) / Real.log (Real.log (r : ℝ)))) / τ ≤ (r : ℝ)) ∧
      ((C₀ * (Real.log (r : ℝ) / Real.log (Real.log (r : ℝ)))) + 1 ≤ (r : ℝ) / 8) ∧
      (Real.log (r : ℝ) ≤ (r : ℝ) ^ (1 / 2 : ℝ)) := by
  have hlog_tend : Tendsto (fun r : ℕ ↦ Real.log (r : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hloglog_tend : Tendsto (fun r : ℕ ↦ Real.log (Real.log (r : ℝ))) atTop atTop :=
    Real.tendsto_log_atTop.comp hlog_tend
  have hratio_tend : Tendsto (fun r : ℕ ↦ (Real.log (r : ℝ)) / (r : ℝ)) atTop (𝓝 0) := by
    have h := (isLittleO_log_rpow_atTop (show (0 : ℝ) < 1 by norm_num)).tendsto_div_nhds_zero
    simpa [Function.comp_def, Real.rpow_one] using h.comp tendsto_natCast_atTop_atTop
  have h1 : ∀ᶠ r : ℕ in atTop, 1 < Real.log (Real.log (r : ℝ)) :=
    hloglog_tend.eventually (Filter.eventually_gt_atTop 1)
  have h2 : ∀ᶠ r : ℕ in atTop,
      Real.log (2 * C_pc ^ 5) + Real.log (τ⁻¹) ≤ Real.log (Real.log (r : ℝ)) :=
    hloglog_tend.eventually (Filter.eventually_ge_atTop _)
  have h3 : ∀ᶠ r : ℕ in atTop, C₀ * Real.log (r : ℝ) + 2 ≤ τ * (r : ℝ) / 2 := by
    have hlim' : Tendsto (fun r : ℕ ↦ (C₀ * Real.log (r : ℝ) + 2) / (r : ℝ)) atTop (𝓝 0) := by
      have hA : Tendsto (fun r : ℕ ↦ C₀ * (Real.log (r : ℝ) / (r : ℝ))) atTop (𝓝 0) := by
        simpa using hratio_tend.const_mul C₀
      have hB : Tendsto (fun r : ℕ ↦ (2 : ℝ) / (r : ℝ)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
      simpa [add_div, mul_div_assoc] using hA.add hB
    filter_upwards [hlim'.eventually (gt_mem_nhds (by positivity : 0 < τ / 2)),
      Filter.eventually_ge_atTop 1] with r hr hr1
    have hrpos : (0 : ℝ) < r := by positivity
    have := (div_lt_iff₀ hrpos).mp hr
    linarith
  have h4 : ∀ᶠ r : ℕ in atTop, 4 * C₀ * Real.log (r : ℝ) / τ ≤ (r : ℝ) := by
    have hlim' :
        Tendsto (fun r : ℕ ↦ (4 * C₀ / τ) * (Real.log (r : ℝ) / (r : ℝ))) atTop (𝓝 0) := by
      simpa using hratio_tend.const_mul (4 * C₀ / τ)
    filter_upwards [hlim'.eventually (gt_mem_nhds zero_lt_one),
      Filter.eventually_ge_atTop 1] with r hr hr1
    have hrpos : (0 : ℝ) < r := by positivity
    have : (4 * C₀ * Real.log (r : ℝ) / τ) / (r : ℝ) < 1 := by
      have heq : (4 * C₀ * Real.log (r : ℝ) / τ) / (r : ℝ) =
          (4 * C₀ / τ) * (Real.log (r : ℝ) / (r : ℝ)) := by ring
      rw [heq]; exact hr
    exact ((div_lt_iff₀ hrpos).mp this).le.trans_eq (one_mul _)
  have h5 : ∀ᶠ r : ℕ in atTop, C₀ * Real.log (r : ℝ) + 1 ≤ (r : ℝ) / 8 := by
    have hlim' : Tendsto (fun r : ℕ ↦ (C₀ * Real.log (r : ℝ) + 1) / (r : ℝ)) atTop (𝓝 0) := by
      have hA : Tendsto (fun r : ℕ ↦ C₀ * (Real.log (r : ℝ) / (r : ℝ))) atTop (𝓝 0) := by
        simpa using hratio_tend.const_mul C₀
      have hB : Tendsto (fun r : ℕ ↦ (1 : ℝ) / (r : ℝ)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
      simpa [add_div, mul_div_assoc] using hA.add hB
    filter_upwards [hlim'.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 8)),
      Filter.eventually_ge_atTop 1] with r hr hr1
    have hrpos : (0 : ℝ) < r := by positivity
    have := (div_lt_iff₀ hrpos).mp hr
    linarith
  have h6 : ∀ᶠ r : ℕ in atTop, Real.log (r : ℝ) ≤ (r : ℝ) ^ (1 / 2 : ℝ) := by
    have h :=
      (isLittleO_log_rpow_atTop (show (0 : ℝ) < 1 / 2 by norm_num)).tendsto_div_nhds_zero
    filter_upwards [(h.comp tendsto_natCast_atTop_atTop).eventually (gt_mem_nhds zero_lt_one),
      Filter.eventually_ge_atTop 1] with r hr hr1
    have hrpos : (0 : ℝ) < (r : ℝ) ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos (by positivity) _
    exact ((div_lt_iff₀ hrpos).mp hr).le.trans_eq (one_mul _)
  obtain ⟨r₀, hr₀⟩ := (h1.and (h2.and (h3.and (h4.and (h5.and (h6.and
    (Filter.eventually_ge_atTop 16))))))).exists_forall_of_atTop
  refine ⟨r₀, (hr₀ r₀ le_rfl).2.2.2.2.2.2, fun r hr ↦ ?_⟩
  rcases hr₀ r hr with ⟨c1, c2, c3, c4, c5, c6, c7⟩
  have hll_ge1 : (1 : ℝ) ≤ Real.log (Real.log (r : ℝ)) := c1.le
  have hlog_pos : 0 < Real.log (r : ℝ) := by
    have : (1 : ℝ) < r := by exact_mod_cast (by omega : 1 < r)
    exact Real.log_pos this
  have hdiv_le : Real.log (r : ℝ) / Real.log (Real.log (r : ℝ)) ≤ Real.log (r : ℝ) :=
    div_le_self hlog_pos.le hll_ge1
  refine ⟨c1, c2, ?_, ?_, ?_, c6⟩
  · nlinarith
  · have : 4 * (C₀ * (Real.log (r : ℝ) / Real.log (Real.log (r : ℝ)))) / τ ≤
        4 * C₀ * Real.log (r : ℝ) / τ := by
      refine div_le_div_of_nonneg_right ?_ hτ.le
      nlinarith
    exact this.trans c4
  · nlinarith

private lemma packet_explicit_size_of_log_bound {M_star r K : ℕ} {C_pc η : ℝ}
    (hC_pc : 10 ≤ C_pc) (hη0 : 0 < η) (hη1 : η < 1 / 10)
    (hr16 : 16 ≤ r) (hK : 2 ≤ K)
    (hll_gt1 : 1 < Real.log (Real.log (r : ℝ)))
    (hlog_const : Real.log (2 * C_pc ^ 5) + Real.log (η⁻¹) ≤ Real.log (Real.log (r : ℝ)))
    (hK_le :
      (K : ℝ) ≤ (2 * (M_star + 6 : ℝ))⁻¹ * (Real.log (r : ℝ) / Real.log (Real.log (r : ℝ)))) :
    η⁻¹ * (2 * ((K + 1 : ℕ) : ℝ) ^ M_star) ^ K * (C_pc * K) ^ (5 * K) ≤ (r : ℝ) := by
  set C₀ : ℝ := (2 * (M_star + 6 : ℝ))⁻¹
  have hlog_pos : 0 < Real.log (r : ℝ) :=
    Real.log_pos (by exact_mod_cast (by omega : 1 < r))
  have hll_pos : 0 < Real.log (Real.log (r : ℝ)) := by linarith
  have hr_pos : (0 : ℝ) < r := by exact_mod_cast (by omega : 0 < r)
  have hK_le_log : (K : ℝ) ≤ Real.log (r : ℝ) := by
    have hdiv : Real.log (r : ℝ) / Real.log (Real.log (r : ℝ)) ≤ Real.log (r : ℝ) :=
      div_le_self hlog_pos.le hll_gt1.le
    have hdiv_nn : 0 ≤ Real.log (r : ℝ) / Real.log (Real.log (r : ℝ)) := by positivity
    have hC0_le1 : C₀ ≤ 1 := by
      dsimp [C₀]
      exact inv_le_one_of_one_le₀ (by have : (0 : ℝ) ≤ M_star := Nat.cast_nonneg _; linarith)
    nlinarith only [hK_le, hdiv, hdiv_nn, hC0_le1]
  have hK1_le_log : ((K + 1 : ℕ) : ℝ) ≤ Real.log (r : ℝ) ^ 2 := by
    have hlog_ge2 : 2 ≤ Real.log (r : ℝ) := by
      have : Real.exp 1 < Real.log (r : ℝ) := by
        rw [← Real.exp_log hlog_pos]
        exact Real.exp_lt_exp.mpr hll_gt1
      have : (2 : ℝ) < Real.exp 1 := by
        have := Real.add_one_lt_exp (by norm_num : (1 : ℝ) ≠ 0)
        linarith
      linarith
    push_cast
    nlinarith
  set B : ℝ := 2 * ((K + 1 : ℕ) : ℝ) ^ M_star
  have hB_pos : 0 < B := by positivity
  have hK_pos : (0 : ℝ) < K := by positivity
  have hlog_lhs :
      Real.log (η⁻¹ * B ^ K * (C_pc * K) ^ (5 * K)) ≤ Real.log (r : ℝ) := by
    have hrw :
        η⁻¹ * B ^ K * (C_pc * K) ^ (5 * K) =
        η⁻¹ * (2 * C_pc ^ 5) ^ K * (((K + 1 : ℕ) : ℝ) ^ (M_star * K)) * ((K : ℝ) ^ (5 * K)) := by
      dsimp [B]
      rw [mul_pow, mul_pow, mul_pow, ← pow_mul, ← pow_mul]
      ring
    rw [hrw, Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity),
      Real.log_pow, Real.log_pow, Real.log_pow]
    have hlogK1 : Real.log ((K + 1 : ℕ) : ℝ) ≤ 2 * Real.log (Real.log (r : ℝ)) := by
      calc
        Real.log ((K + 1 : ℕ) : ℝ) ≤ Real.log (Real.log (r : ℝ) ^ 2) :=
          Real.log_le_log (by positivity) hK1_le_log
        _ = 2 * Real.log (Real.log (r : ℝ)) := by rw [Real.log_pow]; norm_num
    have hlogK : Real.log (K : ℝ) ≤ Real.log (Real.log (r : ℝ)) :=
      Real.log_le_log hK_pos hK_le_log
    have h1 : Real.log η⁻¹ + (K : ℝ) * Real.log (2 * C_pc ^ 5) ≤
        (K : ℝ) * Real.log (Real.log (r : ℝ)) := by
      have hK1 : (1 : ℝ) ≤ K := by exact_mod_cast (by omega : 1 ≤ K)
      have hηinv : 0 ≤ Real.log η⁻¹ := Real.log_nonneg (one_le_inv₀ hη0 |>.mpr (by linarith))
      calc
        Real.log η⁻¹ + (K : ℝ) * Real.log (2 * C_pc ^ 5)
          ≤ (K : ℝ) * Real.log η⁻¹ + (K : ℝ) * Real.log (2 * C_pc ^ 5) := by
            have := mul_le_mul_of_nonneg_right hK1 hηinv
            linarith
        _ = (K : ℝ) * (Real.log (2 * C_pc ^ 5) + Real.log η⁻¹) := by ring
        _ ≤ (K : ℝ) * Real.log (Real.log (r : ℝ)) :=
            mul_le_mul_of_nonneg_left hlog_const hK_pos.le
    have h2 : ((M_star * K : ℕ) : ℝ) * Real.log ((K + 1 : ℕ) : ℝ) ≤
        2 * (M_star : ℝ) * (K : ℝ) * Real.log (Real.log (r : ℝ)) := by
      rw [Nat.cast_mul]
      have := mul_le_mul_of_nonneg_left hlogK1 (by positivity : (0 : ℝ) ≤ M_star * K)
      linarith only [this]
    have h3 : ((5 * K : ℕ) : ℝ) * Real.log (K : ℝ) ≤
        5 * (K : ℝ) * Real.log (Real.log (r : ℝ)) := by
      rw [Nat.cast_mul, Nat.cast_ofNat]
      have := mul_le_mul_of_nonneg_left hlogK (by positivity : (0 : ℝ) ≤ 5 * K)
      linarith only [this]
    have htotal :
        (2 * (M_star : ℝ) + 6) * (K : ℝ) * Real.log (Real.log (r : ℝ)) ≤ Real.log (r : ℝ) := by
      have hmul := mul_le_mul_of_nonneg_right hK_le hll_pos.le
      rw [mul_div_assoc', div_mul_cancel₀ _ (ne_of_gt hll_pos)] at hmul
      have hC0_eq : (2 * (M_star : ℝ) + 6) * C₀ ≤ 1 := by
        dsimp [C₀]
        rw [mul_inv_le_iff₀ (by positivity)]
        linarith
      calc
        (2 * (M_star : ℝ) + 6) * (K : ℝ) * Real.log (Real.log (r : ℝ))
          = (2 * (M_star : ℝ) + 6) * ((K : ℝ) * Real.log (Real.log (r : ℝ))) := by ring
        _ ≤ (2 * (M_star : ℝ) + 6) * (C₀ * Real.log (r : ℝ)) :=
            mul_le_mul_of_nonneg_left hmul (by positivity)
        _ = ((2 * (M_star : ℝ) + 6) * C₀) * Real.log (r : ℝ) := by ring
        _ ≤ 1 * Real.log (r : ℝ) := mul_le_mul_of_nonneg_right hC0_eq hlog_pos.le
        _ = Real.log (r : ℝ) := one_mul _
    linarith only [h1, h2, h3, htotal]
  rw [← Real.exp_log (by positivity : 0 < η⁻¹ * B ^ K * (C_pc * K) ^ (5 * K)),
    ← Real.exp_log hr_pos]
  exact Real.exp_le_exp.mpr hlog_lhs

/-- **Proposition 3.1 (Exact moment twins, `prop:moment-twins`)**: for every prescribed target
support fraction `α_* > 0`, there exist constants `M_* ∈ ℕ`, `C₀, C₁ > 0`, and `r₀ ∈ ℕ` such
that for every `r ≥ r₀` and every `K` with `2 ≤ K ≤ C₀ (log r / log (log r))`, there exist
nonnegative vectors `a⁰, a¹ : Fin r → ℝ` summing to `1`, with identical power sums through
degree `K`, entry bound `max a_i^(b) ≤ C₁ (K + 2)^M_* / r`, low support
`#{i | a_i⁰ > 0} ≤ α_* r`, and moderate block `#{i | (1/4)/r ≤ a_i¹ ≤ 4/r} ≥ (1/2) r`. -/
theorem exact_moment_twins (α_star : ℝ) (hα : 0 < α_star) :
    ∃ (M_star : ℕ) (C₀ C₁ : ℝ) (r₀ : ℕ),
      6 ≤ M_star ∧ 0 < C₀ ∧ 0 < C₁ ∧ 16 ≤ r₀ ∧
      ∀ (r K : ℕ), r₀ ≤ r → 2 ≤ K → (K : ℝ) ≤ C₀ * (Real.log r / Real.log (Real.log r)) →
        ∃ (a₀ a₁ : Fin r → ℝ),
          (∀ i, 0 ≤ a₀ i) ∧ (∀ i, 0 ≤ a₁ i) ∧
          (∑ i, a₀ i = 1) ∧ (∑ i, a₁ i = 1) ∧
          (∀ k, 1 ≤ k → k ≤ K → ∑ i, (a₀ i) ^ k = ∑ i, (a₁ i) ^ k) ∧
          (∀ i, a₀ i ≤ C₁ * ((K + 2 : ℕ) : ℝ) ^ M_star / (r : ℝ)) ∧
          (∀ i, a₁ i ≤ C₁ * ((K + 2 : ℕ) : ℝ) ^ M_star / (r : ℝ)) ∧
          (((Finset.univ.filter fun i : Fin r ↦ 0 < a₀ i).card : ℝ) ≤ α_star * (r : ℝ)) ∧
          ((1 / 2 : ℝ) * (r : ℝ) ≤
            ((Finset.univ.filter fun i : Fin r ↦
              (1 / 4 : ℝ) / (r : ℝ) ≤ a₁ i ∧ a₁ i ≤ 4 / (r : ℝ)).card : ℝ)) := by
  classical
  obtain ⟨C_ep, hC_ep, M₀, hM₀, hep⟩ := endpoint_concentration
  obtain ⟨C_pc, hC_pc, hpc⟩ := quantitative_packet_correction
  -- Step 1: Choose `η` and `M_*` so that `η + C_ep (2/3)^M_* ≤ min(α_star / 2, 1/10)`.
  let τ : ℝ := min (α_star / 3) (1 / 20)
  have hτ_pos : 0 < τ := lt_min (by positivity) (by norm_num)
  have hτ_le_α : τ ≤ α_star / 3 := min_le_left _ _
  have hτ_le_20 : τ ≤ 1 / 20 := min_le_right _ _
  let η : ℝ := τ
  have hη0 : 0 < η := hτ_pos
  have hη1 : η < 1 / 10 := lt_of_le_of_lt hτ_le_20 (by norm_num)
  have hlim : Tendsto (fun M : ℕ ↦ C_ep * (2 / 3 : ℝ) ^ M) atTop (𝓝 0) := by
    simpa using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity)
        (by norm_num : (2 / 3 : ℝ) < 1)).const_mul C_ep
  obtain ⟨M₁, hM₁⟩ := (hlim.eventually (gt_mem_nhds hτ_pos)).exists_forall_of_atTop
  set M_star : ℕ := max M₀ M₁
  have hM_ge6 : 6 ≤ M_star := le_trans hM₀ (le_max_left _ _)
  have hδ_lt : C_ep * (2 / 3 : ℝ) ^ M_star < τ := hM₁ M_star (le_max_right _ _)
  -- Step 2: Choose `C₀` small enough that `K ≤ C₀ log r / log log r` gives the size bound.
  set C₀ : ℝ := (2 * (M_star + 6 : ℝ))⁻¹
  have hC₀_pos : 0 < C₀ := by positivity
  obtain ⟨r₀, hr₀_ge, hr₀_prop⟩ := exists_moment_twins_threshold (C_pc := C_pc) hC₀_pos hτ_pos
  refine ⟨M_star, C₀, 6, r₀, hM_ge6, hC₀_pos, by norm_num, hr₀_ge, ?_⟩
  intro r K hr hK hK_le
  rcases hr₀_prop r hr with ⟨hll_gt1, hlog_const, hK_small1, hK_small2, hK_small3, _⟩
  have hr_pos : (0 : ℝ) < r := by exact_mod_cast (by omega : 0 < r)
  -- Apply endpoint concentration `hep` at `M_star, K`.
  have hep_inst := hep M_star (le_max_left _ _) K hK
  set μ : ℝ := ∑ j : Fin (K + 2), baryProb1 K M_star j * baryNode M_star j
  rcases hep_inst with ⟨hν0_zero, hν1_one, _, hμ_half, hμ_two, hrescaled_bd, hrescaled1_lo,
    hrescaled1_hi⟩
  -- Define rescaled atoms `z_j = baryNode M_star j / μ` in `[0, B]` with `B = 2 * (K + 1)^M_star`.
  let z : Fin (K + 2) → ℝ := fun j ↦ baryNode M_star j / μ
  let B : ℝ := 2 * ((K + 1 : ℕ) : ℝ) ^ M_star
  have hB1 : 1 ≤ B := by
    dsimp [B]
    have h1 : (1 : ℝ) ≤ ((K + 1 : ℕ) : ℝ) ^ M_star :=
      one_le_pow₀ (by exact_mod_cast (by omega : 1 ≤ K + 1))
    linarith only [h1]
  obtain ⟨hp₀_nn, hp₁_nn, hp₀_sum, hp₁_sum, hmom_raw⟩ := baryProb_properties (K := K) (M := M_star)
    (by omega)
  have hmom_rescaled : ∀ k ≤ K,
      ∑ j, baryProb0 K M_star j * (z j) ^ k = ∑ j, baryProb1 K M_star j * (z j) ^ k := by
    intro k hk
    simp only [z, div_pow, mul_div_assoc', ← Finset.sum_div, hmom_raw k hk]
  have hr_explicit : η⁻¹ * B ^ K * (C_pc * K) ^ (5 * K) ≤ (r : ℝ) :=
    packet_explicit_size_of_log_bound hC_pc hη0 hη1 (le_trans hr₀_ge hr) hK hll_gt1 hlog_const hK_le
  have hr_4K : 4 * (K : ℝ) / η ≤ (r : ℝ) :=
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hK_le (by norm_num)) hη0.le).trans
      hK_small2
  -- Apply `quantitative_packet_correction`.
  obtain ⟨n₀, n₁, δ, hn₀sum, hn₁sum, hn₀close, hn₁close, hmom_emp, _, _, hctrl_range⟩ :=
    hpc hK hM_ge6 hη0 hη1 hB1 hrescaled_bd hrescaled_bd hp₀_nn hp₁_nn hp₀_sum hp₁_sum
      hmom_rescaled hr_explicit hr_4K
  set N : ℕ := Nat.floor (η * (r : ℝ) / (K : ℝ))
  -- Realize the multisets as vectors `x₀, x₁ : Fin r → ℝ`.
  obtain ⟨x₀, hx₀_mom, hx₀_card, hx₀_mem⟩ :=
    exists_vector_of_counts n₀ z (controlNode K) hn₀sum
  obtain ⟨x₁, hx₁_mom, hx₁_card, hx₁_mem⟩ :=
    exists_vector_of_counts n₁ z (fun j ↦ controlNode K j + δ j) hn₁sum
  -- Compute bounds on the common empirical mean `m̄ = (∑ i, x₀ i) / r ∈ [1/2, 2]`.
  set mbar : ℝ := (∑ i : Fin r, x₀ i) / (r : ℝ)
  have hx0_mean_base : ∑ j : Fin (K + 2), baryProb0 K M_star j * z j = 1 := by
    have h1 := hmom_rescaled 1 (by omega)
    simp only [pow_one] at h1
    rw [h1]
    dsimp [z]
    simp_rw [← mul_div_assoc, ← Finset.sum_div]
    exact div_self (ne_of_gt (by linarith only [hμ_half] : (0 : ℝ) < μ))
  -- Compute exact `mbar` using `b = 0` (where control points are unmoved in `[1, 2]`).
  have hsum_x0_eq :
      ∑ i : Fin r, x₀ i =
        (∑ j : Fin (K + 2), (n₀ j : ℝ) * z j) + (N : ℝ) * ∑ j : Fin K, controlNode K j := by
    simpa [pow_one] using hx₀_mom 1
  have hKN_le : (K : ℝ) * (N : ℝ) ≤ η * (r : ℝ) := by
    have hNle : (N : ℝ) ≤ η * (r : ℝ) / (K : ℝ) := Nat.floor_le (by positivity)
    have h := mul_le_mul_of_nonneg_left hNle (by positivity : (0 : ℝ) ≤ K)
    rwa [mul_div_cancel₀ _ (by positivity)] at h
  have hctrl_sum_lo : 0 ≤ (N : ℝ) * ∑ j : Fin K, controlNode K j := by
    refine mul_nonneg (Nat.cast_nonneg _) (Finset.sum_nonneg fun j _ ↦ ?_)
    linarith only [(controlNode_bounds j).1]
  have hctrl_sum_hi : (N : ℝ) * ∑ j : Fin K, controlNode K j ≤ 2 * η * (r : ℝ) := by
    have hsum_le : ∑ j : Fin K, controlNode K j ≤ 2 * (K : ℝ) := by
      calc
        ∑ j : Fin K, controlNode K j ≤ ∑ _j : Fin K, (2 : ℝ) :=
          Finset.sum_le_sum fun j _ ↦ (controlNode_bounds j).2.le
        _ = 2 * (K : ℝ) := by simp [mul_comm]
    calc
      (N : ℝ) * ∑ j : Fin K, controlNode K j ≤ (N : ℝ) * (2 * (K : ℝ)) :=
        mul_le_mul_of_nonneg_left hsum_le (Nat.cast_nonneg _)
      _ = 2 * ((K : ℝ) * (N : ℝ)) := by ring
      _ ≤ 2 * (η * (r : ℝ)) := by linarith only [hKN_le]
      _ = 2 * η * (r : ℝ) := by ring
  -- Bound the base-sum error `|∑ j, (n₀ j - r (1 - η) p₀ j) z j| ≤ (K + 2)(K + 1) B ≤ r / 4`.
  have hbase_err :
      |(∑ j : Fin (K + 2), (n₀ j : ℝ) * z j) - (r : ℝ) * (1 - η)| ≤ (r : ℝ) / 4 := by
    have hrew :
        (∑ j : Fin (K + 2), (n₀ j : ℝ) * z j) - (r : ℝ) * (1 - η) =
        ∑ j : Fin (K + 2), ((n₀ j : ℝ) - (r : ℝ) * (1 - η) * baryProb0 K M_star j) * z j := by
      simp_rw [sub_mul, Finset.sum_sub_distrib, mul_assoc, ← Finset.mul_sum, hx0_mean_base, mul_one]
    rw [hrew]
    have hB_le_r : ((K + 2 : ℕ) : ℝ) * ((K : ℝ) + 1) * B ≤ (r : ℝ) / 4 := by
      -- Since `B^K * (C_pc * K)^(5K) ≤ η r ≤ r / 20` and `K ≥ 2`, `B ≤ B^K`.
      have hB_le_BK : B ≤ B ^ K := by
        calc B = B ^ 1 := (pow_one B).symm
          _ ≤ B ^ K := pow_le_pow_right₀ hB1 (by omega)
      have hK2 : (2 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
      have hK_le_C : 4 * ((K + 2 : ℕ) : ℝ) * ((K : ℝ) + 1) ≤ (C_pc * (K : ℝ)) ^ (5 * K) := by
        have h1 : 4 * ((K + 2 : ℕ) : ℝ) * ((K : ℝ) + 1) ≤ (10 * (K : ℝ)) ^ 2 := by
          push_cast; nlinarith only [hK2]
        have h2 : (10 * (K : ℝ)) ^ 2 ≤ (C_pc * (K : ℝ)) ^ 2 :=
          pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right hC_pc (Nat.cast_nonneg K)) 2
        have h10K : (1 : ℝ) ≤ C_pc * (K : ℝ) := by nlinarith only [hC_pc, hK2]
        have h3 : (C_pc * (K : ℝ)) ^ 2 ≤ (C_pc * (K : ℝ)) ^ (5 * K) :=
          pow_le_pow_right₀ h10K (by omega)
        exact h1.trans (h2.trans h3)
      have hη_inv_ge : (1 : ℝ) ≤ η⁻¹ := (one_le_inv₀ hη0).mpr (by linarith only [hη1])
      have hmul := mul_le_mul hB_le_BK hK_le_C (by positivity) (by positivity)
      have hle_r : B ^ K * (C_pc * (K : ℝ)) ^ (5 * K) ≤ (r : ℝ) := by
        calc
          B ^ K * (C_pc * (K : ℝ)) ^ (5 * K)
            ≤ η⁻¹ * (B ^ K * (C_pc * (K : ℝ)) ^ (5 * K)) :=
              le_mul_of_one_le_left (by positivity) hη_inv_ge
          _ = η⁻¹ * B ^ K * (C_pc * (K : ℝ)) ^ (5 * K) := by ring
          _ ≤ (r : ℝ) := hr_explicit
      linarith only [hmul, hle_r]
    calc
      |∑ j : Fin (K + 2), ((n₀ j : ℝ) - (r : ℝ) * (1 - η) * baryProb0 K M_star j) * z j|
        ≤ ∑ j : Fin (K + 2), |((n₀ j : ℝ) - (r : ℝ) * (1 - η) * baryProb0 K M_star j) * z j| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _j : Fin (K + 2), ((K : ℝ) + 1) * B := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          rw [abs_mul, abs_of_nonneg (hrescaled_bd j).1]
          exact mul_le_mul (hn₀close j) (hrescaled_bd j).2 (hrescaled_bd j).1 (by positivity)
      _ = ((K + 2 : ℕ) : ℝ) * ((K : ℝ) + 1) * B := by simp [mul_assoc]
      _ ≤ (r : ℝ) / 4 := hB_le_r
  have hmbar_lo : (1 / 2 : ℝ) ≤ mbar := by
    dsimp [mbar]
    rw [le_div_iff₀ hr_pos, hsum_x0_eq]
    have h1 := (abs_le.mp hbase_err).1
    nlinarith only [h1, hη1, hctrl_sum_lo, hr_pos]
  have hmbar_hi : mbar ≤ 2 := by
    dsimp [mbar]
    rw [div_le_iff₀ hr_pos, hsum_x0_eq]
    have h2 := (abs_le.mp hbase_err).2
    nlinarith only [h2, hη1, hctrl_sum_hi, hr_pos]
  have hmbar_pos : 0 < mbar := by linarith only [hmbar_lo]
  -- Define final normalized spectra `a_b i = x_b i / (mbar * r)`.
  let a₀ : Fin r → ℝ := fun i ↦ x₀ i / (mbar * (r : ℝ))
  let a₁ : Fin r → ℝ := fun i ↦ x₁ i / (mbar * (r : ℝ))
  have hx₀_nn (i : Fin r) : 0 ≤ x₀ i := by
    rcases hx₀_mem i with ⟨j, hj⟩ | ⟨j, hj⟩
    · rw [hj]; exact (hrescaled_bd j).1
    · rw [hj]; linarith only [(controlNode_bounds j).1]
  have hx₁_nn (i : Fin r) : 0 ≤ x₁ i := by
    rcases hx₁_mem i with ⟨j, hj⟩ | ⟨j, hj⟩
    · rw [hj]; exact (hrescaled_bd j).1
    · rw [hj]; exact le_trans (by norm_num) (hctrl_range j).1
  have hsum_x1_eq : ∑ i : Fin r, x₁ i = ∑ i : Fin r, x₀ i := by
    have h1 := hx₀_mom 1
    have h2 := hx₁_mom 1
    have h3 := hmom_emp 1 (by omega)
    simp only [pow_one] at h1 h2 h3
    linarith
  refine ⟨a₀, a₁, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; exact div_nonneg (hx₀_nn i) (by positivity)
  · intro i; exact div_nonneg (hx₁_nn i) (by positivity)
  · dsimp [a₀]
    rw [← Finset.sum_div]
    dsimp [mbar]
    have hrne : (r : ℝ) ≠ 0 := ne_of_gt hr_pos
    have hmne : (∑ i : Fin r, x₀ i) ≠ 0 := by
      have : (1 / 2 : ℝ) * (r : ℝ) ≤ ∑ i : Fin r, x₀ i := (le_div_iff₀ hr_pos).mp hmbar_lo
      linarith
    field_simp [hrne, hmne]
  · dsimp [a₁]
    rw [← Finset.sum_div, hsum_x1_eq]
    dsimp [mbar]
    have hrne : (r : ℝ) ≠ 0 := ne_of_gt hr_pos
    have hmne : (∑ i : Fin r, x₀ i) ≠ 0 := by
      have : (1 / 2 : ℝ) * (r : ℝ) ≤ ∑ i : Fin r, x₀ i := (le_div_iff₀ hr_pos).mp hmbar_lo
      linarith
    field_simp [hrne, hmne]
  · intro k _ hk
    dsimp [a₀, a₁]
    simp_rw [div_pow, ← Finset.sum_div]
    congr 1
    rw [hx₀_mom k, hx₁_mom k, hmom_emp k hk]
  · intro i
    have hx_le : x₀ i ≤ max B (5 / 2) := by
      rcases hx₀_mem i with ⟨j, hj⟩ | ⟨j, hj⟩
      · rw [hj]; exact le_trans (hrescaled_bd j).2 (le_max_left _ _)
      · rw [hj]
        have hlt : controlNode K j ≤ 2 := (controlNode_bounds j).2.le
        exact le_trans (by linarith only [hlt]) (le_max_right _ _)
    have hmax_le : max B (5 / 2) ≤ 3 * ((K + 2 : ℕ) : ℝ) ^ M_star := by
      refine max_le ?_ ?_
      · dsimp [B]
        have h1 : ((K + 1 : ℕ) : ℝ) ^ M_star ≤ ((K + 2 : ℕ) : ℝ) ^ M_star :=
          pow_le_pow_left₀ (by positivity) (by exact_mod_cast Nat.le_succ (K + 1)) M_star
        linarith
      · have h1 : (1 : ℝ) ≤ ((K + 2 : ℕ) : ℝ) ^ M_star :=
          one_le_pow₀ (by exact_mod_cast (by omega : 1 ≤ K + 2))
        linarith
    dsimp [a₀]
    calc
      x₀ i / (mbar * (r : ℝ)) ≤ (3 * ((K + 2 : ℕ) : ℝ) ^ M_star) / ((1 / 2) * (r : ℝ)) :=
        div_le_div₀ (by positivity) (hx_le.trans hmax_le) (by positivity)
          (mul_le_mul_of_nonneg_right hmbar_lo hr_pos.le)
      _ = 6 * ((K + 2 : ℕ) : ℝ) ^ M_star / (r : ℝ) := by ring
  · intro i
    have hx_le : x₁ i ≤ max B (5 / 2) := by
      rcases hx₁_mem i with ⟨j, hj⟩ | ⟨j, hj⟩
      · rw [hj]; exact le_trans (hrescaled_bd j).2 (le_max_left _ _)
      · rw [hj]; exact le_trans (hctrl_range j).2 (le_max_right _ _)
    have hmax_le : max B (5 / 2) ≤ 3 * ((K + 2 : ℕ) : ℝ) ^ M_star := by
      refine max_le ?_ ?_
      · dsimp [B]
        have h1 : ((K + 1 : ℕ) : ℝ) ^ M_star ≤ ((K + 2 : ℕ) : ℝ) ^ M_star :=
          pow_le_pow_left₀ (by positivity) (by exact_mod_cast Nat.le_succ (K + 1)) M_star
        linarith
      · have h1 : (1 : ℝ) ≤ ((K + 2 : ℕ) : ℝ) ^ M_star :=
          one_le_pow₀ (by exact_mod_cast (by omega : 1 ≤ K + 2))
        linarith
    dsimp [a₁]
    calc
      x₁ i / (mbar * (r : ℝ)) ≤ (3 * ((K + 2 : ℕ) : ℝ) ^ M_star) / ((1 / 2) * (r : ℝ)) :=
        div_le_div₀ (by positivity) (hx_le.trans hmax_le) (by positivity)
          (mul_le_mul_of_nonneg_right hmbar_lo hr_pos.le)
      _ = 6 * ((K + 2 : ℕ) : ℝ) ^ M_star / (r : ℝ) := by ring
  · -- Low support of `a₀`: every `z 0 = 0` atom maps to `0`, so `#(0 < a₀) ≤ r - n₀ 0`.
    have hfilt_eq :
        (Finset.univ.filter fun i : Fin r ↦ 0 < a₀ i) =
        (Finset.univ.filter fun i : Fin r ↦ 0 < x₀ i) := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, a₀, div_pos_iff_of_pos_right
        (mul_pos hmbar_pos hr_pos)]
    rw [hfilt_eq, hx₀_card (fun u ↦ 0 < u)]
    have hz0 : z 0 = 0 := by simp [z, baryNode_zero (by omega : 1 ≤ M_star)]
    have hn00_le_sum : n₀ 0 ≤ ∑ j : Fin (K + 2), n₀ j :=
      Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ _)
    have hcard_le :
        (∑ j : Fin (K + 2), if 0 < z j then n₀ j else 0) +
        (∑ j : Fin K, if 0 < controlNode K j then N else 0) ≤ r - n₀ 0 := by
      have h1 : (∑ j : Fin (K + 2), if 0 < z j then n₀ j else 0) ≤
          (∑ j : Fin (K + 2), n₀ j) - n₀ 0 := by
        have hsplit := Finset.add_sum_erase Finset.univ n₀ (Finset.mem_univ (0 : Fin (K + 2)))
        have hsplit' := Finset.add_sum_erase Finset.univ
          (fun j : Fin (K + 2) ↦ if 0 < z j then n₀ j else 0) (Finset.mem_univ (0 : Fin (K + 2)))
        have h00 : (if 0 < z 0 then n₀ 0 else 0) = 0 := by rw [hz0]; simp
        have hrest :
            ∑ j ∈ Finset.univ.erase (0 : Fin (K + 2)), (if 0 < z j then n₀ j else 0) ≤
            ∑ j ∈ Finset.univ.erase (0 : Fin (K + 2)), n₀ j :=
          Finset.sum_le_sum fun j _ ↦ by split_ifs <;> omega
        omega
      have h2 : (∑ j : Fin K, if 0 < controlNode K j then N else 0) ≤ K * N := by
        calc
          (∑ j : Fin K, if 0 < controlNode K j then N else 0)
            ≤ ∑ _j : Fin K, N := Finset.sum_le_sum fun j _ ↦ by split_ifs <;> omega
          _ = K * N := by simp
      omega
    have hn00_le_r : n₀ 0 ≤ r := by omega
    have hreal_le :
        (((∑ j : Fin (K + 2), if 0 < z j then n₀ j else 0) +
          (∑ j : Fin K, if 0 < controlNode K j then N else 0) : ℕ) : ℝ) ≤
        (r : ℝ) - (n₀ 0 : ℝ) := by
      have hcast : ((r - n₀ 0 : ℕ) : ℝ) = (r : ℝ) - (n₀ 0 : ℝ) := Nat.cast_sub hn00_le_r
      rw [← hcast]
      exact_mod_cast hcard_le
    have hn00_lo : (r : ℝ) * (1 - η) * baryProb0 K M_star 0 - ((K : ℝ) + 1) ≤ (n₀ 0 : ℝ) := by
      have := (abs_le.mp (hn₀close 0)).1
      linarith
    have hprob0_lo : 1 - τ ≤ baryProb0 K M_star 0 := by linarith
    have hK1_le : (K : ℝ) + 1 ≤ τ * (r : ℝ) / 2 := by linarith
    calc
      (((∑ j : Fin (K + 2), if 0 < z j then n₀ j else 0) +
        (∑ j : Fin K, if 0 < controlNode K j then N else 0) : ℕ) : ℝ)
        ≤ (r : ℝ) - (n₀ 0 : ℝ) := hreal_le
      _ ≤ (r : ℝ) - ((r : ℝ) * (1 - η) * (1 - τ) - ((K : ℝ) + 1)) := by
          have hmul : (r : ℝ) * (1 - η) * (1 - τ) ≤ (r : ℝ) * (1 - η) * baryProb0 K M_star 0 :=
            mul_le_mul_of_nonneg_left hprob0_lo
              (mul_nonneg hr_pos.le (by linarith only [hη1]))
          linarith only [hn00_lo, hmul]
      _ = (r : ℝ) * (τ + τ - τ * τ) + ((K : ℝ) + 1) := by dsimp [η]; ring
      _ ≤ 2 * τ * (r : ℝ) + τ * (r : ℝ) / 2 := by
          have hsq : 0 ≤ (r : ℝ) * (τ * τ) := mul_nonneg hr_pos.le (mul_self_nonneg τ)
          linarith only [hsq, hK1_le]
      _ ≤ α_star * (r : ℝ) := by
          have hta : τ * (r : ℝ) ≤ (α_star / 3) * (r : ℝ) :=
            mul_le_mul_of_nonneg_right hτ_le_α hr_pos.le
          have hr_nonneg : (0 : ℝ) ≤ α_star * (r : ℝ) := mul_nonneg hα.le hr_pos.le
          linarith only [hta, hr_nonneg]
  · -- Moderate block of `a₁`: the distinguished atom `z 1 ∈ [1/2, 2]` gives `a₁ ∈ [1/(4r), 4/r]`.
    have hsub :
        (Finset.univ.filter fun i : Fin r ↦ x₁ i = z ⟨1, by omega⟩) ⊆
        (Finset.univ.filter fun i : Fin r ↦
          (1 / 4 : ℝ) / (r : ℝ) ≤ a₁ i ∧ a₁ i ≤ 4 / (r : ℝ)) := by
      intro i hi
      have hxi : x₁ i = z ⟨1, by omega⟩ := (Finset.mem_filter.mp hi).2
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ i, ?_, ?_⟩
      · dsimp [a₁]
        rw [hxi]
        calc
          (1 / 4 : ℝ) / (r : ℝ) = (1 / 2 : ℝ) / (2 * (r : ℝ)) := by ring
          _ ≤ z ⟨1, by omega⟩ / (mbar * (r : ℝ)) :=
            div_le_div₀ (by positivity) hrescaled1_lo (by positivity)
              (mul_le_mul_of_nonneg_right hmbar_hi hr_pos.le)
      · dsimp [a₁]
        rw [hxi]
        calc
          z ⟨1, by omega⟩ / (mbar * (r : ℝ)) ≤ 2 / ((1 / 2 : ℝ) * (r : ℝ)) :=
            div_le_div₀ (by positivity) hrescaled1_hi (by positivity)
              (mul_le_mul_of_nonneg_right hmbar_lo hr_pos.le)
          _ = 4 / (r : ℝ) := by ring
    have hcard_ge :
        n₁ ⟨1, by omega⟩ ≤
          (Finset.univ.filter fun i : Fin r ↦
            (1 / 4 : ℝ) / (r : ℝ) ≤ a₁ i ∧ a₁ i ≤ 4 / (r : ℝ)).card := by
      refine le_trans ?_ (Finset.card_le_card hsub)
      rw [hx₁_card (fun u ↦ u = z ⟨1, by omega⟩)]
      have h1 : n₁ ⟨1, by omega⟩ ≤
          ∑ j : Fin (K + 2), if z j = z ⟨1, by omega⟩ then n₁ j else 0 := by
        have := Finset.single_le_sum
          (f := fun j : Fin (K + 2) ↦ if z j = z ⟨1, by omega⟩ then n₁ j else 0)
          (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ (⟨1, by omega⟩ : Fin (K + 2)))
        simpa using this
      omega
    have hn11_lo :
        (r : ℝ) * (1 - η) * baryProb1 K M_star ⟨1, by omega⟩ - ((K : ℝ) + 1) ≤
          (n₁ ⟨1, by omega⟩ : ℝ) := by
      have := (abs_le.mp (hn₁close ⟨1, by omega⟩)).1
      linarith
    have hprob1_lo : (19 / 20 : ℝ) ≤ baryProb1 K M_star ⟨1, by omega⟩ := by
      linarith [hτ_le_20]
    have hK1_le8 : (K : ℝ) + 1 ≤ (r : ℝ) / 8 := by linarith
    have hcast_ge : (n₁ ⟨1, by omega⟩ : ℝ) ≤
        ((Finset.univ.filter fun i : Fin r ↦
          (1 / 4 : ℝ) / (r : ℝ) ≤ a₁ i ∧ a₁ i ≤ 4 / (r : ℝ)).card : ℝ) := by
      exact_mod_cast hcard_ge
    have hmul : (r : ℝ) * (19 / 20) * (19 / 20) ≤
        (r : ℝ) * (1 - η) * baryProb1 K M_star ⟨1, by omega⟩ := by
      have h1 : (19 / 20 : ℝ) ≤ 1 - η := by dsimp [η]; linarith only [hτ_le_20]
      have h19 : (19 / 20 : ℝ) * (19 / 20) ≤ (1 - η) * baryProb1 K M_star ⟨1, by omega⟩ :=
        mul_le_mul h1 hprob1_lo (by norm_num) (by linarith only [h1])
      have h19r := mul_le_mul_of_nonneg_left h19 hr_pos.le
      linarith only [h19r]
    linarith only [hcast_ge, hn11_lo, hK1_le8, hmul, hr_pos]


end MomentTwins

end Papers.arxiv_2608_01770
