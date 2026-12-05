module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gil Cohen, Itay Cohen, "Wide Replacement
   Products Meet Gray Codes: Toward Optimal Small-Bias Sets", lipics-ccc-2026-21, DOI:
   https://doi.org/10.4230/LIPIcs.CCC.2026.21. Original paper copyright (c) the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Cslib.Probability.PMF
public import CslibFrontier.Probability.SmallBias
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Papers.lipics_ccc_2026_21.Defs
import Papers.lipics_ccc_2026_21.ConflictFree
import Papers.lipics_ccc_2026_21.WalkBias
import Papers.lipics_ccc_2026_21.NormBound
import Papers.lipics_ccc_2026_21.ExpanderGadgets
import CslibFrontier.Foundations.Data.Finset.Expect
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Main Theorem: Explicit Small-Bias Sets via Wide Replacement Products and Gray Codes

This module assembles the wide replacement product walk (`WalkBias`), double-conflict-free words
(`ConflictFree`), the spectral norm decay bound (`NormBound`), and the explicit ABNNR92,
shear-translation, and AGHP expander gadgets (`ExpanderGadgets`) to prove Theorem 1 of Cohen and
Cohen (LIPIcs CCC 2026), *Wide Replacement Products Meet Gray Codes: Toward Optimal Small-Bias
Sets*, under standard Lean axioms.

## Main results

* `Papers.lipics_ccc_2026_21.theorem_1`: explicit `ε`-biased sample spaces over `{0, 1}^n` of
  size at most `n / ε ^ (2 + C · log (log (1 / ε)) / √(log (1 / ε)))` for all `0 < ε ≤ exp (-2)`.
* `Papers.lipics_ccc_2026_21.theorem_1_all_eps`: full-range corollary covering all `0 < ε < 1`
  with an additional multiplicative constant `K`.
-/

public section

namespace Papers.lipics_ccc_2026_21

section Helpers

private theorem isSmallBias_mono {n : ℕ} {μ : PMF (Cslib.BitString n)}
    {ε₁ ε₂ : ℝ} (h : Cslib.BitString.IsSmallBias ε₁ μ) (hle : ε₁ ≤ ε₂) :
    Cslib.BitString.IsSmallBias ε₂ μ :=
  fun T hT ↦ (h T hT).trans hle

private theorem isSmallBias_reindex {α : Type*} [Fintype α] [Nonempty α] {n : ℕ}
    (f : α → Cslib.BitString n) {ε : ℝ}
    (hf : Cslib.BitString.IsSmallBias ε ((Cslib.Probability.PMF.uniformOfFintype α).map f)) :
    ∃ (M : ℕ) (_ : NeZero M) (S : Fin M → Cslib.BitString n),
      M = Fintype.card α ∧
      Cslib.BitString.IsSmallBias ε ((Cslib.Probability.PMF.uniformOfFintype (Fin M)).map S) := by
  let M := Fintype.card α
  have hM : 0 < M := Fintype.card_pos
  have hM_nz : NeZero M := ⟨hM.ne'⟩
  let e : Fin M ≃ α := (Fintype.equivFin α).symm
  refine ⟨M, hM_nz, f ∘ e, rfl, fun T hT ↦ ?_⟩
  have hbias :
      Cslib.BitString.bias
          ((Cslib.Probability.PMF.uniformOfFintype (Fin M)).map (f ∘ e)) T =
        Cslib.BitString.bias
          ((Cslib.Probability.PMF.uniformOfFintype α).map f) T := by
    rw [Cslib.BitString.bias_uniformOfFintype_map, Cslib.BitString.bias_uniformOfFintype_map]
    exact Fintype.expect_equiv e _ _ fun _ ↦ rfl
  rw [hbias]
  exact hf T hT

private theorem exists_word_width_between {X : ℝ} (hX : 10 ≤ X) :
    ∃ k : ℕ, 3 ≤ k ∧
      X ≤ ((3 * 2 ^ (k - 1) - 2 : ℕ) : ℝ) ∧
      ((3 * 2 ^ (k - 1) - 2 : ℕ) : ℝ) ≤ 3 * X := by
  classical
  have hex : ∃ k : ℕ, 3 ≤ k ∧ X ≤ ((3 * 2 ^ (k - 1) - 2 : ℕ) : ℝ) := by
    refine ⟨Nat.ceil X + 3, by omega, ?_⟩
    have hpow : Nat.ceil X + 2 < 2 ^ (Nat.ceil X + 2) := Nat.lt_two_pow_self
    have hnat : Nat.ceil X ≤ 3 * 2 ^ (Nat.ceil X + 3 - 1) - 2 := by
      have : Nat.ceil X + 3 - 1 = Nat.ceil X + 2 := by omega
      rw [this]
      omega
    exact (Nat.le_ceil X).trans (by exact_mod_cast hnat)
  let k := Nat.find hex
  have hk_spec : 3 ≤ k ∧ X ≤ ((3 * 2 ^ (k - 1) - 2 : ℕ) : ℝ) := Nat.find_spec hex
  refine ⟨k, hk_spec.1, hk_spec.2, ?_⟩
  by_cases hk3 : k = 3
  · rw [hk3]
    norm_num
    linarith
  · have hk4 : 4 ≤ k := by omega
    have hprev_not : ¬(3 ≤ k - 1 ∧ X ≤ ((3 * 2 ^ (k - 1 - 1) - 2 : ℕ) : ℝ)) :=
      Nat.find_min hex (by omega)
    have hprev_lt : ((3 * 2 ^ (k - 2) - 2 : ℕ) : ℝ) < X := by
      have hsub : k - 1 - 1 = k - 2 := by omega
      rw [hsub] at hprev_not
      have hge3 : 3 ≤ k - 1 := by omega
      push Not at hprev_not
      exact hprev_not hge3
    have hpow_ge : 4 ≤ 2 ^ (k - 2) := by
      have : 2 ^ 2 ≤ 2 ^ (k - 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
      simpa using this
    have hstep : 3 * 2 ^ (k - 1) - 2 ≤ 3 * (3 * 2 ^ (k - 2) - 2) := by
      have hexp : 2 ^ (k - 1) = 2 * 2 ^ (k - 2) := by
        have hk' : k - 1 = (k - 2) + 1 := by omega
        rw [hk', pow_succ, mul_comm]
      omega
    have hstepR : ((3 * 2 ^ (k - 1) - 2 : ℕ) : ℝ) ≤ 3 * ((3 * 2 ^ (k - 2) - 2 : ℕ) : ℝ) := by
      exact_mod_cast hstep
    linarith

private theorem abnnrBaseFactor_ge_one :
    (1 : ℝ) ≤ (PaperLib.InformationTheory.Coding.abnnrBaseDegree : ℝ) ^
      (2 * PaperLib.InformationTheory.Coding.abnnrExpanderPow) := by
  have hdeg : (1 : ℝ) ≤ (PaperLib.InformationTheory.Coding.abnnrBaseDegree : ℝ) := by
    rw [PaperLib.InformationTheory.Coding.abnnrBaseDegree_eq]
    have h1 : 1 ≤ 2 * 257 ^ 12 := by norm_num
    exact_mod_cast h1
  exact one_le_pow₀ hdeg

private noncomputable def abnnrConst : ℝ :=
  (2 ^ 22 : ℝ) * ((PaperLib.InformationTheory.Coding.abnnrBaseDegree : ℝ) ^
    (2 * PaperLib.InformationTheory.Coding.abnnrExpanderPow))

private theorem abnnrConst_ge_two : (2 : ℝ) ≤ abnnrConst := by
  have hB := abnnrBaseFactor_ge_one
  unfold abnnrConst
  have : (2 : ℝ) ≤ (2 ^ 22 : ℝ) := by norm_num
  nlinarith

private noncomputable def outerConst : ℝ :=
  2 * abnnrConst * (2 : ℝ) ^ abnnrPolyExp + 32

private theorem outerConst_ge_32 : (32 : ℝ) ≤ outerConst := by
  unfold outerConst
  have hK := abnnrConst_ge_two
  have hpow : (0 : ℝ) ≤ (2 : ℝ) ^ abnnrPolyExp := by positivity
  nlinarith

private theorem exists_outer_poly (n : ℕ) (hn : 0 < n) {η : ℝ} (hη0 : 0 < η) (hη1 : η ≤ 1) :
    ∃ (m : ℕ) (_ : NeZero m) (outer : ZMod m × ZMod m → Cslib.BitString n),
      (m : ℝ) ^ 2 ≤ outerConst * (n : ℝ) * (1 / η) ^ (abnnrPolyExp + 2) ∧
      Cslib.BitString.IsSmallBias η
        ((Cslib.Probability.PMF.uniformOfFintype (ZMod m × ZMod m)).map outer) := by
  obtain ⟨m, hm, outer, hmsq, hbias⟩ := exists_abnnr_square_smallBias n hn hη0 hη1
  refine ⟨m, hm, outer, ?_, hbias⟩
  have hinv_ge1 : (1 : ℝ) ≤ 1 / η := (one_le_div hη0).mpr hη1
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have h1 : (2 / η) ^ abnnrPolyExp = (2 : ℝ) ^ abnnrPolyExp * (1 / η) ^ abnnrPolyExp := by
    rw [← mul_pow]
    ring
  have h2 : (1 / η) ^ abnnrPolyExp ≤ (1 / η) ^ (abnnrPolyExp + 2) :=
    pow_le_pow_right₀ hinv_ge1 (by omega)
  have h3 : (1 / η) ^ 2 ≤ (1 / η) ^ (abnnrPolyExp + 2) :=
    pow_le_pow_right₀ hinv_ge1 (by omega)
  have hterm1 :
      2 * ((n : ℝ) * abnnrConst * (2 / η) ^ abnnrPolyExp) ≤
        2 * abnnrConst * (2 : ℝ) ^ abnnrPolyExp * (n : ℝ) * (1 / η) ^ (abnnrPolyExp + 2) := by
    rw [h1]
    have hKpos : 0 ≤ abnnrConst := by linarith [abnnrConst_ge_two]
    have h2pos : (0 : ℝ) ≤ (2 : ℝ) ^ abnnrPolyExp := by positivity
    nlinarith [mul_le_mul_of_nonneg_left h2 (mul_nonneg (mul_nonneg (by positivity : (0 : ℝ) ≤ 2)
      (mul_nonneg (Nat.cast_nonneg n) hKpos)) h2pos)]
  have hterm2 : 32 / η ^ 2 ≤ 32 * (n : ℝ) * (1 / η) ^ (abnnrPolyExp + 2) := by
    have hsq : 32 / η ^ 2 = 32 * (1 / η) ^ 2 := by ring
    rw [hsq]
    have hmul : (1 / η) ^ 2 ≤ (n : ℝ) * (1 / η) ^ (abnnrPolyExp + 2) := by
      have hpos : 0 ≤ (1 / η) ^ (abnnrPolyExp + 2) := by positivity
      calc (1 / η) ^ 2 ≤ (1 / η) ^ (abnnrPolyExp + 2) := h3
        _ = 1 * (1 / η) ^ (abnnrPolyExp + 2) := (one_mul _).symm
        _ ≤ (n : ℝ) * (1 / η) ^ (abnnrPolyExp + 2) := mul_le_mul_of_nonneg_right hn1 hpos
    linarith
  have hmsq' : (m : ℝ) ^ 2 ≤
      2 * ((n : ℝ) * abnnrConst * (2 / η) ^ abnnrPolyExp) + 32 / η ^ 2 := by
    simpa [abnnrConst, mul_assoc] using hmsq
  calc (m : ℝ) ^ 2
      ≤ 2 * ((n : ℝ) * abnnrConst * (2 / η) ^ abnnrPolyExp) + 32 / η ^ 2 := hmsq'
    _ ≤ 2 * abnnrConst * (2 : ℝ) ^ abnnrPolyExp * (n : ℝ) * (1 / η) ^ (abnnrPolyExp + 2) +
        32 * (n : ℝ) * (1 / η) ^ (abnnrPolyExp + 2) := add_le_add hterm1 hterm2
    _ = outerConst * (n : ℝ) * (1 / η) ^ (abnnrPolyExp + 2) := by
        unfold outerConst
        ring

private theorem log_ten_le_three : Real.log 10 ≤ 3 := by
  rw [Real.log_le_iff_le_exp (by norm_num : (0 : ℝ) < 10)]
  have he : (5 / 2 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have h3 : (5 / 2 : ℝ) ^ 3 < (Real.exp 1) ^ 3 := by gcongr
  rw [← Real.exp_nat_mul] at h3
  norm_num at h3
  linarith

private theorem log_two_le_one : Real.log 2 ≤ 1 := by
  rw [Real.log_le_iff_le_exp (by norm_num : (0 : ℝ) < 2)]
  linarith [Real.exp_one_gt_d9]

private theorem half_le_log_two : (1 / 2 : ℝ) ≤ Real.log 2 := by
  linarith [Real.log_two_gt_d9]

private theorem log_to_exp_size_bound {M n : ℕ} (hM : 0 < M) (hn : 0 < n)
    {ε C : ℝ} (hε0 : 0 < ε) (hL_pos : 0 < Real.log (1 / ε))
    (hlog : Real.log ((M : ℝ) / (n : ℝ)) ≤
      2 * Real.log (1 / ε) + C * Real.sqrt (Real.log (1 / ε)) * Real.log (Real.log (1 / ε))) :
    (M : ℝ) ≤ (n : ℝ) /
      ε ^ (2 + C * Real.log (Real.log (1 / ε)) / Real.sqrt (Real.log (1 / ε))) := by
  set L := Real.log (1 / ε)
  set E := 2 + C * Real.log L / Real.sqrt L
  have hsq_pos : 0 < Real.sqrt L := Real.sqrt_pos.mpr hL_pos
  have hEL : E * L = 2 * L + C * Real.sqrt L * Real.log L := by
    have hmul : L / Real.sqrt L = Real.sqrt L := by
      rw [div_eq_iff hsq_pos.ne', Real.mul_self_sqrt hL_pos.le]
    calc E * L = 2 * L + C * Real.log L * (L / Real.sqrt L) := by
          simp only [E]; ring
      _ = 2 * L + C * Real.sqrt L * Real.log L := by rw [hmul]; ring
  have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  have hnpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hdiv_pos : (0 : ℝ) < (M : ℝ) / (n : ℝ) := div_pos hMpos hnpos
  have hexp : (M : ℝ) / (n : ℝ) ≤ Real.exp (E * L) := by
    calc (M : ℝ) / (n : ℝ) = Real.exp (Real.log ((M : ℝ) / (n : ℝ))) := (Real.exp_log hdiv_pos).symm
      _ ≤ Real.exp (E * L) := Real.exp_le_exp.mpr (hEL ▸ hlog)
  have hrpow : Real.exp (E * L) = 1 / ε ^ E := by
    have h1 : Real.exp (E * L) = (1 / ε) ^ E := by
      rw [Real.rpow_def_of_pos (div_pos one_pos hε0), mul_comm]
    rw [h1, one_div, Real.inv_rpow hε0.le, one_div]
  rw [hrpow] at hexp
  have hfinal := (div_le_iff₀ hnpos).mp hexp
  calc (M : ℝ) ≤ 1 / ε ^ E * (n : ℝ) := hfinal
    _ = (n : ℝ) / ε ^ E := by ring

private noncomputable def mainConstSmall : ℝ :=
  2 * (Real.log abnnrConst + 256 * (abnnrPolyExp : ℝ))

private noncomputable def mainConstAsymp : ℝ :=
  Real.log (outerConst * (2 : ℝ) ^ (abnnrPolyExp + 2)) +
    25 * ((abnnrPolyExp + 2 : ℕ) : ℝ) + 5280062

private noncomputable def mainConst : ℝ :=
  max mainConstSmall mainConstAsymp

private theorem mainConst_pos : 0 < mainConst := by
  have h1 : 0 < mainConstAsymp := by
    unfold mainConstAsymp
    have hlog : 0 ≤ Real.log (outerConst * (2 : ℝ) ^ (abnnrPolyExp + 2)) := by
      refine Real.log_nonneg ?_
      have h1 := outerConst_ge_32
      have h2 : (1 : ℝ) ≤ (2 : ℝ) ^ (abnnrPolyExp + 2) := one_le_pow₀ (by norm_num)
      nlinarith
    linarith [show (0 : ℝ) ≤ 25 * ((abnnrPolyExp + 2 : ℕ) : ℝ) by positivity]
  exact lt_of_lt_of_le h1 (le_max_right _ _)

private theorem theorem_1_small_L (n : ℕ) (hn : 0 < n) {ε : ℝ}
    (hε0 : 0 < ε) (hL_ge : 2 ≤ Real.log (1 / ε)) (hL_le : Real.log (1 / ε) ≤ 256) :
    ∃ (M : ℕ) (_ : NeZero M) (S : Fin M → Cslib.BitString n),
      Cslib.BitString.IsSmallBias ε
        ((Cslib.Probability.PMF.uniformOfFintype (Fin M)).map S) ∧
      (M : ℝ) ≤ (n : ℝ) /
        ε ^ (2 + mainConst * Real.log (Real.log (1 / ε)) / Real.sqrt (Real.log (1 / ε))) := by
  set L := Real.log (1 / ε)
  have hε1 : ε ≤ 1 := by
    have h1 : (1 : ℝ) ≤ 1 / ε := by
      have hexp := Real.exp_le_exp.mpr (show (0 : ℝ) ≤ L by linarith)
      rw [Real.exp_zero, Real.exp_log (div_pos one_pos hε0)] at hexp
      exact hexp
    exact (one_le_div hε0).mp h1
  obtain ⟨M, hM_nz, S, hbias, hM_le⟩ := abnnrOuterExists n hn hε0 hε1
  have hM_pos : 0 < M := NeZero.pos M
  refine ⟨M, hM_nz, S, hbias, log_to_exp_size_bound hM_pos hn hε0 (by linarith) ?_⟩
  have hnpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hdiv_le : (M : ℝ) / (n : ℝ) ≤ abnnrConst * (1 / ε) ^ abnnrPolyExp := by
    rw [div_le_iff₀ hnpos]
    calc (M : ℝ) ≤ (n : ℝ) * abnnrConst * (1 / ε) ^ abnnrPolyExp := by
          simpa [abnnrConst, mul_assoc] using hM_le
      _ = abnnrConst * (1 / ε) ^ abnnrPolyExp * (n : ℝ) := by ring
  have hKpos : 0 < abnnrConst := by linarith [abnnrConst_ge_two]
  have hlog_div : Real.log ((M : ℝ) / (n : ℝ)) ≤ Real.log abnnrConst + (abnnrPolyExp : ℝ) * L := by
    calc Real.log ((M : ℝ) / (n : ℝ))
        ≤ Real.log (abnnrConst * (1 / ε) ^ abnnrPolyExp) :=
          Real.log_le_log (div_pos (Nat.cast_pos.mpr hM_pos) hnpos) hdiv_le
      _ = Real.log abnnrConst + Real.log ((1 / ε) ^ abnnrPolyExp) :=
          Real.log_mul hKpos.ne' (pow_ne_zero _ (div_pos one_pos hε0).ne')
      _ = Real.log abnnrConst + (abnnrPolyExp : ℝ) * L := by
          rw [Real.log_pow]
  have hsqrt_ge1 : (1 : ℝ) ≤ Real.sqrt L := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt (by linarith)
  have hlogL_ge : (1 / 2 : ℝ) ≤ Real.log L :=
    half_le_log_two.trans (Real.log_le_log (by norm_num) hL_ge)
  have hprod_ge : (1 / 2 : ℝ) ≤ Real.sqrt L * Real.log L := by nlinarith
  have hsmall_nn : 0 ≤ mainConstSmall := by
    unfold mainConstSmall
    have h1 : 0 ≤ Real.log abnnrConst := Real.log_nonneg (by linarith [abnnrConst_ge_two])
    linarith [show (0 : ℝ) ≤ 256 * (abnnrPolyExp : ℝ) by positivity]
  have hC_ge : mainConstSmall ≤ mainConst := le_max_left _ _
  have hbound1 : Real.log abnnrConst + (abnnrPolyExp : ℝ) * L ≤ mainConstSmall * (1 / 2 : ℝ) := by
    unfold mainConstSmall
    nlinarith [show (0 : ℝ) ≤ (abnnrPolyExp : ℝ) by exact Nat.cast_nonneg _]
  have hbound2 : mainConstSmall * (1 / 2 : ℝ) ≤ mainConst * (Real.sqrt L * Real.log L) :=
    mul_le_mul hC_ge hprod_ge (by norm_num) (le_trans hsmall_nn hC_ge)
  nlinarith

private theorem large_L_r_bound (m : ℕ) [NeZero m] {L ω : ℝ}
    (hsqrt_gt16 : (16 : ℝ) < Real.sqrt L) (hω_pos : 0 < ω)
    (hlog_inv_ω_pos : 0 < Real.log (1 / ω)) (hlog_inv_ω_le : Real.log (1 / ω) ≤ 5 * Real.sqrt L) :
    ∃ r : ℕ, 0 < r ∧
      (outerExpander m r).spectralExpansion ≤ ω ^ 5 / 2 ∧
      (r : ℝ) ≤ 220000 * Real.sqrt L := by
  set r : ℕ := Nat.ceil (8192 * Real.log (2 / ω ^ 5)) + 1
  have hr_pos : 0 < r := Nat.succ_pos _
  have hlog_2ω5 : Real.log (2 / ω ^ 5) = Real.log 2 + 5 * Real.log (1 / ω) := by
    have h1 : 2 / ω ^ 5 = 2 * (1 / ω) ^ 5 := by ring
    rw [h1, Real.log_mul (by norm_num) (by positivity), Real.log_pow]
    norm_num
  have hlog_2ω5_nn : 0 ≤ Real.log (2 / ω ^ 5) := by
    rw [hlog_2ω5]
    linarith [half_le_log_two]
  refine ⟨r, hr_pos, ?_, ?_⟩
  · have h1 := spectralExpansion_outerExpander_le m r
    have h2 : (1 - 1 / 8192 : ℝ) ^ r ≤ Real.exp (-(r : ℝ) / 8192) := by
      have hbase : (1 - 1 / 8192 : ℝ) ≤ Real.exp (-1 / 8192) := by
        linarith [Real.add_one_le_exp (-1 / 8192 : ℝ)]
      calc (1 - 1 / 8192 : ℝ) ^ r
          ≤ (Real.exp (-1 / 8192)) ^ r := pow_le_pow_left₀ (by norm_num) hbase r
        _ = Real.exp ((r : ℝ) * (-1 / 8192)) := (Real.exp_nat_mul _ r).symm
        _ = Real.exp (-(r : ℝ) / 8192) := by ring_nf
    have h3 : Real.exp (-(r : ℝ) / 8192) ≤ ω ^ 5 / 2 := by
      have hr_ge : 8192 * Real.log (2 / ω ^ 5) ≤ (r : ℝ) := by
        have hceil : 8192 * Real.log (2 / ω ^ 5) ≤
            (Nat.ceil (8192 * Real.log (2 / ω ^ 5)) : ℝ) := Nat.le_ceil _
        have hcast : (r : ℝ) = (Nat.ceil (8192 * Real.log (2 / ω ^ 5)) : ℝ) + 1 := by
          simp [r]
        linarith
      have hexp_le : -(r : ℝ) / 8192 ≤ Real.log (ω ^ 5 / 2) := by
        have hinv : Real.log (ω ^ 5 / 2) = -Real.log (2 / ω ^ 5) := by
          rw [← Real.log_inv]
          congr 1
          field_simp [hω_pos.ne']
        rw [hinv]
        linarith
      calc Real.exp (-(r : ℝ) / 8192)
          ≤ Real.exp (Real.log (ω ^ 5 / 2)) := Real.exp_le_exp.mpr hexp_le
        _ = ω ^ 5 / 2 := Real.exp_log (by positivity)
    exact (h1.trans h2).trans h3
  · have hceil_lt : (Nat.ceil (8192 * Real.log (2 / ω ^ 5)) : ℝ) <
        8192 * Real.log (2 / ω ^ 5) + 1 :=
      Nat.ceil_lt_add_one (by positivity)
    have hcast : (r : ℝ) = (Nat.ceil (8192 * Real.log (2 / ω ^ 5)) : ℝ) + 1 := by
      simp [r]
    have hlog_le : Real.log (2 / ω ^ 5) ≤ 26 * Real.sqrt L := by
      rw [hlog_2ω5]
      linarith [log_two_le_one]
    linarith

private theorem large_L_b_bound {s r : ℕ} (hs : 1 ≤ s) (hr : 0 < r) {ω : ℝ}
    (hω_pos : 0 < ω) (hω_le_half : ω ≤ 1 / 2) :
    ∃ b : ℕ, b ≠ 0 ∧
      ((s * (4 * r) - 1 : ℕ) : ℝ) / (2 : ℝ) ^ b ≤ ω ∧
      (2 : ℝ) ^ b ≤ 16 * (s : ℝ) * (r : ℝ) / ω := by
  set A_b : ℝ := ((s * (4 * r) : ℕ) : ℝ) / ω
  have hAb_ge1 : (1 : ℝ) ≤ A_b := by
    have hsr : (1 : ℝ) ≤ ((s * (4 * r) : ℕ) : ℝ) := by
      have : 1 ≤ s * (4 * r) := Nat.mul_pos hs (by omega)
      exact_mod_cast this
    dsimp only [A_b]
    rw [le_div_iff₀ hω_pos]
    linarith
  set N_b : ℕ := Nat.ceil A_b
  have hNb_pos : 0 < N_b := Nat.ceil_pos.mpr (by linarith)
  set b : ℕ := Nat.log 2 N_b + 1
  refine ⟨b, Nat.succ_ne_zero _, ?_, ?_⟩
  · have hAb_le_2b : A_b ≤ (2 : ℝ) ^ b := by
      have hlt : N_b < 2 ^ b := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) N_b
      have hR : (N_b : ℝ) ≤ (2 : ℝ) ^ b := by exact_mod_cast hlt.le
      exact (Nat.le_ceil A_b).trans hR
    have hnum : ((s * (4 * r) - 1 : ℕ) : ℝ) ≤ ((s * (4 * r) : ℕ) : ℝ) := by
      exact_mod_cast Nat.sub_le (s * (4 * r)) 1
    calc ((s * (4 * r) - 1 : ℕ) : ℝ) / (2 : ℝ) ^ b
        ≤ ((s * (4 * r) : ℕ) : ℝ) / (2 : ℝ) ^ b := by gcongr
      _ ≤ ω := by
          rw [div_le_iff₀ (by positivity)]
          have h := (div_le_iff₀ hω_pos).mp hAb_le_2b
          linarith
  · have hlog_le : 2 ^ (Nat.log 2 N_b) ≤ N_b := Nat.pow_log_le_self 2 hNb_pos.ne'
    have h2b_nat : 2 ^ b ≤ 2 * N_b := by
      dsimp only [b]
      rw [pow_succ, mul_comm]
      exact Nat.mul_le_mul_left 2 hlog_le
    have h2b_R : (2 : ℝ) ^ b ≤ 2 * (N_b : ℝ) := by exact_mod_cast h2b_nat
    have hNb_lt : (N_b : ℝ) < A_b + 1 := Nat.ceil_lt_add_one (by linarith)
    have h4Ab : 4 * A_b = 16 * (s : ℝ) * (r : ℝ) / ω := by
      dsimp only [A_b]
      push_cast
      ring
    linarith

private theorem large_L_partA_bound {m n : ℕ} (_hm : 0 < m) (hn : 0 < n) {L ω : ℝ}
    (hsqrt_gt16 : (16 : ℝ) < Real.sqrt L) (hlogL_gt1 : (1 : ℝ) < Real.log L)
    (hω_pos : 0 < ω) (hlog_inv_ω_le : Real.log (1 / ω) ≤ 5 * Real.sqrt L)
    (hm_sq_le : (m : ℝ) ^ 2 ≤ outerConst * (n : ℝ) * (1 / (ω ^ 5 / 2)) ^ (abnnrPolyExp + 2)) :
    Real.log ((m : ℝ) ^ 2 / (n : ℝ)) ≤
      (Real.log (outerConst * (2 : ℝ) ^ (abnnrPolyExp + 2)) +
        25 * ((abnnrPolyExp + 2 : ℕ) : ℝ)) * Real.sqrt L * Real.log L := by
  have hnpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hm_div : (m : ℝ) ^ 2 / (n : ℝ) ≤
      (outerConst * (2 : ℝ) ^ (abnnrPolyExp + 2)) *
        (1 / ω) ^ (5 * (abnnrPolyExp + 2)) := by
    rw [div_le_iff₀ hnpos]
    have h1η : (1 / (ω ^ 5 / 2)) ^ (abnnrPolyExp + 2) =
        (2 : ℝ) ^ (abnnrPolyExp + 2) * (1 / ω) ^ (5 * (abnnrPolyExp + 2)) := by
      have h1 : 1 / (ω ^ 5 / 2) = 2 * (1 / ω) ^ 5 := by ring
      rw [h1, mul_pow, ← pow_mul]
    calc (m : ℝ) ^ 2 ≤ outerConst * (n : ℝ) * (1 / (ω ^ 5 / 2)) ^ (abnnrPolyExp + 2) := hm_sq_le
      _ = (outerConst * (2 : ℝ) ^ (abnnrPolyExp + 2)) *
            (1 / ω) ^ (5 * (abnnrPolyExp + 2)) * (n : ℝ) := by rw [h1η]; ring
  have hC_ge1 : (1 : ℝ) ≤ outerConst * (2 : ℝ) ^ (abnnrPolyExp + 2) := by
    have h1 := outerConst_ge_32
    have h2 : (1 : ℝ) ≤ (2 : ℝ) ^ (abnnrPolyExp + 2) := one_le_pow₀ (by norm_num)
    exact (by norm_num : (1 : ℝ) ≤ 32 * 1).trans (mul_le_mul h1 h2 zero_le_one (by linarith))
  have hCpos : 0 < outerConst * (2 : ℝ) ^ (abnnrPolyExp + 2) := by linarith
  have hlogA : Real.log ((m : ℝ) ^ 2 / (n : ℝ)) ≤
      Real.log (outerConst * (2 : ℝ) ^ (abnnrPolyExp + 2)) +
        ((5 * (abnnrPolyExp + 2) : ℕ) : ℝ) * Real.log (1 / ω) := by
    calc Real.log ((m : ℝ) ^ 2 / (n : ℝ))
        ≤ Real.log ((outerConst * (2 : ℝ) ^ (abnnrPolyExp + 2)) *
            (1 / ω) ^ (5 * (abnnrPolyExp + 2))) :=
          Real.log_le_log (div_pos (sq_pos_of_pos (Nat.cast_pos.mpr _hm)) hnpos) hm_div
      _ = Real.log (outerConst * (2 : ℝ) ^ (abnnrPolyExp + 2)) +
            Real.log ((1 / ω) ^ (5 * (abnnrPolyExp + 2))) :=
          Real.log_mul hCpos.ne' (by positivity)
      _ = Real.log (outerConst * (2 : ℝ) ^ (abnnrPolyExp + 2)) +
            ((5 * (abnnrPolyExp + 2) : ℕ) : ℝ) * Real.log (1 / ω) := by
          rw [Real.log_pow]
  have hlogC_nn : 0 ≤ Real.log (outerConst * (2 : ℝ) ^ (abnnrPolyExp + 2)) :=
    Real.log_nonneg hC_ge1
  have hprod_ge1 : (1 : ℝ) ≤ Real.sqrt L * Real.log L := by
    have h1 : (1 : ℝ) ≤ Real.sqrt L := by linarith
    exact (by norm_num : (1 : ℝ) ≤
      1 * 1).trans (mul_le_mul h1 hlogL_gt1.le zero_le_one (by linarith))
  have hterm1 : Real.log (outerConst * (2 : ℝ) ^ (abnnrPolyExp + 2)) ≤
      Real.log (outerConst * (2 : ℝ) ^ (abnnrPolyExp + 2)) * (Real.sqrt L * Real.log L) :=
    le_mul_of_one_le_right hlogC_nn hprod_ge1
  have hterm2 : ((5 * (abnnrPolyExp + 2) : ℕ) : ℝ) * Real.log (1 / ω) ≤
      25 * ((abnnrPolyExp + 2 : ℕ) : ℝ) * Real.sqrt L * Real.log L := by
    have hcast : ((5 * (abnnrPolyExp + 2) : ℕ) : ℝ) = 5 * ((abnnrPolyExp + 2 : ℕ) : ℝ) := by
      push_cast; ring
    rw [hcast]
    have h1 : 5 * ((abnnrPolyExp + 2 : ℕ) : ℝ) * Real.log (1 / ω) ≤
        5 * ((abnnrPolyExp + 2 : ℕ) : ℝ) * (5 * Real.sqrt L) :=
      mul_le_mul_of_nonneg_left hlog_inv_ω_le (by positivity)
    have h2 : 25 * ((abnnrPolyExp + 2 : ℕ) : ℝ) * Real.sqrt L ≤
        25 * ((abnnrPolyExp + 2 : ℕ) : ℝ) * Real.sqrt L * Real.log L :=
      le_mul_of_one_le_right (by positivity) hlogL_gt1.le
    linarith
  linarith

private theorem large_L_partC_bound {s r b ℓ : ℕ} (hs1 : 1 ≤ s) (hr1 : 1 ≤ r)
    {L ω : ℝ} (hL_gt : 256 < L) (hsqrt_gt16 : (16 : ℝ) < Real.sqrt L)
    (hlogL_gt1 : (1 : ℝ) < Real.log L)
    (hℓ_ge : Real.sqrt L ≤ (ℓ : ℝ)) (hℓ_le : (ℓ : ℝ) ≤ 3 * Real.sqrt L)
    (hs_le : (s : ℝ) ≤ 6 * Real.log L) (hr_le : (r : ℝ) ≤ 220000 * Real.sqrt L)
    (hω_pos : 0 < ω) (h2b_le : (2 : ℝ) ^ b ≤ 16 * (s : ℝ) * (r : ℝ) / ω)
    (hlog_inv_ω : Real.log (1 / ω) = Real.log 2 + (Real.log 10 + L) / ((ℓ : ℝ) - 2)) :
    2 * (ℓ : ℝ) * Real.log ((2 : ℝ) ^ b) ≤ 2 * L + 62 * Real.sqrt L * Real.log L := by
  have hL_pos : 0 < L := by linarith
  have hℓ2_pos : (0 : ℝ) < (ℓ : ℝ) - 2 := by linarith
  have hlog2b : Real.log ((2 : ℝ) ^ b) ≤
      Real.log (16 * (s : ℝ) * (r : ℝ)) + Real.log (1 / ω) := by
    have hprod_pos : 0 < 16 * (s : ℝ) * (r : ℝ) := by positivity
    have heq : 16 * (s : ℝ) * (r : ℝ) / ω = (16 * (s : ℝ) * (r : ℝ)) * (1 / ω) := by ring
    calc Real.log ((2 : ℝ) ^ b)
        ≤ Real.log (16 * (s : ℝ) * (r : ℝ) / ω) := Real.log_le_log (by positivity) h2b_le
      _ = Real.log ((16 * (s : ℝ) * (r : ℝ)) * (1 / ω)) := by rw [heq]
      _ = Real.log (16 * (s : ℝ) * (r : ℝ)) + Real.log (1 / ω) :=
          Real.log_mul hprod_pos.ne' (by positivity)
  have hlog_sr : Real.log (16 * (s : ℝ) * (r : ℝ)) ≤ 6 * Real.log L := by
    have hlogL_le_L : Real.log L ≤ L := (Real.log_le_sub_one_of_pos hL_pos).trans (by linarith)
    have hsqrtL_le_L : Real.sqrt L ≤ L := by
      have hsq : Real.sqrt L ^ 2 ≤ L ^ 2 := by rw [Real.sq_sqrt hL_pos.le]; nlinarith
      nlinarith
    have hprod_le : 16 * (s : ℝ) * (r : ℝ) ≤ L ^ 6 := by
      have hrL : (r : ℝ) ≤ 220000 * L := by linarith
      have h1 : 16 * (s : ℝ) * (r : ℝ) ≤ 16 * (6 * L) * (220000 * L) :=
        mul_le_mul (by linarith [show (s : ℝ) ≤ 6 * L by linarith]) hrL
          (by positivity) (by positivity)
      have h2 : (21120000 : ℝ) ≤ L ^ 4 := by
        have h256 : (256 : ℝ) ^ 4 ≤ L ^ 4 := pow_le_pow_left₀ (by norm_num) hL_gt.le 4
        norm_num at h256
        linarith
      have h3 : (21120000 : ℝ) * L ^ 2 ≤ L ^ 4 * L ^ 2 :=
        mul_le_mul_of_nonneg_right h2 (by positivity)
      linarith [show 16 * (6 * L) * (220000 * L) = 21120000 * L ^ 2 by ring,
        show L ^ 4 * L ^ 2 = L ^ 6 by ring]
    calc Real.log (16 * (s : ℝ) * (r : ℝ))
        ≤ Real.log (L ^ 6) := Real.log_le_log (by positivity) hprod_le
      _ = 6 * Real.log L := by rw [Real.log_pow]; norm_num
  have hC1 : 2 * (ℓ : ℝ) * Real.log (16 * (s : ℝ) * (r : ℝ)) ≤ 36 * Real.sqrt L * Real.log L := by
    have hsr_ge1 : (1 : ℝ) ≤ 16 * (s : ℝ) * (r : ℝ) := by
      have hs' : (1 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs1
      have hr' : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr1
      exact (by norm_num : (1 : ℝ) ≤ 16 * 1 * 1).trans
        (mul_le_mul (mul_le_mul_of_nonneg_left hs' (by norm_num)) hr' zero_le_one (by positivity))
    have h2 := mul_le_mul (show 2 * (ℓ : ℝ) ≤ 6 * Real.sqrt L by linarith)
      hlog_sr (Real.log_nonneg hsr_ge1) (by positivity)
    linarith
  have hC2 : 2 * (ℓ : ℝ) * Real.log (1 / ω) ≤ 2 * L + 26 * Real.sqrt L * Real.log L := by
    rw [hlog_inv_ω]
    have hsplit : 2 * (ℓ : ℝ) * (Real.log 2 + (Real.log 10 + L) / ((ℓ : ℝ) - 2)) =
        2 * L + 2 * (ℓ : ℝ) * Real.log 2 + (2 * (ℓ : ℝ) / ((ℓ : ℝ) - 2)) * Real.log 10 +
          (4 / ((ℓ : ℝ) - 2)) * L := by
      field_simp [hℓ2_pos.ne']
      ring
    rw [hsplit]
    have ht1 : 2 * (ℓ : ℝ) * Real.log 2 ≤ 6 * Real.sqrt L * Real.log L := by
      have h1 : 2 * (ℓ : ℝ) * Real.log 2 ≤ (6 * Real.sqrt L) * 1 :=
        mul_le_mul (by linarith) log_two_le_one (Real.log_nonneg (by norm_num)) (by positivity)
      have h2 : 6 * Real.sqrt L ≤ 6 * Real.sqrt L * Real.log L :=
        le_mul_of_one_le_right (by positivity) hlogL_gt1.le
      linarith
    have ht2 : (2 * (ℓ : ℝ) / ((ℓ : ℝ) - 2)) * Real.log 10 ≤ 12 * Real.sqrt L * Real.log L := by
      have hratio : 2 * (ℓ : ℝ) / ((ℓ : ℝ) - 2) ≤ 4 := by
        rw [div_le_iff₀ hℓ2_pos]
        linarith
      have hprod : (2 * (ℓ : ℝ) / ((ℓ : ℝ) - 2)) * Real.log 10 ≤ 4 * 3 :=
        mul_le_mul hratio log_ten_le_three (Real.log_nonneg (by norm_num)) (by norm_num)
      have h12 : (12 : ℝ) ≤ 12 * Real.sqrt L * Real.log L := by
        have h1 : (12 : ℝ) ≤ 12 * Real.sqrt L := by linarith
        exact h1.trans (le_mul_of_one_le_right (by positivity) hlogL_gt1.le)
      linarith
    have ht3 : (4 / ((ℓ : ℝ) - 2)) * L ≤ 8 * Real.sqrt L * Real.log L := by
      have hfrac : (4 / ((ℓ : ℝ) - 2)) * L ≤ 8 * Real.sqrt L := by
        rw [div_mul_eq_mul_div, div_le_iff₀ hℓ2_pos]
        have hsq : Real.sqrt L * Real.sqrt L = L := Real.mul_self_sqrt hL_pos.le
        nlinarith [show (1 / 2 : ℝ) * Real.sqrt L ≤ (ℓ : ℝ) - 2 by linarith]
      exact hfrac.trans (le_mul_of_one_le_right (by positivity) hlogL_gt1.le)
    linarith
  have hmul := mul_le_mul_of_nonneg_left hlog2b (by positivity : (0 : ℝ) ≤ 2 * (ℓ : ℝ))
  linarith

private theorem theorem_1_large_L (n : ℕ) (hn : 0 < n) {ε : ℝ}
    (hε0 : 0 < ε) (hL_gt : 256 < Real.log (1 / ε)) :
    ∃ (M : ℕ) (_ : NeZero M) (S : Fin M → Cslib.BitString n),
      Cslib.BitString.IsSmallBias ε
        ((Cslib.Probability.PMF.uniformOfFintype (Fin M)).map S) ∧
      (M : ℝ) ≤ (n : ℝ) /
        ε ^ (2 + mainConst * Real.log (Real.log (1 / ε)) / Real.sqrt (Real.log (1 / ε))) := by
  set L := Real.log (1 / ε)
  have hL_pos : 0 < L := by linarith
  have hsqrt_gt16 : (16 : ℝ) < Real.sqrt L := by
    rw [show (16 : ℝ) = Real.sqrt 256 by
      rw [show (256 : ℝ) = 16 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_lt_sqrt (by norm_num) hL_gt
  have hlogL_gt1 : (1 : ℝ) < Real.log L := by
    have he : Real.exp 1 < L := by linarith [Real.exp_one_lt_d9]
    have h := Real.log_lt_log (Real.exp_pos 1) he
    rwa [Real.log_exp] at h
  -- Step 1: Choose word parameter `k` so `ℓ := 3 * 2 ^ (k - 1) - 2 ∈ [√L, 3 √L]`.
  obtain ⟨k, hk3, hℓ_ge, hℓ_le⟩ := exists_word_width_between (X := Real.sqrt L) (by linarith)
  set s : ℕ := 2 * k - 1
  set ℓ : ℕ := 3 * 2 ^ (k - 1) - 2
  have hk1 : 1 ≤ k := by omega
  have hs5 : 5 ≤ s := by omega
  have hℓ_gt16 : (16 : ℝ) < (ℓ : ℝ) := lt_of_lt_of_le hsqrt_gt16 hℓ_ge
  have hℓ_ge16 : 16 ≤ ℓ := by exact_mod_cast hℓ_gt16.le
  have hℓ2_pos : (0 : ℝ) < (ℓ : ℝ) - 2 := by linarith
  have hs_le : (s : ℝ) ≤ 6 * Real.log L := by
    have hℓ_le_L : (ℓ : ℝ) ≤ L := by
      have hsq : (3 * Real.sqrt L) ^ 2 ≤ L ^ 2 := by
        rw [mul_pow, Real.sq_sqrt hL_pos.le]
        nlinarith
      exact hℓ_le.trans (by nlinarith)
    have h2pow_le_ℓ : (2 : ℝ) ^ (k - 1) ≤ (ℓ : ℝ) := by
      have hpow4 : 4 ≤ 2 ^ (k - 1) := by
        have : 2 ^ 2 ≤ 2 ^ (k - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
        simpa using this
      exact_mod_cast (by omega : 2 ^ (k - 1) ≤ ℓ)
    have hlog_pow : ((k : ℝ) - 1) * Real.log 2 ≤ Real.log L := by
      have hcast : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by rw [Nat.cast_sub hk1, Nat.cast_one]
      rw [← hcast]
      calc ((k - 1 : ℕ) : ℝ) * Real.log 2
          = Real.log ((2 : ℝ) ^ (k - 1)) := (Real.log_pow 2 (k - 1)).symm
        _ ≤ Real.log (ℓ : ℝ) := Real.log_le_log (by positivity) h2pow_le_ℓ
        _ ≤ Real.log L := Real.log_le_log (by linarith) hℓ_le_L
    have hk_le : (k : ℝ) ≤ 3 * Real.log L := by
      have hk1_nn : (0 : ℝ) ≤ (k : ℝ) - 1 := by
        have : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
        linarith
      nlinarith [half_le_log_two]
    have hs_cast : (s : ℝ) ≤ 2 * (k : ℝ) := by exact_mod_cast (by omega : s ≤ 2 * k)
    linarith
  -- Step 2: Set target inner spectral expansion `ω_target = (1/2) * (ε/10)^(1/(ℓ-2))`.
  set ω_target : ℝ := (1 / 2 : ℝ) * (ε / 10) ^ (1 / ((ℓ : ℝ) - 2))
  have hε_lt1 : ε < 1 := by
    have hexp := Real.exp_lt_exp.mpr hL_pos
    rw [Real.exp_zero, Real.exp_log (div_pos one_pos hε0)] at hexp
    exact (one_lt_div hε0).mp hexp
  have hω_pos : 0 < ω_target := by positivity
  have hω_le_half : ω_target ≤ 1 / 2 := by
    have hrpow : (ε / 10) ^ (1 / ((ℓ : ℝ) - 2)) ≤ 1 :=
      Real.rpow_le_one (by positivity) (by linarith) (by positivity)
    dsimp only [ω_target]
    linarith
  have hω_pow_eq : 10 * (2 * ω_target) ^ (ℓ - 2) = ε := by
    have h2ω : 2 * ω_target = (ε / 10) ^ (1 / ((ℓ : ℝ) - 2)) := by dsimp only [ω_target]; ring
    rw [h2ω, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    have hcast : ((ℓ - 2 : ℕ) : ℝ) = (ℓ : ℝ) - 2 := by
      rw [Nat.cast_sub (by omega : 2 ≤ ℓ)]; norm_num
    rw [hcast, one_div_mul_cancel hℓ2_pos.ne', Real.rpow_one]
    ring
  have hlog_inv_ω : Real.log (1 / ω_target) = Real.log 2 + (Real.log 10 + L) / ((ℓ : ℝ) - 2) := by
    have h1 : 1 / ω_target = 2 * (10 / ε) ^ (1 / ((ℓ : ℝ) - 2)) := by
      have hinv : (ε / 10)⁻¹ = 10 / ε := by field_simp [hε0.ne']
      calc 1 / ω_target = 2 * ((ε / 10) ^ (1 / ((ℓ : ℝ) - 2)))⁻¹ := by
            dsimp only [ω_target]; field_simp [hω_pos.ne']
        _ = 2 * ((ε / 10)⁻¹) ^ (1 / ((ℓ : ℝ) - 2)) := by rw [Real.inv_rpow (by positivity)]
        _ = 2 * (10 / ε) ^ (1 / ((ℓ : ℝ) - 2)) := by rw [hinv]
    rw [h1, Real.log_mul (by norm_num) (Real.rpow_pos_of_pos (by positivity) _).ne',
      Real.log_rpow (by positivity),
      show 10 / ε = 10 * (1 / ε) by ring,
      Real.log_mul (by norm_num) (div_pos one_pos hε0).ne']
    ring
  have hlog_inv_ω_pos : 0 < Real.log (1 / ω_target) := by
    refine Real.log_pos ?_
    rw [lt_div_iff₀ hω_pos]
    linarith
  have hlog_inv_ω_le : Real.log (1 / ω_target) ≤ 5 * Real.sqrt L := by
    rw [hlog_inv_ω]
    have hnum : Real.log 10 + L ≤ 2 * L := by linarith [log_ten_le_three]
    have hfrac : (Real.log 10 + L) / ((ℓ : ℝ) - 2) ≤ 4 * Real.sqrt L := by
      rw [div_le_iff₀ hℓ2_pos]
      have hsq : Real.sqrt L * Real.sqrt L = L := Real.mul_self_sqrt hL_pos.le
      nlinarith [show (1 / 2 : ℝ) * Real.sqrt L ≤ (ℓ : ℝ) - 2 by linarith]
    linarith [log_two_le_one]
  -- Step 3: Outer small-bias space, outer expander power `r`, and inner Cayley expander `b`.
  set η : ℝ := ω_target ^ 5 / 2
  have hη0 : 0 < η := by positivity
  have hη1 : η ≤ 1 := by
    have hpow : ω_target ^ 5 ≤ (1 / 2 : ℝ) ^ 5 := pow_le_pow_left₀ hω_pos.le hω_le_half 5
    dsimp only [η]
    linarith [show (1 / 2 : ℝ) ^ 5 = 1 / 32 by norm_num]
  obtain ⟨m, hm_nz, outer, hm_sq_le, houter_bias⟩ := exists_outer_poly n hn hη0 hη1
  obtain ⟨r, hr_pos, hG_exp_le, hr_le⟩ :=
    large_L_r_bound m hsqrt_gt16 hω_pos hlog_inv_ω_pos hlog_inv_ω_le
  obtain ⟨b, hb_ne, hHb_le, h2b_le⟩ :=
    large_L_b_bound (by omega : 1 ≤ s) hr_pos hω_pos hω_le_half
  obtain ⟨gen, hneg, hH_exp_raw⟩ := exists_innerCayley_expander s r b hb_ne
  have hH_exp_le : (cayleyRotationMap gen id involutive_id hneg).spectralExpansion ≤ ω_target :=
    hH_exp_raw.trans hHb_le
  -- Step 4: Assemble the wide replacement product walk along the double-conflict-free word `w`.
  let w : List (Fin s) := doubleConflictFreeWord k hk1
  have hw_len : w.length = ℓ := length_doubleConflictFreeWord k hk1
  have hw_dcf : IsDoubleConflictFreeOnIntervals w := lemma_16_doubleConflictFreeWord k hk1
  have hwalk_bias :
      Cslib.BitString.IsSmallBias ε
        ((Cslib.Probability.PMF.uniformOfFintype _).map
          (wideWalkXor (outerExpander m r) gen outer w)) := by
    refine isSmallBias_wideWalkXor_of_norm_le (outerExpander m r) gen id involutive_id hneg
      outer w fun T hT ↦ ?_
    let π : ZMod m × ZMod m → ℝ := fun v ↦ Cslib.BitString.chi ℝ T (outer v)
    have hπ_abs : ∀ g, |π g| ≤ 1 := fun g ↦ by
      have hsq : π g ^ 2 = 1 := by rw [sq]; exact Cslib.BitString.chi_mul_self T (outer g)
      have h1 : |π g| ^ 2 = 1 := by rw [sq_abs, hsq]
      nlinarith [abs_nonneg (π g)]
    have hbias_π : biasOf π ≤ η := by
      rw [biasOf_eq]
      simpa [π, Cslib.BitString.bias_uniformOfFintype_map] using houter_bias T hT
    have hcond : 2 * (outerExpander m r).spectralExpansion + biasOf π ≤
        (32 / 20 : ℝ) * ω_target ^ 5 := by
      have hpow_nn : 0 ≤ ω_target ^ 5 := by positivity
      dsimp only [η] at hbias_π
      linarith
    have hnorm := theorem_19_norm_bound_of_le (outerExpander m r)
      (isLocallyInvertible_outerExpander m r) gen id involutive_id hneg π hπ_abs hH_exp_le hcond
      hw_dcf (by omega)
    rw [hw_len, hω_pow_eq] at hnorm
    exact hnorm
  -- Step 5: Reindex onto `Fin M` and combine the three `log (M / n)` bounds.
  obtain ⟨M, hM_nz, S, hM_card, hS_bias⟩ :=
    isSmallBias_reindex (wideWalkXor (outerExpander m r) gen outer w) hwalk_bias
  have hM_pos : 0 < M := NeZero.pos M
  refine ⟨M, hM_nz, S, hS_bias, log_to_exp_size_bound hM_pos hn hε0 hL_pos ?_⟩
  have hM_eq : (M : ℝ) =
      (m : ℝ) ^ 2 * ((2 : ℝ) ^ (4 * r)) ^ s * ((2 : ℝ) ^ (2 * b)) ^ ℓ := by
    rw [hM_card]
    have hcard :
        Fintype.card ((ZMod m × ZMod m) × (Fin s → Cslib.BitString (4 * r)) ×
          (Fin w.length → Cslib.BitString (2 * b))) =
          m ^ 2 * (2 ^ (4 * r)) ^ s * (2 ^ (2 * b)) ^ ℓ := by
      simp only [Fintype.card_prod, ZMod.card, Fintype.card_pi, Finset.prod_const,
        Finset.card_univ, Fintype.card_fin, Cslib.BitString, Fintype.card_bool, hw_len, sq,
        mul_assoc]
    rw [hcard]
    push_cast
    rfl
  have hmpos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (NeZero.pos m)
  have hlog_M_div_n :
      Real.log ((M : ℝ) / (n : ℝ)) =
        Real.log ((m : ℝ) ^ 2 / (n : ℝ)) +
          (s : ℝ) * (4 * (r : ℝ)) * Real.log 2 +
          2 * (ℓ : ℝ) * Real.log ((2 : ℝ) ^ b) := by
    have hdiv : (M : ℝ) / (n : ℝ) =
        ((m : ℝ) ^ 2 / (n : ℝ)) * ((2 : ℝ) ^ (4 * r)) ^ s * ((2 : ℝ) ^ (2 * b)) ^ ℓ := by
      rw [hM_eq]; ring
    rw [hdiv, Real.log_mul (by positivity) (by positivity),
      Real.log_mul (div_pos (sq_pos_of_pos hmpos) (Nat.cast_pos.mpr hn)).ne' (by positivity),
      Real.log_pow, Real.log_pow,
      Real.log_pow, show (2 : ℝ) ^ (2 * b) = ((2 : ℝ) ^ b) ^ 2 by rw [mul_comm, pow_mul],
      Real.log_pow]
    push_cast
    ring
  rw [hlog_M_div_n]
  have hpartA := large_L_partA_bound (NeZero.pos m) hn hsqrt_gt16 hlogL_gt1 hω_pos
    hlog_inv_ω_le hm_sq_le
  have hpartB : (s : ℝ) * (4 * (r : ℝ)) * Real.log 2 ≤ 5280000 * Real.sqrt L * Real.log L := by
    have hsr : (s : ℝ) * (4 * (r : ℝ)) ≤ (6 * Real.log L) * (4 * (220000 * Real.sqrt L)) :=
      mul_le_mul hs_le (by linarith) (by positivity) (by positivity)
    have h1 : (s : ℝ) * (4 * (r : ℝ)) * Real.log 2 ≤ (s : ℝ) * (4 * (r : ℝ)) * 1 :=
      mul_le_mul_of_nonneg_left log_two_le_one (by positivity)
    linarith
  have hpartC := large_L_partC_bound (by omega : 1 ≤ s) hr_pos hL_gt hsqrt_gt16 hlogL_gt1
    hℓ_ge hℓ_le hs_le hr_le hω_pos h2b_le hlog_inv_ω
  have htot :
      Real.log ((m : ℝ) ^ 2 / (n : ℝ)) + (s : ℝ) * (4 * (r : ℝ)) * Real.log 2 +
        2 * (ℓ : ℝ) * Real.log ((2 : ℝ) ^ b) ≤
        2 * L + mainConstAsymp * Real.sqrt L * Real.log L := by
    unfold mainConstAsymp
    linarith
  have hmono : mainConstAsymp * Real.sqrt L * Real.log L ≤
      mainConst * Real.sqrt L * Real.log L := by
    rw [mul_assoc, mul_assoc]
    exact mul_le_mul_of_nonneg_right (le_max_right mainConstSmall mainConstAsymp)
      (by positivity : 0 ≤ Real.sqrt L * Real.log L)
  linarith

end Helpers

/-- **Theorem 1** (Cohen and Cohen, LIPIcs CCC 2026): there exists an absolute constant `C > 0`
such that for all `n ≥ 1` and all `0 < ε ≤ exp (-2)`, there exists an explicit `ε`-biased sample
space `S` over `{0, 1}^n` of size
`M ≤ n / ε ^ (2 + C · log (log (1 / ε)) / √(log (1 / ε)))`. -/
theorem theorem_1 :
    ∃ C : ℝ, 0 < C ∧
      ∀ (n : ℕ), 0 < n → ∀ (ε : ℝ), 0 < ε → ε ≤ Real.exp (-2) →
        ∃ (M : ℕ) (_ : NeZero M) (S : Fin M → Cslib.BitString n),
          Cslib.BitString.IsSmallBias ε
            ((Cslib.Probability.PMF.uniformOfFintype (Fin M)).map S) ∧
          (M : ℝ) ≤ (n : ℝ) /
            ε ^ (2 + C * Real.log (Real.log (1 / ε)) / Real.sqrt (Real.log (1 / ε))) := by
  refine ⟨mainConst, mainConst_pos, fun n hn ε hε0 hε_le ↦ ?_⟩
  have hL_ge : 2 ≤ Real.log (1 / ε) := by
    have h1 : Real.exp 2 ≤ 1 / ε := by
      rw [le_div_iff₀ hε0]
      have hmul : Real.exp 2 * ε ≤ Real.exp 2 * Real.exp (-2) :=
        mul_le_mul_of_nonneg_left hε_le (Real.exp_pos 2).le
      rw [← Real.exp_add] at hmul
      simpa using hmul
    have h2 := Real.log_le_log (Real.exp_pos 2) h1
    rwa [Real.log_exp] at h2
  by_cases hL : Real.log (1 / ε) ≤ 256
  · exact theorem_1_small_L n hn hε0 hL_ge hL
  · push Not at hL
    exact theorem_1_large_L n hn hε0 hL

/-- Full-range corollary of **Theorem 1** covering all `0 < ε < 1`: there exist absolute constants
`K, C > 0` such that for every `n ≥ 1` and every `0 < ε < 1`, there is an explicit `ε`-biased
sample space over `{0, 1}^n` of size at most
`K · n / ε ^ (2 + C · log (max 2 (log (1 / ε))) / √(log (1 / ε)))`. -/
theorem theorem_1_all_eps :
    ∃ K C : ℝ, 0 < K ∧ 0 < C ∧
      ∀ (n : ℕ), 0 < n → ∀ (ε : ℝ), 0 < ε → ε < 1 →
        ∃ (M : ℕ) (_ : NeZero M) (S : Fin M → Cslib.BitString n),
          Cslib.BitString.IsSmallBias ε
            ((Cslib.Probability.PMF.uniformOfFintype (Fin M)).map S) ∧
          (M : ℝ) ≤ K * (n : ℝ) /
            ε ^ (2 + C * Real.log (max 2 (Real.log (1 / ε))) / Real.sqrt (Real.log (1 / ε))) := by
  obtain ⟨C, hC_pos, hthm1⟩ := theorem_1
  set e₂ : ℝ := Real.exp (-2)
  have he₂_pos : 0 < e₂ := Real.exp_pos (-2)
  have he₂_lt1 : e₂ < 1 := by
    dsimp only [e₂]
    rw [Real.exp_lt_one_iff]
    norm_num
  have hlog_e₂ : Real.log (1 / e₂) = 2 := by
    have h1 : 1 / e₂ = Real.exp 2 := by
      dsimp only [e₂]
      rw [one_div, Real.exp_neg, inv_inv]
    rw [h1, Real.log_exp]
  set E₀ : ℝ := 2 + C * Real.log 2 / Real.sqrt 2
  have hE₀_pos : 0 < E₀ :=
    add_pos zero_lt_two
      (div_pos (mul_pos hC_pos (Real.log_pos (by norm_num))) (Real.sqrt_pos.mpr (by norm_num)))
  set K : ℝ := 1 / e₂ ^ E₀
  have he₂_pow_pos : 0 < e₂ ^ E₀ := Real.rpow_pos_of_pos he₂_pos E₀
  have he₂_pow_le1 : e₂ ^ E₀ ≤ 1 := Real.rpow_le_one he₂_pos.le he₂_lt1.le hE₀_pos.le
  have hK_ge1 : (1 : ℝ) ≤ K := (one_le_div he₂_pow_pos).mpr he₂_pow_le1
  have hK_pos : 0 < K := by linarith
  refine ⟨K, C, hK_pos, hC_pos, fun n hn ε hε0 hε1 ↦ ?_⟩
  by_cases hε_le : ε ≤ e₂
  · obtain ⟨M, hM_nz, S, hbias, hM_le⟩ := hthm1 n hn ε hε0 hε_le
    refine ⟨M, hM_nz, S, hbias, ?_⟩
    have hL_ge2 : 2 ≤ Real.log (1 / ε) := by
      have h1 : Real.exp 2 ≤ 1 / ε := by
        rw [le_div_iff₀ hε0]
        have hmul : Real.exp 2 * ε ≤ Real.exp 2 * e₂ :=
          mul_le_mul_of_nonneg_left hε_le (Real.exp_pos 2).le
        dsimp only [e₂] at hmul
        rw [← Real.exp_add] at hmul
        simpa using hmul
      have h2 := Real.log_le_log (Real.exp_pos 2) h1
      rwa [Real.log_exp] at h2
    rw [max_eq_right hL_ge2]
    calc (M : ℝ) ≤ (n : ℝ) / ε ^ (2 + C * Real.log (Real.log (1 / ε)) /
          Real.sqrt (Real.log (1 / ε))) := hM_le
      _ = 1 * (n : ℝ) / ε ^ (2 + C * Real.log (Real.log (1 / ε)) /
          Real.sqrt (Real.log (1 / ε))) := by rw [one_mul]
      _ ≤ K * (n : ℝ) / ε ^ (2 + C * Real.log (Real.log (1 / ε)) /
          Real.sqrt (Real.log (1 / ε))) := by gcongr
  · push Not at hε_le
    obtain ⟨M, hM_nz, S, hbias, hM_le⟩ := hthm1 n hn e₂ he₂_pos le_rfl
    refine ⟨M, hM_nz, S, isSmallBias_mono hbias hε_le.le, ?_⟩
    rw [hlog_e₂] at hM_le
    have hM_Kn : (M : ℝ) ≤ K * (n : ℝ) := by
      calc (M : ℝ) ≤ (n : ℝ) / e₂ ^ E₀ := hM_le
        _ = K * (n : ℝ) := by dsimp only [K]; ring
    set E : ℝ := 2 + C * Real.log (max 2 (Real.log (1 / ε))) / Real.sqrt (Real.log (1 / ε))
    have hE_nn : 0 ≤ E := by
      have hmax_ge1 : (1 : ℝ) ≤ max 2 (Real.log (1 / ε)) := le_trans (by norm_num) (le_max_left _ _)
      have hlog_nn : 0 ≤ Real.log (max 2 (Real.log (1 / ε))) := Real.log_nonneg hmax_ge1
      have hsqrt_nn : 0 ≤ Real.sqrt (Real.log (1 / ε)) := Real.sqrt_nonneg _
      have hdiv_nn : 0 ≤ C * Real.log (max 2 (Real.log (1 / ε))) / Real.sqrt (Real.log (1 / ε)) :=
        div_nonneg (mul_nonneg hC_pos.le hlog_nn) hsqrt_nn
      dsimp only [E]
      linarith
    have hεE_pos : 0 < ε ^ E := Real.rpow_pos_of_pos hε0 E
    have hεE_le1 : ε ^ E ≤ 1 := Real.rpow_le_one hε0.le hε1.le hE_nn
    calc (M : ℝ) ≤ K * (n : ℝ) := hM_Kn
      _ ≤ K * (n : ℝ) / ε ^ E := by
          rw [le_div_iff₀ hεE_pos]
          nlinarith [show 0 ≤ K * (n : ℝ) by positivity]

end Papers.lipics_ccc_2026_21
