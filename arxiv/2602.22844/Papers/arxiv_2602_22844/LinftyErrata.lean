module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Ruzhansky, Sergo A. Episkoposian,
   Rafik Yeghoyan, "Compactness and Spectral Properties of Multiplier Operators in the Walsh
   System", arXiv:2602.22844, https://arxiv.org/abs/2602.22844. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2602_22844.BentPolynomials

/-!
# Refutation of `ℓ^∞` Walsh Multiplier Boundedness on `L^p[0, 1]` (`p ≠ 2`)

This module constructs a single unimodular block-bent symbol `bentBddSymbol ∈ ℓ^∞` and proves that
it does not induce a bounded Walsh multiplier on `L^p[0, 1]` for any `p ∈ [1, ∞]` with `p ≠ 2`,
refuting Lemma 2.6 (`\label{lem:linftyMultiplier}`) of `arXiv:2602.22844`.

## Main declarations

* `Papers.«arxiv-2602.22844».bentBddSymbol`,
  `Papers.«arxiv-2602.22844».memℓp_bentBddSymbol_top`: bounded symbol supported on the dyadic
  blocks `[2^{2k+1}, 2^{2k+1} + 2^{2k})` with values `bentSign k m ∈ {-1, 1}`.
* `Papers.«arxiv-2602.22844».not_exists_walshMultiplier_bentBddSymbol_top`,
  `Papers.«arxiv-2602.22844».not_exists_walshMultiplier_bentBddSymbol`,
  `Papers.«arxiv-2602.22844».not_lem_linftyMultiplier`: refutations of
  `\label{lem:linftyMultiplier}` for every `p ∈ [1, ∞] \ {2}`.

## Source correspondence

Addresses Lemma 2.6 (`\label{lem:linftyMultiplier}`) in Section 2.4 (`\label{subsec:linfty}`) of
`Compactness_Walsh_System.tex` (`arXiv:2602.22844`), formalizing counterexamples on
`Lp ℂ p unitIntervalVolume` to the literal statement of `\label{lem:linftyMultiplier}`; see
`README.md#formalization-notes`.
-/

public section

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_2602_22844

section DisproofLinftyMultiplier

/-- Bounded Walsh multiplier symbol taking values `bentSign k m ∈ {-1, 1}` on each dyadic block
`[2^{2k+1}, 2^{2k+1} + 2^{2k})` and `0` elsewhere. -/
def bentBddSymbol (n : ℕ) : ℂ :=
  let d := Nat.log 2 n
  if d % 2 = 1 ∧ n - 2 ^ d < 2 ^ (d - 1) then
    (bentSign ((d - 1) / 2) (n - 2 ^ d) : ℂ)
  else 0

/-- Unfolding lemma for `bentBddSymbol`. -/
theorem bentBddSymbol_def (n : ℕ) :
    bentBddSymbol n =
      let d := Nat.log 2 n
      if d % 2 = 1 ∧ n - 2 ^ d < 2 ^ (d - 1) then
        (bentSign ((d - 1) / 2) (n - 2 ^ d) : ℂ)
      else 0 := by
  rw [bentBddSymbol]

@[simp]
theorem bentBddSymbol_block {k m : ℕ} (hm : m < 2 ^ (2 * k)) :
    bentBddSymbol (2 ^ (2 * k + 1) + m) = (bentSign k m : ℂ) := by
  rw [bentBddSymbol_def]; dsimp only
  rw [log_two_bentBlock hm]
  have hmod : (2 * k + 1) % 2 = 1 := by omega
  have hsub : 2 ^ (2 * k + 1) + m - 2 ^ (2 * k + 1) = m := Nat.add_sub_cancel_left _ _
  simp [hmod, hsub, hm]

/-- `bentBddSymbol` is uniformly bounded by `1` in modulus (`‖bentBddSymbol n‖ ≤ 1`). -/
theorem norm_bentBddSymbol_le_one (n : ℕ) : ‖bentBddSymbol n‖ ≤ 1 := by
  rw [bentBddSymbol_def]; dsimp only; split_ifs <;> simp

theorem memℓp_bentBddSymbol_top : Memℓp bentBddSymbol ∞ := by
  rw [memℓp_infty_iff]
  exact ⟨1, by rintro _ ⟨n, rfl⟩; exact norm_bentBddSymbol_le_one n⟩

/-- Flat dyadic block Walsh polynomial `∑_{m < 2^{2k}} W_{2^{2k+1} + m}` in `L^p[0, 1]`. -/
noncomputable def flatBlockPoly (p : ℝ≥0∞) (k : ℕ) : Lp ℂ p unitIntervalVolume :=
  ∑ m ∈ Finset.range (2 ^ (2 * k)), walshLp p (2 ^ (2 * k + 1) + m)

theorem flatBlockPoly_def (p : ℝ≥0∞) (k : ℕ) :
    flatBlockPoly p k = ∑ m ∈ Finset.range (2 ^ (2 * k)), walshLp p (2 ^ (2 * k + 1) + m) := by
  rw [flatBlockPoly]

theorem ae_flatBlockPoly (p : ℝ≥0∞) (k : ℕ) :
    (⇑(flatBlockPoly p k) : ℝ → ℂ) =ᵐ[unitIntervalVolume] fun x ↦
      ((rademacherFun (2 * k + 2) x *
        (dyadicIco (2 * k) 0).indicator (fun _ ↦ (2 : ℝ) ^ (2 * k)) x : ℝ) : ℂ) := by
  let S := Finset.range (2 ^ (2 * k))
  have hIoo : ∀ᵐ x ∂unitIntervalVolume, x ∈ Set.Ioo (0 : ℝ) 1 := by
    rw [unitIntervalVolume_def]; exact ae_restrict_mem measurableSet_Ioo
  have h1 := coeFn_finsetSum_smul_walshLp p S (fun _ ↦ (1 : ℂ)) (fun m ↦ 2 ^ (2 * k + 1) + m)
  filter_upwards [hIoo, h1] with x hxIoo hx1
  have hflat : flatBlockPoly p k = ∑ m ∈ S, (1 : ℂ) • walshLp p (2 ^ (2 * k + 1) + m) := by
    rw [flatBlockPoly_def]; simp [S]
  rw [hflat, hx1]
  have hsum : ∑ m ∈ S, (1 : ℂ) * walshC (2 ^ (2 * k + 1) + m) x =
      ((rademacherFun (2 * k + 2) x *
        ∑ m ∈ S, walshSign (2 * k) 0 m * walshFun m x : ℝ) : ℂ) := by
    push_cast; rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    have hm' : m < 2 ^ (2 * k + 1) :=
      lt_trans (Finset.mem_range.mp hm) (Nat.pow_lt_pow_right (by omega) (by omega))
    have hws : walshSign (2 * k) 0 m = 1 := by
      rw [walshSign_def]; exact Finset.prod_eq_one fun _ _ ↦ by simp
    have hidx : 2 * k + 1 + 1 = 2 * k + 2 := by omega
    rw [one_mul, walshC_def, walshFun_two_pow_add hm' x, hidx, hws]
    push_cast; ring
  rw [hsum, sum_walshSign_mul_walshFun (Nat.two_pow_pos (2 * k)) (Ioo_subset_Ico_self hxIoo)]

theorem unitIntervalVolume_dyadicIco_zero (m : ℕ) :
    unitIntervalVolume (dyadicIco m 0) = ENNReal.ofReal (1 / (2 : ℝ) ^ m) := by
  rw [unitIntervalVolume_eq_restrict_Ico, dyadicIco_def,
    Measure.restrict_apply measurableSet_Ico]
  have hle : (1 : ℝ) / 2 ^ m ≤ 1 := div_le_one_of_le₀
    (by simpa using (one_le_pow₀ (one_le_two : (1 : ℝ) ≤ 2) : (1 : ℝ) ≤ 2 ^ m)) (by positivity)
  have hinter : Set.Ico ((0 : ℕ) / (2 : ℝ) ^ m) (((0 : ℕ) + 1 : ℝ) / 2 ^ m) ∩ Set.Ico 0 1 =
      Set.Ico 0 (1 / (2 : ℝ) ^ m) := by
    ext x
    simp only [Nat.cast_zero, zero_div, zero_add, Set.mem_inter_iff, Set.mem_Ico]
    exact ⟨fun ⟨⟨h0, h1⟩, _⟩ ↦ ⟨h0, h1⟩, fun ⟨h0, h1⟩ ↦ ⟨⟨h0, h1⟩, h0, h1.trans_le hle⟩⟩
  rw [hinter, Real.volume_Ico, sub_zero]

theorem norm_flatBlockPoly_ofReal {p : ℝ} (hp : 1 ≤ p) (k : ℕ) :
    ‖flatBlockPoly (ENNReal.ofReal p) k‖ = ((2 : ℝ) ^ (2 * (1 - 1 / p))) ^ k := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  let q := ENNReal.ofReal p
  have hq0 : q ≠ 0 := (ENNReal.ofReal_pos.mpr hp0).ne'
  have hq_top : q ≠ ∞ := ENNReal.ofReal_ne_top
  have hq_real : q.toReal = p := ENNReal.toReal_ofReal hp0.le
  let E : Set ℝ := dyadicIco (2 * k) 0
  have hEm : MeasurableSet E := by dsimp only [E]; rw [dyadicIco_def]; exact measurableSet_Ico
  let F : ℝ → ℂ := fun x ↦
    ((rademacherFun (2 * k + 2) x * E.indicator (fun _ ↦ (2 : ℝ) ^ (2 * k)) x : ℝ) : ℂ)
  have hFm : AEStronglyMeasurable F unitIntervalVolume :=
    (Complex.continuous_ofReal.measurable.comp
      ((measurable_rademacherFun _).mul (measurable_const.indicator hEm))).aestronglyMeasurable
  rw [Lp.norm_def, eLpNorm_congr_ae (ae_flatBlockPoly q k),
    eLpNorm_eq_lintegral_rpow_eNorm_toReal hq0 hq_top hFm, hq_real, ← ENNReal.toReal_rpow]
  have hadd : ∫⁻ x, ‖F x‖ₑ ^ p ∂unitIntervalVolume =
      (∫⁻ x in E, ‖F x‖ₑ ^ p ∂unitIntervalVolume) +
      (∫⁻ x in Eᶜ, ‖F x‖ₑ ^ p ∂unitIntervalVolume) := by
    rw [← setLIntegral_univ, ← Set.union_compl_self E,
      lintegral_union hEm.compl disjoint_compl_right]
  have hl_E : ∫⁻ x in E, ‖F x‖ₑ ^ p ∂unitIntervalVolume =
      ENNReal.ofReal (((2 : ℝ) ^ (2 * k)) ^ p) * ENNReal.ofReal (1 / (2 : ℝ) ^ (2 * k)) := by
    have hfun : ∀ x ∈ E, ‖F x‖ₑ ^ p = ENNReal.ofReal (((2 : ℝ) ^ (2 * k)) ^ p) := fun x hx ↦ by
      dsimp only [F]
      rw [Set.indicator_of_mem hx, ← ofReal_norm, Complex.norm_real, Real.norm_eq_abs,
        abs_mul, abs_rademacherFun, one_mul, abs_of_nonneg (by positivity),
        ENNReal.ofReal_rpow_of_nonneg (by positivity) hp0.le]
    rw [setLIntegral_congr_fun hEm hfun, setLIntegral_const, unitIntervalVolume_dyadicIco_zero]
  have hl_Ec : ∫⁻ x in Eᶜ, ‖F x‖ₑ ^ p ∂unitIntervalVolume = 0 := by
    have hfun : ∀ x ∈ Eᶜ, ‖F x‖ₑ ^ p = 0 := fun x hx ↦ by
      dsimp only [F]
      rw [Set.indicator_of_notMem hx, mul_zero, Complex.ofReal_zero, eNorm_zero,
        ENNReal.zero_rpow_of_pos hp0]
    rw [setLIntegral_congr_fun hEm.compl hfun, lintegral_zero]
  rw [hadd, hl_E, hl_Ec, add_zero, ← ENNReal.ofReal_mul (by positivity),
    ENNReal.toReal_ofReal (by positivity)]
  rw [← Real.rpow_natCast 2 (2 * k), ← Real.rpow_mul zero_le_two, one_div,
    ← Real.rpow_neg zero_le_two, ← Real.rpow_add two_pos, ← Real.rpow_mul zero_le_two,
    ← Real.rpow_natCast _ k, ← Real.rpow_mul zero_le_two]
  congr 1; push_cast; field_simp [hp0.ne']; ring

private theorem norm_flatBlockPoly_top (k : ℕ) :
    ‖flatBlockPoly ∞ k‖ = (2 : ℝ) ^ (2 * k) := by
  let E : Set ℝ := dyadicIco (2 * k) 0
  have hEm : MeasurableSet E := by dsimp only [E]; rw [dyadicIco_def]; exact measurableSet_Ico
  let F : ℝ → ℂ := fun x ↦
    ((rademacherFun (2 * k + 2) x * E.indicator (fun _ ↦ (2 : ℝ) ^ (2 * k)) x : ℝ) : ℂ)
  have hFm : AEStronglyMeasurable F unitIntervalVolume :=
    (Complex.continuous_ofReal.measurable.comp
      ((measurable_rademacherFun _).mul (measurable_const.indicator hEm))).aestronglyMeasurable
  rw [Lp.norm_def, eLpNorm_congr_ae (ae_flatBlockPoly ∞ k), eLpNorm_exponent_top hFm]
  have hpt_le : ∀ x : ℝ, ‖F x‖ ≤ (2 : ℝ) ^ (2 * k) := fun x ↦ by
    dsimp only [F]
    rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_rademacherFun, one_mul]
    by_cases hx : x ∈ E
    · rw [Set.indicator_of_mem hx, abs_of_nonneg (by positivity)]
    · rw [Set.indicator_of_notMem hx, abs_zero]; positivity
  apply le_antisymm
  · refine ENNReal.toReal_le_of_le_ofReal (by positivity) ?_
    refine eLpNormEssSup_le_of_ae_eNorm_bound (Filter.Eventually.of_forall fun x ↦ ?_)
    rw [← ofReal_norm]; exact ENNReal.ofReal_le_ofReal (hpt_le x)
  · have hmE : unitIntervalVolume E ≠ 0 := by
      rw [unitIntervalVolume_dyadicIco_zero]
      exact (ENNReal.ofReal_pos.mpr (by positivity)).ne'
    have hle_ess : ENNReal.ofReal ((2 : ℝ) ^ (2 * k)) ≤ eLpNormEssSup F unitIntervalVolume := by
      by_contra! hlt
      have hae_lt : ∀ᵐ x ∂unitIntervalVolume, ‖F x‖ₑ < ENNReal.ofReal ((2 : ℝ) ^ (2 * k)) :=
        (ae_le_essSup (μ := unitIntervalVolume) (f := fun x ↦ ‖F x‖ₑ)).mono
          fun _ hx ↦ hx.trans_lt hlt
      have hsub : E ⊆ {x : ℝ | ¬ ‖F x‖ₑ < ENNReal.ofReal ((2 : ℝ) ^ (2 * k))} := by
        intro x hx
        rw [Set.mem_ofPred_eq, ← ofReal_norm]
        dsimp only [F]
        rw [Set.indicator_of_mem hx, Complex.norm_real, Real.norm_eq_abs, abs_mul,
          abs_rademacherFun, one_mul, abs_of_nonneg (by positivity)]
        exact lt_irrefl _
      exact hmE (measure_mono_null hsub (ae_iff.mp hae_lt))
    have hne_top : eLpNormEssSup F unitIntervalVolume ≠ ∞ := by
      refine ne_top_of_le_ne_top (ENNReal.ofReal_ne_top (r := (2 : ℝ) ^ (2 * k)))
        (eLpNormEssSup_le_of_ae_eNorm_bound (C := ENNReal.ofReal ((2 : ℝ) ^ (2 * k)))
          (Filter.Eventually.of_forall fun x ↦ ?_))
      rw [← ofReal_norm]; exact ENNReal.ofReal_le_ofReal (hpt_le x)
    have hle_real := ENNReal.toReal_mono hne_top hle_ess
    rwa [ENNReal.toReal_ofReal (by positivity)] at hle_real

private theorem apply_flatBlockPoly_of_isWalshMultiplier {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {T : Lp ℂ p unitIntervalVolume →L[ℂ] Lp ℂ p unitIntervalVolume}
    (hT : IsWalshMultiplier bentBddSymbol T) (k : ℕ) :
    T (flatBlockPoly p k) = bentPoly p k := by
  rw [flatBlockPoly_def, map_sum, bentPoly_def]
  exact Finset.sum_congr rfl fun m hm ↦ by
    rw [hT.apply_walshLp, bentBddSymbol_block (Finset.mem_range.mp hm)]

private theorem apply_bentPoly_of_isWalshMultiplier {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {T : Lp ℂ p unitIntervalVolume →L[ℂ] Lp ℂ p unitIntervalVolume}
    (hT : IsWalshMultiplier bentBddSymbol T) (k : ℕ) :
    T (bentPoly p k) = flatBlockPoly p k := by
  rw [bentPoly_def, map_sum, flatBlockPoly_def]
  exact Finset.sum_congr rfl fun m hm ↦ by
    rw [map_smul, hT.apply_walshLp, bentBddSymbol_block (Finset.mem_range.mp hm), smul_smul,
      ← Complex.ofReal_mul, ← sq, bentSign_sq, Complex.ofReal_one, one_smul]

/-- **Refutation of `L^∞[0, 1]` multiplier boundedness** for `bentBddSymbol`. -/
theorem not_exists_walshMultiplier_bentBddSymbol_top :
    ¬ ∃ T : Lp ℂ ∞ unitIntervalVolume →L[ℂ] Lp ℂ ∞ unitIntervalVolume,
      IsWalshMultiplier bentBddSymbol T := by
  rintro ⟨T, hT⟩
  have hpow : ∀ k : ℕ, (2 : ℝ) ^ k ≤ ‖T‖ := fun k ↦ by
    have hle := T.le_opNorm (bentPoly ∞ k)
    rw [apply_bentPoly_of_isWalshMultiplier hT k, norm_flatBlockPoly_top, norm_bentPoly] at hle
    rw [show (2 : ℝ) ^ (2 * k) = (2 : ℝ) ^ k * (2 : ℝ) ^ k by ring] at hle
    exact le_of_mul_le_mul_right hle (by positivity)
  exact not_forall_pow_le_of_one_lt one_lt_two hpow

/-- **Refutation of boundedness of `bentBddSymbol` on `L^p[0, 1]` for every `p ∈ [1, ∞] \ {2}`**.
-/
theorem not_exists_walshMultiplier_bentBddSymbol {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp2 : p ≠ 2) :
    ¬ ∃ T : Lp ℂ p unitIntervalVolume →L[ℂ] Lp ℂ p unitIntervalVolume,
      IsWalshMultiplier bentBddSymbol T := by
  by_cases htop : p = ∞
  · subst htop; exact not_exists_walshMultiplier_bentBddSymbol_top
  · let r : ℝ := p.toReal
    have hp_eq : ENNReal.ofReal r = p := ENNReal.ofReal_toReal htop
    have hr1 : 1 ≤ r := by simpa using ENNReal.toReal_mono htop (Fact.out : (1 : ℝ≥0∞) ≤ p)
    have hr0 : 0 < r := zero_lt_one.trans_le hr1
    have hr2 : r ≠ 2 := fun h ↦ hp2 (by rw [← hp_eq, h]; norm_num)
    rintro ⟨T, hT⟩
    rcases lt_or_gt_of_ne hr2 with hlt | hgt
    · have hpow : ∀ k : ℕ, ((2 : ℝ) ^ ((2 - r) / r)) ^ k ≤ ‖T‖ := fun k ↦ by
        have hle := T.le_opNorm (flatBlockPoly p k)
        have hn1 : ‖flatBlockPoly p k‖ = ((2 : ℝ) ^ (2 * (1 - 1 / r))) ^ k := by
          rw [← hp_eq]; exact norm_flatBlockPoly_ofReal hr1 k
        rw [apply_flatBlockPoly_of_isWalshMultiplier hT k, norm_bentPoly, hn1] at hle
        have hquot : (2 : ℝ) ^ k / ((2 : ℝ) ^ (2 * (1 - 1 / r))) ^ k =
            ((2 : ℝ) ^ ((2 - r) / r)) ^ k := by
          have h1 : (2 : ℝ) ^ k = ((2 : ℝ) ^ (1 : ℝ)) ^ k := by simp
          rw [h1, ← div_pow, ← Real.rpow_sub two_pos]; congr 2; field_simp [hr0.ne']; ring
        rw [← hquot, div_le_iff₀ (by positivity)]; exact hle
      exact not_forall_pow_le_of_one_lt
        (Real.one_lt_rpow one_lt_two (div_pos (sub_pos.mpr hlt) hr0)) hpow
    · have hpow : ∀ k : ℕ, ((2 : ℝ) ^ ((r - 2) / r)) ^ k ≤ ‖T‖ := fun k ↦ by
        have hle := T.le_opNorm (bentPoly p k)
        have hn1 : ‖flatBlockPoly p k‖ = ((2 : ℝ) ^ (2 * (1 - 1 / r))) ^ k := by
          rw [← hp_eq]; exact norm_flatBlockPoly_ofReal hr1 k
        rw [apply_bentPoly_of_isWalshMultiplier hT k, norm_bentPoly, hn1] at hle
        have hquot : ((2 : ℝ) ^ (2 * (1 - 1 / r))) ^ k / (2 : ℝ) ^ k =
            ((2 : ℝ) ^ ((r - 2) / r)) ^ k := by
          have h1 : (2 : ℝ) ^ k = ((2 : ℝ) ^ (1 : ℝ)) ^ k := by simp
          rw [h1, ← div_pow, ← Real.rpow_sub two_pos]; congr 2; field_simp [hr0.ne']; ring
        rw [← hquot, div_le_iff₀ (by positivity)]; exact hle
      exact not_forall_pow_le_of_one_lt
        (Real.one_lt_rpow one_lt_two (div_pos (sub_pos.mpr hgt) hr0)) hpow

/-- **Refutation of Lemma 2.6 (`\label{lem:linftyMultiplier}`)**: for every `1 < p < ∞` with
`p ≠ 2`, there exists `b ∈ ℓ^∞` that does not define a bounded Walsh multiplier on `L^p[0, 1]`. -/
theorem not_lem_linftyMultiplier {p : ℝ} (hp1 : 1 < p) (hp2 : p ≠ 2) :
    have _ : Fact (1 ≤ ENNReal.ofReal p) := fact_one_le_ofReal hp1.le
    ∃ b : lp (fun _ : ℕ ↦ ℂ) ∞,
      ¬ ∃ T : Lp ℂ (ENNReal.ofReal p) unitIntervalVolume →L[ℂ]
          Lp ℂ (ENNReal.ofReal p) unitIntervalVolume,
        IsWalshMultiplier (⇑b) T := by
  dsimp only
  let _ : Fact (1 ≤ ENNReal.ofReal p) := fact_one_le_ofReal hp1.le
  have hp_ne : ENNReal.ofReal p ≠ 2 := fun h ↦ hp2 (by
    have hto := congrArg ENNReal.toReal h
    rw [ENNReal.toReal_ofReal (zero_lt_one.trans hp1).le] at hto; simpa using hto)
  exact ⟨⟨bentBddSymbol, memℓp_bentBddSymbol_top⟩,
    not_exists_walshMultiplier_bentBddSymbol hp_ne⟩

end DisproofLinftyMultiplier

end Papers.arxiv_2602_22844

end
