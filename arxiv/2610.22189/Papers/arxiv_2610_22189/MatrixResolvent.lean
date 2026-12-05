module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luigi Romano, Ole Morten Aamo, "The role of
   distributed friction dynamics on heave-induced motion of offshore drilling systems:
   modelling, analysis, and simulations", arXiv:2610.22189 (v3),
   https://arxiv.org/abs/2610.22189. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.Control.DiscreteLyapunov.Stein
public import Mathlib.Analysis.Normed.Algebra.Spectrum
public import Papers.arxiv_2610_22189.SmallGainOperators

/-!
# Nonnegative Matrix Neumann Resolvent and Strict Margin Perturbation

This module formalizes the nonnegative matrix spectral-radius Neumann-series resolvent positivity,
monotone and strict resolvent inequalities, strict margin perturbation lemma, and
spectral-radius bounds for
row-substochastic, real-eigenvector, and nilpotent matrices from `arXiv:2610.22189v3` under standard
Lean axioms.
-/

public section

noncomputable section

namespace Papers.arxiv_2610_22189

open Set Real Matrix Filter
open scoped Topology

/-! ### 2. Nonnegative matrix Neumann series, resolvent positivity, and margin perturbation -/

private theorem matrix_pow_nonneg {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} (hA : ∀ i j, 0 ≤ A i j) :
    ∀ (k : ℕ) (i j : n), 0 ≤ (A ^ k) i j
  | 0, i, j => by
    simp only [pow_zero, Matrix.one_apply]
    split_ifs <;> norm_num
  | k + 1, i, j => by
    rw [pow_succ, Matrix.mul_apply]
    exact Finset.sum_nonneg fun l _ ↦ mul_nonneg (matrix_pow_nonneg hA k i l) (hA l j)

/-- Neumann-series invertibility, `HasSum`, entrywise nonnegativity, diagonal `≥ 1` lower bound,
and continuity of `ε ↦ (1 - (1 + ε) • Θ)⁻¹` on `[0, ε₀]` whenever
`spectralRadius ℂ (Θ.map Complex.ofRealHom) < 1`. -/
theorem exists_neumann_resolvent_of_spectralRadius_lt_one {n : Type*} [Fintype n] [DecidableEq n]
    {Θ : Matrix n n ℝ} (hΘ_nn : ∀ i j, 0 ≤ Θ i j)
    (hΘ : spectralRadius ℂ (Θ.map Complex.ofRealHom) < 1) :
    ∃ ε₀ > 0,
      (∀ ε ∈ Icc (0 : ℝ) ε₀,
        IsUnit (1 - (1 + ε) • Θ) ∧
        HasSum (fun k : ℕ ↦ ((1 + ε) • Θ) ^ k) (1 - (1 + ε) • Θ)⁻¹ ∧
        (∀ i j, 0 ≤ ((1 - (1 + ε) • Θ)⁻¹) i j) ∧
        (∀ i, 1 ≤ ((1 - (1 + ε) • Θ)⁻¹) i i)) ∧
      ContinuousOn (fun ε : ℝ ↦ (1 - (1 + ε) • Θ)⁻¹) (Icc 0 ε₀) := by
  have hSchur : Θ.IsSchurStable := by
    rcases isEmpty_or_nonempty n with hE | hNE
    · have : IsEmpty n := hE
      exact Matrix.isSchurStable_of_isEmpty Θ
    · have : Nonempty n := hNE
      exact Matrix.isSchurStable_iff_spectralRadius_lt_one.mpr hΘ
  obtain ⟨C, _, ρ, ⟨hρ0, hρ1⟩, hmv⟩ :=
    Matrix.isSchurStable_iff_exists_mulVec_norm_bound.mp hSchur
  have hpow : ∀ (k : ℕ) (i j : n), |(Θ ^ k) i j| ≤ C * ρ ^ k := by
    intro k i j
    let e : n → ℝ := Pi.single j (1 : ℝ)
    have hunit : ‖WithLp.toLp 2 e‖ = 1 := by
      rw [EuclideanSpace.norm_eq]
      simp [e, Pi.single_apply]
    have hle := hmv k e
    rw [hunit, mul_one] at hle
    have hcol : ((Θ ^ k) *ᵥ e) i = (Θ ^ k) i j := by
      simp [e]
    calc
      |(Θ ^ k) i j| = ‖(WithLp.toLp 2 ((Θ ^ k) *ᵥ e)) i‖ := by
        rw [WithLp.ofLp_toLp, hcol, Real.norm_eq_abs]
      _ ≤ ‖WithLp.toLp 2 ((Θ ^ k) *ᵥ e)‖ :=
        PiLp.norm_apply_le (WithLp.toLp 2 ((Θ ^ k) *ᵥ e)) i
      _ ≤ C * ρ ^ k := hle
  set ε₀ : ℝ := (1 - ρ) / (2 * ρ)
  have hε₀ : 0 < ε₀ := div_pos (sub_pos.mpr hρ1) (by positivity)
  have hmain : ∀ ε ∈ Icc (0 : ℝ) ε₀,
      IsUnit (1 - (1 + ε) • Θ) ∧
      HasSum (fun k : ℕ ↦ ((1 + ε) • Θ) ^ k) (1 - (1 + ε) • Θ)⁻¹ ∧
      (∀ i j, 0 ≤ ((1 - (1 + ε) • Θ)⁻¹) i j) ∧
      (∀ i, 1 ≤ ((1 - (1 + ε) • Θ)⁻¹) i i) := by
    intro ε ⟨hε0, hε_le⟩
    set r : ℝ := (1 + ε) * ρ
    have hr0 : 0 ≤ r := by positivity
    have hr1 : r < 1 := by
      have : (1 + ε₀) * ρ = (1 + ρ) / 2 := by dsimp [ε₀]; field_simp [hρ0.ne']; ring
      have : (1 + ε) * ρ ≤ (1 + ε₀) * ρ := mul_le_mul_of_nonneg_right (by linarith) hρ0.le
      linarith
    set M := (1 + ε) • Θ
    have hM_nn : ∀ i j, 0 ≤ M i j := fun i j ↦ mul_nonneg (by linarith) (hΘ_nn i j)
    have hEntry_summable : ∀ i j, Summable (fun k : ℕ ↦ (M ^ k) i j) := by
      intro i j
      refine Summable.of_norm_bounded ((summable_geometric_of_lt_one hr0 hr1).mul_left C) fun k ↦ ?_
      rw [Real.norm_eq_abs, smul_pow, Matrix.smul_apply, smul_eq_mul, abs_mul,
        abs_of_nonneg (pow_nonneg (by linarith) k)]
      calc
        (1 + ε) ^ k * |(Θ ^ k) i j| ≤ (1 + ε) ^ k * (C * ρ ^ k) :=
          mul_le_mul_of_nonneg_left (hpow k i j) (pow_nonneg (by linarith) k)
        _ = C * r ^ k := by dsimp [r]; rw [mul_pow]; ring
    have hS_mat : Summable (fun k : ℕ ↦ M ^ k) :=
      Pi.summable.mpr fun i ↦ Pi.summable.mpr fun j ↦ hEntry_summable i j
    set S : Matrix n n ℝ := ∑' k : ℕ, M ^ k
    have hHasSum : HasSum (fun k : ℕ ↦ M ^ k) S := hS_mat.hasSum
    have hshift : HasSum (fun k : ℕ ↦ M ^ (k + 1)) (S - 1) := by
      simpa only [Finset.sum_range_one, pow_zero] using (hasSum_nat_add_iff' 1).mpr hHasSum
    have hleft : (1 - M) * S = 1 := by
      have heq : M * S = S - 1 :=
        (hHasSum.mul_left M).unique (hshift.congr_fun fun k ↦ (pow_succ' M k).symm)
      rw [sub_mul, Matrix.one_mul, heq, sub_sub_cancel]
    have hright : S * (1 - M) = 1 := by
      have heq : S * M = S - 1 :=
        (hHasSum.mul_right M).unique (hshift.congr_fun fun k ↦ (pow_succ M k).symm)
      rw [mul_sub, Matrix.mul_one, heq, sub_sub_cancel]
    have hUnit : IsUnit (1 - M) := ⟨⟨1 - M, S, hleft, hright⟩, rfl⟩
    have hInv : (1 - M)⁻¹ = S := Matrix.inv_eq_right_inv hleft
    have hEntryHasSum : ∀ i j, HasSum (fun k : ℕ ↦ (M ^ k) i j) (S i j) := fun i j ↦
      (Pi.hasSum.mp ((Pi.hasSum.mp hHasSum) i)) j
    have h0_le : ∀ i j, (1 : Matrix n n ℝ) i j ≤ S i j := fun i j ↦ by
      simpa using le_hasSum (hEntryHasSum i j) 0 (fun k _ ↦ matrix_pow_nonneg hM_nn k i j)
    have hS_nn : ∀ i j, 0 ≤ S i j := fun i j ↦
      (matrix_pow_nonneg hM_nn 0 i j).trans (by simpa using h0_le i j)
    have hS_diag : ∀ i, 1 ≤ S i i := fun i ↦ by simpa using h0_le i i
    exact ⟨hUnit, hInv ▸ hHasSum, fun i j ↦ hInv ▸ hS_nn i j, fun i ↦ hInv ▸ hS_diag i⟩
  refine ⟨ε₀, hε₀, hmain, ?_⟩
  set A : ℝ → Matrix n n ℝ := fun ε ↦ 1 - (1 + ε) • Θ
  have hA_cont : Continuous A :=
    continuous_const.sub ((continuous_const.add continuous_id).smul continuous_const)
  have hdet_cont : Continuous (fun ε ↦ (A ε).det) := Continuous.matrix_det hA_cont
  have hadj_cont : Continuous (fun ε ↦ (A ε).adjugate) := Continuous.matrix_adjugate hA_cont
  have hdet_ne : ∀ ε ∈ Icc (0 : ℝ) ε₀, (A ε).det ≠ 0 := fun ε hε ↦
    isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det (A ε)).mp (hmain ε hε).1)
  have hinv_cont : ContinuousOn (fun ε ↦ ((A ε).det)⁻¹ • (A ε).adjugate) (Icc 0 ε₀) :=
    (hdet_cont.continuousOn.inv₀ hdet_ne).smul hadj_cont.continuousOn
  exact hinv_cont.congr fun ε _ ↦ by
    rw [Matrix.inv_def, Ring.inverse_eq_inv']

/-- Monotone premultiplication by `(1 - (1 + ε) • Θ)⁻¹`: if `(1 - (1 + ε) • Θ) *ᵥ u ≤ v`
componentwise and `(1 - (1 + ε) • Θ)⁻¹` is entrywise nonnegative, then
`u ≤ (1 - (1 + ε) • Θ)⁻¹ *ᵥ v` componentwise. -/
theorem mulVec_le_inv_one_sub_of_le {n : Type*} [Fintype n] [DecidableEq n]
    {M : Matrix n n ℝ} {u v : n → ℝ}
    (hUnit : IsUnit (1 - M)) (hnn : ∀ i j, 0 ≤ ((1 - M)⁻¹) i j)
    (hle : ∀ i, ((1 - M) *ᵥ u) i ≤ v i) :
    ∀ i, u i ≤ ((1 - M)⁻¹ *ᵥ v) i := by
  intro i
  have hu_eq : (1 - M)⁻¹ *ᵥ ((1 - M) *ᵥ u) = u := by
    rw [mulVec_mulVec, Matrix.nonsing_inv_mul _ (Matrix.isUnit_iff_isUnit_det _ |>.mp hUnit),
      one_mulVec]
  rw [← congr_fun hu_eq i, mulVec, mulVec, dotProduct, dotProduct]
  exact Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (hle j) (hnn i j)

/-- Strict premultiplication by `(1 - M)⁻¹`: because diagonal entries of `(1 - M)⁻¹` are `≥ 1` and
off-diagonal entries are `≥ 0`, strict componentwise inequality `v < (1 - M) *ᵥ wBar` implies
strict componentwise inequality `(1 - M)⁻¹ *ᵥ v < wBar`. -/
theorem inv_one_sub_mulVec_lt_of_lt {n : Type*} [Fintype n] [DecidableEq n]
    {M : Matrix n n ℝ} {v wBar : n → ℝ}
    (hUnit : IsUnit (1 - M)) (hnn : ∀ i j, 0 ≤ ((1 - M)⁻¹) i j)
    (hdiag : ∀ i, 1 ≤ ((1 - M)⁻¹) i i) (hlt : ∀ i, v i < ((1 - M) *ᵥ wBar) i) :
    ∀ i, ((1 - M)⁻¹ *ᵥ v) i < wBar i := by
  intro i
  have hw_eq : (1 - M)⁻¹ *ᵥ ((1 - M) *ᵥ wBar) = wBar := by
    rw [mulVec_mulVec, Matrix.nonsing_inv_mul _ (Matrix.isUnit_iff_isUnit_det _ |>.mp hUnit),
      one_mulVec]
  rw [← congr_fun hw_eq i, mulVec, mulVec, dotProduct, dotProduct]
  refine Finset.sum_lt_sum (fun j _ ↦ mul_le_mul_of_nonneg_left (hlt j).le (hnn i j))
    ⟨i, Finset.mem_univ i, ?_⟩
  exact mul_lt_mul_of_pos_left (hlt i) (lt_of_lt_of_le zero_lt_one (hdiag i))

/-- Strict margin perturbation lemma (, Eq. (153);
, Eq. (155)): if `A(0) W₀ + B_w β < (I_4 - Θ) w̄` and
`spectralRadius ℂ (Θ.map Complex.ofRealHom) < 1`, there exist `ϱ₀ > 0`, `ε₁ ∈ (0, ε₀]`, and a
strictly positive margin vector `ν > 0` such that for all `ϱ ∈ [0, ϱ₀]` and `ε ∈ [0, ε₁]`,
`(I_4 - (1 + ε) Θ)⁻¹ (A(ϱ) W₀ + (1 + ε) B_w β) ≤ w̄ - ν`. -/
theorem exists_strict_margin_perturbation
    {Θ : Matrix (Fin 4) (Fin 4) ℝ} {Bw : Matrix (Fin 4) (Fin 3) ℝ}
    {K1 lam W₀ wBar : Fin 4 → ℝ} {βVec : Fin 3 → ℝ}
    (hΘ_nn : ∀ i j, 0 ≤ Θ i j) (hΘ : spectralRadius ℂ (Θ.map Complex.ofRealHom) < 1)
    (hmargin : ∀ i : Fin 4,
      (aDecayMatrix K1 lam 0 *ᵥ W₀ + Bw *ᵥ βVec) i < ((1 - Θ) *ᵥ wBar) i) :
    ∃ ε₀ > 0, ∃ ϱ₀ > 0, ∃ ε₁ ∈ Ioc (0 : ℝ) ε₀, ∃ ν : Fin 4 → ℝ,
      (∀ i, 0 < ν i) ∧
      ∀ ϱ ∈ Icc (0 : ℝ) ϱ₀, ∀ ε ∈ Icc (0 : ℝ) ε₁,
        IsUnit (1 - (1 + ε) • Θ) ∧
        (∀ i j, 0 ≤ ((1 - (1 + ε) • Θ)⁻¹) i j) ∧
        ∀ i : Fin 4,
          (((1 - (1 + ε) • Θ)⁻¹) *ᵥ
            (aDecayMatrix K1 lam ϱ *ᵥ W₀ + (1 + ε) • (Bw *ᵥ βVec))) i ≤ wBar i - ν i := by
  obtain ⟨ε₀, hε₀, hRes, hRes_cont⟩ :=
    exists_neumann_resolvent_of_spectralRadius_lt_one hΘ_nn hΘ
  have h0_mem : (0 : ℝ) ∈ Icc (0 : ℝ) ε₀ := ⟨le_rfl, hε₀.le⟩
  obtain ⟨hU0, _, hnn0, hdiag0⟩ := hRes 0 h0_mem
  simp only [add_zero, one_smul] at hU0 hnn0 hdiag0
  have hF0_pos : ∀ i : Fin 4,
      0 < wBar i - ((1 - Θ)⁻¹ *ᵥ (aDecayMatrix K1 lam 0 *ᵥ W₀ + Bw *ᵥ βVec)) i :=
    fun i ↦ sub_pos.mpr (inv_one_sub_mulVec_lt_of_lt hU0 hnn0 hdiag0 hmargin i)
  set F : ℝ × ℝ → Fin 4 → ℝ := fun p ↦
    wBar - ((1 - (1 + p.2) • Θ)⁻¹) *ᵥ
      (aDecayMatrix K1 lam p.1 *ᵥ W₀ + (1 + p.2) • (Bw *ᵥ βVec))
  have hF_cont : ContinuousOn F (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) ε₀) := by
    refine continuousOn_const.sub ?_
    have hR : ContinuousOn (fun p : ℝ × ℝ ↦ (1 - (1 + p.2) • Θ)⁻¹)
        (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) ε₀) :=
      hRes_cont.comp continuousOn_snd fun _ hp ↦ hp.2
    have hV : ContinuousOn (fun p : ℝ × ℝ ↦
        aDecayMatrix K1 lam p.1 *ᵥ W₀ + (1 + p.2) • (Bw *ᵥ βVec))
        (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) ε₀) := by
      refine Continuous.continuousOn ?_
      refine Continuous.add (continuous_pi fun i ↦ ?_)
        ((continuous_const.add continuous_snd).smul continuous_const)
      simp only [aDecayMatrix_mulVec_apply]
      exact (continuous_const.mul (Real.continuous_exp.comp (continuous_fst.div_const _))).mul
        continuous_const
    exact continuousOn_pi.mpr fun i ↦ by
      simp only [mulVec, dotProduct]
      exact continuousOn_finsetSum _ fun j _ ↦
        ((continuousOn_pi.mp ((continuousOn_pi.mp hR) i)) j).mul ((continuousOn_pi.mp hV) j)
  set ν : Fin 4 → ℝ := fun i ↦ F (0, 0) i / 2
  have hF00_eq : ∀ i, F (0, 0) i =
      wBar i - ((1 - Θ)⁻¹ *ᵥ (aDecayMatrix K1 lam 0 *ᵥ W₀ + Bw *ᵥ βVec)) i := by
    intro i; simp [F]
  have hν_pos : ∀ i, 0 < ν i := fun i ↦ by dsimp [ν]; rw [hF00_eq i]; linarith [hF0_pos i]
  have hcont_at : ∀ i : Fin 4,
      ContinuousWithinAt (fun p : ℝ × ℝ ↦ F p i) (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) ε₀) (0, 0) :=
    fun i ↦ (continuousOn_pi.mp hF_cont i) (0, 0) ⟨⟨le_rfl, zero_le_one⟩, h0_mem⟩
  choose δ_i hδ_pos hδ_ball using fun i : Fin 4 ↦
    Metric.continuousWithinAt_iff.mp (hcont_at i) (ν i) (hν_pos i)
  set δ_min := Finset.univ.inf' Finset.univ_nonempty δ_i
  have hδ_min_pos : 0 < δ_min := (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun i _ ↦ hδ_pos i
  set ϱ₀ := min (1 : ℝ) (δ_min / 2)
  set ε₁ := min ε₀ (δ_min / 2)
  have hϱ₀_pos : 0 < ϱ₀ := lt_min zero_lt_one (half_pos hδ_min_pos)
  have hε₁_pos : 0 < ε₁ := lt_min hε₀ (half_pos hδ_min_pos)
  refine ⟨ε₀, hε₀, ϱ₀, hϱ₀_pos, ε₁, ⟨hε₁_pos, min_le_left _ _⟩, ν, hν_pos, ?_⟩
  intro ϱ hϱ ε hε
  have hε_in : ε ∈ Icc (0 : ℝ) ε₀ := ⟨hε.1, hε.2.trans (min_le_left _ _)⟩
  have hp_in : (ϱ, ε) ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) ε₀ :=
    ⟨⟨hϱ.1, hϱ.2.trans (min_le_left _ _)⟩, hε_in⟩
  refine ⟨(hRes ε hε_in).1, (hRes ε hε_in).2.2.1, fun i ↦ ?_⟩
  have hdist : dist (ϱ, ε) (0, 0) < δ_i i := by
    have hle_δ : δ_min ≤ δ_i i := Finset.inf'_le δ_i (Finset.mem_univ i)
    rw [Prod.dist_eq]
    simp only [Real.dist_eq, sub_zero, abs_of_nonneg hϱ.1, abs_of_nonneg hε.1]
    have h1 : ϱ ≤ δ_min / 2 := hϱ.2.trans (min_le_right _ _)
    have h2 : ε ≤ δ_min / 2 := hε.2.trans (min_le_right _ _)
    exact (max_le h1 h2).trans_lt (by linarith)
  have hclose := hδ_ball i hp_in hdist
  rw [Real.dist_eq, abs_lt] at hclose
  have hFi : ν i ≤ F (ϱ, ε) i := by dsimp [ν] at hclose ⊢; linarith
  dsimp [F] at hFi
  linarith

/-- An entrywise nonnegative matrix on a nonempty finite index type whose row sums are all strictly
less than `1` is Schur stable and satisfies `spectralRadius ℂ (Θ.map Complex.ofRealHom) < 1`. -/
theorem isSchurStable_of_nonneg_rowSum_lt_one {n : Type*} [Fintype n] [DecidableEq n]
    [Nonempty n] {Θ : Matrix n n ℝ} (hΘ_nn : ∀ i j, 0 ≤ Θ i j)
    (hrow : ∀ i, ∑ j, Θ i j < 1) :
    Θ.IsSchurStable ∧ spectralRadius ℂ (Θ.map Complex.ofRealHom) < 1 := by
  set M : ℝ := Finset.univ.sup' Finset.univ_nonempty fun i ↦ ∑ j, Θ i j
  have hM_nn : 0 ≤ M := by
    obtain ⟨i₀⟩ := ‹Nonempty n›
    exact (Finset.sum_nonneg fun j _ ↦ hΘ_nn i₀ j).trans
      (Finset.le_sup' (fun i ↦ ∑ j, Θ i j) (Finset.mem_univ i₀))
  have hM_lt : M < 1 := (Finset.sup'_lt_iff Finset.univ_nonempty).mpr fun i _ ↦ hrow i
  have hpow_row : ∀ k : ℕ, ∀ i : n, ∑ j : n, (Θ ^ k) i j ≤ M ^ k := by
    intro k
    induction k with
    | zero =>
      intro i
      simp [Matrix.one_apply]
    | succ k ih =>
      intro i
      calc
        ∑ j : n, (Θ ^ (k + 1)) i j
            = ∑ j : n, ∑ l : n, Θ i l * (Θ ^ k) l j := by
              refine Finset.sum_congr rfl fun j _ ↦ ?_
              rw [pow_succ', Matrix.mul_apply]
        _ = ∑ l : n, Θ i l * ∑ j : n, (Θ ^ k) l j := by
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun l _ ↦ ?_
              rw [Finset.mul_sum]
        _ ≤ ∑ l : n, Θ i l * M ^ k :=
              Finset.sum_le_sum fun l _ ↦ mul_le_mul_of_nonneg_left (ih l) (hΘ_nn i l)
        _ = (∑ l : n, Θ i l) * M ^ k := (Finset.sum_mul _ _ _).symm
        _ ≤ M * M ^ k :=
              mul_le_mul_of_nonneg_right
                (Finset.le_sup' (fun i' ↦ ∑ j, Θ i' j) (Finset.mem_univ i))
                (pow_nonneg hM_nn k)
        _ = M ^ (k + 1) := (pow_succ' M k).symm
  have hpow_entry : ∀ (k : ℕ) (i j : n), (Θ ^ k) i j ≤ M ^ k := fun k i j ↦
    (Finset.single_le_sum (fun j' _ ↦ matrix_pow_nonneg hΘ_nn k i j')
      (Finset.mem_univ j)).trans (hpow_row k i)
  have hSchur : Θ.IsSchurStable := by
    rw [Matrix.isSchurStable_iff]
    refine tendsto_pi_nhds.mpr fun i ↦ tendsto_pi_nhds.mpr fun j ↦ ?_
    exact squeeze_zero (fun k ↦ matrix_pow_nonneg hΘ_nn k i j) (fun k ↦ hpow_entry k i j)
      (tendsto_pow_atTop_nhds_zero_of_lt_one hM_nn hM_lt)
  exact ⟨hSchur, Matrix.isSchurStable_iff_spectralRadius_lt_one.mp hSchur⟩

/-- A nonnegative real eigenvalue `μ` with a nonzero real eigenvector `v` bounds
`spectralRadius ℂ (Θ.map Complex.ofRealHom)` from below by `ENNReal.ofReal μ`. -/
theorem le_spectralRadius_of_real_eigenvector {n : Type*} [Fintype n]
    {Θ : Matrix n n ℝ} {μ : ℝ} (hμ : 0 ≤ μ) {v : n → ℝ} (hv : v ≠ 0)
    (hEig : Θ *ᵥ v = μ • v) :
    ENNReal.ofReal μ ≤ spectralRadius ℂ (Θ.map Complex.ofRealHom) := by
  classical
  let vc : n → ℂ := fun i ↦ (v i : ℂ)
  have hvc_ne : vc ≠ 0 := by
    intro h
    apply hv
    ext i
    exact Complex.ofReal_eq_zero.mp (congr_fun h i)
  have hEigC : (Θ.map Complex.ofRealHom) *ᵥ vc = (μ : ℂ) • vc := by
    ext i
    have hi := congrArg (fun x : ℝ ↦ (x : ℂ)) (congr_fun hEig i)
    simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul, Matrix.map_apply] at hi ⊢
    push_cast at hi
    exact hi
  have hdiff : ((μ : ℂ) • (1 : Matrix n n ℂ) - Θ.map Complex.ofRealHom) *ᵥ vc = 0 := by
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, hEigC, sub_self]
  have hnotUnit : ¬ IsUnit ((μ : ℂ) • (1 : Matrix n n ℂ) - Θ.map Complex.ofRealHom) := by
    rintro ⟨u, hu⟩
    apply hvc_ne
    have hmul : ((u⁻¹ : (Matrix n n ℂ)ˣ) : Matrix n n ℂ) *
        ((μ : ℂ) • (1 : Matrix n n ℂ) - Θ.map Complex.ofRealHom) = 1 := by
      rw [← hu]
      exact u.inv_mul
    calc
      vc = (1 : Matrix n n ℂ) *ᵥ vc := (Matrix.one_mulVec vc).symm
      _ = (((u⁻¹ : (Matrix n n ℂ)ˣ) : Matrix n n ℂ) *
          ((μ : ℂ) • (1 : Matrix n n ℂ) - Θ.map Complex.ofRealHom)) *ᵥ vc := by rw [hmul]
      _ = ((u⁻¹ : (Matrix n n ℂ)ˣ) : Matrix n n ℂ) *ᵥ
          (((μ : ℂ) • (1 : Matrix n n ℂ) - Θ.map Complex.ofRealHom) *ᵥ vc) :=
        (Matrix.mulVec_mulVec _ _ _).symm
      _ = 0 := by rw [hdiff, Matrix.mulVec_zero]
  have hmem : (μ : ℂ) ∈ spectrum ℂ (Θ.map Complex.ofRealHom) := by
    rw [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one]
    exact hnotUnit
  have hle : (‖(μ : ℂ)‖₊ : ENNReal) ≤ spectralRadius ℂ (Θ.map Complex.ofRealHom) := by
    rw [spectralRadius_eq_of_unital]
    exact le_iSup_of_le (μ : ℂ) (le_iSup_of_le hmem le_rfl)
  have hnn : (‖(μ : ℂ)‖₊ : ENNReal) = ENNReal.ofReal μ := by
    simp [ENNReal.ofReal, Real.nnNorm_of_nonneg hμ, Real.toNNReal_of_nonneg hμ]
  exact hnn ▸ hle

/-- Every nilpotent real square matrix has zero complex spectral radius. -/
theorem spectralRadius_eq_zero_of_isNilpotent {n : Type*} [Fintype n] [DecidableEq n]
    {Θ : Matrix n n ℝ} (hNil : IsNilpotent Θ) :
    spectralRadius ℂ (Θ.map Complex.ofRealHom) = 0 := by
  obtain ⟨k, hk⟩ := hNil
  have hpow0 : (Θ.map Complex.ofRealHom) ^ k = 0 := by
    have hmap : (Θ.map Complex.ofRealHom) ^ k = (Θ ^ k).map Complex.ofRealHom := by
      simpa using (map_pow (RingHom.mapMatrix Complex.ofRealHom) Θ k).symm
    rw [hmap, hk]
    simp
  rw [spectralRadius_eq_of_unital]
  refine le_zero_iff.mp (iSup₂_le fun z hz ↦ ?_)
  have hzk : z ^ k ∈ spectrum ℂ ((Θ.map Complex.ofRealHom) ^ k) :=
    spectrum.pow_mem_pow (Θ.map Complex.ofRealHom) k hz
  rw [hpow0] at hzk
  have hz0 : z = 0 := by
    by_contra hz_ne
    have hpow_ne : z ^ k ≠ 0 := pow_ne_zero k hz_ne
    have hunit : IsUnit (algebraMap ℂ (Matrix n n ℂ) (z ^ k) - 0) := by
      rw [sub_zero]
      exact (IsUnit.mk0 (z ^ k) hpow_ne).map (algebraMap ℂ (Matrix n n ℂ))
    exact hzk hunit
  subst hz0
  simp

end Papers.arxiv_2610_22189
