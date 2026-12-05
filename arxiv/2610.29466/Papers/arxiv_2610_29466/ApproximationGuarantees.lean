module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Neophytos Charalambides, Mert Pilanci,
   Alfred O. Hero, "Approximate Matrix Multiplication through Joint Leverage Score Sampling",
   arXiv:2610.29466 (v1), https://arxiv.org/abs/2610.29466. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2610_29466.VarianceBounds

import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.ProbabilityMassFunction.Integrals
import Papers.arxiv_2610_29466.MatrixBernstein
import TauCeti.Analysis.Matrix.MeasurableSpace

/-!
# Spectral Approximation Guarantees for Joint Leverage Score Sampling

This module formalizes the spectral approximate matrix multiplication (AMM) guarantees and
leverage-score subspace-embedding corollaries of Section 2.4 of Neophytos Charalambides, Mert
Pilanci, and Alfred O. Hero, *Approximate Matrix Multiplication through Joint Leverage Score
Sampling* (`arXiv:2610.29466v1`, `latex_version.tex`,
lines 683–814). All results in this module are proved under standard Lean axioms.

## Main declarations

- **Repaired variance-envelope condition (`\eqref{ass_variance}`)**:
  `Papers.arxiv_2610_29466.assVariance`,
  `Papers.arxiv_2610_29466.assVariance_symm`,
  `Papers.arxiv_2610_29466.assVariance_iff_max_sup'`,
  `Papers.arxiv_2610_29466.assVariance_self`,
  `Papers.arxiv_2610_29466.lem_variance_under_assVariance`.
- **Main spectral AMM concentration guarantee**:
  `Papers.arxiv_2610_29466.general_thm_general_eps`,
  `Papers.arxiv_2610_29466.general_thm`,
  `Papers.arxiv_2610_29466.general_thm_exact`.
- **Matrix-product spectral error bounds**:
  `Papers.arxiv_2610_29466.prop_main_thm_general_eps`,
  `Papers.arxiv_2610_29466.prop_main_thm`,
  `Papers.arxiv_2610_29466.prop_main_thm_sq`,
  `Papers.arxiv_2610_29466.prop_main_thm_canonicalThinSVD`,
  `Papers.arxiv_2610_29466.cor_main_thm`,
  `Papers.arxiv_2610_29466.cor_main_thm_canonicalThinSVD`.
- **Leverage-score subspace-embedding specialization**:
  `Papers.arxiv_2610_29466.lvg_score_sampling_thm`,
  `Papers.arxiv_2610_29466.lvg_score_sampling_isSubspaceEmbedding`,
  `Papers.arxiv_2610_29466.lvg_score_sampling_exact`.

## Source correspondence

- `latex_version.tex`, Subsection `\label{guar_sec}`,
  `\eqref{ass_variance}`,
  and `\label{lvg_score_sampling_thm}` (`arXiv:2610.29466v1`, lines 683–814).

## Formalization Notes

1. Because `\eqref{ass_variance}` in `arXiv:2610.29466v1` (line 692) substitutes the unscaled bound
   of `\label{lem_3}`, the displayed product inequality
   `max ((max_l α_l)(max_i ℓ̃_i), (max_l 1/α_l)(max_i ℓ̄_i)) ≤ μ / τ` does not imply
   `σ² ≤ μ / β + 1` in general (`Papers.arxiv_2610_29466.ass_variance_original_counterexample` in
   `GuaranteesCounterexamples.lean`); `Papers.arxiv_2610_29466.assVariance` formalizes the
   repaired envelope `max (max_l α_l, max_l (1/α_l)) ≤ μ / τ` (`α_i ≤ μ / τ` and
   `α'_i ≤ μ / τ` for all `i`), which holds automatically when `U_A = U_B`.
2. In `\label{general_thm}` (lines 704–716), absorbing `(1 + ε / 3)` into a universal constant in
   `r = Θ(μ log(2μ/δ) / (β ε²))` requires a bounded-tolerance condition such as `ε ≤ 1`
   (`Papers.arxiv_2610_29466.general_thm_unbounded_eps_counterexample`), while
   `general_thm_general_eps` retains the explicit `1 + ε / 3` factor for all `ε > 0`.
3. In `\label{lvg_score_sampling_thm}` (line 812), specializing `\label{general_thm}` to
   `U_B = U_A : Matrix (Fin N) (Fin d) ℝ` gives `μ = d`, so the required sample size is
   `r = Θ(d log(2d/δ) / (β ε²))` rather than the dimension-free `Θ(log(2/δ) / (β ε²))`
   (`Papers.arxiv_2610_29466.lvg_score_sampling_dim_free_counterexample`).
-/

public section

noncomputable section

namespace Papers.arxiv_2610_29466

open Finset Matrix MeasureTheory ProbabilityTheory Set
open scoped Matrix.Norms.L2Operator MatrixOrder

/-! ### Private Positivity and Measure-Theoretic Helpers -/

private lemma pos_dims_of_tauJointScore_pos {N L M : ℕ} {U_A : Matrix (Fin N) (Fin L) ℝ}
    {U_B : Matrix (Fin N) (Fin M) ℝ} (hτ : 0 < tauJointScore U_A U_B) :
    0 < N ∧ 0 < L ∧ 0 < M := by
  have hN : 0 < N := by
    by_contra h
    obtain rfl : N = 0 := Nat.eq_zero_of_not_pos h
    simp [tauJointScore_def] at hτ
  have hL : 0 < L := by
    by_contra h
    obtain rfl : L = 0 := Nat.eq_zero_of_not_pos h
    have h0 : tauJointScore U_A U_B = 0 := by
      rw [tauJointScore_def]
      exact Finset.sum_eq_zero fun i _ ↦ by simp [jointLeverageScore_def, leverageScore_def]
    linarith
  have hM : 0 < M := by
    by_contra h
    obtain rfl : M = 0 := Nat.eq_zero_of_not_pos h
    have h0 : tauJointScore U_A U_B = 0 := by
      rw [tauJointScore_def]
      exact Finset.sum_eq_zero fun i _ ↦ by simp [jointLeverageScore_def, leverageScore_def]
    linarith
  exact ⟨hN, hL, hM⟩

private lemma one_le_muDimBound_of_pos {L M : ℕ} (hL : 0 < L) (hM : 0 < M) :
    1 ≤ muDimBound L M := by
  rw [muDimBound_def]
  have hL1 : (1 : ℝ) ≤ (L : ℝ) := Nat.one_le_cast.mpr hL
  have hM1 : (1 : ℝ) ≤ (M : ℝ) := Nat.one_le_cast.mpr hM
  exact Real.one_le_sqrt.mpr (by nlinarith)

private lemma one_le_max_sqrt_div {L M : ℕ} (hL : 0 < L) (hM : 0 < M) :
    1 ≤ max (Real.sqrt ((L : ℝ) / (M : ℝ))) (Real.sqrt ((M : ℝ) / (L : ℝ))) := by
  have hLr : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL
  have hMr : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  rcases le_total M L with hML | hLM
  · refine le_trans ?_ (le_max_left _ _)
    exact Real.one_le_sqrt.mpr ((one_le_div hMr).mpr (Nat.cast_le.mpr hML))
  · refine le_trans ?_ (le_max_right _ _)
    exact Real.one_le_sqrt.mpr ((one_le_div hLr).mpr (Nat.cast_le.mpr hLM))

private lemma add_dim_mul_div_two_muDimBound_le {L M : ℕ} (hL : 0 < L) (hM : 0 < M) {δ : ℝ}
    (hδ : 0 ≤ δ) :
    ((L : ℝ) + (M : ℝ)) * (δ / (2 * muDimBound L M)) ≤
      δ * max (Real.sqrt ((L : ℝ) / (M : ℝ))) (Real.sqrt ((M : ℝ) / (L : ℝ))) := by
  have hLr : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL
  have hMr : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  have hμ : (0 : ℝ) < muDimBound L M := by
    rw [muDimBound_def]
    exact Real.sqrt_pos.mpr (mul_pos hLr hMr)
  rcases le_total M L with hML | hLM
  · have hLM_r : (M : ℝ) ≤ (L : ℝ) := Nat.cast_le.mpr hML
    have hsum : (L : ℝ) + (M : ℝ) ≤ 2 * (L : ℝ) := by linarith
    have hratio : (L : ℝ) / muDimBound L M = Real.sqrt ((L : ℝ) / (M : ℝ)) := by
      refine (sq_eq_sq₀ (div_nonneg hLr.le hμ.le) (Real.sqrt_nonneg _)).mp ?_
      rw [div_pow, muDimBound_def, Real.sq_sqrt (mul_nonneg hLr.le hMr.le),
        Real.sq_sqrt (div_nonneg hLr.le hMr.le)]
      field_simp [hLr.ne', hMr.ne']
    calc ((L : ℝ) + (M : ℝ)) * (δ / (2 * muDimBound L M))
        ≤ (2 * (L : ℝ)) * (δ / (2 * muDimBound L M)) :=
          mul_le_mul_of_nonneg_right hsum (by positivity)
      _ = δ * ((L : ℝ) / muDimBound L M) := by field_simp [hμ.ne']
      _ = δ * Real.sqrt ((L : ℝ) / (M : ℝ)) := by rw [hratio]
      _ ≤ δ * max (Real.sqrt ((L : ℝ) / (M : ℝ))) (Real.sqrt ((M : ℝ) / (L : ℝ))) :=
          mul_le_mul_of_nonneg_left (le_max_left _ _) hδ
  · have hML_r : (L : ℝ) ≤ (M : ℝ) := Nat.cast_le.mpr hLM
    have hsum : (L : ℝ) + (M : ℝ) ≤ 2 * (M : ℝ) := by linarith
    have hratio : (M : ℝ) / muDimBound L M = Real.sqrt ((M : ℝ) / (L : ℝ)) := by
      refine (sq_eq_sq₀ (div_nonneg hMr.le hμ.le) (Real.sqrt_nonneg _)).mp ?_
      rw [div_pow, muDimBound_def, Real.sq_sqrt (mul_nonneg hLr.le hMr.le),
        Real.sq_sqrt (div_nonneg hMr.le hLr.le)]
      field_simp [hLr.ne', hMr.ne']
    calc ((L : ℝ) + (M : ℝ)) * (δ / (2 * muDimBound L M))
        ≤ (2 * (M : ℝ)) * (δ / (2 * muDimBound L M)) :=
          mul_le_mul_of_nonneg_right hsum (by positivity)
      _ = δ * ((M : ℝ) / muDimBound L M) := by field_simp [hμ.ne']
      _ = δ * Real.sqrt ((M : ℝ) / (L : ℝ)) := by rw [hratio]
      _ ≤ δ * max (Real.sqrt ((L : ℝ) / (M : ℝ))) (Real.sqrt ((M : ℝ) / (L : ℝ))) :=
          mul_le_mul_of_nonneg_left (le_max_right _ _) hδ

private lemma integral_pi_eval_pmf {N m n r : ℕ} (pHat : PMF (Fin N))
    (g : Fin N → Matrix (Fin m) (Fin n) ℝ) (l : Fin r) :
    ∫ ω, g (ω l) ∂(Measure.pi fun _ : Fin r ↦ pHat.toMeasure) = ∫ i, g i ∂pHat.toMeasure := by
  have hmp := measurePreserving_eval (fun _ : Fin r ↦ pHat.toMeasure) l
  have hae : AEMeasurable (Function.eval l)
      (Measure.pi fun _ : Fin r ↦ pHat.toMeasure) :=
    (measurable_pi_apply l).aemeasurable
  exact (integral_map hae (measurable_of_finite g).aestronglyMeasurable).symm.trans
    (by rw [hmp.map_eq])

/-! ### 1. Repaired Variance Envelope Condition -/

section VarianceCondition

/-- Repaired variance-envelope condition requiring both directional leverage-score ratios
`alphaRatio U_A U_B i` and `alphaRatio U_B U_A i` to be bounded by
`muDimBound L M / tauJointScore U_A U_B` for every row index `i : Fin N`. -/
def assVariance {N L M : ℕ} (U_A : Matrix (Fin N) (Fin L) ℝ)
    (U_B : Matrix (Fin N) (Fin M) ℝ) : Prop :=
  ∀ i : Fin N,
    alphaRatio U_A U_B i ≤ muDimBound L M / tauJointScore U_A U_B ∧
      alphaRatio U_B U_A i ≤ muDimBound L M / tauJointScore U_A U_B

/-- Definitional expansion of `assVariance`. -/
theorem assVariance_def {N L M : ℕ} (U_A : Matrix (Fin N) (Fin L) ℝ)
    (U_B : Matrix (Fin N) (Fin M) ℝ) :
    assVariance U_A U_B ↔
      ∀ i : Fin N,
        alphaRatio U_A U_B i ≤ muDimBound L M / tauJointScore U_A U_B ∧
          alphaRatio U_B U_A i ≤ muDimBound L M / tauJointScore U_A U_B := by
  rfl

/-- Symmetry of `assVariance` under swapping `U_A` and `U_B`. -/
theorem assVariance_symm {N L M : ℕ} {U_A : Matrix (Fin N) (Fin L) ℝ}
    {U_B : Matrix (Fin N) (Fin M) ℝ} (h : assVariance U_A U_B) :
    assVariance U_B U_A := by
  intro i
  rw [muDimBound_comm M L, tauJointScore_comm U_B U_A]
  exact (h i).symm

/-- For `0 < N`, `assVariance U_A U_B` is equivalent to bounding the maximum of the two rowwise
suprema of `alphaRatio` by `muDimBound L M / tauJointScore U_A U_B`. -/
theorem assVariance_iff_max_sup' {N L M : ℕ} (hN : 0 < N)
    (U_A : Matrix (Fin N) (Fin L) ℝ) (U_B : Matrix (Fin N) (Fin M) ℝ) :
    let hne : (Finset.univ : Finset (Fin N)).Nonempty :=
      Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hN)
    assVariance U_A U_B ↔
      max (Finset.univ.sup' hne (alphaRatio U_A U_B))
          (Finset.univ.sup' hne (alphaRatio U_B U_A)) ≤
        muDimBound L M / tauJointScore U_A U_B := by
  intro hne
  rw [assVariance_def, max_le_iff, Finset.sup'_le_iff, Finset.sup'_le_iff]
  exact ⟨fun h ↦ ⟨fun i _ ↦ (h i).1, fun i _ ↦ (h i).2⟩,
    fun h i ↦ ⟨h.1 i (Finset.mem_univ i), h.2 i (Finset.mem_univ i)⟩⟩

/-- Self-pairing specialization: any matrix `U_A` with orthonormal columns (`U_Aᵀ * U_A = 1`) and
`0 < L` automatically satisfies `assVariance U_A U_A`. -/
theorem assVariance_self {N L : ℕ} {U_A : Matrix (Fin N) (Fin L) ℝ} (hUA : U_Aᵀ * U_A = 1)
    (hL : 0 < L) : assVariance U_A U_A := by
  have hLr : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hL.ne'
  intro i
  rw [muDimBound_self, tauJointScore_self hUA, div_self hLr]
  exact ⟨alphaRatio_self_le_one U_A i, alphaRatio_self_le_one U_A i⟩

/-- Under `assVariance U_A U_B`, both second-moment matrix norms `‖E[Xᵀ * X]‖` and `‖E[X * Xᵀ]‖`
of `jlsRandomVar` are bounded by `muDimBound L M / β + 1`. -/
theorem lem_variance_under_assVariance {N L M : ℕ} {U_A : Matrix (Fin N) (Fin L) ℝ}
    {U_B : Matrix (Fin N) (Fin M) ℝ} (hUA : U_Aᵀ * U_A = 1) (hUB : U_Bᵀ * U_B = 1)
    (hτ : 0 < tauJointScore U_A U_B) (pHat : PMF (Fin N)) {β : ℝ} (hβ : 0 < β)
    (hpHat : ∀ i, β * (jointLeveragePMF hτ i).toReal ≤ (pHat i).toReal)
    (hass : assVariance U_A U_B) :
    let X := jlsRandomVar U_A U_B (fun j ↦ (pHat j).toReal)
    ‖∫ i, (X i)ᵀ * (X i) ∂pHat.toMeasure‖ ≤ muDimBound L M / β + 1 ∧
      ‖∫ i, (X i) * (X i)ᵀ ∂pHat.toMeasure‖ ≤ muDimBound L M / β + 1 := by
  intro X
  obtain ⟨hN, _, _⟩ := pos_dims_of_tauJointScore_pos hτ
  have hsup := (assVariance_iff_max_sup' hN U_A U_B).mp hass
  have hphi_tilde : (phiTilde U_A U_B).lambdaMax ≤ muDimBound L M / tauJointScore U_A U_B :=
    (lambdaMax_phiTilde_le_sup hN hUB).trans ((le_max_left _ _).trans hsup)
  have hphi_bar : (phiBar U_A U_B).lambdaMax ≤ muDimBound L M / tauJointScore U_A U_B :=
    (lambdaMax_phiBar_le_sup hN hUA).trans ((le_max_right _ _).trans hsup)
  have hcancel : (tauJointScore U_A U_B / β) * (muDimBound L M / tauJointScore U_A U_B) =
      muDimBound L M / β := by
    field_simp [hτ.ne', hβ.ne']
  constructor
  · calc ‖∫ i, (X i)ᵀ * (X i) ∂pHat.toMeasure‖
        ≤ (tauJointScore U_A U_B / β) * (phiTilde U_A U_B).lambdaMax + 1 :=
          lem_2_right hUA hUB hτ pHat hβ hpHat
      _ ≤ (tauJointScore U_A U_B / β) * (muDimBound L M / tauJointScore U_A U_B) + 1 := by
          gcongr
      _ = muDimBound L M / β + 1 := by rw [hcancel]
  · calc ‖∫ i, (X i) * (X i)ᵀ ∂pHat.toMeasure‖
        ≤ (tauJointScore U_A U_B / β) * (phiBar U_A U_B).lambdaMax + 1 :=
          lem_2_left hUA hUB hτ pHat hβ hpHat
      _ ≤ (tauJointScore U_A U_B / β) * (muDimBound L M / tauJointScore U_A U_B) + 1 := by
          gcongr
      _ = muDimBound L M / β + 1 := by rw [hcancel]

end VarianceCondition

/-! ### 2. Main Spectral AMM Concentration Guarantee -/

section GeneralTheorem

/-- **Spectral AMM concentration guarantee for arbitrary tolerance `ε > 0`**: if
`assVariance U_A U_B` holds and
`4 * (1 + ε / 3) * muDimBound L M * Real.log (2 * muDimBound L M / δ) / (β * ε ^ 2) ≤ r`, then
`jlsSketch` satisfies `spAmmChar U_A U_B · ε` with probability at least
`1 - δ * max (√(L / M)) (√(M / L))`. -/
theorem general_thm_general_eps {N L M r : ℕ} {U_A : Matrix (Fin N) (Fin L) ℝ}
    {U_B : Matrix (Fin N) (Fin M) ℝ} (hUA : U_Aᵀ * U_A = 1) (hUB : U_Bᵀ * U_B = 1)
    (hτ : 0 < tauJointScore U_A U_B) (pHat : PMF (Fin N)) {β δ ε : ℝ} (hβ : 0 < β)
    (hpHat : ∀ i, β * (jointLeveragePMF hτ i).toReal ≤ (pHat i).toReal)
    (hass : assVariance U_A U_B) (hδ : 0 < δ) (hε : 0 < ε)
    (hr : 4 * (1 + ε / 3) * muDimBound L M * Real.log (2 * muDimBound L M / δ) /
      (β * ε ^ 2) ≤ (r : ℝ)) :
    1 - δ * max (Real.sqrt ((L : ℝ) / (M : ℝ))) (Real.sqrt ((M : ℝ) / (L : ℝ))) ≤
      (Measure.pi fun _ : Fin r ↦ pHat.toMeasure).real
        {ω | spAmmChar U_A U_B (jlsSketch (fun i ↦ (pHat i).toReal) ω) ε} := by
  obtain ⟨_, hL, hM⟩ := pos_dims_of_tauJointScore_pos hτ
  have hμ1 : 1 ≤ muDimBound L M := one_le_muDimBound_of_pos hL hM
  let κ : ℝ := max (Real.sqrt ((L : ℝ) / (M : ℝ))) (Real.sqrt ((M : ℝ) / (L : ℝ)))
  have hκ1 : 1 ≤ κ := one_le_max_sqrt_div hL hM
  by_cases htriv : 1 ≤ δ * κ
  · exact le_trans (by linarith) measureReal_nonneg
  · have hδκ_lt : δ * κ < 1 := lt_of_not_ge htriv
    have hδ_lt_one : δ < 1 := by nlinarith
    have hquot_gt_one : 1 < 2 * muDimBound L M / δ :=
      (one_lt_div hδ).mpr (by linarith)
    have hlog_pos : 0 < Real.log (2 * muDimBound L M / δ) := Real.log_pos hquot_gt_one
    have hr_pos_real : (0 : ℝ) < (r : ℝ) := lt_of_lt_of_le (by positivity) hr
    have hr_pos : 0 < r := Nat.cast_pos.mp hr_pos_real
    let p : Fin N → ℝ := fun i ↦ (pHat i).toReal
    have hp_nn : ∀ i, 0 ≤ p i := fun _ ↦ ENNReal.toReal_nonneg
    let μ_pi : Measure (Fin r → Fin N) := Measure.pi fun _ : Fin r ↦ pHat.toMeasure
    let Y : Fin N → Matrix (Fin L) (Fin M) ℝ := jlsRandomVar U_A U_B p
    let X : Fin r → (Fin r → Fin N) → Matrix (Fin L) (Fin M) ℝ := fun l ω ↦ Y (ω l)
    let σ_sq : ℝ := muDimBound L M / β + 1
    have hσ_pos : 0 < σ_sq := by positivity
    have hX_ind : iIndepFun X μ_pi :=
      (iIndepFun_pi (X := fun _ : Fin r ↦ (id : Fin N → Fin N))
        (fun _ ↦ aemeasurable_id)).comp (fun _ ↦ Y) (fun _ ↦ measurable_of_finite Y)
    have hX_meas (l : Fin r) : AEMeasurable (X l) μ_pi :=
      (measurable_of_finite (X l)).aemeasurable
    have hX_mean (l : Fin r) : ∫ ω, X l ω ∂μ_pi = 0 := by
      rw [integral_pi_eval_pmf pHat Y l]
      exact lem_1_mean hτ pHat hβ hpHat
    have hX_bdd (l : Fin r) : ∀ᵐ ω ∂μ_pi, ‖X l ω‖ ≤ σ_sq :=
      Filter.Eventually.of_forall fun ω ↦
        (lem_1_norm hUA hUB hτ pHat hβ hpHat (ω l)).trans_eq (add_comm _ _)
    obtain ⟨hV_right, hV_left⟩ := lem_variance_under_assVariance hUA hUB hτ pHat hβ hpHat hass
    have hV₁ (l : Fin r) : ‖∫ ω, (X l ω)ᵀ * X l ω ∂μ_pi‖ ≤ σ_sq := by
      rw [integral_pi_eval_pmf pHat (fun i ↦ (Y i)ᵀ * Y i) l]
      exact hV_right
    have hV₂ (l : Fin r) : ‖∫ ω, X l ω * (X l ω)ᵀ ∂μ_pi‖ ≤ σ_sq := by
      rw [integral_pi_eval_pmf pHat (fun i ↦ Y i * (Y i)ᵀ) l]
      exact hV_left
    have htail := bern_ineq hX_ind hX_meas hX_mean hσ_pos.le hσ_pos.le hε hX_bdd hV₁ hV₂
    have hβ_le_one : β ≤ 1 := beta_le_one_of_le_jointLeveragePMF hτ hpHat
    have hdenom_le :
        σ_sq + σ_sq * ε / 3 ≤ 2 * muDimBound L M * (1 + ε / 3) / β := by
      have hσ_le : σ_sq ≤ 2 * muDimBound L M / β := by
        dsimp only [σ_sq]
        have hsum_le : muDimBound L M + β ≤ 2 * muDimBound L M := by linarith
        calc muDimBound L M / β + 1 = (muDimBound L M + β) / β := by field_simp [hβ.ne']
          _ ≤ 2 * muDimBound L M / β := div_le_div_of_nonneg_right hsum_le hβ.le
      calc σ_sq + σ_sq * ε / 3 = σ_sq * (1 + ε / 3) := by ring
        _ ≤ (2 * muDimBound L M / β) * (1 + ε / 3) :=
            mul_le_mul_of_nonneg_right hσ_le (by positivity)
        _ = 2 * muDimBound L M * (1 + ε / 3) / β := by ring
    have hdenom_pos : 0 < σ_sq + σ_sq * ε / 3 := by positivity
    have hlog_le_exp_arg :
        Real.log (2 * muDimBound L M / δ) ≤
          ((r : ℝ) * ε ^ 2 / 2) / (σ_sq + σ_sq * ε / 3) := by
      have h1 : Real.log (2 * muDimBound L M / δ) ≤
          ((r : ℝ) * ε ^ 2 / 2) / (2 * muDimBound L M * (1 + ε / 3) / β) := by
        have hpos_c : 0 < 4 * (1 + ε / 3) * muDimBound L M := by positivity
        have hm := (div_le_iff₀ (mul_pos hβ (sq_pos_of_pos hε))).mp hr
        have hm' := (le_div_iff₀' hpos_c).mpr hm
        refine hm'.trans_eq ?_
        field_simp [hβ.ne', hε.ne', (show (0 : ℝ) < muDimBound L M by linarith).ne',
          (show (0 : ℝ) < 1 + ε / 3 by positivity).ne']
        ring
      exact h1.trans (div_le_div_of_nonneg_left (by positivity) hdenom_pos hdenom_le)
    have hexp_le :
        Real.exp (-(r : ℝ) * ε ^ 2 / 2 / (σ_sq + σ_sq * ε / 3)) ≤
          δ / (2 * muDimBound L M) := by
      have hneg : -(r : ℝ) * ε ^ 2 / 2 / (σ_sq + σ_sq * ε / 3) ≤
          -Real.log (2 * muDimBound L M / δ) := by
        rw [show -(r : ℝ) * ε ^ 2 / 2 / (σ_sq + σ_sq * ε / 3) =
          -(((r : ℝ) * ε ^ 2 / 2) / (σ_sq + σ_sq * ε / 3)) by ring]
        exact neg_le_neg hlog_le_exp_arg
      calc Real.exp (-(r : ℝ) * ε ^ 2 / 2 / (σ_sq + σ_sq * ε / 3))
          ≤ Real.exp (-Real.log (2 * muDimBound L M / δ)) := Real.exp_le_exp.mpr hneg
        _ = (2 * muDimBound L M / δ)⁻¹ := by
            rw [Real.exp_neg, Real.exp_log (by linarith)]
        _ = δ / (2 * muDimBound L M) := inv_div _ _
    have hfail_le :
        μ_pi.real {ω | ε < ‖(r : ℝ)⁻¹ • ∑ l : Fin r, X l ω‖} ≤ δ * κ := by
      calc μ_pi.real {ω | ε < ‖(r : ℝ)⁻¹ • ∑ l : Fin r, X l ω‖}
          ≤ ((L : ℝ) + (M : ℝ)) * Real.exp (-(r : ℝ) * ε ^ 2 / 2 / (σ_sq + σ_sq * ε / 3)) :=
            htail
        _ ≤ ((L : ℝ) + (M : ℝ)) * (δ / (2 * muDimBound L M)) :=
            mul_le_mul_of_nonneg_left hexp_le (by positivity)
        _ ≤ δ * κ := add_dim_mul_div_two_muDimBound_le hL hM hδ.le
    have hcompl :
        {ω | spAmmChar U_A U_B (jlsSketch p ω) ε} =
          {ω | ε < ‖(r : ℝ)⁻¹ • ∑ l : Fin r, X l ω‖}ᶜ := by
      ext ω
      simp only [mem_ofPred_eq, mem_compl_iff, spAmmChar_iff, not_lt,
        avg_jlsRandomVar_eq_gram_diff hr_pos U_A U_B hp_nn ω, X, Y]
    change 1 - δ * κ ≤ μ_pi.real {ω | spAmmChar U_A U_B (jlsSketch p ω) ε}
    rw [hcompl, measureReal_compl MeasurableSet.of_discrete, probReal_univ]
    linarith

/-- **Main spectral AMM concentration guarantee**: for `0 < ε ≤ 1`, `0 < δ`,
`assVariance U_A U_B`, and
`(16 / 3) * muDimBound L M * Real.log (2 * muDimBound L M / δ) / (β * ε ^ 2) ≤ r`, the
row-subsampling sketching matrix `jlsSketch` satisfies `spAmmChar U_A U_B · ε` with probability at
least `1 - δ * max (√(L / M)) (√(M / L))`. -/
theorem general_thm {N L M r : ℕ} {U_A : Matrix (Fin N) (Fin L) ℝ}
    {U_B : Matrix (Fin N) (Fin M) ℝ} (hUA : U_Aᵀ * U_A = 1) (hUB : U_Bᵀ * U_B = 1)
    (hτ : 0 < tauJointScore U_A U_B) (pHat : PMF (Fin N)) {β δ ε : ℝ} (hβ : 0 < β)
    (hpHat : ∀ i, β * (jointLeveragePMF hτ i).toReal ≤ (pHat i).toReal)
    (hass : assVariance U_A U_B) (hδ : 0 < δ) (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hr : (16 / 3) * muDimBound L M * Real.log (2 * muDimBound L M / δ) /
      (β * ε ^ 2) ≤ (r : ℝ)) :
    1 - δ * max (Real.sqrt ((L : ℝ) / (M : ℝ))) (Real.sqrt ((M : ℝ) / (L : ℝ))) ≤
      (Measure.pi fun _ : Fin r ↦ pHat.toMeasure).real
        {ω | spAmmChar U_A U_B (jlsSketch (fun i ↦ (pHat i).toReal) ω) ε} := by
  obtain ⟨_, hL, hM⟩ := pos_dims_of_tauJointScore_pos hτ
  have hμ1 : 1 ≤ muDimBound L M := one_le_muDimBound_of_pos hL hM
  have hκ1 : 1 ≤ max (Real.sqrt ((L : ℝ) / (M : ℝ))) (Real.sqrt ((M : ℝ) / (L : ℝ))) :=
    one_le_max_sqrt_div hL hM
  by_cases hδ_big : 2 * muDimBound L M < δ
  · have h1 : 1 < δ * max (Real.sqrt ((L : ℝ) / (M : ℝ))) (Real.sqrt ((M : ℝ) / (L : ℝ))) := by
      nlinarith
    exact le_trans (by linarith) measureReal_nonneg
  · have hquot_ge : 1 ≤ 2 * muDimBound L M / δ :=
      (one_le_div hδ).mpr (not_lt.mp hδ_big)
    have hlog_nn : 0 ≤ Real.log (2 * muDimBound L M / δ) := Real.log_nonneg hquot_ge
    have hr_gen :
        4 * (1 + ε / 3) * muDimBound L M * Real.log (2 * muDimBound L M / δ) /
          (β * ε ^ 2) ≤ (r : ℝ) := by
      refine le_trans ?_ hr
      refine div_le_div_of_nonneg_right ?_ (by positivity)
      have h4 : 4 * (1 + ε / 3) ≤ 16 / 3 := by linarith
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right h4 (muDimBound_nonneg L M)) hlog_nn
    exact general_thm_general_eps hUA hUB hτ pHat hβ hpHat hass hδ hε hr_gen

/-- Exact-distribution specialization of `general_thm` (`β = 1`, `jlsProductMeasure hτ r`). -/
theorem general_thm_exact {N L M r : ℕ} {U_A : Matrix (Fin N) (Fin L) ℝ}
    {U_B : Matrix (Fin N) (Fin M) ℝ} (hUA : U_Aᵀ * U_A = 1) (hUB : U_Bᵀ * U_B = 1)
    (hτ : 0 < tauJointScore U_A U_B) (hass : assVariance U_A U_B) {δ ε : ℝ}
    (hδ : 0 < δ) (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hr : (16 / 3) * muDimBound L M * Real.log (2 * muDimBound L M / δ) / ε ^ 2 ≤ (r : ℝ)) :
    1 - δ * max (Real.sqrt ((L : ℝ) / (M : ℝ))) (Real.sqrt ((M : ℝ) / (L : ℝ))) ≤
      (jlsProductMeasure hτ r).real
        {ω | spAmmChar U_A U_B (jlsSketch (fun i ↦ (jointLeveragePMF hτ i).toReal) ω) ε} := by
  rw [jlsProductMeasure_def]
  exact general_thm hUA hUB hτ (jointLeveragePMF hτ) zero_lt_one (fun i ↦ by simp)
    hass hδ hε hε1 (by simpa only [one_mul] using hr)

end GeneralTheorem

/-! ### 3. Matrix-Product Spectral Error Bounds -/

section MainProductBounds

private lemma jlsEstimator_error_eq_zero_of_mul_norm_eq_zero {N L M r : ℕ}
    {A : Matrix (Fin N) (Fin L) ℝ} {B : Matrix (Fin N) (Fin M) ℝ}
    (h0 : ‖A‖ * ‖B‖ = 0) (p : Fin N → ℝ) (ω : Fin r → Fin N) :
    Aᵀ * B - jlsEstimator A B p ω = 0 := by
  rcases mul_eq_zero.mp h0 with hA | hB
  · rw [norm_eq_zero.mp hA, jlsEstimator_def]
    simp
  · rw [norm_eq_zero.mp hB, jlsEstimator_def]
    simp

private lemma max_sqrt_div_eq_left_of_le {L M : ℕ} (hM : 0 < M) (hML : M ≤ L) :
    max (Real.sqrt ((L : ℝ) / (M : ℝ))) (Real.sqrt ((M : ℝ) / (L : ℝ))) =
      Real.sqrt ((L : ℝ) / (M : ℝ)) := by
  have hMr : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  have hML_r : (M : ℝ) ≤ (L : ℝ) := Nat.cast_le.mpr hML
  have hLr : (0 : ℝ) < (L : ℝ) := lt_of_lt_of_le hMr hML_r
  refine max_eq_left (Real.sqrt_le_sqrt ?_)
  have h1 : (M : ℝ) / (L : ℝ) ≤ 1 := (div_le_one hLr).mpr hML_r
  have h2 : 1 ≤ (L : ℝ) / (M : ℝ) := (one_le_div hMr).mpr hML_r
  exact h1.trans h2

/-- **Matrix-product spectral error guarantee for arbitrary `ε_tilde > 0`** (including degenerate
`A = 0` or `B = 0`): for `M ≤ L` and compact SVDs `D_A`, `D_B` satisfying `assVariance D_A.U D_B.U`,
`jlsEstimator` approximates `Aᵀ * B` within operator norm `ε_tilde` with probability at least
`1 - δ * √(L / M)`. -/
theorem prop_main_thm_general_eps {N L M r : ℕ} {A : Matrix (Fin N) (Fin L) ℝ}
    {B : Matrix (Fin N) (Fin M) ℝ} {D_A : CompactSVD N L L} {D_B : CompactSVD N M M}
    (hDA : D_A.IsCompactSVD A) (hDB : D_B.IsCompactSVD B) (hML : M ≤ L)
    (hτ : 0 < tauJointScore D_A.U D_B.U) (hass : assVariance D_A.U D_B.U)
    (pHat : PMF (Fin N)) {β δ ε_tilde : ℝ} (hβ : 0 < β)
    (hpHat : ∀ i, β * (jointLeveragePMF hτ i).toReal ≤ (pHat i).toReal)
    (hδ : 0 < δ) (hε_tilde : 0 < ε_tilde)
    (hr : 4 * (‖A‖ * ‖B‖ + ε_tilde / 3) * (‖A‖ * ‖B‖) * muDimBound L M *
      Real.log (2 * muDimBound L M / δ) / (β * ε_tilde ^ 2) ≤ (r : ℝ)) :
    1 - δ * Real.sqrt ((L : ℝ) / (M : ℝ)) ≤
      (Measure.pi fun _ : Fin r ↦ pHat.toMeasure).real
        {ω | ‖Aᵀ * B - jlsEstimator A B (fun i ↦ (pHat i).toReal) ω‖ ≤ ε_tilde} := by
  obtain ⟨_, hL, hM⟩ := pos_dims_of_tauJointScore_pos hτ
  let p : Fin N → ℝ := fun i ↦ (pHat i).toReal
  let μ_pi : Measure (Fin r → Fin N) := Measure.pi fun _ : Fin r ↦ pHat.toMeasure
  by_cases hAB0 : ‖A‖ * ‖B‖ = 0
  · have huniv : {ω : Fin r → Fin N | ‖Aᵀ * B - jlsEstimator A B p ω‖ ≤ ε_tilde} = Set.univ := by
      ext ω
      simp [jlsEstimator_error_eq_zero_of_mul_norm_eq_zero hAB0 p ω, hε_tilde.le]
    change 1 - δ * Real.sqrt ((L : ℝ) / (M : ℝ)) ≤
      μ_pi.real {ω | ‖Aᵀ * B - jlsEstimator A B p ω‖ ≤ ε_tilde}
    rw [huniv, probReal_univ]
    have hnn : 0 ≤ δ * Real.sqrt ((L : ℝ) / (M : ℝ)) := by positivity
    linarith
  · have hAB_pos : 0 < ‖A‖ * ‖B‖ :=
      lt_of_le_of_ne (mul_nonneg (norm_nonneg A) (norm_nonneg B)) (Ne.symm hAB0)
    let ε : ℝ := ε_tilde / (‖A‖ * ‖B‖)
    have hε : 0 < ε := div_pos hε_tilde hAB_pos
    have hUA : D_A.Uᵀ * D_A.U = 1 := ((CompactSVD.isCompactSVD_iff D_A A).mp hDA).1
    have hUB : D_B.Uᵀ * D_B.U = 1 := ((CompactSVD.isCompactSVD_iff D_B B).mp hDB).1
    have hAnz : ‖A‖ ≠ 0 := left_ne_zero_of_mul hAB0
    have hBnz : ‖B‖ ≠ 0 := right_ne_zero_of_mul hAB0
    have hr_eps :
        4 * (1 + ε / 3) * muDimBound L M * Real.log (2 * muDimBound L M / δ) /
          (β * ε ^ 2) ≤ (r : ℝ) := by
      refine le_of_eq_of_le ?_ hr
      dsimp only [ε]
      field_simp [hAnz, hBnz, hβ.ne', hε_tilde.ne']
    have hgen := general_thm_general_eps hUA hUB hτ pHat hβ hpHat hass hδ hε hr_eps
    rw [max_sqrt_div_eq_left_of_le hM hML] at hgen
    refine hgen.trans (measureReal_mono fun ω hω ↦ ?_)
    simp only [mem_ofPred_eq] at hω ⊢
    rw [jlsEstimator_def]
    calc ‖Aᵀ * B - (jlsSketch (fun i ↦ (pHat i).toReal) ω * A)ᵀ *
            (jlsSketch (fun i ↦ (pHat i).toReal) ω * B)‖
        ≤ ε * ‖A‖ * ‖B‖ := lem_error hDA hDB hω
      _ = ε_tilde := by
          dsimp only [ε]
          field_simp [hAB_pos.ne']

/-- **Matrix-product spectral error guarantee (sharp `1 / β` form)**: for `M ≤ L`,
`0 < ε_tilde ≤ ‖A‖ * ‖B‖`, `assVariance D_A.U D_B.U`, and
`(16 / 3) * muDimBound L M * Real.log (2 * muDimBound L M / δ) * (‖A‖ * ‖B‖) ^ 2 /
  (β * ε_tilde ^ 2) ≤ r`,
`jlsEstimator` satisfies `‖Aᵀ * B - jlsEstimator A B p ω‖ ≤ ε_tilde` with probability at least
`1 - δ * √(L / M)`. -/
theorem prop_main_thm {N L M r : ℕ} {A : Matrix (Fin N) (Fin L) ℝ}
    {B : Matrix (Fin N) (Fin M) ℝ} {D_A : CompactSVD N L L} {D_B : CompactSVD N M M}
    (hDA : D_A.IsCompactSVD A) (hDB : D_B.IsCompactSVD B) (hML : M ≤ L)
    (hτ : 0 < tauJointScore D_A.U D_B.U) (hass : assVariance D_A.U D_B.U)
    (pHat : PMF (Fin N)) {β δ ε_tilde : ℝ} (hβ : 0 < β)
    (hpHat : ∀ i, β * (jointLeveragePMF hτ i).toReal ≤ (pHat i).toReal)
    (hδ : 0 < δ) (hε_tilde : 0 < ε_tilde) (hε_le : ε_tilde ≤ ‖A‖ * ‖B‖)
    (hr : (16 / 3) * muDimBound L M * Real.log (2 * muDimBound L M / δ) * (‖A‖ * ‖B‖) ^ 2 /
      (β * ε_tilde ^ 2) ≤ (r : ℝ)) :
    1 - δ * Real.sqrt ((L : ℝ) / (M : ℝ)) ≤
      (Measure.pi fun _ : Fin r ↦ pHat.toMeasure).real
        {ω | ‖Aᵀ * B - jlsEstimator A B (fun i ↦ (pHat i).toReal) ω‖ ≤ ε_tilde} := by
  obtain ⟨_, hL, hM⟩ := pos_dims_of_tauJointScore_pos hτ
  have hμ1 : 1 ≤ muDimBound L M := one_le_muDimBound_of_pos hL hM
  have hsqrt1 : 1 ≤ Real.sqrt ((L : ℝ) / (M : ℝ)) := by
    rw [← max_sqrt_div_eq_left_of_le hM hML]
    exact one_le_max_sqrt_div hL hM
  by_cases hδ_big : 2 * muDimBound L M < δ
  · have h1 : 1 < δ * Real.sqrt ((L : ℝ) / (M : ℝ)) := by nlinarith
    exact le_trans (by linarith) measureReal_nonneg
  · have hlog_nn : 0 ≤ Real.log (2 * muDimBound L M / δ) :=
      Real.log_nonneg ((one_le_div hδ).mpr (not_lt.mp hδ_big))
    have hr_gen :
        4 * (‖A‖ * ‖B‖ + ε_tilde / 3) * (‖A‖ * ‖B‖) * muDimBound L M *
          Real.log (2 * muDimBound L M / δ) / (β * ε_tilde ^ 2) ≤ (r : ℝ) := by
      refine le_trans ?_ hr
      refine div_le_div_of_nonneg_right ?_ (by positivity)
      have hfactor : 4 * (‖A‖ * ‖B‖ + ε_tilde / 3) * (‖A‖ * ‖B‖) ≤
          (16 / 3) * (‖A‖ * ‖B‖) ^ 2 := by
        nlinarith [mul_nonneg (norm_nonneg A) (norm_nonneg B)]
      calc 4 * (‖A‖ * ‖B‖ + ε_tilde / 3) * (‖A‖ * ‖B‖) * muDimBound L M *
            Real.log (2 * muDimBound L M / δ)
          = (4 * (‖A‖ * ‖B‖ + ε_tilde / 3) * (‖A‖ * ‖B‖)) *
              (muDimBound L M * Real.log (2 * muDimBound L M / δ)) := by ring
        _ ≤ ((16 / 3) * (‖A‖ * ‖B‖) ^ 2) *
              (muDimBound L M * Real.log (2 * muDimBound L M / δ)) :=
            mul_le_mul_of_nonneg_right hfactor (mul_nonneg (muDimBound_nonneg L M) hlog_nn)
        _ = (16 / 3) * muDimBound L M * Real.log (2 * muDimBound L M / δ) *
              (‖A‖ * ‖B‖) ^ 2 := by ring
    exact prop_main_thm_general_eps hDA hDB hML hτ hass pHat hβ hpHat hδ hε_tilde hr_gen

/-- **Matrix-product spectral error guarantee (`1 / β²` display form)**: deduced from
`prop_main_thm` via `β ≤ 1`. -/
theorem prop_main_thm_sq {N L M r : ℕ} {A : Matrix (Fin N) (Fin L) ℝ}
    {B : Matrix (Fin N) (Fin M) ℝ} {D_A : CompactSVD N L L} {D_B : CompactSVD N M M}
    (hDA : D_A.IsCompactSVD A) (hDB : D_B.IsCompactSVD B) (hML : M ≤ L)
    (hτ : 0 < tauJointScore D_A.U D_B.U) (hass : assVariance D_A.U D_B.U)
    (pHat : PMF (Fin N)) {β δ ε_tilde : ℝ} (hβ : 0 < β)
    (hpHat : ∀ i, β * (jointLeveragePMF hτ i).toReal ≤ (pHat i).toReal)
    (hδ : 0 < δ) (hε_tilde : 0 < ε_tilde) (hε_le : ε_tilde ≤ ‖A‖ * ‖B‖)
    (hr : (16 / 3) * muDimBound L M * Real.log (2 * muDimBound L M / δ) *
      ((‖A‖ * ‖B‖) / (β * ε_tilde)) ^ 2 ≤ (r : ℝ)) :
    1 - δ * Real.sqrt ((L : ℝ) / (M : ℝ)) ≤
      (Measure.pi fun _ : Fin r ↦ pHat.toMeasure).real
        {ω | ‖Aᵀ * B - jlsEstimator A B (fun i ↦ (pHat i).toReal) ω‖ ≤ ε_tilde} := by
  obtain ⟨_, hL, hM⟩ := pos_dims_of_tauJointScore_pos hτ
  have hμ1 : 1 ≤ muDimBound L M := one_le_muDimBound_of_pos hL hM
  have hsqrt1 : 1 ≤ Real.sqrt ((L : ℝ) / (M : ℝ)) := by
    rw [← max_sqrt_div_eq_left_of_le hM hML]
    exact one_le_max_sqrt_div hL hM
  by_cases hδ_big : 2 * muDimBound L M < δ
  · have h1 : 1 < δ * Real.sqrt ((L : ℝ) / (M : ℝ)) := by nlinarith
    exact le_trans (by linarith) measureReal_nonneg
  · have hlog_nn : 0 ≤ Real.log (2 * muDimBound L M / δ) :=
      Real.log_nonneg ((one_le_div hδ).mpr (not_lt.mp hδ_big))
    have hβ_le_one : β ≤ 1 := beta_le_one_of_le_jointLeveragePMF hτ hpHat
    have hβ_sq : β ^ 2 ≤ β := by nlinarith
    have hr_lin :
        (16 / 3) * muDimBound L M * Real.log (2 * muDimBound L M / δ) * (‖A‖ * ‖B‖) ^ 2 /
          (β * ε_tilde ^ 2) ≤ (r : ℝ) := by
      refine le_trans ?_ hr
      rw [div_pow, mul_pow β ε_tilde, mul_div_assoc']
      refine div_le_div_of_nonneg_left ?_ (by positivity)
        (mul_le_mul_of_nonneg_right hβ_sq (sq_nonneg ε_tilde))
      exact mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (muDimBound_nonneg L M)) hlog_nn)
        (sq_nonneg _)
    exact prop_main_thm hDA hDB hML hτ hass pHat hβ hpHat hδ hε_tilde hε_le hr_lin

/-- Canonical thin-SVD specialization of `prop_main_thm` for tall matrices `L ≤ N` and `M ≤ N`. -/
theorem prop_main_thm_canonicalThinSVD {N L M r : ℕ} (hLN : L ≤ N) (hMN : M ≤ N) (hML : M ≤ L)
    (A : Matrix (Fin N) (Fin L) ℝ) (B : Matrix (Fin N) (Fin M) ℝ)
    (hτ : 0 < tauJointScore ((canonicalThinSVD A).castRank (min_eq_right hLN)).U
      ((canonicalThinSVD B).castRank (min_eq_right hMN)).U)
    (hass : assVariance ((canonicalThinSVD A).castRank (min_eq_right hLN)).U
      ((canonicalThinSVD B).castRank (min_eq_right hMN)).U)
    (pHat : PMF (Fin N)) {β δ ε_tilde : ℝ} (hβ : 0 < β)
    (hpHat : ∀ i, β * (jointLeveragePMF hτ i).toReal ≤ (pHat i).toReal)
    (hδ : 0 < δ) (hε_tilde : 0 < ε_tilde) (hε_le : ε_tilde ≤ ‖A‖ * ‖B‖)
    (hr : (16 / 3) * muDimBound L M * Real.log (2 * muDimBound L M / δ) * (‖A‖ * ‖B‖) ^ 2 /
      (β * ε_tilde ^ 2) ≤ (r : ℝ)) :
    1 - δ * Real.sqrt ((L : ℝ) / (M : ℝ)) ≤
      (Measure.pi fun _ : Fin r ↦ pHat.toMeasure).real
        {ω | ‖Aᵀ * B - jlsEstimator A B (fun i ↦ (pHat i).toReal) ω‖ ≤ ε_tilde} :=
  prop_main_thm
    ((isOrderedThinSVD_canonicalThinSVD A).1.castRank (min_eq_right hLN))
    ((isOrderedThinSVD_canonicalThinSVD B).1.castRank (min_eq_right hMN))
    hML hτ hass pHat hβ hpHat hδ hε_tilde hε_le hr

/-- **Exact joint-leverage-score AMM corollary**: specialization of `prop_main_thm` to exact
`jointLeveragePMF hτ` (`β = 1`, `jlsProductMeasure hτ r`). -/
theorem cor_main_thm {N L M r : ℕ} {A : Matrix (Fin N) (Fin L) ℝ}
    {B : Matrix (Fin N) (Fin M) ℝ} {D_A : CompactSVD N L L} {D_B : CompactSVD N M M}
    (hDA : D_A.IsCompactSVD A) (hDB : D_B.IsCompactSVD B) (hML : M ≤ L)
    (hτ : 0 < tauJointScore D_A.U D_B.U) (hass : assVariance D_A.U D_B.U)
    {δ ε_tilde : ℝ} (hδ : 0 < δ) (hε_tilde : 0 < ε_tilde) (hε_le : ε_tilde ≤ ‖A‖ * ‖B‖)
    (hr : (16 / 3) * muDimBound L M * Real.log (2 * muDimBound L M / δ) * (‖A‖ * ‖B‖) ^ 2 /
      ε_tilde ^ 2 ≤ (r : ℝ)) :
    1 - δ * Real.sqrt ((L : ℝ) / (M : ℝ)) ≤
      (jlsProductMeasure hτ r).real
        {ω | ‖Aᵀ * B - jlsEstimator A B (fun i ↦ (jointLeveragePMF hτ i).toReal) ω‖ ≤
          ε_tilde} := by
  rw [jlsProductMeasure_def]
  exact prop_main_thm hDA hDB hML hτ hass (jointLeveragePMF hτ) zero_lt_one (fun i ↦ by simp)
    hδ hε_tilde hε_le (by simpa only [one_mul] using hr)

/-- Canonical thin-SVD specialization of `cor_main_thm` for tall matrices `L ≤ N` and `M ≤ N`. -/
theorem cor_main_thm_canonicalThinSVD {N L M r : ℕ} (hLN : L ≤ N) (hMN : M ≤ N) (hML : M ≤ L)
    (A : Matrix (Fin N) (Fin L) ℝ) (B : Matrix (Fin N) (Fin M) ℝ)
    (hτ : 0 < tauJointScore ((canonicalThinSVD A).castRank (min_eq_right hLN)).U
      ((canonicalThinSVD B).castRank (min_eq_right hMN)).U)
    (hass : assVariance ((canonicalThinSVD A).castRank (min_eq_right hLN)).U
      ((canonicalThinSVD B).castRank (min_eq_right hMN)).U)
    {δ ε_tilde : ℝ} (hδ : 0 < δ) (hε_tilde : 0 < ε_tilde) (hε_le : ε_tilde ≤ ‖A‖ * ‖B‖)
    (hr : (16 / 3) * muDimBound L M * Real.log (2 * muDimBound L M / δ) * (‖A‖ * ‖B‖) ^ 2 /
      ε_tilde ^ 2 ≤ (r : ℝ)) :
    1 - δ * Real.sqrt ((L : ℝ) / (M : ℝ)) ≤
      (jlsProductMeasure hτ r).real
        {ω | ‖Aᵀ * B - jlsEstimator A B (fun i ↦ (jointLeveragePMF hτ i).toReal) ω‖ ≤
          ε_tilde} :=
  cor_main_thm
    ((isOrderedThinSVD_canonicalThinSVD A).1.castRank (min_eq_right hLN))
    ((isOrderedThinSVD_canonicalThinSVD B).1.castRank (min_eq_right hMN))
    hML hτ hass hδ hε_tilde hε_le hr

end MainProductBounds

/-! ### 4. Repaired Leverage-Score Subspace-Embedding Theorem -/

section LeverageScoreSampling

/-- **Repaired approximate leverage-score sampling guarantee**: for an orthonormal-column basis
`U : Matrix (Fin N) (Fin d) ℝ` (`Uᵀ * U = 1`, `0 < d`), any approximate sampling PMF `pHat`
satisfying `β * (leverageScore U i / d) ≤ (pHat i).toReal`, `0 < ε ≤ 1`, `0 < δ`, and
`(16 / 3) * d * Real.log (2 * d / δ) / (β * ε ^ 2) ≤ r`, the subsampling sketch
`rowSubsampleSketch` satisfies `‖1 - (S * U)ᵀ * (S * U)‖ ≤ ε` with probability at least `1 - δ`
(with `assVariance U U` discharged automatically). -/
theorem lvg_score_sampling_thm {N d r : ℕ} {U : Matrix (Fin N) (Fin d) ℝ} (hU : Uᵀ * U = 1)
    (hd : 0 < d) (pHat : PMF (Fin N)) {β δ ε : ℝ} (hβ : 0 < β)
    (hpHat : ∀ i, β * (leverageScore U i / (d : ℝ)) ≤ (pHat i).toReal)
    (hδ : 0 < δ) (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hr : (16 / 3) * (d : ℝ) * Real.log (2 * (d : ℝ) / δ) / (β * ε ^ 2) ≤ (r : ℝ)) :
    1 - δ ≤
      (Measure.pi fun _ : Fin r ↦ pHat.toMeasure).real
        {ω | ‖1 - (rowSubsampleSketch (𝕜 := ℝ) (fun i ↦ (pHat i).toReal) ω * U)ᵀ *
          (rowSubsampleSketch (𝕜 := ℝ) (fun i ↦ (pHat i).toReal) ω * U)‖ ≤ ε} := by
  have hdr : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have hτ : 0 < tauJointScore U U := by
    rw [tauJointScore_self hU]
    exact hdr
  have hass : assVariance U U := assVariance_self hU hd
  have hpHat_jls : ∀ i, β * (jointLeveragePMF hτ i).toReal ≤ (pHat i).toReal := by
    intro i
    rw [jointLeveragePMF_toReal, tauJointScore_self hU, jointLeverageScore_def, ← sq,
      Real.sqrt_sq (leverageScore_nonneg U i)]
    exact hpHat i
  have hr_mu :
      (16 / 3) * muDimBound d d * Real.log (2 * muDimBound d d / δ) / (β * ε ^ 2) ≤ (r : ℝ) := by
    simpa only [muDimBound_self] using hr
  have hgen := general_thm hU hU hτ pHat hβ hpHat_jls hass hδ hε hε1 hr_mu
  have hmax : max (Real.sqrt ((d : ℝ) / (d : ℝ))) (Real.sqrt ((d : ℝ) / (d : ℝ))) = 1 := by
    rw [max_self, div_self hdr.ne', Real.sqrt_one]
  rw [hmax, mul_one] at hgen
  refine hgen.trans (measureReal_mono fun ω hω ↦ ?_)
  simpa only [spAmmChar_iff, hU, jlsSketch_def] using hω

/-- **Subspace-embedding corollary of `lvg_score_sampling_thm`**: when `0 < ε < 1` and
`range A ≤ range U`, `rowSubsampleSketch` is an `ε`-subspace embedding
(`Matrix.IsSubspaceEmbedding`) for `range A` with probability at least `1 - δ`. -/
theorem lvg_score_sampling_isSubspaceEmbedding {N d K r : ℕ} {U : Matrix (Fin N) (Fin d) ℝ}
    {A : Matrix (Fin N) (Fin K) ℝ} (hU : Uᵀ * U = 1)
    (hAU : LinearMap.range A.toEuclideanLin ≤ LinearMap.range U.toEuclideanLin)
    (hd : 0 < d) (pHat : PMF (Fin N)) {β δ ε : ℝ} (hβ : 0 < β)
    (hpHat : ∀ i, β * (leverageScore U i / (d : ℝ)) ≤ (pHat i).toReal)
    (hδ : 0 < δ) (hε : 0 < ε) (hε1 : ε < 1)
    (hr : (16 / 3) * (d : ℝ) * Real.log (2 * (d : ℝ) / δ) / (β * ε ^ 2) ≤ (r : ℝ)) :
    1 - δ ≤
      (Measure.pi fun _ : Fin r ↦ pHat.toMeasure).real
        {ω | (rowSubsampleSketch (𝕜 := ℝ) (fun i ↦ (pHat i).toReal) ω).IsSubspaceEmbedding
          (LinearMap.range A.toEuclideanLin) ε} :=
  (lvg_score_sampling_thm hU hd pHat hβ hpHat hδ hε hε1.le hr).trans
    (measureReal_mono fun _ hω ↦ isSubspaceEmbedding_iff_l2_opNorm_gram hU hAU hε.le hε1 hω)

/-- Exact leverage-score specialization of `lvg_score_sampling_isSubspaceEmbedding` on canonical
`Matrix.leverageScoreProductMeasure`. -/
theorem lvg_score_sampling_exact {N d K r : ℕ} [Nonempty (Fin d)] {U : Matrix (Fin N) (Fin d) ℝ}
    {A : Matrix (Fin N) (Fin K) ℝ} (hU : Uᵀ * U = 1)
    (hAU : LinearMap.range A.toEuclideanLin ≤ LinearMap.range U.toEuclideanLin)
    {δ ε : ℝ} (hδ : 0 < δ) (hε : 0 < ε) (hε1 : ε < 1)
    (hr : (16 / 3) * (d : ℝ) * Real.log (2 * (d : ℝ) / δ) / ε ^ 2 ≤ (r : ℝ)) :
    let hU' : Uᴴ * U = 1 := by simpa only [conjTranspose_eq_transpose_of_trivial] using hU
    1 - δ ≤
      (leverageScoreProductMeasure hU' r).real
        {ω | (rowSubsampleSketch (𝕜 := ℝ) (fun i ↦ (leverageScorePMF hU' i).toReal) ω
          ).IsSubspaceEmbedding (LinearMap.range A.toEuclideanLin) ε} := by
  intro hU'
  have hd : 0 < d := Fin.pos_iff_nonempty.mpr ‹Nonempty (Fin d)›
  rw [leverageScoreProductMeasure_def]
  exact lvg_score_sampling_isSubspaceEmbedding hU hAU hd (leverageScorePMF hU') zero_lt_one
    (fun i ↦ by
      rw [one_mul, leverageScorePMF_apply, Fintype.card_fin,
        ENNReal.toReal_ofReal (div_nonneg (leverageScore_nonneg U i) (Nat.cast_nonneg d))])
    hδ hε hε1 (by simpa only [one_mul] using hr)

end LeverageScoreSampling

end Papers.arxiv_2610_29466

end
