/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiarong Deng, Liu Chang, Quanshun Yang,
   "Single-Chord Augmentation of Weighted Cycles for Algebraic Connectivity and Network
   Coherence", arXiv:2605.24479, https://arxiv.org/abs/2605.24479. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
public import Papers.arxiv_2605_24479.AntipodalModeSuppression
public import Papers.arxiv_2605_24479.Defs
public import Papers.arxiv_2605_24479.RandomDiscrepancy
public import Papers.arxiv_2605_24479.RankOneSpectral

import Mathlib.Analysis.Matrix.PosDef
import Mathlib.MeasureTheory.Measure.Dirac.Basic
import Mathlib.MeasureTheory.Measure.Dirac.Def
import Papers.arxiv_2605_24479.CycleModeBridge
import Papers.arxiv_2605_24479.ResistanceKirchhoff
import Papers.arxiv_2605_24479.SinusoidalModes

/-!
# Near-Optimal Deterministic and High-Probability Chord Selection on Weighted Cycles

Formalization of Sections 4.3–4.4 and Appendix A.3 (`lem:beta1_lower_disc`, `lem:beta_ratio_disc`,
`lem:verify_abstract_chord`, `thm:main_optimal_disc`, `cor:main_optimal_disc_ratio`, and
`thm:main_optimal_random`) of Jiarong Deng, Liu Chang, and Quanshun Yang, *Single-Chord
Augmentation of Weighted Cycles for Algebraic Connectivity and Network Coherence*, under standard
Lean axioms.

## Main declarations (in `Papers.«arxiv-2605.24479»`)

- **Antipodal modal jump & suppression**: `beta1_lower_disc`, `beta_ratio_disc`,
  `verify_abstract_chord`.
- **Main deterministic & ratio optimality**: `main_optimal_disc`, `cor_main_optimal_disc_ratio`.
- **High-probability i.i.d. bounded-conductance optimality**: `main_optimal_random`.
- **Joint non-vacuity witnesses**: `exists_deterministic_and_random_selection_witness`,
  `exists_ratio_nondegeneracy_witness_fin4`.

## Source correspondence

Corresponds to `Manuscript_0521.tex`:
- Appendix A.3 (`\label{lem:beta1_lower_disc}`, `\eqref{eq:beta1_lower_disc}`,
  `\eqref{eq:beta1_comparison_pair}`): `beta1_lower_disc`.
- Appendix A.3 (`\label{lem:beta_ratio_disc}`, `\eqref{eq:beta_ratio_disc}`): `beta_ratio_disc`.
- Appendix A.3 (`\label{lem:verify_abstract_chord}`, `\eqref{eq:eps_zn}`, `\eqref{eq:verify_first}`,
  `\eqref{eq:verify_second}`, `\eqref{eq:verify_dominance}`): `verify_abstract_chord`.
- Section 4.3 (`\label{thm:main_optimal_disc}`, `\eqref{eq:main_optimal_disc_gamma}`,
  `\eqref{eq:main_optimal_disc_additive}`, `\eqref{eq:main_optimal_disc_additive_native}`):
  `main_optimal_disc`.
- Section 4.3 (`\label{cor:main_optimal_disc_ratio}`, `\eqref{eq:ratio_nondegenerate}`,
  `\eqref{eq:main_optimal_disc_ratio}`, `\eqref{eq:main_optimal_disc_ratio_native}`):
  `cor_main_optimal_disc_ratio`.
- Section 4.4 (`\label{thm:main_optimal_random}`, `\eqref{eq:main_random_additive}`,
  `\eqref{eq:main_random_additive_native}`): `main_optimal_random`.
-/

public section

open ElectricalNetwork Filter MeasureTheory ProbabilityTheory Set
open scoped Matrix ENNReal

namespace Papers.arxiv_2605_24479

/-! ### 1. Eigenbasis Helpers and Higher-Mode Resistance Bound -/

section Helpers

private lemma symm_dotProduct_mulVec {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.IsHermitian)
    (x y : Fin n → ℝ) : x ⬝ᵥ M.mulVec y = M.mulVec x ⬝ᵥ y := by
  have hT : Mᵀ = M := by simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hM.eq
  rw [Matrix.dotProduct_mulVec, ← Matrix.vecMul_transpose]; conv_lhs => rw [← hT]

private lemma eigenvector_dotProduct_eq_zero {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : M.IsHermitian) {μ lam : ℝ} (hne : lam ≠ μ) {u v : Fin n → ℝ}
    (hu : M *ᵥ u = lam • u) (hv : M *ᵥ v = μ • v) : u ⬝ᵥ v = 0 := by
  have hbal : lam * (u ⬝ᵥ v) = μ * (u ⬝ᵥ v) := by
    calc lam * (u ⬝ᵥ v) = (M *ᵥ u) ⬝ᵥ v := by rw [hu, smul_dotProduct, smul_eq_mul]
      _ = u ⬝ᵥ (M *ᵥ v) := (symm_dotProduct_mulVec hM u v).symm
      _ = μ * (u ⬝ᵥ v) := by rw [hv, dotProduct_smul, smul_eq_mul]
  exact (mul_eq_zero.mp (by linarith : (lam - μ) * (u ⬝ᵥ v) = 0)).resolve_left
    (sub_ne_zero.mpr hne)

private lemma higherModeTail_le_effRes {n : ℕ} (hn : 4 ≤ n) {N : ResistorNetwork (Fin n)}
    (hconn : N.Connected) (p q : Fin n) {u : Fin n → Fin n → ℝ}
    (hu_orth : ∀ i j : Fin n, u i ⬝ᵥ u j = if i = j then 1 else 0)
    (hu_eig : ∀ k : Fin n, N.laplacianMatrix *ᵥ u k = eigInc N.laplacianMatrix k.val • u k) :
    higherModeTail (fun k : Fin n ↦ eigInc N.laplacianMatrix k.val) u p q ≤
      effRes N.laplacianMatrix p q := by
  rw [higherModeTail_def, effRes_eq_sum_eigenbasis (by omega) hconn p q hu_orth hu_eig]
  simp_rw [← modalBeta_eq_dotProduct_unitDemand]
  refine Finset.sum_le_sum_of_subset_of_nonneg (fun k hk ↦ ?_) fun k hk _ ↦ ?_
  · rw [Finset.mem_filter] at hk ⊢; exact ⟨hk.1, by omega⟩
  · rw [Finset.mem_filter] at hk
    exact div_nonneg (sq_nonneg _) (eigInc_pos_of_connected hconn hk.2 k.isLt).le

private lemma weightedCycle_effRes_le_div_four {n : ℕ} (hn : 3 ≤ n) {κ : ℝ} {c : Fin n → ℝ}
    (hc : IsBoundedConductance κ c) (p q : Fin n) :
    effRes (weightedCycleNetwork hn c hc.pos).laplacianMatrix p q ≤ (n : ℝ) / 4 := by
  by_cases hpq : p = q
  · subst hpq; simp only [effRes_self]; positivity
  · rw [weightedCycle_effRes_eq_arcRes hn c hc.pos p q]
    have hsum := arcResA_add_arcResB c hpq
    have hA_nn := directedArcRes_nonneg hc.pos p q
    have hB_nn := directedArcRes_nonneg hc.pos q p
    have hS_pos := totalRes_pos (by omega) hc.pos
    have hAB : 4 * (arcResA c p q * arcResB c p q) ≤ totalRes c ^ 2 := by
      rw [← hsum]; nlinarith [sq_nonneg (arcResA c p q - arcResB c p q)]
    have hR_le : arcResA c p q * arcResB c p q / totalRes c ≤ totalRes c / 4 := by
      rw [div_le_div_iff₀ hS_pos (by norm_num)]; linarith
    exact hR_le.trans (div_le_div_of_nonneg_right hc.totalRes_bounds.2 (by norm_num))

private lemma exists_orthonormal_eigenbasis_extending_pair {n : ℕ} (hn : 4 ≤ n)
    {N : ResistorNetwork (Fin n)} (hconn : N.Connected) {u₁ u₂ : Fin n → ℝ}
    (hu₁_eig : N.laplacianMatrix *ᵥ u₁ = algConn N.laplacianMatrix • u₁)
    (hu₁_norm : u₁ ⬝ᵥ u₁ = 1) (hu₁_sum : ∑ i : Fin n, u₁ i = 0)
    (hu₂_eig : N.laplacianMatrix *ᵥ u₂ = eigInc N.laplacianMatrix 2 • u₂)
    (hu₂_norm : u₂ ⬝ᵥ u₂ = 1) (hu₂_sum : ∑ i : Fin n, u₂ i = 0) (hu₂_orth : u₂ ⬝ᵥ u₁ = 0)
    (h23 : eigInc N.laplacianMatrix 2 < eigInc N.laplacianMatrix 3) :
    ∃ u : Fin n → Fin n → ℝ,
      u ⟨1, by omega⟩ = u₁ ∧ u ⟨2, by omega⟩ = u₂ ∧
      (∀ i j : Fin n, u i ⬝ᵥ u j = if i = j then 1 else 0) ∧
      (∀ k : Fin n, N.laplacianMatrix *ᵥ u k = eigInc N.laplacianMatrix k.val • u k) := by
  let L := N.laplacianMatrix; have hL := N.isHermitian_laplacianMatrix
  let b := ascEigenvectorBasis hL
  let u : Fin n → Fin n → ℝ := fun k ↦
    if k.val = 1 then u₁ else if k.val = 2 then u₂ else (b k).ofLp
  have hu1 : u ⟨1, by omega⟩ = u₁ := by simp [u]
  have hu2 : u ⟨2, by omega⟩ = u₂ := by simp [u]
  have hu₁_zero : (b ⟨0, by omega⟩).ofLp ⬝ᵥ u₁ = 0 :=
    (ascBasis_zero_dotProduct_iff_sum_eq_zero (by omega) hconn u₁).mpr hu₁_sum
  have hu₂_zero : (b ⟨0, by omega⟩).ofLp ⬝ᵥ u₂ = 0 :=
    (ascBasis_zero_dotProduct_iff_sum_eq_zero (by omega) hconn u₂).mpr hu₂_sum
  have hu_bk {k : Fin n} (hk3 : 3 ≤ k.val) :
      (b k).ofLp ⬝ᵥ u₁ = 0 ∧ (b k).ofLp ⬝ᵥ u₂ = 0 := by
    have hk_ge : eigInc L 3 ≤ eigInc L k.val := eigInc_mono hL hk3 k.isLt
    have h12 : eigInc L 1 ≤ eigInc L 2 := eigInc_mono hL (by omega) (by omega)
    refine ⟨eigenvector_dotProduct_eq_zero hL (by linarith) (mulVec_ascEigenvectorBasis hL k)
        (by simpa [algConn_def] using hu₁_eig),
      eigenvector_dotProduct_eq_zero hL (by linarith) (mulVec_ascEigenvectorBasis hL k) hu₂_eig⟩
  have horth1 {k : Fin n} (hk1 : k.val ≠ 1) (hk2 : k.val ≠ 2) : (b k).ofLp ⬝ᵥ u₁ = 0 := by
    have := k.isLt
    rcases (by omega : k.val = 0 ∨ 3 ≤ k.val) with hk0 | hk3
    · have hk_eq : k = ⟨0, by omega⟩ := Fin.ext hk0
      rw [hk_eq]; exact hu₁_zero
    · exact (hu_bk hk3).1
  have horth2 {k : Fin n} (hk1 : k.val ≠ 1) (hk2 : k.val ≠ 2) : (b k).ofLp ⬝ᵥ u₂ = 0 := by
    have := k.isLt
    rcases (by omega : k.val = 0 ∨ 3 ≤ k.val) with hk0 | hk3
    · have hk_eq : k = ⟨0, by omega⟩ := Fin.ext hk0
      rw [hk_eq]; exact hu₂_zero
    · exact (hu_bk hk3).2
  have horth : ∀ i j : Fin n, u i ⬝ᵥ u j = if i = j then 1 else 0 := fun i j ↦ by
    have hb_dot (x y : Fin n) : (b x).ofLp ⬝ᵥ (b y).ofLp = if x = y then 1 else 0 :=
      dotProduct_ascEigenvectorBasis hL x y
    have hu_apply_one {k : Fin n} (hk : k.val = 1) : u k = u₁ := by simp [u, hk]
    have hu_apply_two {k : Fin n} (hk : k.val = 2) : u k = u₂ := by simp [u, hk]
    have hu_apply_other {k : Fin n} (hk1 : k.val ≠ 1) (hk2 : k.val ≠ 2) :
        u k = (b k).ofLp := by simp [u, hk1, hk2]
    by_cases hi1 : i.val = 1 <;> by_cases hj1 : j.val = 1
    · have hij : i = j := Fin.ext (hi1.trans hj1.symm)
      rw [hu_apply_one hi1, hu_apply_one hj1, hu₁_norm]; simp [hij]
    · by_cases hj2 : j.val = 2
      · have hij : i ≠ j := fun h ↦ hj1 (by simp [← h, hi1])
        rw [hu_apply_one hi1, hu_apply_two hj2, dotProduct_comm, hu₂_orth]; simp [hij]
      · have hij : i ≠ j := fun h ↦ hj1 (by simp [← h, hi1])
        rw [hu_apply_one hi1, hu_apply_other hj1 hj2, dotProduct_comm, horth1 hj1 hj2]
        simp [hij]
    · by_cases hi2 : i.val = 2
      · have hij : i ≠ j := fun h ↦ hi1 (by simp [h, hj1])
        rw [hu_apply_two hi2, hu_apply_one hj1, hu₂_orth]; simp [hij]
      · have hij : i ≠ j := fun h ↦ hi1 (by simp [h, hj1])
        rw [hu_apply_other hi1 hi2, hu_apply_one hj1, horth1 hi1 hi2]; simp [hij]
    · by_cases hi2 : i.val = 2 <;> by_cases hj2 : j.val = 2
      · have hij : i = j := Fin.ext (hi2.trans hj2.symm)
        rw [hu_apply_two hi2, hu_apply_two hj2, hu₂_norm]; simp [hij]
      · have hij : i ≠ j := fun h ↦ hj2 (by simp [← h, hi2])
        rw [hu_apply_two hi2, hu_apply_other hj1 hj2, dotProduct_comm, horth2 hj1 hj2]
        simp [hij]
      · have hij : i ≠ j := fun h ↦ hi2 (by simp [h, hj2])
        rw [hu_apply_other hi1 hi2, hu_apply_two hj2, horth2 hi1 hi2]; simp [hij]
      · rw [hu_apply_other hi1 hi2, hu_apply_other hj1 hj2]; exact hb_dot i j
  have heig : ∀ k : Fin n, L *ᵥ u k = eigInc L k.val • u k := fun k ↦ by
    dsimp [u]; split_ifs with hk1 hk2
    · rw [hk1, ← algConn_def]; exact hu₁_eig
    · rw [hk2]; exact hu₂_eig
    · exact mulVec_ascEigenvectorBasis hL k
  exact ⟨u, hu1, hu2, horth, heig⟩

end Helpers

/-! ### 2. Antipodal Jump Lower Bound, Suppression, and Verification Package -/

section AntipodalVerification

/-- **Lemma (`lem:beta1_lower_disc`, `\eqref{eq:beta1_lower_disc}`, `eq:beta1_comparison_pair`)**:
for bounded cycle conductances `1 ≤ c_i ≤ κ` and sufficiently small discrepancy `discParam c ≤ δ₀`,
`4 ≤ n`, `nearAntipodalChords c ζ` is nonempty and consists of admissible chords, some
comparison pair `(pStar, qStar)` achieves near-maximal first-mode jump, and every maximizer
`(pHat, qHat)` over `nearAntipodalChords c ζ` satisfies `(u₁ pHat - u₁ qHat)² ≥ c_κ / n`. -/
theorem beta1_lower_disc (κ : ℝ) :
    ∃ δ₀ > 0, ∃ c_κ > 0, ∃ C_κ > 0,
      ∀ {n : ℕ} (hn : 3 ≤ n) {c : Fin n → ℝ} (hc : IsBoundedConductance κ c),
        discParam c ≤ δ₀ → ∀ {ζ : ℝ}, maxEdgeRes c ≤ ζ → ζ ≤ totalRes c / 8 →
        let L := (weightedCycleNetwork hn c hc.pos).laplacianMatrix
        ∀ u₁ : Fin n → ℝ, L *ᵥ u₁ = algConn L • u₁ → u₁ ⬝ᵥ u₁ = 1 → ∑ i : Fin n, u₁ i = 0 →
        4 ≤ n ∧
        (nearAntipodalChords c ζ).Nonempty ∧
        (∀ pq ∈ nearAntipodalChords c ζ, s(pq.1, pq.2) ∈ admissibleChords n) ∧
        (∃ pStar qStar : Fin n, (pStar, qStar) ∈ nearAntipodalChords c ζ ∧
          2 * Real.sqrt (2 / (n : ℝ)) *
              (1 - C_κ * ((ζ / totalRes c) ^ 2 + Real.sqrt (discParam c))) ≤
            |u₁ pStar - u₁ qStar|) ∧
        (∀ pHat qHat : Fin n, (pHat, qHat) ∈ nearAntipodalChords c ζ →
          (∀ pq ∈ nearAntipodalChords c ζ, |u₁ pq.1 - u₁ pq.2| ≤ |u₁ pHat - u₁ qHat|) →
          c_κ / (n : ℝ) ≤ (u₁ pHat - u₁ qHat) ^ 2) := by
  obtain ⟨δ_sin, hδ_sin, C_sin, hC_sin, hsin⟩ := fiedler_vector_nearly_sinusoidal κ
  obtain ⟨δ₁, hδ₁, c_β, hcβ, C_β, hCβ, hbeta⟩ :=
    exists_comparison_pair_and_beta1_lower_of_sin_approx hC_sin.le
  refine ⟨min sinTestThreshold (min δ_sin δ₁),
    lt_min sinTestThreshold_pos (lt_min hδ_sin hδ₁), c_β, hcβ, C_β, hCβ, ?_⟩
  intro n hn c hc hδ ζ hζ_lo hζ_hi L u₁ hu₁_eig hu₁_norm hu₁_sum
  let _ : NeZero n := ⟨by omega⟩
  have hδ_test := hδ.trans (min_le_left _ _)
  have hδ_sin' := hδ.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hδ₁' := hδ.trans ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨φ, σ, hσ, hu₁_sup⟩ := (hsin hn hc hδ_sin').2 u₁ hu₁_eig hu₁_norm hu₁_sum
  have hb := hbeta hc.pos hδ₁' hζ_lo hζ_hi φ σ hσ u₁ hu₁_sup
  exact ⟨four_le_of_discParam_le hn hc.pos hδ_test,
    nearAntipodalChords_nonempty hc.pos hζ_lo,
    fun pq hpq ↦ (mem_admissibleChords_of_nearAntipodal_interval hc.pos hζ_lo hζ_hi hpq).1,
    hb.1, hb.2⟩

/-- **Lemma (`lem:beta_ratio_disc`, `\eqref{eq:beta_ratio_disc}`)**:
under small discrepancy `discParam c ≤ δ₀`, for any unit Fiedler vector `u₁`, there exists an
orthogonal unit second eigenvector `u₂` of `eigInc L 2` such that every maximizer
`(pHat, qHat) ∈ nearAntipodalChords c ζ` of `|u₁ p - u₁ q|` satisfies
`(u₂ pHat - u₂ qHat)² / (u₁ pHat - u₁ qHat)² ≤ C_κ * ((ζ / totalRes c)² + √(discParam c))`. -/
theorem beta_ratio_disc (κ : ℝ) :
    ∃ δ₀ > 0, ∃ C_κ > 0,
      ∀ {n : ℕ} (hn : 3 ≤ n) {c : Fin n → ℝ} (hc : IsBoundedConductance κ c),
        discParam c ≤ δ₀ → ∀ {ζ : ℝ}, maxEdgeRes c ≤ ζ → ζ ≤ totalRes c / 8 →
        let L := (weightedCycleNetwork hn c hc.pos).laplacianMatrix
        ∀ u₁ : Fin n → ℝ, L *ᵥ u₁ = algConn L • u₁ → u₁ ⬝ᵥ u₁ = 1 → ∑ i : Fin n, u₁ i = 0 →
        ∃ u₂ : Fin n → ℝ, L *ᵥ u₂ = eigInc L 2 • u₂ ∧ u₂ ⬝ᵥ u₂ = 1 ∧
          ∑ i : Fin n, u₂ i = 0 ∧ u₂ ⬝ᵥ u₁ = 0 ∧
          ∀ pHat qHat : Fin n, (pHat, qHat) ∈ nearAntipodalChords c ζ →
            (∀ pq ∈ nearAntipodalChords c ζ, |u₁ pq.1 - u₁ pq.2| ≤ |u₁ pHat - u₁ qHat|) →
            (u₂ pHat - u₂ qHat) ^ 2 ≤
              C_κ * ((ζ / totalRes c) ^ 2 + Real.sqrt (discParam c)) * (u₁ pHat - u₁ qHat) ^ 2 ∧
            (u₂ pHat - u₂ qHat) ^ 2 / (u₁ pHat - u₁ qHat) ^ 2 ≤
              C_κ * ((ζ / totalRes c) ^ 2 + Real.sqrt (discParam c)) := by
  obtain ⟨δ_sin, hδ_sin, C_sin, hC_sin, hsin⟩ := fiedler_vector_nearly_sinusoidal κ
  obtain ⟨δ_cos, hδ_cos, C_cos, hC_cos, hcos⟩ := second_mode_nearly_cosine κ
  obtain ⟨δ₂, hδ₂, C_rat, hCrat, hrat⟩ :=
    beta_ratio_le_of_sin_cos_approx hC_sin.le (C_cos * (1 + C_sin))
  refine ⟨min δ_sin (min δ_cos δ₂), lt_min hδ_sin (lt_min hδ_cos hδ₂), C_rat, hCrat, ?_⟩
  intro n hn c hc hδ ζ hζ_lo hζ_hi L u₁ hu₁_eig hu₁_norm hu₁_sum
  let _ : NeZero n := ⟨by omega⟩
  have hδ_sin' := hδ.trans (min_le_left _ _)
  have hδ_cos' := hδ.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hδ₂' := hδ.trans ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨φ, σ, hσ, hu₁_sup⟩ := (hsin hn hc hδ_sin').2 u₁ hu₁_eig hu₁_norm hu₁_sum
  obtain ⟨u₂, τ, hu₂_eig, hu₂_norm, hu₂_sum, hu₂_orth, hτ, hu₂_sup⟩ :=
    (hcos hn hc hδ_cos').2 u₁ φ σ C_sin hu₁_eig hu₁_norm hu₁_sum hC_sin.le hσ hu₁_sup
  refine ⟨u₂, hu₂_eig, hu₂_norm, hu₂_sum, hu₂_orth, fun pHat qHat hpHat hmax ↦ ?_⟩
  exact hrat hc.pos hδ₂' hζ_lo hζ_hi φ σ τ hσ hτ u₁ u₂ hu₁_sup hu₂_sup pHat qHat hpHat hmax

/-- **Lemma (`lem:verify_abstract_chord`, `\eqref{eq:eps_zn}`, `\eqref{eq:verify_first}`,
`\eqref{eq:verify_second}`, `\eqref{eq:verify_dominance}`)**:
under `IsBoundedConductance κ c`, `IsNativeChordScale C_w c w`, and small discrepancy
`discParam c ≤ δ₀`, every maximizer `(pHat, qHat) ∈ nearAntipodalChords c ζ` (`r_max ≤ ζ ≤ S / 8`)
is an admissible chord whose completed eigenbasis `u` (`u 1 = u₁`) satisfies all hypotheses of
`two_mode_secular_comparison` with `ε = C_κ * ((ζ / totalRes c)² + √(discParam c))`. -/
theorem verify_abstract_chord (κ C_w : ℝ) (hCw : 0 < C_w) :
    ∃ δ₀ > 0, ∃ n₀ : ℕ, 4 ≤ n₀ ∧ ∃ ρ₀ ∈ Ioo (0 : ℝ) 1, ∃ L_κ > 0, ∃ c_κ > 0,
      ∃ A_κ > 0, ∃ w₀ > 0, ∃ C_κ > 0, ∃ θ₀ ∈ Ioo (0 : ℝ) 1,
        ∀ {n : ℕ}, n₀ ≤ n → ∀ {c : Fin n → ℝ} {w ζ : ℝ}
          (hc : IsBoundedConductance κ c) (_hw : IsNativeChordScale C_w c w),
          discParam c ≤ δ₀ → maxEdgeRes c ≤ ζ → ζ ≤ totalRes c / 8 →
          ∀ hn : 3 ≤ n,
          let N := weightedCycleNetwork hn c hc.pos
          let L := N.laplacianMatrix
          ∀ u₁ : Fin n → ℝ, L *ᵥ u₁ = algConn L • u₁ → u₁ ⬝ᵥ u₁ = 1 → ∑ i : Fin n, u₁ i = 0 →
          ∀ pHat qHat : Fin n, (pHat, qHat) ∈ nearAntipodalChords c ζ →
            (∀ pq ∈ nearAntipodalChords c ζ, |u₁ pq.1 - u₁ pq.2| ≤ |u₁ pHat - u₁ qHat|) →
            ∃ u : Fin n → Fin n → ℝ,
              u ⟨1, by omega⟩ = u₁ ∧
              (∀ i j : Fin n, u i ⬝ᵥ u j = if i = j then 1 else 0) ∧
              (∀ k : Fin n, L *ᵥ u k = eigInc L k.val • u k) ∧
              s(pHat, qHat) ∈ admissibleChords n ∧
              eigInc L 2 ≤ ρ₀ * eigInc L 3 ∧
              eigInc L 2 ≤ L_κ / (n : ℝ) ^ 2 ∧
              c_κ / (n : ℝ) ≤ modalBeta u pHat qHat ⟨1, by omega⟩ ^ 2 ∧
              higherModeTail (fun k : Fin n ↦ eigInc L k.val) u pHat qHat ≤ A_κ * (n : ℝ) ∧
              w₀ ≤ w ∧
              modalBeta u pHat qHat ⟨2, by omega⟩ ^ 2 ≤
                (C_κ * ((ζ / totalRes c) ^ 2 + Real.sqrt (discParam c))) *
                  modalBeta u pHat qHat ⟨1, by omega⟩ ^ 2 ∧
              spectralGap L * (w⁻¹ +
                  higherModeTail (fun k : Fin n ↦ eigInc L k.val) u pHat qHat / (1 - ρ₀)) ≤
                θ₀ * modalBeta u pHat qHat ⟨1, by omega⟩ ^ 2 := by
  obtain ⟨δ_loc, hδ_loc, C_loc, hC_loc, ρ₀, hρ₀, L_κ, hL_κ, hloc⟩ := spectral_localization κ
  obtain ⟨δ_b1, hδ_b1, c_κ, hc_κ, _, _, hb1⟩ := beta1_lower_disc κ
  obtain ⟨δ_rat, hδ_rat, C_κ, hC_κ, hrat⟩ := beta_ratio_disc κ
  let M_dom : ℝ := C_loc * (C_w + (1 - ρ₀)⁻¹ / 4)
  have h1ρ : 0 < 1 - ρ₀ := sub_pos.mpr hρ₀.2
  have hM_pos : 0 < M_dom := by positivity
  let δ_dom : ℝ := (1 / 2) * c_κ / M_dom
  have hδ_dom : 0 < δ_dom := by positivity
  refine ⟨min δ_dom (min δ_loc (min δ_b1 δ_rat)),
    lt_min hδ_dom (lt_min hδ_loc (lt_min hδ_b1 hδ_rat)), 4, le_rfl, ρ₀, hρ₀, L_κ, hL_κ,
    c_κ, hc_κ, 1, one_pos, 1 / C_w, one_div_pos.mpr hCw, C_κ, hC_κ, 1 / 2,
    ⟨by norm_num, by norm_num⟩, ?_⟩
  intro n hn4 c w ζ hc hw hδ hζ_lo hζ_hi hn3 N L u₁ hu₁_eig hu₁_norm hu₁_sum pHat qHat
    hpHat hmax
  have hδ_dom' := hδ.trans (min_le_left _ _)
  have hδ_loc' := hδ.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hδ_b1' := hδ.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hδ_rat' := hδ.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  obtain ⟨_, _, _, _, _, _, hgap12_le, h23_gap, h2_Lk⟩ := hloc hn3 hc hδ_loc'
  have hb1_res := hb1 hn3 hc hδ_b1' hζ_lo hζ_hi u₁ hu₁_eig hu₁_norm hu₁_sum
  obtain ⟨u₂, hu₂_eig, hu₂_norm, hu₂_sum, hu₂_orth, hrat_res⟩ :=
    hrat hn3 hc hδ_rat' hζ_lo hζ_hi u₁ hu₁_eig hu₁_norm hu₁_sum
  have hconn := weightedCycleNetwork_connected hn3 c hc.pos
  have h2_pos : 0 < eigInc L 2 := eigInc_pos_of_connected hconn (by omega) (by omega)
  have h23_strict : eigInc L 2 < eigInc L 3 := by
    have h3_pos : 0 < eigInc L 3 := eigInc_pos_of_connected hconn (by omega) (by omega)
    nlinarith [hρ₀.2]
  obtain ⟨u, hu1, hu2, hu_orth, hu_eig⟩ := exists_orthonormal_eigenbasis_extending_pair
    hn4 hconn hu₁_eig hu₁_norm hu₁_sum hu₂_eig hu₂_norm hu₂_sum hu₂_orth h23_strict
  have hbeta1_eq : modalBeta u pHat qHat ⟨1, by omega⟩ = u₁ pHat - u₁ qHat := by
    rw [modalBeta_def, hu1]
  have hbeta2_eq : modalBeta u pHat qHat ⟨2, by omega⟩ = u₂ pHat - u₂ qHat := by
    rw [modalBeta_def, hu2]
  have hT3_le_n4 : higherModeTail (fun k : Fin n ↦ eigInc L k.val) u pHat qHat ≤ (n : ℝ) / 4 :=
    (higherModeTail_le_effRes hn4 hconn pHat qHat hu_orth hu_eig).trans
      (weightedCycle_effRes_le_div_four hn3 hc pHat qHat)
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
  have hT3_le : higherModeTail (fun k : Fin n ↦ eigInc L k.val) u pHat qHat ≤ 1 * (n : ℝ) := by
    linarith
  have hw₀_le : 1 / C_w ≤ w := one_div_le_of_isNativeChordScale hc hw
  have hwinv_le : w⁻¹ ≤ C_w := by
    simpa only [one_div, inv_inv] using (inv_anti₀ (one_div_pos.mpr hCw) hw₀_le)
  have hdom : spectralGap L * (w⁻¹ +
      higherModeTail (fun k : Fin n ↦ eigInc L k.val) u pHat qHat / (1 - ρ₀)) ≤
      (1 / 2) * modalBeta u pHat qHat ⟨1, by omega⟩ ^ 2 := by
    have hT3_nn := higherModeTail_nonneg (lam := fun k : Fin n ↦ eigInc L k.val)
      (fun k _ ↦ eigInc_nonneg N.posSemidef_laplacianMatrix k.val) u pHat qHat
    have hgap_nn := spectralGap_nonneg hn3 N.isHermitian_laplacianMatrix
    have hgap_le : spectralGap L ≤ C_loc * (discParam c / (n : ℝ) ^ 2) := by
      rw [spectralGap_def, ← algConn_def]; exact hgap12_le
    have hfac_le : w⁻¹ + higherModeTail (fun k : Fin n ↦ eigInc L k.val) u pHat qHat / (1 - ρ₀) ≤
        (C_w + (1 - ρ₀)⁻¹ / 4) * (n : ℝ) := by
      have hdiv : higherModeTail (fun k : Fin n ↦ eigInc L k.val) u pHat qHat / (1 - ρ₀) ≤
          (1 - ρ₀)⁻¹ / 4 * (n : ℝ) := by
        rw [div_eq_mul_inv]; nlinarith [inv_pos.mpr h1ρ]
      have hCw_n : C_w ≤ C_w * (n : ℝ) := le_mul_of_one_le_right hCw.le hn_ge1
      linarith
    have hδ_nn := discParam_nonneg fun i ↦ (hc.pos i).le
    have hmul := mul_le_mul hgap_le hfac_le (add_nonneg (inv_nonneg.mpr hw.1.le)
      (div_nonneg hT3_nn h1ρ.le)) (mul_nonneg hC_loc.le (div_nonneg hδ_nn (sq_nonneg _)))
    have hcancel : C_loc * (discParam c / (n : ℝ) ^ 2) * ((C_w + (1 - ρ₀)⁻¹ / 4) * (n : ℝ)) =
        M_dom * discParam c / (n : ℝ) := by dsimp [M_dom]; field_simp [hn_pos.ne']
    have hMδ : M_dom * discParam c ≤ (1 / 2) * c_κ :=
      (mul_le_mul_of_nonneg_left hδ_dom' hM_pos.le).trans_eq <| by
        dsimp [δ_dom]; field_simp [hM_pos.ne']
    have hdiv_n := (div_le_div_of_nonneg_right hMδ hn_pos.le).trans_eq (by ring :
      (1 / 2) * c_κ / (n : ℝ) = (1 / 2) * (c_κ / (n : ℝ)))
    have hbeta1_lo := hb1_res.2.2.2.2 pHat qHat hpHat hmax
    rw [hbeta1_eq]; linarith
  refine ⟨u, hu1, hu_orth, hu_eig, hb1_res.2.2.1 (pHat, qHat) hpHat, h23_gap, h2_Lk, ?_, hT3_le,
    hw₀_le, ?_, hdom⟩
  · rw [hbeta1_eq]; exact hb1_res.2.2.2.2 pHat qHat hpHat hmax
  · rw [hbeta1_eq, hbeta2_eq]; exact (hrat_res pHat qHat hpHat hmax).1

end AntipodalVerification

/-! ### 3. Main Deterministic, Ratio, and High-Probability Chord Selection Theorems -/

section MainTheorems

/-- **Theorem (`thm:main_optimal_disc`)**: near-optimal deterministic chord selection under small
resistance discrepancy, proving `\eqref{eq:main_optimal_disc_gamma}`,
`\eqref{eq:main_optimal_disc_additive}`, and (for native `ζ = maxEdgeRes c` when `8 * κ ≤ n`)
`\eqref{eq:main_optimal_disc_additive_native}`. -/
theorem main_optimal_disc (κ C_w : ℝ) (hCw : 0 < C_w) :
    ∃ δ₀ > 0, ∃ n₀ : ℕ, ∃ _hn4 : 4 ≤ n₀, ∃ C_opt > 0,
      ∀ {n : ℕ} (hn₀ : n₀ ≤ n) {c : Fin n → ℝ} {w : ℝ}
        (hc : IsBoundedConductance κ c) (hw : IsNativeChordScale C_w c w),
        discParam c ≤ δ₀ →
        let L := (weightedCycleNetwork (by omega : 3 ≤ n) c hc.pos).laplacianMatrix
        ∀ u₁ : Fin n → ℝ, L *ᵥ u₁ = algConn L • u₁ → u₁ ⬝ᵥ u₁ = 1 → ∑ i : Fin n, u₁ i = 0 →
        (∀ {ζ : ℝ}, maxEdgeRes c ≤ ζ → ζ ≤ totalRes c / 8 →
          ∀ pHat qHat : Fin n, (pHat, qHat) ∈ nearAntipodalChords c ζ →
            (∀ pq ∈ nearAntipodalChords c ζ, |u₁ pq.1 - u₁ pq.2| ≤ |u₁ pHat - u₁ qHat|) →
            let gap := (admissibleChords n).sup' (admissibleChords_nonempty (by omega))
              (deltaGainSym2 L w) - deltaGain L pHat qHat w
            0 ≤ gap ∧
            gap ≤ C_opt * (eigInc L 2 - algConn L) *
              ((ζ / totalRes c) ^ 2 + Real.sqrt (discParam c)) ∧
            gap ≤ C_opt * (w / (n : ℝ)) * ((ζ / totalRes c) ^ 2 + Real.sqrt (discParam c))) ∧
        (8 * κ ≤ (n : ℝ) →
          ∀ pNat qNat : Fin n, (pNat, qNat) ∈ nearAntipodalChords c (maxEdgeRes c) →
            (∀ pq ∈ nearAntipodalChords c (maxEdgeRes c),
              |u₁ pq.1 - u₁ pq.2| ≤ |u₁ pNat - u₁ qNat|) →
            maxEdgeRes c ≤ totalRes c / 8 ∧
            let gapNat := (admissibleChords n).sup' (admissibleChords_nonempty (by omega))
              (deltaGainSym2 L w) - deltaGain L pNat qNat w
            0 ≤ gapNat ∧ gapNat ≤ C_opt * (w / (n : ℝ)) * Real.sqrt (discParam c)) := by
  obtain ⟨δ_v, hδ_v, n₀, hn₀, ρ₀, hρ₀, L_κ, hL_κ, c_κ, _, A_κ, _, w₀, hw₀, C_κ, hC_κ, θ₀, hθ₀,
    hver⟩ := verify_abstract_chord κ C_w hCw
  have h1θ : 0 < 1 - θ₀ := sub_pos.mpr hθ₀.2
  let C_gamma : ℝ := C_κ / (1 - θ₀)
  let C_wn : ℝ := (L_κ / (w₀ * (1 - θ₀))) * C_κ
  let C_raw : ℝ := max C_gamma C_wn
  let C_opt : ℝ := 2 * C_raw
  have hC_raw : 0 < C_raw := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  refine ⟨min δ_v 1, lt_min hδ_v zero_lt_one, n₀, hn₀, C_opt, by positivity, ?_⟩
  intro n hn c w hc hw hδ L u₁ hu₁_eig hu₁_norm hu₁_sum
  have hn3 : 3 ≤ n := by omega
  have hn4 : 4 ≤ n := by omega
  let N := weightedCycleNetwork hn3 c hc.pos
  have hconn : N.Connected := weightedCycleNetwork_connected hn3 c hc.pos
  have hL : L.IsHermitian := N.isHermitian_laplacianMatrix
  have hδ_nn := discParam_nonneg fun i ↦ (hc.pos i).le
  have hδ_v' := hδ.trans (min_le_left _ _)
  have hδ_1 := hδ.trans (min_le_right _ _)
  have hgeneral_raw : ∀ {ζ : ℝ}, maxEdgeRes c ≤ ζ → ζ ≤ totalRes c / 8 →
      ∀ pHat qHat : Fin n, (pHat, qHat) ∈ nearAntipodalChords c ζ →
        (∀ pq ∈ nearAntipodalChords c ζ, |u₁ pq.1 - u₁ pq.2| ≤ |u₁ pHat - u₁ qHat|) →
        let gap := (admissibleChords n).sup' (admissibleChords_nonempty hn4)
          (deltaGainSym2 L w) - deltaGain L pHat qHat w
        0 ≤ gap ∧
        gap ≤ C_raw * (eigInc L 2 - algConn L) *
          ((ζ / totalRes c) ^ 2 + Real.sqrt (discParam c)) ∧
        gap ≤ C_raw * (w / (n : ℝ)) * ((ζ / totalRes c) ^ 2 + Real.sqrt (discParam c)) := by
    intro ζ hζ_lo hζ_hi pHat qHat hpHat hmax gap
    obtain ⟨u, _, hu_orth, hu_eig, hadm, hgap3, hL₂, _, _, hw_ge, hβ₂, hdom⟩ :=
      hver hn hc hw hδ_v' hζ_lo hζ_hi hn3 u₁ hu₁_eig hu₁_norm hu₁_sum pHat qHat hpHat hmax
    have hceil := sup_deltaGain_sub_le_ceiling_deficit hn4 hL hadm hw.1.le
    have hE_nn : 0 ≤ (ζ / totalRes c) ^ 2 + Real.sqrt (discParam c) :=
      add_nonneg (sq_nonneg _) (Real.sqrt_nonneg _)
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hlam1_le2 : algConn L ≤ eigInc L 2 :=
      algConn_def L ▸ eigInc_mono hL (by omega) (by omega)
    refine ⟨hceil.1, ?_, ?_⟩
    · rcases eq_or_lt_of_le hlam1_le2 with heq | hgap_pos
      · have h0 : gap = 0 := le_antisymm (by
          have hgap0 : spectralGap L = 0 := by
            rw [spectralGap_def, ← algConn_def, heq, sub_self]
          have hle : gap ≤ spectralGap L - deltaGain L pHat qHat w := hceil.2
          linarith [(deltaGain_bounds hn3 hL pHat qHat hw.1.le).1]) hceil.1
        rw [h0]; exact mul_nonneg (mul_nonneg hC_raw.le (sub_nonneg.mpr hlam1_le2)) hE_nn
      · have hε_nn : 0 ≤ C_κ * ((ζ / totalRes c) ^ 2 + Real.sqrt (discParam c)) :=
          mul_nonneg hC_κ.le hE_nn
        have hcomp := two_mode_secular_comparison hn4 hconn pHat qHat (algConn_def L ▸ hgap_pos)
          hρ₀ hL_κ hw₀ hθ₀ hu_orth hu_eig hgap3 hL₂ hw_ge hdom hε_nn hβ₂
        have hspec_eq : spectralGap L = eigInc L 2 - algConn L := by
          rw [spectralGap_def, algConn_def]
        have h1 := hceil.2.trans hcomp.1.2
        rw [hspec_eq] at h1
        have h2 : (eigInc L 2 - algConn L) / (1 - θ₀) *
            (C_κ * ((ζ / totalRes c) ^ 2 + Real.sqrt (discParam c))) =
            C_gamma * (eigInc L 2 - algConn L) *
              ((ζ / totalRes c) ^ 2 + Real.sqrt (discParam c)) := by
          dsimp [C_gamma]; ring
        rw [h2] at h1
        exact h1.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (le_max_left C_gamma C_wn) (sub_nonneg.mpr hlam1_le2)) hE_nn)
    · rcases eq_or_lt_of_le hlam1_le2 with heq | hgap_pos
      · have h0 : gap = 0 := le_antisymm (by
          have hgap0 : spectralGap L = 0 := by
            rw [spectralGap_def, ← algConn_def, heq, sub_self]
          have hle : gap ≤ spectralGap L - deltaGain L pHat qHat w := hceil.2
          linarith [(deltaGain_bounds hn3 hL pHat qHat hw.1.le).1]) hceil.1
        rw [h0]; exact mul_nonneg (mul_nonneg hC_raw.le (div_nonneg hw.1.le hn_pos.le)) hE_nn
      · have hε_nn : 0 ≤ C_κ * ((ζ / totalRes c) ^ 2 + Real.sqrt (discParam c)) :=
          mul_nonneg hC_κ.le hE_nn
        have hcomp := two_mode_secular_comparison hn4 hconn pHat qHat (algConn_def L ▸ hgap_pos)
          hρ₀ hL_κ hw₀ hθ₀ hu_orth hu_eig hgap3 hL₂ hw_ge hdom hε_nn hβ₂
        have h1 := hceil.2.trans hcomp.2.2
        have h2 : L_κ / (w₀ * (1 - θ₀)) * (w / (n : ℝ)) *
            (C_κ * ((ζ / totalRes c) ^ 2 + Real.sqrt (discParam c))) =
            C_wn * (w / (n : ℝ)) * ((ζ / totalRes c) ^ 2 + Real.sqrt (discParam c)) := by
          dsimp [C_wn]; ring
        rw [h2] at h1
        exact h1.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (le_max_right C_gamma C_wn) (div_nonneg hw.1.le hn_pos.le)) hE_nn)
  have hgeneral : ∀ {ζ : ℝ}, maxEdgeRes c ≤ ζ → ζ ≤ totalRes c / 8 →
      ∀ pHat qHat : Fin n, (pHat, qHat) ∈ nearAntipodalChords c ζ →
        (∀ pq ∈ nearAntipodalChords c ζ, |u₁ pq.1 - u₁ pq.2| ≤ |u₁ pHat - u₁ qHat|) →
        let gap := (admissibleChords n).sup' (admissibleChords_nonempty hn4)
          (deltaGainSym2 L w) - deltaGain L pHat qHat w
        0 ≤ gap ∧
        gap ≤ C_opt * (eigInc L 2 - algConn L) *
          ((ζ / totalRes c) ^ 2 + Real.sqrt (discParam c)) ∧
        gap ≤ C_opt * (w / (n : ℝ)) * ((ζ / totalRes c) ^ 2 + Real.sqrt (discParam c)) := by
    intro ζ hζ_lo hζ_hi pHat qHat hpHat hmax gap
    have hraw := hgeneral_raw hζ_lo hζ_hi pHat qHat hpHat hmax
    have hE_nn : 0 ≤ (ζ / totalRes c) ^ 2 + Real.sqrt (discParam c) :=
      add_nonneg (sq_nonneg _) (Real.sqrt_nonneg _)
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hlam1_le2 : algConn L ≤ eigInc L 2 :=
      algConn_def L ▸ eigInc_mono hL (by omega) (by omega)
    refine ⟨hraw.1,
      hraw.2.1.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (by dsimp [C_opt]; linarith) (sub_nonneg.mpr hlam1_le2)) hE_nn),
      hraw.2.2.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (by dsimp [C_opt]; linarith) (div_nonneg hw.1.le hn_pos.le)) hE_nn)⟩
  refine ⟨hgeneral, fun hnκ pNat qNat hpNat hmaxNat ↦ ?_⟩
  have hζ_hi := maxEdgeRes_le_totalRes_div_eight hc hnκ
  have hraw := hgeneral_raw le_rfl hζ_hi pNat qNat hpNat hmaxNat
  have hη_le : maxEdgeRes c / totalRes c ≤ discParam c := by
    rw [← maxEdgeRatio_def, discParam_def]; linarith [relDiscrepancy_nonneg fun i ↦ (hc.pos i).le]
  have hη_nn : 0 ≤ maxEdgeRes c / totalRes c := by
    rw [← maxEdgeRatio_def]; exact maxEdgeRatio_nonneg fun i ↦ (hc.pos i).le
  have hη_sq : (maxEdgeRes c / totalRes c) ^ 2 ≤ Real.sqrt (discParam c) := by
    have h1 : (maxEdgeRes c / totalRes c) ^ 2 ≤ discParam c :=
      (pow_le_pow_left₀ hη_nn hη_le 2).trans <| by nlinarith [hδ_1, hδ_nn]
    have h2 : discParam c ≤ Real.sqrt (discParam c) := by
      have hsq := Real.sqrt_le_sqrt (by nlinarith [hδ_1, hδ_nn] : discParam c ^ 2 ≤ discParam c)
      rwa [Real.sqrt_sq hδ_nn] at hsq
    exact h1.trans h2
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  refine ⟨hζ_hi, hraw.1, hraw.2.2.trans ?_⟩
  calc C_raw * (w / (n : ℝ)) * ((maxEdgeRes c / totalRes c) ^ 2 + Real.sqrt (discParam c))
      ≤ C_raw * (w / (n : ℝ)) * (Real.sqrt (discParam c) + Real.sqrt (discParam c)) :=
        mul_le_mul_of_nonneg_left (add_le_add hη_sq le_rfl)
          (mul_nonneg hC_raw.le (div_nonneg hw.1.le hn_pos.le))
    _ = C_opt * (w / (n : ℝ)) * Real.sqrt (discParam c) := by dsimp [C_opt]; ring

/-- **Corollary (`cor:main_optimal_disc_ratio`, `\eqref{eq:ratio_nondegenerate}`,
`\eqref{eq:main_optimal_disc_ratio}`, `\eqref{eq:main_optimal_disc_ratio_native}`)**: ratio-form
near-optimality under the standing simple-Fiedler assumption `algConn L < eigInc L 2` and
nondegeneracy `c₀ * (eigInc L 2 - algConn L) ≤ Δ⋆(w)` (`c₀ ∈ (0, 1]`). -/
theorem cor_main_optimal_disc_ratio (κ C_w : ℝ) (hCw : 0 < C_w) :
    ∃ δ₀ > 0, ∃ n₀ : ℕ, ∃ _hn4 : 4 ≤ n₀,
      ∀ {c₀ : ℝ}, c₀ ∈ Ioc (0 : ℝ) 1 →
        ∃ C_rat > 0,
          ∀ {n : ℕ} (_hn₀ : n₀ ≤ n) {c : Fin n → ℝ} {w : ℝ}
            (hc : IsBoundedConductance κ c) (hw : IsNativeChordScale C_w c w),
            discParam c ≤ δ₀ →
            let L := (weightedCycleNetwork (by omega : 3 ≤ n) c hc.pos).laplacianMatrix
            algConn L < eigInc L 2 →
            let ΔStar := (admissibleChords n).sup' (admissibleChords_nonempty (by omega))
              (deltaGainSym2 L w)
            c₀ * (eigInc L 2 - algConn L) ≤ ΔStar →
            ∀ u₁ : Fin n → ℝ, L *ᵥ u₁ = algConn L • u₁ → u₁ ⬝ᵥ u₁ = 1 →
              ∑ i : Fin n, u₁ i = 0 →
            (∀ {ζ : ℝ}, maxEdgeRes c ≤ ζ → ζ ≤ totalRes c / 8 →
              ∀ pHat qHat : Fin n, (pHat, qHat) ∈ nearAntipodalChords c ζ →
                (∀ pq ∈ nearAntipodalChords c ζ, |u₁ pq.1 - u₁ pq.2| ≤ |u₁ pHat - u₁ qHat|) →
                1 - C_rat * ((ζ / totalRes c) ^ 2 + Real.sqrt (discParam c)) ≤
                    deltaGain L pHat qHat w / ΔStar ∧
                  deltaGain L pHat qHat w / ΔStar ≤ 1) ∧
            (8 * κ ≤ (n : ℝ) →
              ∀ pNat qNat : Fin n, (pNat, qNat) ∈ nearAntipodalChords c (maxEdgeRes c) →
                (∀ pq ∈ nearAntipodalChords c (maxEdgeRes c),
                  |u₁ pq.1 - u₁ pq.2| ≤ |u₁ pNat - u₁ qNat|) →
                1 - C_rat * Real.sqrt (discParam c) ≤ deltaGain L pNat qNat w / ΔStar ∧
                  deltaGain L pNat qNat w / ΔStar ≤ 1) := by
  obtain ⟨δ_d, hδ_d, n₀, hn₀, C_opt, hC_opt, hdisc⟩ := main_optimal_disc κ C_w hCw
  refine ⟨min δ_d 1, lt_min hδ_d zero_lt_one, n₀, hn₀, fun {c₀} hc₀ ↦ ?_⟩
  refine ⟨2 * C_opt / c₀, div_pos (mul_pos zero_lt_two hC_opt) hc₀.1, ?_⟩
  intro n hn c w hc hw hδ L hgap ΔStar hnond u₁ hu₁_eig hu₁_norm hu₁_sum
  have hδ_d' := hδ.trans (min_le_left _ _)
  have hδ_1 := hδ.trans (min_le_right _ _)
  have hδ_nn := discParam_nonneg fun i ↦ (hc.pos i).le
  have hγ_pos : 0 < eigInc L 2 - algConn L := sub_pos.mpr hgap
  have hΔ_pos : 0 < ΔStar := lt_of_lt_of_le (mul_pos hc₀.1 hγ_pos) hnond
  have hγ_div : (eigInc L 2 - algConn L) / ΔStar ≤ 1 / c₀ := by
    rw [div_le_div_iff₀ hΔ_pos hc₀.1, one_mul, mul_comm]; exact hnond
  obtain ⟨hgen, _⟩ := hdisc hn hc hw hδ_d' u₁ hu₁_eig hu₁_norm hu₁_sum
  refine ⟨fun {ζ} hζ_lo hζ_hi pHat qHat hpHat hmax ↦ ?_, fun hnκ pNat qNat hpNat hmaxNat ↦ ?_⟩
  · obtain ⟨hnn, hle, _⟩ := hgen hζ_lo hζ_hi pHat qHat hpHat hmax
    have hE_nn : 0 ≤ (ζ / totalRes c) ^ 2 + Real.sqrt (discParam c) :=
      add_nonneg (sq_nonneg _) (Real.sqrt_nonneg _)
    have hdiv : 1 - deltaGain L pHat qHat w / ΔStar ≤
        (2 * C_opt / c₀) * ((ζ / totalRes c) ^ 2 + Real.sqrt (discParam c)) := by
      rw [one_sub_div hΔ_pos.ne']
      calc (ΔStar - deltaGain L pHat qHat w) / ΔStar
          ≤ (C_opt * (eigInc L 2 - algConn L) *
              ((ζ / totalRes c) ^ 2 + Real.sqrt (discParam c))) / ΔStar :=
            div_le_div_of_nonneg_right hle hΔ_pos.le
        _ = C_opt * ((eigInc L 2 - algConn L) / ΔStar) *
              ((ζ / totalRes c) ^ 2 + Real.sqrt (discParam c)) := by ring
        _ ≤ C_opt * (1 / c₀) * ((ζ / totalRes c) ^ 2 + Real.sqrt (discParam c)) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hγ_div hC_opt.le) hE_nn
        _ ≤ (2 * C_opt / c₀) * ((ζ / totalRes c) ^ 2 + Real.sqrt (discParam c)) :=
            mul_le_mul_of_nonneg_right
              (by rw [mul_one_div, div_le_div_iff₀ hc₀.1 hc₀.1]; nlinarith [hc₀.1]) hE_nn
    exact ⟨by linarith, (div_le_one hΔ_pos).mpr (by linarith)⟩
  · have hζ_hi := maxEdgeRes_le_totalRes_div_eight hc hnκ
    obtain ⟨hnn, hle, _⟩ := hgen le_rfl hζ_hi pNat qNat hpNat hmaxNat
    have hη_le : maxEdgeRes c / totalRes c ≤ discParam c := by
      rw [← maxEdgeRatio_def, discParam_def]; linarith [relDiscrepancy_nonneg fun i ↦ (hc.pos i).le]
    have hη_nn : 0 ≤ maxEdgeRes c / totalRes c := by
      rw [← maxEdgeRatio_def]; exact maxEdgeRatio_nonneg fun i ↦ (hc.pos i).le
    have hη_sq : (maxEdgeRes c / totalRes c) ^ 2 ≤ Real.sqrt (discParam c) := by
      have h1 : (maxEdgeRes c / totalRes c) ^ 2 ≤ discParam c :=
        (pow_le_pow_left₀ hη_nn hη_le 2).trans <| by nlinarith [hδ_1, hδ_nn]
      have h2 : discParam c ≤ Real.sqrt (discParam c) := by
        have hsq := Real.sqrt_le_sqrt (by nlinarith [hδ_1, hδ_nn] : discParam c ^ 2 ≤ discParam c)
        rwa [Real.sqrt_sq hδ_nn] at hsq
      exact h1.trans h2
    have hdiv : 1 - deltaGain L pNat qNat w / ΔStar ≤
        (2 * C_opt / c₀) * Real.sqrt (discParam c) := by
      rw [one_sub_div hΔ_pos.ne']
      calc (ΔStar - deltaGain L pNat qNat w) / ΔStar
          ≤ (C_opt * (eigInc L 2 - algConn L) *
              ((maxEdgeRes c / totalRes c) ^ 2 + Real.sqrt (discParam c))) / ΔStar :=
            div_le_div_of_nonneg_right hle hΔ_pos.le
        _ ≤ (C_opt * (eigInc L 2 - algConn L) * (2 * Real.sqrt (discParam c))) / ΔStar :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith)
              (mul_nonneg hC_opt.le hγ_pos.le)) hΔ_pos.le
        _ = 2 * C_opt * ((eigInc L 2 - algConn L) / ΔStar) * Real.sqrt (discParam c) := by ring
        _ ≤ 2 * C_opt * (1 / c₀) * Real.sqrt (discParam c) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hγ_div (mul_nonneg zero_le_two hC_opt.le))
              (Real.sqrt_nonneg _)
        _ = (2 * C_opt / c₀) * Real.sqrt (discParam c) := by ring
    exact ⟨by linarith, (div_le_one hΔ_pos).mpr (by linarith)⟩

/-- **Theorem (`thm:main_optimal_random`, `\eqref{eq:main_random_additive}`,
`\eqref{eq:main_random_additive_native}`)**: high-probability near-optimal chord selection under
i.i.d. bounded edge conductances `1 ≤ c_i ≤ κ` and native chord scale `w`. Whenever
`C_κ * √((x + log n) / n) ≤ δ₀` and `n ≥ n₀`, both the general-`ζ` and native (`ζ = maxEdgeRes`)
near-optimality bounds hold simultaneously on an event of probability at least `1 - 4 * exp (-x)`.
-/
theorem main_optimal_random (κ C_w : ℝ) (hCw : 0 < C_w) :
    ∃ δ₀ > 0, ∃ n₀ : ℕ, ∃ _hn4 : 4 ≤ n₀, ∃ C_κ > 0, ∃ C_rand > 0,
      ∀ {n : ℕ} (_hn₀ : n₀ ≤ n) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
        {c : Ω → Fin n → ℝ} {w : Ω → ℝ},
        IsIIDBoundedConductance P κ c →
        (∀ ω, IsBoundedConductance κ (c ω) → IsNativeChordScale C_w (c ω) (w ω)) →
        ∀ {x : ℝ}, 0 ≤ x → C_κ * Real.sqrt ((x + Real.log (n : ℝ)) / (n : ℝ)) ≤ δ₀ →
        ∀ (u₁ : Ω → Fin n → ℝ),
          (∀ ω (hbc : IsBoundedConductance κ (c ω)),
            let L := (weightedCycleNetwork (by omega : 3 ≤ n) (c ω) hbc.pos).laplacianMatrix
            L *ᵥ u₁ ω = algConn L • u₁ ω ∧ u₁ ω ⬝ᵥ u₁ ω = 1 ∧ ∑ i : Fin n, u₁ ω i = 0) →
        ∀ (ζ : Ω → ℝ) (pHat qHat : Ω → Fin n),
          (∀ ω, IsBoundedConductance κ (c ω) →
            maxEdgeRes (c ω) ≤ ζ ω ∧ ζ ω ≤ totalRes (c ω) / 8 ∧
            (pHat ω, qHat ω) ∈ nearAntipodalChords (c ω) (ζ ω) ∧
            ∀ pq ∈ nearAntipodalChords (c ω) (ζ ω),
              |u₁ ω pq.1 - u₁ ω pq.2| ≤ |u₁ ω (pHat ω) - u₁ ω (qHat ω)|) →
          ∀ (pNat qNat : Ω → Fin n),
            (∀ ω, IsBoundedConductance κ (c ω) →
              (pNat ω, qNat ω) ∈ nearAntipodalChords (c ω) (maxEdgeRes (c ω)) ∧
              ∀ pq ∈ nearAntipodalChords (c ω) (maxEdgeRes (c ω)),
                |u₁ ω pq.1 - u₁ ω pq.2| ≤ |u₁ ω (pNat ω) - u₁ ω (qNat ω)|) →
            1 - 4 * Real.exp (-x) ≤ P.real {ω | ∃ hbc : IsBoundedConductance κ (c ω),
              let L := (weightedCycleNetwork (by omega : 3 ≤ n) (c ω) hbc.pos).laplacianMatrix
              let supΔ := (admissibleChords n).sup' (admissibleChords_nonempty (by omega))
                (deltaGainSym2 L (w ω))
              (0 ≤ supΔ - deltaGain L (pHat ω) (qHat ω) (w ω) ∧
                supΔ - deltaGain L (pHat ω) (qHat ω) (w ω) ≤
                  C_rand * (w ω / (n : ℝ)) *
                    ((ζ ω / totalRes (c ω)) ^ 2 +
                      ((x + Real.log (n : ℝ)) / (n : ℝ)) ^ (1 / 4 : ℝ))) ∧
              (0 ≤ supΔ - deltaGain L (pNat ω) (qNat ω) (w ω) ∧
                supΔ - deltaGain L (pNat ω) (qNat ω) (w ω) ≤
                  C_rand * (w ω / (n : ℝ)) *
                    ((x + Real.log (n : ℝ)) / (n : ℝ)) ^ (1 / 4 : ℝ))} := by
  obtain ⟨δ_d, hδ_d, n₀, hn₀, C_opt, hC_opt, hdisc⟩ := main_optimal_disc κ C_w hCw
  let C_κ := iidDiscrepancyConst κ
  have hC_κ : 0 < C_κ := iidDiscrepancyConst_pos κ
  let C_rand := max C_opt (C_opt * Real.sqrt C_κ)
  let n₀' := max n₀ (Nat.ceil (8 * κ))
  refine ⟨δ_d, hδ_d, n₀', hn₀.trans (le_max_left _ _), C_κ, hC_κ, C_rand,
    lt_of_lt_of_le hC_opt (le_max_left _ _), ?_⟩
  intro n hn Ω _ P c w hc hw x hx hcrit u₁ hu₁ ζ pHat qHat hζ pNat qNat hnat
  have hn_d : n₀ ≤ n := (le_max_left n₀ (Nat.ceil (8 * κ))).trans hn
  have hnκ : 8 * κ ≤ (n : ℝ) := (Nat.le_ceil (8 * κ)).trans <| by
    exact_mod_cast (le_max_right n₀ (Nat.ceil (8 * κ))).trans hn
  have _ : IsProbabilityMeasure P := hc.isProbabilityMeasure
  refine (one_sub_le_measureReal_bounded_and_discParam_le (by omega) hc hx).trans
    (measureReal_mono ?_ (measure_ne_top P _))
  rintro ω ⟨hbc, hδ_ev⟩
  have hδ_d' : discParam (c ω) ≤ δ_d := hδ_ev.trans hcrit
  have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have ha_nn : 0 ≤ (x + Real.log (n : ℝ)) / (n : ℝ) :=
    div_nonneg (add_nonneg hx (Real.log_nonneg hn_ge1)) hn_pos.le
  have hsqrt_le : Real.sqrt (discParam (c ω)) ≤
      Real.sqrt C_κ * ((x + Real.log (n : ℝ)) / (n : ℝ)) ^ (1 / 4 : ℝ) := by
    have hrr : Real.sqrt (Real.sqrt ((x + Real.log (n : ℝ)) / (n : ℝ))) =
        ((x + Real.log (n : ℝ)) / (n : ℝ)) ^ (1 / 4 : ℝ) := by
      rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul ha_nn]; norm_num
    calc Real.sqrt (discParam (c ω))
        ≤ Real.sqrt (C_κ * Real.sqrt ((x + Real.log (n : ℝ)) / (n : ℝ))) :=
          Real.sqrt_le_sqrt hδ_ev
      _ = Real.sqrt C_κ * Real.sqrt (Real.sqrt ((x + Real.log (n : ℝ)) / (n : ℝ))) :=
          Real.sqrt_mul hC_κ.le _
      _ = Real.sqrt C_κ * ((x + Real.log (n : ℝ)) / (n : ℝ)) ^ (1 / 4 : ℝ) := by rw [hrr]
  have hw_nn : 0 ≤ w ω / (n : ℝ) := div_nonneg (hw ω hbc).1.le hn_pos.le
  obtain ⟨hu1_e, hu1_n, hu1_s⟩ := hu₁ ω hbc
  obtain ⟨hgen, hnat_disc⟩ := hdisc hn_d hbc (hw ω hbc) hδ_d' (u₁ ω) hu1_e hu1_n hu1_s
  obtain ⟨hζ_lo, hζ_hi, hpq_mem, hpq_max⟩ := hζ ω hbc
  obtain ⟨hgap_nn, _, hgap_le⟩ := hgen hζ_lo hζ_hi (pHat ω) (qHat ω) hpq_mem hpq_max
  refine ⟨hbc, ⟨hgap_nn, hgap_le.trans ?_⟩, ?_⟩
  · calc C_opt * (w ω / (n : ℝ)) * ((ζ ω / totalRes (c ω)) ^ 2 + Real.sqrt (discParam (c ω)))
        ≤ C_opt * (w ω / (n : ℝ)) *
            ((ζ ω / totalRes (c ω)) ^ 2 +
              Real.sqrt C_κ * ((x + Real.log (n : ℝ)) / (n : ℝ)) ^ (1 / 4 : ℝ)) := by gcongr
      _ = C_opt * (w ω / (n : ℝ)) * (ζ ω / totalRes (c ω)) ^ 2 +
            (C_opt * Real.sqrt C_κ) * (w ω / (n : ℝ)) *
              ((x + Real.log (n : ℝ)) / (n : ℝ)) ^ (1 / 4 : ℝ) := by ring
      _ ≤ C_rand * (w ω / (n : ℝ)) * (ζ ω / totalRes (c ω)) ^ 2 +
            C_rand * (w ω / (n : ℝ)) *
              ((x + Real.log (n : ℝ)) / (n : ℝ)) ^ (1 / 4 : ℝ) := by
          gcongr <;> [exact le_max_left _ _; exact le_max_right _ _]
      _ = C_rand * (w ω / (n : ℝ)) *
            ((ζ ω / totalRes (c ω)) ^ 2 + ((x + Real.log (n : ℝ)) / (n : ℝ)) ^ (1 / 4 : ℝ)) := by
          ring
  · obtain ⟨hNat_mem, hNat_max⟩ := hnat ω hbc
    obtain ⟨_, hNat_nn, hNat_le⟩ := hnat_disc hnκ (pNat ω) (qNat ω) hNat_mem hNat_max
    refine ⟨hNat_nn, hNat_le.trans ?_⟩
    calc C_opt * (w ω / (n : ℝ)) * Real.sqrt (discParam (c ω))
        ≤ C_opt * (w ω / (n : ℝ)) *
            (Real.sqrt C_κ * ((x + Real.log (n : ℝ)) / (n : ℝ)) ^ (1 / 4 : ℝ)) :=
          mul_le_mul_of_nonneg_left hsqrt_le (mul_nonneg hC_opt.le hw_nn)
      _ = (C_opt * Real.sqrt C_κ) * (w ω / (n : ℝ)) *
            ((x + Real.log (n : ℝ)) / (n : ℝ)) ^ (1 / 4 : ℝ) := by ring
      _ ≤ C_rand * (w ω / (n : ℝ)) * ((x + Real.log (n : ℝ)) / (n : ℝ)) ^ (1 / 4 : ℝ) := by
          gcongr; exact le_max_right _ _

end MainTheorems

/-! ### 4. Joint Non-Vacuity Witnesses -/

section NonVacuityWitnesses

private lemma discParam_const_one {n : ℕ} (hn : 0 < n) :
    discParam (fun _ : Fin n ↦ (1 : ℝ)) = (n : ℝ)⁻¹ := by
  let c : Fin n → ℝ := fun _ ↦ 1
  have hedges : ∀ i : Fin n, edgeRes c i = 1 := fun i ↦ by simp [edgeRes_def, c]
  have hS : totalRes c = (n : ℝ) := by simp [totalRes_def, hedges]
  have hD : discrepancyD c = 0 := by
    refine le_antisymm ((discrepancyD_le_iff hn c 0).mpr fun p ℓ _ _ ↦ ?_) (discrepancyD_nonneg c)
    have hl : lStepRes c p ℓ = (ℓ : ℝ) := by simp [lStepRes_def, hedges]
    have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    rw [hl, hS, div_mul_cancel₀ _ hn_ne, sub_self, abs_zero]
  have hmax : maxEdgeRes c = 1 := by
    refine le_antisymm ((maxEdgeRes_le_iff hn c 1).mpr fun i ↦ (hedges i).le) ?_
    simpa [hedges ⟨0, hn⟩] using edgeRes_le_maxEdgeRes c ⟨0, hn⟩
  rw [discParam_def, relDiscrepancy_def, maxEdgeRatio_def, hD, zero_div, zero_add, hmax, hS,
    one_div]

private lemma c4_2121_eigenvalues {hc : ∀ i : Fin 4, 0 < (![2, 1, 2, 1] : Fin 4 → ℝ) i} :
    ((weightedCycleNetwork (by omega : 3 ≤ 4) ![2, 1, 2, 1] hc).isHermitian_laplacianMatrix
      ).eigenvaluesInc = ![0, 2, 4, 6] := by
  let c : Fin 4 → ℝ := ![2, 1, 2, 1]
  set N := weightedCycleNetwork (by omega : 3 ≤ 4) c hc
  set L := N.laplacianMatrix
  set hL := N.isHermitian_laplacianMatrix
  let u : Fin 4 → Fin 4 → ℝ := ![
    (1 / 2 : ℝ) • ![1, -1, 1, -1], (1 / 2 : ℝ) • ![1, -1, -1, 1],
    (1 / 2 : ℝ) • ![1, 1, -1, -1], (1 / 2 : ℝ) • ![1, 1, 1, 1]]
  have hu_orth : Orthonormal ℝ (fun k ↦ WithLp.toLp 2 (u k)) := by
    rw [orthonormal_iff_ite]; intro i j; rw [PiLp.inner_apply]
    fin_cases i <;> fin_cases j <;> simp [u, Fin.sum_univ_four, mul_comm] <;> norm_num
  let B : OrthonormalBasis (Fin 4) ℝ (EuclideanSpace ℝ (Fin 4)) :=
    OrthonormalBasis.mk hu_orth
      (hu_orth.linearIndependent.span_eq_top_of_card_eq_finrank' (by simp)).ge
  let lam : Fin 4 → ℝ := ![6, 4, 2, 0]
  have hlam : Antitone lam := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp_all [lam] <;> norm_num
  have hBeig : ∀ k : Fin 4, L.toEuclideanLin (B k) = lam k • B k := fun k ↦ by
    apply PiLp.ext; intro x
    have hBk : (B k).ofLp = u k := by dsimp [B]; rw [OrthonormalBasis.coe_mk]
    rw [Matrix.toLpLin_apply, PiLp.smul_apply, hBk, smul_eq_mul]
    change (L *ᵥ u k) x = lam k * u k x
    rw [Matrix.mulVec, dotProduct, Fin.sum_univ_four]
    fin_cases k <;> fin_cases x <;>
      simp [L, N, c, u, lam, ResistorNetwork.laplacianMatrix_apply,
        weightedCycleNetwork_conductance, Fin.sum_univ_four] <;> norm_num
  have heq := (Matrix.isSymmetric_toEuclideanLin_iff.mpr hL).eigenvalues_eq_of_eigenbasis
    finrank_euclideanSpace B hlam hBeig
  have heig0 : hL.eigenvalues₀ = lam := by simpa [Matrix.IsHermitian.eigenvalues₀] using heq
  ext i; rw [Matrix.IsHermitian.eigenvaluesInc_def, heig0]; fin_cases i <;> rfl

/-- **Joint deterministic and random non-vacuity witness**: for every `C_w > 0` (`κ = 2`),
explicitly constructs both a deterministic cycle (`cDet = 1`) and a nontrivial two-point
`[1, 2]` i.i.d. product measure (`(1/2) δ_1 + (1/2) δ_2`) satisfying every hypothesis of
`main_optimal_disc` and `main_optimal_random` simultaneously with `0 < 1 - 4 * exp(-2)`. -/
theorem exists_deterministic_and_random_selection_witness (C_w : ℝ) (hCw : 0 < C_w) :
    ∃ n : ℕ, ∃ (_hn : 4 ≤ n), ∃ C_opt > (0 : ℝ), ∃ C_rand > (0 : ℝ),
      let cDet : Fin n → ℝ := fun _ ↦ 1
      let wDet : ℝ := 1 / C_w
      let ν : Measure ℝ :=
        (1 / 2 : ℝ≥0∞) • Measure.dirac (1 : ℝ) + (1 / 2 : ℝ≥0∞) • Measure.dirac (2 : ℝ)
      let P : Measure (Fin n → ℝ) := Measure.pi fun _ ↦ ν
      let cRand : (Fin n → ℝ) → Fin n → ℝ := fun ω i ↦ ω i
      let wRand : (Fin n → ℝ) → ℝ := fun _ ↦ 2 / C_w
      IsBoundedConductance 2 cDet ∧
      IsNativeChordScale C_w cDet wDet ∧
      IsIIDBoundedConductance P 2 cRand ∧
      0 < 1 - 4 * Real.exp (-(2 : ℝ)) ∧
      (∃ u₁ pHat qHat : _,
        let L := (weightedCycleNetwork (by omega : 3 ≤ n) cDet
          (fun _ ↦ zero_lt_one)).laplacianMatrix
        L *ᵥ u₁ = algConn L • u₁ ∧ u₁ ⬝ᵥ u₁ = 1 ∧ ∑ i : Fin n, u₁ i = 0 ∧
        (pHat, qHat) ∈ nearAntipodalChords cDet (maxEdgeRes cDet) ∧
        0 ≤ (admissibleChords n).sup' (admissibleChords_nonempty (by omega))
            (deltaGainSym2 L wDet) - deltaGain L pHat qHat wDet ∧
        (admissibleChords n).sup' (admissibleChords_nonempty (by omega))
            (deltaGainSym2 L wDet) - deltaGain L pHat qHat wDet ≤
          C_opt * (wDet / (n : ℝ)) * Real.sqrt (discParam cDet)) ∧
      1 - 4 * Real.exp (-(2 : ℝ)) ≤ P.real {ω | ∃ hbc : IsBoundedConductance 2 (cRand ω),
        let L := (weightedCycleNetwork (by omega : 3 ≤ n) (cRand ω) hbc.pos).laplacianMatrix
        let supΔ := (admissibleChords n).sup' (admissibleChords_nonempty (by omega))
          (deltaGainSym2 L (wRand ω))
        ∃ pNat qNat : Fin n,
          (pNat, qNat) ∈ nearAntipodalChords (cRand ω) (maxEdgeRes (cRand ω)) ∧
          0 ≤ supΔ - deltaGain L pNat qNat (wRand ω) ∧
          supΔ - deltaGain L pNat qNat (wRand ω) ≤
            C_rand * (wRand ω / (n : ℝ)) *
              (((2 : ℝ) + Real.log (n : ℝ)) / (n : ℝ)) ^ (1 / 4 : ℝ)} := by
  classical
  obtain ⟨δ_d, hδ_d, n_d, hn_d, C_opt, hC_opt, hdisc⟩ := main_optimal_disc 2 C_w hCw
  obtain ⟨δ_r, hδ_r, n_r, hn_r, C_κ, hC_κ, C_rand, hC_rand, hrand⟩ :=
    main_optimal_random 2 C_w hCw
  obtain ⟨k, hk⟩ := exists_nat_ge
    (max (max (max (max (n_d : ℝ) (n_r : ℝ)) 16) (δ_d⁻¹)) (3 * C_κ ^ 2 / δ_r ^ 2))
  let k' := max k 2
  have hk'_ge2 : (2 : ℝ) ≤ (k' : ℝ) := by exact_mod_cast le_max_right k 2
  have hk'_ge : max (max (max (max (n_d : ℝ) (n_r : ℝ)) 16) (δ_d⁻¹)) (3 * C_κ ^ 2 / δ_r ^ 2) ≤
      (k' : ℝ) := hk.trans (by exact_mod_cast le_max_left k 2)
  let n := k' ^ 2
  have hn_ge_k : (k' : ℝ) ≤ (n : ℝ) := by
    have : (n : ℝ) = (k' : ℝ) ^ 2 := by push_cast [n]; rfl
    rw [this]; nlinarith
  have hn_d' : n_d ≤ n := by
    exact_mod_cast ((le_max_left _ _).trans ((le_max_left _ _).trans
      ((le_max_left _ _).trans ((le_max_left _ _).trans hk'_ge)))).trans hn_ge_k
  have hn_r' : n_r ≤ n := by
    exact_mod_cast ((le_max_right _ _).trans ((le_max_left _ _).trans
      ((le_max_left _ _).trans ((le_max_left _ _).trans hk'_ge)))).trans hn_ge_k
  have hn16 : 8 * (2 : ℝ) ≤ (n : ℝ) := by
    have := ((le_max_right _ _).trans ((le_max_left _ _).trans
      ((le_max_left _ _).trans hk'_ge))).trans hn_ge_k
    linarith
  have hn4 : 4 ≤ n := by omega
  let cDet : Fin n → ℝ := fun _ ↦ 1
  let wDet : ℝ := 1 / C_w
  let ν : Measure ℝ :=
    (1 / 2 : ℝ≥0∞) • Measure.dirac (1 : ℝ) + (1 / 2 : ℝ≥0∞) • Measure.dirac (2 : ℝ)
  have hν_prob : IsProbabilityMeasure ν :=
    ⟨by simp [ν, ENNReal.inv_two_add_inv_two]⟩
  have hν_ae : ∀ᵐ x ∂ν, x ∈ Icc (1 : ℝ) 2 := by
    rw [ae_iff]
    have h1 : Measure.dirac (1 : ℝ) (Icc (1 : ℝ) 2)ᶜ = 0 := by
      rw [Measure.dirac_apply' _ measurableSet_Icc.compl, Set.indicator_of_notMem]; norm_num
    have h2 : Measure.dirac (2 : ℝ) (Icc (1 : ℝ) 2)ᶜ = 0 := by
      rw [Measure.dirac_apply' _ measurableSet_Icc.compl, Set.indicator_of_notMem]; norm_num
    change ν (Icc (1 : ℝ) 2)ᶜ = 0
    simp [ν, h1, h2]
  let P : Measure (Fin n → ℝ) := Measure.pi fun _ ↦ ν
  let cRand : (Fin n → ℝ) → Fin n → ℝ := fun ω i ↦ ω i
  let wRand : (Fin n → ℝ) → ℝ := fun _ ↦ 2 / C_w
  have hcDet_bd : IsBoundedConductance 2 cDet := fun _ ↦ ⟨le_rfl, by norm_num⟩
  have hwDet_sc : IsNativeChordScale C_w cDet wDet := by
    refine ⟨one_div_pos.mpr hCw, ?_⟩
    have hm : meanRes cDet = 1 := by
      simp [meanRes_def, totalRes_def, edgeRes_def, cDet, Nat.cast_ne_zero.mpr (by omega : n ≠ 0)]
    rw [hm, mul_one]; dsimp [wDet]; rw [one_div, inv_inv]
  have hdisc_det : discParam cDet ≤ δ_d := by
    rw [show cDet = fun _ : Fin n ↦ (1 : ℝ) from rfl, discParam_const_one (by omega)]
    have hkδ : δ_d⁻¹ ≤ (k' : ℝ) := (le_max_right _ _).trans ((le_max_left _ _).trans hk'_ge)
    exact (inv_anti₀ (inv_pos.mpr hδ_d) (hkδ.trans hn_ge_k)).trans_eq (inv_inv δ_d)
  have hP_iid : IsIIDBoundedConductance P 2 cRand := isIIDBoundedConductance_pi n ν hν_ae
  have hwRand_sc : ∀ ω, IsBoundedConductance 2 (cRand ω) →
      IsNativeChordScale C_w (cRand ω) (wRand ω) := fun ω hbc ↦ by
    refine ⟨div_pos zero_lt_two hCw, ?_⟩
    have hm := (hbc.meanRes_bounds (by omega : 0 < n)).1
    calc (wRand ω)⁻¹ = C_w * (2 : ℝ)⁻¹ := by dsimp [wRand]; rw [inv_div]; ring
      _ ≤ C_w * meanRes (cRand ω) := mul_le_mul_of_nonneg_left hm hCw.le
  have hcrit : C_κ * Real.sqrt (((2 : ℝ) + Real.log (n : ℝ)) / (n : ℝ)) ≤ δ_r := by
    have hk_pos : (0 : ℝ) < (k' : ℝ) := by linarith
    have hs_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast (by omega : 0 < n))
    have hn_sq : (n : ℝ) = (k' : ℝ) ^ 2 := by push_cast [n]; rfl
    have hlog : Real.log (n : ℝ) ≤ 2 * (k' : ℝ) := by
      have h1 : Real.log (n : ℝ) = 2 * Real.log (k' : ℝ) := by
        rw [hn_sq, Real.log_pow, Nat.cast_ofNat]
      linarith [Real.log_le_sub_one_of_pos hk_pos]
    have hdiv : ((2 : ℝ) + Real.log (n : ℝ)) / (n : ℝ) ≤ 3 / (k' : ℝ) := by
      rw [div_le_div_iff₀ (by positivity) hk_pos]
      nlinarith [hn_sq]
    have hk_bd : 3 * C_κ ^ 2 / δ_r ^ 2 ≤ (k' : ℝ) := (le_max_right _ _).trans hk'_ge
    have hmul : C_κ ^ 2 * (3 / (k' : ℝ)) ≤ δ_r ^ 2 := by
      rw [← mul_div_assoc, div_le_iff₀ hk_pos]
      have h1 := (div_le_iff₀ (sq_pos_of_pos hδ_r)).mp hk_bd
      nlinarith
    have hsqrt : C_κ * Real.sqrt (3 / (k' : ℝ)) ≤ δ_r := by
      rw [← Real.sqrt_sq hC_κ.le, ← Real.sqrt_mul (sq_nonneg C_κ)]
      exact (Real.sqrt_le_sqrt hmul).trans_eq (Real.sqrt_sq hδ_r.le)
    exact (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hdiv) hC_κ.le).trans hsqrt
  have hexp_pos : 0 < 1 - 4 * Real.exp (-(2 : ℝ)) := by
    have hsum := Real.sum_le_exp_of_nonneg (show 0 ≤ (2 : ℝ) by norm_num) 3
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, pow_zero,
      Nat.factorial_zero, Nat.cast_one, div_one, pow_one, Nat.factorial_one,
      Nat.factorial_two, Nat.cast_ofNat] at hsum
    have hexp2 : (5 : ℝ) ≤ Real.exp 2 := by linarith
    rw [Real.exp_neg]
    have hinv : (Real.exp 2)⁻¹ ≤ (1 / 5 : ℝ) := by
      simpa [one_div] using inv_anti₀ (by norm_num : (0 : ℝ) < 5) hexp2
    linarith
  let _ : NeZero n := ⟨by omega⟩
  let NDet := weightedCycleNetwork (by omega : 3 ≤ n) cDet hcDet_bd.pos
  let LDet := NDet.laplacianMatrix
  let hLDet := NDet.isHermitian_laplacianMatrix
  let u₁Det : Fin n → ℝ := (ascEigenvectorBasis hLDet ⟨1, by omega⟩).ofLp
  have hu₁Det_eig : LDet *ᵥ u₁Det = algConn LDet • u₁Det := by
    simpa [u₁Det, algConn_def] using mulVec_ascEigenvectorBasis hLDet ⟨1, by omega⟩
  have hu₁Det_norm : u₁Det ⬝ᵥ u₁Det = 1 := by
    simpa [u₁Det] using dotProduct_ascEigenvectorBasis hLDet ⟨1, by omega⟩ ⟨1, by omega⟩
  have hu₁Det_sum : ∑ i : Fin n, u₁Det i = 0 := by
    have hconnDet : NDet.Connected := weightedCycleNetwork_connected (by omega) cDet hcDet_bd.pos
    rw [← ascBasis_zero_dotProduct_iff_sum_eq_zero (by omega) hconnDet u₁Det]
    have hdot := dotProduct_ascEigenvectorBasis hLDet ⟨0, by omega⟩ ⟨1, by omega⟩
    simp only [Fin.ext_iff, zero_ne_one, ↓reduceIte] at hdot
    exact hdot
  obtain ⟨pDet, qDet, hpDet_mem, hpDet_max⟩ :=
    exists_max_nearAntipodalChord_of_maxEdgeRes_le hcDet_bd.pos le_rfl u₁Det
  have hdet_nat :=
    (hdisc hn_d' hcDet_bd hwDet_sc hdisc_det u₁Det hu₁Det_eig hu₁Det_norm hu₁Det_sum).2
      hn16 pDet qDet hpDet_mem hpDet_max
  let u₁Fn : (Fin n → ℝ) → Fin n → ℝ := fun ω ↦
    if hbc : IsBoundedConductance 2 (cRand ω) then
      (ascEigenvectorBasis (weightedCycleNetwork (by omega : 3 ≤ n) (cRand ω)
        hbc.pos).isHermitian_laplacianMatrix ⟨1, by omega⟩).ofLp
    else 0
  have hu₁Fn_spec : ∀ ω (hbc : IsBoundedConductance 2 (cRand ω)),
      let L := (weightedCycleNetwork (by omega : 3 ≤ n) (cRand ω) hbc.pos).laplacianMatrix
      L *ᵥ u₁Fn ω = algConn L • u₁Fn ω ∧ u₁Fn ω ⬝ᵥ u₁Fn ω = 1 ∧ ∑ i : Fin n, u₁Fn ω i = 0 := by
    intro ω hbc L
    have hu₁_eq : u₁Fn ω = (ascEigenvectorBasis (weightedCycleNetwork (by omega : 3 ≤ n)
        (cRand ω) hbc.pos).isHermitian_laplacianMatrix ⟨1, by omega⟩).ofLp := by
      dsimp [u₁Fn]; split_ifs; rfl
    have hL :=
      (weightedCycleNetwork (by omega : 3 ≤ n) (cRand ω) hbc.pos).isHermitian_laplacianMatrix
    refine ⟨by rw [hu₁_eq, algConn_def]; exact mulVec_ascEigenvectorBasis hL ⟨1, by omega⟩,
      by rw [hu₁_eq]; simpa using dotProduct_ascEigenvectorBasis hL ⟨1, by omega⟩ ⟨1, by omega⟩, ?_⟩
    rw [← ascBasis_zero_dotProduct_iff_sum_eq_zero (by omega)
      (weightedCycleNetwork_connected (by omega) (cRand ω) hbc.pos), hu₁_eq]
    have hdot := dotProduct_ascEigenvectorBasis hL ⟨0, by omega⟩ ⟨1, by omega⟩
    simp only [Fin.ext_iff, zero_ne_one, ↓reduceIte] at hdot
    exact hdot
  let ζFn : (Fin n → ℝ) → ℝ := fun ω ↦ maxEdgeRes (cRand ω)
  let pairFn : (Fin n → ℝ) → Fin n × Fin n := fun ω ↦
    if hbc : IsBoundedConductance 2 (cRand ω) then
      let hex := exists_max_nearAntipodalChord_of_maxEdgeRes_le hbc.pos le_rfl (u₁Fn ω)
      (hex.choose, hex.choose_spec.choose)
    else (0, 0)
  let pFn : (Fin n → ℝ) → Fin n := fun ω ↦ (pairFn ω).1
  let qFn : (Fin n → ℝ) → Fin n := fun ω ↦ (pairFn ω).2
  have hpair_spec : ∀ ω (hbc : IsBoundedConductance 2 (cRand ω)),
      (pFn ω, qFn ω) ∈ nearAntipodalChords (cRand ω) (maxEdgeRes (cRand ω)) ∧
      ∀ pq ∈ nearAntipodalChords (cRand ω) (maxEdgeRes (cRand ω)),
        |u₁Fn ω pq.1 - u₁Fn ω pq.2| ≤ |u₁Fn ω (pFn ω) - u₁Fn ω (qFn ω)| := fun ω hbc ↦ by
    dsimp [pFn, qFn, pairFn]
    split_ifs
    exact (exists_max_nearAntipodalChord_of_maxEdgeRes_le hbc.pos le_rfl
      (u₁Fn ω)).choose_spec.choose_spec
  have hrand_ev := hrand hn_r' hP_iid hwRand_sc (by norm_num) hcrit u₁Fn hu₁Fn_spec ζFn pFn qFn
    (fun ω hbc ↦ ⟨le_rfl, maxEdgeRes_le_totalRes_div_eight hbc hn16, hpair_spec ω hbc⟩)
    pFn qFn hpair_spec
  have hmono : P.real {ω | ∃ hbc : IsBoundedConductance 2 (cRand ω),
      let L := (weightedCycleNetwork (by omega : 3 ≤ n) (cRand ω) hbc.pos).laplacianMatrix
      let supΔ := (admissibleChords n).sup' (admissibleChords_nonempty (by omega))
        (deltaGainSym2 L (wRand ω))
      (0 ≤ supΔ - deltaGain L (pFn ω) (qFn ω) (wRand ω) ∧
        supΔ - deltaGain L (pFn ω) (qFn ω) (wRand ω) ≤
          C_rand * (wRand ω / (n : ℝ)) *
            ((ζFn ω / totalRes (cRand ω)) ^ 2 +
              ((2 + Real.log (n : ℝ)) / (n : ℝ)) ^ (1 / 4 : ℝ))) ∧
      (0 ≤ supΔ - deltaGain L (pFn ω) (qFn ω) (wRand ω) ∧
        supΔ - deltaGain L (pFn ω) (qFn ω) (wRand ω) ≤
          C_rand * (wRand ω / (n : ℝ)) * ((2 + Real.log (n : ℝ)) / (n : ℝ)) ^ (1 / 4 : ℝ))} ≤
      P.real {ω | ∃ hbc : IsBoundedConductance 2 (cRand ω),
        let L := (weightedCycleNetwork (by omega : 3 ≤ n) (cRand ω) hbc.pos).laplacianMatrix
        let supΔ := (admissibleChords n).sup' (admissibleChords_nonempty (by omega))
          (deltaGainSym2 L (wRand ω))
        ∃ pNat qNat : Fin n,
          (pNat, qNat) ∈ nearAntipodalChords (cRand ω) (maxEdgeRes (cRand ω)) ∧
          0 ≤ supΔ - deltaGain L pNat qNat (wRand ω) ∧
          supΔ - deltaGain L pNat qNat (wRand ω) ≤
            C_rand * (wRand ω / (n : ℝ)) *
              (((2 : ℝ) + Real.log (n : ℝ)) / (n : ℝ)) ^ (1 / 4 : ℝ)} := by
    refine measureReal_mono (fun ω ⟨hbc, _, h0, hle⟩ ↦ ?_) (measure_ne_top P _)
    exact ⟨hbc, pFn ω, qFn ω, (hpair_spec ω hbc).1, h0, hle⟩
  exact ⟨n, hn4, C_opt, hC_opt, C_rand, hC_rand, hcDet_bd, hwDet_sc, hP_iid,
    hexp_pos, ⟨u₁Det, pDet, qDet, hu₁Det_eig, hu₁Det_norm, hu₁Det_sum, hpDet_mem,
      hdet_nat.2.1, hdet_nat.2.2⟩, hrand_ev.trans hmono⟩

/-- **Ratio-form nondegeneracy witness on weighted `C_4`**: for `c = ![2, 1, 2, 1]` and `w = 1`,
`IsBoundedConductance 2 c`, `IsNativeChordScale 2 c 1`, `algConn L = 2 < 4 = eigInc L 2`, and
`(1 / 4) * (eigInc L 2 - algConn L) ≤ Δ⋆(1)` (`c₀ = 1 / 4 ∈ (0, 1]`). -/
theorem exists_ratio_nondegeneracy_witness_fin4 :
    let c : Fin 4 → ℝ := ![2, 1, 2, 1]
    let hc : ∀ i : Fin 4, 0 < c i := fun i ↦ by fin_cases i <;> norm_num [c]
    let L := (weightedCycleNetwork (by omega : 3 ≤ 4) c hc).laplacianMatrix
    let ΔStar := (admissibleChords 4).sup' (admissibleChords_nonempty (by omega))
      (deltaGainSym2 L 1)
    IsBoundedConductance 2 c ∧
    IsNativeChordScale 2 c 1 ∧
    algConn L = 2 ∧
    eigInc L 2 = 4 ∧
    algConn L < eigInc L 2 ∧
    ((1 / 4 : ℝ) ∈ Ioc (0 : ℝ) 1) ∧
    (1 / 4 : ℝ) * (eigInc L 2 - algConn L) ≤ ΔStar := by
  intro c hc L ΔStar
  have heig := c4_2121_eigenvalues (hc := hc)
  set N := weightedCycleNetwork (by omega : 3 ≤ 4) c hc
  set hL := N.isHermitian_laplacianMatrix
  have h1 : algConn L = 2 := by
    rw [algConn_def, eigInc_eq_eigenvaluesInc hL (by omega), heig]; rfl
  have h2 : eigInc L 2 = 4 := by
    rw [eigInc_eq_eigenvaluesInc hL (by omega), heig]; rfl
  have hbd : IsBoundedConductance 2 c := fun i ↦ by fin_cases i <;> norm_num [c]
  have hw : IsNativeChordScale 2 c 1 := by
    refine ⟨zero_lt_one, ?_⟩
    have hS : meanRes c = 3 / 4 := by
      simp [meanRes_def, totalRes_def, edgeRes_def, c, Fin.sum_univ_four]; norm_num
    rw [hS]; norm_num
  have hΔ_ge : (5 / 2 : ℝ) ≤ algConn (chordLaplacian L 0 2 1) := by
    rw [algConn_chordLaplacian_eq_sInf (by omega) N.posSemidef_laplacianMatrix
      (N.laplacianMatrix_mulVec_const 1) 0 2 zero_le_one]
    have hv_mem : (3 : ℝ) ∈ {r : ℝ | ∃ x : Fin 4 → ℝ, (∑ i : Fin 4, x i = 0) ∧ x ⬝ᵥ x = 1 ∧
        r = x ⬝ᵥ L.mulVec x + 1 * (x 0 - x 2) ^ 2} := by
      refine ⟨(1 / 2 : ℝ) • ![1, 1, -1, -1], by simp [Fin.sum_univ_four],
        by simp [dotProduct, Fin.sum_univ_four]; norm_num, ?_⟩
      rw [weightedCycleNetwork_dotProduct_laplacianMatrix (by omega) c hc, Fin.sum_univ_four]
      simp [c]; norm_num
    refine le_csInf ⟨3, hv_mem⟩ ?_
    rintro _ ⟨x, hx_s, hx_n, rfl⟩
    rw [weightedCycleNetwork_dotProduct_laplacianMatrix (by omega) c hc, Fin.sum_univ_four]
    rw [Fin.sum_univ_four] at hx_s
    simp only [dotProduct, Fin.sum_univ_four] at hx_n
    change (5 / 2 : ℝ) ≤ 2 * (x 0 - x 1) ^ 2 + 1 * (x 1 - x 2) ^ 2 +
      2 * (x 2 - x 3) ^ 2 + 1 * (x 3 - x 0) ^ 2 + 1 * (x 0 - x 2) ^ 2
    have hid : 2 * (x 0 - x 1) ^ 2 + 1 * (x 1 - x 2) ^ 2 + 2 * (x 2 - x 3) ^ 2 +
        1 * (x 3 - x 0) ^ 2 + 1 * (x 0 - x 2) ^ 2 -
        (5 / 2 : ℝ) * (x 0 * x 0 + x 1 * x 1 + x 2 * x 2 + x 3 * x 3) =
        (1 / 8 : ℝ) * (3 * x 0 - x 1 - 3 * x 2 + x 3) ^ 2 +
        (1 / 8 : ℝ) * (x 0 - x 1 - x 2 + x 3) ^ 2 +
        (7 / 8 : ℝ) * (x 0 - x 1 + x 2 - x 3) ^ 2 -
        (5 / 8 : ℝ) * (x 0 + x 1 + x 2 + x 3) ^ 2 := by ring
    nlinarith [sq_nonneg (3 * x 0 - x 1 - 3 * x 2 + x 3),
      sq_nonneg (x 0 - x 1 - x 2 + x 3), sq_nonneg (x 0 - x 1 + x 2 - x 3)]
  have hadm02 : s((0 : Fin 4), 2) ∈ admissibleChords 4 := by
    rw [mem_admissibleChords_dist_iff]; decide
  have hgain_le : deltaGain L 0 2 1 ≤ ΔStar := by
    rw [← deltaGainSym2_mk L 1 0 2]; exact Finset.le_sup' (deltaGainSym2 L 1) hadm02
  have hratio : (1 / 4 : ℝ) * (eigInc L 2 - algConn L) ≤ ΔStar := by
    rw [deltaGain_def, h1] at hgain_le; linarith [h1, h2]
  exact ⟨hbd, hw, h1, h2, by linarith, ⟨by norm_num, by norm_num⟩, hratio⟩

end NonVacuityWitnesses

end Papers.arxiv_2605_24479

end
