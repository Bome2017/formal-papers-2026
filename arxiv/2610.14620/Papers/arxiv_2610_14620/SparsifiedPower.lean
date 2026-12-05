module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Natalia Hajlasz, Christopher Musco,
   Jonathan Weare, Robert J. Webber, "Dimension-independent eigenvalue approximation for sparse
   matrices", arXiv:2610.14620, https://arxiv.org/abs/2610.14620. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2610_14620.SparsifiedPowerSteps

/-!
# Sparsified Power Method Convergence (`thm:main_thm` and `alg:sparsified`)

Completes Step 4 and proves the main convergence theorem (`thm:main_thm`, `L272--294`) for both
the deterministically truncated power sequence (`IsTruncatedPowerSeq`, `eq:deterministic`) and
the pre-normalized sparsified power algorithm (`IsSparsifiedPowerAlgSeq`, `alg:sparsified`),
together with a concrete `Fin 20` (`m = 17`, `A 0 1 ≠ 0`) non-vacuity witness.

## Main declarations

- `thm_main_thm`: Convergence guarantee (`thm:main_thm`) for `IsTruncatedPowerSeq`.
- `thm_main_thm_alg`: Convergence guarantee (`thm:main_thm`) for `IsSparsifiedPowerAlgSeq`.
- `exists_nonvacuous_main_thm_witness`: Non-vacuity witness on a non-diagonal `20 × 20` matrix
  with `m = 17` confirming all hypotheses of `thm_main_thm` hold jointly.
- `exists_nonvacuous_main_thm_alg_witness`: Non-vacuity witness on a non-diagonal `20 × 20`
  matrix with `m = 17` confirming all hypotheses of `thm_main_thm_alg` hold jointly.

## Source correspondence

- `paper.tex` (`arXiv:2610.14620`):
  - Section 2.2 (`eq:deterministic`, `thm:main_thm`, `eq:the_guarantee`, L265--294):
    `thm_main_thm`.
  - Section 3.1 (`alg:sparsified`, L460--476): `thm_main_thm_alg`.
  - Section 5 (`sec:analysis_sparsified_power`, Step 4, L1060--1095): `thm_main_thm`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2610_14620

open scoped ComplexOrder InnerProductSpace Matrix

/-! ### 1. Step 4 and Main Theorem (`thm:main_thm`, `eq:deterministic`) -/

section MainTheorem

private lemma sparsifiedPower_normed_target {ι 𝕜 : Type*} [Fintype ι] [DecidableEq ι] [RCLike 𝕜]
    {A : Matrix ι ι 𝕜} {lam : Fin (Fintype.card ι) → ℝ}
    {v : OrthonormalBasis (Fin (Fintype.card ι)) 𝕜 (EuclideanSpace 𝕜 ι)}
    (hn : 2 ≤ Fintype.card ι) (hsys : IsEigenSystem A (Fintype.card ι) lam v)
    (hlam0 : lam ⟨0, by omega⟩ = 1) (hlam1 : |lam ⟨1, by omega⟩| < 1)
    {x₀ : EuclideanSpace 𝕜 ι} {x : ℕ → EuclideanSpace 𝕜 ι} {ε : ℝ} {k m q : ℕ}
    (hx₀ : ‖x₀‖ = 1) (hε : ε ∈ Set.Ioo 0 (‖⟪v ⟨0, by omega⟩, x₀⟫_𝕜‖ ^ 2))
    (hk : 1 ≤ k)
    (hcomp : bestSparseApproxSq (v ⟨0, by omega⟩) k ≤ (1 - |lam ⟨1, by omega⟩|) * ε / 10)
    (hm : (10 * k : ℝ) / ((1 - |lam ⟨1, by omega⟩|) ^ 2 *
      ‖⟪v ⟨0, by omega⟩, x₀⟫_𝕜‖ ^ 2) ≤ m)
    (hq : 5 / (2 * (1 - |lam ⟨1, by omega⟩|)) *
      Real.log (2 / (ε * ‖⟪v ⟨0, by omega⟩, x₀⟫_𝕜‖ ^ 2)) ≤ q)
    (hx : IsTruncatedPowerSeq A m x₀ x) :
    1 - ε / 2 ≤ ‖⟪v ⟨0, by omega⟩, x q⟫_𝕜‖ ^ 2 ∧ ‖x q‖ = 1 := by
  let i₀ : Fin (Fintype.card ι) := ⟨0, by omega⟩
  let i₁ : Fin (Fintype.card ι) := ⟨1, by omega⟩
  have hreach := sparsifiedPower_reach_and_preserve hn hsys hlam0 hlam1 hx₀ hε hk hcomp hm hx
  refine ⟨?_, (hreach q).1⟩
  let c : ℕ → ℝ := fun t ↦ ‖⟪v i₀, x t⟫_𝕜‖ ^ 2
  let g : ℝ := 1 - |lam i₁|
  let δ : ℝ := g / 2
  have hg_pos : 0 < g := sub_pos.mpr hlam1
  have hg_le : g ≤ 1 := by dsimp [g]; linarith only [abs_nonneg (lam i₁)]
  have hδ_pos : 0 < δ := half_pos hg_pos
  have hc0_pos : 0 < c 0 := by
    dsimp [c]
    rw [(isTruncatedPowerSeq_def A m x₀ x).mp hx |>.1]
    exact lt_trans hε.1 hε.2
  have hcx0 : c 0 = ‖⟪v i₀, x₀⟫_𝕜‖ ^ 2 := by
    dsimp [c]
    rw [(isTruncatedPowerSeq_def A m x₀ x).mp hx |>.1]
  have hc_le1 : ∀ t : ℕ, c t ≤ 1 := fun t ↦ by
    have hle : ‖⟪v i₀, x t⟫_𝕜‖ ≤ 1 := by
      calc
        ‖⟪v i₀, x t⟫_𝕜‖ ≤ ‖v i₀‖ * ‖x t‖ := norm_inner_le_norm _ _
        _ = 1 := by rw [v.norm_eq_one i₀, (hreach t).1, mul_one]
    dsimp [c]
    nlinarith only [hle, norm_nonneg ⟪v i₀, x t⟫_𝕜]
  have hε_lt1 : ε < 1 := by linarith only [hε.2, hcx0, hc_le1 0]
  by_contra hnot
  have hcq_lt : c q < 1 - ε / 2 := lt_of_not_ge hnot
  have hpres_add : ∀ t d : ℕ, 1 - ε / 2 ≤ c t → 1 - ε / 2 ≤ c (t + d) := fun t d ht ↦ by
    induction d with
    | zero => simpa using ht
    | succ d ih =>
      rw [← Nat.add_assoc]
      exact (hreach (t + d)).2.2.2 ih
  have hc_lt_all : ∀ t ≤ q, c t < 1 - ε / 2 := by
    intro t htq
    by_contra hge
    have hge' : 1 - ε / 2 ≤ c t := le_of_not_gt hge
    have hq_ge := hpres_add t (q - t) hge'
    rw [Nat.add_sub_cancel' htq] at hq_ge
    exact absurd hq_ge (not_le_of_gt hcq_lt)
  have h1c_pos : ∀ t ≤ q, 0 < 1 - c t := fun t htq ↦ by
    have h1 : c t < 1 - ε / 2 := hc_lt_all t htq
    linarith only [h1, hε.1]
  have hc_ge_c0 : ∀ t ≤ q, c 0 ≤ c t := fun t htq ↦ by
    have h0_lt : c 0 < 1 - ε / 2 := hc_lt_all 0 (Nat.zero_le q)
    have hmin := (hreach t).2.1
    rw [← hcx0, min_eq_left h0_lt.le] at hmin
    exact hmin
  have hratio_step : ∀ t < q, (1 + δ) * (c t / (1 - c t)) ≤ c (t + 1) / (1 - c (t + 1)) := by
    intro t htq
    have ht_le : t ≤ q := htq.le
    have htn_le : t + 1 ≤ q := htq
    have hden1 : 0 < 1 - c t := h1c_pos t ht_le
    have hden2 : 0 < 1 - c (t + 1) := h1c_pos (t + 1) htn_le
    have hgrow : c t + δ * c t * (1 - c t) ≤ c (t + 1) :=
      (hreach t).2.2.1 (hc_lt_all t ht_le)
    have hct_nn : 0 ≤ c t := sq_nonneg _
    have h1ct_nn : 0 ≤ 1 - c t := hden1.le
    have hfac_pos : 0 ≤ 1 + δ * c t := by positivity
    have hmul : (c t + δ * c t * (1 - c t)) * (1 + δ * c t) ≤ c (t + 1) * (1 + δ * c t) :=
      mul_le_mul_of_nonneg_right hgrow hfac_pos
    have hid_alg : (c t + δ * c t * (1 - c t)) * (1 + δ * c t) =
        (1 + δ) * c t + δ ^ 2 * c t ^ 2 * (1 - c t) := by ring
    have hquad_nn : 0 ≤ δ ^ 2 * c t ^ 2 * (1 - c t) := by positivity
    have hcross : (1 + δ) * c t * (1 - c (t + 1)) ≤ c (t + 1) * (1 - c t) := by
      linarith only [hmul, hid_alg, hquad_nn,
        show (1 + δ) * c t * (1 - c (t + 1)) - c (t + 1) * (1 - c t) =
          (1 + δ) * c t - c (t + 1) * (1 + δ * c t) by ring]
    rw [mul_div_assoc', div_le_div_iff₀ hden1 hden2]
    exact hcross
  have hratio_pow : ∀ t ≤ q, (1 + δ) ^ t * (c 0 / (1 - c 0)) ≤ c t / (1 - c t) := by
    intro t htq
    induction t with
    | zero => simp
    | succ t ih =>
      have h1 : (1 + δ) ^ t * (c 0 / (1 - c 0)) ≤ c t / (1 - c t) := ih (Nat.le_of_succ_le htq)
      have h2 := hratio_step t htq
      have h1δ_nn : 0 ≤ 1 + δ := by positivity
      calc
        (1 + δ) ^ (t + 1) * (c 0 / (1 - c 0))
            = (1 + δ) * ((1 + δ) ^ t * (c 0 / (1 - c 0))) := by ring
        _ ≤ (1 + δ) * (c t / (1 - c t)) := mul_le_mul_of_nonneg_left h1 h1δ_nn
        _ ≤ c (t + 1) / (1 - c (t + 1)) := h2
  have hlog_step : 2 / 5 * g ≤ Real.log (1 + δ) := by
    have hlog := two_mul_div_two_add_le_log_one_add hδ_pos.le
    have hfrac : 2 / 5 * g ≤ 2 * δ / (2 + δ) := by
      have h2δ_pos : 0 < 2 + δ := by linarith only [hδ_pos]
      rw [div_mul_eq_mul_div, div_le_div_iff₀ (by norm_num : (0 : ℝ) < 5) h2δ_pos]
      dsimp [δ]
      nlinarith only [hg_pos, hg_le]
    exact hfrac.trans hlog
  have hpow_ge : 2 / (ε * c 0) ≤ (1 + δ) ^ q := by
    have hε_pos : 0 < ε := hε.1
    have harg_pos : 0 < 2 / (ε * c 0) := by positivity
    have h1δ_pos : 0 < 1 + δ := by positivity
    have hlog_bd : Real.log (2 / (ε * c 0)) ≤ Real.log ((1 + δ) ^ q) := by
      have hq' : (5 / (2 * g)) * Real.log (2 / (ε * c 0)) ≤ (q : ℝ) := by
        simpa [g, hcx0] using hq
      have hmul : (2 / 5 * g) * ((5 / (2 * g)) * Real.log (2 / (ε * c 0))) ≤
          (2 / 5 * g) * (q : ℝ) :=
        mul_le_mul_of_nonneg_left hq' (by positivity)
      have hlhs : (2 / 5 * g) * ((5 / (2 * g)) * Real.log (2 / (ε * c 0))) =
          Real.log (2 / (ε * c 0)) := by
        field_simp [hg_pos.ne']
      have hrhs : (2 / 5 * g) * (q : ℝ) ≤ (q : ℝ) * Real.log (1 + δ) := by
        calc
          (2 / 5 * g) * (q : ℝ) ≤ Real.log (1 + δ) * (q : ℝ) :=
              mul_le_mul_of_nonneg_right hlog_step (Nat.cast_nonneg q)
          _ = (q : ℝ) * Real.log (1 + δ) := mul_comm _ _
      rw [Real.log_pow]
      linarith only [hmul, hlhs, hrhs]
    calc
      2 / (ε * c 0) = Real.exp (Real.log (2 / (ε * c 0))) := (Real.exp_log harg_pos).symm
      _ ≤ Real.exp (Real.log ((1 + δ) ^ q)) := Real.exp_le_exp.mpr hlog_bd
      _ = (1 + δ) ^ q := Real.exp_log (pow_pos h1δ_pos q)
  have hc0_ratio : c 0 ≤ c 0 / (1 - c 0) := by
    have hden0 : 0 < 1 - c 0 := h1c_pos 0 (Nat.zero_le q)
    have hden0_le : 1 - c 0 ≤ 1 := by linarith only [hc0_pos]
    exact (le_div_iff₀ hden0).mpr (by nlinarith only [hc0_pos, hden0_le])
  have h1cq_pos : 0 < 1 - c q := h1c_pos q le_rfl
  have hfinal_div : 2 / ε ≤ 1 / (1 - c q) := by
    calc
      2 / ε = (2 / (ε * c 0)) * c 0 := by field_simp [hε.1.ne', hc0_pos.ne']
      _ ≤ (1 + δ) ^ q * (c 0 / (1 - c 0)) :=
          mul_le_mul hpow_ge hc0_ratio hc0_pos.le (by positivity)
      _ ≤ c q / (1 - c q) := hratio_pow q le_rfl
      _ ≤ 1 / (1 - c q) := div_le_div_of_nonneg_right (hc_le1 q) h1cq_pos.le
  have hinv_le : 1 - c q ≤ ε / 2 := by
    rw [div_le_div_iff₀ hε.1 h1cq_pos] at hfinal_div
    linarith only [hfinal_div]
  linarith only [hcq_lt, hinv_le]

/-- Main theorem (`thm:main_thm`, `L272--294`): dimension-independent convergence guarantee for
the deterministically truncated power method (`eq:deterministic`). -/
theorem thm_main_thm {ι 𝕜 : Type*} [Fintype ι] [DecidableEq ι] [RCLike 𝕜]
    {A : Matrix ι ι 𝕜} {lam : Fin (Fintype.card ι) → ℝ}
    {v : OrthonormalBasis (Fin (Fintype.card ι)) 𝕜 (EuclideanSpace 𝕜 ι)}
    (hn : 2 ≤ Fintype.card ι) (hsys : IsEigenSystem A (Fintype.card ι) lam v)
    (hgap : |lam ⟨1, by omega⟩| < |lam ⟨0, by omega⟩|)
    {x₀ : EuclideanSpace 𝕜 ι} {x : ℕ → EuclideanSpace 𝕜 ι} {ε : ℝ} {k m q : ℕ}
    (hx₀ : ‖x₀‖ = 1) (hnnz : vecNnz x₀ ≤ m)
    (hov : ⟪v ⟨0, by omega⟩, x₀⟫_𝕜 ≠ 0)
    (hε : ε ∈ Set.Ioo 0 (‖⟪v ⟨0, by omega⟩, x₀⟫_𝕜‖ ^ 2))
    (hk : k = minCompressibilityIndex (v ⟨0, by omega⟩)
      ((1 - |lam ⟨1, by omega⟩ / lam ⟨0, by omega⟩|) * ε / 10))
    (hm : (10 * k : ℝ) / ((1 - |lam ⟨1, by omega⟩ / lam ⟨0, by omega⟩|) ^ 2 *
      ‖⟪v ⟨0, by omega⟩, x₀⟫_𝕜‖ ^ 2) ≤ m)
    (hq : 5 / (2 * (1 - |lam ⟨1, by omega⟩ / lam ⟨0, by omega⟩|)) *
      Real.log (2 / (ε * ‖⟪v ⟨0, by omega⟩, x₀⟫_𝕜‖ ^ 2)) ≤ q)
    (hx : IsTruncatedPowerSeq A m x₀ x) :
    1 - ε / 2 ≤ ‖⟪v ⟨0, by omega⟩, x q⟫_𝕜‖ ^ 2 ∧
      |lam ⟨0, by omega⟩ - RCLike.re ⟪x q, A.toEuclideanLin (x q)⟫_𝕜| ≤
        ε * |lam ⟨0, by omega⟩| ∧
      ‖x q‖ = 1 ∧ vecNnz (x q) ≤ m := by
  let i₀ : Fin (Fintype.card ι) := ⟨0, by omega⟩
  let i₁ : Fin (Fintype.card ι) := ⟨1, by omega⟩
  have hlam0_abs : 0 < |lam i₀| := lt_of_le_of_lt (abs_nonneg _) hgap
  have hlam0_ne : lam i₀ ≠ 0 := abs_pos.mp hlam0_abs
  have hov_pos : 0 < ‖⟪v i₀, x₀⟫_𝕜‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hov)
  have hov_le1 : ‖⟪v i₀, x₀⟫_𝕜‖ ^ 2 ≤ 1 := by
    have hle : ‖⟪v i₀, x₀⟫_𝕜‖ ≤ 1 := by
      calc
        ‖⟪v i₀, x₀⟫_𝕜‖ ≤ ‖v i₀‖ * ‖x₀‖ := norm_inner_le_norm _ _
        _ = 1 := by rw [v.norm_eq_one i₀, hx₀, mul_one]
    nlinarith only [hle, norm_nonneg ⟪v i₀, x₀⟫_𝕜]
  let c : ℝ := (lam i₀)⁻¹
  have hc_ne : c ≠ 0 := inv_ne_zero hlam0_ne
  let A' : Matrix ι ι 𝕜 := (c : 𝕜) • A
  let lam' : Fin (Fintype.card ι) → ℝ := fun i ↦ c * lam i
  have hsys' : IsEigenSystem A' (Fintype.card ι) lam' v := hsys.smul c
  have hlam0' : lam' i₀ = 1 := inv_mul_cancel₀ hlam0_ne
  have hlam1'_eq : |lam' i₁| = |lam i₁ / lam i₀| := by
    dsimp [lam', c]
    rw [abs_mul, abs_inv, inv_mul_eq_div, abs_div]
  have hlam1' : |lam' i₁| < 1 := by
    rw [hlam1'_eq, abs_div, div_lt_one hlam0_abs]
    exact hgap
  have hgap_eq : 1 - |lam' i₁| = 1 - |lam i₁ / lam i₀| := by rw [hlam1'_eq]
  let δ : ℝ := (1 - |lam' i₁|) * ε / 10
  have hδ0 : 0 ≤ δ := by
    have h1 : 0 < 1 - |lam' i₁| := sub_pos.mpr hlam1'
    have h2 : 0 < ε := hε.1
    positivity
  have hδ1 : δ < 1 := by
    have h1 : 1 - |lam' i₁| ≤ 1 := by linarith only [abs_nonneg (lam' i₁)]
    have h2 : ε < 1 := lt_of_lt_of_le hε.2 hov_le1
    have h3 : (1 - |lam' i₁|) * ε < 1 := by nlinarith only [hε.1, h1, h2, sub_pos.mpr hlam1']
    dsimp [δ]
    linarith only [h3]
  have hk_rw : k = minCompressibilityIndex (v i₀) δ := by
    dsimp [δ]
    rw [hgap_eq]
    exact hk
  have hk_ge1 : 1 ≤ k := by
    rw [hk_rw]
    exact one_le_minCompressibilityIndex (v.norm_eq_one i₀) hδ0 hδ1
  have hcomp : bestSparseApproxSq (v i₀) k ≤ (1 - |lam' i₁|) * ε / 10 := by
    rw [hk_rw]
    exact (bestSparseApproxSq_minCompressibilityIndex_le (v i₀) hδ0).1
  have hm' : (10 * k : ℝ) / ((1 - |lam' i₁|) ^ 2 * ‖⟪v i₀, x₀⟫_𝕜‖ ^ 2) ≤ m := by
    simpa [hgap_eq] using hm
  have hq' : 5 / (2 * (1 - |lam' i₁|)) * Real.log (2 / (ε * ‖⟪v i₀, x₀⟫_𝕜‖ ^ 2)) ≤ q := by
    simpa [hgap_eq] using hq
  have hε' : ε ∈ Set.Ioo 0 (‖⟪v i₀, x₀⟫_𝕜‖ ^ 2) := ⟨hε.1, by linarith only [hε.2, hov_pos]⟩
  obtain ⟨hx', hx'_prop⟩ := hx.smul_real hc_ne
  obtain ⟨hov_q', hnorm_q'⟩ :=
    sparsifiedPower_normed_target hn hsys' hlam0' hlam1' hx₀ hε' hk_ge1 hcomp hm' hq' hx'
  have hnorm_q : ‖x q‖ = 1 := by rw [← (hx'_prop q).1, hnorm_q']
  have hov_q : 1 - ε / 2 ≤ ‖⟪v i₀, x q⟫_𝕜‖ ^ 2 := by
    rwa [← (hx'_prop q).2.2 (v i₀)]
  have hA : A.IsHermitian := hsys.isHermitian
  have hl₁ : IsLeadingEigenpair A hA (lam i₀) (v i₀) :=
    hsys.isLeadingEigenpair_zero hA (by omega)
  have hray := rayleigh_error_le_of_overlap_sq hl₁ hnorm_q hov_q
  have hnnz_q : vecNnz (x q) ≤ m := by
    rw [isTruncatedPowerSeq_def] at hx
    cases q with
    | zero => rw [hx.1]; exact hnnz
    | succ q' =>
      obtain ⟨z, hz, hxq⟩ := (isTruncatedPowerStep_def A m (x q') (x (q' + 1))).mp (hx.2 q')
      rw [hxq]
      exact (vecNnz_smul_le _ z).trans hz.vecNnz_le
  exact ⟨hov_q, hray, hnorm_q, hnnz_q⟩

/-- Main theorem for `alg:sparsified` (`L460--476`): dimension-independent convergence guarantee for
the pre-normalized sparsified power algorithm `IsSparsifiedPowerAlgSeq`. -/
theorem thm_main_thm_alg {ι 𝕜 : Type*} [Fintype ι] [DecidableEq ι] [RCLike 𝕜]
    {A : Matrix ι ι 𝕜} {lam : Fin (Fintype.card ι) → ℝ}
    {v : OrthonormalBasis (Fin (Fintype.card ι)) 𝕜 (EuclideanSpace 𝕜 ι)}
    (hn : 2 ≤ Fintype.card ι) (hsys : IsEigenSystem A (Fintype.card ι) lam v)
    (hgap : |lam ⟨1, by omega⟩| < |lam ⟨0, by omega⟩|)
    {x₀ : EuclideanSpace 𝕜 ι} {x : ℕ → EuclideanSpace 𝕜 ι} {ε : ℝ} {k m q : ℕ}
    (hx₀ : ‖x₀‖ = 1) (hnnz : vecNnz x₀ ≤ m)
    (hov : ⟪v ⟨0, by omega⟩, x₀⟫_𝕜 ≠ 0)
    (hε : ε ∈ Set.Ioo 0 (‖⟪v ⟨0, by omega⟩, x₀⟫_𝕜‖ ^ 2))
    (hk : k = minCompressibilityIndex (v ⟨0, by omega⟩)
      ((1 - |lam ⟨1, by omega⟩ / lam ⟨0, by omega⟩|) * ε / 10))
    (hm : (10 * k : ℝ) / ((1 - |lam ⟨1, by omega⟩ / lam ⟨0, by omega⟩|) ^ 2 *
      ‖⟪v ⟨0, by omega⟩, x₀⟫_𝕜‖ ^ 2) ≤ m)
    (hq : 5 / (2 * (1 - |lam ⟨1, by omega⟩ / lam ⟨0, by omega⟩|)) *
      Real.log (2 / (ε * ‖⟪v ⟨0, by omega⟩, x₀⟫_𝕜‖ ^ 2)) ≤ q)
    (hx : IsSparsifiedPowerAlgSeq A m x₀ x) :
    1 - ε / 2 ≤ ‖⟪v ⟨0, by omega⟩, x q⟫_𝕜‖ ^ 2 ∧
      |lam ⟨0, by omega⟩ - RCLike.re ⟪x q, A.toEuclideanLin (x q)⟫_𝕜| ≤
        ε * |lam ⟨0, by omega⟩| ∧
      ‖x q‖ = 1 ∧ vecNnz (x q) ≤ m := by
  let i₀ : Fin (Fintype.card ι) := ⟨0, by omega⟩
  let i₁ : Fin (Fintype.card ι) := ⟨1, by omega⟩
  have hlam0_abs : 0 < |lam i₀| := lt_of_le_of_lt (abs_nonneg _) hgap
  have hlam0_ne : lam i₀ ≠ 0 := abs_pos.mp hlam0_abs
  have hov_le1 : ‖⟪v i₀, x₀⟫_𝕜‖ ^ 2 ≤ 1 := by
    have hle : ‖⟪v i₀, x₀⟫_𝕜‖ ≤ 1 := by
      calc
        ‖⟪v i₀, x₀⟫_𝕜‖ ≤ ‖v i₀‖ * ‖x₀‖ := norm_inner_le_norm _ _
        _ = 1 := by rw [v.norm_eq_one i₀, hx₀, mul_one]
    nlinarith only [hle, norm_nonneg ⟪v i₀, x₀⟫_𝕜]
  let c : ℝ := (lam i₀)⁻¹
  have hc_ne : c ≠ 0 := inv_ne_zero hlam0_ne
  let A' : Matrix ι ι 𝕜 := (c : 𝕜) • A
  let lam' : Fin (Fintype.card ι) → ℝ := fun i ↦ c * lam i
  have hsys' : IsEigenSystem A' (Fintype.card ι) lam' v := hsys.smul c
  have hlam0' : lam' i₀ = 1 := inv_mul_cancel₀ hlam0_ne
  have hlam1'_eq : |lam' i₁| = |lam i₁ / lam i₀| := by
    dsimp [lam', c]
    rw [abs_mul, abs_inv, inv_mul_eq_div, abs_div]
  have hlam1' : |lam' i₁| < 1 := by
    rw [hlam1'_eq, abs_div, div_lt_one hlam0_abs]
    exact hgap
  have hgap_eq : 1 - |lam' i₁| = 1 - |lam i₁ / lam i₀| := by rw [hlam1'_eq]
  let δ : ℝ := (1 - |lam' i₁|) * ε / 10
  have hδ0 : 0 ≤ δ := by
    have h1 : 0 < 1 - |lam' i₁| := sub_pos.mpr hlam1'
    have h2 : 0 < ε := hε.1
    positivity
  have hδ1 : δ < 1 := by
    have h1 : 1 - |lam' i₁| ≤ 1 := by linarith only [abs_nonneg (lam' i₁)]
    have h2 : ε < 1 := lt_of_lt_of_le hε.2 hov_le1
    have h3 : (1 - |lam' i₁|) * ε < 1 := by nlinarith only [hε.1, h1, h2, sub_pos.mpr hlam1']
    dsimp [δ]
    linarith only [h3]
  have hk_rw : k = minCompressibilityIndex (v i₀) δ := by
    dsimp [δ]
    rw [hgap_eq]
    exact hk
  have hk_ge1 : 1 ≤ k := by
    rw [hk_rw]
    exact one_le_minCompressibilityIndex (v.norm_eq_one i₀) hδ0 hδ1
  have hcomp : bestSparseApproxSq (v i₀) k ≤ (1 - |lam' i₁|) * ε / 10 := by
    rw [hk_rw]
    exact (bestSparseApproxSq_minCompressibilityIndex_le (v i₀) hδ0).1
  have hm' : (10 * k : ℝ) / ((1 - |lam' i₁|) ^ 2 * ‖⟪v i₀, x₀⟫_𝕜‖ ^ 2) ≤ m := by
    simpa [hgap_eq] using hm
  have hε01 : ε ∈ Set.Ioo 0 1 := ⟨hε.1, lt_of_lt_of_le hε.2 hov_le1⟩
  have hsys_raw := (isEigenSystem_def A (Fintype.card ι) lam v).mp hsys
  rw [isSparsifiedPowerAlgSeq_def] at hx
  let s : ℝ := if 0 < c then 1 else -1
  have hs_abs : |s| = 1 := by dsimp [s]; split_ifs <;> norm_num
  have hs_pow_abs : ∀ t : ℕ, |s ^ t| = 1 := fun t ↦ by rw [abs_pow, hs_abs, one_pow]
  let x' : ℕ → EuclideanSpace 𝕜 ι := fun t ↦ ((s ^ t : ℝ) : 𝕜) • x t
  have hinv : ∀ t : ℕ, ‖x' t‖ = 1 ∧
      min (‖⟪v i₀, x₀⟫_𝕜‖ ^ 2) (1 - ε / 2) ≤ ‖⟪v i₀, x' t⟫_𝕜‖ ^ 2 ∧
      IsTruncatedPowerStep A m (x t) (x (t + 1)) := by
    intro t
    induction t with
    | zero =>
      have hx'0 : x' 0 = x₀ := by dsimp [x']; rw [pow_zero, RCLike.ofReal_one, one_smul, hx.1]
      have h0_norm : ‖x' 0‖ = 1 := by rw [hx'0, hx₀]
      have h0_reg : min (‖⟪v i₀, x₀⟫_𝕜‖ ^ 2) (1 - ε / 2) ≤ ‖⟪v i₀, x' 0⟫_𝕜‖ ^ 2 := by
        rw [hx'0]
        exact min_le_left _ _
      have hinner0 : ⟪v i₀, x 0⟫_𝕜 ≠ 0 := by rw [hx.1]; exact hov
      have hAx0 : A.toEuclideanLin (x 0) ≠ 0 := by
        intro h0
        have hinner := inner_toEuclideanLin_basis A v lam hsys_raw.1 (x 0) i₀
        rw [h0, inner_zero_right] at hinner
        exact hinner0
          ((mul_eq_zero.mp hinner.symm).resolve_left (RCLike.ofReal_ne_zero.mpr hlam0_ne))
      have hstep0 : IsTruncatedPowerStep A m (x 0) (x 1) :=
        (isTruncatedPowerStep_iff_normed A m hAx0).mpr (hx.2 0)
      exact ⟨h0_norm, h0_reg, hstep0⟩
    | succ t ih =>
      have hstep' : IsTruncatedPowerStep A' m (x' t) (x' (t + 1)) := by
        have hraw := IsTruncatedPowerStep.smul_real ih.2.2 hc_ne (s ^ t) (hs_pow_abs t)
        have hs_next : (if 0 < c then s ^ t else -(s ^ t)) = s ^ (t + 1) := by
          dsimp [s]
          split_ifs <;> simp [pow_succ]
        dsimp only [x']
        rwa [hs_next] at hraw
      have hprog := sparsifiedPower_oneStep_progress hn hsys' hlam0' hlam1' hx₀ hε01 hε.2 hk_ge1
        hcomp hm' ih.1 ih.2.1 hstep'
      have hx'_ct_le1 : ‖⟪v i₀, x' t⟫_𝕜‖ ^ 2 ≤ 1 := by
        have hle : ‖⟪v i₀, x' t⟫_𝕜‖ ≤ 1 := by
          calc
            ‖⟪v i₀, x' t⟫_𝕜‖ ≤ ‖v i₀‖ * ‖x' t‖ := norm_inner_le_norm _ _
            _ = 1 := by rw [v.norm_eq_one i₀, ih.1, mul_one]
        nlinarith only [hle, norm_nonneg ⟪v i₀, x' t⟫_𝕜]
      let g' : ℝ := 1 - |lam' i₁|
      have hg'_pos : 0 < g' := sub_pos.mpr hlam1'
      have hg'_le : g' ≤ 1 := by dsimp [g']; linarith only [abs_nonneg (lam' i₁)]
      have hreg_next : min (‖⟪v i₀, x₀⟫_𝕜‖ ^ 2) (1 - ε / 2) ≤ ‖⟪v i₀, x' (t + 1)⟫_𝕜‖ ^ 2 := by
        rcases lt_or_ge (‖⟪v i₀, x' t⟫_𝕜‖ ^ 2) (1 - ε / 2) with hlt | hge
        · have hc0_le : ‖⟪v i₀, x₀⟫_𝕜‖ ^ 2 ≤ ‖⟪v i₀, x' t⟫_𝕜‖ ^ 2 := by
            rcases le_total (‖⟪v i₀, x₀⟫_𝕜‖ ^ 2) (1 - ε / 2) with hmin | hmin
            · rw [min_eq_left hmin] at ih; exact ih.2.1
            · rw [min_eq_right hmin] at ih; linarith only [ih.2.1, hlt]
          have hprod : ε / 3 ≤ ‖⟪v i₀, x' t⟫_𝕜‖ ^ 2 * (1 - ‖⟪v i₀, x' t⟫_𝕜‖ ^ 2) := by
            rcases le_or_gt (‖⟪v i₀, x' t⟫_𝕜‖ ^ 2) (2 / 3 : ℝ) with h23 | h23
            · have h1 : ε < ‖⟪v i₀, x' t⟫_𝕜‖ ^ 2 := lt_of_lt_of_le hε.2 hc0_le
              have h2 : (1 / 3 : ℝ) ≤ 1 - ‖⟪v i₀, x' t⟫_𝕜‖ ^ 2 := by linarith only [h23]
              nlinarith only [hε01.1, h1, h2]
            · have h2 : ε / 2 < 1 - ‖⟪v i₀, x' t⟫_𝕜‖ ^ 2 := by linarith only [hlt]
              nlinarith only [hε01.1, h23, h2]
          have hnn : 0 ≤ g' * (‖⟪v i₀, x' t⟫_𝕜‖ ^ 2 * (1 - ‖⟪v i₀, x' t⟫_𝕜‖ ^ 2) - ε / 6) :=
            mul_nonneg hg'_pos.le (by linarith only [hprod, hε01.1])
          have hge_ct : ‖⟪v i₀, x' t⟫_𝕜‖ ^ 2 ≤ ‖⟪v i₀, x' (t + 1)⟫_𝕜‖ ^ 2 := by
            dsimp [g'] at hnn
            linarith only [hprog.2, hnn]
          exact ih.2.1.trans hge_ct
        · let a : ℝ := 1 - ε / 2
          let ct : ℝ := ‖⟪v i₀, x' t⟫_𝕜‖ ^ 2
          have ha_lt1 : a < 1 := by dsimp [a]; linarith only [hε01.1]
          have hdiff_factor :
              ct + g' * (ct * (1 - ct) - ε / 6) - (a + g' * (a * (1 - a) - ε / 6)) =
                (ct - a) * (1 + g' * (1 - (ct + a))) := by ring
          have hfac_nn : 0 ≤ (ct - a) * (1 + g' * (1 - (ct + a))) := by
            apply mul_nonneg (sub_nonneg.mpr hge)
            have h1sa : -1 ≤ 1 - (ct + a) := by linarith only [hx'_ct_le1, ha_lt1]
            have hg1sa : -g' ≤ g' * (1 - (ct + a)) := by nlinarith only [hg'_pos, h1sa]
            linarith only [hg'_le, hg1sa]
          have hfa : a + g' * (a * (1 - a) - ε / 6) = a + g' * (ε * (4 - 3 * ε) / 12) := by
            dsimp [a]; ring
          have hfa_ge : a ≤ a + g' * (ε * (4 - 3 * ε) / 12) := by
            have hpos : 0 < ε * (4 - 3 * ε) / 12 := by nlinarith only [hε01.1, hε01.2]
            linarith only [mul_pos hg'_pos hpos]
          have hpres : 1 - ε / 2 ≤ ‖⟪v i₀, x' (t + 1)⟫_𝕜‖ ^ 2 := by
            change a ≤ ‖⟪v i₀, x' (t + 1)⟫_𝕜‖ ^ 2
            dsimp [ct, g'] at hdiff_factor hfac_nn hfa hfa_ge ⊢
            linarith only [hprog.2, hdiff_factor, hfac_nn, hfa, hfa_ge]
          exact (min_le_right _ _).trans hpres
      have hreg_pos : 0 < ‖⟪v i₀, x' (t + 1)⟫_𝕜‖ ^ 2 := by
        have hmin_pos : 0 < min (‖⟪v i₀, x₀⟫_𝕜‖ ^ 2) (1 - ε / 2) :=
          lt_min (lt_trans hε01.1 hε.2) (by linarith only [hε01.2])
        exact lt_of_lt_of_le hmin_pos hreg_next
      have hinner_next : ⟪v i₀, x (t + 1)⟫_𝕜 ≠ 0 := by
        intro h0
        have heq : ‖⟪v i₀, x' (t + 1)⟫_𝕜‖ = ‖⟪v i₀, x (t + 1)⟫_𝕜‖ := by
          dsimp [x']
          rw [inner_smul_right, norm_mul, RCLike.norm_ofReal, hs_pow_abs, one_mul]
        rw [heq, h0, norm_zero, zero_pow (by decide)] at hreg_pos
        exact lt_irrefl 0 hreg_pos
      have hAx_next : A.toEuclideanLin (x (t + 1)) ≠ 0 := by
        intro h0
        have hinner := inner_toEuclideanLin_basis A v lam hsys_raw.1 (x (t + 1)) i₀
        rw [h0, inner_zero_right] at hinner
        exact hinner_next
          ((mul_eq_zero.mp hinner.symm).resolve_left (RCLike.ofReal_ne_zero.mpr hlam0_ne))
      have hstep_next : IsTruncatedPowerStep A m (x (t + 1)) (x (t + 2)) :=
        (isTruncatedPowerStep_iff_normed A m hAx_next).mpr (hx.2 (t + 1))
      exact ⟨hprog.1, hreg_next, hstep_next⟩
  have hseq : IsTruncatedPowerSeq A m x₀ x :=
    (isTruncatedPowerSeq_def A m x₀ x).mpr ⟨hx.1, fun t ↦ (hinv t).2.2⟩
  exact thm_main_thm hn hsys hgap hx₀ hnnz hov hε hk hm hq hseq

/-- Equivalence (`paper.tex` L308--311): for unit vectors `v₁` and `vHat`, the squared overlap
guarantee `1 - ε / 2 ≤ |⟪v₁, vHat⟫|²` holds if and only if the optimal collinear approximation
satisfies `‖v₁ - ⟪vHat, v₁⟫ • vHat‖² ≤ ε / 2`. -/
theorem overlap_sq_ge_iff_norm_sub_proj_sq_le {ι 𝕜 : Type*} [Fintype ι] [RCLike 𝕜]
    {v₁ vHat : EuclideanSpace 𝕜 ι} (hv₁ : ‖v₁‖ = 1) (hvHat : ‖vHat‖ = 1) (ε : ℝ) :
    1 - ε / 2 ≤ ‖⟪v₁, vHat⟫_𝕜‖ ^ 2 ↔ ‖v₁ - ⟪vHat, v₁⟫_𝕜 • vHat‖ ^ 2 ≤ ε / 2 := by
  let c : 𝕜 := ⟪vHat, v₁⟫_𝕜
  have hnorm_c : ‖c‖ = ‖⟪v₁, vHat⟫_𝕜‖ := by
    dsimp only [c]
    rw [← inner_conj_symm, RCLike.norm_conj]
  have hid : ‖v₁ - c • vHat‖ ^ 2 = 1 - ‖⟪v₁, vHat⟫_𝕜‖ ^ 2 := by
    have hre_inner : RCLike.re ⟪v₁, c • vHat⟫_𝕜 = ‖⟪v₁, vHat⟫_𝕜‖ ^ 2 := by
      have hc : ⟪v₁, c • vHat⟫_𝕜 = ((‖c‖ ^ 2 : ℝ) : 𝕜) := by
        rw [inner_smul_right, ← inner_conj_symm v₁ vHat]
        change c * starRingEnd 𝕜 c = _
        rw [RCLike.mul_conj]
        norm_cast
      rw [hc, RCLike.ofReal_re, hnorm_c]
    rw [@norm_sub_sq 𝕜, hv₁, one_pow, norm_smul, hvHat, mul_one, hnorm_c, hre_inner]
    ring
  change 1 - ε / 2 ≤ ‖⟪v₁, vHat⟫_𝕜‖ ^ 2 ↔ ‖v₁ - c • vHat‖ ^ 2 ≤ ε / 2
  rw [hid]
  constructor <;> intro h <;> linarith

/-- Every iterate of `alg:sparsified` (`IsSparsifiedPowerAlgSeq`) maintains `vecNnz (x t) ≤ m`
(`paper.tex` L501). -/
theorem isSparsifiedPowerAlgSeq_vecNnz_le {ι 𝕜 : Type*} [Fintype ι] [DecidableEq ι] [RCLike 𝕜]
    {A : Matrix ι ι 𝕜} {m : ℕ} {x₀ : EuclideanSpace 𝕜 ι} {x : ℕ → EuclideanSpace 𝕜 ι}
    (hnnz : vecNnz x₀ ≤ m) (hx : IsSparsifiedPowerAlgSeq A m x₀ x) (t : ℕ) :
    vecNnz (x t) ≤ m := by
  rw [isSparsifiedPowerAlgSeq_def] at hx
  cases t with
  | zero => rw [hx.1]; exact hnnz
  | succ t =>
    obtain ⟨z, hz, hxt⟩ := hx.2 t
    rw [hxt]
    exact (vecNnz_smul_le _ z).trans hz.vecNnz_le

/-- Every iterate of `alg:sparsified_greedy` (`IsTruncatedSubmatrixSeq`) maintains
`vecNnz (x t) ≤ m` (`paper.tex` L501). -/
theorem isTruncatedSubmatrixSeq_vecNnz_le {ι 𝕜 : Type*} [Fintype ι] [DecidableEq ι] [RCLike 𝕜]
    {A : Matrix ι ι 𝕜} {hA : A.IsHermitian} {m : ℕ} {x₀ : EuclideanSpace 𝕜 ι}
    {lam : ℕ → ℝ} {x : ℕ → EuclideanSpace 𝕜 ι}
    (hnnz : vecNnz x₀ ≤ m) (hx : IsTruncatedSubmatrixSeq A hA m x₀ lam x) (t : ℕ) :
    vecNnz (x t) ≤ m := by
  rw [isTruncatedSubmatrixSeq_def] at hx
  cases t with
  | zero => rw [hx.1]; exact hnnz
  | succ t =>
    obtain ⟨z, hz, xTilde, -, hxt⟩ := hx.2 t
    rw [hxt, vecNnz_def]
    exact (Finset.card_le_card (vecSupport_embedVec_subset _ _)).trans
      (by rw [← vecNnz_def]; exact hz.vecNnz_le)

end MainTheorem

/-! ### 2. Non-Vacuity Witness on `Fin 20` (`m = 17`, `A 0 1 ≠ 0`) -/

section NonVacuity

private noncomputable def witnessV1 : EuclideanSpace ℝ (Fin 20) :=
  WithLp.toLp 2 fun i : Fin 20 ↦ if i = 0 then (40 / 41 : ℝ) else if i = 1 then (9 / 41 : ℝ) else 0

private noncomputable def witnessV2 : EuclideanSpace ℝ (Fin 20) :=
  WithLp.toLp 2 fun i : Fin 20 ↦ if i = 0 then (-9 / 41 : ℝ) else if i = 1 then (40 / 41 : ℝ) else 0

private def witnessBasisVec (j : Fin 20) : EuclideanSpace ℝ (Fin 20) :=
  WithLp.toLp 2 fun i : Fin 20 ↦ if i = j then (1 : ℝ) else 0

private noncomputable def witnessVec (j : Fin 20) : EuclideanSpace ℝ (Fin 20) :=
  if j = 0 then witnessV1 else if j = 1 then witnessV2 else witnessBasisVec j

private lemma witness_sum_01 (f : Fin 20 → ℝ) (hf : ∀ k : Fin 20, k ≠ 0 → k ≠ 1 → f k = 0) :
    ∑ k : Fin 20, f k = f 0 + f 1 := by
  have hne : (1 : Fin 20) ∈ Finset.univ.erase (0 : Fin 20) := by
    rw [Finset.mem_erase]
    exact ⟨by decide, Finset.mem_univ _⟩
  rw [← Finset.add_sum_erase Finset.univ f (Finset.mem_univ (0 : Fin 20)),
    ← Finset.add_sum_erase (Finset.univ.erase 0) f hne]
  have hzero : ∑ k ∈ (Finset.univ.erase (0 : Fin 20)).erase 1, f k = 0 := by
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    rw [Finset.mem_erase, Finset.mem_erase] at hk
    exact hf k hk.2.1 hk.1
  rw [hzero, add_zero]

private lemma witnessVec_inner (i j : Fin 20) :
    ⟪witnessVec i, witnessVec j⟫_ℝ = if i = j then 1 else 0 := by
  rw [PiLp.inner_apply]
  simp only [RCLike.inner_apply, conj_trivial]
  have h01_zero : ∀ u v : EuclideanSpace ℝ (Fin 20),
      (∀ k : Fin 20, k ≠ 0 → k ≠ 1 → u.ofLp k = 0) →
      ∑ k : Fin 20, v.ofLp k * u.ofLp k = v.ofLp 0 * u.ofLp 0 + v.ofLp 1 * u.ofLp 1 := by
    intro u v hu
    exact witness_sum_01 _ fun k hk0 hk1 ↦ by simp [hu k hk0 hk1]
  have hv1_supp : ∀ k : Fin 20, k ≠ 0 → k ≠ 1 → witnessV1.ofLp k = 0 := fun k h0 h1 ↦ by
    change (if k = 0 then (40 / 41 : ℝ) else if k = 1 then (9 / 41 : ℝ) else 0) = 0
    simp [h0, h1]
  have hv2_supp : ∀ k : Fin 20, k ≠ 0 → k ≠ 1 → witnessV2.ofLp k = 0 := fun k h0 h1 ↦ by
    change (if k = 0 then (-9 / 41 : ℝ) else if k = 1 then (40 / 41 : ℝ) else 0) = 0
    simp [h0, h1]
  by_cases hi0 : i = 0
  · subst hi0
    by_cases hj0 : j = 0
    · subst hj0
      simp only [witnessVec, ↓reduceIte]
      rw [h01_zero _ _ hv1_supp]
      change (40 / 41 : ℝ) * (40 / 41) + (9 / 41) * (9 / 41) = 1
      norm_num
    · by_cases hj1 : j = 1
      · subst hj1
        simp only [witnessVec, ↓reduceIte]
        change ∑ k : Fin 20, witnessV2.ofLp k * witnessV1.ofLp k = 0
        rw [h01_zero _ _ hv1_supp]
        change (-9 / 41 : ℝ) * (40 / 41) + (40 / 41) * (9 / 41) = 0
        norm_num
      · simp only [witnessVec, ↓reduceIte, hj0, hj1]
        rw [ite_eq_right (Ne.symm hj0)]
        refine Finset.sum_eq_zero fun k _ ↦ ?_
        change (if k = j then (1 : ℝ) else 0) * witnessV1.ofLp k = 0
        by_cases hkj : k = j
        · subst hkj; simp [hv1_supp k hj0 hj1]
        · simp [hkj]
  · by_cases hi1 : i = 1
    · subst hi1
      by_cases hj0 : j = 0
      · subst hj0
        simp only [witnessVec, ↓reduceIte, Fin.one_eq_zero_iff]
        change ∑ k : Fin 20, witnessV1.ofLp k * witnessV2.ofLp k = 0
        rw [h01_zero _ _ hv2_supp]
        change (40 / 41 : ℝ) * (-9 / 41) + (9 / 41) * (40 / 41) = 0
        norm_num
      · by_cases hj1 : j = 1
        · subst hj1
          simp only [witnessVec, ↓reduceIte]
          change ∑ k : Fin 20, witnessV2.ofLp k * witnessV2.ofLp k = 1
          rw [h01_zero _ _ hv2_supp]
          change (-9 / 41 : ℝ) * (-9 / 41) + (40 / 41) * (40 / 41) = 1
          norm_num
        · simp only [witnessVec, ↓reduceIte, hj0, hj1, ite_eq_right (Ne.symm hj1)]
          refine Finset.sum_eq_zero fun k _ ↦ ?_
          change (if k = j then (1 : ℝ) else 0) * witnessV2.ofLp k = 0
          by_cases hkj : k = j
          · subst hkj; simp [hv2_supp k hj0 hj1]
          · simp [hkj]
    · simp only [witnessVec, hi0, hi1, ↓reduceIte]
      have he_sum : ∀ u : EuclideanSpace ℝ (Fin 20),
          ∑ k : Fin 20, u.ofLp k * (witnessBasisVec i).ofLp k = u.ofLp i := fun u ↦ by
        rw [Finset.sum_eq_single i]
        · change u.ofLp i * (if i = i then (1 : ℝ) else 0) = u.ofLp i
          simp
        · intro k _ hki
          change u.ofLp k * (if k = i then (1 : ℝ) else 0) = 0
          simp [hki]
        · intro hi; exact absurd (Finset.mem_univ i) hi
      rw [he_sum]
      by_cases hj0 : j = 0
      · subst hj0
        simp only [↓reduceIte, ite_eq_right hi0]
        exact hv1_supp i hi0 hi1
      · by_cases hj1 : j = 1
        · subst hj1
          simp only [↓reduceIte, Fin.one_eq_zero_iff, ite_eq_right hi1]
          exact hv2_supp i hi0 hi1
        · simp only [hj0, hj1, ↓reduceIte]
          change (if i = j then (1 : ℝ) else 0) = if i = j then 1 else 0
          rfl

private lemma witnessVec_orthonormal : Orthonormal ℝ witnessVec := by
  refine orthonormal_iff_ite.mpr fun i j ↦ ?_
  simpa using witnessVec_inner i j

/-- Non-vacuity witness on `Fin 20` with `m = 17` (`17 < 20`), `q = 4`, and a non-diagonal real
symmetric matrix `A` (`A 0 1 ≠ 0`), showing that all hypotheses of `thm_main_thm` hold jointly
and entail its convergence conclusion. -/
theorem exists_nonvacuous_main_thm_witness :
    ∃ (A : Matrix (Fin 20) (Fin 20) ℝ) (lam : Fin 20 → ℝ)
      (v : OrthonormalBasis (Fin 20) ℝ (EuclideanSpace ℝ (Fin 20)))
      (x₀ : EuclideanSpace ℝ (Fin 20)) (x : ℕ → EuclideanSpace ℝ (Fin 20))
      (ε : ℝ) (k m q : ℕ),
      m = 17 ∧ m < Fintype.card (Fin 20) ∧ A 0 1 ≠ 0 ∧
      IsEigenSystem A (Fintype.card (Fin 20)) lam v ∧
      |lam ⟨1, by omega⟩| < |lam ⟨0, by omega⟩| ∧
      ‖x₀‖ = 1 ∧ vecNnz x₀ ≤ m ∧
      ⟪v ⟨0, by omega⟩, x₀⟫_ℝ ≠ 0 ∧
      ε ∈ Set.Ioo 0 (‖⟪v ⟨0, by omega⟩, x₀⟫_ℝ‖ ^ 2) ∧
      k = minCompressibilityIndex (v ⟨0, by omega⟩)
        ((1 - |lam ⟨1, by omega⟩ / lam ⟨0, by omega⟩|) * ε / 10) ∧
      (10 * k : ℝ) / ((1 - |lam ⟨1, by omega⟩ / lam ⟨0, by omega⟩|) ^ 2 *
        ‖⟪v ⟨0, by omega⟩, x₀⟫_ℝ‖ ^ 2) ≤ m ∧
      5 / (2 * (1 - |lam ⟨1, by omega⟩ / lam ⟨0, by omega⟩|)) *
        Real.log (2 / (ε * ‖⟪v ⟨0, by omega⟩, x₀⟫_ℝ‖ ^ 2)) ≤ q ∧
      IsTruncatedPowerSeq A m x₀ x ∧
      (1 - ε / 2 ≤ ‖⟪v ⟨0, by omega⟩, x q⟫_ℝ‖ ^ 2 ∧
        |lam ⟨0, by omega⟩ - RCLike.re ⟪x q, A.toEuclideanLin (x q)⟫_ℝ| ≤
          ε * |lam ⟨0, by omega⟩| ∧
        ‖x q‖ = 1 ∧ vecNnz (x q) ≤ m) := by
  have hcard : Fintype.card (Fin 20) = Module.finrank ℝ (EuclideanSpace ℝ (Fin 20)) := by
    rw [Fintype.card_fin, finrank_euclideanSpace, Fintype.card_fin]
  let bas := basisOfOrthonormalOfCardEqFinrank witnessVec_orthonormal hcard
  have hcoe : (bas : Fin 20 → EuclideanSpace ℝ (Fin 20)) = witnessVec := by
    ext i p
    simp [bas, coe_basisOfOrthonormalOfCardEqFinrank]
  let v : OrthonormalBasis (Fin 20) ℝ (EuclideanSpace ℝ (Fin 20)) :=
    bas.toOrthonormalBasis (by rw [hcoe]; exact witnessVec_orthonormal)
  have hv_eq : ∀ j : Fin 20, v j = witnessVec j := fun j ↦ by
    change (bas.toOrthonormalBasis _) j = witnessVec j
    rw [Module.Basis.coe_toOrthonormalBasis, hcoe]
  let A : Matrix (Fin 20) (Fin 20) ℝ :=
    Matrix.of fun i j ↦ (1 / 5 : ℝ) * (if i = j then 1 else 0) +
      (4 / 5 : ℝ) * (witnessV1.ofLp i * witnessV1.ofLp j)
  let lam : Fin 20 → ℝ := fun j ↦ if j = 0 then 1 else 1 / 5
  let x₀ : EuclideanSpace ℝ (Fin 20) := witnessBasisVec 0
  let ε : ℝ := 4 / 5
  let k : ℕ := 1
  let m : ℕ := 17
  let q : ℕ := 4
  let x : ℕ → EuclideanSpace ℝ (Fin 20) :=
    Nat.rec x₀ fun _ cur ↦
      let z := topKTruncate m (A.toEuclideanLin cur)
      (‖z‖ : ℝ)⁻¹ • z
  have hA01 : A 0 1 ≠ 0 := by
    change (1 / 5 : ℝ) * (if (0 : Fin 20) = 1 then 1 else 0) +
        (4 / 5 : ℝ) * (witnessV1.ofLp 0 * witnessV1.ofLp 1) ≠ 0
    have h0 : witnessV1.ofLp 0 = 40 / 41 := by
      change (if (0 : Fin 20) = 0 then (40 / 41 : ℝ)
        else if (0 : Fin 20) = 1 then (9 / 41 : ℝ) else 0) = 40 / 41
      simp
    have h1 : witnessV1.ofLp 1 = 9 / 41 := by
      change (if (1 : Fin 20) = 0 then (40 / 41 : ℝ)
        else if (1 : Fin 20) = 1 then (9 / 41 : ℝ) else 0) = 9 / 41
      simp
    rw [h0, h1]
    norm_num
  have hAx_formula : ∀ y : EuclideanSpace ℝ (Fin 20),
      A.toEuclideanLin y = (1 / 5 : ℝ) • y + ((4 / 5 : ℝ) * ⟪witnessV1, y⟫_ℝ) • witnessV1 := by
    intro y
    apply WithLp.ofLp_injective 2
    ext i
    simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
      PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    change ∑ j : Fin 20, ((1 / 5 : ℝ) * (if i = j then 1 else 0) +
        (4 / 5 : ℝ) * (witnessV1.ofLp i * witnessV1.ofLp j)) * y.ofLp j =
      1 / 5 * y.ofLp i + 4 / 5 * ⟪witnessV1, y⟫_ℝ * witnessV1.ofLp i
    simp_rw [add_mul, Finset.sum_add_distrib]
    have h1 : ∑ j : Fin 20, (1 / 5 : ℝ) * (if i = j then 1 else 0) * y.ofLp j =
        1 / 5 * y.ofLp i := by
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hji; simp [hji.symm]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    have h2 : ∑ j : Fin 20, (4 / 5 : ℝ) * (witnessV1.ofLp i * witnessV1.ofLp j) * y.ofLp j =
        4 / 5 * ⟪witnessV1, y⟫_ℝ * witnessV1.ofLp i := by
      rw [PiLp.inner_apply]
      simp only [RCLike.inner_apply, conj_trivial]
      calc
        ∑ j : Fin 20, (4 / 5 : ℝ) * (witnessV1.ofLp i * witnessV1.ofLp j) * y.ofLp j
            = ∑ j : Fin 20, ((4 / 5 : ℝ) * witnessV1.ofLp i) * (y.ofLp j * witnessV1.ofLp j) := by
              refine Finset.sum_congr rfl fun j _ ↦ by ring
        _ = ((4 / 5 : ℝ) * witnessV1.ofLp i) * ∑ j : Fin 20, y.ofLp j * witnessV1.ofLp j := by
              rw [← Finset.mul_sum]
        _ = 4 / 5 * (∑ j : Fin 20, y.ofLp j * witnessV1.ofLp j) * witnessV1.ofLp i := by ring
    rw [h1, h2]
  have hsys20 : IsEigenSystem A 20 lam v := by
    rw [isEigenSystem_def]
    refine ⟨fun j ↦ ?_, fun i j hij ↦ ?_⟩
    · rw [hv_eq j, hAx_formula]
      by_cases hj : j = 0
      · subst hj
        have hw0 : witnessVec 0 = witnessV1 := by simp [witnessVec]
        have hin : ⟪witnessV1, witnessV1⟫_ℝ = 1 := by
          have := witnessVec_inner 0 0
          simpa [hw0] using this
        rw [hw0, hin]
        simp only [lam, ↓reduceIte]
        rw [mul_one, ← add_smul]
        norm_num
      · have hw0 : witnessVec 0 = witnessV1 := by simp [witnessVec]
        have hin : ⟪witnessV1, witnessVec j⟫_ℝ = 0 := by
          have := witnessVec_inner 0 j
          simpa [hw0, ite_eq_right (Ne.symm hj)] using this
        rw [hin, mul_zero, zero_smul, add_zero]
        simp [lam, hj]
    · by_cases hj : j = 0
      · subst hj
        have hi0 : i = 0 := Fin.le_zero_iff.mp hij
        subst hi0
        exact le_rfl
      · by_cases hi : i = 0
        · simp [lam, hi, hj]; norm_num
        · simp [lam, hi, hj]
  have hsys : IsEigenSystem A (Fintype.card (Fin 20)) lam v := hsys20
  have hgap : |lam ⟨1, by omega⟩| < |lam ⟨0, by omega⟩| := by
    simp [lam]
    norm_num
  have hx₀ : ‖x₀‖ = 1 := by
    have hsq : ‖x₀‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq]
      rw [Finset.sum_eq_single (0 : Fin 20)]
      · change ‖(if (0 : Fin 20) = 0 then (1 : ℝ) else 0)‖ ^ 2 = 1
        norm_num
      · intro j _ hj0
        change ‖(if j = 0 then (1 : ℝ) else 0)‖ ^ 2 = 0
        simp [hj0]
      · intro h0; exact absurd (Finset.mem_univ _) h0
    have hpos : 0 ≤ ‖x₀‖ := norm_nonneg x₀
    nlinarith only [hsq, hpos]
  have hnnz : vecNnz x₀ ≤ m := by
    have hsub : vecSupport x₀ ⊆ {0} := by
      intro i hi
      rw [mem_vecSupport_iff] at hi
      by_contra hne
      rw [Finset.mem_singleton] at hne
      apply hi
      change (if i = 0 then (1 : ℝ) else 0) = 0
      simp [hne]
    rw [vecNnz_def]
    exact (Finset.card_le_card hsub).trans (by simp [m])
  have hv0_eq : v ⟨0, by omega⟩ = witnessV1 := by
    have h1 := hv_eq 0
    simpa [witnessVec] using h1
  have hinner0 : ⟪v ⟨0, by omega⟩, x₀⟫_ℝ = 40 / 41 := by
    rw [hv0_eq, PiLp.inner_apply]
    simp only [RCLike.inner_apply, conj_trivial]
    rw [Finset.sum_eq_single (0 : Fin 20)]
    · change (if (0 : Fin 20) = 0 then (1 : ℝ) else 0) *
        (if (0 : Fin 20) = 0 then (40 / 41 : ℝ)
          else if (0 : Fin 20) = 1 then (9 / 41 : ℝ) else 0) = 40 / 41
      norm_num
    · intro j _ hj0
      change (if j = 0 then (1 : ℝ) else 0) * witnessV1.ofLp j = 0
      simp [hj0]
    · intro h0; exact absurd (Finset.mem_univ _) h0
  have hov : ⟪v ⟨0, by omega⟩, x₀⟫_ℝ ≠ 0 := by
    rw [hinner0]
    norm_num
  have hε : ε ∈ Set.Ioo 0 (‖⟪v ⟨0, by omega⟩, x₀⟫_ℝ‖ ^ 2) := by
    rw [hinner0]
    dsimp [ε]
    norm_num
  have hratio_lam : |lam ⟨1, by omega⟩ / lam ⟨0, by omega⟩| = 1 / 5 := by
    simp [lam]
  have hk : k = minCompressibilityIndex (v ⟨0, by omega⟩)
      ((1 - |lam ⟨1, by omega⟩ / lam ⟨0, by omega⟩|) * ε / 10) := by
    rw [hratio_lam]
    have hδ_val : (1 - (1 / 5 : ℝ)) * ε / 10 = 8 / 125 := by dsimp [ε]; norm_num
    rw [hδ_val]
    have hδ0 : (0 : ℝ) ≤ 8 / 125 := by norm_num
    have hδ1 : (8 / 125 : ℝ) < 1 := by norm_num
    have hge1 : 1 ≤ minCompressibilityIndex (v ⟨0, by omega⟩) (8 / 125) :=
      one_le_minCompressibilityIndex (v.norm_eq_one ⟨0, by omega⟩) hδ0 hδ1
    let w : EuclideanSpace ℝ (Fin 20) := (40 / 41 : ℝ) • x₀
    have hw_nnz : vecNnz w ≤ 1 := (vecNnz_smul_le _ _).trans (by
      have hsub : vecSupport x₀ ⊆ {0} := by
        intro i hi
        rw [mem_vecSupport_iff] at hi
        by_contra hne
        rw [Finset.mem_singleton] at hne
        apply hi
        change (if i = 0 then (1 : ℝ) else 0) = 0
        simp [hne]
      rw [vecNnz_def]
      exact (Finset.card_le_card hsub).trans (by simp))
    have hw_err : ‖v ⟨0, by omega⟩ - w‖ ^ 2 = 81 / 1681 := by
      rw [hv0_eq, EuclideanSpace.norm_sq_eq]
      have hw_supp : ∀ j : Fin 20, j ≠ 0 → j ≠ 1 → ‖(witnessV1 - w).ofLp j‖ ^ 2 = 0 :=
        fun j hj0 hj1 ↦ by
          rw [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
          change ‖(if j = 0 then (40 / 41 : ℝ) else if j = 1 then (9 / 41 : ℝ) else 0) -
              (40 / 41) * (if j = 0 then (1 : ℝ) else 0)‖ ^ 2 = 0
          simp [hj0, hj1]
      rw [witness_sum_01 _ hw_supp]
      have h0 : (witnessV1 - w).ofLp 0 = 0 := by
        rw [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
        change (if (0 : Fin 20) = 0 then (40 / 41 : ℝ)
            else if (0 : Fin 20) = 1 then (9 / 41 : ℝ) else 0) -
          (40 / 41) * (if (0 : Fin 20) = 0 then (1 : ℝ) else 0) = 0
        norm_num
      have h1 : (witnessV1 - w).ofLp 1 = 9 / 41 := by
        rw [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
        change (if (1 : Fin 20) = 0 then (40 / 41 : ℝ)
            else if (1 : Fin 20) = 1 then (9 / 41 : ℝ) else 0) -
          (40 / 41) * (if (1 : Fin 20) = 0 then (1 : ℝ) else 0) = 9 / 41
        norm_num
      rw [h0, h1]
      norm_num
    have hbest_le : bestSparseApproxSq (v ⟨0, by omega⟩) 1 ≤ 8 / 125 := by
      calc
        bestSparseApproxSq (v ⟨0, by omega⟩) 1 ≤ ‖v ⟨0, by omega⟩ - w‖ ^ 2 :=
          bestSparseApproxSq_le_norm_sub_sq hw_nnz
        _ = 81 / 1681 := hw_err
        _ ≤ 8 / 125 := by norm_num
    have hle1 : minCompressibilityIndex (v ⟨0, by omega⟩) (8 / 125) ≤ 1 := by
      rw [minCompressibilityIndex_def]
      exact Nat.sInf_le hbest_le
    exact le_antisymm hge1 hle1
  have hm : (10 * k : ℝ) / ((1 - |lam ⟨1, by omega⟩ / lam ⟨0, by omega⟩|) ^ 2 *
      ‖⟪v ⟨0, by omega⟩, x₀⟫_ℝ‖ ^ 2) ≤ m := by
    rw [hratio_lam, hinner0]
    dsimp [k, m]
    norm_num
  have hq : 5 / (2 * (1 - |lam ⟨1, by omega⟩ / lam ⟨0, by omega⟩|)) *
      Real.log (2 / (ε * ‖⟪v ⟨0, by omega⟩, x₀⟫_ℝ‖ ^ 2)) ≤ q := by
    rw [hratio_lam, hinner0]
    dsimp [ε, q]
    have harg : (2 : ℝ) / ((4 / 5) * |(40 / 41 : ℝ)| ^ 2) = 1681 / 640 := by norm_num
    have hpre : (5 : ℝ) / (2 * (1 - 1 / 5)) = 25 / 8 := by norm_num
    rw [harg, hpre]
    have hy_pos : (0 : ℝ) < 1681 / 640 := by norm_num
    have hsqrt_le : Real.sqrt (1681 / 640) ≤ 41 / 25 := by
      rw [Real.sqrt_le_left (by norm_num)]
      norm_num
    have hsqrt_pos : 0 < Real.sqrt (1681 / 640) := Real.sqrt_pos.mpr hy_pos
    have hlog_sqrt : Real.log (1681 / 640) = 2 * Real.log (Real.sqrt (1681 / 640)) := by
      have hsq : Real.sqrt (1681 / 640) ^ 2 = 1681 / 640 := Real.sq_sqrt hy_pos.le
      conv_lhs => rw [← hsq, Real.log_pow]
      ring
    have hlog_bd : Real.log (Real.sqrt (1681 / 640)) ≤ Real.sqrt (1681 / 640) - 1 :=
      Real.log_le_sub_one_of_pos hsqrt_pos
    nlinarith only [hlog_sqrt, hlog_bd, hsqrt_le]
  have hx : IsTruncatedPowerSeq A m x₀ x := by
    rw [isTruncatedPowerSeq_def]
    refine ⟨rfl, fun t ↦ ?_⟩
    rw [isTruncatedPowerStep_def]
    exact ⟨topKTruncate m (A.toEuclideanLin (x t)), isTopKTruncation_topKTruncate m _, rfl⟩
  have hmain := thm_main_thm (by decide : 2 ≤ Fintype.card (Fin 20)) hsys hgap hx₀ hnnz hov hε hk
    hm hq hx
  refine ⟨A, lam, v, x₀, x, ε, k, m, q, rfl, by decide, hA01, hsys, hgap, hx₀, hnnz, hov, hε, hk,
    hm, hq, hx, hmain⟩

/-- Non-vacuity witness on `Fin 20` with `m = 17` (`17 < 20`), `q = 4`, and a non-diagonal real
symmetric matrix `A` (`A 0 1 ≠ 0`), showing that all hypotheses of `thm_main_thm_alg`
(`alg:sparsified`) hold jointly and entail its convergence conclusion. -/
theorem exists_nonvacuous_main_thm_alg_witness :
    ∃ (A : Matrix (Fin 20) (Fin 20) ℝ) (lam : Fin 20 → ℝ)
      (v : OrthonormalBasis (Fin 20) ℝ (EuclideanSpace ℝ (Fin 20)))
      (x₀ : EuclideanSpace ℝ (Fin 20)) (x : ℕ → EuclideanSpace ℝ (Fin 20))
      (ε : ℝ) (k m q : ℕ),
      m = 17 ∧ m < Fintype.card (Fin 20) ∧ A 0 1 ≠ 0 ∧
      IsEigenSystem A (Fintype.card (Fin 20)) lam v ∧
      |lam ⟨1, by omega⟩| < |lam ⟨0, by omega⟩| ∧
      ‖x₀‖ = 1 ∧ vecNnz x₀ ≤ m ∧
      ⟪v ⟨0, by omega⟩, x₀⟫_ℝ ≠ 0 ∧
      ε ∈ Set.Ioo 0 (‖⟪v ⟨0, by omega⟩, x₀⟫_ℝ‖ ^ 2) ∧
      k = minCompressibilityIndex (v ⟨0, by omega⟩)
        ((1 - |lam ⟨1, by omega⟩ / lam ⟨0, by omega⟩|) * ε / 10) ∧
      (10 * k : ℝ) / ((1 - |lam ⟨1, by omega⟩ / lam ⟨0, by omega⟩|) ^ 2 *
        ‖⟪v ⟨0, by omega⟩, x₀⟫_ℝ‖ ^ 2) ≤ m ∧
      5 / (2 * (1 - |lam ⟨1, by omega⟩ / lam ⟨0, by omega⟩|)) *
        Real.log (2 / (ε * ‖⟪v ⟨0, by omega⟩, x₀⟫_ℝ‖ ^ 2)) ≤ q ∧
      IsSparsifiedPowerAlgSeq A m x₀ x ∧
      (1 - ε / 2 ≤ ‖⟪v ⟨0, by omega⟩, x q⟫_ℝ‖ ^ 2 ∧
        |lam ⟨0, by omega⟩ - RCLike.re ⟪x q, A.toEuclideanLin (x q)⟫_ℝ| ≤
          ε * |lam ⟨0, by omega⟩| ∧
        ‖x q‖ = 1 ∧ vecNnz (x q) ≤ m) := by
  have hcard : Fintype.card (Fin 20) = Module.finrank ℝ (EuclideanSpace ℝ (Fin 20)) := by
    rw [Fintype.card_fin, finrank_euclideanSpace, Fintype.card_fin]
  let bas := basisOfOrthonormalOfCardEqFinrank witnessVec_orthonormal hcard
  have hcoe : (bas : Fin 20 → EuclideanSpace ℝ (Fin 20)) = witnessVec := by
    ext i p
    simp [bas, coe_basisOfOrthonormalOfCardEqFinrank]
  let v : OrthonormalBasis (Fin 20) ℝ (EuclideanSpace ℝ (Fin 20)) :=
    bas.toOrthonormalBasis (by rw [hcoe]; exact witnessVec_orthonormal)
  have hv_eq : ∀ j : Fin 20, v j = witnessVec j := fun j ↦ by
    change (bas.toOrthonormalBasis _) j = witnessVec j
    rw [Module.Basis.coe_toOrthonormalBasis, hcoe]
  let A : Matrix (Fin 20) (Fin 20) ℝ :=
    Matrix.of fun i j ↦ (1 / 5 : ℝ) * (if i = j then 1 else 0) +
      (4 / 5 : ℝ) * (witnessV1.ofLp i * witnessV1.ofLp j)
  let lam : Fin 20 → ℝ := fun j ↦ if j = 0 then 1 else 1 / 5
  let x₀ : EuclideanSpace ℝ (Fin 20) := witnessBasisVec 0
  let ε : ℝ := 4 / 5
  let k : ℕ := 1
  let m : ℕ := 17
  let q : ℕ := 4
  let x : ℕ → EuclideanSpace ℝ (Fin 20) := sparsifiedPowerAlgSeq A m x₀
  have hA01 : A 0 1 ≠ 0 := by
    change (1 / 5 : ℝ) * (if (0 : Fin 20) = 1 then 1 else 0) +
        (4 / 5 : ℝ) * (witnessV1.ofLp 0 * witnessV1.ofLp 1) ≠ 0
    have h0 : witnessV1.ofLp 0 = 40 / 41 := by
      change (if (0 : Fin 20) = 0 then (40 / 41 : ℝ)
        else if (0 : Fin 20) = 1 then (9 / 41 : ℝ) else 0) = 40 / 41
      simp
    have h1 : witnessV1.ofLp 1 = 9 / 41 := by
      change (if (1 : Fin 20) = 0 then (40 / 41 : ℝ)
        else if (1 : Fin 20) = 1 then (9 / 41 : ℝ) else 0) = 9 / 41
      simp
    rw [h0, h1]
    norm_num
  have hAx_formula : ∀ y : EuclideanSpace ℝ (Fin 20),
      A.toEuclideanLin y = (1 / 5 : ℝ) • y + ((4 / 5 : ℝ) * ⟪witnessV1, y⟫_ℝ) • witnessV1 := by
    intro y
    apply WithLp.ofLp_injective 2
    ext i
    simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
      PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    change ∑ j : Fin 20, ((1 / 5 : ℝ) * (if i = j then 1 else 0) +
        (4 / 5 : ℝ) * (witnessV1.ofLp i * witnessV1.ofLp j)) * y.ofLp j =
      1 / 5 * y.ofLp i + 4 / 5 * ⟪witnessV1, y⟫_ℝ * witnessV1.ofLp i
    simp_rw [add_mul, Finset.sum_add_distrib]
    have h1 : ∑ j : Fin 20, (1 / 5 : ℝ) * (if i = j then 1 else 0) * y.ofLp j =
        1 / 5 * y.ofLp i := by
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hji; simp [hji.symm]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    have h2 : ∑ j : Fin 20, (4 / 5 : ℝ) * (witnessV1.ofLp i * witnessV1.ofLp j) * y.ofLp j =
        4 / 5 * ⟪witnessV1, y⟫_ℝ * witnessV1.ofLp i := by
      rw [PiLp.inner_apply]
      simp only [RCLike.inner_apply, conj_trivial]
      calc
        ∑ j : Fin 20, (4 / 5 : ℝ) * (witnessV1.ofLp i * witnessV1.ofLp j) * y.ofLp j
            = ∑ j : Fin 20, ((4 / 5 : ℝ) * witnessV1.ofLp i) * (y.ofLp j * witnessV1.ofLp j) := by
              refine Finset.sum_congr rfl fun j _ ↦ by ring
        _ = ((4 / 5 : ℝ) * witnessV1.ofLp i) * ∑ j : Fin 20, y.ofLp j * witnessV1.ofLp j := by
              rw [← Finset.mul_sum]
        _ = 4 / 5 * (∑ j : Fin 20, y.ofLp j * witnessV1.ofLp j) * witnessV1.ofLp i := by ring
    rw [h1, h2]
  have hsys20 : IsEigenSystem A 20 lam v := by
    rw [isEigenSystem_def]
    refine ⟨fun j ↦ ?_, fun i j hij ↦ ?_⟩
    · rw [hv_eq j, hAx_formula]
      by_cases hj : j = 0
      · subst hj
        have hw0 : witnessVec 0 = witnessV1 := by simp [witnessVec]
        have hin : ⟪witnessV1, witnessV1⟫_ℝ = 1 := by
          have := witnessVec_inner 0 0
          simpa [hw0] using this
        rw [hw0, hin]
        simp only [lam, ↓reduceIte]
        rw [mul_one, ← add_smul]
        norm_num
      · have hw0 : witnessVec 0 = witnessV1 := by simp [witnessVec]
        have hin : ⟪witnessV1, witnessVec j⟫_ℝ = 0 := by
          have := witnessVec_inner 0 j
          simpa [hw0, ite_eq_right (Ne.symm hj)] using this
        rw [hin, mul_zero, zero_smul, add_zero]
        simp [lam, hj]
    · by_cases hj : j = 0
      · subst hj
        have hi0 : i = 0 := Fin.le_zero_iff.mp hij
        subst hi0
        exact le_rfl
      · by_cases hi : i = 0
        · simp [lam, hi, hj]; norm_num
        · simp [lam, hi, hj]
  have hsys : IsEigenSystem A (Fintype.card (Fin 20)) lam v := hsys20
  have hgap : |lam ⟨1, by omega⟩| < |lam ⟨0, by omega⟩| := by
    simp [lam]
    norm_num
  have hx₀ : ‖x₀‖ = 1 := by
    have hsq : ‖x₀‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq]
      rw [Finset.sum_eq_single (0 : Fin 20)]
      · change ‖(if (0 : Fin 20) = 0 then (1 : ℝ) else 0)‖ ^ 2 = 1
        norm_num
      · intro j _ hj0
        change ‖(if j = 0 then (1 : ℝ) else 0)‖ ^ 2 = 0
        simp [hj0]
      · intro h0; exact absurd (Finset.mem_univ _) h0
    have hpos : 0 ≤ ‖x₀‖ := norm_nonneg x₀
    nlinarith only [hsq, hpos]
  have hnnz : vecNnz x₀ ≤ m := by
    have hsub : vecSupport x₀ ⊆ {0} := by
      intro i hi
      rw [mem_vecSupport_iff] at hi
      by_contra hne
      rw [Finset.mem_singleton] at hne
      apply hi
      change (if i = 0 then (1 : ℝ) else 0) = 0
      simp [hne]
    rw [vecNnz_def]
    exact (Finset.card_le_card hsub).trans (by simp [m])
  have hv0_eq : v ⟨0, by omega⟩ = witnessV1 := by
    have h1 := hv_eq 0
    simpa [witnessVec] using h1
  have hinner0 : ⟪v ⟨0, by omega⟩, x₀⟫_ℝ = 40 / 41 := by
    rw [hv0_eq, PiLp.inner_apply]
    simp only [RCLike.inner_apply, conj_trivial]
    rw [Finset.sum_eq_single (0 : Fin 20)]
    · change (if (0 : Fin 20) = 0 then (1 : ℝ) else 0) *
        (if (0 : Fin 20) = 0 then (40 / 41 : ℝ)
          else if (0 : Fin 20) = 1 then (9 / 41 : ℝ) else 0) = 40 / 41
      norm_num
    · intro j _ hj0
      change (if j = 0 then (1 : ℝ) else 0) * witnessV1.ofLp j = 0
      simp [hj0]
    · intro h0; exact absurd (Finset.mem_univ _) h0
  have hov : ⟪v ⟨0, by omega⟩, x₀⟫_ℝ ≠ 0 := by
    rw [hinner0]
    norm_num
  have hε : ε ∈ Set.Ioo 0 (‖⟪v ⟨0, by omega⟩, x₀⟫_ℝ‖ ^ 2) := by
    rw [hinner0]
    dsimp [ε]
    norm_num
  have hratio_lam : |lam ⟨1, by omega⟩ / lam ⟨0, by omega⟩| = 1 / 5 := by
    simp [lam]
  have hk : k = minCompressibilityIndex (v ⟨0, by omega⟩)
      ((1 - |lam ⟨1, by omega⟩ / lam ⟨0, by omega⟩|) * ε / 10) := by
    rw [hratio_lam]
    have hδ_val : (1 - (1 / 5 : ℝ)) * ε / 10 = 8 / 125 := by dsimp [ε]; norm_num
    rw [hδ_val]
    have hδ0 : (0 : ℝ) ≤ 8 / 125 := by norm_num
    have hδ1 : (8 / 125 : ℝ) < 1 := by norm_num
    have hge1 : 1 ≤ minCompressibilityIndex (v ⟨0, by omega⟩) (8 / 125) :=
      one_le_minCompressibilityIndex (v.norm_eq_one ⟨0, by omega⟩) hδ0 hδ1
    let w : EuclideanSpace ℝ (Fin 20) := (40 / 41 : ℝ) • x₀
    have hw_nnz : vecNnz w ≤ 1 := (vecNnz_smul_le _ _).trans (by
      have hsub : vecSupport x₀ ⊆ {0} := by
        intro i hi
        rw [mem_vecSupport_iff] at hi
        by_contra hne
        rw [Finset.mem_singleton] at hne
        apply hi
        change (if i = 0 then (1 : ℝ) else 0) = 0
        simp [hne]
      rw [vecNnz_def]
      exact (Finset.card_le_card hsub).trans (by simp))
    have hw_err : ‖v ⟨0, by omega⟩ - w‖ ^ 2 = 81 / 1681 := by
      rw [hv0_eq, EuclideanSpace.norm_sq_eq]
      have hw_supp : ∀ j : Fin 20, j ≠ 0 → j ≠ 1 → ‖(witnessV1 - w).ofLp j‖ ^ 2 = 0 :=
        fun j hj0 hj1 ↦ by
          rw [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
          change ‖(if j = 0 then (40 / 41 : ℝ) else if j = 1 then (9 / 41 : ℝ) else 0) -
              (40 / 41) * (if j = 0 then (1 : ℝ) else 0)‖ ^ 2 = 0
          simp [hj0, hj1]
      rw [witness_sum_01 _ hw_supp]
      have h0 : (witnessV1 - w).ofLp 0 = 0 := by
        rw [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
        change (if (0 : Fin 20) = 0 then (40 / 41 : ℝ)
            else if (0 : Fin 20) = 1 then (9 / 41 : ℝ) else 0) -
          (40 / 41) * (if (0 : Fin 20) = 0 then (1 : ℝ) else 0) = 0
        norm_num
      have h1 : (witnessV1 - w).ofLp 1 = 9 / 41 := by
        rw [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
        change (if (1 : Fin 20) = 0 then (40 / 41 : ℝ)
            else if (1 : Fin 20) = 1 then (9 / 41 : ℝ) else 0) -
          (40 / 41) * (if (1 : Fin 20) = 0 then (1 : ℝ) else 0) = 9 / 41
        norm_num
      rw [h0, h1]
      norm_num
    have hbest_le : bestSparseApproxSq (v ⟨0, by omega⟩) 1 ≤ 8 / 125 := by
      calc
        bestSparseApproxSq (v ⟨0, by omega⟩) 1 ≤ ‖v ⟨0, by omega⟩ - w‖ ^ 2 :=
          bestSparseApproxSq_le_norm_sub_sq hw_nnz
        _ = 81 / 1681 := hw_err
        _ ≤ 8 / 125 := by norm_num
    have hle1 : minCompressibilityIndex (v ⟨0, by omega⟩) (8 / 125) ≤ 1 := by
      rw [minCompressibilityIndex_def]
      exact Nat.sInf_le hbest_le
    exact le_antisymm hge1 hle1
  have hm : (10 * k : ℝ) / ((1 - |lam ⟨1, by omega⟩ / lam ⟨0, by omega⟩|) ^ 2 *
      ‖⟪v ⟨0, by omega⟩, x₀⟫_ℝ‖ ^ 2) ≤ m := by
    rw [hratio_lam, hinner0]
    dsimp [k, m]
    norm_num
  have hq : 5 / (2 * (1 - |lam ⟨1, by omega⟩ / lam ⟨0, by omega⟩|)) *
      Real.log (2 / (ε * ‖⟪v ⟨0, by omega⟩, x₀⟫_ℝ‖ ^ 2)) ≤ q := by
    rw [hratio_lam, hinner0]
    dsimp [ε, q]
    have harg : (2 : ℝ) / ((4 / 5) * |(40 / 41 : ℝ)| ^ 2) = 1681 / 640 := by norm_num
    have hpre : (5 : ℝ) / (2 * (1 - 1 / 5)) = 25 / 8 := by norm_num
    rw [harg, hpre]
    have hy_pos : (0 : ℝ) < 1681 / 640 := by norm_num
    have hsqrt_le : Real.sqrt (1681 / 640) ≤ 41 / 25 := by
      rw [Real.sqrt_le_left (by norm_num)]
      norm_num
    have hsqrt_pos : 0 < Real.sqrt (1681 / 640) := Real.sqrt_pos.mpr hy_pos
    have hlog_sqrt : Real.log (1681 / 640) = 2 * Real.log (Real.sqrt (1681 / 640)) := by
      have hsq : Real.sqrt (1681 / 640) ^ 2 = 1681 / 640 := Real.sq_sqrt hy_pos.le
      conv_lhs => rw [← hsq, Real.log_pow]
      ring
    have hlog_bd : Real.log (Real.sqrt (1681 / 640)) ≤ Real.sqrt (1681 / 640) - 1 :=
      Real.log_le_sub_one_of_pos hsqrt_pos
    nlinarith only [hlog_sqrt, hlog_bd, hsqrt_le]
  have hx : IsSparsifiedPowerAlgSeq A m x₀ x :=
    isSparsifiedPowerAlgSeq_sparsifiedPowerAlgSeq A m x₀
  have hmain := thm_main_thm_alg (by decide : 2 ≤ Fintype.card (Fin 20)) hsys hgap hx₀ hnnz hov hε
    hk hm hq hx
  refine ⟨A, lam, v, x₀, x, ε, k, m, q, rfl, by decide, hA01, hsys, hgap, hx₀, hnnz, hov, hε, hk,
    hm, hq, hx, hmain⟩

end NonVacuity

end Papers.arxiv_2610_14620
