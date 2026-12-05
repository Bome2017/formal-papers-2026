module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hubeyb Gurdogan, Georg Menz, "A Sharp
   Signal-to-Noise Threshold for Quasi-Maximum Likelihood Breakpoint Estimation",
   arXiv:2609.12271, https://arxiv.org/abs/2609.12271. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2609_12271.FactorProjection

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.EReal.Operations
import Mathlib.Topology.Instances.EReal.Lemmas
import Mathlib.Topology.Order.LiminfLimsup
import Papers.arxiv_2609_12271.RobustConsistency
import TauCeti.Analysis.InnerProductSpace.CourantFischer
import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Analysis.Matrix.Frobenius
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Factor-Model QML Consistency, Rank Misspecification, and Correlated-Error Witness

High-dimensional consistency of untrimmed ridge-regularized QML breakpoint estimators in
regime-switching pervasive factor models, robustness under working-rank overestimation, regime
collapse under working-rank underestimation, and a factor-correlated non-i.i.d. error model under
standard Lean axioms, following Hubeyb Gurdogan and Georg Menz, *A Sharp Signal-to-Noise Threshold
for Quasi-Maximum Likelihood Breakpoint Estimation* (`arXiv:2609.12271`).

## Main declarations

- `thm_qml_consistency_factor`, `exists_consistent_untrimmed_qml_factor`
- `IsLeadingEigenBasis.take_le`, `one_sub_proj_mul_one_sub_proj_take_le`,
  `frobenius_one_sub_proj_mul_le`, `prop_projected_slln_factor_overestimated`,
  `thm_qml_consistency_factor_overestimated`
- `twoFactorDim`, `twoFactorLoading`, `twoFactorSigmaLambda`, `twoFactorFLe`, `twoFactorFGt`,
  `twoFactorSigmaFLe`, `twoFactorSigmaFGt`, `hasPervasiveLoadings_twoFactor`,
  `hasFactorSLLN_twoFactor`, `inv_mul_frobenius_regimeSignalMoment_sub_twoFactor`,
  `hasFactorRegimeSep_twoFactor`, `hasNegligibleFactorError_zero`,
  `tendsto_empSecondMoment_underestimated_twoFactor`, `rank_underestimation_collapses_regimes`
- `correlatedFactorError`, `hasNegligibleFactorError_correlatedFactorError`,
  `factorCrossMoment_correlatedFactorError_ne_zero`, `hdhss_correlated_factor_consistency_witness`

## Source correspondence

`main.tex` (`arXiv:2609.12271`): `thm:qml_consistency_factor`,
`rem:estimating_rank`, `prop:projected_slln_factor`, `ass:assumptions_factor`,
`def:pervasive_factor_model`.

## Formalization Notes

None.
-/

public section
noncomputable section
open scoped InnerProductSpace Matrix Topology
namespace Papers.arxiv_2609_12271

private lemma neg_one_pow_mul_self (k : ℕ) : (-1 : ℝ) ^ k * (-1 : ℝ) ^ k = 1 := by
  rw [← pow_add, ← two_mul, pow_mul]; norm_num

/-! ### 1. HDHSS QML Breakpoint Consistency in Pervasive Factor Models -/

/-- High-dimensional consistency of untrimmed ridge-regularized QML breakpoint estimation in a
regime-switching pervasive factor model: for every `ε > 0`, every untrimmed minimizer sequence on
`fullGrid n` converges to the true breakpoint `θ`. -/
theorem thm_qml_consistency_factor {p : ℕ → ℕ} {qLe qGt q : ℕ} {θ : ℝ} (hθ : θ ∈ Set.Ioo 0 1)
    {LambdaLe : ∀ n, Matrix (Fin (p n)) (Fin qLe) ℝ}
    {LambdaGt : ∀ n, Matrix (Fin (p n)) (Fin qGt) ℝ}
    {fLe : ∀ n, Fin n → Fin qLe → ℝ} {fGt : ∀ n, Fin n → Fin qGt → ℝ}
    {e : ∀ n, Fin n → Fin (p n) → ℝ}
    {SigmaLambda : Matrix (Fin qLe ⊕ Fin qGt) (Fin qLe ⊕ Fin qGt) ℝ}
    {SigmaFLe : Matrix (Fin qLe) (Fin qLe) ℝ} {SigmaFGt : Matrix (Fin qGt) (Fin qGt) ℝ}
    (hF1 : HasPervasiveLoadings p LambdaLe LambdaGt SigmaLambda q)
    (hF2 : HasFactorSLLN θ fLe fGt SigmaFLe SigmaFGt)
    (hF3 : HasFactorRegimeSep p LambdaLe LambdaGt SigmaFLe SigmaFGt)
    (hF4 : HasNegligibleFactorError p e) (Uhat : ∀ n, Matrix (Fin (p n)) (Fin q) ℝ)
    (hUhat : ∀ᶠ n in Filter.atTop,
      IsLeadingEigenBasis (TauCeti.sampleSecondMoment (factorObs θ LambdaLe LambdaGt fLe fGt e n))
        (Uhat n)) {ε : ℝ} (hε : 0 < ε) {θ_hat : ℕ → ℝ}
    (hmin : ∀ᶠ n in Filter.atTop, θ_hat n ∈ fullGrid n ∧
      IsMinOn (qmlObj (rescaledPcaSignal Uhat (factorObs θ LambdaLe LambdaGt fLe fGt e)) ε n)
        (fullGrid n) (θ_hat n)) : Filter.Tendsto θ_hat Filter.atTop (nhds θ) := by
  let _ : NeZero q := ⟨(pervasive_rank_pos hF1 hF3).ne'⟩
  obtain ⟨hA1, _, _, hA4⟩ := prop_projected_slln_factor' hθ hF1 hF2 hF3 hF4 Uhat hUhat
  exact tendsto_untrimmed_qml_of_hasAposterioriSignalSep
    (rescaledPcaSignal Uhat (factorObs θ LambdaLe LambdaGt fLe fGt e)) hθ hε hA1 (hA4 ε hε) hmin

/-- Existence and consistency of an untrimmed ridge-regularized QML breakpoint estimator sequence
along empirical leading-`q` PCA eigenbases in any regime-switching pervasive factor model. -/
theorem exists_consistent_untrimmed_qml_factor {p : ℕ → ℕ} {qLe qGt q : ℕ} {θ : ℝ}
    (hθ : θ ∈ Set.Ioo 0 1) {LambdaLe : ∀ n, Matrix (Fin (p n)) (Fin qLe) ℝ}
    {LambdaGt : ∀ n, Matrix (Fin (p n)) (Fin qGt) ℝ}
    {fLe : ∀ n, Fin n → Fin qLe → ℝ} {fGt : ∀ n, Fin n → Fin qGt → ℝ}
    {e : ∀ n, Fin n → Fin (p n) → ℝ}
    {SigmaLambda : Matrix (Fin qLe ⊕ Fin qGt) (Fin qLe ⊕ Fin qGt) ℝ}
    {SigmaFLe : Matrix (Fin qLe) (Fin qLe) ℝ} {SigmaFGt : Matrix (Fin qGt) (Fin qGt) ℝ}
    (hF1 : HasPervasiveLoadings p LambdaLe LambdaGt SigmaLambda q)
    (hF2 : HasFactorSLLN θ fLe fGt SigmaFLe SigmaFGt)
    (hF3 : HasFactorRegimeSep p LambdaLe LambdaGt SigmaFLe SigmaFGt)
    (hF4 : HasNegligibleFactorError p e) {ε : ℝ} (hε : 0 < ε) :
    ∃ (Uhat : ∀ n, Matrix (Fin (p n)) (Fin q) ℝ) (θ_hat : ℕ → ℝ),
      (∀ᶠ n in Filter.atTop,
        IsLeadingEigenBasis (TauCeti.sampleSecondMoment (factorObs θ LambdaLe LambdaGt fLe fGt e n))
          (Uhat n)) ∧
      (∀ n : ℕ, 2 ≤ n → θ_hat n ∈ fullGrid n ∧
        IsMinOn (qmlObj (rescaledPcaSignal Uhat (factorObs θ LambdaLe LambdaGt fLe fGt e)) ε n)
          (fullGrid n) (θ_hat n)) ∧ Filter.Tendsto θ_hat Filter.atTop (nhds θ) := by
  classical
  obtain ⟨hp_top, _, _, _⟩ := (hasPervasiveLoadings_def p LambdaLe LambdaGt SigmaLambda q).mp hF1
  set x := factorObs θ LambdaLe LambdaGt fLe fGt e
  let Uhat : ∀ n, Matrix (Fin (p n)) (Fin q) ℝ := fun n ↦ if hqn : q ≤ p n then
    (exists_isLeadingEigenBasis (TauCeti.isHermitian_sampleSecondMoment (x n)) hqn).choose else 0
  have hUhat : ∀ᶠ n in Filter.atTop,
      IsLeadingEigenBasis (TauCeti.sampleSecondMoment (x n)) (Uhat n) :=
    (hp_top.eventually_ge_atTop q).mono fun n hqn ↦ by
      simp only [Uhat, hqn, ↓reduceDIte]
      exact (exists_isLeadingEigenBasis (TauCeti.isHermitian_sampleSecondMoment (x n))
        hqn).choose_spec
  set y := rescaledPcaSignal Uhat x
  let θ_hat : ℕ → ℝ := fun n ↦
    if hn : 2 ≤ n then (exists_isMinOn_qmlObj_fullGrid y ε hn).choose else θ
  have hmin : ∀ n : ℕ, 2 ≤ n →
      θ_hat n ∈ fullGrid n ∧ IsMinOn (qmlObj y ε n) (fullGrid n) (θ_hat n) := fun n hn ↦ by
    simp only [θ_hat, hn, ↓reduceDIte]; exact (exists_isMinOn_qmlObj_fullGrid y ε hn).choose_spec
  exact ⟨Uhat, θ_hat, hUhat, hmin, thm_qml_consistency_factor hθ hF1 hF2 hF3 hF4 Uhat hUhat hε
    ((Filter.eventually_ge_atTop 2).mono hmin)⟩

/-! ### 2. Working-Rank Overestimation Consistency -/

private lemma toEuclideanLin_single_coord_local {m q : ℕ} (U : Matrix (Fin m) (Fin q) ℝ)
    (j : Fin q) (i : Fin m) : (U.toEuclideanLin (EuclideanSpace.single j 1)).ofLp i = U i j := by
  simp [Matrix.toLpLin_apply, EuclideanSpace.single, PiLp.ofLp_single]

/-- Extracting the first `q` columns of a leading-`r` eigenbasis (`q ≤ r`) yields a leading-`q`
eigenbasis of the same matrix. -/
theorem IsLeadingEigenBasis.take_le {m q r : ℕ} {M : Matrix (Fin m) (Fin m) ℝ}
    {U : Matrix (Fin m) (Fin r) ℝ} (hqr : q ≤ r) (hU : IsLeadingEigenBasis M U) :
    IsLeadingEigenBasis M (U.submatrix id (Fin.castLE hqr)) := by
  obtain ⟨hM, hrm, hframe⟩ := (isLeadingEigenBasis_def M U).mp hU; have hqm : q ≤ m := hqr.trans hrm
  refine (isLeadingEigenBasis_def M (U.submatrix id (Fin.castLE hqr))).mpr ⟨hM, hqm, ?_⟩
  have hre := hframe.reindex (e' := Fin.castLEEmb hqm) (Fin.castLEEmb hqr) (fun _ ↦ Fin.ext rfl)
  refine (show ((fun j ↦ U.toEuclideanLin (EuclideanSpace.single j 1)) ∘ Fin.castLEEmb hqr) =
      fun j ↦ (U.submatrix id (Fin.castLE hqr)).toEuclideanLin (EuclideanSpace.single j 1) from ?_)
    ▸ hre
  funext j; ext i; simp [Function.comp_apply, toEuclideanLin_single_coord_local]

/-- Orthogonal complement projector absorption `(1 - P_r) * (1 - P_q) = 1 - P_r` when `P_q`
projects onto the first `q ≤ r` orthonormal columns of `U`. -/
theorem one_sub_proj_mul_one_sub_proj_take_le {m q r : ℕ} {U : Matrix (Fin m) (Fin r) ℝ}
    (hU : U.IsOrthonormalCols) (hqr : q ≤ r) :
    (1 - U * Uᵀ) * (1 - U.submatrix id (Fin.castLE hqr) * (U.submatrix id (Fin.castLE hqr))ᵀ) =
      1 - U * Uᵀ := by
  set Uq := U.submatrix id (Fin.castLE hqr)
  have hUtUq : Uᵀ * Uq = Matrix.of fun i j ↦ (1 : Matrix (Fin r) (Fin r) ℝ) i (Fin.castLE hqr j) :=
    by ext i j; rw [← Matrix.isOrthonormalCols_iff.mp hU]; simp [Uq, Matrix.mul_apply]
  have hPP : (U * Uᵀ) * (Uq * Uqᵀ) = Uq * Uqᵀ := by
    rw [← Matrix.mul_assoc, Matrix.mul_assoc U, hUtUq]
    congr 1; ext i j; simp [Uq, Matrix.mul_apply, Matrix.one_apply]
  calc (1 - U * Uᵀ) * (1 - Uq * Uqᵀ)
      = 1 - U * Uᵀ - Uq * Uqᵀ + (U * Uᵀ) * (Uq * Uqᵀ) := by
        simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one]; abel
    _ = 1 - U * Uᵀ := by rw [hPP]; abel

open scoped Matrix.Norms.Frobenius in
/-- Projector monotonicity in Frobenius norm: increasing the working rank from `q` to `r ≥ q`
decreases the orthogonal residual `‖(1 - U * Uᵀ) * B‖_F`. -/
theorem frobenius_one_sub_proj_mul_le {m q r : ℕ} {κ : Type*} [Fintype κ]
    {U : Matrix (Fin m) (Fin r) ℝ} (hU : U.IsOrthonormalCols) (hqr : q ≤ r)
    (B : Matrix (Fin m) κ ℝ) :
    ‖(1 - U * Uᵀ) * B‖ ≤
      ‖(1 - U.submatrix id (Fin.castLE hqr) * (U.submatrix id (Fin.castLE hqr))ᵀ) * B‖ := by
  rw [← one_sub_proj_mul_one_sub_proj_take_le hU hqr, Matrix.mul_assoc]
  exact (Matrix.frobenius_norm_mul_le_spectralNorm_mul _ _).trans
    ((mul_le_mul_of_nonneg_right hU.spectralNorm_one_sub_mul_transpose_self_le_one
      (norm_nonneg _)).trans_eq (one_mul _))

private lemma isLeadingEigenBasis_smul_pos_local {m q : ℕ} {M : Matrix (Fin m) (Fin m) ℝ}
    {U : Matrix (Fin m) (Fin q) ℝ} {c : ℝ} (hc : 0 < c) (hU : IsLeadingEigenBasis M U) :
    IsLeadingEigenBasis (c • M) U := by
  obtain ⟨hM, hq, hframe⟩ := (isLeadingEigenBasis_def M U).mp hU
  have hMc : (c • M).IsHermitian := hM.smul (isSelfAdjoint_iff.mpr rfl)
  refine (isLeadingEigenBasis_def (c • M) U).mpr ⟨hMc, hq, ?_⟩
  have hSym := Matrix.isSymmetric_toEuclideanLin_iff.mpr hM
  have hSymC := Matrix.isSymmetric_toEuclideanLin_iff.mpr hMc
  have hm := finrank_euclideanSpace_fin (𝕜 := ℝ) (n := m)
  have heig : hSymC.eigenvalues hm = fun i ↦ c * hSym.eigenvalues hm i :=
    hSymC.eigenvalues_eq_of_eigenbasis hm (hSym.eigenvectorBasis hm)
      (fun _ _ hij ↦ mul_le_mul_of_nonneg_left (hSym.eigenvalues_antitone hm hij) hc.le) fun i ↦
      by rw [map_smul, LinearMap.smul_apply, hSym.apply_eigenvectorBasis hm i, smul_smul]; rfl
  rw [LinearMap.IsSymmetric.isOrderedEigenframe_iff] at hframe ⊢
  refine ⟨hframe.orthonormal, fun j ↦ ?_⟩
  change (c • M).toEuclideanLin (U.toEuclideanLin (EuclideanSpace.single j 1)) =
    (hSymC.eigenvalues hm (Fin.castLEEmb hq j) : ℝ) • (U.toEuclideanLin (EuclideanSpace.single j 1))
  conv_lhs => rw [map_smul, LinearMap.smul_apply, hframe.apply_eq j, smul_smul]
  exact congrArg (· • _) (congrFun heig (Fin.castLEEmb hq j)).symm

private lemma ereal_liminf_eq_of_sub_tendsto_zero_local {u v : ℕ → ℝ}
    (htend : Filter.Tendsto (fun n ↦ u n - v n) Filter.atTop (nhds 0)) :
    Filter.liminf (fun n ↦ (u n : EReal)) Filter.atTop =
      Filter.liminf (fun n ↦ (v n : EReal)) Filter.atTop := by
  have hle : ∀ a b : ℕ → ℝ, Filter.Tendsto (fun n ↦ a n - b n) Filter.atTop (nhds 0) →
      Filter.liminf (fun n ↦ (a n : EReal)) Filter.atTop ≤
        Filter.liminf (fun n ↦ (b n : EReal)) Filter.atTop := fun a b hab ↦ by
    have hlim0 : Filter.limsup (fun n ↦ ((a n - b n : ℝ) : EReal)) Filter.atTop = 0 := by
      simpa only [EReal.coe_zero] using (EReal.tendsto_coe.mpr hab).limsup_eq
    rw [show (fun n ↦ (a n : EReal)) =
        (fun n ↦ ((a n - b n : ℝ) : EReal)) + (fun n ↦ (b n : EReal)) from
      funext fun n ↦ by change (a n : EReal) = ((a n - b n : ℝ) : EReal) + (b n : EReal)
                        rw [← EReal.coe_add, sub_add_cancel]]
    simpa only [hlim0, zero_add] using EReal.liminf_add_le (f := Filter.atTop)
      (u := fun n ↦ ((a n - b n : ℝ) : EReal)) (v := fun n ↦ (b n : EReal))
      (Or.inl (by rw [hlim0]; simp)) (Or.inl (by rw [hlim0]; simp))
  exact le_antisymm (hle u v htend) (hle v u (by simpa only [neg_sub, neg_zero] using htend.neg))

open scoped Matrix.Norms.Frobenius in
private lemma frobenius_proj_sandwich_sub_le_two_mul_perp {m r : ℕ}
    {U : Matrix (Fin m) (Fin r) ℝ} (hU : U.IsOrthonormalCols)
    {M : Matrix (Fin m) (Fin m) ℝ} (hMsym : Mᵀ = M) :
    ‖(U * Uᵀ) * M * (U * Uᵀ) - M‖ ≤ 2 * ‖(1 - U * Uᵀ) * M‖ := by
  set P := U * Uᵀ; set Q := 1 - P
  have hQsym : Qᵀ = Q := by
    rw [Matrix.transpose_sub, Matrix.transpose_one, Matrix.transpose_mul,
      Matrix.transpose_transpose]
  have hdecomp : P * M * P - M = -(Q * M + P * (M * Q)) := by
    dsimp only [Q]; simp only [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one,
      Matrix.mul_assoc]; abel
  have hMQ : ‖M * Q‖ = ‖Q * M‖ := by
    rw [← Matrix.frobenius_norm_transpose (M * Q), Matrix.transpose_mul, hQsym, hMsym]
  have hPMQ : ‖P * (M * Q)‖ ≤ ‖Q * M‖ :=
    (Matrix.frobenius_norm_mul_le_spectralNorm_mul P (M * Q)).trans
      ((mul_le_mul_of_nonneg_right hU.spectralNorm_mul_transpose_self_le_one
        (norm_nonneg _)).trans_eq (by rw [one_mul, hMQ]))
  rw [hdecomp, norm_neg]; linarith [norm_add_le (Q * M) (P * (M * Q))]

open scoped Matrix.Norms.Frobenius in
/-- Projected SLLN and signal separation under working-rank overestimation: for any fixed working
rank `r ≥ q`, the `r`-dimensional rescaled PCA score series preserves bounded break-anchored
second moments, zero within-regime fluctuation, exact normalized between-regime signal contrast,
and a posteriori signal separation for every `ε > 0`. -/
theorem prop_projected_slln_factor_overestimated {p : ℕ → ℕ} {qLe qGt q r : ℕ}
    {θ : ℝ} (hθ : θ ∈ Set.Ioo 0 1)
    {LambdaLe : ∀ n, Matrix (Fin (p n)) (Fin qLe) ℝ}
    {LambdaGt : ∀ n, Matrix (Fin (p n)) (Fin qGt) ℝ}
    {fLe : ∀ n, Fin n → Fin qLe → ℝ} {fGt : ∀ n, Fin n → Fin qGt → ℝ}
    {e : ∀ n, Fin n → Fin (p n) → ℝ}
    {SigmaLambda : Matrix (Fin qLe ⊕ Fin qGt) (Fin qLe ⊕ Fin qGt) ℝ}
    {SigmaFLe : Matrix (Fin qLe) (Fin qLe) ℝ} {SigmaFGt : Matrix (Fin qGt) (Fin qGt) ℝ}
    (hF1 : HasPervasiveLoadings p LambdaLe LambdaGt SigmaLambda q)
    (hF2 : HasFactorSLLN θ fLe fGt SigmaFLe SigmaFGt)
    (hF3 : HasFactorRegimeSep p LambdaLe LambdaGt SigmaFLe SigmaFGt)
    (hF4 : HasNegligibleFactorError p e) (hqr : q ≤ r) (Uhat : ∀ n, Matrix (Fin (p n)) (Fin r) ℝ)
    (hUhat : ∀ᶠ n in Filter.atTop,
      IsLeadingEigenBasis (TauCeti.sampleSecondMoment (factorObs θ LambdaLe LambdaGt fLe fGt e n))
        (Uhat n)) :
    let y := rescaledPcaSignal Uhat (factorObs θ LambdaLe LambdaGt fLe fGt e)
    HasBoundedSecondMoment y θ ∧ withinSeparation y θ = 0 ∧
    betweenSeparation y θ = Filter.liminf (fun n ↦ ((p n : ℝ)⁻¹ *
      ‖regimeSignalMoment (LambdaLe n) SigmaFLe -
        regimeSignalMoment (LambdaGt n) SigmaFGt‖ : EReal)) Filter.atTop ∧
    (∀ ε : ℝ, 0 < ε →
      @HasAposterioriSignalSep r y ⟨(lt_of_lt_of_le (pervasive_rank_pos hF1 hF3) hqr).ne'⟩ θ ε) :=
  by
  intro y
  obtain ⟨hp_top, _, _, _⟩ := (hasPervasiveLoadings_def p LambdaLe LambdaGt SigmaLambda q).mp hF1
  obtain ⟨hFLe_pd, hFGt_pd, hSLLN_L, hSLLN_R⟩ :=
    (hasFactorSLLN_def θ fLe fGt SigmaFLe SigmaFGt).mp hF2
  have hF3' := (hasFactorRegimeSep_def p LambdaLe LambdaGt SigmaFLe SigmaFGt).mp hF3
  have hF4' := (hasNegligibleFactorError_def p e).mp hF4
  set s := factorSignal θ LambdaLe LambdaGt fLe fGt
  set x := factorObs θ LambdaLe LambdaGt fLe fGt e
  have hq : 0 < q := pervasive_rank_pos hF1 hF3; have hr : 0 < r := lt_of_lt_of_le hq hqr
  have hbounds : ∀ {a b : ℝ},
      InLeftRegime θ a b ∨ InRightRegime θ a b → 0 ≤ a ∧ a < b ∧ b ≤ 1 := by
    rintro a b (hL | hR)
    · obtain ⟨ha, hab, hb⟩ := (inLeftRegime_def θ a b).mp hL; exact ⟨ha, hab, hb.trans hθ.2.le⟩
    · obtain ⟨ha, hab, hb⟩ := (inRightRegime_def θ a b).mp hR; exact ⟨hθ.1.le.trans ha, hab, hb⟩
  have hA1 : HasBoundedSecondMoment y θ := by
    rw [hasBoundedSecondMoment_def]
    set B := (Matrix.spectralNorm SigmaLambda + 1) *
      max (Matrix.spectralNorm SigmaFLe) (Matrix.spectralNorm SigmaFGt) + 1
    refine lt_of_le_of_lt (spectralCeiling_le y fun a b hba ↦ ?_) (EReal.coe_lt_top (B + 1))
    obtain ⟨ha, hab, hb⟩ := hbounds hba.inLeft_or_inRight
    refine Filter.limsup_le_of_le (by isBoundedDefault) ?_
    filter_upwards [hUhat, eventually_inv_mul_factorBlockMoment_signal_le hθ hF1 hF2 ha hab hb,
      (tendsto_inv_mul_crossMoment hθ hF1 hF2 hF4 ha hab hb).eventually
        (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)),
      (hF4' a b ha hab hb).eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))]
      with n hUn hS hC hE
    rw [EReal.coe_le_coe_iff, empSecondMoment_rescaledPcaSignal, Matrix.spectralNorm_smul,
      abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))]
    refine (mul_le_mul_of_nonneg_left
      (proj_spectralNorm_le_spectralNorm hUn.isOrthonormalCols (factorBlockMoment x n a b))
      (inv_nonneg.mpr (Nat.cast_nonneg (p n)))).trans ?_
    rw [show x = fun k t ↦ s k t + e k t by funext k t; simp [x, s], factorBlockMoment_add]
    have htri := mul_le_mul_of_nonneg_left
      ((Matrix.spectralNorm_add_le (factorBlockMoment s n a b + factorCrossMoment s e n a b)
        (factorBlockMoment e n a b)).trans (add_le_add (Matrix.spectralNorm_add_le
          (factorBlockMoment s n a b) (factorCrossMoment s e n a b)) le_rfl))
      (inv_nonneg.mpr (Nat.cast_nonneg (p n)))
    rw [mul_add, mul_add] at htri; dsimp only [B, s] at htri ⊢; linarith
  have htLeft : ∀ a b, InLeftRegime θ a b → Filter.Tendsto (fun n ↦ (p n : ℝ)⁻¹ *
      Matrix.spectralNorm (factorBlockMoment s n a b - regimeSignalMoment (LambdaLe n) SigmaFLe))
      Filter.atTop (nhds 0) := fun a b h ↦
    tendsto_inv_mul_signal_sub_regime hF1 LambdaLe SigmaFLe
      (fun _ ↦ (spectralNorm_Lambda_sq_le _ _).1) _ (hSLLN_L a b h)
      (factorBlockMoment_signal_left LambdaLe LambdaGt fLe fGt h)
  have htRight : ∀ a b, InRightRegime θ a b → Filter.Tendsto (fun n ↦ (p n : ℝ)⁻¹ *
      Matrix.spectralNorm (factorBlockMoment s n a b - regimeSignalMoment (LambdaGt n) SigmaFGt))
      Filter.atTop (nhds 0) := fun a b h ↦
    tendsto_inv_mul_signal_sub_regime hF1 LambdaGt SigmaFGt
      (fun _ ↦ (spectralNorm_Lambda_sq_le _ _).2) _ (hSLLN_R a b h)
      (factorBlockMoment_signal_right LambdaLe LambdaGt fLe fGt h)
  have hwithin : withinSeparation y θ = 0 := by
    refine le_antisymm (withinSeparation_le y fun a₁ b₁ a₂ b₂ hsr ↦ ?_)
      (withinSeparation_nonneg y hθ)
    have hpair : ∀ {a₁ b₁ a₂ b₂ : ℝ}, (0 ≤ a₁ ∧ a₁ < b₁ ∧ b₁ ≤ 1) → (0 ≤ a₂ ∧ a₂ < b₂ ∧ b₂ ≤ 1) →
        ∀ R : ∀ n, Matrix (Fin (p n)) (Fin (p n)) ℝ,
        Filter.Tendsto (fun n ↦ (p n : ℝ)⁻¹ *
          Matrix.spectralNorm (factorBlockMoment s n a₁ b₁ - R n)) Filter.atTop (nhds 0) →
        Filter.Tendsto (fun n ↦ (p n : ℝ)⁻¹ *
          Matrix.spectralNorm (factorBlockMoment s n a₂ b₂ - R n)) Filter.atTop (nhds 0) →
        Filter.limsup (fun n ↦ (‖empSecondMoment y n a₁ b₁ - empSecondMoment y n a₂ b₂‖ : EReal))
          Filter.atTop ≤ 0 := fun {a₁ b₁ a₂ b₂} h1 h2 R ht1 ht2 ↦ by
      have htS : Filter.Tendsto (fun n ↦ (p n : ℝ)⁻¹ * Matrix.spectralNorm
          (factorBlockMoment s n a₁ b₁ - factorBlockMoment s n a₂ b₂ - 0)) Filter.atTop (nhds 0) :=
        by
          refine squeeze_zero (fun _ ↦ mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
            (Matrix.spectralNorm_nonneg _)) (fun n ↦ ?_)
            (by simpa only [add_zero] using ht1.add ht2)
          rw [sub_zero, show factorBlockMoment s n a₁ b₁ - factorBlockMoment s n a₂ b₂ =
            (factorBlockMoment s n a₁ b₁ - R n) - (factorBlockMoment s n a₂ b₂ - R n) by abel]
          simpa only [mul_add] using mul_le_mul_of_nonneg_left (Matrix.spectralNorm_sub_le _ _)
            (inv_nonneg.mpr (Nat.cast_nonneg (p n)))
      have ht := tendsto_empSecondMoment_sub_approx hθ hF1 hF2 hF4 Uhat hUhat h1 h2 (fun _ ↦ 0) htS
      simp only [Matrix.mul_zero, Matrix.zero_mul, smul_zero, sub_zero] at ht
      rw [(EReal.tendsto_coe.mpr ht).limsup_eq]; rfl
    rcases sameRegimePairs_iff.mp hsr with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact hpair (hbounds (.inl h1)) (hbounds (.inl h2)) _ (htLeft a₁ b₁ h1) (htLeft a₂ b₂ h2)
    · exact hpair (hbounds (.inr h1)) (hbounds (.inr h2)) _ (htRight a₁ b₁ h1) (htRight a₂ b₂ h2)
  have hbetween : betweenSeparation y θ = Filter.liminf (fun n ↦ ((p n : ℝ)⁻¹ *
      ‖regimeSignalMoment (LambdaLe n) SigmaFLe -
        regimeSignalMoment (LambdaGt n) SigmaFGt‖ : EReal)) Filter.atTop := by
    have hLe_h : ∀ n, (regimeSignalMoment (LambdaLe n) SigmaFLe).IsHermitian := fun n ↦ by
      simpa only [regimeSignalMoment_def, Matrix.conjTranspose_eq_transpose_of_trivial] using
        (hFLe_pd.posSemidef.mul_mul_conjTranspose_same (LambdaLe n)).isHermitian
    have hGt_h : ∀ n, (regimeSignalMoment (LambdaGt n) SigmaFGt).IsHermitian := fun n ↦ by
      simpa only [regimeSignalMoment_def, Matrix.conjTranspose_eq_transpose_of_trivial] using
        (hFGt_pd.posSemidef.mul_mul_conjTranspose_same (LambdaGt n)).isHermitian
    have hSig_h : ∀ n,
        (globalSignalMoment θ (LambdaLe n) (LambdaGt n) SigmaFLe SigmaFGt).IsHermitian := fun n ↦ by
      rw [globalSignalMoment_def]
      exact ((hLe_h n).smul (isSelfAdjoint_iff.mpr rfl)).add
        ((hGt_h n).smul (isSelfAdjoint_iff.mpr rfl))
    let Usig : ∀ n, Matrix (Fin (p n)) (Fin q) ℝ := fun n ↦
      if hqn : q ≤ p n then (exists_isLeadingEigenBasis (hSig_h n) hqn).choose else 0
    have hUsig : ∀ᶠ n in Filter.atTop,
        IsLeadingEigenBasis (globalSignalMoment θ (LambdaLe n) (LambdaGt n) SigmaFLe SigmaFGt)
          (Usig n) := (hp_top.eventually_ge_atTop q).mono fun n hqn ↦ by
      simp only [Usig, hqn, ↓reduceDIte]
      exact (exists_isLeadingEigenBasis (hSig_h n) hqn).choose_spec
    let Uhat_q : ∀ n, Matrix (Fin (p n)) (Fin q) ℝ := fun n ↦ (Uhat n).submatrix id (Fin.castLE hqr)
    obtain ⟨γ₀, hγ0, hgap_ev, _⟩ := globalSignal_eigengap_and_tail hθ hF1 hFLe_pd hFGt_pd hq
    have hDK : Filter.Tendsto (fun n ↦ Matrix.spectralNorm
        (Uhat_q n * (Uhat_q n)ᵀ - Usig n * (Usig n)ᵀ)) Filter.atTop (nhds 0) := by
      have hsub := tendsto_inv_mul_globalSignalMoment_sub hθ hF1 hF2 hF4
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
        (by simpa only [mul_zero, zero_div] using
          ((hsub.const_mul (Real.sqrt q)).const_mul 2).div_const γ₀)
        (Filter.Eventually.of_forall fun _ ↦ Matrix.spectralNorm_nonneg _) ?_
      filter_upwards [hgap_ev, hUsig, hUhat.mono fun _ hUn ↦ hUn.take_le hqr]
        with n ⟨hp, hqn, _, hgap⟩ hUs hUhq
      have hpos : (0 : ℝ) < (p n : ℝ)⁻¹ := inv_pos.mpr (Nat.cast_pos.mpr hp)
      have hdk := dk_projection_spectralNorm_le hqn (isLeadingEigenBasis_smul_pos_local hpos hUs)
        (isLeadingEigenBasis_smul_pos_local hpos hUhq) hγ0 hgap
      rwa [← smul_sub, Matrix.spectralNorm_smul, abs_of_nonneg hpos.le] at hdk
    set A_Xi := Matrix.fromBlocks SigmaFLe 0 0 (-SigmaFGt)
    set Xi : ∀ n, Matrix (Fin (p n)) (Fin (p n)) ℝ := fun n ↦
      regimeSignalMoment (LambdaLe n) SigmaFLe - regimeSignalMoment (LambdaGt n) SigmaFGt
    have hXi_sym : ∀ n, (Xi n)ᵀ = Xi n := fun n ↦ by
      simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using ((hLe_h n).sub (hGt_h n)).eq
    have hXi_proj : Filter.Tendsto (fun n ↦ (p n : ℝ)⁻¹ *
        ‖(Uhat n * (Uhat n)ᵀ) * Xi n * (Uhat n * (Uhat n)ᵀ) - Xi n‖) Filter.atTop (nhds 0) := by
      have hperv := pervasive_projection_tendsto_zero hθ hF1 hFLe_pd hFGt_pd Usig hUsig A_Xi
      have ht2 : Filter.Tendsto (fun n ↦ (Real.sqrt ((qLe + qGt : ℕ) : ℝ) *
          Matrix.spectralNorm A_Xi * ((p n : ℝ)⁻¹ *
            Matrix.spectralNorm (combinedLoading (LambdaLe n) (LambdaGt n)) ^ 2)) *
          Matrix.spectralNorm (Uhat_q n * (Uhat_q n)ᵀ - Usig n * (Usig n)ᵀ))
          Filter.atTop (nhds 0) := by
        simpa only [mul_zero] using
          (((tendsto_inv_mul_spectralNorm_combinedLoading_sq hF1).const_mul
            (Real.sqrt ((qLe + qGt : ℕ) : ℝ) * Matrix.spectralNorm A_Xi)).mul hDK)
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
        (by simpa only [add_zero, mul_zero] using (hperv.add ht2).const_mul 2)
        (Filter.Eventually.of_forall fun _ ↦
          mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) (norm_nonneg _)) ?_
      filter_upwards [hUhat, hUsig] with n hUh hUs
      set L := combinedLoading (LambdaLe n) (LambdaGt n)
      set Pq := Uhat_q n * (Uhat_q n)ᵀ; set Ps := Usig n * (Usig n)ᵀ; set D := Pq - Ps
      have hXi_eq : Xi n = L * A_Xi * Lᵀ := regimeSignalMoment_sub_eq_combinedLoading _ _ _ _
      have hPs_idem : Ps * Ps = Ps := by
        dsimp only [Ps]; rw [← Matrix.mul_assoc, Matrix.mul_assoc (Usig n),
          Matrix.isOrthonormalCols_iff.mp hUs.isOrthonormalCols, Matrix.mul_one]
      have h1 : ‖(Uhat n * (Uhat n)ᵀ) * Xi n * (Uhat n * (Uhat n)ᵀ) - Xi n‖ ≤
          2 * ‖(1 - Pq) * Xi n‖ :=
        (frobenius_proj_sandwich_sub_le_two_mul_perp hUh.isOrthonormalCols (hXi_sym n)).trans
          (mul_le_mul_of_nonneg_left
            (frobenius_one_sub_proj_mul_le hUh.isOrthonormalCols hqr (Xi n)) zero_le_two)
      have h2 : ‖(1 - Pq) * Xi n‖ ≤ ‖Xi n - Ps * Xi n * Ps‖ + Matrix.spectralNorm D * ‖Xi n‖ := by
        have hid : (1 - Pq) * Xi n = (1 - Ps) * (Xi n - Ps * Xi n * Ps) - D * Xi n := by
          dsimp only [D]
          simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, ← Matrix.mul_assoc, hPs_idem]
          abel
        rw [hid]
        exact (norm_sub_le _ _).trans (add_le_add
          ((Matrix.frobenius_norm_mul_le_spectralNorm_mul (1 - Ps) _).trans
            ((mul_le_mul_of_nonneg_right
              hUs.isOrthonormalCols.spectralNorm_one_sub_mul_transpose_self_le_one
              (norm_nonneg _)).trans_eq (one_mul _)))
          (Matrix.frobenius_norm_mul_le_spectralNorm_mul D _))
      have hXi_bd : ‖Xi n‖ ≤
          Real.sqrt ((qLe + qGt : ℕ) : ℝ) * Matrix.spectralNorm A_Xi * Matrix.spectralNorm L ^ 2 :=
        hXi_eq ▸ frobenius_combinedLoading_quad_le _ _ A_Xi
      have hp_nn : (0 : ℝ) ≤ (p n : ℝ)⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg (p n))
      have hdk_part : (p n : ℝ)⁻¹ * (Matrix.spectralNorm D * ‖Xi n‖) ≤
          (Real.sqrt ((qLe + qGt : ℕ) : ℝ) * Matrix.spectralNorm A_Xi *
            ((p n : ℝ)⁻¹ * Matrix.spectralNorm L ^ 2)) * Matrix.spectralNorm D :=
        (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hXi_bd (Matrix.spectralNorm_nonneg D))
          hp_nn).trans_eq (by ring)
      calc (p n : ℝ)⁻¹ * ‖(Uhat n * (Uhat n)ᵀ) * Xi n * (Uhat n * (Uhat n)ᵀ) - Xi n‖
          ≤ (p n : ℝ)⁻¹ * (2 * (‖Xi n - Ps * Xi n * Ps‖ + Matrix.spectralNorm D * ‖Xi n‖)) :=
            mul_le_mul_of_nonneg_left (h1.trans (mul_le_mul_of_nonneg_left h2 zero_le_two)) hp_nn
        _ = 2 * ((p n : ℝ)⁻¹ * ‖L * A_Xi * Lᵀ - Ps * (L * A_Xi * Lᵀ) * Ps‖ +
              (p n : ℝ)⁻¹ * (Matrix.spectralNorm D * ‖Xi n‖)) := by rw [← hXi_eq]; ring
        _ ≤ 2 * ((p n : ℝ)⁻¹ * ‖L * A_Xi * Lᵀ - Ps * (L * A_Xi * Lᵀ) * Ps‖ +
              (Real.sqrt ((qLe + qGt : ℕ) : ℝ) * Matrix.spectralNorm A_Xi *
                ((p n : ℝ)⁻¹ * Matrix.spectralNorm L ^ 2)) * Matrix.spectralNorm D) :=
            mul_le_mul_of_nonneg_left (add_le_add le_rfl hdk_part) zero_le_two
    have hlim : ∀ a₁ b₁ a₂ b₂ : ℝ, CrossRegimePairs θ a₁ b₁ a₂ b₂ → Filter.liminf (fun n ↦
        (‖empSecondMoment y n a₁ b₁ - empSecondMoment y n a₂ b₂‖ : EReal)) Filter.atTop =
        Filter.liminf (fun n ↦ ((p n : ℝ)⁻¹ * ‖Xi n‖ : EReal)) Filter.atTop := by
      intro a₁ b₁ a₂ b₂ hcr; obtain ⟨h1, h2⟩ := crossRegimePairs_iff.mp hcr
      have htS : Filter.Tendsto (fun n ↦ (p n : ℝ)⁻¹ * Matrix.spectralNorm
          (factorBlockMoment s n a₁ b₁ - factorBlockMoment s n a₂ b₂ - Xi n))
          Filter.atTop (nhds 0) := by
        refine squeeze_zero (fun _ ↦ mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
          (Matrix.spectralNorm_nonneg _)) (fun n ↦ ?_)
          (by simpa only [add_zero] using (htLeft a₁ b₁ h1).add (htRight a₂ b₂ h2))
        rw [show factorBlockMoment s n a₁ b₁ - factorBlockMoment s n a₂ b₂ - Xi n =
          (factorBlockMoment s n a₁ b₁ - regimeSignalMoment (LambdaLe n) SigmaFLe) -
            (factorBlockMoment s n a₂ b₂ - regimeSignalMoment (LambdaGt n) SigmaFGt) by
          dsimp only [Xi]; abel]
        simpa only [mul_add] using mul_le_mul_of_nonneg_left (Matrix.spectralNorm_sub_le _ _)
          (inv_nonneg.mpr (Nat.cast_nonneg (p n)))
      have htA := tendsto_empSecondMoment_sub_approx hθ hF1 hF2 hF4 Uhat hUhat
        (hbounds (.inl h1)) (hbounds (.inr h2)) Xi htS
      refine ereal_liminf_eq_of_sub_tendsto_zero_local (tendsto_zero_iff_norm_tendsto_zero.mpr <|
        tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
          (by simpa only [add_zero] using htA.add hXi_proj)
          (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) ?_)
      filter_upwards [hUhat] with n hUh
      have heq : ‖(p n : ℝ)⁻¹ • ((Uhat n)ᵀ * Xi n * Uhat n)‖ =
          (p n : ℝ)⁻¹ * ‖(Uhat n * (Uhat n)ᵀ) * Xi n * (Uhat n * (Uhat n)ᵀ)‖ := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)),
          proj_frobeniusNorm_eq_proj_projector hUh.isOrthonormalCols]
      rw [Real.norm_eq_abs]
      have htri1 := abs_norm_sub_norm_le (empSecondMoment y n a₁ b₁ - empSecondMoment y n a₂ b₂)
        ((p n : ℝ)⁻¹ • ((Uhat n)ᵀ * Xi n * Uhat n))
      have htri2 := mul_le_mul_of_nonneg_left
        (abs_norm_sub_norm_le ((Uhat n * (Uhat n)ᵀ) * Xi n * (Uhat n * (Uhat n)ᵀ)) (Xi n))
        (inv_nonneg.mpr (Nat.cast_nonneg (p n)))
      rw [heq] at htri1
      have habs := abs_sub_le ‖empSecondMoment y n a₁ b₁ - empSecondMoment y n a₂ b₂‖
        ((p n : ℝ)⁻¹ * ‖(Uhat n * (Uhat n)ᵀ) * Xi n * (Uhat n * (Uhat n)ᵀ)‖) ((p n : ℝ)⁻¹ * ‖Xi n‖)
      have h3 : |(p n : ℝ)⁻¹ * ‖(Uhat n * (Uhat n)ᵀ) * Xi n * (Uhat n * (Uhat n)ᵀ)‖ -
            (p n : ℝ)⁻¹ * ‖Xi n‖| =
          (p n : ℝ)⁻¹ * |‖(Uhat n * (Uhat n)ᵀ) * Xi n * (Uhat n * (Uhat n)ᵀ)‖ - ‖Xi n‖| := by
        rw [← mul_sub, abs_mul, abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg (p n)))]
      rw [h3] at habs; linarith
    exact le_antisymm ((betweenSeparation_le y (crossRegimePairs_endpoints hθ)).trans
      (hlim 0 θ θ 1 (crossRegimePairs_endpoints hθ)).le)
      (betweenSeparation_ge y fun a₁ b₁ a₂ b₂ hcr ↦ (hlim a₁ b₁ a₂ b₂ hcr).ge)
  refine ⟨hA1, hwithin, hbetween, fun ε hε ↦ ?_⟩
  rw [@hasAposterioriSignalSep_def r y ⟨hr.ne'⟩ θ ε, hwithin, mul_zero]
  exact EReal.mul_pos (EReal.mul_pos (EReal.coe_pos.mpr (sqrt_theta_one_sub_theta_pos hθ))
    (Right.add_pos_of_nonneg_of_pos (@spectralFloor_nonneg r y ⟨hr.ne'⟩ θ)
      (EReal.coe_pos.mpr hε))) (hbetween.symm ▸ hF3')

/-- Working-rank overestimation is harmless: for any fixed working rank `r ≥ q` and `ε > 0`, every
untrimmed regularized QML breakpoint estimator on the `r`-dimensional rescaled PCA score series
converges to the true breakpoint `θ`. -/
theorem thm_qml_consistency_factor_overestimated {p : ℕ → ℕ} {qLe qGt q r : ℕ}
    {θ : ℝ} (hθ : θ ∈ Set.Ioo 0 1)
    {LambdaLe : ∀ n, Matrix (Fin (p n)) (Fin qLe) ℝ}
    {LambdaGt : ∀ n, Matrix (Fin (p n)) (Fin qGt) ℝ}
    {fLe : ∀ n, Fin n → Fin qLe → ℝ} {fGt : ∀ n, Fin n → Fin qGt → ℝ}
    {e : ∀ n, Fin n → Fin (p n) → ℝ}
    {SigmaLambda : Matrix (Fin qLe ⊕ Fin qGt) (Fin qLe ⊕ Fin qGt) ℝ}
    {SigmaFLe : Matrix (Fin qLe) (Fin qLe) ℝ} {SigmaFGt : Matrix (Fin qGt) (Fin qGt) ℝ}
    (hF1 : HasPervasiveLoadings p LambdaLe LambdaGt SigmaLambda q)
    (hF2 : HasFactorSLLN θ fLe fGt SigmaFLe SigmaFGt)
    (hF3 : HasFactorRegimeSep p LambdaLe LambdaGt SigmaFLe SigmaFGt)
    (hF4 : HasNegligibleFactorError p e) (hqr : q ≤ r) (Uhat : ∀ n, Matrix (Fin (p n)) (Fin r) ℝ)
    (hUhat : ∀ᶠ n in Filter.atTop,
      IsLeadingEigenBasis (TauCeti.sampleSecondMoment (factorObs θ LambdaLe LambdaGt fLe fGt e n))
        (Uhat n)) {ε : ℝ} (hε : 0 < ε) {θ_hat : ℕ → ℝ}
    (hmin : ∀ᶠ n in Filter.atTop, θ_hat n ∈ fullGrid n ∧
      IsMinOn (qmlObj (rescaledPcaSignal Uhat (factorObs θ LambdaLe LambdaGt fLe fGt e)) ε n)
        (fullGrid n) (θ_hat n)) : Filter.Tendsto θ_hat Filter.atTop (nhds θ) := by
  let _ : NeZero r := ⟨(lt_of_lt_of_le (pervasive_rank_pos hF1 hF3) hqr).ne'⟩
  obtain ⟨hA1, _, _, hA4⟩ :=
    prop_projected_slln_factor_overestimated hθ hF1 hF2 hF3 hF4 hqr Uhat hUhat
  exact tendsto_untrimmed_qml_of_hasAposterioriSignalSep
    (rescaledPcaSignal Uhat (factorObs θ LambdaLe LambdaGt fLe fGt e)) hθ hε hA1 (hA4 ε hε) hmin

/-! ### 3. Two-Factor Pervasive Model and Working-Rank Underestimation Collapse -/

/-- Ambient cross-sectional dimension `p_n = 2 * (n + 2)` for the explicit two-factor model. -/
def twoFactorDim (n : ℕ) : ℕ := 2 * (n + 2)
theorem twoFactorDim_def (n : ℕ) : twoFactorDim n = 2 * (n + 2) := by rfl
@[simp, grind =] theorem twoFactorDim_apply (n : ℕ) : twoFactorDim n = 2 * (n + 2) := by rfl

/-- Deterministic two-column loading matrix in `ℝ^{(2(n+2)) × 2}` with all-ones column `0` and
balanced half-plus / half-minus orthogonal contrast column `1`. -/
def twoFactorLoading (n : ℕ) : Matrix (Fin (twoFactorDim n)) (Fin 2) ℝ :=
  Matrix.of fun (i : Fin (twoFactorDim n)) (j : Fin 2) ↦
    if (j : ℕ) = 0 then 1 else if (i : ℕ) < n + 2 then 1 else -1
theorem twoFactorLoading_def (n : ℕ) : twoFactorLoading n =
    Matrix.of fun (i : Fin (twoFactorDim n)) (j : Fin 2) ↦
      if (j : ℕ) = 0 then 1 else if (i : ℕ) < n + 2 then 1 else -1 := by rfl
@[simp, grind =] theorem twoFactorLoading_apply (n : ℕ) (i : Fin (twoFactorDim n)) (j : Fin 2) :
    twoFactorLoading n i j =
      if (j : ℕ) = 0 then 1 else if (i : ℕ) < n + 2 then 1 else -1 := by rfl

/-- Asymptotic combined normalized loading Gram matrix `[[I₂, I₂], [I₂, I₂]]` of rank `2`. -/
def twoFactorSigmaLambda : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ := Matrix.fromBlocks 1 1 1 1
theorem twoFactorSigmaLambda_def :
    twoFactorSigmaLambda = Matrix.fromBlocks (1 : Matrix (Fin 2) (Fin 2) ℝ) 1 1 1 := by rfl

/-- Left-regime latent factor sequence `f_{≤,t} = (2, (-1)^t)ᵀ`. -/
def twoFactorFLe (n : ℕ) (t : Fin n) : Fin 2 → ℝ := ![2, (-1 : ℝ) ^ (t : ℕ)]
theorem twoFactorFLe_def (n : ℕ) (t : Fin n) :
    twoFactorFLe n t = ![2, (-1 : ℝ) ^ (t : ℕ)] := by rfl
@[simp, grind =] theorem twoFactorFLe_zero (n : ℕ) (t : Fin n) : twoFactorFLe n t 0 = 2 := by rfl
@[simp, grind =] theorem twoFactorFLe_one (n : ℕ) (t : Fin n) :
    twoFactorFLe n t 1 = (-1 : ℝ) ^ (t : ℕ) := by rfl

/-- Right-regime latent factor sequence `f_{>,t} = (2, √2 (-1)^t)ᵀ`. -/
def twoFactorFGt (n : ℕ) (t : Fin n) : Fin 2 → ℝ := ![2, Real.sqrt 2 * (-1 : ℝ) ^ (t : ℕ)]
theorem twoFactorFGt_def (n : ℕ) (t : Fin n) :
    twoFactorFGt n t = ![2, Real.sqrt 2 * (-1 : ℝ) ^ (t : ℕ)] := by rfl
@[simp, grind =] theorem twoFactorFGt_zero (n : ℕ) (t : Fin n) : twoFactorFGt n t 0 = 2 := by rfl
@[simp, grind =] theorem twoFactorFGt_one (n : ℕ) (t : Fin n) :
    twoFactorFGt n t 1 = Real.sqrt 2 * (-1 : ℝ) ^ (t : ℕ) := by rfl

/-- Population left-regime factor second-moment matrix `diag(4, 1)`. -/
def twoFactorSigmaFLe : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![4, 1]
theorem twoFactorSigmaFLe_def : twoFactorSigmaFLe = Matrix.diagonal ![4, 1] := by rfl

/-- Population right-regime factor second-moment matrix `diag(4, 2)`. -/
def twoFactorSigmaFGt : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![4, 2]
theorem twoFactorSigmaFGt_def : twoFactorSigmaFGt = Matrix.diagonal ![4, 2] := by rfl

private lemma sum_twoFactor_sign_zero (n : ℕ) :
    (∑ i : Fin (twoFactorDim n), (if (i : ℕ) < n + 2 then (1 : ℝ) else -1)) = 0 := by
  have heq : twoFactorDim n = (n + 2) + (n + 2) := two_mul (n + 2)
  let e : Fin ((n + 2) + (n + 2)) ≃ Fin (twoFactorDim n) := (Fin.castOrderIso heq.symm).toEquiv
  rw [← Equiv.sum_comp e, Fin.sum_univ_add]
  have h1 : (∑ i : Fin (n + 2),
      (if ((e (Fin.castAdd (n + 2) i)) : ℕ) < n + 2 then (1 : ℝ) else -1)) = (n + 2 : ℝ) := by
    simp [e]
  have h2 : (∑ i : Fin (n + 2),
      (if ((e (Fin.natAdd (n + 2) i)) : ℕ) < n + 2 then (1 : ℝ) else -1)) = -(n + 2 : ℝ) := by
    simp [e]
  rw [h1, h2, add_neg_cancel]

private lemma twoFactorLoading_transpose_mul_self (n : ℕ) :
    (twoFactorLoading n)ᵀ * twoFactorLoading n =
      (twoFactorDim n : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  ext a b; fin_cases a <;> fin_cases b
  · simp [Matrix.mul_apply]
  · simpa [Matrix.mul_apply] using sum_twoFactor_sign_zero n
  · simpa [Matrix.mul_apply] using sum_twoFactor_sign_zero n
  · have hsq : ∀ i : Fin (twoFactorDim n), (if (i : ℕ) < n + 2 then (1 : ℝ) else -1) *
        (if (i : ℕ) < n + 2 then 1 else -1) = 1 := fun _ ↦ by split_ifs <;> norm_num
    simp [Matrix.mul_apply, hsq]

private lemma isOrthonormalCols_inv_sqrt_twoFactorLoading (n : ℕ) :
    ((Real.sqrt (twoFactorDim n : ℝ))⁻¹ • twoFactorLoading n).IsOrthonormalCols := by
  have hp_pos : (0 : ℝ) < twoFactorDim n := by exact_mod_cast (by simp : 0 < twoFactorDim n)
  rw [Matrix.isOrthonormalCols_iff, Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul,
    twoFactorLoading_transpose_mul_self, smul_smul, smul_smul, ← mul_inv,
    Real.mul_self_sqrt hp_pos.le, inv_mul_cancel₀ hp_pos.ne', one_smul]

/-- Pervasive loadings property for `twoFactorLoading` with shared pervasive rank `q = 2`. -/
theorem hasPervasiveLoadings_twoFactor :
    HasPervasiveLoadings twoFactorDim twoFactorLoading twoFactorLoading twoFactorSigmaLambda 2 := by
  rw [hasPervasiveLoadings_def]
  have hp_top : Filter.Tendsto twoFactorDim Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun n hn ↦ by simp only [twoFactorDim_apply]; omega⟩
  let B : Matrix (Fin 2) (Fin 2 ⊕ Fin 2) ℝ := Matrix.fromCols 1 1
  have hSL_eq : twoFactorSigmaLambda = Bᵀ * B := by
    ext (i | i) (j | j) <;>
      simp [twoFactorSigmaLambda_def, B, Matrix.mul_apply, Matrix.one_apply, eq_comm]
  have hSL_psd : twoFactorSigmaLambda.PosSemidef := by
    rw [hSL_eq]; simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.posSemidef_conjTranspose_mul_self B
  have hSL_rank : twoFactorSigmaLambda.rank = 2 := by
    refine le_antisymm ((hSL_eq ▸ Matrix.rank_mul_le_right Bᵀ B).trans
      ((Matrix.rank_le_card_height B).trans_eq (Fintype.card_fin 2))) ?_
    let P : Matrix (Fin 2 ⊕ Fin 2) (Fin 2) ℝ := Matrix.fromRows 1 0
    have hP : Pᵀ * twoFactorSigmaLambda * P = (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
      ext i j; simp [P, twoFactorSigmaLambda_def, Matrix.mul_apply, Matrix.one_apply, eq_comm]
    calc 2 = (Pᵀ * twoFactorSigmaLambda * P).rank := by rw [hP]; simp
      _ ≤ twoFactorSigmaLambda.rank :=
        (Matrix.rank_mul_le_left _ P).trans (Matrix.rank_mul_le_right Pᵀ _)
  have hgram : ∀ n : ℕ, (twoFactorDim n : ℝ)⁻¹ •
      ((combinedLoading (twoFactorLoading n) (twoFactorLoading n))ᵀ *
        combinedLoading (twoFactorLoading n) (twoFactorLoading n)) = twoFactorSigmaLambda :=
    fun n ↦ by
      have hp_pos : (0 : ℝ) < twoFactorDim n := by exact_mod_cast (by simp : 0 < twoFactorDim n)
      have hL := twoFactorLoading_transpose_mul_self n
      have hblock : (combinedLoading (twoFactorLoading n) (twoFactorLoading n))ᵀ *
          combinedLoading (twoFactorLoading n) (twoFactorLoading n) =
          (twoFactorDim n : ℝ) • twoFactorSigmaLambda := by
        ext (i | i) (j | j) <;>
          simpa [twoFactorSigmaLambda_def, Matrix.mul_apply, Matrix.smul_apply] using
            congrFun (congrFun hL i) j
      rw [hblock, smul_smul, inv_mul_cancel₀ hp_pos.ne', one_smul]
  refine ⟨hp_top, hSL_psd, hSL_rank, ?_⟩; simp_rw [hgram]; exact tendsto_const_nhds

private lemma abs_sum_Ico_neg_one_pow_le_one (k : ℕ) :
    ∀ m : ℕ, |∑ t ∈ Finset.Ico k (k + m), (-1 : ℝ) ^ t| ≤ 1
  | 0 => by simp
  | 1 => by simp [abs_pow]
  | m + 2 => by
    have hstep : Finset.Ico k (k + (m + 2)) =
        insert (k + m + 1) (insert (k + m) (Finset.Ico k (k + m))) := by
      ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
    have hpair_zero : (-1 : ℝ) ^ (k + m + 1) +
        ((-1 : ℝ) ^ (k + m) + ∑ t ∈ Finset.Ico k (k + m), (-1 : ℝ) ^ t) =
        ∑ t ∈ Finset.Ico k (k + m), (-1 : ℝ) ^ t := by rw [pow_succ]; ring
    rw [hstep, Finset.sum_insert (by simp), Finset.sum_insert (by simp), hpair_zero]
    exact abs_sum_Ico_neg_one_pow_le_one k m

private lemma abs_sum_macroBlock_neg_one_pow_le_one {n : ℕ} {a b : ℝ} (hb : b ≤ 1) :
    |∑ t ∈ macroBlock n a b, (-1 : ℝ) ^ (t : ℕ)| ≤ 1 := by
  have hbn : Nat.floor (b * (n : ℝ)) ≤ n := (Nat.floor_mono (by
    simpa only [one_mul] using mul_le_of_le_one_left (Nat.cast_nonneg n) hb)).trans_eq
    (Nat.floor_natCast n)
  rcases le_or_gt (Nat.floor (a * (n : ℝ))) (Nat.floor (b * (n : ℝ))) with hle | hgt
  · obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le hle
    let e : {t : Fin n // t ∈ macroBlock n a b} ≃
        {k : ℕ // k ∈ Finset.Ico (Nat.floor (a * (n : ℝ))) (Nat.floor (b * (n : ℝ)))} :=
      { toFun := fun ⟨t, ht⟩ ↦ ⟨t.1, Finset.mem_Ico.mpr ((mem_macroBlock_iff n a b t).mp ht)⟩
        invFun := fun ⟨k, hk⟩ ↦ ⟨⟨k, (Finset.mem_Ico.mp hk).2.trans_le hbn⟩,
          (mem_macroBlock_iff n a b _).mpr (Finset.mem_Ico.mp hk)⟩
        left_inv := fun ⟨_, _⟩ ↦ rfl, right_inv := fun ⟨_, _⟩ ↦ rfl }
    have hsum : (∑ t ∈ macroBlock n a b, (-1 : ℝ) ^ (t : ℕ)) =
        ∑ k ∈ Finset.Ico (Nat.floor (a * (n : ℝ))) (Nat.floor (b * (n : ℝ))), (-1 : ℝ) ^ k := by
      rw [← Finset.sum_coe_sort (macroBlock n a b), ← Finset.sum_coe_sort (Finset.Ico _ _)]
      exact Equiv.sum_comp e (fun x ↦ (-1 : ℝ) ^ (x : ℕ))
    rw [hsum, hm]; exact abs_sum_Ico_neg_one_pow_le_one _ m
  · have hemp : macroBlock n a b = ∅ := by
      ext t; simp only [mem_macroBlock_iff, Finset.notMem_empty, iff_false]
      exact fun h ↦ absurd (h.1.trans_lt h.2) (not_lt.mpr hgt.le)
    rw [hemp]; simp

private lemma diagonal_fin_two_posDef {c₀ c₁ : ℝ} (h0 : 0 < c₀) (h1 : 0 < c₁) :
    (Matrix.diagonal ![c₀, c₁]).PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨by ext i j; fin_cases i <;> fin_cases j <;> simp, fun x hx ↦ ?_⟩
  rw [show star x ⬝ᵥ (Matrix.diagonal ![c₀, c₁] *ᵥ x) = c₀ * x 0 ^ 2 + c₁ * x 1 ^ 2 by
    simp [Fin.sum_univ_two, dotProduct, Matrix.mulVec_diagonal]; ring]
  have hnz : x 0 ≠ 0 ∨ x 1 ≠ 0 := by by_contra! h; apply hx; ext i; fin_cases i <;> simp [h]
  rcases hnz with h | h
  · exact add_pos_of_pos_of_nonneg (mul_pos h0 (sq_pos_of_ne_zero h))
      (mul_nonneg h1.le (sq_nonneg _))
  · exact add_pos_of_nonneg_of_pos (mul_nonneg h0.le (sq_nonneg _))
      (mul_pos h1 (sq_pos_of_ne_zero h))

private lemma tendsto_inv_card_macroBlock_zero {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1) :
    Filter.Tendsto (fun n : ℕ ↦ ((macroBlock n a b).card : ℝ)⁻¹) Filter.atTop (nhds 0) := by
  have hpos : 0 < (b - a) / 2 := half_pos (sub_pos.mpr hab)
  have hev := (tendsto_card_macroBlock_div ha hab.le hb).eventually
    (lt_mem_nhds (by linarith [sub_pos.mpr hab] : (b - a) / 2 < b - a))
  refine squeeze_zero' (Filter.Eventually.of_forall fun _ ↦ inv_nonneg.mpr (Nat.cast_nonneg _)) ?_
    (by simpa only [mul_zero] using
      tendsto_one_div_atTop_nhds_zero_nat.const_mul (((b - a) / 2)⁻¹))
  filter_upwards [hev, Filter.eventually_ge_atTop 1] with n hn hn1
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
  exact (inv_anti₀ (mul_pos hpos hn_pos) ((lt_div_iff₀ hn_pos).mp hn).le).trans_eq
    (by rw [mul_inv, one_div])

private lemma tendsto_empSecondMoment_altFactor (c : ℝ) {a b : ℝ}
    (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1) :
    Filter.Tendsto
      (fun n : ℕ ↦ empSecondMoment (fun m (t : Fin m) ↦ ![2, c * (-1 : ℝ) ^ (t : ℕ)]) n a b)
      Filter.atTop (nhds (Matrix.diagonal ![4, c ^ 2])) := by
  have hentry : ∀ (n : ℕ) (i j : Fin 2),
      empSecondMoment (fun m (t : Fin m) ↦ ![2, c * (-1 : ℝ) ^ (t : ℕ)]) n a b i j =
        ((macroBlock n a b).card : ℝ)⁻¹ * ∑ t ∈ macroBlock n a b,
          (![2, c * (-1 : ℝ) ^ (t : ℕ)] i * ![2, c * (-1 : ℝ) ^ (t : ℕ)] j) := fun n i j ↦ by
    rw [empSecondMoment_eq_inv_card_smul_sum, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul]; rfl
  refine tendsto_pi_nhds.mpr fun i ↦ tendsto_pi_nhds.mpr fun j ↦ ?_
  have hne := macroBlock_nonempty_eventually ha hab hb
  have hoff_lim : Filter.Tendsto (fun n : ℕ ↦ ((macroBlock n a b).card : ℝ)⁻¹ *
      ∑ t ∈ macroBlock n a b, (2 * c) * (-1 : ℝ) ^ (t : ℕ)) Filter.atTop (nhds 0) := by
    refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero (fun _ ↦ norm_nonneg _)
      (fun n ↦ ?_) (by simpa only [mul_zero] using
        (tendsto_inv_card_macroBlock_zero ha hab hb).const_mul (2 * |c|)))
    rw [Real.norm_eq_abs, ← Finset.mul_sum, abs_mul,
      abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)), abs_mul, abs_mul,
      abs_of_nonneg zero_le_two]
    exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (abs_sum_macroBlock_neg_one_pow_le_one hb) (mul_nonneg zero_le_two (abs_nonneg c)))
      (inv_nonneg.mpr (Nat.cast_nonneg _))).trans_eq (by ring)
  simp_rw [hentry]; fin_cases i <;> fin_cases j
  · refine tendsto_const_nhds.congr' (hne.mono fun n hnen ↦ ?_)
    have hc0 : ((macroBlock n a b).card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hnen.card_pos.ne'
    simp only [Fin.zero_eta, Matrix.cons_val_zero, Matrix.diagonal_apply_eq, Finset.sum_const,
      nsmul_eq_mul]; field_simp [hc0]; ring
  · simp only [Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, Matrix.diagonal_apply_ne _ (by decide : (0 : Fin 2) ≠ 1)]
    exact hoff_lim.congr fun n ↦ congrArg (_ * ·) (Finset.sum_congr rfl fun _ _ ↦ by ring)
  · simp only [Fin.mk_one, Fin.zero_eta, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      Matrix.cons_val_zero, Matrix.diagonal_apply_ne _ (by decide : (1 : Fin 2) ≠ 0)]
    exact hoff_lim.congr fun n ↦ congrArg (_ * ·) (Finset.sum_congr rfl fun _ _ ↦ by ring)
  · refine tendsto_const_nhds.congr' (hne.mono fun n hnen ↦ ?_)
    have hc0 : ((macroBlock n a b).card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hnen.card_pos.ne'
    have hsq : ∀ t : Fin n, (c * (-1 : ℝ) ^ (t : ℕ)) * (c * (-1 : ℝ) ^ (t : ℕ)) = c ^ 2 :=
      fun t ↦ by linear_combination c ^ 2 * neg_one_pow_mul_self (t : ℕ)
    simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_fin_one, Matrix.diagonal_apply_eq,
      hsq, Finset.sum_const, nsmul_eq_mul]; field_simp [hc0]

/-- Factor SLLN property for `(twoFactorFLe, twoFactorFGt)` with positive-definite regime limits
`diag(4, 1)` and `diag(4, 2)`. -/
theorem hasFactorSLLN_twoFactor {θ : ℝ} (hθ : θ ∈ Set.Ioo 0 1) :
    HasFactorSLLN θ twoFactorFLe twoFactorFGt twoFactorSigmaFLe twoFactorSigmaFGt := by
  rw [hasFactorSLLN_def, twoFactorSigmaFLe_def, twoFactorSigmaFGt_def]
  refine ⟨diagonal_fin_two_posDef (by norm_num) (by norm_num),
    diagonal_fin_two_posDef (by norm_num) (by norm_num), fun a b hab ↦ ?_, fun c d hcd ↦ ?_⟩
  · obtain ⟨ha, hlt, hb⟩ := (inLeftRegime_def θ a b).mp hab
    have ht := tendsto_empSecondMoment_altFactor 1 ha hlt (hb.trans hθ.2.le)
    rw [one_pow] at ht; refine ht.congr fun n ↦ ?_
    congr 1; funext m t; ext i; fin_cases i <;> simp
  · obtain ⟨hc, hlt, hd⟩ := (inRightRegime_def θ c d).mp hcd
    have ht := tendsto_empSecondMoment_altFactor (Real.sqrt 2) (hθ.1.le.trans hc) hlt hd
    rw [Real.sq_sqrt zero_le_two] at ht; exact ht.congr fun _ ↦ rfl

open scoped Matrix.Norms.Frobenius in
/-- Exact normalized between-regime signal contrast `(p_n)⁻¹ ‖Σ_≤^sig - Σ_>^sig‖_F = 1` for every
`n` in the two-factor model. -/
theorem inv_mul_frobenius_regimeSignalMoment_sub_twoFactor (n : ℕ) :
    (twoFactorDim n : ℝ)⁻¹ *
      ‖regimeSignalMoment (twoFactorLoading n) twoFactorSigmaFLe -
        regimeSignalMoment (twoFactorLoading n) twoFactorSigmaFGt‖ = 1 := by
  set Xi := regimeSignalMoment (twoFactorLoading n) twoFactorSigmaFLe -
    regimeSignalMoment (twoFactorLoading n) twoFactorSigmaFGt
  have hp_pos : (0 : ℝ) < twoFactorDim n := by exact_mod_cast (by simp : 0 < twoFactorDim n)
  have hXi_diag :
      Xi = twoFactorLoading n * Matrix.diagonal ![(0 : ℝ), -1] * (twoFactorLoading n)ᵀ := by
    rw [show Xi = twoFactorLoading n * (twoFactorSigmaFLe - twoFactorSigmaFGt) *
        (twoFactorLoading n)ᵀ by simp only [Xi, regimeSignalMoment_def, ← Matrix.mul_sub,
          ← Matrix.sub_mul],
      show twoFactorSigmaFLe - twoFactorSigmaFGt = Matrix.diagonal ![(0 : ℝ), -1] by
        ext i j; fin_cases i <;> fin_cases j <;>
          simp [twoFactorSigmaFLe_def, twoFactorSigmaFGt_def]; norm_num]
  have hentry : ∀ i j : Fin (twoFactorDim n), ‖Xi i j‖ ^ (2 : ℝ) = 1 := fun i j ↦ by
    have hval : Xi i j = -(twoFactorLoading n i 1 * twoFactorLoading n j 1) := by
      rw [hXi_diag]; simp [Matrix.mul_apply, Fin.sum_univ_two]; split_ifs <;> ring
    have h1 : |twoFactorLoading n i 1| = 1 := by simp; split_ifs <;> norm_num
    have h2 : |twoFactorLoading n j 1| = 1 := by simp; split_ifs <;> norm_num
    rw [Real.norm_eq_abs, hval, abs_neg, abs_mul, h1, h2, mul_one, Real.one_rpow]
  have hfrob : ‖Xi‖ = (twoFactorDim n : ℝ) := by
    rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow]; simp_rw [hentry]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    rw [← sq, Real.sqrt_sq hp_pos.le]
  rw [hfrob, inv_mul_cancel₀ hp_pos.ne']

/-- Positive asymptotic regime separation for the two-factor model. -/
theorem hasFactorRegimeSep_twoFactor :
    HasFactorRegimeSep twoFactorDim twoFactorLoading twoFactorLoading
      twoFactorSigmaFLe twoFactorSigmaFGt := by
  rw [hasFactorRegimeSep_def]
  simp_rw [← EReal.coe_mul, inv_mul_frobenius_regimeSignalMoment_sub_twoFactor, EReal.coe_one,
    Filter.liminf_const]; exact zero_lt_one

/-- Identically zero error trivially satisfies negligible error energy on the pervasive scale. -/
theorem hasNegligibleFactorError_zero (p : ℕ → ℕ) :
    HasNegligibleFactorError p (fun _ _ _ ↦ 0) := by
  rw [hasNegligibleFactorError_def]; intro a b _ _ _
  have h0 : ∀ n : ℕ, factorBlockMoment (p := p) (fun _ _ _ ↦ 0) n a b = 0 := fun n ↦ by
    rw [factorBlockMoment_def]
    simp only [TauCeti.sampleSecondMoment_def, TauCeti.finiteMean_eq_inv_smul_sum, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul, smul_eq_zero]
    right
    rw [show Matrix.vecMulVec (fun _ : Fin (p n) ↦ (0 : ℝ)) (star fun _ ↦ 0) = 0 by
      ext; simp [Matrix.vecMulVec_apply], mul_zero]
  simp_rw [h0, Matrix.spectralNorm_zero, mul_zero]; exact tendsto_const_nhds

private lemma exists_unit_mem_of_finrank_pos {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (W : Submodule ℝ E)
    (hW : 0 < Module.finrank ℝ W) : ∃ u ∈ W, ‖u‖ = 1 := by
  obtain ⟨⟨z, hzW⟩, hz0⟩ := (Module.finrank_pos_iff_exists_ne_zero (R := ℝ) (M := W)).mp hW
  have hz_ne : z ≠ 0 := fun h ↦ hz0 (Subtype.ext h)
  exact ⟨‖z‖⁻¹ • z, W.smul_mem _ hzW, by
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hz_ne)]⟩

private lemma globalSignal_rankOne_lead_and_gap {θ : ℝ} (hθ : θ ∈ Set.Ioo 0 1) (n : ℕ) :
    ∃ (h1m : 1 ≤ twoFactorDim n)
      (hM : ((twoFactorDim n : ℝ)⁻¹ • globalSignalMoment θ (twoFactorLoading n)
        (twoFactorLoading n) twoFactorSigmaFLe twoFactorSigmaFGt).IsHermitian),
      IsLeadingEigenBasis
        ((twoFactorDim n : ℝ)⁻¹ • globalSignalMoment θ (twoFactorLoading n) (twoFactorLoading n)
          twoFactorSigmaFLe twoFactorSigmaFGt)
        ((Real.sqrt (twoFactorDim n : ℝ))⁻¹ • allOnesLoading (twoFactorDim n)) ∧
      ∀ (i : Fin 1) (k : Fin (twoFactorDim n)), k ∉ Set.range (Fin.castLEEmb h1m) →
        2 ≤ |(Matrix.isSymmetric_toEuclideanLin_iff.mpr hM).eigenvalues
          (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := twoFactorDim n)) (Fin.castLEEmb h1m i) -
          (Matrix.isSymmetric_toEuclideanLin_iff.mpr hM).eigenvalues
            (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := twoFactorDim n)) k| := by
  have hm_pos : 0 < twoFactorDim n := by simp
  have h1m : 1 ≤ twoFactorDim n := hm_pos
  have hm_real_pos : (0 : ℝ) < twoFactorDim n := Nat.cast_pos.mpr hm_pos
  set V : Matrix (Fin (twoFactorDim n)) (Fin 2) ℝ :=
    (Real.sqrt (twoFactorDim n : ℝ))⁻¹ • twoFactorLoading n
  set u₀ : Matrix (Fin (twoFactorDim n)) (Fin 1) ℝ :=
    (Real.sqrt (twoFactorDim n : ℝ))⁻¹ • allOnesLoading (twoFactorDim n)
  set D : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![4, 2 - θ]
  set M_sig : Matrix (Fin (twoFactorDim n)) (Fin (twoFactorDim n)) ℝ :=
    (twoFactorDim n : ℝ)⁻¹ • globalSignalMoment θ (twoFactorLoading n) (twoFactorLoading n)
      twoFactorSigmaFLe twoFactorSigmaFGt
  have hV : V.IsOrthonormalCols := isOrthonormalCols_inv_sqrt_twoFactorLoading n
  have hu0_eq : u₀ = V.submatrix id (Fin.castLE (by decide : 1 ≤ 2)) := by
    ext i j; fin_cases j; simp [u₀, V]
  have hMsig_V : M_sig = V * D * Vᵀ := by
    have hdiag : θ • twoFactorSigmaFLe + (1 - θ) • twoFactorSigmaFGt = D := by
      ext a b; fin_cases a <;> fin_cases b <;>
        simp [D, twoFactorSigmaFLe_def, twoFactorSigmaFGt_def] <;> ring
    have hglob : globalSignalMoment θ (twoFactorLoading n) (twoFactorLoading n)
        twoFactorSigmaFLe twoFactorSigmaFGt =
      twoFactorLoading n * (θ • twoFactorSigmaFLe + (1 - θ) • twoFactorSigmaFGt) *
        (twoFactorLoading n)ᵀ := by
      simp only [globalSignalMoment_def, regimeSignalMoment_def, Matrix.mul_add, Matrix.add_mul,
        Matrix.mul_smul, Matrix.smul_mul]
    simp only [M_sig, V, hglob, hdiag, Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul,
      smul_smul, ← mul_inv, Real.mul_self_sqrt hm_real_pos.le]
  have hM : M_sig.IsHermitian := by
    rw [hMsig_V]; simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      ((diagonal_fin_two_posDef (by norm_num)
        (by linarith [hθ.2])).posSemidef.mul_mul_conjTranspose_same V).isHermitian
  have hV_adj : V.toEuclideanLin = LinearMap.adjoint (Vᵀ.toEuclideanLin) := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_transpose] using
      Matrix.toEuclideanLin_conjTranspose_eq_adjoint Vᵀ
  have hquad : ∀ x : EuclideanSpace ℝ (Fin (twoFactorDim n)), ⟪M_sig.toEuclideanLin x, x⟫_ℝ =
      4 * (Vᵀ.toEuclideanLin x).ofLp 0 ^ 2 + (2 - θ) * (Vᵀ.toEuclideanLin x).ofLp 1 ^ 2 :=
    fun x ↦ by
      change ⟪(Matrix.toLpLin 2 2 M_sig) x, x⟫_ℝ = _
      rw [hMsig_V, Matrix.mul_assoc, Matrix.toLpLin_mul 2 2 2, Matrix.toLpLin_mul 2 2 2,
        LinearMap.comp_apply, LinearMap.comp_apply]
      change ⟪V.toEuclideanLin (D.toEuclideanLin (Vᵀ.toEuclideanLin x)), x⟫_ℝ = _
      rw [hV_adj, LinearMap.adjoint_inner_left]
      set y := Vᵀ.toEuclideanLin x; rw [PiLp.inner_apply]
      simp [D, Matrix.toLpLin_apply, Matrix.mulVec_diagonal, Fin.sum_univ_two]; ring
  have hy_sq : ∀ x : EuclideanSpace ℝ (Fin (twoFactorDim n)),
      (Vᵀ.toEuclideanLin x).ofLp 0 ^ 2 + (Vᵀ.toEuclideanLin x).ofLp 1 ^ 2 ≤ ‖x‖ ^ 2 := fun x ↦ by
    have hnorm : (Vᵀ.toEuclideanLin x).ofLp 0 ^ 2 + (Vᵀ.toEuclideanLin x).ofLp 1 ^ 2 =
        ‖Vᵀ.toEuclideanLin x‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq (Vᵀ.toEuclideanLin x), PiLp.inner_apply, Fin.sum_univ_two]
      simp
    have hle : ‖Vᵀ.toEuclideanLin x‖ ≤ ‖x‖ :=
      (Matrix.norm_toEuclideanLin_le_spectralNorm Vᵀ x).trans ((mul_le_mul_of_nonneg_right
        (by rw [Matrix.spectralNorm_transpose]; exact hV.spectralNorm_le_one)
        (norm_nonneg x)).trans_eq (one_mul _))
    rw [hnorm]; exact pow_le_pow_left₀ (norm_nonneg _) hle 2
  set w₀ : EuclideanSpace ℝ (Fin (twoFactorDim n)) := u₀.toEuclideanLin (EuclideanSpace.single 0 1)
  have hw0_eq : w₀ = V.toEuclideanLin (EuclideanSpace.single 0 1) := by
    ext i; simp [w₀, hu0_eq, toEuclideanLin_single_coord_local]
  have hw0_norm : ‖w₀‖ = 1 := by rw [hw0_eq, hV.norm_toEuclideanLin]; simp [EuclideanSpace.single]
  have hw0_ne : w₀ ≠ 0 := fun h ↦ by simp [h] at hw0_norm
  have hVtw0 : ∀ x : EuclideanSpace ℝ (Fin (twoFactorDim n)),
      (Vᵀ.toEuclideanLin x).ofLp 0 = ⟪w₀, x⟫_ℝ := fun x ↦ by
    rw [hw0_eq, hV_adj, LinearMap.adjoint_inner_left]
    simp [EuclideanSpace.single, PiLp.inner_apply]
  have hMw0 : M_sig.toEuclideanLin w₀ = (4 : ℝ) • w₀ := by
    have hVtw0_vec : Vᵀ.toEuclideanLin w₀ = EuclideanSpace.single 0 1 := by
      rw [hw0_eq]; change (Matrix.toLpLin 2 2 Vᵀ) ((Matrix.toLpLin 2 2 V) _) = _
      rw [← LinearMap.comp_apply, ← Matrix.toLpLin_mul 2 2 2, Matrix.isOrthonormalCols_iff.mp hV]
      ext j; simp
    have hDw0 : D.toEuclideanLin (EuclideanSpace.single 0 1) =
        (4 : ℝ) • EuclideanSpace.single 0 1 := by
      ext j; fin_cases j <;> simp [D, Matrix.toLpLin_apply, EuclideanSpace.single, PiLp.ofLp_single]
    change (Matrix.toLpLin 2 2 M_sig) w₀ = _
    rw [hMsig_V, Matrix.mul_assoc, Matrix.toLpLin_mul 2 2 2, Matrix.toLpLin_mul 2 2 2,
      LinearMap.comp_apply, LinearMap.comp_apply]
    change V.toEuclideanLin (D.toEuclideanLin (Vᵀ.toEuclideanLin w₀)) = _
    rw [hVtw0_vec, hDw0, map_smul, ← hw0_eq]
  have hSymM := Matrix.isSymmetric_toEuclideanLin_iff.mpr hM
  set hm_fin := finrank_euclideanSpace_fin (𝕜 := ℝ) (n := twoFactorDim n)
  have heig0 : hSymM.eigenvalues hm_fin ⟨0, hm_pos⟩ = 4 := by
    obtain ⟨W, hW_dim, hW_le⟩ :=
      hSymM.exists_submodule_forall_unit_eigenvalue_le_re_inner hm_fin ⟨0, hm_pos⟩
    obtain ⟨u, huW, hu_norm⟩ := exists_unit_mem_of_finrank_pos W (by omega)
    have hle4 : hSymM.eigenvalues hm_fin ⟨0, hm_pos⟩ ≤ 4 := (hW_le u huW hu_norm).trans
      (by rw [RCLike.re_to_real, hquad u]
          nlinarith [hy_sq u, hu_norm, hθ.1, sq_nonneg ((Vᵀ.toEuclideanLin u).ofLp 1)])
    obtain ⟨y, hy_mem, hy_norm, hy_le⟩ :=
      hSymM.exists_unit_vector_re_inner_le_eigenvalue hm_fin ⟨0, hm_pos⟩ (ℝ ∙ w₀)
        (by simpa using finrank_span_singleton hw0_ne)
    have hMy : M_sig.toEuclideanLin y = (4 : ℝ) • y := by
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hy_mem; rw [map_smul, hMw0, smul_comm]
    exact le_antisymm hle4 (by simpa only [RCLike.re_to_real, hMy, inner_smul_left, conj_trivial,
      real_inner_self_eq_norm_sq, hy_norm, one_pow, mul_one] using hy_le)
  have hlead : IsLeadingEigenBasis M_sig u₀ := by
    refine (isLeadingEigenBasis_def M_sig u₀).mpr ⟨hM, h1m, ?_⟩
    rw [LinearMap.IsSymmetric.isOrderedEigenframe_iff]
    refine ⟨?_, fun j ↦ ?_⟩
    · rw [orthonormal_iff_ite]; intro a b; fin_cases a; fin_cases b; simp [w₀, hw0_norm]
    · fin_cases j
      change M_sig.toEuclideanLin w₀ = (hSymM.eigenvalues hm_fin (Fin.castLEEmb h1m 0)) • w₀
      rw [show Fin.castLEEmb h1m 0 = ⟨0, hm_pos⟩ from Fin.ext rfl, heig0, hMw0]
  refine ⟨h1m, hM, hlead, fun i k hk ↦ ?_⟩; fin_cases i
  have hk_pos : 0 < (k : ℕ) := Nat.pos_of_ne_zero fun hk0 ↦ hk ⟨0, Fin.ext (by simp [hk0])⟩
  obtain ⟨W, hW_dim, hW_le⟩ := hSymM.exists_submodule_forall_unit_eigenvalue_le_re_inner hm_fin k
  set K : Submodule ℝ (EuclideanSpace ℝ (Fin (twoFactorDim n))) := ℝ ∙ w₀
  have hK_dim : Module.finrank ℝ K = 1 := finrank_span_singleton hw0_ne
  have hK_orth := Submodule.finrank_add_finrank_orthogonal K
  have hgrass := Submodule.finrank_sup_add_finrank_inf_eq W Kᗮ
  have hsup_le := Submodule.finrank_le (W ⊔ Kᗮ)
  obtain ⟨u, huWK, hu_norm⟩ := exists_unit_mem_of_finrank_pos (W ⊓ Kᗮ) (by omega)
  have hu0_in : (Vᵀ.toEuclideanLin u).ofLp 0 = 0 := by
    rw [hVtw0, Submodule.mem_orthogonal_singleton_iff_inner_right.mp huWK.2]
  have hy1 : (Vᵀ.toEuclideanLin u).ofLp 1 ^ 2 ≤ 1 := by
    have h := hy_sq u; rw [hu0_in, hu_norm] at h; linarith
  have hk_le : hSymM.eigenvalues hm_fin k ≤ 2 - θ := (hW_le u huWK.1 hu_norm).trans
    (by rw [RCLike.re_to_real, hquad u, hu0_in]; nlinarith [hy1, hθ.2])
  change 2 ≤ |hSymM.eigenvalues hm_fin (Fin.castLEEmb h1m 0) - hSymM.eigenvalues hm_fin k|
  rw [show Fin.castLEEmb h1m 0 = ⟨0, hm_pos⟩ from Fin.ext rfl, heig0]
  exact (by linarith [hθ.1] : 2 ≤ 4 - hSymM.eigenvalues hm_fin k).trans (le_abs_self _)

/-- Under working-rank underestimation `r = 1 < 2 = q`, for every leading-`1` empirical PCA
eigenbasis sequence `Uhat`, every macroscopic block second moment of the `1`-dimensional rescaled
PCA score series converges to `4 • 1`. -/
theorem tendsto_empSecondMoment_underestimated_twoFactor {θ : ℝ} (hθ : θ ∈ Set.Ioo 0 1)
    (Uhat : ∀ n, Matrix (Fin (twoFactorDim n)) (Fin 1) ℝ)
    (hUhat : ∀ᶠ n in Filter.atTop,
      IsLeadingEigenBasis (TauCeti.sampleSecondMoment
        (factorObs θ twoFactorLoading twoFactorLoading twoFactorFLe twoFactorFGt
          (fun _ _ _ ↦ 0) n)) (Uhat n)) {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1) :
    Filter.Tendsto (fun n ↦ empSecondMoment (rescaledPcaSignal Uhat
      (factorObs θ twoFactorLoading twoFactorLoading twoFactorFLe twoFactorFGt (fun _ _ _ ↦ 0)))
      n a b) Filter.atTop (nhds ((4 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ))) := by
  open scoped Matrix.Norms.Frobenius in
  set x := factorObs θ twoFactorLoading twoFactorLoading twoFactorFLe twoFactorFGt (fun _ _ _ ↦ 0)
  set y₁ := rescaledPcaSignal Uhat x
  let u₀ : ∀ n, Matrix (Fin (twoFactorDim n)) (Fin 1) ℝ := fun n ↦
    (Real.sqrt (twoFactorDim n : ℝ))⁻¹ • allOnesLoading (twoFactorDim n)
  have hDK : Filter.Tendsto (fun n ↦ Matrix.spectralNorm
      (Uhat n * (Uhat n)ᵀ - u₀ n * (u₀ n)ᵀ)) Filter.atTop (nhds 0) := by
    have hsub := tendsto_inv_mul_globalSignalMoment_sub hθ hasPervasiveLoadings_twoFactor
      (hasFactorSLLN_twoFactor hθ) (hasNegligibleFactorError_zero twoFactorDim)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa only [mul_zero, zero_div] using (hsub.const_mul 2).div_const 2)
      (Filter.Eventually.of_forall fun _ ↦ Matrix.spectralNorm_nonneg _) ?_
    filter_upwards [hUhat] with n hUh
    obtain ⟨h1m, _, hlead, hgap⟩ := globalSignal_rankOne_lead_and_gap hθ n
    have hp_pos : (0 : ℝ) < (twoFactorDim n : ℝ)⁻¹ := inv_pos.mpr (Nat.cast_pos.mpr (by simp))
    have hdk := dk_projection_spectralNorm_le h1m hlead
      (isLeadingEigenBasis_smul_pos_local hp_pos hUh) two_pos hgap
    rwa [Nat.cast_one, Real.sqrt_one, one_mul, ← smul_sub, Matrix.spectralNorm_smul,
      abs_of_nonneg hp_pos.le] at hdk
  let g : ∀ n, Fin n → Fin 2 → ℝ := fun n t ↦
    if (t : ℕ) < Nat.floor (θ * (n : ℝ)) then twoFactorFLe n t else twoFactorFGt n t
  have hx_eq : ∀ n (t : Fin n), x n t = twoFactorLoading n *ᵥ g n t := fun n t ↦ by
    ext i; simp only [x, g, factorObs_apply, Pi.add_apply, add_zero, factorSignal_def]
    split_ifs <;> rfl
  let V : ∀ n, Matrix (Fin (twoFactorDim n)) (Fin 2) ℝ := fun n ↦
    (Real.sqrt (twoFactorDim n : ℝ))⁻¹ • twoFactorLoading n
  let B : ∀ n, Matrix (Fin (twoFactorDim n)) (Fin (twoFactorDim n)) ℝ := fun n ↦
    (twoFactorDim n : ℝ)⁻¹ • factorBlockMoment x n a b
  have hB_eq : ∀ n, B n = V n * empSecondMoment g n a b * (V n)ᵀ := fun n ↦ by
    have hbm : factorBlockMoment x n a b =
        twoFactorLoading n * empSecondMoment g n a b * (twoFactorLoading n)ᵀ := by
      rw [factorBlockMoment_def, show (fun t : macroBlock n a b ↦ x n t.1) =
        fun t : macroBlock n a b ↦ (twoFactorLoading n)ᵀᵀ *ᵥ g n t.1 from
        funext fun t ↦ by rw [Matrix.transpose_transpose, hx_eq],
        empSecondMoment_def, sampleSecondMoment_transpose_mulVec, Matrix.transpose_transpose]
    simp only [B, V, hbm, Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      ← mul_inv, Real.mul_self_sqrt (Nat.cast_nonneg (twoFactorDim n))]
  have hB_frob : ∀ n, ‖B n‖ ≤ 8 := fun n ↦ by
    have hV_orth := isOrthonormalCols_inv_sqrt_twoFactorLoading n
    rw [hB_eq n, hV_orth.frobenius_norm_mul_transpose_right, hV_orth.frobenius_norm_mul_left_eq]
    have hsqrt2 : Real.sqrt 2 ≤ 2 := (Real.sqrt_le_left zero_le_two).mpr (by norm_num)
    have hg_le : ∀ (t : Fin n) (i : Fin 2), |g n t i| ≤ 2 := fun t i ↦ by
      dsimp only [g]; split_ifs <;> fin_cases i
      · simp
      · simp [abs_pow]
      · simp
      · simp only [Fin.mk_one, twoFactorFGt_one, abs_mul, abs_pow, abs_neg, abs_one, one_pow,
          mul_one, abs_of_nonneg (Real.sqrt_nonneg 2)]; exact hsqrt2
    have hentry : ∀ i j : Fin 2, |empSecondMoment g n a b i j| ≤ 4 := fun i j ↦ by
      rw [empSecondMoment_eq_inv_card_smul_sum, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul,
        abs_mul, abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))]
      rcases Nat.eq_zero_or_pos (macroBlock n a b).card with hc0 | hc_pos
      · simp [hc0]
      · have hc_real : (0 : ℝ) < (macroBlock n a b).card := Nat.cast_pos.mpr hc_pos
        have hsum_le : |∑ t ∈ macroBlock n a b, Matrix.vecMulVec (g n t) (g n t) i j| ≤
            ((macroBlock n a b).card : ℝ) * 4 :=
          (Finset.abs_sum_le_sum_abs _ _).trans
            ((Finset.sum_le_sum (g := fun _ ↦ (4 : ℝ)) fun t _ ↦ by
              rw [Matrix.vecMulVec_apply, abs_mul]
              nlinarith [hg_le t i, hg_le t j, abs_nonneg (g n t i), abs_nonneg (g n t j)]).trans_eq
              (by simp))
        exact (mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.mpr hc_real.le)).trans_eq
          (by field_simp [hc_real.ne'])
    have h16 : ∀ i j : Fin 2, ‖empSecondMoment g n a b i j‖ ^ (2 : ℝ) ≤ 16 := fun i j ↦ by
      rw [Real.rpow_two, Real.norm_eq_abs]
      nlinarith [hentry i j, abs_nonneg (empSecondMoment g n a b i j)]
    rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow]
    exact (Real.sqrt_le_left (by norm_num)).mpr
      ((Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ h16 i j).trans (by norm_num))
  have h00_tend : Filter.Tendsto (fun n ↦ empSecondMoment y₁ n a b 0 0) Filter.atTop (nhds 4) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero' (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
      (by simpa only [mul_zero] using hDK.const_mul 16)
    filter_upwards [hUhat, macroBlock_nonempty_eventually ha hab hb] with n hUh hnen
    have hV_orth := isOrthonormalCols_inv_sqrt_twoFactorLoading n
    have hu0_eq : u₀ n = (V n).submatrix id (Fin.castLE (by decide : 1 ≤ 2)) := by
      ext i j; fin_cases j; simp [u₀, V]
    have hu0_orth : (u₀ n).IsOrthonormalCols :=
      (globalSignal_rankOne_lead_and_gap hθ n).choose_spec.choose_spec.1.isOrthonormalCols
    have hy_eq : empSecondMoment y₁ n a b = (Uhat n)ᵀ * B n * Uhat n := by
      dsimp only [B]; rw [empSecondMoment_rescaledPcaSignal, Matrix.mul_smul, Matrix.smul_mul]
    have hy_nn : 0 ≤ empSecondMoment y₁ n a b 0 0 := by
      simpa [dotProduct, Matrix.mulVec] using
        (posSemidef_empSecondMoment y₁ n a b).dotProduct_mulVec_nonneg ![1]
    have hfrob_fin1 : ∀ M : Matrix (Fin 1) (Fin 1) ℝ, 0 ≤ M 0 0 → ‖M‖ = M 0 0 := fun M hM0 ↦ by
      rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow, Fin.sum_univ_one, Fin.sum_univ_one,
        Real.rpow_two, Real.norm_eq_abs, sq_abs, Real.sqrt_sq hM0]
    have hu0_val : (u₀ n)ᵀ * B n * u₀ n = (4 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
      have huV : (u₀ n)ᵀ * V n = !![1, 0] := by
        rw [show (u₀ n)ᵀ * V n = ((V n)ᵀ * V n).submatrix (Fin.castLE (by decide)) id by
          ext r c; simp [hu0_eq, Matrix.mul_apply], Matrix.isOrthonormalCols_iff.mp hV_orth]
        ext r c; fin_cases r; fin_cases c <;> rfl
      have hVu : (V n)ᵀ * u₀ n = !![1; 0] := by
        rw [← Matrix.transpose_transpose (u₀ n), ← Matrix.transpose_mul, huV]
        ext r c; fin_cases r <;> fin_cases c <;> rfl
      have hg00 : empSecondMoment g n a b 0 0 = 4 := by
        have hc0 : ((macroBlock n a b).card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hnen.card_pos.ne'
        have hg0 : ∀ t : Fin n, g n t 0 = 2 := fun t ↦ by dsimp [g]; split_ifs <;> rfl
        rw [empSecondMoment_eq_inv_card_smul_sum, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul]
        simp only [Matrix.vecMulVec_apply, hg0, Finset.sum_const, nsmul_eq_mul]
        field_simp [hc0]; ring
      rw [hB_eq n, show (u₀ n)ᵀ * (V n * empSecondMoment g n a b * (V n)ᵀ) * u₀ n =
        ((u₀ n)ᵀ * V n) * empSecondMoment g n a b * ((V n)ᵀ * u₀ n) by
        simp only [Matrix.mul_assoc], huV, hVu]
      ext r c; fin_cases r; fin_cases c
      simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.vecMul, dotProduct, hg00]
    set Ph := Uhat n * (Uhat n)ᵀ; set Ps := u₀ n * (u₀ n)ᵀ
    have hnorm_y : empSecondMoment y₁ n a b 0 0 = ‖Ph * B n * Ph‖ := by
      rw [← hfrob_fin1 _ hy_nn, hy_eq, proj_frobeniusNorm_eq_proj_projector hUh.isOrthonormalCols]
    have hnorm_4 : (4 : ℝ) = ‖Ps * B n * Ps‖ := by
      have h1 : ‖(4 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ)‖ = 4 :=
        (hfrob_fin1 _ (by simp)).trans (by simp)
      rw [← h1, ← hu0_val, proj_frobeniusNorm_eq_proj_projector hu0_orth]
    have hdiff_le : ‖Ph * B n * Ph - Ps * B n * Ps‖ ≤ 2 * ‖B n‖ * Matrix.spectralNorm (Ph - Ps) :=
      by
        rw [show Ph * B n * Ph - Ps * B n * Ps = (Ph - Ps) * B n * Ph + Ps * (B n * (Ph - Ps)) by
          simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_assoc]; abel]
        have ha1 : ‖(Ph - Ps) * B n * Ph‖ ≤ ‖B n‖ * Matrix.spectralNorm (Ph - Ps) :=
          ((Matrix.frobenius_norm_mul_le_mul_spectralNorm _ Ph).trans
            (mul_le_mul_of_nonneg_right (Matrix.frobenius_norm_mul_le_spectralNorm_mul _ _)
              (Matrix.spectralNorm_nonneg _))).trans
            ((mul_le_mul_of_nonneg_left hUh.isOrthonormalCols.spectralNorm_mul_transpose_self_le_one
              (mul_nonneg (Matrix.spectralNorm_nonneg _) (norm_nonneg _))).trans_eq (by ring))
        have hb1 : ‖Ps * (B n * (Ph - Ps))‖ ≤ ‖B n‖ * Matrix.spectralNorm (Ph - Ps) :=
          ((Matrix.frobenius_norm_mul_le_spectralNorm_mul Ps _).trans
            (mul_le_mul_of_nonneg_left (Matrix.frobenius_norm_mul_le_mul_spectralNorm _ _)
              (Matrix.spectralNorm_nonneg _))).trans
            ((mul_le_mul_of_nonneg_right hu0_orth.spectralNorm_mul_transpose_self_le_one
              (mul_nonneg (norm_nonneg _) (Matrix.spectralNorm_nonneg _))).trans_eq (one_mul _))
        linarith [norm_add_le ((Ph - Ps) * B n * Ph) (Ps * (B n * (Ph - Ps)))]
    rw [Real.norm_eq_abs, hnorm_y, hnorm_4]
    exact (abs_norm_sub_norm_le _ _).trans
      (hdiff_le.trans (by nlinarith [hB_frob n, Matrix.spectralNorm_nonneg (Ph - Ps)]))
  refine tendsto_pi_nhds.mpr fun i ↦ tendsto_pi_nhds.mpr fun j ↦ ?_
  fin_cases i; fin_cases j; simpa using h00_tend

/-- Working-rank underestimation collapses regimes: the two-factor model satisfies all pervasive
factor assumptions with pervasive rank `q = 2`, yet when the working rank is underestimated at
`1 < 2`, every leading-`1` PCA score series collapses both regimes onto `4 • 1`, annihilates
`betweenSeparation`, eliminates every dominant breakpoint, violates the signal-separation
conditions for all `ε > 0`, and flattens the limiting QML objective across `(0, 1)`. -/
theorem rank_underestimation_collapses_regimes {θ : ℝ} (hθ : θ ∈ Set.Ioo 0 1) :
    let x := factorObs θ twoFactorLoading twoFactorLoading twoFactorFLe twoFactorFGt (fun _ _ _ ↦ 0)
    HasPervasiveLoadings twoFactorDim twoFactorLoading twoFactorLoading twoFactorSigmaLambda 2 ∧
    HasFactorSLLN θ twoFactorFLe twoFactorFGt twoFactorSigmaFLe twoFactorSigmaFGt ∧
    HasFactorRegimeSep twoFactorDim twoFactorLoading twoFactorLoading
      twoFactorSigmaFLe twoFactorSigmaFGt ∧
    HasNegligibleFactorError twoFactorDim (fun _ _ _ ↦ 0) ∧
    (∃ Uhat : ∀ n, Matrix (Fin (twoFactorDim n)) (Fin 1) ℝ,
      ∀ n, IsLeadingEigenBasis (TauCeti.sampleSecondMoment (x n)) (Uhat n)) ∧
    ∀ Uhat : ∀ n, Matrix (Fin (twoFactorDim n)) (Fin 1) ℝ,
      (∀ᶠ n in Filter.atTop, IsLeadingEigenBasis (TauCeti.sampleSecondMoment (x n)) (Uhat n)) →
      let y₁ := rescaledPcaSignal Uhat x
      (∀ a b : ℝ, 0 ≤ a → a < b → b ≤ 1 →
        Filter.Tendsto (fun n ↦ empSecondMoment y₁ n a b) Filter.atTop
          (nhds ((4 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ)))) ∧
      withinSeparation y₁ θ = 0 ∧ betweenSeparation y₁ θ = 0 ∧
      (∀ ξ ∈ Set.Ioo 0 1, ¬ IsDominantBreakpoint y₁ ξ) ∧
      (∀ ε : ℝ, 0 < ε → ¬ HasWeakSignalSep y₁ θ ε ∧ ¬ HasAposterioriSignalSep y₁ θ ε) ∧
      (∀ ε : ℝ, 0 < ε → ∀ ν ∈ Set.Ioo 0 1,
        Filter.Tendsto (fun n ↦ qmlObj y₁ ε n ν) Filter.atTop (nhds (Real.log (4 + ε)))) := by
  open scoped Matrix.Norms.Frobenius in
  intro x
  have hexU : ∃ Uhat : ∀ n, Matrix (Fin (twoFactorDim n)) (Fin 1) ℝ,
      ∀ n, IsLeadingEigenBasis (TauCeti.sampleSecondMoment (x n)) (Uhat n) :=
    ⟨fun n ↦ (exists_isLeadingEigenBasis (TauCeti.isHermitian_sampleSecondMoment (x n))
      (by rw [twoFactorDim_apply]; omega)).choose,
     fun n ↦ (exists_isLeadingEigenBasis (TauCeti.isHermitian_sampleSecondMoment (x n))
      (by rw [twoFactorDim_apply]; omega)).choose_spec⟩
  refine ⟨hasPervasiveLoadings_twoFactor, hasFactorSLLN_twoFactor hθ,
    hasFactorRegimeSep_twoFactor, hasNegligibleFactorError_zero twoFactorDim, hexU,
    fun Uhat hUhat ↦ ?_⟩
  intro y₁
  have hlim_all : ∀ a b : ℝ, 0 ≤ a → a < b → b ≤ 1 → Filter.Tendsto
      (fun n ↦ empSecondMoment y₁ n a b) Filter.atTop
      (nhds ((4 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ))) :=
    fun a b ha hab hb ↦ tendsto_empSecondMoment_underestimated_twoFactor hθ Uhat hUhat ha hab hb
  have hfrob_diff_zero : ∀ {a₁ b₁ a₂ b₂ : ℝ},
      0 ≤ a₁ → a₁ < b₁ → b₁ ≤ 1 → 0 ≤ a₂ → a₂ < b₂ → b₂ ≤ 1 →
      Filter.Tendsto (fun n ↦ ‖empSecondMoment y₁ n a₁ b₁ - empSecondMoment y₁ n a₂ b₂‖)
        Filter.atTop (nhds 0) :=
    fun {a₁ b₁ a₂ b₂} ha1 hab1 hb1 ha2 hab2 hb2 ↦ by
      have hsub := (hlim_all a₁ b₁ ha1 hab1 hb1).sub (hlim_all a₂ b₂ ha2 hab2 hb2)
      rw [sub_self] at hsub
      have h00 : Filter.Tendsto
          (fun n ↦ |(empSecondMoment y₁ n a₁ b₁ - empSecondMoment y₁ n a₂ b₂) 0 0|)
          Filter.atTop (nhds 0) := by
        simpa only [Matrix.zero_apply, abs_zero] using
          ((tendsto_pi_nhds.mp ((tendsto_pi_nhds.mp hsub) 0)) 0).abs
      exact h00.congr fun n ↦ by
        rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow, Fin.sum_univ_one, Fin.sum_univ_one,
          Real.rpow_two, Real.norm_eq_abs, sq_abs, Real.sqrt_sq_eq_abs]
  have hsep_zero : ∀ ξ ∈ Set.Ioo 0 1,
      withinSeparation y₁ ξ = 0 ∧ betweenSeparation y₁ ξ = 0 := fun ξ hξ ↦ by
    refine ⟨le_antisymm (withinSeparation_le y₁ fun a₁ b₁ a₂ b₂ hsr ↦ ?_)
      (withinSeparation_nonneg y₁ hξ),
      le_antisymm ((betweenSeparation_le y₁ (crossRegimePairs_endpoints hξ)).trans ?_)
        (betweenSeparation_nonneg y₁ ξ)⟩
    · rcases sameRegimePairs_iff.mp hsr with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · obtain ⟨ha1, hab1, hb1⟩ := (inLeftRegime_def ξ a₁ b₁).mp h1
        obtain ⟨ha2, hab2, hb2⟩ := (inLeftRegime_def ξ a₂ b₂).mp h2
        rw [(EReal.tendsto_coe.mpr (hfrob_diff_zero ha1 hab1 (hb1.trans hξ.2.le)
          ha2 hab2 (hb2.trans hξ.2.le))).limsup_eq]; rfl
      · obtain ⟨ha1, hab1, hb1⟩ := (inRightRegime_def ξ a₁ b₁).mp h1
        obtain ⟨ha2, hab2, hb2⟩ := (inRightRegime_def ξ a₂ b₂).mp h2
        rw [(EReal.tendsto_coe.mpr (hfrob_diff_zero (hξ.1.le.trans ha1) hab1 hb1
          (hξ.1.le.trans ha2) hab2 hb2)).limsup_eq]; rfl
    · rw [(EReal.tendsto_coe.mpr (hfrob_diff_zero le_rfl hξ.1 hξ.2.le
        hξ.1.le hξ.2 le_rfl)).liminf_eq]; rfl
  refine ⟨hlim_all, (hsep_zero θ hθ).1, (hsep_zero θ hθ).2, fun ξ hξ hd ↦ ?_,
    fun ε _ ↦ ⟨fun hw ↦ ?_, fun ha4 ↦ ?_⟩, fun ε hε ν hν ↦ ?_⟩
  · rw [isDominantBreakpoint_iff, (hsep_zero ξ hξ).1, (hsep_zero ξ hξ).2] at hd
    exact lt_irrefl (0 : EReal) hd
  · rw [hasWeakSignalSep_def, (hsep_zero θ hθ).1, (hsep_zero θ hθ).2, mul_zero, mul_zero] at hw
    exact lt_irrefl (0 : EReal) hw
  · rw [hasAposterioriSignalSep_def, (hsep_zero θ hθ).1, (hsep_zero θ hθ).2, mul_zero,
      mul_zero] at ha4
    exact lt_irrefl (0 : EReal) ha4
  · have hlog_tend : ∀ {a b : ℝ}, 0 ≤ a → a < b → b ≤ 1 →
        Filter.Tendsto (fun n ↦
          Real.log (empSecondMoment y₁ n a b + ε • (1 : Matrix (Fin 1) (Fin 1) ℝ)).det)
          Filter.atTop (nhds (Real.log (4 + ε))) := fun {a b} ha hab hb ↦ by
      have h00 := (tendsto_pi_nhds.mp ((tendsto_pi_nhds.mp (hlim_all a b ha hab hb)) 0)) 0
      simp only [Matrix.smul_apply, Matrix.one_apply, ↓reduceIte, smul_eq_mul, mul_one] at h00
      have hdet : ∀ n, (empSecondMoment y₁ n a b + ε • (1 : Matrix (Fin 1) (Fin 1) ℝ)).det =
          empSecondMoment y₁ n a b 0 0 + ε := fun _ ↦ by rw [Matrix.det_fin_one]; simp
      simp_rw [hdet]
      exact (Real.continuousAt_log (by linarith : (4 + ε : ℝ) ≠ 0)).tendsto.comp
        (h00.add_const ε)
    have hJ := ((hlog_tend le_rfl hν.1 hν.2.le).const_mul ν).add
      ((hlog_tend hν.1.le hν.2 le_rfl).const_mul (1 - ν))
    rw [show ν * Real.log (4 + ε) + (1 - ν) * Real.log (4 + ε) = Real.log (4 + ε) by ring] at hJ
    exact hJ.congr fun n ↦ (qmlObj_def y₁ ε n ν).symm

/-! ### 4. HDHSS Factor-Correlated Error Non-Vacuity Witness -/

/-- Non-i.i.d., time-varying idiosyncratic error supported on coordinate `0` and equal to the
alternating latent factor `(-1)^t`. -/
def correlatedFactorError (n : ℕ) (t : Fin n) (i : Fin (twoFactorDim n)) : ℝ :=
  if (i : ℕ) = 0 then (-1 : ℝ) ^ (t : ℕ) else 0
theorem correlatedFactorError_def (n : ℕ) (t : Fin n) (i : Fin (twoFactorDim n)) :
    correlatedFactorError n t i = if (i : ℕ) = 0 then (-1 : ℝ) ^ (t : ℕ) else 0 := by rfl
@[simp, grind =] theorem correlatedFactorError_apply (n : ℕ) (t : Fin n)
    (i : Fin (twoFactorDim n)) :
    correlatedFactorError n t i = if (i : ℕ) = 0 then (-1 : ℝ) ^ (t : ℕ) else 0 := by rfl

/-- Despite being strictly correlated with the latent factor process, `correlatedFactorError` has
bounded `O(1)` operator energy and therefore satisfies negligible error on the pervasive scale. -/
theorem hasNegligibleFactorError_correlatedFactorError :
    HasNegligibleFactorError twoFactorDim correlatedFactorError := by
  open scoped Matrix.Norms.Frobenius in
  rw [hasNegligibleFactorError_def]; intro a b _ _ _
  refine squeeze_zero' (Filter.Eventually.of_forall fun _ ↦
    mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) (Matrix.spectralNorm_nonneg _))
    ?_ tendsto_one_div_atTop_nhds_zero_nat
  filter_upwards [Filter.eventually_ge_atTop 1] with n hn1
  set E := factorBlockMoment correlatedFactorError n a b; have hi0 : 0 < twoFactorDim n := by simp
  have hE_entry : ∀ i j : Fin (twoFactorDim n), E i j = ((macroBlock n a b).card : ℝ)⁻¹ *
      ∑ t ∈ macroBlock n a b, correlatedFactorError n t i * correlatedFactorError n t j :=
    fun i j ↦ by
      rw [show E = factorBlockMoment correlatedFactorError n a b from rfl, factorBlockMoment_def,
        sampleSecondMoment_finset_eq, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul]; rfl
  have hE_zero : ∀ i j : Fin (twoFactorDim n), ¬ ((i : ℕ) = 0 ∧ (j : ℕ) = 0) → E i j = 0 :=
    fun i j hij ↦ by
      rw [hE_entry i j]; rw [not_and_or] at hij
      refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun t _ ↦ ?_)
      rcases hij with hi | hj
      · simp [correlatedFactorError_apply, hi]
      · simp [correlatedFactorError_apply, hj]
  have hE00_abs : |E ⟨0, hi0⟩ ⟨0, hi0⟩| ≤ 1 := by
    rw [hE_entry]
    have hsq : ∀ t : Fin n,
        correlatedFactorError n t ⟨0, hi0⟩ * correlatedFactorError n t ⟨0, hi0⟩ = 1 := fun t ↦ by
      simp only [correlatedFactorError_apply, ↓reduceIte]; exact neg_one_pow_mul_self (t : ℕ)
    simp_rw [hsq]; simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
    rcases Nat.eq_zero_or_pos (macroBlock n a b).card with hc0 | hc_pos
    · simp [hc0]
    · rw [inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hc_pos.ne'), abs_one]
  have hfrob_le : ‖E‖ ≤ 1 := by
    rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow]; refine (Real.sqrt_le_one).mpr ?_
    have hsum_i : (∑ i : Fin (twoFactorDim n), ∑ j : Fin (twoFactorDim n), ‖E i j‖ ^ (2 : ℝ)) =
        ‖E ⟨0, hi0⟩ ⟨0, hi0⟩‖ ^ (2 : ℝ) := by
      rw [Finset.sum_eq_single ⟨0, hi0⟩]
      · rw [Finset.sum_eq_single ⟨0, hi0⟩]
        · intro j _ hj; simp [hE_zero _ _ fun h ↦ hj (Fin.ext h.2)]
        · simp
      · intro i _ hi
        exact Finset.sum_eq_zero fun j _ ↦ by simp [hE_zero _ _ fun h ↦ hi (Fin.ext h.1)]
      · simp
    rw [hsum_i, Real.rpow_two, Real.norm_eq_abs]
    nlinarith [hE00_abs, abs_nonneg (E ⟨0, hi0⟩ ⟨0, hi0⟩)]
  have hop_le : Matrix.spectralNorm E ≤ 1 :=
    (Matrix.spectralNorm_le_frobenius_norm E).trans hfrob_le
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
  have hp_ge : (n : ℝ) ≤ twoFactorDim n := by
    exact_mod_cast (by rw [twoFactorDim_apply]; omega : n ≤ twoFactorDim n)
  calc (twoFactorDim n : ℝ)⁻¹ * Matrix.spectralNorm E
      ≤ (twoFactorDim n : ℝ)⁻¹ * 1 :=
        mul_le_mul_of_nonneg_left hop_le (inv_nonneg.mpr (Nat.cast_nonneg _))
    _ ≤ (n : ℝ)⁻¹ := by rw [mul_one]; exact inv_anti₀ hn_pos hp_ge
    _ = 1 / (n : ℝ) := (one_div _).symm

/-- For every sample size `1 ≤ n`, the full-sample empirical cross-moment between the pervasive
signal and `correlatedFactorError` is strictly non-zero. -/
theorem factorCrossMoment_correlatedFactorError_ne_zero (θ : ℝ) {n : ℕ} (hn : 1 ≤ n) :
    factorCrossMoment
      (factorSignal θ twoFactorLoading twoFactorLoading twoFactorFLe twoFactorFGt)
      correlatedFactorError n 0 1 ≠ 0 := by
  set s := factorSignal θ twoFactorLoading twoFactorLoading twoFactorFLe twoFactorFGt
  set C := factorCrossMoment s correlatedFactorError n 0 1
  let i₀ : Fin (twoFactorDim n) := ⟨0, by simp⟩
  let i₁ : Fin (twoFactorDim n) := ⟨n + 2, by rw [twoFactorDim_apply]; omega⟩
  have hsqrt2 : (1 : ℝ) ≤ Real.sqrt 2 := (Real.le_sqrt zero_le_one zero_le_two).mpr (by norm_num)
  let M : Fin n → Matrix (Fin (twoFactorDim n)) (Fin (twoFactorDim n)) ℝ := fun t ↦
    Matrix.vecMulVec (s n t) (correlatedFactorError n t) +
      Matrix.vecMulVec (correlatedFactorError n t) (s n t)
  have hterm_ge : ∀ t : Fin n, 4 ≤ M t i₀ i₀ - 2 * M t i₁ i₀ := fun t ↦ by
    have hpow_sq := neg_one_pow_mul_self (t : ℕ)
    have hi1_ne : (i₁ : ℕ) ≠ 0 := by simp [i₁]
    have hi0_lt : (i₀ : ℕ) < n + 2 := by simp [i₀]
    have hi1_nlt : ¬ (i₁ : ℕ) < n + 2 := by simp [i₁]
    simp only [M, Matrix.add_apply, Matrix.vecMulVec_apply, correlatedFactorError_apply, i₀,
      ↓reduceIte, hi1_ne, zero_mul, add_zero]
    change 4 ≤ s n t i₀ * (-1 : ℝ) ^ (t : ℕ) + (-1 : ℝ) ^ (t : ℕ) * s n t i₀ -
      2 * (s n t i₁ * (-1 : ℝ) ^ (t : ℕ))
    by_cases ht : (t : ℕ) < Nat.floor (θ * (n : ℝ))
    · have hs0 : s n t i₀ = 2 + (-1 : ℝ) ^ (t : ℕ) := by
        simp [s, factorSignal_of_lt _ _ _ _ ht, Matrix.mulVec, dotProduct, Fin.sum_univ_two, hi0_lt]
      have hs1 : s n t i₁ = 2 - (-1 : ℝ) ^ (t : ℕ) := by
        simp [s, factorSignal_of_lt _ _ _ _ ht, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
          hi1_nlt]; ring
      rw [hs0, hs1]; nlinarith [hpow_sq]
    · have ht' : Nat.floor (θ * (n : ℝ)) ≤ (t : ℕ) := not_lt.mp ht
      have hs0 : s n t i₀ = 2 + Real.sqrt 2 * (-1 : ℝ) ^ (t : ℕ) := by
        simp [s, factorSignal_of_ge _ _ _ _ ht', Matrix.mulVec, dotProduct, Fin.sum_univ_two,
          hi0_lt]
      have hs1 : s n t i₁ = 2 - Real.sqrt 2 * (-1 : ℝ) ^ (t : ℕ) := by
        simp [s, factorSignal_of_ge _ _ _ _ ht', Matrix.mulVec, dotProduct, Fin.sum_univ_two,
          hi1_nlt]; ring
      rw [hs0, hs1]
      have hid : (2 + Real.sqrt 2 * (-1 : ℝ) ^ (t : ℕ)) * (-1 : ℝ) ^ (t : ℕ) +
          (-1 : ℝ) ^ (t : ℕ) * (2 + Real.sqrt 2 * (-1 : ℝ) ^ (t : ℕ)) -
          2 * ((2 - Real.sqrt 2 * (-1 : ℝ) ^ (t : ℕ)) * (-1 : ℝ) ^ (t : ℕ)) =
          4 * Real.sqrt 2 * ((-1 : ℝ) ^ (t : ℕ) * (-1 : ℝ) ^ (t : ℕ)) := by ring
      rw [hid, hpow_sq, mul_one]; linarith
  have hpos : 0 < C i₀ i₀ - 2 * C i₁ i₀ := by
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hC_mat : C = (n : ℝ)⁻¹ • ∑ t : Fin n, M t := by
      rw [show C = factorCrossMoment s correlatedFactorError n 0 1 from rfl, factorCrossMoment_def,
        TauCeti.finiteMean_eq_inv_smul_sum, Fintype.card_coe, macroBlock_0_1, Finset.card_univ,
        Fintype.card_fin]
      exact congrArg ((n : ℝ)⁻¹ • ·) (Finset.sum_coe_sort Finset.univ M)
    have hdiff : C i₀ i₀ - 2 * C i₁ i₀ =
        (n : ℝ)⁻¹ * ∑ t : Fin n, (M t i₀ i₀ - 2 * M t i₁ i₀) := by
      rw [hC_mat, Matrix.smul_apply, Matrix.smul_apply, Matrix.sum_apply, Matrix.sum_apply,
        smul_eq_mul, smul_eq_mul, ← mul_assoc, mul_comm 2 (n : ℝ)⁻¹, mul_assoc,
        ← mul_sub, Finset.mul_sum, ← Finset.sum_sub_distrib]
    rw [hdiff]
    have hsum_ge : 4 * (n : ℝ) ≤ ∑ t : Fin n, (M t i₀ i₀ - 2 * M t i₁ i₀) :=
      (by simp [mul_comm] : 4 * (n : ℝ) = ∑ _t : Fin n, (4 : ℝ)).trans_le
        (Finset.sum_le_sum fun t _ ↦ hterm_ge t)
    calc (0 : ℝ) < 4 := by norm_num
      _ = (n : ℝ)⁻¹ * (4 * (n : ℝ)) := by field_simp [hn_pos.ne']
      _ ≤ _ := mul_le_mul_of_nonneg_left hsum_ge (inv_nonneg.mpr hn_pos.le)
  intro hC0; rw [hC0] at hpos; simp at hpos

/-- Joint high-dimensional, high-sample-size non-vacuity and consistency witness: the two-factor
model with `correlatedFactorError` satisfies all pervasive factor assumptions with non-zero
signal-error cross-moments, admits empirical leading-`2` PCA eigenbases for every `n`, and yields
consistent untrimmed regularized QML breakpoint estimators for every `ε > 0`. -/
theorem hdhss_correlated_factor_consistency_witness {θ : ℝ} (hθ : θ ∈ Set.Ioo 0 1) :
    let s := factorSignal θ twoFactorLoading twoFactorLoading twoFactorFLe twoFactorFGt
    let x := factorObs θ twoFactorLoading twoFactorLoading twoFactorFLe twoFactorFGt
      correlatedFactorError
    HasPervasiveLoadings twoFactorDim twoFactorLoading twoFactorLoading twoFactorSigmaLambda 2 ∧
    HasFactorSLLN θ twoFactorFLe twoFactorFGt twoFactorSigmaFLe twoFactorSigmaFGt ∧
    HasFactorRegimeSep twoFactorDim twoFactorLoading twoFactorLoading
      twoFactorSigmaFLe twoFactorSigmaFGt ∧
    HasNegligibleFactorError twoFactorDim correlatedFactorError ∧
    (∀ n : ℕ, 1 ≤ n → factorCrossMoment s correlatedFactorError n 0 1 ≠ 0) ∧
    ∃ Uhat : ∀ n, Matrix (Fin (twoFactorDim n)) (Fin 2) ℝ,
      (∀ n, IsLeadingEigenBasis (TauCeti.sampleSecondMoment (x n)) (Uhat n)) ∧
      let y₂ := rescaledPcaSignal Uhat x
      HasBoundedSecondMoment y₂ θ ∧ withinSeparation y₂ θ = 0 ∧ betweenSeparation y₂ θ = 1 ∧
      (∀ ε : ℝ, 0 < ε → HasAposterioriSignalSep y₂ θ ε) ∧
      (∀ ε : ℝ, 0 < ε → ∀ θ_hat : ℕ → ℝ,
        (∀ᶠ n in Filter.atTop,
          θ_hat n ∈ fullGrid n ∧ IsMinOn (qmlObj y₂ ε n) (fullGrid n) (θ_hat n)) →
        Filter.Tendsto θ_hat Filter.atTop (nhds θ)) ∧
      (∀ ε : ℝ, 0 < ε → ∃ θ_hat : ℕ → ℝ,
        (∀ n : ℕ, 2 ≤ n →
          θ_hat n ∈ fullGrid n ∧ IsMinOn (qmlObj y₂ ε n) (fullGrid n) (θ_hat n)) ∧
        Filter.Tendsto θ_hat Filter.atTop (nhds θ)) := by
  classical
  intro s x
  have hF1 := hasPervasiveLoadings_twoFactor; have hF2 := hasFactorSLLN_twoFactor hθ
  have hF3 := hasFactorRegimeSep_twoFactor
  have hF4 := hasNegligibleFactorError_correlatedFactorError
  let Uhat : ∀ n, Matrix (Fin (twoFactorDim n)) (Fin 2) ℝ := fun n ↦
    (exists_isLeadingEigenBasis (TauCeti.isHermitian_sampleSecondMoment (x n))
      (by rw [twoFactorDim_apply]; omega)).choose
  have hUhat_all : ∀ n, IsLeadingEigenBasis (TauCeti.sampleSecondMoment (x n)) (Uhat n) := fun n ↦
    (exists_isLeadingEigenBasis (TauCeti.isHermitian_sampleSecondMoment (x n))
      (by rw [twoFactorDim_apply]; omega)).choose_spec
  have hUhat_ev : ∀ᶠ n in Filter.atTop,
      IsLeadingEigenBasis (TauCeti.sampleSecondMoment (x n)) (Uhat n) :=
    Filter.Eventually.of_forall hUhat_all
  obtain ⟨hA1, hW, hB, hA4⟩ := prop_projected_slln_factor' hθ hF1 hF2 hF3 hF4 Uhat hUhat_ev
  have hB1 : betweenSeparation (rescaledPcaSignal Uhat x) θ = 1 := by
    rw [hB]; simp_rw [← EReal.coe_mul, inv_mul_frobenius_regimeSignalMoment_sub_twoFactor,
      EReal.coe_one, Filter.liminf_const]
  refine ⟨hF1, hF2, hF3, hF4, fun _ hn ↦ factorCrossMoment_correlatedFactorError_ne_zero θ hn,
    Uhat, hUhat_all, hA1, hW, hB1, hA4,
    fun ε hε _ hmin ↦ thm_qml_consistency_factor hθ hF1 hF2 hF3 hF4 Uhat hUhat_ev hε hmin,
    fun ε hε ↦ ?_⟩
  set y₂ := rescaledPcaSignal Uhat x
  let θ_hat : ℕ → ℝ := fun n ↦
    if hn : 2 ≤ n then (exists_isMinOn_qmlObj_fullGrid y₂ ε hn).choose else θ
  have hmin : ∀ n : ℕ, 2 ≤ n →
      θ_hat n ∈ fullGrid n ∧ IsMinOn (qmlObj y₂ ε n) (fullGrid n) (θ_hat n) := fun n hn ↦ by
    simp only [θ_hat, hn, ↓reduceDIte]; exact (exists_isMinOn_qmlObj_fullGrid y₂ ε hn).choose_spec
  exact ⟨θ_hat, hmin, thm_qml_consistency_factor hθ hF1 hF2 hF3 hF4 Uhat hUhat_ev hε
    ((Filter.eventually_ge_atTop 2).mono hmin)⟩

end Papers.arxiv_2609_12271
