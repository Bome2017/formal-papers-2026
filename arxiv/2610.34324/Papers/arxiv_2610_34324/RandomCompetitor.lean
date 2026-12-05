module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Avinash Bhardwaj, Vishnu Narayanan,
   "Optimal solution ranks in the Max-Cut semidefinite relaxation", arXiv:2610.34324,
   https://arxiv.org/abs/2610.34324. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.RandomMatrixUniversality.WignerEnsemble
public import Papers.arxiv_2610_34324.RandomDefs

import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Deterministic Normalized Spectral Competitor and Objective Lower Bound

Deterministic matrix-analytic construction and objective/penalty lower bound for the normalized
spectral competitor `X = D⁻¹/² (zI - W)⁻⁴ D⁻¹/²` (`z = 2 + d`) used in the random graph Max-Cut
rank lower bound:

1. **Normalized spectral competitor**: `MaxCut.normalizedSpectralCompetitor W d`, its definitional
   expansion and entrywise formula, and elliptope feasibility `X ∈ Matrix.elliptope n` whenever all
   eigenvalues of `W` satisfy `|λ_k(W)| ≤ 2 + d / 4` (`0 < d`).
2. **Trace and objective lower bound**: the eigenbasis trace estimate
   `|(A P B).trace| ≤ tr(P) ‖A‖ ‖B‖` for positive semidefinite `P`, and the normalized
   objective/penalty lower bound
   `n⁻¹ ⟨W, X⟩ - (1ᵀ X 1) / (n √n) ≥ 2 - C_det * (d + u + δ_3 / a_4 + d^(-3/2) / √n)`,
   together with its specialization to `MaxCut.normalizedCutObj` on `MaxCut.wignerSignMatrix`.

## Main declarations

* `MaxCut.normalizedSpectralCompetitor`, `MaxCut.normalizedSpectralCompetitor_def`,
  `MaxCut.normalizedSpectralCompetitor_apply`,
  `MaxCut.normalizedSpectralCompetitor_mem_elliptope`.
* `MaxCut.normalizedSpectralCompetitor_obj_lower_bound`,
  `MaxCut.normalizedCutObj_normalizedSpectralCompetitor_lower_bound`.

## Source correspondence

Corresponds to `kneser.tex`, Section `\label{sec:open}`,
Step 3 (lines 493–498 and 524–547).

## Formalization Notes

None.
-/

@[expose] public section

namespace MaxCut

noncomputable section

open Matrix
open scoped ComplexOrder InnerProductSpace Matrix.Norms.L2Operator

/-- Normalized spectral competitor `X = D⁻¹/² P D⁻¹/²`, where `P = ((2 + d) • 1 - W)⁻¹ ^ 4` and
`D = Diag(P_{11}, ..., P_{nn})`. -/
def normalizedSpectralCompetitor {n : ℕ} (W : Matrix (Fin n) (Fin n) ℝ) (d : ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  let P : Matrix (Fin n) (Fin n) ℝ := ((2 + d : ℝ) • 1 - W)⁻¹ ^ 4
  let D : Matrix (Fin n) (Fin n) ℝ := Matrix.diagonal fun i ↦ (Real.sqrt (P i i))⁻¹
  D * P * D

/-- Definitional equation for `MaxCut.normalizedSpectralCompetitor`. -/
theorem normalizedSpectralCompetitor_def {n : ℕ} (W : Matrix (Fin n) (Fin n) ℝ) (d : ℝ) :
    normalizedSpectralCompetitor W d =
      let P : Matrix (Fin n) (Fin n) ℝ := ((2 + d : ℝ) • 1 - W)⁻¹ ^ 4
      let D : Matrix (Fin n) (Fin n) ℝ := Matrix.diagonal fun i ↦ (Real.sqrt (P i i))⁻¹
      D * P * D :=
  rfl

/-- Entrywise expansion of `MaxCut.normalizedSpectralCompetitor`. -/
@[simp, grind =]
theorem normalizedSpectralCompetitor_apply {n : ℕ} (W : Matrix (Fin n) (Fin n) ℝ) (d : ℝ)
    (i j : Fin n) :
    normalizedSpectralCompetitor W d i j =
      (Real.sqrt ((((2 + d : ℝ) • 1 - W)⁻¹ ^ 4) i i))⁻¹ *
        (((2 + d : ℝ) • 1 - W)⁻¹ ^ 4) i j *
        (Real.sqrt ((((2 + d : ℝ) • 1 - W)⁻¹ ^ 4) j j))⁻¹ := by
  simp [normalizedSpectralCompetitor_def, Matrix.diagonal_mul, Matrix.mul_diagonal]

private lemma eigenvalues_abs_le_of_eigenvalues₀ {n : ℕ} {W : Matrix (Fin n) (Fin n) ℝ}
    (hW : W.IsHermitian) {M : ℝ} (hspec : ∀ k, |hW.eigenvalues₀ k| ≤ M) (k : Fin n) :
    |hW.eigenvalues k| ≤ M := by
  rw [Matrix.IsHermitian.eigenvalues]
  exact hspec _

private lemma real_smul_one_sub_posDef {n : ℕ} {W : Matrix (Fin n) (Fin n) ℝ} (hW : W.IsHermitian)
    {d : ℝ} (hd : 0 < d) (hspec : ∀ k, |hW.eigenvalues₀ k| ≤ 2 + d / 4) :
    ((2 + d : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ) - W).PosDef := by
  have hdiag : (2 + d : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ) - W =
      Unitary.conjStarAlgAut ℝ _ hW.eigenvectorUnitary
        (Matrix.diagonal fun k ↦ (2 + d : ℝ) - hW.eigenvalues k) := by
    have hd_eq : (Matrix.diagonal fun k ↦ (2 + d : ℝ) - hW.eigenvalues k) =
        (2 + d : ℝ) • 1 - Matrix.diagonal (RCLike.ofReal ∘ hW.eigenvalues) := by
      simp [← Matrix.diagonal_one, ← Matrix.diagonal_sub, ← Matrix.diagonal_smul, Pi.smul_def]
    rw [hd_eq, map_sub, map_smul, map_one, ← hW.spectral_theorem]
  rw [hdiag, Unitary.conjStarAlgAut_apply,
    Matrix.IsUnit.posDef_star_right_conjugate_iff Unitary.isUnit_coe,
    Matrix.posDef_diagonal_iff]
  intro k
  have hk := eigenvalues_abs_le_of_eigenvalues₀ hW hspec k
  linarith [(abs_le.mp hk).2]

private lemma inv_smul_one_sub_pow_eq_conjStarAlgAut_diagonal {n : ℕ}
    {W : Matrix (Fin n) (Fin n) ℝ} (hW : W.IsHermitian) {d : ℝ} (hd : 0 < d)
    (hspec : ∀ k, |hW.eigenvalues₀ k| ≤ 2 + d / 4) (m : ℕ) :
    ((2 + d : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ) - W)⁻¹ ^ m =
      Unitary.conjStarAlgAut ℝ _ hW.eigenvectorUnitary
        (Matrix.diagonal fun k ↦ ((2 + d : ℝ) - hW.eigenvalues k) ^ (-(m : ℤ))) := by
  have hdiag : (2 + d : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ) - W =
      Unitary.conjStarAlgAut ℝ _ hW.eigenvectorUnitary
        (Matrix.diagonal fun k ↦ (2 + d : ℝ) - hW.eigenvalues k) := by
    have hd_eq : (Matrix.diagonal fun k ↦ (2 + d : ℝ) - hW.eigenvalues k) =
        (2 + d : ℝ) • 1 - Matrix.diagonal (RCLike.ofReal ∘ hW.eigenvalues) := by
      simp [← Matrix.diagonal_one, ← Matrix.diagonal_sub, ← Matrix.diagonal_smul, Pi.smul_def]
    rw [hd_eq, map_sub, map_smul, map_one, ← hW.spectral_theorem]
  have hinv : ((2 + d : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ) - W)⁻¹ =
      Unitary.conjStarAlgAut ℝ _ hW.eigenvectorUnitary
        (Matrix.diagonal fun k ↦ ((2 + d : ℝ) - hW.eigenvalues k)⁻¹) := by
    refine Matrix.inv_eq_right_inv ?_
    rw [hdiag, ← map_mul, Matrix.diagonal_mul_diagonal]
    have hmul : (Matrix.diagonal fun k ↦
        ((2 + d : ℝ) - hW.eigenvalues k) * ((2 + d : ℝ) - hW.eigenvalues k)⁻¹) = 1 := by
      rw [← Matrix.diagonal_one]
      congr 1
      ext k
      have hk := eigenvalues_abs_le_of_eigenvalues₀ hW hspec k
      have hpos : 0 < (2 + d : ℝ) - hW.eigenvalues k := by linarith [(abs_le.mp hk).2]
      exact mul_inv_cancel₀ hpos.ne'
    rw [hmul, map_one]
  rw [hinv, ← map_pow, Matrix.diagonal_pow]
  congr 2
  ext k
  simp [_root_.zpow_neg, zpow_natCast]

private lemma inv_smul_one_sub_pow_posDef {n : ℕ} {W : Matrix (Fin n) (Fin n) ℝ}
    (hW : W.IsHermitian) {d : ℝ} (hd : 0 < d) (hspec : ∀ k, |hW.eigenvalues₀ k| ≤ 2 + d / 4)
    (m : ℕ) :
    (((2 + d : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ) - W)⁻¹ ^ m).PosDef := by
  rw [inv_smul_one_sub_pow_eq_conjStarAlgAut_diagonal hW hd hspec m, Unitary.conjStarAlgAut_apply,
    Matrix.IsUnit.posDef_star_right_conjugate_iff Unitary.isUnit_coe, Matrix.posDef_diagonal_iff]
  intro k
  have hk := eigenvalues_abs_le_of_eigenvalues₀ hW hspec k
  exact zpow_pos (by linarith [(abs_le.mp hk).2]) _

private lemma pos_diag_of_posDef {n : ℕ} {P : Matrix (Fin n) (Fin n) ℝ} (hP : P.PosDef)
    (i : Fin n) : 0 < P i i := by
  have hne : (Pi.single i (1 : ℝ) : Fin n → ℝ) ≠ 0 := by
    intro h0
    simpa using congr_fun h0 i
  have h := hP.dotProduct_mulVec_pos hne
  simpa [dotProduct, Matrix.mulVec, Pi.single_apply] using h

/-- Feasibility of `MaxCut.normalizedSpectralCompetitor W d` in `Matrix.elliptope n` whenever all
eigenvalues of `W` lie in `[-(2 + d / 4), 2 + d / 4]` (`0 < d`). -/
theorem normalizedSpectralCompetitor_mem_elliptope {n : ℕ} {W : Matrix (Fin n) (Fin n) ℝ}
    (hW : W.IsHermitian) {d : ℝ} (hd : 0 < d) (hspec : ∀ k, |hW.eigenvalues₀ k| ≤ 2 + d / 4) :
    normalizedSpectralCompetitor W d ∈ Matrix.elliptope n := by
  rw [Matrix.mem_elliptope_iff]
  let P : Matrix (Fin n) (Fin n) ℝ := ((2 + d : ℝ) • 1 - W)⁻¹ ^ 4
  let D : Matrix (Fin n) (Fin n) ℝ := Matrix.diagonal fun i ↦ (Real.sqrt (P i i))⁻¹
  have hP : P.PosDef := inv_smul_one_sub_pow_posDef hW hd hspec 4
  have hPdiag : ∀ i : Fin n, 0 < P i i := fun i ↦ pos_diag_of_posDef hP i
  constructor
  · have hD : Dᴴ = D := by
      ext a b
      simp only [D, Matrix.conjTranspose_apply, Matrix.diagonal_apply, star_trivial]
      by_cases h : b = a
      · subst h; simp
      · simp [h, Ne.symm h]
    have hX : normalizedSpectralCompetitor W d = Dᴴ * P * D := by
      rw [hD, normalizedSpectralCompetitor_def]
    rw [hX]
    exact hP.posSemidef.conjTranspose_mul_mul_same D
  · rw [Matrix.isStandardized_iff]
    intro i
    rw [normalizedSpectralCompetitor_apply]
    calc (Real.sqrt (P i i))⁻¹ * P i i * (Real.sqrt (P i i))⁻¹
        = P i i / (Real.sqrt (P i i) * Real.sqrt (P i i)) := by ring
      _ = P i i / P i i := by rw [Real.mul_self_sqrt (hPdiag i).le]
      _ = 1 := div_self (hPdiag i).ne'

private lemma abs_trace_posSemidef_mul_le {n : ℕ} {P M : Matrix (Fin n) (Fin n) ℝ}
    (hP : P.PosSemidef) : |(P * M).trace| ≤ P.trace * ‖M‖ := by
  let U := hP.isHermitian.eigenvectorUnitary
  let lam := hP.isHermitian.eigenvalues
  have hP_eq : P =
      (U : Matrix (Fin n) (Fin n) ℝ) * Matrix.diagonal lam *
        star (U : Matrix (Fin n) (Fin n) ℝ) := by
    simpa [Unitary.conjStarAlgAut_apply] using hP.isHermitian.spectral_theorem
  have htr : (P * M).trace =
      (Matrix.diagonal lam * (star (U : Matrix (Fin n) (Fin n) ℝ) * M * U)).trace := by
    conv_lhs => rw [hP_eq, Matrix.mul_assoc, Matrix.mul_assoc,
      Matrix.trace_mul_comm (U : Matrix (Fin n) (Fin n) ℝ)]
    simp only [Matrix.mul_assoc]
  have htr_sum : (Matrix.diagonal lam * (star (U : Matrix (Fin n) (Fin n) ℝ) * M * U)).trace =
      ∑ k : Fin n, lam k * (star (U : Matrix (Fin n) (Fin n) ℝ) * M * U) k k := by
    rw [Matrix.trace]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp [Matrix.diag_apply, Matrix.diagonal_mul]
  have hnorm_U : ‖star (U : Matrix (Fin n) (Fin n) ℝ) * M * (U : Matrix (Fin n) (Fin n) ℝ)‖ =
      ‖M‖ := by
    rw [CStarRing.norm_mul_coe_unitary, ← Unitary.coe_star, CStarRing.norm_coe_unitary_mul]
  rw [htr, htr_sum]
  calc |∑ k : Fin n, lam k * (star (U : Matrix (Fin n) (Fin n) ℝ) * M * U) k k|
      ≤ ∑ k : Fin n, |lam k * (star (U : Matrix (Fin n) (Fin n) ℝ) * M * U) k k| :=
        Finset.abs_sum_le_sum_abs _ _
    _ = ∑ k : Fin n, lam k * |(star (U : Matrix (Fin n) (Fin n) ℝ) * M * U) k k| := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [abs_mul, abs_of_nonneg (hP.eigenvalues_nonneg k)]
    _ ≤ ∑ k : Fin n, lam k * ‖M‖ := by
        refine Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left ?_ (hP.eigenvalues_nonneg k)
        simpa only [← hnorm_U, Real.norm_eq_abs] using
          Matrix.norm_apply_le_l2_opNorm
            (star (U : Matrix (Fin n) (Fin n) ℝ) * M * (U : Matrix (Fin n) (Fin n) ℝ)) k k
    _ = (∑ k : Fin n, lam k) * ‖M‖ := (Finset.sum_mul _ _ _).symm
    _ = P.trace * ‖M‖ := by
        dsimp only [lam]
        rw [hP.isHermitian.trace_eq_sum_eigenvalues]
        simp

private lemma abs_trace_mul_posSemidef_mul_le {n : ℕ} {A P B : Matrix (Fin n) (Fin n) ℝ}
    (hP : P.PosSemidef) : |(A * P * B).trace| ≤ P.trace * ‖A‖ * ‖B‖ := by
  rw [Matrix.trace_mul_comm (A * P) B, ← Matrix.mul_assoc, Matrix.trace_mul_comm (B * A) P]
  calc |(P * (B * A)).trace|
      ≤ P.trace * ‖B * A‖ := abs_trace_posSemidef_mul_le hP
    _ ≤ P.trace * (‖B‖ * ‖A‖) :=
        mul_le_mul_of_nonneg_left (norm_mul_le B A) (by simpa using hP.trace_nonneg)
    _ = P.trace * ‖A‖ * ‖B‖ := by ring

private lemma l2_opNorm_hermitian_le {n : ℕ} {W : Matrix (Fin n) (Fin n) ℝ}
    (hW : W.IsHermitian) {M : ℝ} (hM : 0 ≤ M) (hspec : ∀ k, |hW.eigenvalues₀ k| ≤ M) :
    ‖W‖ ≤ M := by
  have hW_eq : W =
      Unitary.conjStarAlgAut ℝ _ hW.eigenvectorUnitary (Matrix.diagonal hW.eigenvalues) := by
    simpa using hW.spectral_theorem
  rw [hW_eq, Unitary.conjStarAlgAut_apply, ← Unitary.coe_star, CStarRing.norm_mul_coe_unitary,
    CStarRing.norm_coe_unitary_mul, Matrix.l2_opNorm_diagonal]
  refine (pi_norm_le_iff_of_nonneg hM).mpr fun k ↦ ?_
  simpa [Real.norm_eq_abs] using eigenvalues_abs_le_of_eigenvalues₀ hW hspec k

private lemma l2_opNorm_inv_smul_one_sub_pow_four_le {n : ℕ} {W : Matrix (Fin n) (Fin n) ℝ}
    (hW : W.IsHermitian) {d : ℝ} (hd : 0 < d) (hspec : ∀ k, |hW.eigenvalues₀ k| ≤ 2 + d / 4) :
    ‖((2 + d : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ) - W)⁻¹ ^ 4‖ ≤ 16 * d ^ (-(4 : ℝ)) := by
  rw [inv_smul_one_sub_pow_eq_conjStarAlgAut_diagonal hW hd hspec 4, Unitary.conjStarAlgAut_apply,
    ← Unitary.coe_star, CStarRing.norm_mul_coe_unitary, CStarRing.norm_coe_unitary_mul,
    Matrix.l2_opNorm_diagonal]
  refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun k ↦ ?_
  have hk := eigenvalues_abs_le_of_eigenvalues₀ hW hspec k
  have hgap : d / 2 ≤ (2 + d : ℝ) - hW.eigenvalues k := by linarith [(abs_le.mp hk).2]
  rw [Real.norm_eq_abs, abs_of_nonneg (zpow_nonneg (by linarith) _),
    _root_.zpow_neg, zpow_natCast]
  have h1 : ((2 + d : ℝ) - hW.eigenvalues k) ^ 4 ≥ (d / 2) ^ 4 :=
    pow_le_pow_left₀ (by positivity) hgap 4
  have h2 : (((2 + d : ℝ) - hW.eigenvalues k) ^ 4)⁻¹ ≤ ((d / 2) ^ 4)⁻¹ :=
    inv_anti₀ (pow_pos (by positivity) 4) h1
  refine h2.trans_eq ?_
  rw [show (-(4 : ℝ)) = -((4 : ℕ) : ℝ) by norm_num, Real.rpow_neg hd.le, Real.rpow_natCast]
  ring

/-- Deterministic normalized objective and penalty lower bound for
`X = MaxCut.normalizedSpectralCompetitor W d` (`kneser.tex`, Section `\label{sec:open}`,
lines 524–547), parameterized by explicit reference moments `a3 a4 : ℝ` with scaling bounds
`0 < a4`, `c4 * d ^ (-(5 : ℝ) / 2) ≤ a4`, and `a3 / a4 ≤ C_ratio * d`. -/
theorem normalizedSpectralCompetitor_obj_lower_bound {c4 : ℝ} (hc4 : 0 < c4) (C_ratio : ℝ) :
    ∃ C_det : ℝ, 0 < C_det ∧
      ∀ {n : ℕ}, 1 ≤ n → ∀ {W : Matrix (Fin n) (Fin n) ℝ} (hW : W.IsHermitian)
        {d a3 a4 u δ_3 : ℝ}, 0 < d → d ≤ 1 →
        0 < a4 → c4 * d ^ (-(5 : ℝ) / 2) ≤ a4 → a3 / a4 ≤ C_ratio * d →
        (∀ k, |hW.eigenvalues₀ k| ≤ 2 + d / 4) →
        (∀ i : Fin n,
          |(((2 + d : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ) - W)⁻¹ ^ 4) i i / a4 - 1| ≤ u) →
        u ≤ 1 / 2 →
        (∀ i : Fin n,
          |(((2 + d : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ) - W)⁻¹ ^ 3) i i - a3| ≤ δ_3) →
        2 - C_det * (d + u + δ_3 / a4 + d ^ (-(3 : ℝ) / 2) / Real.sqrt n) ≤
          (∑ i : Fin n, ∑ j : Fin n, W i j * normalizedSpectralCompetitor W d i j) / n -
            (∑ i : Fin n, ∑ j : Fin n, normalizedSpectralCompetitor W d i j) /
              (n * Real.sqrt n) := by
  let C_pen : ℝ := 64 / c4
  let C_det : ℝ := max C_ratio (max 30 C_pen)
  have hC_pen : 0 < C_pen := by dsimp [C_pen]; positivity
  have hC_det : 0 < C_det :=
    lt_of_lt_of_le (by norm_num) (le_trans (le_max_left _ _) (le_max_right _ _))
  refine ⟨C_det, hC_det, fun {n} hn {W} hW {d a3 a4 u δ_3} hd hd1 ha4_pos ha4_lo hratio
      hspec hu hu12 hδ3 ↦ ?_⟩
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  let i0 : Fin n := ⟨0, hn⟩
  have hu_nn : 0 ≤ u := (abs_nonneg _).trans (hu i0)
  have hδ3_nn : 0 ≤ δ_3 := (abs_nonneg _).trans (hδ3 i0)
  let P : Matrix (Fin n) (Fin n) ℝ := ((2 + d : ℝ) • 1 - W)⁻¹ ^ 4
  let R3 : Matrix (Fin n) (Fin n) ℝ := ((2 + d : ℝ) • 1 - W)⁻¹ ^ 3
  let X : Matrix (Fin n) (Fin n) ℝ := normalizedSpectralCompetitor W d
  let Ptilde : Matrix (Fin n) (Fin n) ℝ := a4⁻¹ • P
  let CD : Matrix (Fin n) (Fin n) ℝ := Matrix.diagonal fun i ↦ (Real.sqrt (P i i / a4))⁻¹
  have hP_posDef : P.PosDef := inv_smul_one_sub_pow_posDef hW hd hspec 4
  have hPtilde_posSemidef : Ptilde.PosSemidef :=
    hP_posDef.posSemidef.smul (inv_nonneg.mpr ha4_pos.le)
  have hP_diag : ∀ i : Fin n, 0 < P i i := fun i ↦ pos_diag_of_posDef hP_posDef i
  have hX_eq_CD : X = CD * Ptilde * CD := by
    ext i j
    simp only [X, normalizedSpectralCompetitor_apply, CD, Ptilde, Matrix.diagonal_mul,
      Matrix.mul_diagonal, Matrix.smul_apply, smul_eq_mul]
    rw [Real.sqrt_div (hP_diag i).le, Real.sqrt_div (hP_diag j).le]
    have ha4_sq : Real.sqrt a4 * Real.sqrt a4 = a4 := Real.mul_self_sqrt ha4_pos.le
    have hsi : Real.sqrt (P i i) ≠ 0 := (Real.sqrt_pos.mpr (hP_diag i)).ne'
    have hsj : Real.sqrt (P j j) ≠ 0 := (Real.sqrt_pos.mpr (hP_diag j)).ne'
    have hsa : Real.sqrt a4 ≠ 0 := (Real.sqrt_pos.mpr ha4_pos).ne'
    dsimp only [P]
    field_simp
    rw [Real.sq_sqrt ha4_pos.le]
  have hX_ell : X ∈ Matrix.elliptope n := normalizedSpectralCompetitor_mem_elliptope hW hd hspec
  have hX_symm : X.IsSymm := Matrix.isSymm_of_mem_elliptope hX_ell
  have hWX_trace : ∑ i : Fin n, ∑ j : Fin n, W i j * X i j = (W * X).trace := by
    rw [Matrix.trace]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Matrix.diag_apply, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hX_symm.apply j i]
  have hWP_eq : W * P = (2 + d : ℝ) • P - R3 := by
    let A : Matrix (Fin n) (Fin n) ℝ := (2 + d : ℝ) • 1 - W
    have hA_posDef : A.PosDef := real_smul_one_sub_posDef hW hd hspec
    have hA_inv : A * A⁻¹ = 1 := Matrix.mul_nonsing_inv A hA_posDef.det_pos.ne'.isUnit
    have hW_eq : W = (2 + d : ℝ) • 1 - A := by dsimp [A]; abel
    have hP_split : P = A⁻¹ * R3 := by
      dsimp [P, R3, A]
      rw [show (4 : ℕ) = 1 + 3 by rfl, pow_add, pow_one]
    calc W * P = ((2 + d : ℝ) • 1 - A) * P := by rw [hW_eq]
      _ = (2 + d : ℝ) • P - A * (A⁻¹ * R3) := by
          rw [Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul, hP_split]
      _ = (2 + d : ℝ) • P - R3 := by rw [← Matrix.mul_assoc, hA_inv, Matrix.one_mul]
  have hWPtilde_trace : (W * Ptilde).trace = (2 + d : ℝ) * Ptilde.trace - a4⁻¹ * R3.trace := by
    dsimp only [Ptilde]
    simp only [Matrix.mul_smul, Matrix.trace_smul, hWP_eq, Matrix.trace_sub, smul_eq_mul]
    ring
  have hPtilde_trace_bounds : n * (1 - u) ≤ Ptilde.trace ∧ Ptilde.trace ≤ n * (1 + u) := by
    have heq : Ptilde.trace = ∑ i : Fin n, P i i / a4 := by
      dsimp [Ptilde]
      rw [Matrix.trace_smul, smul_eq_mul, Matrix.trace, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Matrix.diag_apply, div_eq_inv_mul]
    rw [heq]
    have hlo : ∀ i : Fin n, 1 - u ≤ P i i / a4 := fun i ↦ by linarith [(abs_le.mp (hu i)).1]
    have hhi : ∀ i : Fin n, P i i / a4 ≤ 1 + u := fun i ↦ by linarith [(abs_le.mp (hu i)).2]
    constructor
    · calc n * (1 - u) = ∑ _i : Fin n, (1 - u) := by
            simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            ring
        _ ≤ ∑ i : Fin n, P i i / a4 := Finset.sum_le_sum fun i _ ↦ hlo i
    · calc ∑ i : Fin n, P i i / a4 ≤ ∑ _i : Fin n, (1 + u) := Finset.sum_le_sum fun i _ ↦ hhi i
        _ = n * (1 + u) := by
            simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            ring
  have hR3_trace_le : R3.trace ≤ n * (a3 + δ_3) := by
    rw [Matrix.trace]
    calc ∑ i : Fin n, R3 i i ≤ ∑ _i : Fin n, (a3 + δ_3) := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          linarith [(abs_le.mp (hδ3 i)).2]
      _ = n * (a3 + δ_3) := by
          simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          ring
  have hmain_lo :
      2 - C_ratio * d - 3 * u - δ_3 / a4 ≤ (W * Ptilde).trace / n := by
    rw [hWPtilde_trace]
    have h1 : (2 + d : ℝ) * (n * (1 - u)) ≤ (2 + d : ℝ) * Ptilde.trace :=
      mul_le_mul_of_nonneg_left hPtilde_trace_bounds.1 (by positivity)
    have h2 : a4⁻¹ * R3.trace ≤ n * (a3 / a4 + δ_3 / a4) := by
      have hm := mul_le_mul_of_nonneg_left hR3_trace_le (inv_nonneg.mpr ha4_pos.le)
      refine hm.trans_eq ?_
      ring
    have hdiv : (2 + d) * (1 - u) - (a3 / a4 + δ_3 / a4) ≤
        ((2 + d : ℝ) * Ptilde.trace - a4⁻¹ * R3.trace) / n := by
      rw [le_div_iff₀ hn_pos]
      linarith
    have h3 : 2 - C_ratio * d - 3 * u - δ_3 / a4 ≤ (2 + d) * (1 - u) - (a3 / a4 + δ_3 / a4) := by
      have hdu : 2 + d - (2 + d) * u = (2 + d) * (1 - u) := by ring
      nlinarith [show 0 ≤ d * u from mul_nonneg hd.le hu_nn]
    exact h3.trans hdiv
  have hW_norm : ‖W‖ ≤ 3 :=
    l2_opNorm_hermitian_le hW (by norm_num) fun k ↦ (hspec k).trans (by linarith)
  have hr_bounds : ∀ i : Fin n,
      1 / 2 ≤ P i i / a4 ∧ (Real.sqrt (P i i / a4))⁻¹ ≤ 2 ∧
        |(Real.sqrt (P i i / a4))⁻¹ - 1| ≤ 2 * u := fun i ↦ by
    have h1 : 1 - u ≤ P i i / a4 := by linarith [(abs_le.mp (hu i)).1]
    have hhalf : 1 / 2 ≤ P i i / a4 := by linarith
    have hsqrt_ge : 1 / 2 ≤ Real.sqrt (P i i / a4) := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 2)]
      exact Real.sqrt_le_sqrt (by linarith)
    have hinv_le : (Real.sqrt (P i i / a4))⁻¹ ≤ 2 := by
      rw [show (2 : ℝ) = (1 / 2 : ℝ)⁻¹ by norm_num]
      exact inv_anti₀ (by norm_num) hsqrt_ge
    have hsqrt_pos : 0 < Real.sqrt (P i i / a4) := by linarith
    have hs2 : Real.sqrt (P i i / a4) ^ 2 = P i i / a4 := Real.sq_sqrt (by linarith)
    have hid : (Real.sqrt (P i i / a4))⁻¹ - 1 =
        (1 - P i i / a4) / (Real.sqrt (P i i / a4) * (1 + Real.sqrt (P i i / a4))) := by
      have hden_ne : Real.sqrt (P i i / a4) * (1 + Real.sqrt (P i i / a4)) ≠ 0 := by positivity
      rw [eq_div_iff hden_ne]
      calc ((Real.sqrt (P i i / a4))⁻¹ - 1) *
              (Real.sqrt (P i i / a4) * (1 + Real.sqrt (P i i / a4)))
          = ((Real.sqrt (P i i / a4))⁻¹ * Real.sqrt (P i i / a4)) *
              (1 + Real.sqrt (P i i / a4)) -
              Real.sqrt (P i i / a4) * (1 + Real.sqrt (P i i / a4)) := by ring
        _ = 1 * (1 + Real.sqrt (P i i / a4)) -
              (Real.sqrt (P i i / a4) + Real.sqrt (P i i / a4) ^ 2) := by
            rw [inv_mul_cancel₀ hsqrt_pos.ne']
            ring
        _ = 1 - P i i / a4 := by rw [hs2]; ring
    have hden_ge : 1 / 2 ≤ Real.sqrt (P i i / a4) * (1 + Real.sqrt (P i i / a4)) := by
      nlinarith
    have habs : |(Real.sqrt (P i i / a4))⁻¹ - 1| ≤ 2 * u := by
      rw [hid, abs_div, abs_of_pos (by linarith :
          0 < Real.sqrt (P i i / a4) * (1 + Real.sqrt (P i i / a4))), abs_sub_comm]
      calc |P i i / a4 - 1| / (Real.sqrt (P i i / a4) * (1 + Real.sqrt (P i i / a4)))
          ≤ u / (1 / 2) := div_le_div₀ hu_nn (hu i) (by norm_num) hden_ge
        _ = 2 * u := by ring
    exact ⟨hhalf, hinv_le, habs⟩
  have hCD_norm : ‖CD‖ ≤ 2 := by
    rw [show CD = Matrix.diagonal fun i ↦ (Real.sqrt (P i i / a4))⁻¹ from rfl,
      Matrix.l2_opNorm_diagonal]
    refine (pi_norm_le_iff_of_nonneg (by norm_num)).mpr fun i ↦ ?_
    rw [Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))]
    exact (hr_bounds i).2.1
  have hCD_sub_norm : ‖CD - 1‖ ≤ 2 * u := by
    rw [show CD - 1 = Matrix.diagonal fun i ↦ (Real.sqrt (P i i / a4))⁻¹ - 1 by
      rw [← Matrix.diagonal_one, Matrix.diagonal_sub], Matrix.l2_opNorm_diagonal]
    refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i ↦ ?_
    rw [Real.norm_eq_abs]
    exact (hr_bounds i).2.2
  have hPtilde_tr_le : Ptilde.trace ≤ (3 / 2 : ℝ) * n := by
    calc Ptilde.trace ≤ n * (1 + u) := hPtilde_trace_bounds.2
      _ ≤ n * (3 / 2 : ℝ) := by gcongr; linarith
      _ = (3 / 2 : ℝ) * n := mul_comm _ _
  have hdiff_split : W * (X - Ptilde) =
      (W * (CD - 1)) * Ptilde * CD + W * Ptilde * (CD - 1) := by
    rw [hX_eq_CD]
    simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.mul_assoc]
    abel
  have herr_le : |(W * (X - Ptilde)).trace| / n ≤ 27 * u := by
    rw [hdiff_split, Matrix.trace_add]
    have htr1 : |((W * (CD - 1)) * Ptilde * CD).trace| ≤ Ptilde.trace * ‖W * (CD - 1)‖ * ‖CD‖ :=
      abs_trace_mul_posSemidef_mul_le hPtilde_posSemidef
    have htr2 : |(W * Ptilde * (CD - 1)).trace| ≤ Ptilde.trace * ‖W‖ * ‖CD - 1‖ :=
      abs_trace_mul_posSemidef_mul_le hPtilde_posSemidef
    have h1 : |((W * (CD - 1)) * Ptilde * CD).trace| ≤ (3 / 2 : ℝ) * n * (3 * (2 * u)) * 2 := by
      refine htr1.trans ?_
      have hWCD : ‖W * (CD - 1)‖ ≤ 3 * (2 * u) :=
        (norm_mul_le W (CD - 1)).trans
          (mul_le_mul hW_norm hCD_sub_norm (norm_nonneg _) (by norm_num))
      exact mul_le_mul (mul_le_mul hPtilde_tr_le hWCD (norm_nonneg _) (by positivity))
        hCD_norm (norm_nonneg _) (by positivity)
    have h2 : |(W * Ptilde * (CD - 1)).trace| ≤ (3 / 2 : ℝ) * n * 3 * (2 * u) :=
      htr2.trans (mul_le_mul (mul_le_mul hPtilde_tr_le hW_norm (norm_nonneg _) (by positivity))
        hCD_sub_norm (norm_nonneg _) (by positivity))
    have htot : |((W * (CD - 1)) * Ptilde * CD).trace + (W * Ptilde * (CD - 1)).trace| ≤
        27 * u * n := by
      calc |((W * (CD - 1)) * Ptilde * CD).trace + (W * Ptilde * (CD - 1)).trace|
          ≤ |((W * (CD - 1)) * Ptilde * CD).trace| + |(W * Ptilde * (CD - 1)).trace| :=
            abs_add_le _ _
        _ ≤ (3 / 2 : ℝ) * n * (3 * (2 * u)) * 2 + (3 / 2 : ℝ) * n * 3 * (2 * u) := add_le_add h1 h2
        _ = 27 * u * n := by ring
    exact (div_le_iff₀ hn_pos).mpr htot
  have hX_norm : ‖X‖ ≤ C_pen * d ^ (-(3 : ℝ) / 2) := by
    have hP_norm : ‖P‖ ≤ 16 * d ^ (-(4 : ℝ)) :=
      l2_opNorm_inv_smul_one_sub_pow_four_le hW hd hspec
    have ha4_inv_le : a4⁻¹ ≤ c4⁻¹ * d ^ ((5 : ℝ) / 2) := by
      have hpos : 0 < c4 * d ^ (-(5 : ℝ) / 2) := mul_pos hc4 (Real.rpow_pos_of_pos hd _)
      refine (inv_anti₀ hpos ha4_lo).trans_eq ?_
      rw [mul_inv, show (-(5 : ℝ) / 2) = -((5 : ℝ) / 2) by ring, Real.rpow_neg hd.le, inv_inv,
        mul_comm]
    have hX_le : ‖X‖ ≤ ‖CD‖ ^ 2 * a4⁻¹ * ‖P‖ := by
      rw [hX_eq_CD]
      calc ‖CD * Ptilde * CD‖ ≤ ‖CD * Ptilde‖ * ‖CD‖ := norm_mul_le _ _
        _ ≤ (‖CD‖ * ‖Ptilde‖) * ‖CD‖ := by gcongr; exact norm_mul_le _ _
        _ = ‖CD‖ ^ 2 * ‖a4⁻¹ • P‖ := by dsimp [Ptilde]; ring
        _ = ‖CD‖ ^ 2 * a4⁻¹ * ‖P‖ := by
            rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr ha4_pos.le)]; ring
    have hrpow_prod : d ^ ((5 : ℝ) / 2) * d ^ (-(4 : ℝ)) = d ^ (-(3 : ℝ) / 2) := by
      rw [← Real.rpow_add hd]
      congr 1
      norm_num
    calc ‖X‖ ≤ 2 ^ 2 * (c4⁻¹ * d ^ ((5 : ℝ) / 2)) * (16 * d ^ (-(4 : ℝ))) := by
          refine hX_le.trans ?_
          gcongr
        _ = C_pen * (d ^ ((5 : ℝ) / 2) * d ^ (-(4 : ℝ))) := by
            dsimp [C_pen]; ring
        _ = C_pen * d ^ (-(3 : ℝ) / 2) := by rw [hrpow_prod]
  have hpen_le :
      (∑ i : Fin n, ∑ j : Fin n, X i j) / (n * Real.sqrt n) ≤
        C_pen * (d ^ (-(3 : ℝ) / 2) / Real.sqrt n) := by
    let v : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (fun _ : Fin n ↦ (1 : ℝ))
    have hv_norm_sq : ‖v‖ ^ 2 = n := by
      simp [v, EuclideanSpace.real_norm_sq_eq]
    have hsum_inner : ∑ i : Fin n, ∑ j : Fin n, X i j = ⟪v, X.toEuclideanLin v⟫_ℝ := by
      rw [EuclideanSpace.inner_eq_star_dotProduct]
      simp [v, dotProduct, Matrix.toLpLin_apply, Matrix.mulVec]
    have hsum_le : ∑ i : Fin n, ∑ j : Fin n, X i j ≤ n * ‖X‖ := by
      rw [hsum_inner, ← Matrix.coe_toEuclideanCLM_eq_toEuclideanLin]
      calc ⟪v, (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) X) v⟫_ℝ
          ≤ ‖v‖ * ‖(Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) X) v‖ := real_inner_le_norm _ _
        _ ≤ ‖v‖ * (‖X‖ * ‖v‖) := by
            gcongr
            simpa only [Matrix.l2_opNorm_toEuclideanCLM] using
              (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) X).le_opNorm v
        _ = ‖v‖ ^ 2 * ‖X‖ := by ring
        _ = n * ‖X‖ := by rw [hv_norm_sq]
    have hsqrt_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn_pos
    calc (∑ i : Fin n, ∑ j : Fin n, X i j) / (n * Real.sqrt n)
        ≤ (n * ‖X‖) / (n * Real.sqrt n) :=
          div_le_div_of_nonneg_right hsum_le (by positivity)
      _ = ‖X‖ / Real.sqrt n := by field_simp
      _ ≤ (C_pen * d ^ (-(3 : ℝ) / 2)) / Real.sqrt n :=
          div_le_div_of_nonneg_right hX_norm hsqrt_pos.le
      _ = C_pen * (d ^ (-(3 : ℝ) / 2) / Real.sqrt n) := by ring
  have hWX_eq : (∑ i : Fin n, ∑ j : Fin n, W i j * X i j) / n =
      (W * Ptilde).trace / n + (W * (X - Ptilde)).trace / n := by
    rw [hWX_trace, ← add_div, ← Matrix.trace_add, ← Matrix.mul_add]
    congr 2
    abel_nf
  have herr_lo : -(27 * u) ≤ (W * (X - Ptilde)).trace / n := by
    rw [← abs_of_pos hn_pos, ← abs_div] at herr_le
    exact (abs_le.mp herr_le).1
  rw [hWX_eq]
  have hC1 : C_ratio ≤ C_det := le_max_left _ _
  have hC2 : (30 : ℝ) ≤ C_det := le_trans (le_max_left _ _) (le_max_right _ _)
  have hC3 : C_pen ≤ C_det := le_trans (le_max_right _ _) (le_max_right _ _)
  have hcomb :
      2 - C_det * (d + u + δ_3 / a4 + d ^ (-(3 : ℝ) / 2) / Real.sqrt n) ≤
        (2 - C_ratio * d - 3 * u - δ_3 / a4) - 27 * u -
          C_pen * (d ^ (-(3 : ℝ) / 2) / Real.sqrt n) := by
    have ha4_div_nn : 0 ≤ δ_3 / a4 := div_nonneg hδ3_nn ha4_pos.le
    have hpen_nn : 0 ≤ d ^ (-(3 : ℝ) / 2) / Real.sqrt n := by positivity
    have hC4 : 1 ≤ C_det := by linarith
    nlinarith
  linarith

/-- Specialization of `MaxCut.normalizedSpectralCompetitor_obj_lower_bound` to the normalized
Erdős–Rényi objective `MaxCut.normalizedCutObj n ω`. -/
theorem normalizedCutObj_normalizedSpectralCompetitor_lower_bound {c4 : ℝ} (hc4 : 0 < c4)
    (C_ratio : ℝ) :
    ∃ C_det : ℝ, 0 < C_det ∧
      ∀ {n : ℕ}, 1 ≤ n → ∀ (ω : GnpSample n) {d a3 a4 u δ_3 : ℝ},
        0 < d → d ≤ 1 → 0 < a4 → c4 * d ^ (-(5 : ℝ) / 2) ≤ a4 → a3 / a4 ≤ C_ratio * d →
        (∀ k, |(Matrix.isHermitian_iff_isSymm.mpr (wignerSignMatrix_isSymm n ω)).eigenvalues₀ k| ≤
          2 + d / 4) →
        (∀ i : Fin n,
          |(((2 + d : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ) -
              wignerSignMatrix n ω)⁻¹ ^ 4) i i / a4 - 1| ≤ u) →
        u ≤ 1 / 2 →
        (∀ i : Fin n,
          |(((2 + d : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ) -
              wignerSignMatrix n ω)⁻¹ ^ 3) i i - a3| ≤ δ_3) →
        2 - C_det * (d + u + δ_3 / a4 + d ^ (-(3 : ℝ) / 2) / Real.sqrt n) ≤
          normalizedCutObj n ω (normalizedSpectralCompetitor (wignerSignMatrix n ω) d) / n := by
  obtain ⟨C_det, hC_det, hbound⟩ := normalizedSpectralCompetitor_obj_lower_bound hc4 C_ratio
  refine ⟨C_det, hC_det, fun {n} hn ω {d a3 a4 u δ_3} hd hd1 ha4_pos ha4_lo hratio hspec
      hu hu12 hδ3 ↦ ?_⟩
  have hobj : normalizedCutObj n ω
        (normalizedSpectralCompetitor (wignerSignMatrix n ω) d) / n =
      (∑ i : Fin n, ∑ j : Fin n,
          wignerSignMatrix n ω i j *
            normalizedSpectralCompetitor (wignerSignMatrix n ω) d i j) / n -
        (∑ i : Fin n, ∑ j : Fin n,
          normalizedSpectralCompetitor (wignerSignMatrix n ω) d i j) / (n * Real.sqrt n) := by
    rw [normalizedCutObj_def, sub_div, div_div, mul_comm (Real.sqrt _)]
  rw [hobj]
  exact hbound hn (Matrix.isHermitian_iff_isSymm.mpr (wignerSignMatrix_isSymm n ω))
    hd hd1 ha4_pos ha4_lo hratio hspec hu hu12 hδ3

end

end MaxCut
