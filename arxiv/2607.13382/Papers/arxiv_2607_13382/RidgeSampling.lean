module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiale Linghu, Yangshuai Wang,
   "Residual-Christoffel Sampling for Random Feature Collocation of Linear PDEs",
   arXiv:2607.13382, https://arxiv.org/abs/2607.13382. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2607_13382/README.md.
-/

public import PaperLib.Probability.Concentration.MatrixBernstein.Classical
public import Papers.arxiv_2607_13382.FinitePoolSampling

import PaperLib.Analysis.Matrix.EffectiveRank
import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Analysis.Matrix.FunctionalCalculus
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Ridge Spectrum, Congruence Equivalence, and Ridge-Leverage Sampling Law

Formalizes the ridge-regularized residual-Christoffel spectral identities, exact congruence
equivalence, and continuous ridge-leverage sampling law of Section 4.2 (`\label{sec:effdim}`,
lines 815–871) of Linghu and Wang (2026) under standard Lean axioms.

## Main declarations

- Ridge spectrum & congruence: `finiteEffectiveDim_eq_sum_eigenval0`,
  `finiteEffectiveDim_pos_of_ne_zero`, `finiteEffectiveDim_mul_eq_sum`, `ridgeWhitenedGram`,
  `posSemidef_ridgeWhitenedGram`, `l2_opNorm_ridgeWhitenedGram_le_one`, `trace_ridgeWhitenedGram`,
  `ridgeWhitenedGram_le_finiteEffectiveDim_smul_one`, `l2_opNorm_ridgeConjugate_le_iff_loewner`,
  `ridgeEmpiricalGram`.
- Ridge sampling law & summand moments: `ridgeChristoffelDensity`, `ridgeChristoffelMeasure`,
  `ridgeChristoffelWeight`, `ridgeChristoffelSampleMeasure`, `ridgeWhitenedContribution`,
  `ridgeWhitenedContribution_sq_eq`, `l2_opNorm_ridgeWhitenedContribution_le`,
  `isProbabilityMeasure_ridgeChristoffelMeasure`,
  `isProbabilityMeasure_ridgeChristoffelSampleMeasure`, `integral_ridgeWhitenedContribution`.

## Source correspondence

Section 4.2 (`\label{sec:effdim}`, lines 815–871) of Jiale Linghu and Yangshuai Wang,
"Residual-Christoffel Sampling for Random Feature Collocation of Linear PDEs",
arXiv:2607.13382 (2026-07-15, CC0 1.0), `body.tex`:
`\eqref{eq:ridge-leverage-score}`–`\eqref{eq:ridge-sampling-weight}`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2607_13382

open MeasureTheory ProbabilityTheory TauCeti
open scoped InnerProductSpace Matrix MatrixOrder

/-! ### 1. Ridge Spectrum, Whitening Congruence, and Loewner Equivalence -/

section RidgeCongruenceAndSpectrum

open scoped Matrix.Norms.L2Operator

private lemma posDef_add_smul_one_rl {M : ℕ} {G : Matrix (Fin M) (Fin M) ℝ} (hG : G.PosSemidef)
    {γ : ℝ} (hγ : 0 < γ) : (G + γ • (1 : Matrix (Fin M) (Fin M) ℝ)).PosDef := by
  rw [add_comm]; exact (Matrix.PosDef.one.smul hγ).add_posSemidef hG

private lemma norm_le_iff_loewner_two_sided {d : Type*} [Fintype d] [DecidableEq d] [Nonempty d]
    {A : Matrix d d ℝ} (hA : A.IsSymm) (t : ℝ) :
    ‖A‖ ≤ t ↔ -(t • (1 : Matrix d d ℝ)) ≤ A ∧ A ≤ t • (1 : Matrix d d ℝ) := by
  rw [hA.norm_le_iff_lambdaMax_le, hA.lambdaMax_le_iff_le_smul_one,
    hA.neg.lambdaMax_le_iff_le_smul_one, and_comm]
  refine and_congr ?_ Iff.rfl
  rw [Matrix.le_iff, Matrix.le_iff]
  have heq : t • (1 : Matrix d d ℝ) - -A = A - -(t • (1 : Matrix d d ℝ)) := by abel
  rw [heq]

private lemma loewner_le_smul_one_of_psd_norm_le {M : ℕ} {A : Matrix (Fin M) (Fin M) ℝ}
    (hA : A.PosSemidef) {B : ℝ} (hB : ‖A‖ ≤ B) : A ≤ B • (1 : Matrix (Fin M) (Fin M) ℝ) := by
  have hdiff : ((B - ‖A‖) • (1 : Matrix (Fin M) (Fin M) ℝ)).PosSemidef :=
    Matrix.PosSemidef.one.smul (sub_nonneg.mpr hB)
  rw [Matrix.le_iff]
  convert hA.l2_opNorm_smul_one_sub_posSemidef.add hdiff using 1; rw [sub_smul]; abel

section

variable {M : ℕ}

/-- Ridge-whitened reference Gram `C_γ = T_γ G T_γ = (G + γ I_M)^{-1/2} G (G + γ I_M)^{-1/2}`. -/
noncomputable def ridgeWhitenedGram (G : Matrix (Fin M) (Fin M) ℝ) (γ : ℝ) :
    Matrix (Fin M) (Fin M) ℝ :=
  ridgeWhiteningMatrix G γ * G * ridgeWhiteningMatrix G γ

theorem ridgeWhitenedGram_def (G : Matrix (Fin M) (Fin M) ℝ) (γ : ℝ) :
    ridgeWhitenedGram G γ = ridgeWhiteningMatrix G γ * G * ridgeWhiteningMatrix G γ := by rfl

/-- Symmetry of `ridgeWhitenedGram G γ` when `G.IsSymm`. -/
theorem isSymm_ridgeWhitenedGram {G : Matrix (Fin M) (Fin M) ℝ} (hG : G.IsSymm) (γ : ℝ) :
    (ridgeWhitenedGram G γ).IsSymm := by
  rw [ridgeWhitenedGram_def, Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul,
    (isSymm_ridgeWhiteningMatrix G γ).eq, hG.eq, Matrix.mul_assoc]

/-- Positive semidefiniteness of `ridgeWhitenedGram G γ` when `G.PosSemidef`. -/
theorem posSemidef_ridgeWhitenedGram {G : Matrix (Fin M) (Fin M) ℝ} (hG : G.PosSemidef)
    (γ : ℝ) : (ridgeWhitenedGram G γ).PosSemidef := by
  rw [ridgeWhitenedGram_def]
  have hT : (ridgeWhiteningMatrix G γ)ᴴ = ridgeWhiteningMatrix G γ := by
    rw [Matrix.conjTranspose_eq_transpose_of_trivial, (isSymm_ridgeWhiteningMatrix G γ).eq]
  rw [show ridgeWhiteningMatrix G γ * G * ridgeWhiteningMatrix G γ =
      ridgeWhiteningMatrix G γ * G * (ridgeWhiteningMatrix G γ)ᴴ by rw [hT]]
  exact hG.mul_mul_conjTranspose_same (ridgeWhiteningMatrix G γ)

/-- Spectral sum formula for the finite-matrix ridge effective dimension:
`d_eff^G(γ) = ∑ k, λ_k(G) / (λ_k(G) + γ)` for any PSD `G` and `γ > 0`. -/
theorem finiteEffectiveDim_eq_sum_eigenval0 {G : Matrix (Fin M) (Fin M) ℝ} (hG : G.PosSemidef)
    {γ : ℝ} (hγ : 0 < γ) :
    finiteEffectiveDim G γ = ∑ k : Fin M, eigenval0 hG k / (eigenval0 hG k + γ) := by
  have hcont (f : ℝ → ℝ) : ContinuousOn f (spectrum ℝ G) := G.finite_real_spectrum.continuousOn f
  have hden : ∀ x ∈ spectrum ℝ G, x + γ ≠ 0 := fun x hx ↦ by
    rw [hG.isHermitian.spectrum_real_eq_range_eigenvalues] at hx
    obtain ⟨i, rfl⟩ := hx
    exact (add_pos_of_nonneg_of_pos (hG.eigenvalues_nonneg i) hγ).ne'
  have hpoly : cfc (fun x : ℝ ↦ x + γ) G = G + γ • (1 : Matrix (Fin M) (Fin M) ℝ) := by
    rw [cfc_add G (fun x : ℝ ↦ x) (fun _ : ℝ ↦ γ) (hcont _) (hcont _),
      cfc_id' ℝ G hG.isHermitian.isSelfAdjoint, cfc_const γ G hG.isHermitian.isSelfAdjoint,
      Algebra.algebraMap_eq_smul_one]
  have hprod : G * (G + γ • (1 : Matrix (Fin M) (Fin M) ℝ))⁻¹ =
      cfc (fun x : ℝ ↦ x / (x + γ)) G := by
    calc
      G * (G + γ • (1 : Matrix (Fin M) (Fin M) ℝ))⁻¹
          = cfc (fun x : ℝ ↦ x) G *
              Ring.inverse (cfc (fun x : ℝ ↦ x + γ) G) := by
              rw [cfc_id' ℝ G hG.isHermitian.isSelfAdjoint, hpoly,
                Matrix.nonsing_inv_eq_ringInverse]
      _ = cfc (fun x : ℝ ↦ x) G * cfc (fun x : ℝ ↦ (x + γ)⁻¹) G := by
          rw [cfc_inv (fun x : ℝ ↦ x + γ) G hden (hcont _) hG.isHermitian.isSelfAdjoint]
      _ = cfc (fun x : ℝ ↦ x * (x + γ)⁻¹) G := (cfc_mul _ _ _ (hcont _) (hcont _)).symm
      _ = cfc (fun x : ℝ ↦ x / (x + γ)) G := cfc_congr fun x _ ↦ (div_eq_mul_inv x (x + γ)).symm
  rw [finiteEffectiveDim_def, hprod, hG.isHermitian.trace_cfc]
  simp only [RCLike.ofReal_real_eq_id, id_eq]
  let e1 := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin M)))
  let e2 := finCongr (Fintype.card_fin M)
  rw [← Equiv.sum_comp e1, ← Equiv.sum_comp e2.symm]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [hG.isHermitian.eigenvalues_apply_equivOfCardEq, eigenval0_def]; rfl

/-- For any nonzero PSD matrix `G` and `γ > 0`, `0 < finiteEffectiveDim G γ`. -/
theorem finiteEffectiveDim_pos_of_ne_zero {G : Matrix (Fin M) (Fin M) ℝ} (hG : G.PosSemidef)
    (hG0 : G ≠ 0) {γ : ℝ} (hγ : 0 < γ) : 0 < finiteEffectiveDim G γ := by
  have hM : 0 < M := Nat.pos_of_ne_zero fun hM0 ↦ by
    subst hM0; exact hG0 (Subsingleton.elim G 0)
  have : NeZero M := ⟨hM.ne'⟩
  have hlam0 : 0 < eigenval0 hG ⟨0, hM⟩ := (ne_zero_iff_eigenval0_zero_pos hG).mp hG0
  rw [finiteEffectiveDim_eq_sum_eigenval0 hG hγ]
  exact Finset.sum_pos' (fun k _ ↦ div_nonneg (eigenval0_nonneg hG k)
      (add_pos_of_nonneg_of_pos (eigenval0_nonneg hG k) hγ).le)
    ⟨⟨0, hM⟩, Finset.mem_univ _, div_pos hlam0 (add_pos hlam0 hγ)⟩

/-- Operator-rescaled ridge effective dimension formula:
for `0 < M`, `0 < ℓ`, and PSD `G`,
`finiteEffectiveDim G (M * ℓ) = ∑ k, (eigenval0 hG k / M) / (eigenval0 hG k / M + ℓ)`. -/
theorem finiteEffectiveDim_mul_eq_sum (hM : 0 < M) {G : Matrix (Fin M) (Fin M) ℝ}
    (hG : G.PosSemidef) {ℓ : ℝ} (hℓ : 0 < ℓ) :
    finiteEffectiveDim G ((M : ℝ) * ℓ) =
      ∑ k : Fin M, (eigenval0 hG k / (M : ℝ)) / (eigenval0 hG k / (M : ℝ) + ℓ) := by
  have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  rw [finiteEffectiveDim_eq_sum_eigenval0 hG (mul_pos hMpos hℓ)]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hden1 : eigenval0 hG k + (M : ℝ) * ℓ ≠ 0 :=
    (add_pos_of_nonneg_of_pos (eigenval0_nonneg hG k) (mul_pos hMpos hℓ)).ne'
  have hden2 : eigenval0 hG k / (M : ℝ) + ℓ ≠ 0 :=
    (add_pos_of_nonneg_of_pos (div_nonneg (eigenval0_nonneg hG k) hMpos.le) hℓ).ne'
  field_simp [hMpos.ne', hden1, hden2]

private lemma isUnit_sqrt_add_smul_one {G : Matrix (Fin M) (Fin M) ℝ} (hG : G.PosSemidef)
    {γ : ℝ} (hγ : 0 < γ) :
    IsUnit (CFC.sqrt (G + γ • (1 : Matrix (Fin M) (Fin M) ℝ))) := by
  have hA := posDef_add_smul_one_rl hG hγ
  have hmul : CFC.sqrt (G + γ • (1 : Matrix (Fin M) (Fin M) ℝ)) *
      CFC.sqrt (G + γ • (1 : Matrix (Fin M) (Fin M) ℝ)) =
      G + γ • (1 : Matrix (Fin M) (Fin M) ℝ) :=
    CFC.sqrt_mul_sqrt_self _ hA.posSemidef.nonneg
  exact isUnit_of_mul_isUnit_left (hmul.symm ▸ hA.isUnit)

private lemma isSymm_sqrt_add_smul_one (G : Matrix (Fin M) (Fin M) ℝ) (γ : ℝ) :
    (CFC.sqrt (G + γ • (1 : Matrix (Fin M) (Fin M) ℝ))).IsSymm := by
  have hpsd := Matrix.nonneg_iff_posSemidef.mp
    (CFC.sqrt_nonneg (G + γ • (1 : Matrix (Fin M) (Fin M) ℝ)))
  simpa only [Matrix.IsSymm, Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
    using hpsd.isHermitian

/-- Ridge whitening identity `T_γ (G + γ I_M) T_γ = I_M` for PSD `G` and `γ > 0`. -/
theorem ridgeWhiteningMatrix_mul_add_smul_mul {G : Matrix (Fin M) (Fin M) ℝ} (hG : G.PosSemidef)
    {γ : ℝ} (hγ : 0 < γ) :
    ridgeWhiteningMatrix G γ * (G + γ • (1 : Matrix (Fin M) (Fin M) ℝ)) *
        ridgeWhiteningMatrix G γ =
      (1 : Matrix (Fin M) (Fin M) ℝ) := by
  let A := G + γ • (1 : Matrix (Fin M) (Fin M) ℝ)
  let S := CFC.sqrt A
  have hA := posDef_add_smul_one_rl hG hγ
  have hSS : S * S = A := CFC.sqrt_mul_sqrt_self A hA.posSemidef.nonneg
  have hSdet : IsUnit S.det := (Matrix.isUnit_iff_isUnit_det S).mp (isUnit_sqrt_add_smul_one hG hγ)
  rw [ridgeWhiteningMatrix_eq_inv_sqrt hG hγ]
  change S⁻¹ * A * S⁻¹ = 1
  rw [← hSS]
  calc
    S⁻¹ * (S * S) * S⁻¹ = (S⁻¹ * S) * (S * S⁻¹) := by simp only [Matrix.mul_assoc]
    _ = 1 * 1 := by
        rw [Matrix.nonsing_inv_mul S hSdet, Matrix.mul_nonsing_inv S hSdet]
    _ = 1 := Matrix.one_mul 1

/-- Loewner domination `C_γ ≤ I_M` for PSD `G` and `γ > 0`. -/
theorem ridgeWhitenedGram_le_one {G : Matrix (Fin M) (Fin M) ℝ} (hG : G.PosSemidef)
    {γ : ℝ} (hγ : 0 < γ) :
    ridgeWhitenedGram G γ ≤ (1 : Matrix (Fin M) (Fin M) ℝ) := by
  rw [Matrix.le_iff, ← ridgeWhiteningMatrix_mul_add_smul_mul hG hγ, ridgeWhitenedGram_def]
  have hdiff : ridgeWhiteningMatrix G γ * (G + γ • (1 : Matrix (Fin M) (Fin M) ℝ)) *
        ridgeWhiteningMatrix G γ - ridgeWhiteningMatrix G γ * G * ridgeWhiteningMatrix G γ =
      γ • (ridgeWhiteningMatrix G γ * (ridgeWhiteningMatrix G γ)ᴴ) := by
    rw [Matrix.conjTranspose_eq_transpose_of_trivial, (isSymm_ridgeWhiteningMatrix G γ).eq,
      Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one]
    abel
  rw [hdiff]
  exact (Matrix.posSemidef_self_mul_conjTranspose (ridgeWhiteningMatrix G γ)).smul hγ.le

/-- Spectral norm bound `‖C_γ‖ ≤ 1` for PSD `G` and `γ > 0`. -/
theorem l2_opNorm_ridgeWhitenedGram_le_one {G : Matrix (Fin M) (Fin M) ℝ} (hG : G.PosSemidef)
    {γ : ℝ} (hγ : 0 < γ) :
    ‖ridgeWhitenedGram G γ‖ ≤ 1 := by
  by_cases hM : M = 0
  · subst hM
    have h0 : ridgeWhitenedGram G γ = 0 := Subsingleton.elim _ _
    rw [h0, norm_zero]; exact zero_le_one
  · have : Nonempty (Fin M) := ⟨⟨0, Nat.pos_of_ne_zero hM⟩⟩
    have hC := posSemidef_ridgeWhitenedGram hG γ
    have hCsymm : (ridgeWhitenedGram G γ).IsSymm := by
      simpa only [Matrix.IsSymm, Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
        using hC.isHermitian
    rw [← hC.lambdaMax_eq_norm, hCsymm.lambdaMax_le_iff_le_smul_one, one_smul]
    exact ridgeWhitenedGram_le_one hG hγ

/-- Exact trace identity `tr(C_γ) = d_eff^G(γ)` for PSD `G` and `γ > 0`. -/
theorem trace_ridgeWhitenedGram {G : Matrix (Fin M) (Fin M) ℝ} (hG : G.PosSemidef)
    {γ : ℝ} (hγ : 0 < γ) :
    (ridgeWhitenedGram G γ).trace = finiteEffectiveDim G γ := by
  rw [ridgeWhitenedGram_def, Matrix.trace_mul_cycle,
    show ridgeWhiteningMatrix G γ * ridgeWhiteningMatrix G γ =
        ridgeWhiteningMatrix G γ * (ridgeWhiteningMatrix G γ)ᵀ by
      rw [(isSymm_ridgeWhiteningMatrix G γ).eq],
    ridgeWhiteningMatrix_mul_transpose hG hγ, finiteEffectiveDim_def]
  exact Matrix.trace_mul_comm _ G

/-- Loewner bound `C_γ ≤ d_eff^G(γ) • I_M` for PSD `G` and `γ > 0`. -/
theorem ridgeWhitenedGram_le_finiteEffectiveDim_smul_one {G : Matrix (Fin M) (Fin M) ℝ}
    (hG : G.PosSemidef) {γ : ℝ} (hγ : 0 < γ) :
    ridgeWhitenedGram G γ ≤ finiteEffectiveDim G γ • (1 : Matrix (Fin M) (Fin M) ℝ) :=
  loewner_le_smul_one_of_psd_norm_le (posSemidef_ridgeWhitenedGram hG γ)
    ((posSemidef_ridgeWhitenedGram hG γ).l2_opNorm_le_trace.trans_eq
      (trace_ridgeWhitenedGram hG hγ))

/-- **Exact ridge congruence equivalence**: for PSD `G`, `γ > 0`, `M ≥ 1`,
symmetric `Ĝ`, and `ε : ℝ`,
`‖T_γ (Ĝ - G) T_γ‖ ≤ ε ↔ (1 - ε) • (G + γ I_M) ≤ Ĝ + γ I_M ≤ (1 + ε) • (G + γ I_M)`. -/
theorem l2_opNorm_ridgeConjugate_le_iff_loewner [NeZero M] {G : Matrix (Fin M) (Fin M) ℝ}
    (hG : G.PosSemidef) {γ : ℝ} (hγ : 0 < γ) {Ghat : Matrix (Fin M) (Fin M) ℝ}
    (hGhat : Ghat.IsSymm) (ε : ℝ) :
    ‖ridgeWhiteningMatrix G γ * (Ghat - G) * ridgeWhiteningMatrix G γ‖ ≤ ε ↔
      (1 - ε) • (G + γ • (1 : Matrix (Fin M) (Fin M) ℝ)) ≤
          Ghat + γ • (1 : Matrix (Fin M) (Fin M) ℝ) ∧
        Ghat + γ • (1 : Matrix (Fin M) (Fin M) ℝ) ≤
          (1 + ε) • (G + γ • (1 : Matrix (Fin M) (Fin M) ℝ)) := by
  let A := G + γ • (1 : Matrix (Fin M) (Fin M) ℝ)
  let S := CFC.sqrt A
  let T := ridgeWhiteningMatrix G γ
  let D := Ghat - G
  have hA := posDef_add_smul_one_rl hG hγ
  have hSsymm : S.IsSymm := isSymm_sqrt_add_smul_one G γ
  have hTsymm : T.IsSymm := isSymm_ridgeWhiteningMatrix G γ
  have hT_eq : T = S⁻¹ := ridgeWhiteningMatrix_eq_inv_sqrt hG hγ
  have hSdet : IsUnit S.det := (Matrix.isUnit_iff_isUnit_det S).mp (isUnit_sqrt_add_smul_one hG hγ)
  have hSS : S * S = A := CFC.sqrt_mul_sqrt_self A hA.posSemidef.nonneg
  have hST : S * T = 1 := by rw [hT_eq]; exact Matrix.mul_nonsing_inv S hSdet
  have hTS : T * S = 1 := by rw [hT_eq]; exact Matrix.nonsing_inv_mul S hSdet
  have hTAT : T * A * T = 1 := ridgeWhiteningMatrix_mul_add_smul_mul hG hγ
  have hDsymm : D.IsSymm := hGhat.sub (by simpa only [Matrix.IsSymm, Matrix.IsHermitian,
    Matrix.conjTranspose_eq_transpose_of_trivial] using hG.isHermitian)
  have hMsymm : (T * D * T).IsSymm := by
    rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul, hTsymm.eq, hDsymm.eq,
      Matrix.mul_assoc]
  have hSconj (X : Matrix (Fin M) (Fin M) ℝ) : S * (T * X * T) * S = X := by
    calc
      S * (T * X * T) * S = (S * T) * X * (T * S) := by simp only [Matrix.mul_assoc]
      _ = X := by rw [hST, hTS, Matrix.one_mul, Matrix.mul_one]
  have hTconj_diff (X Y : Matrix (Fin M) (Fin M) ℝ) :
      T * (X - Y) * T = T * X * T - T * Y * T := by
    simp only [Matrix.mul_sub, Matrix.sub_mul]
  have hSconj_diff (X Y : Matrix (Fin M) (Fin M) ℝ) :
      S * (X - Y) * S = S * X * S - S * Y * S := by
    simp only [Matrix.mul_sub, Matrix.sub_mul]
  have hlo : -(ε • (1 : Matrix (Fin M) (Fin M) ℝ)) ≤ T * D * T ↔ -(ε • A) ≤ D := by
    rw [Matrix.le_iff, Matrix.le_iff]
    constructor
    · intro h
      have h' := h.mul_mul_conjTranspose_same S
      rw [Matrix.conjTranspose_eq_transpose_of_trivial, hSsymm.eq, hSconj_diff, hSconj] at h'
      simpa only [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_smul, Matrix.smul_mul,
        Matrix.mul_one, Matrix.one_mul, hSS] using h'
    · intro h
      have h' := h.mul_mul_conjTranspose_same T
      rw [Matrix.conjTranspose_eq_transpose_of_trivial, hTsymm.eq, hTconj_diff] at h'
      simpa only [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_smul, Matrix.smul_mul, hTAT] using h'
  have hhi : T * D * T ≤ ε • (1 : Matrix (Fin M) (Fin M) ℝ) ↔ D ≤ ε • A := by
    rw [Matrix.le_iff, Matrix.le_iff]
    constructor
    · intro h
      have h' := h.mul_mul_conjTranspose_same S
      rw [Matrix.conjTranspose_eq_transpose_of_trivial, hSsymm.eq, hSconj_diff, hSconj] at h'
      simpa only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Matrix.one_mul, hSS] using h'
    · intro h
      have h' := h.mul_mul_conjTranspose_same T
      rw [Matrix.conjTranspose_eq_transpose_of_trivial, hTsymm.eq, hTconj_diff] at h'
      simpa only [Matrix.mul_smul, Matrix.smul_mul, hTAT] using h'
  have hlo_A : -(ε • A) ≤ D ↔ (1 - ε) • A ≤ Ghat + γ • (1 : Matrix (Fin M) (Fin M) ℝ) := by
    rw [Matrix.le_iff, Matrix.le_iff]
    have heq : D - -(ε • A) = (Ghat + γ • (1 : Matrix (Fin M) (Fin M) ℝ)) - (1 - ε) • A := by
      dsimp only [D, A]; rw [sub_smul, one_smul]; abel
    rw [heq]
  have hhi_A : D ≤ ε • A ↔ Ghat + γ • (1 : Matrix (Fin M) (Fin M) ℝ) ≤ (1 + ε) • A := by
    rw [Matrix.le_iff, Matrix.le_iff]
    have heq : ε • A - D = (1 + ε) • A - (Ghat + γ • (1 : Matrix (Fin M) (Fin M) ℝ)) := by
      dsimp only [D, A]; rw [add_smul, one_smul]; abel
    rw [heq]
  exact (norm_le_iff_loewner_two_sided hMsymm ε).trans
    (and_congr (hlo.trans hlo_A) (hhi.trans hhi_A))

end

end RidgeCongruenceAndSpectrum

/-! ### 2. Ridge Sampling Measure, Inverse-Leverage Weights, and Row Bounds -/

section RidgeSamplingLaw

open scoped Matrix.Norms.L2Operator

private lemma vecMulVec_transpose_mulVec_rl {m r : ℕ} (T : Matrix (Fin m) (Fin r) ℝ)
    (v : Fin m → ℝ) : Matrix.vecMulVec (Tᵀ *ᵥ v) (Tᵀ *ᵥ v) = Tᵀ * Matrix.vecMulVec v v * T := by
  ext i j; simp only [Matrix.vecMulVec_apply, Matrix.mul_apply, Matrix.transpose_apply,
    Matrix.mulVec, dotProduct, Finset.sum_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma trace_vecMulVec_mul_rl {m : ℕ} (v : Fin m → ℝ) (B : Matrix (Fin m) (Fin m) ℝ) :
    (Matrix.vecMulVec v v * B).trace = v ⬝ᵥ B *ᵥ v := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.vecMulVec_apply, dotProduct,
    Matrix.mulVec, Finset.mul_sum]
  rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma vecMulVec_mul_vecMulVec_rl {m : ℕ} (v : Fin m → ℝ) :
    Matrix.vecMulVec v v * Matrix.vecMulVec v v = (v ⬝ᵥ v) • Matrix.vecMulVec v v := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.smul_apply, smul_eq_mul, dotProduct]
  calc
    ∑ k : Fin m, v i * v k * (v k * v j) = ∑ k : Fin m, (v k * v k) * (v i * v j) :=
      Finset.sum_congr rfl fun _ _ ↦ by ring
    _ = (∑ k : Fin m, v k * v k) * (v i * v j) := (Finset.sum_mul _ _ _).symm

private noncomputable def matrixMulTraceCLM_rl {m n : ℕ} (B : Matrix (Fin n) (Fin m) ℝ) :
    Matrix (Fin m) (Fin n) ℝ →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun A ↦ (A * B).trace
      map_add' := fun _ _ ↦ by simp only [Matrix.add_mul, Matrix.trace_add]
      map_smul' := fun _ _ ↦ by
        simp only [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, RingHom.id_apply] }
    ((Fintype.card (Fin m) : ℝ) * ‖B‖) fun A ↦
      calc ‖(A * B).trace‖ ≤ (Fintype.card (Fin m) : ℝ) * ‖A * B‖ :=
          Matrix.norm_trace_le_card_mul_l2_opNorm _
        _ ≤ (Fintype.card (Fin m) : ℝ) * (‖A‖ * ‖B‖) :=
          mul_le_mul_of_nonneg_left (Matrix.l2_opNorm_mul A B) (Nat.cast_nonneg _)
        _ = (Fintype.card (Fin m) : ℝ) * ‖B‖ * ‖A‖ := by ring

private noncomputable def matrixMulBothCLM_rl {k m n l : ℕ} (L : Matrix (Fin k) (Fin m) ℝ)
    (R : Matrix (Fin n) (Fin l) ℝ) : Matrix (Fin m) (Fin n) ℝ →L[ℝ] Matrix (Fin k) (Fin l) ℝ :=
  LinearMap.mkContinuous
    { toFun := fun A ↦ L * A * R
      map_add' := fun _ _ ↦ by simp only [Matrix.mul_add, Matrix.add_mul]
      map_smul' := fun _ _ ↦ by simp only [Matrix.mul_smul, Matrix.smul_mul, RingHom.id_apply] }
    (‖L‖ * ‖R‖) fun A ↦ calc ‖L * A * R‖ ≤ ‖L * A‖ * ‖R‖ := Matrix.l2_opNorm_mul _ _
      _ ≤ (‖L‖ * ‖A‖) * ‖R‖ := mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) (norm_nonneg _)
      _ = ‖L‖ * ‖R‖ * ‖A‖ := by ring

private lemma aemeasurable_matrix_of_entries_rl {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {m n : ℕ} {F : X → Matrix (Fin m) (Fin n) ℝ}
    (hF : ∀ i j, AEMeasurable (fun x ↦ F x i j) μ) : AEMeasurable F μ := by
  have hsum : (fun x ↦ ∑ i : Fin m, ∑ j : Fin n, F x i j • Matrix.single i j (1 : ℝ)) = F := by
    ext x i j; simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    rw [Finset.sum_eq_single i (fun _ _ ha ↦ Finset.sum_eq_zero fun _ _ ↦ by simp [ha])
        (fun h ↦ False.elim (h (Finset.mem_univ _))), Finset.sum_eq_single j
        (fun _ _ hb ↦ by simp [hb]) (fun h ↦ False.elim (h (Finset.mem_univ _)))]; simp
  rw [← hsum]
  exact Finset.univ.aemeasurable_fun_sum fun i _ ↦
    Finset.univ.aemeasurable_fun_sum fun j _ ↦ (hF i j).smul_const _

section

variable {d M : ℕ} (G : Matrix (Fin M) (Fin M) ℝ) (γ : ℝ)
  (ψ : EuclideanSpace ℝ (Fin d) → Fin M → ℝ)

/-- Ridge residual-Christoffel sampling density `K_{M,γ}(x) / d_eff^G(γ)`. -/
noncomputable def ridgeChristoffelDensity (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ridgeResidualChristoffel G γ ψ x / finiteEffectiveDim G γ

theorem ridgeChristoffelDensity_def (x : EuclideanSpace ℝ (Fin d)) :
    ridgeChristoffelDensity G γ ψ x =
      ridgeResidualChristoffel G γ ψ x / finiteEffectiveDim G γ := by rfl

/-- Ridge residual-Christoffel sampling measure `dp_γ = (K_{M,γ} / d_eff^G(γ)) dμ`. -/
noncomputable def ridgeChristoffelMeasure (μ : Measure (EuclideanSpace ℝ (Fin d))) :
    Measure (EuclideanSpace ℝ (Fin d)) :=
  μ.withDensity (fun x ↦ ENNReal.ofReal (ridgeChristoffelDensity G γ ψ x))

theorem ridgeChristoffelMeasure_def (μ : Measure (EuclideanSpace ℝ (Fin d))) :
    ridgeChristoffelMeasure G γ ψ μ =
      μ.withDensity (fun x ↦ ENNReal.ofReal (ridgeChristoffelDensity G γ ψ x)) := by rfl

/-- Inverse-ridge-Christoffel sampling weight `ω(x) = d_eff^G(γ) / (N K_{M,γ}(x))`
(guarded by `0` at `K_{M,γ}(x) = 0`). -/
noncomputable def ridgeChristoffelWeight (N : ℕ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  if ridgeResidualChristoffel G γ ψ x = 0 then 0
  else finiteEffectiveDim G γ / ((N : ℝ) * ridgeResidualChristoffel G γ ψ x)

theorem ridgeChristoffelWeight_def (N : ℕ) (x : EuclideanSpace ℝ (Fin d)) :
    ridgeChristoffelWeight G γ ψ N x =
      if ridgeResidualChristoffel G γ ψ x = 0 then 0
      else finiteEffectiveDim G γ / ((N : ℝ) * ridgeResidualChristoffel G γ ψ x) := by rfl

/-- I.i.d. `N`-sample ridge-Christoffel product measure `dp_γ^{⊗ N}`. -/
noncomputable def ridgeChristoffelSampleMeasure (μ : Measure (EuclideanSpace ℝ (Fin d)))
    (N : ℕ) : Measure (Fin N → EuclideanSpace ℝ (Fin d)) :=
  Measure.pi fun _ : Fin N ↦ ridgeChristoffelMeasure G γ ψ μ

theorem ridgeChristoffelSampleMeasure_def (μ : Measure (EuclideanSpace ℝ (Fin d))) (N : ℕ) :
    ridgeChristoffelSampleMeasure G γ ψ μ N =
      Measure.pi fun _ : Fin N ↦ ridgeChristoffelMeasure G γ ψ μ := by rfl

/-- Weighted ridge-whitened row outer product
`Y(x) = ω(x) (T_γ^⊤ ψ(x)) (T_γ^⊤ ψ(x))^⊤`. -/
noncomputable def ridgeWhitenedContribution (N : ℕ) (x : EuclideanSpace ℝ (Fin d)) :
    Matrix (Fin M) (Fin M) ℝ :=
  ridgeChristoffelWeight G γ ψ N x •
    Matrix.vecMulVec ((ridgeWhiteningMatrix G γ)ᵀ *ᵥ ψ x) ((ridgeWhiteningMatrix G γ)ᵀ *ᵥ ψ x)

theorem ridgeWhitenedContribution_def (N : ℕ) (x : EuclideanSpace ℝ (Fin d)) :
    ridgeWhitenedContribution G γ ψ N x =
      ridgeChristoffelWeight G γ ψ N x •
        Matrix.vecMulVec ((ridgeWhiteningMatrix G γ)ᵀ *ᵥ ψ x)
          ((ridgeWhiteningMatrix G γ)ᵀ *ᵥ ψ x) := by rfl

end

section

variable {d M N : ℕ} (ψ : EuclideanSpace ℝ (Fin d) → Fin M → ℝ)

/-- Weighted empirical unwhitened Gram `Ĝ = ∑ i, ω_i ψ(x_i) ψ(x_i)^⊤`. -/
def ridgeEmpiricalGram (pts : Fin N → EuclideanSpace ℝ (Fin d)) (ω : Fin N → ℝ) :
    Matrix (Fin M) (Fin M) ℝ :=
  ∑ i : Fin N, ω i • Matrix.vecMulVec (ψ (pts i)) (ψ (pts i))

theorem ridgeEmpiricalGram_def (pts : Fin N → EuclideanSpace ℝ (Fin d)) (ω : Fin N → ℝ) :
    ridgeEmpiricalGram ψ pts ω =
      ∑ i : Fin N, ω i • Matrix.vecMulVec (ψ (pts i)) (ψ (pts i)) := by rfl

@[simp, grind =]
theorem ridgeEmpiricalGram_apply (pts : Fin N → EuclideanSpace ℝ (Fin d)) (ω : Fin N → ℝ)
    (i j : Fin M) :
    ridgeEmpiricalGram ψ pts ω i j = ∑ k : Fin N, ω k * (ψ (pts k) i * ψ (pts k) j) := by
  simp [ridgeEmpiricalGram_def, Matrix.sum_apply, Matrix.vecMulVec_apply]

/-- Symmetry of `ridgeEmpiricalGram`. -/
theorem isSymm_ridgeEmpiricalGram (pts : Fin N → EuclideanSpace ℝ (Fin d)) (ω : Fin N → ℝ) :
    (ridgeEmpiricalGram ψ pts ω).IsSymm := by
  ext i j; simp [Matrix.transpose_apply, mul_comm]

/-- Positive semidefiniteness of `ridgeEmpiricalGram` when weights are nonnegative. -/
theorem posSemidef_ridgeEmpiricalGram (pts : Fin N → EuclideanSpace ℝ (Fin d)) {ω : Fin N → ℝ}
    (hω : ∀ i, 0 ≤ ω i) : (ridgeEmpiricalGram ψ pts ω).PosSemidef := by
  rw [ridgeEmpiricalGram_def]
  exact Matrix.posSemidef_sum _ fun i _ ↦ (Matrix.posSemidef_vecMulVec_self_star _).smul (hω i)

end

section

variable {d M N : ℕ} {G : Matrix (Fin M) (Fin M) ℝ} {γ : ℝ}

theorem ridgeChristoffelWeight_of_pos {ψ : EuclideanSpace ℝ (Fin d) → Fin M → ℝ}
    {x : EuclideanSpace ℝ (Fin d)} (hx : 0 < ridgeResidualChristoffel G γ ψ x) :
    ridgeChristoffelWeight G γ ψ N x =
      finiteEffectiveDim G γ / ((N : ℝ) * ridgeResidualChristoffel G γ ψ x) := by
  rw [ridgeChristoffelWeight_def, ite_eq_right_iff]; exact fun h ↦ False.elim (hx.ne' h)

@[simp, grind =]
theorem ridgeChristoffelWeight_of_eq_zero {ψ : EuclideanSpace ℝ (Fin d) → Fin M → ℝ}
    {x : EuclideanSpace ℝ (Fin d)} (hx : ridgeResidualChristoffel G γ ψ x = 0) :
    ridgeChristoffelWeight G γ ψ N x = 0 := by
  rw [ridgeChristoffelWeight_def, ite_eq_left_iff]; exact fun h ↦ False.elim (h hx)

end

section

variable {d M N : ℕ} {G : Matrix (Fin M) (Fin M) ℝ} (hG : G.PosSemidef) {γ : ℝ} (hγ : 0 < γ)
include hG hγ

theorem ridgeChristoffelDensity_nonneg (ψ : EuclideanSpace ℝ (Fin d) → Fin M → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : 0 ≤ ridgeChristoffelDensity G γ ψ x :=
  div_nonneg (ridgeResidualChristoffel_nonneg hG hγ ψ x) (finiteEffectiveDim_nonneg hG hγ)

theorem ridgeChristoffelWeight_nonneg (ψ : EuclideanSpace ℝ (Fin d) → Fin M → ℝ) (N : ℕ)
    (x : EuclideanSpace ℝ (Fin d)) : 0 ≤ ridgeChristoffelWeight G γ ψ N x := by
  rw [ridgeChristoffelWeight_def]
  split_ifs
  · exact le_rfl
  · exact div_nonneg (finiteEffectiveDim_nonneg hG hγ)
      (mul_nonneg (Nat.cast_nonneg N) (ridgeResidualChristoffel_nonneg hG hγ ψ x))

/-- `ridgeWhitenedContribution` is positive semidefinite for `G.PosSemidef` and `0 < γ`. -/
theorem posSemidef_ridgeWhitenedContribution (ψ : EuclideanSpace ℝ (Fin d) → Fin M → ℝ) (N : ℕ)
    (x : EuclideanSpace ℝ (Fin d)) :
    (ridgeWhitenedContribution G γ ψ N x).PosSemidef := by
  rw [ridgeWhitenedContribution_def]
  exact (Matrix.posSemidef_vecMulVec_self_star _).smul (ridgeChristoffelWeight_nonneg hG hγ ψ N x)

/-- `ridgeWhitenedContribution` is symmetric for `G.PosSemidef` and `0 < γ`. -/
theorem isSymm_ridgeWhitenedContribution (ψ : EuclideanSpace ℝ (Fin d) → Fin M → ℝ) (N : ℕ)
    (x : EuclideanSpace ℝ (Fin d)) :
    (ridgeWhitenedContribution G γ ψ N x).IsSymm := by
  simpa only [Matrix.IsSymm, Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
    using (posSemidef_ridgeWhitenedContribution hG hγ ψ N x).isHermitian

/-- Trace bound `tr(Y(x)) ≤ d_eff^G(γ) / N` everywhere. -/
theorem trace_ridgeWhitenedContribution_le (ψ : EuclideanSpace ℝ (Fin d) → Fin M → ℝ) (N : ℕ)
    (x : EuclideanSpace ℝ (Fin d)) :
    (ridgeWhitenedContribution G γ ψ N x).trace ≤ finiteEffectiveDim G γ / (N : ℝ) := by
  have hnorm : ((ridgeWhiteningMatrix G γ)ᵀ *ᵥ ψ x) ⬝ᵥ ((ridgeWhiteningMatrix G γ)ᵀ *ᵥ ψ x) =
      ridgeResidualChristoffel G γ ψ x := by
    rw [ridgeResidualChristoffel_eq_norm_sq hG hγ, EuclideanSpace.norm_sq_eq]
    simp [dotProduct, Real.norm_eq_abs, sq]
  have htr : (ridgeWhitenedContribution G γ ψ N x).trace =
      ridgeChristoffelWeight G γ ψ N x * ridgeResidualChristoffel G γ ψ x := by
    rw [ridgeWhitenedContribution_def, Matrix.trace_smul, smul_eq_mul, ← hnorm]
    congr 1
  rw [htr, ridgeChristoffelWeight_def]
  split_ifs with hKx
  · rw [zero_mul]; exact div_nonneg (finiteEffectiveDim_nonneg hG hγ) (Nat.cast_nonneg N)
  · by_cases hN : (N : ℝ) = 0
    · simp [hN]
    · exact (show finiteEffectiveDim G γ / ((N : ℝ) * ridgeResidualChristoffel G γ ψ x) *
        ridgeResidualChristoffel G γ ψ x = finiteEffectiveDim G γ / (N : ℝ) by
        field_simp [hN, hKx]).le

/-- Spectral-norm bound `‖Y(x)‖ ≤ d_eff^G(γ) / N` everywhere. -/
theorem l2_opNorm_ridgeWhitenedContribution_le (ψ : EuclideanSpace ℝ (Fin d) → Fin M → ℝ)
    (N : ℕ) (x : EuclideanSpace ℝ (Fin d)) :
    ‖ridgeWhitenedContribution G γ ψ N x‖ ≤ finiteEffectiveDim G γ / (N : ℝ) :=
  (posSemidef_ridgeWhitenedContribution hG hγ ψ N x).l2_opNorm_le_trace.trans
    (trace_ridgeWhitenedContribution_le hG hγ ψ N x)

/-- Loewner matrix bound `Y(x) ≤ (d_eff^G(γ) / N) • I_M`. -/
theorem ridgeWhitenedContribution_le_smul_one (ψ : EuclideanSpace ℝ (Fin d) → Fin M → ℝ) (N : ℕ)
    (x : EuclideanSpace ℝ (Fin d)) :
    ridgeWhitenedContribution G γ ψ N x ≤
      (finiteEffectiveDim G γ / (N : ℝ)) • (1 : Matrix (Fin M) (Fin M) ℝ) :=
  loewner_le_smul_one_of_psd_norm_le (posSemidef_ridgeWhitenedContribution hG hγ ψ N x)
    (l2_opNorm_ridgeWhitenedContribution_le hG hγ ψ N x)

/-- Exact idempotency scaling `Y(x)^2 = (d_eff^G(γ) / N) • Y(x)` when `1 ≤ N`. -/
theorem ridgeWhitenedContribution_sq_eq (ψ : EuclideanSpace ℝ (Fin d) → Fin M → ℝ)
    (hN : 1 ≤ N) (x : EuclideanSpace ℝ (Fin d)) :
    ridgeWhitenedContribution G γ ψ N x ^ 2 =
      (finiteEffectiveDim G γ / (N : ℝ)) • ridgeWhitenedContribution G γ ψ N x := by
  have hnorm : ((ridgeWhiteningMatrix G γ)ᵀ *ᵥ ψ x) ⬝ᵥ ((ridgeWhiteningMatrix G γ)ᵀ *ᵥ ψ x) =
      ridgeResidualChristoffel G γ ψ x := by
    rw [ridgeResidualChristoffel_eq_norm_sq hG hγ, EuclideanSpace.norm_sq_eq]
    simp [dotProduct, Real.norm_eq_abs, sq]
  rw [ridgeWhitenedContribution_def, sq, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    vecMulVec_mul_vecMulVec_rl, hnorm, smul_smul, smul_smul]
  by_cases hKx : ridgeResidualChristoffel G γ ψ x = 0
  · have hψ0 := (ridgeResidualChristoffel_eq_zero_iff hG hγ ψ x).mp hKx
    simp [hKx, hψ0]
  · have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [ridgeChristoffelWeight_of_pos ((ridgeResidualChristoffel_nonneg hG hγ ψ x).lt_of_ne' hKx)]
    congr 1; field_simp [hN0, hKx]

end

/-- Sum of `ridgeWhitenedContribution` equals `T_γ Ĝ T_γ`. -/
theorem sum_ridgeWhitenedContribution_eq {d M N : ℕ} (G : Matrix (Fin M) (Fin M) ℝ) (γ : ℝ)
    (ψ : EuclideanSpace ℝ (Fin d) → Fin M → ℝ) (pts : Fin N → EuclideanSpace ℝ (Fin d)) :
    ∑ i : Fin N, ridgeWhitenedContribution G γ ψ N (pts i) =
      ridgeWhiteningMatrix G γ *
        ridgeEmpiricalGram ψ pts (fun i ↦ ridgeChristoffelWeight G γ ψ N (pts i)) *
        ridgeWhiteningMatrix G γ := by
  simp_rw [ridgeWhitenedContribution_def, ridgeEmpiricalGram_def, Matrix.mul_sum, Matrix.sum_mul,
    Matrix.mul_smul, Matrix.smul_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [vecMulVec_transpose_mulVec_rl, (isSymm_ridgeWhiteningMatrix G γ).eq]

section IntegralsAndMeasure

variable {d M : ℕ}

/-- Under `L²(μ)` membership of `ψ`, `ridgeResidualChristoffel G γ ψ` is `μ`-integrable. -/
theorem integrable_ridgeResidualChristoffel (G : Matrix (Fin M) (Fin M) ℝ) (γ : ℝ)
    {ψ : EuclideanSpace ℝ (Fin d) → Fin M → ℝ} {μ : Measure (EuclideanSpace ℝ (Fin d))}
    (hψ : ∀ m : Fin M, MemLp (fun x ↦ ψ x m) 2 μ) :
    Integrable (fun x ↦ ridgeResidualChristoffel G γ ψ x) μ := by
  let B := (G + γ • (1 : Matrix (Fin M) (Fin M) ℝ))⁻¹
  have htr : (fun x ↦ ridgeResidualChristoffel G γ ψ x) =
      fun x ↦ matrixMulTraceCLM_rl B (Matrix.vecMulVec (ψ x) (ψ x)) := funext fun x ↦ by
    rw [ridgeResidualChristoffel_def]; exact (trace_vecMulVec_mul_rl (ψ x) B).symm
  rw [htr]
  exact (matrixMulTraceCLM_rl B).integrable_comp (integrable_vecMulVec_residual hψ)

/-- Under `L²(μ)` membership, `residualGram ψ μ ≠ 0`, and `γ > 0`, `ridgeChristoffelMeasure`
is a probability measure. -/
theorem isProbabilityMeasure_ridgeChristoffelMeasure
    {ψ : EuclideanSpace ℝ (Fin d) → Fin M → ℝ} {μ : Measure (EuclideanSpace ℝ (Fin d))}
    (hψ : ∀ m : Fin M, MemLp (fun x ↦ ψ x m) 2 μ) (hG0 : residualGram ψ μ ≠ 0)
    {γ : ℝ} (hγ : 0 < γ) :
    IsProbabilityMeasure (ridgeChristoffelMeasure (residualGram ψ μ) γ ψ μ) := by
  let G := residualGram ψ μ
  have hG := posSemidef_residualGram hψ
  have hdeff := finiteEffectiveDim_pos_of_ne_zero hG hG0 hγ
  refine ⟨?_⟩
  rw [ridgeChristoffelMeasure_def]
  simp_rw [ridgeChristoffelDensity_def]
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal
      ((integrable_ridgeResidualChristoffel G γ hψ).div_const _)
      (ae_of_all _ fun x ↦ div_nonneg (ridgeResidualChristoffel_nonneg hG hγ ψ x) hdeff.le),
    integral_div, integral_ridgeResidualChristoffel hψ γ, div_self hdeff.ne', ENNReal.ofReal_one]

/-- Under `L²(μ)` membership, `residualGram ψ μ ≠ 0`, and `γ > 0`,
`ridgeChristoffelSampleMeasure` is a probability measure. -/
theorem isProbabilityMeasure_ridgeChristoffelSampleMeasure
    {ψ : EuclideanSpace ℝ (Fin d) → Fin M → ℝ} {μ : Measure (EuclideanSpace ℝ (Fin d))}
    (hψ : ∀ m : Fin M, MemLp (fun x ↦ ψ x m) 2 μ) (hG0 : residualGram ψ μ ≠ 0)
    {γ : ℝ} (hγ : 0 < γ) (N : ℕ) :
    IsProbabilityMeasure (ridgeChristoffelSampleMeasure (residualGram ψ μ) γ ψ μ N) := by
  have := isProbabilityMeasure_ridgeChristoffelMeasure hψ hG0 hγ
  rw [ridgeChristoffelSampleMeasure_def]; infer_instance

/-- `AEMeasurable` for `ridgeWhitenedContribution` under `ridgeChristoffelMeasure`. -/
theorem aemeasurable_ridgeWhitenedContribution (G : Matrix (Fin M) (Fin M) ℝ) (γ : ℝ)
    {ψ : EuclideanSpace ℝ (Fin d) → Fin M → ℝ} {μ : Measure (EuclideanSpace ℝ (Fin d))}
    (hψ : ∀ m : Fin M, MemLp (fun x ↦ ψ x m) 2 μ) (N : ℕ) :
    AEMeasurable (ridgeWhitenedContribution G γ ψ N) (ridgeChristoffelMeasure G γ ψ μ) := by
  have hm_w (i : Fin M) : AEMeasurable (fun x ↦ ((ridgeWhiteningMatrix G γ)ᵀ *ᵥ ψ x) i) μ := by
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply]
    exact (memLp_finsetSum _ fun m _ ↦ (hψ m).const_mul _).aestronglyMeasurable.aemeasurable
  have hm_K := (integrable_ridgeResidualChristoffel G γ hψ).aestronglyMeasurable.aemeasurable
  have hm_wt : AEMeasurable (ridgeChristoffelWeight G γ ψ N) μ :=
    (Measurable.ite (measurable_id (measurableSet_singleton (0 : ℝ))) measurable_const
      (measurable_const.div (measurable_const.mul measurable_id))).comp_aemeasurable hm_K
  rw [ridgeChristoffelMeasure_def]
  exact (aemeasurable_matrix_of_entries_rl fun i j ↦ by
    simp only [ridgeWhitenedContribution_def, Matrix.smul_apply, smul_eq_mul,
      Matrix.vecMulVec_apply]
    exact hm_wt.mul ((hm_w i).mul (hm_w j))).mono_ac (withDensity_absolutelyContinuous _ _)

/-- Unbiasedness of each ridge row operator:
`∫ x, Y(x) dp_γ = N⁻¹ • C_γ` under `L²(μ)` regularity, `G ≠ 0`, `γ > 0`, and `1 ≤ N`. -/
theorem integral_ridgeWhitenedContribution {N : ℕ}
    {ψ : EuclideanSpace ℝ (Fin d) → Fin M → ℝ} {μ : Measure (EuclideanSpace ℝ (Fin d))}
    (hψ : ∀ m : Fin M, MemLp (fun x ↦ ψ x m) 2 μ) (hG0 : residualGram ψ μ ≠ 0)
    {γ : ℝ} (hγ : 0 < γ) (hN : 1 ≤ N) :
    ∫ x, ridgeWhitenedContribution (residualGram ψ μ) γ ψ N x
        ∂(ridgeChristoffelMeasure (residualGram ψ μ) γ ψ μ) =
      ((N : ℝ)⁻¹) • ridgeWhitenedGram (residualGram ψ μ) γ := by
  let G := residualGram ψ μ
  let T := ridgeWhiteningMatrix G γ
  have hG := posSemidef_residualGram hψ
  have hdeff := finiteEffectiveDim_pos_of_ne_zero hG hG0 hγ
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hm_dens : AEMeasurable (fun x ↦ ENNReal.ofReal (ridgeChristoffelDensity G γ ψ x)) μ :=
    ((integrable_ridgeResidualChristoffel G γ hψ).aestronglyMeasurable.aemeasurable.div_const
      _).ennreal_ofReal
  rw [ridgeChristoffelMeasure_def, integral_withDensity_eq_integral_toReal_smul₀ hm_dens
    (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  have hpt (x : EuclideanSpace ℝ (Fin d)) :
      (ENNReal.ofReal (ridgeChristoffelDensity G γ ψ x)).toReal •
          ridgeWhitenedContribution G γ ψ N x =
        ((N : ℝ)⁻¹) • (T * Matrix.vecMulVec (ψ x) (ψ x) * T) := by
    rw [ENNReal.toReal_ofReal (ridgeChristoffelDensity_nonneg hG hγ ψ x),
      ridgeWhitenedContribution_def, smul_smul, vecMulVec_transpose_mulVec_rl,
      (isSymm_ridgeWhiteningMatrix G γ).eq]
    by_cases hKx : ridgeResidualChristoffel G γ ψ x = 0
    · have hψ0 := (ridgeResidualChristoffel_eq_zero_iff hG hγ ψ x).mp hKx
      simp [hψ0, Matrix.vecMulVec_zero]
    · rw [ridgeChristoffelDensity_def,
        ridgeChristoffelWeight_of_pos ((ridgeResidualChristoffel_nonneg hG hγ ψ x).lt_of_ne' hKx)]
      congr 1; simp only [G] at hKx ⊢; field_simp [hdeff.ne', hN0, hKx]
  rw [integral_congr_ae (ae_of_all _ hpt), integral_smul]
  congr 1
  simp_rw [show ∀ x, T * Matrix.vecMulVec (ψ x) (ψ x) * T =
      matrixMulBothCLM_rl T T (Matrix.vecMulVec (ψ x) (ψ x)) from fun _ ↦ rfl]
  rw [(matrixMulBothCLM_rl T T).integral_comp_comm (integrable_vecMulVec_residual hψ),
    ← residualGram_def]
  rfl

end IntegralsAndMeasure

end RidgeSamplingLaw

end Papers.arxiv_2607_13382
