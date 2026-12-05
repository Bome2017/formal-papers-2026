module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gerhard Schindl, "On convolved weight
   matrices and local solvability with controlled loss of regularity", arXiv:2607.28112,
   https://arxiv.org/abs/2607.28112. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_28112.MixedOregular

/-!
# Convolved Weight Matrices and Ultradifferentiable Space Identifications

Formalizes under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):
- Section 3.2 main results: `Theorem \ref{convolvedmatrixthm}`,
  `Corollary \ref{convolvedmatrixthmcor}`, `Corollary \ref{convolvedmatrixthmcor1}`
  (including `(ω₁)`-free Legendre–Fenchel bounds), and
  `Remark \ref{convolvedmatrixthmcorrem}` for both `ℰ_{[·]}(U)` and `𝒟_{[·]}(U)`.

## Source correspondence & errata

- `Convolvedweights.tex`: Section 3.2.
- Errata: None.
-/

public section

namespace Papers.arxiv_2607_28112

open Filter Finset Function Set TopologicalSpace
open scoped NNReal Topology

noncomputable section ConvolvedMatrixImpl

private lemma constWeightMatrix_eq (ω : ℝ → ℝ) (ι : ℝ) : constWeightMatrix ω ι = ω := by
  ext t; exact constWeightMatrix_apply ω ι t

private lemma cle_trans_symm_val {A B C D : Type*} [AddCommGroup A] [Module ℂ A]
    [TopologicalSpace A] [AddCommGroup B] [Module ℂ B] [TopologicalSpace B]
    [AddCommGroup C] [Module ℂ C] [TopologicalSpace C]
    {e₁ : A ≃L[ℂ] B} {e₂ : B ≃L[ℂ] C}
    {valA : A → D} {valB : B → D} {valC : C → D}
    (h₁ : ∀ x : B, valA (e₁.symm x) = valB x) (h₂ : ∀ y : C, valB (e₂.symm y) = valC y)
    (f : C) : valA ((e₁.trans e₂).symm f) = valC f :=
  (h₁ (e₂.symm f)).trans (h₂ f)

/-! ### Section 3: Convolved Matrix Equivalences -/

/-- Antitonicity of associated weight functions along a standard log-convex matrix. -/
theorem assocFun1D_matrix_antitone {W : ℝ → ℕ → ℝ} (hW : IsStdLCMatrix W)
    {ι ι₁ : ℝ} (hι : 0 < ι) (hι₁ : ι ≤ ι₁) (t : ℝ) :
    assocFun1D (W ι₁) t ≤ assocFun1D (W ι) t := by
  have hWc := isStdLCMatrix_iff.mp hW; have hι' : 0 < ι₁ := lt_of_lt_of_le hι hι₁
  have h0 : isotropicLift (d := 1) (W ι) 0 = isotropicLift (d := 1) (W ι₁) 0 := by
    simp [isotropicLift_apply, (isNormalized1D_iff.mp (isLCSeq_iff.mp (hWc.2 ι hι)).2.1).1,
      (isNormalized1D_iff.mp (isLCSeq_iff.mp (hWc.2 ι₁ hι')).2.1).1]
  rw [assocFun1D_def, assocFun1D_def]
  exact assocFun_le_of_le (isWeightSeq_isotropicLift_iff.mpr (hW.isWeightSeq1D hι))
    (isPosSeq_isotropicLift_iff.mpr (isWeightSeq1D_iff.mp (hW.isWeightSeq1D hι')).1)
    (fun α ↦ by simpa [isotropicLift_apply] using (isWeightMatrix1D_iff.mp hWc.1).2 hι hι₁ α.degree)
    h0 _

private lemma weightFunLe_add {σ₁ σ₂ τ₁ τ₂ : ℝ → ℝ}
    (hσ1 : ∀ᶠ t in atTop, 0 ≤ σ₁ t) (hσ2 : ∀ᶠ t in atTop, 0 ≤ σ₂ t)
    (h1 : WeightFunLe σ₁ τ₁) (h2 : WeightFunLe σ₂ τ₂) : WeightFunLe (σ₁ + σ₂) (τ₁ + τ₂) := by
  obtain ⟨C₁, hC₁, hev₁⟩ := weightFunLe_iff.mp h1
  obtain ⟨C₂, hC₂, hev₂⟩ := weightFunLe_iff.mp h2
  refine weightFunLe_iff.mpr ⟨max C₁ C₂, le_trans hC₁ (le_max_left _ _),
    (hev₁.and (hev₂.and (hσ1.and hσ2))).mono fun t ⟨ht₁, ht₂, hs₁, hs₂⟩ ↦ ?_⟩
  change τ₁ t + τ₂ t ≤ max C₁ C₂ * (σ₁ t + σ₂ t); nlinarith [le_max_left C₁ C₂, le_max_right C₁ C₂]

private lemma weightFunEquiv_add {σ₁ σ₂ τ₁ τ₂ : ℝ → ℝ}
    (hσ1 : ∀ᶠ t in atTop, 0 ≤ σ₁ t) (hσ2 : ∀ᶠ t in atTop, 0 ≤ σ₂ t)
    (hτ1 : ∀ᶠ t in atTop, 0 ≤ τ₁ t) (hτ2 : ∀ᶠ t in atTop, 0 ≤ τ₂ t)
    (h1 : WeightFunEquiv σ₁ τ₁) (h2 : WeightFunEquiv σ₂ τ₂) :
    WeightFunEquiv (σ₁ + σ₂) (τ₁ + τ₂) :=
  weightFunEquiv_iff.mpr ⟨weightFunLe_add hσ1 hσ2 (weightFunEquiv_iff.mp h1).1
    (weightFunEquiv_iff.mp h2).1, weightFunLe_add hτ1 hτ2 (weightFunEquiv_iff.mp h1).2
    (weightFunEquiv_iff.mp h2).2⟩

private lemma weightFunEquiv_convolveMatrix1D_const {M N : ℝ → ℕ → ℝ}
    (hM : IsStdLCMatrix M) (hN : IsStdLCMatrix N)
    (heqM : ∀ ι > 0, ∀ ι₁ > 0, WeightFunEquiv (assocFun1D (M ι)) (assocFun1D (M ι₁)))
    (heqN : ∀ ι > 0, ∀ ι₁ > 0, WeightFunEquiv (assocFun1D (N ι)) (assocFun1D (N ι₁)))
    {ι ι₁ : ℝ} (hι : 0 < ι) (hι₁ : 0 < ι₁) :
    WeightFunEquiv (assocFun1D (convolveMatrix1D M N ι₁))
      (assocFun1D (convolveMatrix1D M N ι)) := by
  rw [convolveMatrix1D_def, convolveMatrix1D_def]
  exact WeightFunEquiv.convolveSeq1D (hM.isWeightSeq1D hι₁) (hN.isWeightSeq1D hι₁)
    (hM.isWeightSeq1D hι) (hN.isWeightSeq1D hι) (heqM ι₁ hι₁ ι hι) (heqN ι₁ hι₁ ι hι)

private lemma weightFunEquiv_convolveMatrix1D_add {M N : ℝ → ℕ → ℝ}
    (hM : IsStdLCMatrix M) (hN : IsStdLCMatrix N) {ι : ℝ} (hι : 0 < ι) :
    WeightFunEquiv (assocFun1D (convolveMatrix1D M N ι)) (assocFun1D (M ι) + assocFun1D (N ι)) :=
  (funext fun t ↦ assocFun1D_convolveMatrix1D_eq_add
    (fun _ h ↦ hM.isWeightSeq1D h) (fun _ h ↦ hN.isWeightSeq1D h) hι t) ▸ weightFunEquiv_refl _

private lemma hasOmega1_bmt_assocFun1D {ω : ℝ → ℝ} (hω : IsBMTWeight ω) (hω1 : HasOmega1 ω)
    {ℓ : ℝ} (hℓ : 0 < ℓ) : WeightFunLe (assocFun1D (bmtMatrixWeight ω ℓ))
      (fun t ↦ assocFun1D (bmtMatrixWeight ω ℓ) (2 * t)) :=
  weightFunLe_iff.mpr ((hasOmega1_iff_eventually_le (hasOmega0_assocFun1D
    (isLCSeq_bmtMatrixWeight hω hℓ))).mp ((weightFunEquiv_bmtMatrixWeight_assocFun1D hω
      hℓ).hasOmega1
      (fun _ _ ↦ assocFun1D_nonneg _ _) (assocFun1D_monoOn_Ici
        (isWeightSeq1D_bmtMatrixWeight hω hℓ)) hω.hasOmega0.tendsto_atTop hω1))

private lemma bmt_const_equiv {ω : ℝ → ℝ} (hω : IsBMTWeight ω) : ∀ ι > 0, ∀ ι₁ > 0,
    WeightFunEquiv (assocFun1D (bmtMatrixWeight ω ι)) (assocFun1D (bmtMatrixWeight ω ι₁)) :=
  fun _ hι _ hι₁ ↦ (weightFunEquiv_bmtMatrixWeight_assocFun1D hω hι).symm.trans
    (weightFunEquiv_bmtMatrixWeight_assocFun1D hω hι₁)

private lemma weightFunEquiv_convolveBMT_assoc {σ τ : ℝ → ℝ} (hσ : IsBMTWeight σ)
    (hτ : IsBMTWeight τ) {ι ℓ₁ ℓ₂ : ℝ} (hι : 0 < ι) (hℓ₁ : 0 < ℓ₁) (hℓ₂ : 0 < ℓ₂) :
    WeightFunEquiv (assocFun1D (convolveMatrix1D (bmtMatrixWeight σ) (bmtMatrixWeight τ) ι))
      (assocFun1D (convolveSeq1D (bmtMatrixWeight σ ℓ₁) (bmtMatrixWeight τ ℓ₂))) := by
  rw [convolveMatrix1D_def]
  exact WeightFunEquiv.convolveSeq1D (isWeightSeq1D_bmtMatrixWeight hσ hι)
    (isWeightSeq1D_bmtMatrixWeight hτ hι) (isWeightSeq1D_bmtMatrixWeight hσ hℓ₁)
    (isWeightSeq1D_bmtMatrixWeight hτ hℓ₂) (bmt_const_equiv hσ _ hι _ hℓ₁)
    (bmt_const_equiv hτ _ hι _ hℓ₂)

private lemma weightFunEquiv_convolveBMT_sum {σ τ : ℝ → ℝ} (hσ : IsBMTWeight σ)
    (hτ : IsBMTWeight τ) {ι : ℝ} (hι : 0 < ι) :
    WeightFunEquiv (assocFun1D (convolveMatrix1D (bmtMatrixWeight σ) (bmtMatrixWeight τ) ι))
      (σ + τ) :=
  (weightFunEquiv_convolveMatrix1D_add (isStdLCMatrix_bmtMatrixWeight hσ)
    (isStdLCMatrix_bmtMatrixWeight hτ) hι).trans
    (weightFunEquiv_add (Eventually.of_forall fun _ ↦ assocFun1D_nonneg _ _)
      (Eventually.of_forall fun _ ↦ assocFun1D_nonneg _ _)
      ((eventually_ge_atTop 0).mono fun _ ht ↦ hσ.hasOmega0.nonneg ht)
      ((eventually_ge_atTop 0).mono fun _ ht ↦ hτ.hasOmega0.nonneg ht)
      (weightFunEquiv_bmtMatrixWeight_assocFun1D hσ hι).symm
      (weightFunEquiv_bmtMatrixWeight_assocFun1D hτ hι).symm)

private lemma weightFunEquiv_bmt_assoc_add {σ τ : ℝ → ℝ} (hσ : IsBMTWeight σ) (hτ : IsBMTWeight τ)
    {ℓ₁ ℓ₂ : ℝ} (hℓ₁ : 0 < ℓ₁) (hℓ₂ : 0 < ℓ₂) :
    WeightFunEquiv (assocFun1D (convolveSeq1D (bmtMatrixWeight σ ℓ₁) (bmtMatrixWeight τ ℓ₂)))
      (assocFun1D (bmtMatrixWeight σ ℓ₁) + assocFun1D (bmtMatrixWeight τ ℓ₂)) :=
  (funext fun t ↦ assocFun1D_convolveSeq1D (isWeightSeq1D_bmtMatrixWeight hσ hℓ₁)
    (isWeightSeq1D_bmtMatrixWeight hτ hℓ₂) t) ▸ weightFunEquiv_refl _

private lemma wfe_sum_assoc {σ τ : ℝ → ℝ} (hσ : IsBMTWeight σ) (hτ : IsBMTWeight τ)
    {ℓ₁ ℓ₂ : ℝ} (hℓ₁ : 0 < ℓ₁) (hℓ₂ : 0 < ℓ₂) : WeightFunEquiv (σ + τ)
      (assocFun1D (convolveSeq1D (bmtMatrixWeight σ ℓ₁) (bmtMatrixWeight τ ℓ₂))) :=
  (weightFunEquiv_convolveBMT_sum hσ hτ zero_lt_one).symm.trans
    (weightFunEquiv_convolveBMT_assoc hσ hτ zero_lt_one hℓ₁ hℓ₂)

private lemma isBMT_convolve {M N : ℝ → ℕ → ℝ} (hM : IsStdLCMatrix M) (hN : IsStdLCMatrix N)
    {ι : ℝ} (hι : 0 < ι) : IsBMTWeight (assocFun1D (convolveMatrix1D M N ι)) :=
  isBMTWeight_assocFun1D ((isStdLCMatrix_iff.mp (isStdLCMatrix_convolveMatrix1D hM hN)).2 ι hι)

private lemma isBMT_M_add_N {M N : ℝ → ℕ → ℝ} (hM : IsStdLCMatrix M) (hN : IsStdLCMatrix N)
    {ι : ℝ} (hι : 0 < ι) : IsBMTWeight (assocFun1D (M ι) + assocFun1D (N ι)) :=
  (isBMTWeight_assocFun1D ((isStdLCMatrix_iff.mp hM).2 ι hι)).add
    (isBMTWeight_assocFun1D ((isStdLCMatrix_iff.mp hN).2 ι hι))

private lemma isBMT_convolveBMT {σ τ : ℝ → ℝ} (hσ : IsBMTWeight σ) (hτ : IsBMTWeight τ)
    {ℓ₁ ℓ₂ : ℝ} (hℓ₁ : 0 < ℓ₁) (hℓ₂ : 0 < ℓ₂) :
    IsBMTWeight (assocFun1D (convolveSeq1D (bmtMatrixWeight σ ℓ₁) (bmtMatrixWeight τ ℓ₂))) :=
  isBMTWeight_assocFun1D
    (isLCSeq_convolveSeq1D (isLCSeq_bmtMatrixWeight hσ hℓ₁) (isLCSeq_bmtMatrixWeight hτ hℓ₂))

private lemma isBMT_assoc_add {σ τ : ℝ → ℝ} (hσ : IsBMTWeight σ) (hτ : IsBMTWeight τ)
    {ℓ₁ ℓ₂ : ℝ} (hℓ₁ : 0 < ℓ₁) (hℓ₂ : 0 < ℓ₂) :
    IsBMTWeight (assocFun1D (bmtMatrixWeight σ ℓ₁) + assocFun1D (bmtMatrixWeight τ ℓ₂)) :=
  (isBMTWeight_assocFun1D (isLCSeq_bmtMatrixWeight hσ hℓ₁)).add
    (isBMTWeight_assocFun1D (isLCSeq_bmtMatrixWeight hτ hℓ₂))

private lemma hasOmega1_add {σ τ : ℝ → ℝ} (hσ : IsBMTWeight σ) (hσ1 : HasOmega1 σ)
    (hτ : IsBMTWeight τ) (hτ1 : HasOmega1 τ) : HasOmega1 (σ + τ) :=
  hσ1.add hτ1 (fun _ ht ↦ hσ.hasOmega0.nonneg ht) (fun _ ht ↦ hτ.hasOmega0.nonneg ht)

private lemma omega6_convolve_step {m₁ m₂ n₁ n₂ : ℕ → ℝ} (hm₁ : IsWeightSeq1D m₁)
    (hn₁ : IsWeightSeq1D n₁) (hm₂ : IsWeightSeq1D m₂) (hn₂ : IsWeightSeq1D n₂)
    {H₁ H₂ : ℝ} (hH₁ : 1 ≤ H₁) (hH₂ : 1 ≤ H₂)
    (hb₁ : ∀ t ≥ 0, 2 * assocFun1D m₂ t ≤ assocFun1D m₁ (H₁ * t) + H₁)
    (hb₂ : ∀ t ≥ 0, 2 * assocFun1D n₂ t ≤ assocFun1D n₁ (H₂ * t) + H₂) :
    ∀ t ≥ 0, 2 * assocFun1D (convolveSeq1D m₂ n₂) t ≤
      assocFun1D (convolveSeq1D m₁ n₁) (2 * max H₁ H₂ * t) + 2 * max H₁ H₂ := fun t ht ↦ by
  rw [assocFun1D_convolveSeq1D hm₂ hn₂, assocFun1D_convolveSeq1D hm₁ hn₁]
  have hM : H₁ ≤ 2 * max H₁ H₂ := by linarith [le_max_left H₁ H₂]
  have hN : H₂ ≤ 2 * max H₁ H₂ := by linarith [le_max_right H₁ H₂]
  have hm := assocFun1D_monoOn_Ici hm₁ (mem_Ici.mpr (mul_nonneg (by linarith) ht))
    (mem_Ici.mpr (mul_nonneg (by linarith) ht)) (mul_le_mul_of_nonneg_right hM ht)
  have hn := assocFun1D_monoOn_Ici hn₁ (mem_Ici.mpr (mul_nonneg (by linarith) ht))
    (mem_Ici.mpr (mul_nonneg (by linarith) ht)) (mul_le_mul_of_nonneg_right hN ht)
  linarith [hb₁ t ht, hb₂ t ht, le_max_left H₁ H₂, le_max_right H₁ H₂]

/-- `Theorem \ref{convolvedmatrixthm}` (I)(b): Roumieu moderate growth of `M ⋆ N`. -/
theorem hasMatrixRoumieuMG1D_convolveMatrix1D {M N : ℝ → ℕ → ℝ} (hM : IsStdLCMatrix M)
    (hN : IsStdLCMatrix N) (hMmg : HasMatrixRoumieuMG1D M) (hNmg : HasMatrixRoumieuMG1D N) :
    HasMatrixRoumieuMG1D (convolveMatrix1D M N) := by
  rw [hasMatrixRoumieuMG1D_iff_omega6 (isStdLCMatrix_convolveMatrix1D hM hN),
    hasMatrixRoumieuOmega6_iff]
  rw [hasMatrixRoumieuMG1D_iff_omega6 hM, hasMatrixRoumieuOmega6_iff] at hMmg
  rw [hasMatrixRoumieuMG1D_iff_omega6 hN, hasMatrixRoumieuOmega6_iff] at hNmg
  intro ι hι
  obtain ⟨ι₁, hι₁, H₁, hH₁, hb₁⟩ := hMmg ι hι; obtain ⟨ι₂, hι₂, H₂, hH₂, hb₂⟩ := hNmg ι hι
  let ι' := max ι₁ ι₂; have hι' : 0 < ι' := lt_of_lt_of_le hι₁ (le_max_left _ _)
  refine ⟨ι', hι', 2 * max H₁ H₂, by linarith [le_max_left H₁ H₂], fun t ht ↦ ?_⟩
  rw [convolveMatrix1D_def, convolveMatrix1D_def]
  exact omega6_convolve_step (hM.isWeightSeq1D hι) (hN.isWeightSeq1D hι)
    (hM.isWeightSeq1D hι') (hN.isWeightSeq1D hι') hH₁ hH₂
    (fun s hs ↦ by linarith [hb₁ s hs, assocFun1D_matrix_antitone hM hι₁ (le_max_left ι₁ ι₂) s])
    (fun s hs ↦ by linarith [hb₂ s hs, assocFun1D_matrix_antitone hN hι₂ (le_max_right ι₁ ι₂) s])
    t ht

/-- `Theorem \ref{convolvedmatrixthm}` (I)(a): Roumieu `(W_{ω₁})` for `M ⋆ N`. -/
theorem hasMatrixRoumieuOmega1Var_convolveMatrix1D {M N : ℝ → ℕ → ℝ} (hM : IsStdLCMatrix M)
    (hN : IsStdLCMatrix N) (hM1 : HasMatrixRoumieuOmega1Var M)
    (hN1 : HasMatrixRoumieuOmega1Var N) : HasMatrixRoumieuOmega1Var (convolveMatrix1D M N) := by
  rw [hasMatrixRoumieuOmega1Var_iff_omega1 (isStdLCMatrix_convolveMatrix1D hM hN),
    hasMatrixRoumieuOmega1_iff]
  rw [hasMatrixRoumieuOmega1Var_iff_omega1 hM, hasMatrixRoumieuOmega1_iff] at hM1
  rw [hasMatrixRoumieuOmega1Var_iff_omega1 hN, hasMatrixRoumieuOmega1_iff] at hN1
  intro ι hι; obtain ⟨ι₁, hι₁, hleM⟩ := hM1 ι hι; obtain ⟨ι₂, hι₂, hleN⟩ := hN1 ι hι
  let ι' := max ι₁ ι₂; have hι' : 0 < ι' := lt_of_lt_of_le hι₁ (le_max_left _ _)
  refine ⟨ι', hι', ?_⟩; rw [convolveMatrix1D_def, convolveMatrix1D_def]
  exact weightFunLe_two_mul_convolveSeq1D (hM.isWeightSeq1D hι') (hN.isWeightSeq1D hι')
    (hM.isWeightSeq1D hι) (hN.isWeightSeq1D hι)
    (hleM.trans (weightFunLe_iff.mpr ⟨1, le_rfl, Eventually.of_forall fun t ↦ by
      simpa using assocFun1D_matrix_antitone hM hι₁ (le_max_left ι₁ ι₂) (2 * t)⟩))
    (hleN.trans (weightFunLe_iff.mpr ⟨1, le_rfl, Eventually.of_forall fun t ↦ by
      simpa using assocFun1D_matrix_antitone hN hι₂ (le_max_right ι₁ ι₂) (2 * t)⟩))

/-- `Theorem \ref{convolvedmatrixthm}` (I): `ℰ_{\{M\star N\}}(U) ≃L[ℂ] ℰ_{\{ω_{M\star N}\}}(U)`. -/
def ultradiffRoumieu_convolveMatrix1D_equiv {d : ℕ} {U : Opens (Fin d → ℝ)}
    {M N : ℝ → ℕ → ℝ} (hM : IsStdLCMatrix M) (hN : IsStdLCMatrix N)
    (hM1 : HasMatrixRoumieuOmega1Var M) (hMmg : HasMatrixRoumieuMG1D M)
    (hN1 : HasMatrixRoumieuOmega1Var N) (hNmg : HasMatrixRoumieuMG1D N) :
    UltradiffRoumieuSpace U (convolveMatrix1D M N) ≃L[ℂ]
      WeightFunMatrixRoumieuSpace U (fun ι ↦ assocFun1D (convolveMatrix1D M N ι)) :=
  ultradiffRoumieu_equiv_weightFunMatrix (isStdLCMatrix_convolveMatrix1D hM hN)
    (hasMatrixRoumieuOmega1Var_convolveMatrix1D hM hN hM1 hN1)
    (hasMatrixRoumieuMG1D_convolveMatrix1D hM hN hMmg hNmg)

@[simp, grind =] theorem ultradiffRoumieu_convolveMatrix1D_equiv_apply {d : ℕ}
    {U : Opens (Fin d → ℝ)} {M N : ℝ → ℕ → ℝ} (hM : IsStdLCMatrix M) (hN : IsStdLCMatrix N)
    (hM1 : HasMatrixRoumieuOmega1Var M) (hMmg : HasMatrixRoumieuMG1D M)
    (hN1 : HasMatrixRoumieuOmega1Var N) (hNmg : HasMatrixRoumieuMG1D N)
    (f : UltradiffRoumieuSpace U (convolveMatrix1D M N)) :
    (ultradiffRoumieu_convolveMatrix1D_equiv hM hN hM1 hMmg hN1 hNmg f).val = f.val :=
  ultradiffRoumieu_equiv_weightFunMatrix_apply _ _ _ f

@[simp, grind =] theorem ultradiffRoumieu_convolveMatrix1D_equiv_symm_apply {d : ℕ}
    {U : Opens (Fin d → ℝ)} {M N : ℝ → ℕ → ℝ} (hM : IsStdLCMatrix M) (hN : IsStdLCMatrix N)
    (hM1 : HasMatrixRoumieuOmega1Var M) (hMmg : HasMatrixRoumieuMG1D M)
    (hN1 : HasMatrixRoumieuOmega1Var N) (hNmg : HasMatrixRoumieuMG1D N)
    (f : WeightFunMatrixRoumieuSpace U (fun ι ↦ assocFun1D (convolveMatrix1D M N ι))) :
    ((ultradiffRoumieu_convolveMatrix1D_equiv hM hN hM1 hMmg hN1 hNmg).symm f).val = f.val :=
  ultradiffRoumieu_equiv_weightFunMatrix_symm_apply _ _ _ f

/-- `Theorem \ref{convolvedmatrixthm}` (II)(b): Beurling moderate growth of `M ⋆ N`. -/
theorem hasMatrixBeurlingMG1D_convolveMatrix1D {M N : ℝ → ℕ → ℝ} (hM : IsStdLCMatrix M)
    (hN : IsStdLCMatrix N) (hMmg : HasMatrixBeurlingMG1D M) (hNmg : HasMatrixBeurlingMG1D N) :
    HasMatrixBeurlingMG1D (convolveMatrix1D M N) := by
  rw [hasMatrixBeurlingMG1D_iff_omega6 (isStdLCMatrix_convolveMatrix1D hM hN),
    hasMatrixBeurlingOmega6_iff]
  rw [hasMatrixBeurlingMG1D_iff_omega6 hM, hasMatrixBeurlingOmega6_iff] at hMmg
  rw [hasMatrixBeurlingMG1D_iff_omega6 hN, hasMatrixBeurlingOmega6_iff] at hNmg
  intro ι hι; obtain ⟨ι₁, hι₁, H₁, hH₁, hb₁⟩ := hMmg ι hι
  obtain ⟨ι₂, hι₂, H₂, hH₂, hb₂⟩ := hNmg ι hι
  let ι' := min ι₁ ι₂; have hι' : 0 < ι' := lt_min hι₁ hι₂
  refine ⟨ι', hι', 2 * max H₁ H₂, by linarith [le_max_left H₁ H₂], fun t ht ↦ ?_⟩
  rw [convolveMatrix1D_def, convolveMatrix1D_def]
  exact omega6_convolve_step (hM.isWeightSeq1D hι') (hN.isWeightSeq1D hι')
    (hM.isWeightSeq1D hι) (hN.isWeightSeq1D hι) hH₁ hH₂
    (fun s hs ↦ by linarith [hb₁ s hs,
      assocFun1D_matrix_antitone hM hι' (min_le_left ι₁ ι₂) (H₁ * s)])
    (fun s hs ↦ by linarith [hb₂ s hs,
      assocFun1D_matrix_antitone hN hι' (min_le_right ι₁ ι₂) (H₂ * s)]) t ht

/-- `Theorem \ref{convolvedmatrixthm}` (II)(a): Beurling `(W_{ω₁})` for `M ⋆ N`. -/
theorem hasMatrixBeurlingOmega1Var_convolveMatrix1D {M N : ℝ → ℕ → ℝ} (hM : IsStdLCMatrix M)
    (hN : IsStdLCMatrix N) (hM1 : HasMatrixBeurlingOmega1Var M)
    (hN1 : HasMatrixBeurlingOmega1Var N) : HasMatrixBeurlingOmega1Var (convolveMatrix1D M N) := by
  rw [hasMatrixBeurlingOmega1Var_iff_omega1 (isStdLCMatrix_convolveMatrix1D hM hN),
    hasMatrixBeurlingOmega1_iff]
  rw [hasMatrixBeurlingOmega1Var_iff_omega1 hM, hasMatrixBeurlingOmega1_iff] at hM1
  rw [hasMatrixBeurlingOmega1Var_iff_omega1 hN, hasMatrixBeurlingOmega1_iff] at hN1
  intro ι hι; obtain ⟨ι₁, hι₁, hleM⟩ := hM1 ι hι; obtain ⟨ι₂, hι₂, hleN⟩ := hN1 ι hι
  let ι' := min ι₁ ι₂; have hι' : 0 < ι' := lt_min hι₁ hι₂
  refine ⟨ι', hι', ?_⟩; rw [convolveMatrix1D_def, convolveMatrix1D_def]
  exact weightFunLe_two_mul_convolveSeq1D (hM.isWeightSeq1D hι) (hN.isWeightSeq1D hι)
    (hM.isWeightSeq1D hι') (hN.isWeightSeq1D hι')
    ((weightFunLe_iff.mpr ⟨1, le_rfl, Eventually.of_forall fun t ↦ by
      simpa using assocFun1D_matrix_antitone hM hι' (min_le_left ι₁ ι₂) t⟩).trans hleM)
    ((weightFunLe_iff.mpr ⟨1, le_rfl, Eventually.of_forall fun t ↦ by
      simpa using assocFun1D_matrix_antitone hN hι' (min_le_right ι₁ ι₂) t⟩).trans hleN)

/-- `Theorem \ref{convolvedmatrixthm}` (II): `ℰ_{(M\star N)}(U) ≃L[ℂ] ℰ_{(ω_{M\star N})}(U)`. -/
def ultradiffBeurling_convolveMatrix1D_equiv {d : ℕ} {U : Opens (Fin d → ℝ)}
    {M N : ℝ → ℕ → ℝ} (hM : IsStdLCMatrix M) (hN : IsStdLCMatrix N)
    (hM1 : HasMatrixBeurlingOmega1Var M) (hMmg : HasMatrixBeurlingMG1D M)
    (hN1 : HasMatrixBeurlingOmega1Var N) (hNmg : HasMatrixBeurlingMG1D N) :
    UltradiffBeurlingSpace U (convolveMatrix1D M N) ≃L[ℂ]
      WeightFunMatrixBeurlingSpace U (fun ι ↦ assocFun1D (convolveMatrix1D M N ι)) :=
  ultradiffBeurling_equiv_weightFunMatrix (isStdLCMatrix_convolveMatrix1D hM hN)
    (hasMatrixBeurlingOmega1Var_convolveMatrix1D hM hN hM1 hN1)
    (hasMatrixBeurlingMG1D_convolveMatrix1D hM hN hMmg hNmg)

@[simp, grind =] theorem ultradiffBeurling_convolveMatrix1D_equiv_apply {d : ℕ}
    {U : Opens (Fin d → ℝ)} {M N : ℝ → ℕ → ℝ} (hM : IsStdLCMatrix M) (hN : IsStdLCMatrix N)
    (hM1 : HasMatrixBeurlingOmega1Var M) (hMmg : HasMatrixBeurlingMG1D M)
    (hN1 : HasMatrixBeurlingOmega1Var N) (hNmg : HasMatrixBeurlingMG1D N)
    (f : UltradiffBeurlingSpace U (convolveMatrix1D M N)) :
    (ultradiffBeurling_convolveMatrix1D_equiv hM hN hM1 hMmg hN1 hNmg f).val = f.val :=
  ultradiffBeurling_equiv_weightFunMatrix_apply _ _ _ f

@[simp, grind =] theorem ultradiffBeurling_convolveMatrix1D_equiv_symm_apply {d : ℕ}
    {U : Opens (Fin d → ℝ)} {M N : ℝ → ℕ → ℝ} (hM : IsStdLCMatrix M) (hN : IsStdLCMatrix N)
    (hM1 : HasMatrixBeurlingOmega1Var M) (hMmg : HasMatrixBeurlingMG1D M)
    (hN1 : HasMatrixBeurlingOmega1Var N) (hNmg : HasMatrixBeurlingMG1D N)
    (f : WeightFunMatrixBeurlingSpace U (fun ι ↦ assocFun1D (convolveMatrix1D M N ι))) :
    ((ultradiffBeurling_convolveMatrix1D_equiv hM hN hM1 hMmg hN1 hNmg).symm f).val = f.val :=
  ultradiffBeurling_equiv_weightFunMatrix_symm_apply _ _ _ f

/-- `Theorem \ref{convolvedmatrixthm}` supplement `\eqref{convolvedmatrixthmequextended}`
(Roumieu). -/
def ultradiffRoumieu_convolveMatrix1D_equiv_bmt {d : ℕ} {U : Opens (Fin d → ℝ)}
    {M N : ℝ → ℕ → ℝ} (hM : IsStdLCMatrix M) (hN : IsStdLCMatrix N)
    (hM1 : HasMatrixRoumieuOmega1Var M) (hMmg : HasMatrixRoumieuMG1D M)
    (hN1 : HasMatrixRoumieuOmega1Var N) (hNmg : HasMatrixRoumieuMG1D N)
    (heqM : ∀ ι > 0, ∀ ι₁ > 0, WeightFunEquiv (assocFun1D (M ι)) (assocFun1D (M ι₁)))
    (heqN : ∀ ι > 0, ∀ ι₁ > 0, WeightFunEquiv (assocFun1D (N ι)) (assocFun1D (N ι₁)))
    {ι : ℝ} (hι : 0 < ι) : UltradiffRoumieuSpace U (convolveMatrix1D M N) ≃L[ℂ]
      BMTWeightRoumieuSpace U (assocFun1D (convolveMatrix1D M N ι)) :=
  (ultradiffRoumieu_convolveMatrix1D_equiv hM hN hM1 hMmg hN1 hNmg).trans
    (weightFunMatrixRoumieu_equiv_of_pointwise_equiv (fun _ h ↦ isBMT_convolve hM hN h)
      (fun _ _ ↦ constWeightMatrix_eq _ _ ▸ isBMT_convolve hM hN hι)
      fun _ h ↦ constWeightMatrix_eq _ _ ▸
        weightFunEquiv_convolveMatrix1D_const hM hN heqM heqN hι h)

@[simp, grind =] theorem ultradiffRoumieu_convolveMatrix1D_equiv_bmt_apply {d : ℕ}
    {U : Opens (Fin d → ℝ)} {M N : ℝ → ℕ → ℝ} (hM : IsStdLCMatrix M) (hN : IsStdLCMatrix N)
    (hM1 : HasMatrixRoumieuOmega1Var M) (hMmg : HasMatrixRoumieuMG1D M)
    (hN1 : HasMatrixRoumieuOmega1Var N) (hNmg : HasMatrixRoumieuMG1D N)
    (heqM : ∀ ι > 0, ∀ ι₁ > 0, WeightFunEquiv (assocFun1D (M ι)) (assocFun1D (M ι₁)))
    (heqN : ∀ ι > 0, ∀ ι₁ > 0, WeightFunEquiv (assocFun1D (N ι)) (assocFun1D (N ι₁)))
    {ι : ℝ} (hι : 0 < ι) (f : UltradiffRoumieuSpace U (convolveMatrix1D M N)) :
    (ultradiffRoumieu_convolveMatrix1D_equiv_bmt
      hM hN hM1 hMmg hN1 hNmg heqM heqN hι f).val = f.val :=
  (weightFunMatrixRoumieu_equiv_of_pointwise_equiv_apply _ _ _ _).trans
    (ultradiffRoumieu_convolveMatrix1D_equiv_apply hM hN hM1 hMmg hN1 hNmg f)

@[simp, grind =] theorem ultradiffRoumieu_convolveMatrix1D_equiv_bmt_symm_apply {d : ℕ}
    {U : Opens (Fin d → ℝ)} {M N : ℝ → ℕ → ℝ} (hM : IsStdLCMatrix M) (hN : IsStdLCMatrix N)
    (hM1 : HasMatrixRoumieuOmega1Var M) (hMmg : HasMatrixRoumieuMG1D M)
    (hN1 : HasMatrixRoumieuOmega1Var N) (hNmg : HasMatrixRoumieuMG1D N)
    (heqM : ∀ ι > 0, ∀ ι₁ > 0, WeightFunEquiv (assocFun1D (M ι)) (assocFun1D (M ι₁)))
    (heqN : ∀ ι > 0, ∀ ι₁ > 0, WeightFunEquiv (assocFun1D (N ι)) (assocFun1D (N ι₁)))
    {ι : ℝ} (hι : 0 < ι) (f : BMTWeightRoumieuSpace U (assocFun1D (convolveMatrix1D M N ι))) :
    ((ultradiffRoumieu_convolveMatrix1D_equiv_bmt
      hM hN hM1 hMmg hN1 hNmg heqM heqN hι).symm f).val = f.val :=
  cle_trans_symm_val
    (ultradiffRoumieu_convolveMatrix1D_equiv_symm_apply hM hN hM1 hMmg hN1 hNmg)
    (weightFunMatrixRoumieu_equiv_of_pointwise_equiv_symm_apply _ _ _) f

/-- `Theorem \ref{convolvedmatrixthm}` additive form `\eqref{convolvedmatrixthmequextended}`
(Roumieu). -/
def ultradiffRoumieu_convolveMatrix1D_equiv_add {d : ℕ} {U : Opens (Fin d → ℝ)}
    {M N : ℝ → ℕ → ℝ} (hM : IsStdLCMatrix M) (hN : IsStdLCMatrix N)
    (hM1 : HasMatrixRoumieuOmega1Var M) (hMmg : HasMatrixRoumieuMG1D M)
    (hN1 : HasMatrixRoumieuOmega1Var N) (hNmg : HasMatrixRoumieuMG1D N)
    (heqM : ∀ ι > 0, ∀ ι₁ > 0, WeightFunEquiv (assocFun1D (M ι)) (assocFun1D (M ι₁)))
    (heqN : ∀ ι > 0, ∀ ι₁ > 0, WeightFunEquiv (assocFun1D (N ι)) (assocFun1D (N ι₁)))
    {ι : ℝ} (hι : 0 < ι) : UltradiffRoumieuSpace U (convolveMatrix1D M N) ≃L[ℂ]
      BMTWeightRoumieuSpace U (assocFun1D (M ι) + assocFun1D (N ι)) :=
  (ultradiffRoumieu_convolveMatrix1D_equiv_bmt hM hN hM1 hMmg hN1 hNmg heqM heqN hι).trans
    (bmtWeightRoumieu_equiv_of_weightFunEquiv (isBMT_convolve hM hN hι)
      (isBMT_M_add_N hM hN hι) (weightFunEquiv_convolveMatrix1D_add hM hN hι))

@[simp, grind =] theorem ultradiffRoumieu_convolveMatrix1D_equiv_add_apply {d : ℕ}
    {U : Opens (Fin d → ℝ)} {M N : ℝ → ℕ → ℝ} (hM : IsStdLCMatrix M) (hN : IsStdLCMatrix N)
    (hM1 : HasMatrixRoumieuOmega1Var M) (hMmg : HasMatrixRoumieuMG1D M)
    (hN1 : HasMatrixRoumieuOmega1Var N) (hNmg : HasMatrixRoumieuMG1D N)
    (heqM : ∀ ι > 0, ∀ ι₁ > 0, WeightFunEquiv (assocFun1D (M ι)) (assocFun1D (M ι₁)))
    (heqN : ∀ ι > 0, ∀ ι₁ > 0, WeightFunEquiv (assocFun1D (N ι)) (assocFun1D (N ι₁)))
    {ι : ℝ} (hι : 0 < ι) (f : UltradiffRoumieuSpace U (convolveMatrix1D M N)) :
    (ultradiffRoumieu_convolveMatrix1D_equiv_add
      hM hN hM1 hMmg hN1 hNmg heqM heqN hι f).val = f.val :=
  (bmtWeightRoumieu_equiv_of_weightFunEquiv_apply _ _ _ _).trans
    (ultradiffRoumieu_convolveMatrix1D_equiv_bmt_apply
      hM hN hM1 hMmg hN1 hNmg heqM heqN hι f)

@[simp, grind =] theorem ultradiffRoumieu_convolveMatrix1D_equiv_add_symm_apply {d : ℕ}
    {U : Opens (Fin d → ℝ)} {M N : ℝ → ℕ → ℝ} (hM : IsStdLCMatrix M) (hN : IsStdLCMatrix N)
    (hM1 : HasMatrixRoumieuOmega1Var M) (hMmg : HasMatrixRoumieuMG1D M)
    (hN1 : HasMatrixRoumieuOmega1Var N) (hNmg : HasMatrixRoumieuMG1D N)
    (heqM : ∀ ι > 0, ∀ ι₁ > 0, WeightFunEquiv (assocFun1D (M ι)) (assocFun1D (M ι₁)))
    (heqN : ∀ ι > 0, ∀ ι₁ > 0, WeightFunEquiv (assocFun1D (N ι)) (assocFun1D (N ι₁)))
    {ι : ℝ} (hι : 0 < ι) (f : BMTWeightRoumieuSpace U (assocFun1D (M ι) + assocFun1D (N ι))) :
    ((ultradiffRoumieu_convolveMatrix1D_equiv_add
      hM hN hM1 hMmg hN1 hNmg heqM heqN hι).symm f).val = f.val :=
  cle_trans_symm_val
    (ultradiffRoumieu_convolveMatrix1D_equiv_bmt_symm_apply hM hN hM1 hMmg hN1 hNmg heqM heqN hι)
    (bmtWeightRoumieu_equiv_of_weightFunEquiv_symm_apply _ _ _) f

/-- `Theorem \ref{convolvedmatrixthm}` supplement `\eqref{convolvedmatrixthmequextended}`
(Beurling). -/
def ultradiffBeurling_convolveMatrix1D_equiv_bmt {d : ℕ} {U : Opens (Fin d → ℝ)}
    {M N : ℝ → ℕ → ℝ} (hM : IsStdLCMatrix M) (hN : IsStdLCMatrix N)
    (hM1 : HasMatrixBeurlingOmega1Var M) (hMmg : HasMatrixBeurlingMG1D M)
    (hN1 : HasMatrixBeurlingOmega1Var N) (hNmg : HasMatrixBeurlingMG1D N)
    (heqM : ∀ ι > 0, ∀ ι₁ > 0, WeightFunEquiv (assocFun1D (M ι)) (assocFun1D (M ι₁)))
    (heqN : ∀ ι > 0, ∀ ι₁ > 0, WeightFunEquiv (assocFun1D (N ι)) (assocFun1D (N ι₁)))
    {ι : ℝ} (hι : 0 < ι) : UltradiffBeurlingSpace U (convolveMatrix1D M N) ≃L[ℂ]
      BMTWeightBeurlingSpace U (assocFun1D (convolveMatrix1D M N ι)) :=
  (ultradiffBeurling_convolveMatrix1D_equiv hM hN hM1 hMmg hN1 hNmg).trans
    (weightFunMatrixBeurling_equiv_of_pointwise_equiv (fun _ h ↦ isBMT_convolve hM hN h)
      (fun _ _ ↦ constWeightMatrix_eq _ _ ▸ isBMT_convolve hM hN hι)
      fun _ h ↦ constWeightMatrix_eq _ _ ▸
        weightFunEquiv_convolveMatrix1D_const hM hN heqM heqN hι h)

@[simp, grind =] theorem ultradiffBeurling_convolveMatrix1D_equiv_bmt_apply {d : ℕ}
    {U : Opens (Fin d → ℝ)} {M N : ℝ → ℕ → ℝ} (hM : IsStdLCMatrix M) (hN : IsStdLCMatrix N)
    (hM1 : HasMatrixBeurlingOmega1Var M) (hMmg : HasMatrixBeurlingMG1D M)
    (hN1 : HasMatrixBeurlingOmega1Var N) (hNmg : HasMatrixBeurlingMG1D N)
    (heqM : ∀ ι > 0, ∀ ι₁ > 0, WeightFunEquiv (assocFun1D (M ι)) (assocFun1D (M ι₁)))
    (heqN : ∀ ι > 0, ∀ ι₁ > 0, WeightFunEquiv (assocFun1D (N ι)) (assocFun1D (N ι₁)))
    {ι : ℝ} (hι : 0 < ι) (f : UltradiffBeurlingSpace U (convolveMatrix1D M N)) :
    (ultradiffBeurling_convolveMatrix1D_equiv_bmt
      hM hN hM1 hMmg hN1 hNmg heqM heqN hι f).val = f.val :=
  (weightFunMatrixBeurling_equiv_of_pointwise_equiv_apply _ _ _ _).trans
    (ultradiffBeurling_convolveMatrix1D_equiv_apply hM hN hM1 hMmg hN1 hNmg f)

@[simp, grind =] theorem ultradiffBeurling_convolveMatrix1D_equiv_bmt_symm_apply {d : ℕ}
    {U : Opens (Fin d → ℝ)} {M N : ℝ → ℕ → ℝ} (hM : IsStdLCMatrix M) (hN : IsStdLCMatrix N)
    (hM1 : HasMatrixBeurlingOmega1Var M) (hMmg : HasMatrixBeurlingMG1D M)
    (hN1 : HasMatrixBeurlingOmega1Var N) (hNmg : HasMatrixBeurlingMG1D N)
    (heqM : ∀ ι > 0, ∀ ι₁ > 0, WeightFunEquiv (assocFun1D (M ι)) (assocFun1D (M ι₁)))
    (heqN : ∀ ι > 0, ∀ ι₁ > 0, WeightFunEquiv (assocFun1D (N ι)) (assocFun1D (N ι₁)))
    {ι : ℝ} (hι : 0 < ι) (f : BMTWeightBeurlingSpace U (assocFun1D (convolveMatrix1D M N ι))) :
    ((ultradiffBeurling_convolveMatrix1D_equiv_bmt
      hM hN hM1 hMmg hN1 hNmg heqM heqN hι).symm f).val = f.val :=
  cle_trans_symm_val
    (ultradiffBeurling_convolveMatrix1D_equiv_symm_apply hM hN hM1 hMmg hN1 hNmg)
    (weightFunMatrixBeurling_equiv_of_pointwise_equiv_symm_apply _ _ _) f

/-- `Theorem \ref{convolvedmatrixthm}` additive form `\eqref{convolvedmatrixthmequextended}`
(Beurling). -/
def ultradiffBeurling_convolveMatrix1D_equiv_add {d : ℕ} {U : Opens (Fin d → ℝ)}
    {M N : ℝ → ℕ → ℝ} (hM : IsStdLCMatrix M) (hN : IsStdLCMatrix N)
    (hM1 : HasMatrixBeurlingOmega1Var M) (hMmg : HasMatrixBeurlingMG1D M)
    (hN1 : HasMatrixBeurlingOmega1Var N) (hNmg : HasMatrixBeurlingMG1D N)
    (heqM : ∀ ι > 0, ∀ ι₁ > 0, WeightFunEquiv (assocFun1D (M ι)) (assocFun1D (M ι₁)))
    (heqN : ∀ ι > 0, ∀ ι₁ > 0, WeightFunEquiv (assocFun1D (N ι)) (assocFun1D (N ι₁)))
    {ι : ℝ} (hι : 0 < ι) : UltradiffBeurlingSpace U (convolveMatrix1D M N) ≃L[ℂ]
      BMTWeightBeurlingSpace U (assocFun1D (M ι) + assocFun1D (N ι)) :=
  (ultradiffBeurling_convolveMatrix1D_equiv_bmt hM hN hM1 hMmg hN1 hNmg heqM heqN hι).trans
    (bmtWeightBeurling_equiv_of_weightFunEquiv (isBMT_convolve hM hN hι)
      (isBMT_M_add_N hM hN hι) (weightFunEquiv_convolveMatrix1D_add hM hN hι))

@[simp, grind =] theorem ultradiffBeurling_convolveMatrix1D_equiv_add_apply {d : ℕ}
    {U : Opens (Fin d → ℝ)} {M N : ℝ → ℕ → ℝ} (hM : IsStdLCMatrix M) (hN : IsStdLCMatrix N)
    (hM1 : HasMatrixBeurlingOmega1Var M) (hMmg : HasMatrixBeurlingMG1D M)
    (hN1 : HasMatrixBeurlingOmega1Var N) (hNmg : HasMatrixBeurlingMG1D N)
    (heqM : ∀ ι > 0, ∀ ι₁ > 0, WeightFunEquiv (assocFun1D (M ι)) (assocFun1D (M ι₁)))
    (heqN : ∀ ι > 0, ∀ ι₁ > 0, WeightFunEquiv (assocFun1D (N ι)) (assocFun1D (N ι₁)))
    {ι : ℝ} (hι : 0 < ι) (f : UltradiffBeurlingSpace U (convolveMatrix1D M N)) :
    (ultradiffBeurling_convolveMatrix1D_equiv_add
      hM hN hM1 hMmg hN1 hNmg heqM heqN hι f).val = f.val :=
  (bmtWeightBeurling_equiv_of_weightFunEquiv_apply _ _ _ _).trans
    (ultradiffBeurling_convolveMatrix1D_equiv_bmt_apply
      hM hN hM1 hMmg hN1 hNmg heqM heqN hι f)

@[simp, grind =] theorem ultradiffBeurling_convolveMatrix1D_equiv_add_symm_apply {d : ℕ}
    {U : Opens (Fin d → ℝ)} {M N : ℝ → ℕ → ℝ} (hM : IsStdLCMatrix M) (hN : IsStdLCMatrix N)
    (hM1 : HasMatrixBeurlingOmega1Var M) (hMmg : HasMatrixBeurlingMG1D M)
    (hN1 : HasMatrixBeurlingOmega1Var N) (hNmg : HasMatrixBeurlingMG1D N)
    (heqM : ∀ ι > 0, ∀ ι₁ > 0, WeightFunEquiv (assocFun1D (M ι)) (assocFun1D (M ι₁)))
    (heqN : ∀ ι > 0, ∀ ι₁ > 0, WeightFunEquiv (assocFun1D (N ι)) (assocFun1D (N ι₁)))
    {ι : ℝ} (hι : 0 < ι) (f : BMTWeightBeurlingSpace U (assocFun1D (M ι) + assocFun1D (N ι))) :
    ((ultradiffBeurling_convolveMatrix1D_equiv_add
      hM hN hM1 hMmg hN1 hNmg heqM heqN hι).symm f).val = f.val :=
  cle_trans_symm_val
    (ultradiffBeurling_convolveMatrix1D_equiv_bmt_symm_apply hM hN hM1 hMmg hN1 hNmg heqM heqN hι)
    (bmtWeightBeurling_equiv_of_weightFunEquiv_symm_apply _ _ _) f

/-- `(ω₁)` implies `HasMatrixRoumieuOmega1Var (bmtMatrixWeight ω)`. -/
theorem hasMatrixRoumieuOmega1Var_bmtMatrixWeight {ω : ℝ → ℝ} (hω : IsBMTWeight ω)
    (hω1 : HasOmega1 ω) : HasMatrixRoumieuOmega1Var (bmtMatrixWeight ω) :=
  (hasMatrixRoumieuOmega1Var_iff_omega1 (isStdLCMatrix_bmtMatrixWeight hω)).mpr
    (hasMatrixRoumieuOmega1_iff.mpr fun ι hι ↦ ⟨ι, hι, hasOmega1_bmt_assocFun1D hω hω1 hι⟩)

/-- `(ω₁)` implies `HasMatrixBeurlingOmega1Var (bmtMatrixWeight ω)`. -/
theorem hasMatrixBeurlingOmega1Var_bmtMatrixWeight {ω : ℝ → ℝ} (hω : IsBMTWeight ω)
    (hω1 : HasOmega1 ω) : HasMatrixBeurlingOmega1Var (bmtMatrixWeight ω) :=
  (hasMatrixBeurlingOmega1Var_iff_omega1 (isStdLCMatrix_bmtMatrixWeight hω)).mpr
    (hasMatrixBeurlingOmega1_iff.mpr fun ι hι ↦ ⟨ι, hι, hasOmega1_bmt_assocFun1D hω hω1 hι⟩)

/-- `Corollary \ref{convolvedmatrixthmcor}` (Roumieu, sum):
`ℰ_{\{M_σ ★ M_τ\}}(U) ≃L[ℂ] ℰ_{\{σ+τ\}}(U)`. -/
def ultradiffRoumieu_convolveBMT_equiv_sum {d : ℕ} {U : Opens (Fin d → ℝ)}
    {σ τ : ℝ → ℝ} (hσ : IsBMTWeight σ) (hσ1 : HasOmega1 σ) (hτ : IsBMTWeight τ)
    (hτ1 : HasOmega1 τ) :
    UltradiffRoumieuSpace U (convolveMatrix1D (bmtMatrixWeight σ) (bmtMatrixWeight τ)) ≃L[ℂ]
      BMTWeightRoumieuSpace U (σ + τ) :=
  (ultradiffRoumieu_convolveMatrix1D_equiv_bmt (isStdLCMatrix_bmtMatrixWeight hσ)
    (isStdLCMatrix_bmtMatrixWeight hτ) (hasMatrixRoumieuOmega1Var_bmtMatrixWeight hσ hσ1)
    (hasMatrixRoumieuMG1D_bmtMatrixWeight hσ) (hasMatrixRoumieuOmega1Var_bmtMatrixWeight hτ hτ1)
    (hasMatrixRoumieuMG1D_bmtMatrixWeight hτ) (bmt_const_equiv hσ) (bmt_const_equiv hτ)
    zero_lt_one).trans
    (bmtWeightRoumieu_equiv_of_weightFunEquiv
      (isBMT_convolve (isStdLCMatrix_bmtMatrixWeight hσ) (isStdLCMatrix_bmtMatrixWeight hτ)
        zero_lt_one) (hσ.add hτ) (weightFunEquiv_convolveBMT_sum hσ hτ zero_lt_one))

@[simp, grind =] theorem ultradiffRoumieu_convolveBMT_equiv_sum_apply {d : ℕ}
    {U : Opens (Fin d → ℝ)} {σ τ : ℝ → ℝ} (hσ : IsBMTWeight σ) (hσ1 : HasOmega1 σ)
    (hτ : IsBMTWeight τ) (hτ1 : HasOmega1 τ)
    (f : UltradiffRoumieuSpace U (convolveMatrix1D (bmtMatrixWeight σ) (bmtMatrixWeight τ))) :
    (ultradiffRoumieu_convolveBMT_equiv_sum hσ hσ1 hτ hτ1 f).val = f.val :=
  (bmtWeightRoumieu_equiv_of_weightFunEquiv_apply _ _ _ _).trans
    (ultradiffRoumieu_convolveMatrix1D_equiv_bmt_apply _ _ _ _ _ _ _ _ zero_lt_one f)

@[simp, grind =] theorem ultradiffRoumieu_convolveBMT_equiv_sum_symm_apply {d : ℕ}
    {U : Opens (Fin d → ℝ)} {σ τ : ℝ → ℝ} (hσ : IsBMTWeight σ) (hσ1 : HasOmega1 σ)
    (hτ : IsBMTWeight τ) (hτ1 : HasOmega1 τ) (f : BMTWeightRoumieuSpace U (σ + τ)) :
    ((ultradiffRoumieu_convolveBMT_equiv_sum hσ hσ1 hτ hτ1).symm f).val = f.val :=
  cle_trans_symm_val
    (ultradiffRoumieu_convolveMatrix1D_equiv_bmt_symm_apply _ _ _ _ _ _ _ _ zero_lt_one)
    (bmtWeightRoumieu_equiv_of_weightFunEquiv_symm_apply _ _ _) f

/-- `Corollary \ref{convolvedmatrixthmcor}` (Roumieu, assoc): equivalence with
`BMTWeightRoumieuSpace` of `ω_{S^{(ℓ₁)} ⋆ T^{(ℓ₂)}}`. -/
def ultradiffRoumieu_convolveBMT_equiv_assoc {d : ℕ} {U : Opens (Fin d → ℝ)}
    {σ τ : ℝ → ℝ} (hσ : IsBMTWeight σ) (hσ1 : HasOmega1 σ) (hτ : IsBMTWeight τ)
    (hτ1 : HasOmega1 τ) {ℓ₁ ℓ₂ : ℝ} (hℓ₁ : 0 < ℓ₁) (hℓ₂ : 0 < ℓ₂) :
    UltradiffRoumieuSpace U (convolveMatrix1D (bmtMatrixWeight σ) (bmtMatrixWeight τ)) ≃L[ℂ]
      BMTWeightRoumieuSpace U
        (assocFun1D (convolveSeq1D (bmtMatrixWeight σ ℓ₁) (bmtMatrixWeight τ ℓ₂))) :=
  (ultradiffRoumieu_convolveBMT_equiv_sum hσ hσ1 hτ hτ1).trans
    (bmtWeightRoumieu_equiv_of_weightFunEquiv (hσ.add hτ) (isBMT_convolveBMT hσ hτ hℓ₁ hℓ₂)
      (wfe_sum_assoc hσ hτ hℓ₁ hℓ₂))

@[simp, grind =] theorem ultradiffRoumieu_convolveBMT_equiv_assoc_apply {d : ℕ}
    {U : Opens (Fin d → ℝ)} {σ τ : ℝ → ℝ} (hσ : IsBMTWeight σ) (hσ1 : HasOmega1 σ)
    (hτ : IsBMTWeight τ) (hτ1 : HasOmega1 τ) {ℓ₁ ℓ₂ : ℝ} (hℓ₁ : 0 < ℓ₁) (hℓ₂ : 0 < ℓ₂)
    (f : UltradiffRoumieuSpace U (convolveMatrix1D (bmtMatrixWeight σ) (bmtMatrixWeight τ))) :
    (ultradiffRoumieu_convolveBMT_equiv_assoc hσ hσ1 hτ hτ1 hℓ₁ hℓ₂ f).val = f.val :=
  (bmtWeightRoumieu_equiv_of_weightFunEquiv_apply _ _ _ _).trans
    (ultradiffRoumieu_convolveBMT_equiv_sum_apply hσ hσ1 hτ hτ1 f)

@[simp, grind =] theorem ultradiffRoumieu_convolveBMT_equiv_assoc_symm_apply {d : ℕ}
    {U : Opens (Fin d → ℝ)} {σ τ : ℝ → ℝ} (hσ : IsBMTWeight σ) (hσ1 : HasOmega1 σ)
    (hτ : IsBMTWeight τ) (hτ1 : HasOmega1 τ) {ℓ₁ ℓ₂ : ℝ} (hℓ₁ : 0 < ℓ₁) (hℓ₂ : 0 < ℓ₂)
    (f : BMTWeightRoumieuSpace U
      (assocFun1D (convolveSeq1D (bmtMatrixWeight σ ℓ₁) (bmtMatrixWeight τ ℓ₂)))) :
    ((ultradiffRoumieu_convolveBMT_equiv_assoc hσ hσ1 hτ hτ1 hℓ₁ hℓ₂).symm f).val = f.val :=
  cle_trans_symm_val (ultradiffRoumieu_convolveBMT_equiv_sum_symm_apply hσ hσ1 hτ hτ1)
    (bmtWeightRoumieu_equiv_of_weightFunEquiv_symm_apply _ _ _) f

/-- `Corollary \ref{convolvedmatrixthmcor}` (Roumieu, assocAdd): equivalence with
`BMTWeightRoumieuSpace U (ω_{S^{(ℓ₁)}} + ω_{T^{(ℓ₂)}})`. -/
def ultradiffRoumieu_convolveBMT_equiv_assocAdd {d : ℕ} {U : Opens (Fin d → ℝ)}
    {σ τ : ℝ → ℝ} (hσ : IsBMTWeight σ) (hσ1 : HasOmega1 σ) (hτ : IsBMTWeight τ)
    (hτ1 : HasOmega1 τ) {ℓ₁ ℓ₂ : ℝ} (hℓ₁ : 0 < ℓ₁) (hℓ₂ : 0 < ℓ₂) :
    UltradiffRoumieuSpace U (convolveMatrix1D (bmtMatrixWeight σ) (bmtMatrixWeight τ)) ≃L[ℂ]
      BMTWeightRoumieuSpace U
        (assocFun1D (bmtMatrixWeight σ ℓ₁) + assocFun1D (bmtMatrixWeight τ ℓ₂)) :=
  (ultradiffRoumieu_convolveBMT_equiv_assoc hσ hσ1 hτ hτ1 hℓ₁ hℓ₂).trans
    (bmtWeightRoumieu_equiv_of_weightFunEquiv (isBMT_convolveBMT hσ hτ hℓ₁ hℓ₂)
      (isBMT_assoc_add hσ hτ hℓ₁ hℓ₂) (weightFunEquiv_bmt_assoc_add hσ hτ hℓ₁ hℓ₂))

@[simp, grind =] theorem ultradiffRoumieu_convolveBMT_equiv_assocAdd_apply {d : ℕ}
    {U : Opens (Fin d → ℝ)} {σ τ : ℝ → ℝ} (hσ : IsBMTWeight σ) (hσ1 : HasOmega1 σ)
    (hτ : IsBMTWeight τ) (hτ1 : HasOmega1 τ) {ℓ₁ ℓ₂ : ℝ} (hℓ₁ : 0 < ℓ₁) (hℓ₂ : 0 < ℓ₂)
    (f : UltradiffRoumieuSpace U (convolveMatrix1D (bmtMatrixWeight σ) (bmtMatrixWeight τ))) :
    (ultradiffRoumieu_convolveBMT_equiv_assocAdd hσ hσ1 hτ hτ1 hℓ₁ hℓ₂ f).val = f.val :=
  (bmtWeightRoumieu_equiv_of_weightFunEquiv_apply _ _ _ _).trans
    (ultradiffRoumieu_convolveBMT_equiv_assoc_apply hσ hσ1 hτ hτ1 hℓ₁ hℓ₂ f)

@[simp, grind =] theorem ultradiffRoumieu_convolveBMT_equiv_assocAdd_symm_apply {d : ℕ}
    {U : Opens (Fin d → ℝ)} {σ τ : ℝ → ℝ} (hσ : IsBMTWeight σ) (hσ1 : HasOmega1 σ)
    (hτ : IsBMTWeight τ) (hτ1 : HasOmega1 τ) {ℓ₁ ℓ₂ : ℝ} (hℓ₁ : 0 < ℓ₁) (hℓ₂ : 0 < ℓ₂)
    (f : BMTWeightRoumieuSpace U
      (assocFun1D (bmtMatrixWeight σ ℓ₁) + assocFun1D (bmtMatrixWeight τ ℓ₂))) :
    ((ultradiffRoumieu_convolveBMT_equiv_assocAdd hσ hσ1 hτ hτ1 hℓ₁ hℓ₂).symm f).val = f.val :=
  cle_trans_symm_val (ultradiffRoumieu_convolveBMT_equiv_assoc_symm_apply hσ hσ1 hτ hτ1 hℓ₁ hℓ₂)
    (bmtWeightRoumieu_equiv_of_weightFunEquiv_symm_apply _ _ _) f

/-- `Corollary \ref{convolvedmatrixthmcor}` (Roumieu, matrix):
`ℰ_{\{M_σ ★ M_τ\}}(U) ≃L[ℂ] ℰ_{\{M_{σ+τ}\}}(U)`. -/
def ultradiffRoumieu_convolveBMT_equiv_bmtSum {d : ℕ} {U : Opens (Fin d → ℝ)}
    {σ τ : ℝ → ℝ} (hσ : IsBMTWeight σ) (hσ1 : HasOmega1 σ) (hτ : IsBMTWeight τ)
    (hτ1 : HasOmega1 τ) :
    UltradiffRoumieuSpace U (convolveMatrix1D (bmtMatrixWeight σ) (bmtMatrixWeight τ)) ≃L[ℂ]
      UltradiffRoumieuSpace U (bmtMatrixWeight (σ + τ)) :=
  (ultradiffRoumieu_convolveBMT_equiv_sum hσ hσ1 hτ hτ1).trans
    (ultradiffRoumieu_bmtMatrixWeight_equiv (hσ.add hτ) (hasOmega1_add hσ hσ1 hτ hτ1)).symm

@[simp, grind =] theorem ultradiffRoumieu_convolveBMT_equiv_bmtSum_apply {d : ℕ}
    {U : Opens (Fin d → ℝ)} {σ τ : ℝ → ℝ} (hσ : IsBMTWeight σ) (hσ1 : HasOmega1 σ)
    (hτ : IsBMTWeight τ) (hτ1 : HasOmega1 τ)
    (f : UltradiffRoumieuSpace U (convolveMatrix1D (bmtMatrixWeight σ) (bmtMatrixWeight τ))) :
    (ultradiffRoumieu_convolveBMT_equiv_bmtSum hσ hσ1 hτ hτ1 f).val = f.val :=
  (ultradiffRoumieu_bmtMatrixWeight_equiv_symm_apply _ _ _).trans
    (ultradiffRoumieu_convolveBMT_equiv_sum_apply hσ hσ1 hτ hτ1 f)

@[simp, grind =] theorem ultradiffRoumieu_convolveBMT_equiv_bmtSum_symm_apply {d : ℕ}
    {U : Opens (Fin d → ℝ)} {σ τ : ℝ → ℝ} (hσ : IsBMTWeight σ) (hσ1 : HasOmega1 σ)
    (hτ : IsBMTWeight τ) (hτ1 : HasOmega1 τ)
    (f : UltradiffRoumieuSpace U (bmtMatrixWeight (σ + τ))) :
    ((ultradiffRoumieu_convolveBMT_equiv_bmtSum hσ hσ1 hτ hτ1).symm f).val = f.val :=
  cle_trans_symm_val (ultradiffRoumieu_convolveBMT_equiv_sum_symm_apply hσ hσ1 hτ hτ1)
    (ultradiffRoumieu_bmtMatrixWeight_equiv_apply _ _) f

/-- `Corollary \ref{convolvedmatrixthmcor}` (Beurling, sum):
`ℰ_{(M_σ ★ M_τ)}(U) ≃L[ℂ] ℰ_{(σ+τ)}(U)`. -/
def ultradiffBeurling_convolveBMT_equiv_sum {d : ℕ} {U : Opens (Fin d → ℝ)}
    {σ τ : ℝ → ℝ} (hσ : IsBMTWeight σ) (hσ1 : HasOmega1 σ) (hτ : IsBMTWeight τ)
    (hτ1 : HasOmega1 τ) :
    UltradiffBeurlingSpace U (convolveMatrix1D (bmtMatrixWeight σ) (bmtMatrixWeight τ)) ≃L[ℂ]
      BMTWeightBeurlingSpace U (σ + τ) :=
  (ultradiffBeurling_convolveMatrix1D_equiv_bmt (isStdLCMatrix_bmtMatrixWeight hσ)
    (isStdLCMatrix_bmtMatrixWeight hτ) (hasMatrixBeurlingOmega1Var_bmtMatrixWeight hσ hσ1)
    (hasMatrixBeurlingMG1D_bmtMatrixWeight hσ) (hasMatrixBeurlingOmega1Var_bmtMatrixWeight hτ hτ1)
    (hasMatrixBeurlingMG1D_bmtMatrixWeight hτ) (bmt_const_equiv hσ) (bmt_const_equiv hτ)
    zero_lt_one).trans
    (bmtWeightBeurling_equiv_of_weightFunEquiv
      (isBMT_convolve (isStdLCMatrix_bmtMatrixWeight hσ) (isStdLCMatrix_bmtMatrixWeight hτ)
        zero_lt_one) (hσ.add hτ) (weightFunEquiv_convolveBMT_sum hσ hτ zero_lt_one))

@[simp, grind =] theorem ultradiffBeurling_convolveBMT_equiv_sum_apply {d : ℕ}
    {U : Opens (Fin d → ℝ)} {σ τ : ℝ → ℝ} (hσ : IsBMTWeight σ) (hσ1 : HasOmega1 σ)
    (hτ : IsBMTWeight τ) (hτ1 : HasOmega1 τ)
    (f : UltradiffBeurlingSpace U (convolveMatrix1D (bmtMatrixWeight σ) (bmtMatrixWeight τ))) :
    (ultradiffBeurling_convolveBMT_equiv_sum hσ hσ1 hτ hτ1 f).val = f.val :=
  (bmtWeightBeurling_equiv_of_weightFunEquiv_apply _ _ _ _).trans
    (ultradiffBeurling_convolveMatrix1D_equiv_bmt_apply _ _ _ _ _ _ _ _ zero_lt_one f)

@[simp, grind =] theorem ultradiffBeurling_convolveBMT_equiv_sum_symm_apply {d : ℕ}
    {U : Opens (Fin d → ℝ)} {σ τ : ℝ → ℝ} (hσ : IsBMTWeight σ) (hσ1 : HasOmega1 σ)
    (hτ : IsBMTWeight τ) (hτ1 : HasOmega1 τ) (f : BMTWeightBeurlingSpace U (σ + τ)) :
    ((ultradiffBeurling_convolveBMT_equiv_sum hσ hσ1 hτ hτ1).symm f).val = f.val :=
  cle_trans_symm_val
    (ultradiffBeurling_convolveMatrix1D_equiv_bmt_symm_apply _ _ _ _ _ _ _ _ zero_lt_one)
    (bmtWeightBeurling_equiv_of_weightFunEquiv_symm_apply _ _ _) f

/-- `Corollary \ref{convolvedmatrixthmcor}` (Beurling, assoc): equivalence with
`BMTWeightBeurlingSpace` of `ω_{S^{(ℓ₁)} ⋆ T^{(ℓ₂)}}`. -/
def ultradiffBeurling_convolveBMT_equiv_assoc {d : ℕ} {U : Opens (Fin d → ℝ)}
    {σ τ : ℝ → ℝ} (hσ : IsBMTWeight σ) (hσ1 : HasOmega1 σ) (hτ : IsBMTWeight τ)
    (hτ1 : HasOmega1 τ) {ℓ₁ ℓ₂ : ℝ} (hℓ₁ : 0 < ℓ₁) (hℓ₂ : 0 < ℓ₂) :
    UltradiffBeurlingSpace U (convolveMatrix1D (bmtMatrixWeight σ) (bmtMatrixWeight τ)) ≃L[ℂ]
      BMTWeightBeurlingSpace U
        (assocFun1D (convolveSeq1D (bmtMatrixWeight σ ℓ₁) (bmtMatrixWeight τ ℓ₂))) :=
  (ultradiffBeurling_convolveBMT_equiv_sum hσ hσ1 hτ hτ1).trans
    (bmtWeightBeurling_equiv_of_weightFunEquiv (hσ.add hτ) (isBMT_convolveBMT hσ hτ hℓ₁ hℓ₂)
      (wfe_sum_assoc hσ hτ hℓ₁ hℓ₂))

@[simp, grind =] theorem ultradiffBeurling_convolveBMT_equiv_assoc_apply {d : ℕ}
    {U : Opens (Fin d → ℝ)} {σ τ : ℝ → ℝ} (hσ : IsBMTWeight σ) (hσ1 : HasOmega1 σ)
    (hτ : IsBMTWeight τ) (hτ1 : HasOmega1 τ) {ℓ₁ ℓ₂ : ℝ} (hℓ₁ : 0 < ℓ₁) (hℓ₂ : 0 < ℓ₂)
    (f : UltradiffBeurlingSpace U (convolveMatrix1D (bmtMatrixWeight σ) (bmtMatrixWeight τ))) :
    (ultradiffBeurling_convolveBMT_equiv_assoc hσ hσ1 hτ hτ1 hℓ₁ hℓ₂ f).val = f.val :=
  (bmtWeightBeurling_equiv_of_weightFunEquiv_apply _ _ _ _).trans
    (ultradiffBeurling_convolveBMT_equiv_sum_apply hσ hσ1 hτ hτ1 f)

@[simp, grind =] theorem ultradiffBeurling_convolveBMT_equiv_assoc_symm_apply {d : ℕ}
    {U : Opens (Fin d → ℝ)} {σ τ : ℝ → ℝ} (hσ : IsBMTWeight σ) (hσ1 : HasOmega1 σ)
    (hτ : IsBMTWeight τ) (hτ1 : HasOmega1 τ) {ℓ₁ ℓ₂ : ℝ} (hℓ₁ : 0 < ℓ₁) (hℓ₂ : 0 < ℓ₂)
    (f : BMTWeightBeurlingSpace U
      (assocFun1D (convolveSeq1D (bmtMatrixWeight σ ℓ₁) (bmtMatrixWeight τ ℓ₂)))) :
    ((ultradiffBeurling_convolveBMT_equiv_assoc hσ hσ1 hτ hτ1 hℓ₁ hℓ₂).symm f).val = f.val :=
  cle_trans_symm_val (ultradiffBeurling_convolveBMT_equiv_sum_symm_apply hσ hσ1 hτ hτ1)
    (bmtWeightBeurling_equiv_of_weightFunEquiv_symm_apply _ _ _) f

/-- `Corollary \ref{convolvedmatrixthmcor}` (Beurling, assocAdd): equivalence with
`BMTWeightBeurlingSpace U (ω_{S^{(ℓ₁)}} + ω_{T^{(ℓ₂)}})`. -/
def ultradiffBeurling_convolveBMT_equiv_assocAdd {d : ℕ} {U : Opens (Fin d → ℝ)}
    {σ τ : ℝ → ℝ} (hσ : IsBMTWeight σ) (hσ1 : HasOmega1 σ) (hτ : IsBMTWeight τ)
    (hτ1 : HasOmega1 τ) {ℓ₁ ℓ₂ : ℝ} (hℓ₁ : 0 < ℓ₁) (hℓ₂ : 0 < ℓ₂) :
    UltradiffBeurlingSpace U (convolveMatrix1D (bmtMatrixWeight σ) (bmtMatrixWeight τ)) ≃L[ℂ]
      BMTWeightBeurlingSpace U
        (assocFun1D (bmtMatrixWeight σ ℓ₁) + assocFun1D (bmtMatrixWeight τ ℓ₂)) :=
  (ultradiffBeurling_convolveBMT_equiv_assoc hσ hσ1 hτ hτ1 hℓ₁ hℓ₂).trans
    (bmtWeightBeurling_equiv_of_weightFunEquiv (isBMT_convolveBMT hσ hτ hℓ₁ hℓ₂)
      (isBMT_assoc_add hσ hτ hℓ₁ hℓ₂) (weightFunEquiv_bmt_assoc_add hσ hτ hℓ₁ hℓ₂))

@[simp, grind =] theorem ultradiffBeurling_convolveBMT_equiv_assocAdd_apply {d : ℕ}
    {U : Opens (Fin d → ℝ)} {σ τ : ℝ → ℝ} (hσ : IsBMTWeight σ) (hσ1 : HasOmega1 σ)
    (hτ : IsBMTWeight τ) (hτ1 : HasOmega1 τ) {ℓ₁ ℓ₂ : ℝ} (hℓ₁ : 0 < ℓ₁) (hℓ₂ : 0 < ℓ₂)
    (f : UltradiffBeurlingSpace U (convolveMatrix1D (bmtMatrixWeight σ) (bmtMatrixWeight τ))) :
    (ultradiffBeurling_convolveBMT_equiv_assocAdd hσ hσ1 hτ hτ1 hℓ₁ hℓ₂ f).val = f.val :=
  (bmtWeightBeurling_equiv_of_weightFunEquiv_apply _ _ _ _).trans
    (ultradiffBeurling_convolveBMT_equiv_assoc_apply hσ hσ1 hτ hτ1 hℓ₁ hℓ₂ f)

@[simp, grind =] theorem ultradiffBeurling_convolveBMT_equiv_assocAdd_symm_apply {d : ℕ}
    {U : Opens (Fin d → ℝ)} {σ τ : ℝ → ℝ} (hσ : IsBMTWeight σ) (hσ1 : HasOmega1 σ)
    (hτ : IsBMTWeight τ) (hτ1 : HasOmega1 τ) {ℓ₁ ℓ₂ : ℝ} (hℓ₁ : 0 < ℓ₁) (hℓ₂ : 0 < ℓ₂)
    (f : BMTWeightBeurlingSpace U
      (assocFun1D (bmtMatrixWeight σ ℓ₁) + assocFun1D (bmtMatrixWeight τ ℓ₂))) :
    ((ultradiffBeurling_convolveBMT_equiv_assocAdd hσ hσ1 hτ hτ1 hℓ₁ hℓ₂).symm f).val = f.val :=
  cle_trans_symm_val (ultradiffBeurling_convolveBMT_equiv_assoc_symm_apply hσ hσ1 hτ hτ1 hℓ₁ hℓ₂)
    (bmtWeightBeurling_equiv_of_weightFunEquiv_symm_apply _ _ _) f

/-- `Corollary \ref{convolvedmatrixthmcor}` (Beurling, matrix):
`ℰ_{(M_σ ★ M_τ)}(U) ≃L[ℂ] ℰ_{(M_{σ+τ})}(U)`. -/
def ultradiffBeurling_convolveBMT_equiv_bmtSum {d : ℕ} {U : Opens (Fin d → ℝ)}
    {σ τ : ℝ → ℝ} (hσ : IsBMTWeight σ) (hσ1 : HasOmega1 σ) (hτ : IsBMTWeight τ)
    (hτ1 : HasOmega1 τ) :
    UltradiffBeurlingSpace U (convolveMatrix1D (bmtMatrixWeight σ) (bmtMatrixWeight τ)) ≃L[ℂ]
      UltradiffBeurlingSpace U (bmtMatrixWeight (σ + τ)) :=
  (ultradiffBeurling_convolveBMT_equiv_sum hσ hσ1 hτ hτ1).trans
    (ultradiffBeurling_bmtMatrixWeight_equiv (hσ.add hτ) (hasOmega1_add hσ hσ1 hτ hτ1)).symm

@[simp, grind =] theorem ultradiffBeurling_convolveBMT_equiv_bmtSum_apply {d : ℕ}
    {U : Opens (Fin d → ℝ)} {σ τ : ℝ → ℝ} (hσ : IsBMTWeight σ) (hσ1 : HasOmega1 σ)
    (hτ : IsBMTWeight τ) (hτ1 : HasOmega1 τ)
    (f : UltradiffBeurlingSpace U (convolveMatrix1D (bmtMatrixWeight σ) (bmtMatrixWeight τ))) :
    (ultradiffBeurling_convolveBMT_equiv_bmtSum hσ hσ1 hτ hτ1 f).val = f.val :=
  (ultradiffBeurling_bmtMatrixWeight_equiv_symm_apply _ _ _).trans
    (ultradiffBeurling_convolveBMT_equiv_sum_apply hσ hσ1 hτ hτ1 f)

@[simp, grind =] theorem ultradiffBeurling_convolveBMT_equiv_bmtSum_symm_apply {d : ℕ}
    {U : Opens (Fin d → ℝ)} {σ τ : ℝ → ℝ} (hσ : IsBMTWeight σ) (hσ1 : HasOmega1 σ)
    (hτ : IsBMTWeight τ) (hτ1 : HasOmega1 τ)
    (f : UltradiffBeurlingSpace U (bmtMatrixWeight (σ + τ))) :
    ((ultradiffBeurling_convolveBMT_equiv_bmtSum hσ hσ1 hτ hτ1).symm f).val = f.val :=
  cle_trans_symm_val (ultradiffBeurling_convolveBMT_equiv_sum_symm_apply hσ hσ1 hτ hτ1)
    (ultradiffBeurling_bmtMatrixWeight_equiv_apply _ _) f

/-- `Corollary \ref{convolvedmatrixthmcor1}` `(i)`: `M_σ ⋆ M_τ` is non-quasianalytic iff both `σ`
and `τ` satisfy `(ω_{nq})`. -/
theorem convolvedmatrixthmcor1_i {σ τ : ℝ → ℝ} (hσ : IsBMTWeight σ) (hτ : IsBMTWeight τ) :
    IsNonQuasianalyticMatrix1D (convolveMatrix1D (bmtMatrixWeight σ) (bmtMatrixWeight τ)) ↔
      HasOmegaNQ σ ∧ HasOmegaNQ τ := by
  rw [(isStdLCMatrix_bmtMatrixWeight hσ).isNonQuasianalyticMatrix1D_convolveMatrix1D_iff
      (isStdLCMatrix_bmtMatrixWeight hτ),
    isNonQuasianalyticMatrix1D_bmtMatrixWeight_iff hσ,
    isNonQuasianalyticMatrix1D_bmtMatrixWeight_iff hτ]

/-- Subadditivity of the Legendre–Fenchel conjugate: `(σ + τ)^*(x₁ + x₂) ≤ σ^*(x₁) + τ^*(x₂)`. -/
theorem bmtConjugate_add_le {σ τ : ℝ → ℝ} (hσ : IsBMTWeight σ) (hτ : IsBMTWeight τ)
    (x₁ x₂ : ℝ) : bmtConjugate (σ + τ) (x₁ + x₂) ≤ bmtConjugate σ x₁ + bmtConjugate τ x₂ := by
  rw [bmtConjugate_def]
  refine csSup_le ⟨(x₁ + x₂) * 0 - expPullback (σ + τ) 0, 0, mem_Ici.mpr le_rfl, rfl⟩ ?_
  rintro _ ⟨y, hy, rfl⟩
  have h1 := le_bmtConjugate hσ x₁ hy; have h2 := le_bmtConjugate hτ x₂ hy
  simp only [expPullback_apply, Pi.add_apply] at h1 h2 ⊢; linarith

/-- Lower matrix-weight bound: `(M_{σ+τ})^{(ℓ)}_p ≤ (M_σ^{(ℓ)} ⋆ M_τ^{(ℓ)})_p`. -/
theorem bmtMatrixWeight_add_le_convolveSeq1D {σ τ : ℝ → ℝ} (hσ : IsBMTWeight σ)
    (hτ : IsBMTWeight τ) {ℓ : ℝ} (hℓ : 0 < ℓ) (p : ℕ) :
    bmtMatrixWeight (σ + τ) ℓ p ≤ convolveSeq1D (bmtMatrixWeight σ ℓ) (bmtMatrixWeight τ ℓ) p := by
  refine le_convolveSeq1D fun k hk ↦ ?_
  rw [bmtMatrixWeight_apply, bmtMatrixWeight_apply, bmtMatrixWeight_apply, ← Real.exp_add]
  refine Real.exp_le_exp.mpr ?_
  have hmul : ℓ * (p : ℝ) = ℓ * (k : ℝ) + ℓ * ((p - k : ℕ) : ℝ) := by
    rw [← mul_add]; congr 1; exact_mod_cast (Nat.add_sub_of_le hk).symm
  have hconj := hmul ▸ bmtConjugate_add_le hσ hτ (ℓ * k) (ℓ * (p - k : ℕ))
  rw [← mul_add]; exact mul_le_mul_of_nonneg_left hconj (one_div_pos.mpr hℓ).le

private lemma bmtMatrixWeight_add_seqLe {σ τ : ℝ → ℝ} (hσ : IsBMTWeight σ) (hτ : IsBMTWeight τ)
    {ℓ : ℝ} (hℓ : 0 < ℓ) : SeqLeGrowth1D (bmtMatrixWeight (σ + τ) ℓ)
      (convolveMatrix1D (bmtMatrixWeight σ) (bmtMatrixWeight τ) ℓ) :=
  seqLeGrowth1D_iff.mpr ⟨1, le_rfl, fun p ↦ by
    simpa [convolveMatrix1D_def] using bmtMatrixWeight_add_le_convolveSeq1D hσ hτ hℓ p⟩

private lemma convolveSeq1D_bmt_seqLeGrowth1D_scaled {σ τ : ℝ → ℝ} (hσ : IsBMTWeight σ)
    (hτ : IsBMTWeight τ) {L ℓ : ℝ} (hL : 1 ≤ L) (hℓ : 0 < ℓ)
    (hb_sum : ∀ t ≥ 0, (σ + τ) t ≤ L * (σ t + τ t) + L) :
    SeqLeGrowth1D (convolveSeq1D (bmtMatrixWeight σ ℓ) (bmtMatrixWeight τ ℓ))
      (bmtMatrixWeight (σ + τ) (2 * L * ℓ)) := by
  have h2Lℓ : 0 < 2 * L * ℓ := mul_pos (mul_pos zero_lt_two (lt_of_lt_of_le zero_lt_one hL)) hℓ
  refine seqLeGrowth1D_of_assocFun1D
    (isLogConvex1D_convolveSeq1D (isLCSeq_iff.mp (isLCSeq_bmtMatrixWeight hσ hℓ)).1
      (isLCSeq_iff.mp (isLCSeq_bmtMatrixWeight hτ hℓ)).1)
    (isWeightSeq1D_convolveSeq1D (isWeightSeq1D_bmtMatrixWeight hσ hℓ)
      (isWeightSeq1D_bmtMatrixWeight hτ hℓ))
    (isWeightSeq1D_bmtMatrixWeight (hσ.add hτ) h2Lℓ) ?_
  obtain ⟨D₁, _, hb₁⟩ := le_bmtMatrixWeight_assocFun1D_add hσ hℓ
  obtain ⟨D₂, _, hb₂⟩ := le_bmtMatrixWeight_assocFun1D_add hτ hℓ
  refine ⟨max 1 ((L * (D₁ + D₂) + L) / (2 * L * ℓ)), le_max_left _ _, 1, le_rfl, fun t ht ↦ ?_⟩
  have hle := bmtMatrixWeight_assocFun1D_le (hσ.add hτ) h2Lℓ ht
  have hsum : (σ + τ) t ≤ 2 * L * ℓ *
      assocFun1D (convolveSeq1D (bmtMatrixWeight σ ℓ) (bmtMatrixWeight τ ℓ)) t +
      (L * (D₁ + D₂) + L) := by
    rw [assocFun1D_convolveSeq1D (isWeightSeq1D_bmtMatrixWeight hσ hℓ)
      (isWeightSeq1D_bmtMatrixWeight hτ hℓ)]
    have hb := hb_sum t ht; nlinarith [hb₁ t ht, hb₂ t ht]
  have hdiv := (div_le_div_iff_of_pos_right h2Lℓ).mpr (hle.trans hsum)
  rw [mul_div_cancel_left₀ _ h2Lℓ.ne', add_div, mul_div_cancel_left₀ _ h2Lℓ.ne'] at hdiv
  rw [one_mul]; exact hdiv.trans (add_le_add le_rfl (le_max_right _ _))

/-- `(ω₁)`-free upper sequence domination:
`(M_σ^{(ℓ)} ⋆ M_τ^{(ℓ)}) ⪯ (M_{σ+τ})^{(2ℓ)}`. -/
theorem convolveSeq1D_bmtMatrixWeight_seqLeGrowth1D {σ τ : ℝ → ℝ} (hσ : IsBMTWeight σ)
    (hτ : IsBMTWeight τ) {ℓ : ℝ} (hℓ : 0 < ℓ) :
    SeqLeGrowth1D (convolveSeq1D (bmtMatrixWeight σ ℓ) (bmtMatrixWeight τ ℓ))
      (bmtMatrixWeight (σ + τ) (2 * ℓ)) := by
  have h := convolveSeq1D_bmt_seqLeGrowth1D_scaled hσ hτ le_rfl hℓ fun t _ ↦ by
    change σ t + τ t ≤ 1 * (σ t + τ t) + 1; linarith
  rwa [mul_one] at h

/-- `(ω₁)`-free Roumieu matrix equivalence `M_σ ⋆ M_τ {≈} M_{σ+τ}`. -/
theorem matrixRoumieuEquiv1D_convolve_bmtMatrixWeight {σ τ : ℝ → ℝ} (hσ : IsBMTWeight σ)
    (hτ : IsBMTWeight τ) :
    MatrixRoumieuEquiv1D (convolveMatrix1D (bmtMatrixWeight σ) (bmtMatrixWeight τ))
      (bmtMatrixWeight (σ + τ)) := by
  rw [matrixRoumieuEquiv1D_iff, matrixRoumieuLe1D_iff, matrixRoumieuLe1D_iff]
  exact ⟨fun ℓ hℓ ↦ ⟨2 * ℓ, mul_pos zero_lt_two hℓ, convolveMatrix1D_def _ _ _ ▸
    convolveSeq1D_bmtMatrixWeight_seqLeGrowth1D hσ hτ hℓ⟩,
    fun ℓ hℓ ↦ ⟨ℓ, hℓ, bmtMatrixWeight_add_seqLe hσ hτ hℓ⟩⟩

/-- `(ω₁)`-free Beurling matrix equivalence `M_σ ⋆ M_τ (≈) M_{σ+τ}`. -/
theorem matrixBeurlingEquiv1D_convolve_bmtMatrixWeight {σ τ : ℝ → ℝ} (hσ : IsBMTWeight σ)
    (hτ : IsBMTWeight τ) :
    MatrixBeurlingEquiv1D (convolveMatrix1D (bmtMatrixWeight σ) (bmtMatrixWeight τ))
      (bmtMatrixWeight (σ + τ)) := by
  rw [matrixBeurlingEquiv1D_iff, matrixBeurlingLe1D_iff, matrixBeurlingLe1D_iff]
  refine ⟨fun ℓ hℓ ↦ ⟨ℓ / 2, half_pos hℓ, ?_⟩,
    fun ℓ hℓ ↦ ⟨ℓ, hℓ, bmtMatrixWeight_add_seqLe hσ hτ hℓ⟩⟩
  have h := convolveSeq1D_bmtMatrixWeight_seqLeGrowth1D hσ hτ (half_pos hℓ)
  rw [show 2 * (ℓ / 2) = ℓ by ring] at h; rwa [convolveMatrix1D_def]

/-- `Corollary \ref{convolvedmatrixthmcor1}` `(ii)`: `\eqref{weightmatrixequivequ}`. -/
theorem convolvedmatrixthmcor1_ii {σ τ : ℝ → ℝ} (hσ : IsBMTWeight σ) (hσ1 : HasOmega1 σ)
    (hτ : IsBMTWeight τ) (hτ1 : HasOmega1 τ) :
    MatrixRoumieuEquiv1D (convolveMatrix1D (bmtMatrixWeight σ) (bmtMatrixWeight τ))
        (bmtMatrixWeight (σ + τ)) ∧
      MatrixBeurlingEquiv1D (convolveMatrix1D (bmtMatrixWeight σ) (bmtMatrixWeight τ))
        (bmtMatrixWeight (σ + τ)) := by
  obtain ⟨L, hL, hb_sum⟩ := hasOmega1_iff.mp (hasOmega1_add hσ hσ1 hτ hτ1)
  have hL_pos : 0 < L := lt_of_lt_of_le zero_lt_one hL
  have hsum_bd : ∀ t ≥ 0, (σ + τ) t ≤ L * (σ t + τ t) + L := fun t ht ↦
    ((hσ.add hτ).hasOmega0.monotoneOn (mem_Ici.mpr ht) (mem_Ici.mpr (by linarith))
      (by linarith)).trans (hb_sum t ht)
  rw [matrixRoumieuEquiv1D_iff, matrixBeurlingEquiv1D_iff, matrixRoumieuLe1D_iff,
    matrixRoumieuLe1D_iff, matrixBeurlingLe1D_iff, matrixBeurlingLe1D_iff]
  refine ⟨⟨fun ℓ hℓ ↦ ⟨2 * L * ℓ, mul_pos (mul_pos zero_lt_two hL_pos) hℓ,
    convolveMatrix1D_def _ _ _ ▸ convolveSeq1D_bmt_seqLeGrowth1D_scaled hσ hτ hL hℓ hsum_bd⟩,
    fun ℓ hℓ ↦ ⟨ℓ, hℓ, bmtMatrixWeight_add_seqLe hσ hτ hℓ⟩⟩,
    ⟨fun ℓ hℓ ↦ ⟨ℓ / (2 * L), div_pos hℓ (mul_pos zero_lt_two hL_pos), ?_⟩,
    fun ℓ hℓ ↦ ⟨ℓ, hℓ, bmtMatrixWeight_add_seqLe hσ hτ hℓ⟩⟩⟩
  have h := convolveSeq1D_bmt_seqLeGrowth1D_scaled hσ hτ hL
    (div_pos hℓ (mul_pos zero_lt_two hL_pos)) hsum_bd
  rw [show 2 * L * (ℓ / (2 * L)) = ℓ by field_simp [hL_pos.ne']] at h
  rwa [convolveMatrix1D_def]

/-- `Remark \ref{convolvedmatrixthmcorrem}` (Roumieu):
`𝒟_{\{M\star N\}}(U) ≃L[ℂ] 𝒟_{\{ω_{M\star N}\}}(U)`. -/
def ultraTestRoumieu_convolveMatrix1D_equiv {d : ℕ} {U : Opens (Fin d → ℝ)}
    {M N : ℝ → ℕ → ℝ} (hM : IsStdLCMatrix M) (hN : IsStdLCMatrix N)
    (hM1 : HasMatrixRoumieuOmega1Var M) (hMmg : HasMatrixRoumieuMG1D M)
    (hN1 : HasMatrixRoumieuOmega1Var N) (hNmg : HasMatrixRoumieuMG1D N) :
    UltraTestRoumieuSpace U (convolveMatrix1D M N) ≃L[ℂ]
      UltraTestWeightRoumieuSpace U (fun ι ↦ assocFun1D (convolveMatrix1D M N ι)) :=
  ultraTestRoumieu_equiv_weightFunMatrix (isStdLCMatrix_convolveMatrix1D hM hN)
    (hasMatrixRoumieuOmega1Var_convolveMatrix1D hM hN hM1 hN1)
    (hasMatrixRoumieuMG1D_convolveMatrix1D hM hN hMmg hNmg)

/-- `Remark \ref{convolvedmatrixthmcorrem}` (Beurling):
`𝒟_{(M\star N)}(U) ≃L[ℂ] 𝒟_{(ω_{M\star N})}(U)`. -/
def ultraTestBeurling_convolveMatrix1D_equiv {d : ℕ} {U : Opens (Fin d → ℝ)}
    {M N : ℝ → ℕ → ℝ} (hM : IsStdLCMatrix M) (hN : IsStdLCMatrix N)
    (hM1 : HasMatrixBeurlingOmega1Var M) (hMmg : HasMatrixBeurlingMG1D M)
    (hN1 : HasMatrixBeurlingOmega1Var N) (hNmg : HasMatrixBeurlingMG1D N) :
    UltraTestBeurlingSpace U (convolveMatrix1D M N) ≃L[ℂ]
      UltraTestWeightBeurlingSpace U (fun ι ↦ assocFun1D (convolveMatrix1D M N ι)) :=
  ultraTestBeurling_equiv_weightFunMatrix (isStdLCMatrix_convolveMatrix1D hM hN)
    (hasMatrixBeurlingOmega1Var_convolveMatrix1D hM hN hM1 hN1)
    (hasMatrixBeurlingMG1D_convolveMatrix1D hM hN hMmg hNmg)

/-- `Remark \ref{convolvedmatrixthmcorrem}` extended Roumieu test-function equivalence. -/
def ultraTestRoumieu_convolveMatrix1D_equiv_bmt {d : ℕ} {U : Opens (Fin d → ℝ)}
    {M N : ℝ → ℕ → ℝ} (hM : IsStdLCMatrix M) (hN : IsStdLCMatrix N)
    (hM1 : HasMatrixRoumieuOmega1Var M) (hMmg : HasMatrixRoumieuMG1D M)
    (hN1 : HasMatrixRoumieuOmega1Var N) (hNmg : HasMatrixRoumieuMG1D N)
    (heqM : ∀ ι > 0, ∀ ι₁ > 0, WeightFunEquiv (assocFun1D (M ι)) (assocFun1D (M ι₁)))
    (heqN : ∀ ι > 0, ∀ ι₁ > 0, WeightFunEquiv (assocFun1D (N ι)) (assocFun1D (N ι₁)))
    {ι : ℝ} (hι : 0 < ι) : UltraTestRoumieuSpace U (convolveMatrix1D M N) ≃L[ℂ]
      UltraTestBMTRoumieu U (assocFun1D (convolveMatrix1D M N ι)) :=
  (ultraTestRoumieu_convolveMatrix1D_equiv hM hN hM1 hMmg hN1 hNmg).trans
    (ultraTestWeightRoumieu_equiv_of_pointwise_equiv (fun _ h ↦ isBMT_convolve hM hN h)
      (fun _ _ ↦ constWeightMatrix_eq _ _ ▸ isBMT_convolve hM hN hι)
      fun _ h ↦ constWeightMatrix_eq _ _ ▸
        weightFunEquiv_convolveMatrix1D_const hM hN heqM heqN hι h)

/-- `Remark \ref{convolvedmatrixthmcorrem}` additive Roumieu test-function equivalence. -/
def ultraTestRoumieu_convolveMatrix1D_equiv_add {d : ℕ} {U : Opens (Fin d → ℝ)}
    {M N : ℝ → ℕ → ℝ} (hM : IsStdLCMatrix M) (hN : IsStdLCMatrix N)
    (hM1 : HasMatrixRoumieuOmega1Var M) (hMmg : HasMatrixRoumieuMG1D M)
    (hN1 : HasMatrixRoumieuOmega1Var N) (hNmg : HasMatrixRoumieuMG1D N)
    (heqM : ∀ ι > 0, ∀ ι₁ > 0, WeightFunEquiv (assocFun1D (M ι)) (assocFun1D (M ι₁)))
    (heqN : ∀ ι > 0, ∀ ι₁ > 0, WeightFunEquiv (assocFun1D (N ι)) (assocFun1D (N ι₁)))
    {ι : ℝ} (hι : 0 < ι) : UltraTestRoumieuSpace U (convolveMatrix1D M N) ≃L[ℂ]
      UltraTestBMTRoumieu U (assocFun1D (M ι) + assocFun1D (N ι)) :=
  (ultraTestRoumieu_convolveMatrix1D_equiv_bmt hM hN hM1 hMmg hN1 hNmg heqM heqN hι).trans
    (ultraTestBMTRoumieu_equiv_of_weightFunEquiv (isBMT_convolve hM hN hι)
      (isBMT_M_add_N hM hN hι) (weightFunEquiv_convolveMatrix1D_add hM hN hι))

/-- `Remark \ref{convolvedmatrixthmcorrem}` extended Beurling test-function equivalence. -/
def ultraTestBeurling_convolveMatrix1D_equiv_bmt {d : ℕ} {U : Opens (Fin d → ℝ)}
    {M N : ℝ → ℕ → ℝ} (hM : IsStdLCMatrix M) (hN : IsStdLCMatrix N)
    (hM1 : HasMatrixBeurlingOmega1Var M) (hMmg : HasMatrixBeurlingMG1D M)
    (hN1 : HasMatrixBeurlingOmega1Var N) (hNmg : HasMatrixBeurlingMG1D N)
    (heqM : ∀ ι > 0, ∀ ι₁ > 0, WeightFunEquiv (assocFun1D (M ι)) (assocFun1D (M ι₁)))
    (heqN : ∀ ι > 0, ∀ ι₁ > 0, WeightFunEquiv (assocFun1D (N ι)) (assocFun1D (N ι₁)))
    {ι : ℝ} (hι : 0 < ι) : UltraTestBeurlingSpace U (convolveMatrix1D M N) ≃L[ℂ]
      UltraTestBMTBeurling U (assocFun1D (convolveMatrix1D M N ι)) :=
  (ultraTestBeurling_convolveMatrix1D_equiv hM hN hM1 hMmg hN1 hNmg).trans
    (ultraTestWeightBeurling_equiv_of_pointwise_equiv (fun _ h ↦ isBMT_convolve hM hN h)
      (fun _ _ ↦ constWeightMatrix_eq _ _ ▸ isBMT_convolve hM hN hι)
      fun _ h ↦ constWeightMatrix_eq _ _ ▸
        weightFunEquiv_convolveMatrix1D_const hM hN heqM heqN hι h)

/-- `Remark \ref{convolvedmatrixthmcorrem}` additive Beurling test-function equivalence. -/
def ultraTestBeurling_convolveMatrix1D_equiv_add {d : ℕ} {U : Opens (Fin d → ℝ)}
    {M N : ℝ → ℕ → ℝ} (hM : IsStdLCMatrix M) (hN : IsStdLCMatrix N)
    (hM1 : HasMatrixBeurlingOmega1Var M) (hMmg : HasMatrixBeurlingMG1D M)
    (hN1 : HasMatrixBeurlingOmega1Var N) (hNmg : HasMatrixBeurlingMG1D N)
    (heqM : ∀ ι > 0, ∀ ι₁ > 0, WeightFunEquiv (assocFun1D (M ι)) (assocFun1D (M ι₁)))
    (heqN : ∀ ι > 0, ∀ ι₁ > 0, WeightFunEquiv (assocFun1D (N ι)) (assocFun1D (N ι₁)))
    {ι : ℝ} (hι : 0 < ι) : UltraTestBeurlingSpace U (convolveMatrix1D M N) ≃L[ℂ]
      UltraTestBMTBeurling U (assocFun1D (M ι) + assocFun1D (N ι)) :=
  (ultraTestBeurling_convolveMatrix1D_equiv_bmt hM hN hM1 hMmg hN1 hNmg heqM heqN hι).trans
    (ultraTestBMTBeurling_equiv_of_weightFunEquiv (isBMT_convolve hM hN hι)
      (isBMT_M_add_N hM hN hι) (weightFunEquiv_convolveMatrix1D_add hM hN hι))

/-- `Remark \ref{convolvedmatrixthmcorrem}` (Roumieu BMT, sum). -/
def ultraTestRoumieu_convolveBMT_equiv_sum {d : ℕ} {U : Opens (Fin d → ℝ)}
    {σ τ : ℝ → ℝ} (hσ : IsBMTWeight σ) (hσ1 : HasOmega1 σ) (hτ : IsBMTWeight τ)
    (hτ1 : HasOmega1 τ) :
    UltraTestRoumieuSpace U (convolveMatrix1D (bmtMatrixWeight σ) (bmtMatrixWeight τ)) ≃L[ℂ]
      UltraTestBMTRoumieu U (σ + τ) :=
  (ultraTestRoumieu_convolveMatrix1D_equiv_bmt (isStdLCMatrix_bmtMatrixWeight hσ)
    (isStdLCMatrix_bmtMatrixWeight hτ) (hasMatrixRoumieuOmega1Var_bmtMatrixWeight hσ hσ1)
    (hasMatrixRoumieuMG1D_bmtMatrixWeight hσ) (hasMatrixRoumieuOmega1Var_bmtMatrixWeight hτ hτ1)
    (hasMatrixRoumieuMG1D_bmtMatrixWeight hτ) (bmt_const_equiv hσ) (bmt_const_equiv hτ)
    zero_lt_one).trans
    (ultraTestBMTRoumieu_equiv_of_weightFunEquiv
      (isBMT_convolve (isStdLCMatrix_bmtMatrixWeight hσ) (isStdLCMatrix_bmtMatrixWeight hτ)
        zero_lt_one) (hσ.add hτ) (weightFunEquiv_convolveBMT_sum hσ hτ zero_lt_one))

/-- `Remark \ref{convolvedmatrixthmcorrem}` (Roumieu BMT, assoc). -/
def ultraTestRoumieu_convolveBMT_equiv_assoc {d : ℕ} {U : Opens (Fin d → ℝ)}
    {σ τ : ℝ → ℝ} (hσ : IsBMTWeight σ) (hσ1 : HasOmega1 σ) (hτ : IsBMTWeight τ)
    (hτ1 : HasOmega1 τ) {ℓ₁ ℓ₂ : ℝ} (hℓ₁ : 0 < ℓ₁) (hℓ₂ : 0 < ℓ₂) :
    UltraTestRoumieuSpace U (convolveMatrix1D (bmtMatrixWeight σ) (bmtMatrixWeight τ)) ≃L[ℂ]
      UltraTestBMTRoumieu U
        (assocFun1D (convolveSeq1D (bmtMatrixWeight σ ℓ₁) (bmtMatrixWeight τ ℓ₂))) :=
  (ultraTestRoumieu_convolveBMT_equiv_sum hσ hσ1 hτ hτ1).trans
    (ultraTestBMTRoumieu_equiv_of_weightFunEquiv (hσ.add hτ) (isBMT_convolveBMT hσ hτ hℓ₁ hℓ₂)
      (wfe_sum_assoc hσ hτ hℓ₁ hℓ₂))

/-- `Remark \ref{convolvedmatrixthmcorrem}` (Roumieu BMT, assocAdd). -/
def ultraTestRoumieu_convolveBMT_equiv_assocAdd {d : ℕ} {U : Opens (Fin d → ℝ)}
    {σ τ : ℝ → ℝ} (hσ : IsBMTWeight σ) (hσ1 : HasOmega1 σ) (hτ : IsBMTWeight τ)
    (hτ1 : HasOmega1 τ) {ℓ₁ ℓ₂ : ℝ} (hℓ₁ : 0 < ℓ₁) (hℓ₂ : 0 < ℓ₂) :
    UltraTestRoumieuSpace U (convolveMatrix1D (bmtMatrixWeight σ) (bmtMatrixWeight τ)) ≃L[ℂ]
      UltraTestBMTRoumieu U
        (assocFun1D (bmtMatrixWeight σ ℓ₁) + assocFun1D (bmtMatrixWeight τ ℓ₂)) :=
  (ultraTestRoumieu_convolveBMT_equiv_assoc hσ hσ1 hτ hτ1 hℓ₁ hℓ₂).trans
    (ultraTestBMTRoumieu_equiv_of_weightFunEquiv (isBMT_convolveBMT hσ hτ hℓ₁ hℓ₂)
      (isBMT_assoc_add hσ hτ hℓ₁ hℓ₂) (weightFunEquiv_bmt_assoc_add hσ hτ hℓ₁ hℓ₂))

/-- `Remark \ref{convolvedmatrixthmcorrem}` (Roumieu BMT, matrix). -/
def ultraTestRoumieu_convolveBMT_equiv_bmtSum {d : ℕ} {U : Opens (Fin d → ℝ)}
    {σ τ : ℝ → ℝ} (hσ : IsBMTWeight σ) (hσ1 : HasOmega1 σ) (hτ : IsBMTWeight τ)
    (hτ1 : HasOmega1 τ) :
    UltraTestRoumieuSpace U (convolveMatrix1D (bmtMatrixWeight σ) (bmtMatrixWeight τ)) ≃L[ℂ]
      UltraTestRoumieuSpace U (bmtMatrixWeight (σ + τ)) :=
  (ultraTestRoumieu_convolveBMT_equiv_sum hσ hσ1 hτ hτ1).trans
    (ultraTestRoumieu_bmtMatrixWeight_equiv (hσ.add hτ) (hasOmega1_add hσ hσ1 hτ hτ1)).symm

/-- `Remark \ref{convolvedmatrixthmcorrem}` (Beurling BMT, sum). -/
def ultraTestBeurling_convolveBMT_equiv_sum {d : ℕ} {U : Opens (Fin d → ℝ)}
    {σ τ : ℝ → ℝ} (hσ : IsBMTWeight σ) (hσ1 : HasOmega1 σ) (hτ : IsBMTWeight τ)
    (hτ1 : HasOmega1 τ) :
    UltraTestBeurlingSpace U (convolveMatrix1D (bmtMatrixWeight σ) (bmtMatrixWeight τ)) ≃L[ℂ]
      UltraTestBMTBeurling U (σ + τ) :=
  (ultraTestBeurling_convolveMatrix1D_equiv_bmt (isStdLCMatrix_bmtMatrixWeight hσ)
    (isStdLCMatrix_bmtMatrixWeight hτ) (hasMatrixBeurlingOmega1Var_bmtMatrixWeight hσ hσ1)
    (hasMatrixBeurlingMG1D_bmtMatrixWeight hσ) (hasMatrixBeurlingOmega1Var_bmtMatrixWeight hτ hτ1)
    (hasMatrixBeurlingMG1D_bmtMatrixWeight hτ) (bmt_const_equiv hσ) (bmt_const_equiv hτ)
    zero_lt_one).trans
    (ultraTestBMTBeurling_equiv_of_weightFunEquiv
      (isBMT_convolve (isStdLCMatrix_bmtMatrixWeight hσ) (isStdLCMatrix_bmtMatrixWeight hτ)
        zero_lt_one) (hσ.add hτ) (weightFunEquiv_convolveBMT_sum hσ hτ zero_lt_one))

/-- `Remark \ref{convolvedmatrixthmcorrem}` (Beurling BMT, assoc). -/
def ultraTestBeurling_convolveBMT_equiv_assoc {d : ℕ} {U : Opens (Fin d → ℝ)}
    {σ τ : ℝ → ℝ} (hσ : IsBMTWeight σ) (hσ1 : HasOmega1 σ) (hτ : IsBMTWeight τ)
    (hτ1 : HasOmega1 τ) {ℓ₁ ℓ₂ : ℝ} (hℓ₁ : 0 < ℓ₁) (hℓ₂ : 0 < ℓ₂) :
    UltraTestBeurlingSpace U (convolveMatrix1D (bmtMatrixWeight σ) (bmtMatrixWeight τ)) ≃L[ℂ]
      UltraTestBMTBeurling U
        (assocFun1D (convolveSeq1D (bmtMatrixWeight σ ℓ₁) (bmtMatrixWeight τ ℓ₂))) :=
  (ultraTestBeurling_convolveBMT_equiv_sum hσ hσ1 hτ hτ1).trans
    (ultraTestBMTBeurling_equiv_of_weightFunEquiv (hσ.add hτ) (isBMT_convolveBMT hσ hτ hℓ₁ hℓ₂)
      (wfe_sum_assoc hσ hτ hℓ₁ hℓ₂))

/-- `Remark \ref{convolvedmatrixthmcorrem}` (Beurling BMT, assocAdd). -/
def ultraTestBeurling_convolveBMT_equiv_assocAdd {d : ℕ} {U : Opens (Fin d → ℝ)}
    {σ τ : ℝ → ℝ} (hσ : IsBMTWeight σ) (hσ1 : HasOmega1 σ) (hτ : IsBMTWeight τ)
    (hτ1 : HasOmega1 τ) {ℓ₁ ℓ₂ : ℝ} (hℓ₁ : 0 < ℓ₁) (hℓ₂ : 0 < ℓ₂) :
    UltraTestBeurlingSpace U (convolveMatrix1D (bmtMatrixWeight σ) (bmtMatrixWeight τ)) ≃L[ℂ]
      UltraTestBMTBeurling U
        (assocFun1D (bmtMatrixWeight σ ℓ₁) + assocFun1D (bmtMatrixWeight τ ℓ₂)) :=
  (ultraTestBeurling_convolveBMT_equiv_assoc hσ hσ1 hτ hτ1 hℓ₁ hℓ₂).trans
    (ultraTestBMTBeurling_equiv_of_weightFunEquiv (isBMT_convolveBMT hσ hτ hℓ₁ hℓ₂)
      (isBMT_assoc_add hσ hτ hℓ₁ hℓ₂) (weightFunEquiv_bmt_assoc_add hσ hτ hℓ₁ hℓ₂))

/-- `Remark \ref{convolvedmatrixthmcorrem}` (Beurling BMT, matrix). -/
def ultraTestBeurling_convolveBMT_equiv_bmtSum {d : ℕ} {U : Opens (Fin d → ℝ)}
    {σ τ : ℝ → ℝ} (hσ : IsBMTWeight σ) (hσ1 : HasOmega1 σ) (hτ : IsBMTWeight τ)
    (hτ1 : HasOmega1 τ) :
    UltraTestBeurlingSpace U (convolveMatrix1D (bmtMatrixWeight σ) (bmtMatrixWeight τ)) ≃L[ℂ]
      UltraTestBeurlingSpace U (bmtMatrixWeight (σ + τ)) :=
  (ultraTestBeurling_convolveBMT_equiv_sum hσ hσ1 hτ hτ1).trans
    (ultraTestBeurling_bmtMatrixWeight_equiv (hσ.add hτ) (hasOmega1_add hσ hσ1 hτ hτ1)).symm

end ConvolvedMatrixImpl

end Papers.arxiv_2607_28112
