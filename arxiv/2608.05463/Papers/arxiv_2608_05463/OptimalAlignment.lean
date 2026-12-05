module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jeongmin Chae, Usama Saleem, Selin Bac,
   Shaama Mallikarjun Sharada, Urbashi Mitra, "Structured Tensor Approximation from Lateral
   Slice Sampling via Basis and Manifold Priors", arXiv:2608.05463,
   https://arxiv.org/abs/2608.05463. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import «Papers».arxiv_2608_05463.PerturbationBounds

/-!
# Existence of Optimal Tucker Alignment Matrices via Compactness

Formalizes the compactness-based existence of optimal alignment matrices in `GL(r₁) × GL(r₂)`
and `GL(r₁) × GL(r₂) × GL(r₃)` (`Lemma 7` / `lem:scaled_inf` and `Lemma 8` / `lem:inf`):
* Invertibility and uniform coefficient bounds on sublevel sets where `‖X̂ Q - X‖₂ < 1`.
* Continuity of the Frobenius alignment objective and compactness of sublevel sets.
* `exists_optimal_scaled_alignment` (`Lemma 7`): attainment of `scaledFactorDistSq` when
  `scaledFactorDist Fhat F < tensor3SigmaMin F.tensor`.
* `exists_optimal_alignment` (`Lemma 8`): attainment of `factorDistSq` when
  `factorDist Fhat F < min 1 (tensorSigmaMin F.tensor)`.

## Main declarations

* `Papers.arxiv_2608_05463.exists_optimal_alignment`: attainment of optimal `GL(r₁) × GL(r₂)`
  alignment matrices (`Lemma 8`).
* `Papers.arxiv_2608_05463.exists_optimal_scaled_alignment`: attainment of optimal
  `GL(r₁) × GL(r₂) × GL(r₃)` scaled alignment matrices (`Lemma 7`).

## Source correspondence

* `Sections/10-Appendix3.tex`:
  - Lemma 7 (`lem:scaled_inf`, `L234-L270`) -> `exists_optimal_scaled_alignment`.
  - Lemma 8 (`lem:inf`, `L272-L278`) -> `exists_optimal_alignment`.

## Formalization notes

* In Lemma 8 (`Sections/10-Appendix3.tex:277`), the stated hypothesis
  `dist(F̂, F) < σ_min` is insufficient when `σ_min > 1` (if `dist(F̂, F) ≥ 1`, `X̂ Q` can collapse
  along a singular direction while keeping `‖X̂ Q - X‖_F < σ_min`; see `Counterexamples.lean`).
  Compactness of the unscaled sublevel set requires `factorDist Fhat F < min 1 (tensorSigmaMin
  F.tensor)`.
-/

public section

namespace Papers.arxiv_2608_05463

open Matrix
open scoped Matrix.Norms.Frobenius

section CompactAlignmentHelpers

private lemma gl_inv_coe_eq_mat_inv {r : ℕ} (G : Matrix.GeneralLinearGroup (Fin r) ℝ)
    (hu : IsUnit (G : Matrix (Fin r) (Fin r) ℝ).det) :
    ((G⁻¹ : Matrix.GeneralLinearGroup (Fin r) ℝ) : Matrix (Fin r) (Fin r) ℝ) =
      (G : Matrix (Fin r) (Fin r) ℝ)⁻¹ := by
  calc ((G⁻¹ : Matrix.GeneralLinearGroup (Fin r) ℝ) : Matrix (Fin r) (Fin r) ℝ)
      = ((G⁻¹ : Matrix.GeneralLinearGroup (Fin r) ℝ) : Matrix (Fin r) (Fin r) ℝ) *
          ((G : Matrix (Fin r) (Fin r) ℝ) * (G : Matrix (Fin r) (Fin r) ℝ)⁻¹) := by
        rw [Matrix.mul_nonsing_inv _ hu, Matrix.mul_one]
    _ = (((G⁻¹ : Matrix.GeneralLinearGroup (Fin r) ℝ) : Matrix (Fin r) (Fin r) ℝ) *
          (G : Matrix (Fin r) (Fin r) ℝ)) * (G : Matrix (Fin r) (Fin r) ℝ)⁻¹ := by
        rw [Matrix.mul_assoc]
    _ = (G : Matrix (Fin r) (Fin r) ℝ)⁻¹ := by
        have h1 : (↑(G⁻¹ * G) : Matrix (Fin r) (Fin r) ℝ) = 1 := by
          rw [inv_mul_cancel, Units.val_one]
        simp only [Units.val_mul] at h1
        rw [h1, Matrix.one_mul]

private lemma spectralNorm_diagonal_nonneg {r : ℕ} {d : Fin r → ℝ} (hd : ∀ i, 0 ≤ d i)
    {c : ℝ} (hc : 0 ≤ c) (hle : ∀ i, d i ≤ c) :
    Matrix.spectralNorm (Matrix.diagonal d) ≤ c := by
  rw [Matrix.spectralNorm_le_iff hc]
  intro x
  refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hc (norm_nonneg _))).mp ?_
  rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hcoord : ((Matrix.diagonal d).toEuclideanLin x).ofLp i = d i * x.ofLp i := by
    simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec_diagonal]
  rw [hcoord, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs, mul_pow]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (hd i) (hle i) 2) (sq_nonneg _)

private lemma det_ne_zero_of_spectralNorm_sub_lt_one {m r : ℕ} (hr : 1 ≤ r)
    {X Xhat : Matrix (Fin m) (Fin r) ℝ} (hX : X.IsOrthonormalCols)
    {Q : Matrix (Fin r) (Fin r) ℝ} {δ : ℝ} (hδ : δ < 1)
    (hbound : Matrix.spectralNorm (Xhat * Q - X) ≤ δ) :
    Q.det ≠ 0 ∧ 1 - δ ≤ (Xhat * Q).singularValue (r - 1) ∧
      0 < Xhat.singularValue (r - 1) := by
  have hXsv : X.singularValue (r - 1) = 1 := by
    have h1 : (1 : Matrix (Fin r) (Fin r) ℝ).singularValue (r - 1) = 1 := by
      have hlin : (1 : Matrix (Fin r) (Fin r) ℝ) =
          Matrix.diagonal (fun _ : Fin r ↦ (1 : ℝ)) := by
        ext i j; simp [Matrix.one_apply, Matrix.diagonal_apply]
      rw [Matrix.singularValue_def, hlin, Matrix.toEuclideanLin_eq_toLin_orthonormal]
      simpa using Matrix.singularValues_toLin_diagonal (EuclideanSpace.basisFun (Fin r) ℝ)
        (fun _ : Fin r ↦ (1 : ℝ)) (Equiv.refl (Fin r)) (fun _ _ _ ↦ le_rfl)
        ⟨r - 1, Nat.sub_lt hr Nat.zero_lt_one⟩
    rw [← Matrix.mul_one X, hX.singularValue_mul_left, h1]
  have hweyl := (abs_sub_le_iff.mp (Matrix.abs_singularValue_sub_le (Xhat * Q) X (r - 1))).2
  have hXQ_sv : 1 - δ ≤ (Xhat * Q).singularValue (r - 1) := by linarith
  have hXQ_pos : 0 < (Xhat * Q).singularValue (r - 1) := by linarith
  have hQdet : Q.det ≠ 0 := by
    intro hdet0
    obtain ⟨v, hv_ne, hv_zero⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet0
    let xv : EuclideanSpace ℝ (Fin r) := WithLp.toLp 2 v
    have hxv_ne : xv ≠ 0 := fun h ↦
      hv_ne (funext fun i ↦ congrArg (fun z : EuclideanSpace ℝ (Fin r) ↦ z.ofLp i) h)
    have hlow := Matrix.singularValue_min_mul_norm_le_norm_apply hr (Xhat * Q) xv
    have hzero : (Xhat * Q).toEuclideanLin xv = 0 := by
      ext i; simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, hv_zero, xv]
    rw [hzero, norm_zero] at hlow
    have : 0 < (Xhat * Q).singularValue (r - 1) * ‖xv‖ :=
      mul_pos hXQ_pos (norm_pos_iff.mpr hxv_ne)
    linarith
  have hrank : r ≤ Xhat.rank := by
    have h1 : r - 1 < (Xhat * Q).rank :=
      (Matrix.singularValue_pos_iff (Xhat * Q) (r - 1)).mp hXQ_pos
    have h2 : (Xhat * Q).rank ≤ Xhat.rank := Matrix.rank_mul_le_left Xhat Q
    omega
  exact ⟨hQdet, hXQ_sv, Matrix.singularValue_pos_of_lt_rank (by omega)⟩

private lemma matrix_entries_bounded_of_spectralNorm_sub {m r : ℕ} (hr : 1 ≤ r)
    {X Xhat : Matrix (Fin m) (Fin r) ℝ} (hX : X.IsOrthonormalCols)
    {Q : Matrix (Fin r) (Fin r) ℝ} {δ : ℝ}
    (hbound : Matrix.spectralNorm (Xhat * Q - X) ≤ δ)
    (hXhat_pos : 0 < Xhat.singularValue (r - 1)) :
    ∀ i j : Fin r, Q i j ∈ Set.Icc (-((1 + δ) / Xhat.singularValue (r - 1)))
      ((1 + δ) / Xhat.singularValue (r - 1)) := by
  have hXQ_norm : Matrix.spectralNorm (Xhat * Q) ≤ 1 + δ := by
    calc Matrix.spectralNorm (Xhat * Q)
        = Matrix.spectralNorm (X + (Xhat * Q - X)) := by congr 1; abel
      _ ≤ Matrix.spectralNorm X + Matrix.spectralNorm (Xhat * Q - X) :=
          Matrix.spectralNorm_add_le _ _
      _ ≤ 1 + δ := add_le_add hX.spectralNorm_le_one hbound
  intro i j
  let ej : EuclideanSpace ℝ (Fin r) := EuclideanSpace.single j 1
  have hej_norm : ‖ej‖ = 1 := by simp [ej]
  have h1 : Xhat.singularValue (r - 1) * ‖Q.toEuclideanLin ej‖ ≤
      ‖Xhat.toEuclideanLin (Q.toEuclideanLin ej)‖ :=
    Matrix.singularValue_min_mul_norm_le_norm_apply hr Xhat (Q.toEuclideanLin ej)
  have h2 : ‖Xhat.toEuclideanLin (Q.toEuclideanLin ej)‖ = ‖(Xhat * Q).toEuclideanLin ej‖ := by
    congr 1; ext k; simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec_mulVec]
  have h3 : ‖(Xhat * Q).toEuclideanLin ej‖ ≤ (1 + δ) * ‖ej‖ :=
    (Matrix.norm_toEuclideanLin_le_spectralNorm (Xhat * Q) ej).trans
      (mul_le_mul_of_nonneg_right hXQ_norm (norm_nonneg _))
  rw [hej_norm, mul_one] at h3
  have hQej : ‖Q.toEuclideanLin ej‖ ≤ (1 + δ) / Xhat.singularValue (r - 1) :=
    (le_div_iff₀' hXhat_pos).mpr (by linarith)
  have hcoord : |Q i j| ≤ ‖Q.toEuclideanLin ej‖ := by
    have hsq : |Q i j| ^ 2 ≤ ‖Q.toEuclideanLin ej‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, sq_abs]
      refine Finset.single_le_sum (f := fun a ↦ ‖(Q.toEuclideanLin ej).ofLp a‖ ^ 2)
        (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i) |>.trans_eq' ?_
      simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, ej]
    exact (sq_le_sq₀ (abs_nonneg _) (norm_nonneg _)).mp hsq
  exact abs_le.mp (hcoord.trans hQej)

private lemma continuous_frobenius_norm_sq {m n : ℕ} {X : Type*} [TopologicalSpace X]
    (f : X → Matrix (Fin m) (Fin n) ℝ) (hf : Continuous f) :
    Continuous (fun x ↦ ‖f x‖ ^ 2) := by
  have hfun : (fun x ↦ ‖f x‖ ^ 2) = fun x ↦ ∑ i : Fin m, ∑ j : Fin n, (f x i j) ^ 2 := by
    funext x
    rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_real_inner_eq_sum_mul]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ (sq (f x i j)).symm
  rw [hfun]
  refine continuous_finsetSum _ fun i _ ↦ continuous_finsetSum _ fun j _ ↦ ?_
  exact ((continuous_apply j).comp ((continuous_apply i).comp hf)).pow 2

private lemma continuousOn_frobenius_norm_sq {m n : ℕ} {X : Type*} [TopologicalSpace X]
    {s : Set X} (f : X → Matrix (Fin m) (Fin n) ℝ) (hf : ContinuousOn f s) :
    ContinuousOn (fun x ↦ ‖f x‖ ^ 2) s := by
  have hfun : (fun x ↦ ‖f x‖ ^ 2) = fun x ↦ ∑ i : Fin m, ∑ j : Fin n, (f x i j) ^ 2 := by
    funext x
    rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_real_inner_eq_sum_mul]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ (sq (f x i j)).symm
  rw [hfun]
  refine continuousOn_finsetSum _ fun i _ ↦ continuousOn_finsetSum _ fun j _ ↦ ?_
  have hij : Continuous (fun A : Matrix (Fin m) (Fin n) ℝ ↦ A i j) :=
    (continuous_apply j).comp (continuous_apply i)
  exact (hij.continuousOn.comp hf (Set.mapsTo_univ _ _)).pow 2

private lemma continuousOn_matrix_inv_of_det_ne_zero {r : ℕ} {X : Type*} [TopologicalSpace X]
    {s : Set X} {f : X → Matrix (Fin r) (Fin r) ℝ} (hf : Continuous f)
    (hdet : ∀ x ∈ s, (f x).det ≠ 0) :
    ContinuousOn (fun x ↦ (f x)⁻¹) s := by
  have heq : (fun x ↦ (f x)⁻¹) = fun x ↦ ((f x).det)⁻¹ • (f x).adjugate := by
    funext x; rw [Matrix.inv_def, Ring.inverse_eq_inv]
  rw [heq]
  exact (ContinuousOn.inv₀ hf.matrix_det.continuousOn hdet).smul hf.matrix_adjugate.continuousOn

private lemma continuousOn_tuckerProd3_unfold1 {r₁ r₂ r₃ : ℕ} {X : Type*} [TopologicalSpace X]
    (G : Tensor3 r₁ r₂ r₃)
    {A₁ : X → Matrix (Fin r₁) (Fin r₁) ℝ} {A₂ : X → Matrix (Fin r₂) (Fin r₂) ℝ}
    {A₃ : X → Matrix (Fin r₃) (Fin r₃) ℝ}
    {s : Set X} (h₁ : ContinuousOn A₁ s) (h₂ : ContinuousOn A₂ s) (h₃ : ContinuousOn A₃ s) :
    ContinuousOn (fun x ↦ unfold1 (tuckerProd3 G (A₁ x) (A₂ x) (A₃ x))) s := by
  refine continuousOn_pi.2 fun i₁ ↦ continuousOn_pi.2 fun col ↦ ?_
  simp only [unfold1_apply, tuckerProd3_apply]
  refine continuousOn_finsetSum _ fun j₁ _ ↦ continuousOn_finsetSum _ fun j₂ _ ↦
    continuousOn_finsetSum _ fun j₃ _ ↦ ?_
  have c₁ := ((continuous_apply j₁).comp (continuous_apply i₁)).continuousOn.comp h₁
    (Set.mapsTo_univ _ _)
  have c₂ := ((continuous_apply j₂).comp
    (continuous_apply (finProdFinEquiv.symm col).1)).continuousOn.comp h₂ (Set.mapsTo_univ _ _)
  have c₃ := ((continuous_apply j₃).comp
    (continuous_apply (finProdFinEquiv.symm col).2)).continuousOn.comp h₃ (Set.mapsTo_univ _ _)
  exact ((c₁.mul c₂).mul c₃).mul continuousOn_const

private lemma isCompact_matrix_sublevel {m r : ℕ} (hr : 1 ≤ r)
    {X Xhat : Matrix (Fin m) (Fin r) ℝ} (hX : X.IsOrthonormalCols)
    {W : Matrix (Fin r) (Fin r) ℝ} {C δ : ℝ} (hδ : δ < 1)
    (hspec : ∀ Q : Matrix (Fin r) (Fin r) ℝ,
      ‖(Xhat * Q - X) * W‖ ^ 2 ≤ C → Matrix.spectralNorm (Xhat * Q - X) ≤ δ)
    (hne : ∃ Q₀ : Matrix (Fin r) (Fin r) ℝ, ‖(Xhat * Q₀ - X) * W‖ ^ 2 ≤ C) :
    IsCompact { Q : Matrix (Fin r) (Fin r) ℝ | ‖(Xhat * Q - X) * W‖ ^ 2 ≤ C } := by
  obtain ⟨Q₀, hQ₀⟩ := hne
  obtain ⟨_, _, hXhat_pos⟩ := det_ne_zero_of_spectralNorm_sub_lt_one hr hX hδ (hspec Q₀ hQ₀)
  let M : ℝ := (1 + δ) / Xhat.singularValue (r - 1)
  have hbox : IsCompact
      (Set.univ.pi fun _ : Fin r ↦ Set.univ.pi fun _ : Fin r ↦ Set.Icc (-M) M) :=
    isCompact_univ_pi fun _ ↦ isCompact_univ_pi fun _ ↦ isCompact_Icc
  have hcont : Continuous (fun Q : Matrix (Fin r) (Fin r) ℝ ↦ ‖(Xhat * Q - X) * W‖ ^ 2) :=
    continuous_frobenius_norm_sq _
      (((continuous_const.matrix_mul continuous_id).sub continuous_const).matrix_mul
        continuous_const)
  have hclosed : IsClosed { Q : Matrix (Fin r) (Fin r) ℝ | ‖(Xhat * Q - X) * W‖ ^ 2 ≤ C } :=
    isClosed_le hcont continuous_const
  refine hbox.of_isClosed_subset hclosed ?_
  intro Q hQ i _ j _
  exact matrix_entries_bounded_of_spectralNorm_sub hr hX (hspec Q hQ) hXhat_pos i j

private lemma spectralNorm_sub_le_of_mul_diag_frob {m r : ℕ}
    {A : Matrix (Fin m) (Fin r) ℝ} {d : Fin r → ℝ} {s C : ℝ}
    (hs : 0 < s) (hd : ∀ i, s ≤ d i) (hC : ‖A * Matrix.diagonal d‖ ^ 2 ≤ C)
    {δ : ℝ} (hδ : δ = Real.sqrt C / s) :
    Matrix.spectralNorm A ≤ δ := by
  have hC_nn : 0 ≤ C := le_trans (sq_nonneg _) hC
  have hAd : ‖A * Matrix.diagonal d‖ ≤ Real.sqrt C :=
    (sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mp (hC.trans_eq (Real.sq_sqrt hC_nn).symm)
  have hinv_norm : Matrix.spectralNorm (Matrix.diagonal (fun i : Fin r ↦ (d i)⁻¹)) ≤ s⁻¹ :=
    spectralNorm_diagonal_nonneg (fun i ↦ inv_nonneg.mpr (le_trans hs.le (hd i)))
      (inv_nonneg.mpr hs.le) (fun i ↦ inv_anti₀ hs (hd i))
  have hmul : A = (A * Matrix.diagonal d) * Matrix.diagonal (fun i : Fin r ↦ (d i)⁻¹) := by
    rw [Matrix.mul_assoc, Matrix.diagonal_mul_diagonal]
    have hdiag : Matrix.diagonal (fun i : Fin r ↦ d i * (d i)⁻¹) = 1 := by
      convert Matrix.diagonal_one (n := Fin r) (α := ℝ) using 2
      funext i; exact mul_inv_cancel₀ (lt_of_lt_of_le hs (hd i)).ne'
    rw [hdiag, Matrix.mul_one]
  calc Matrix.spectralNorm A
      ≤ ‖A‖ := Matrix.spectralNorm_le_frobenius_norm A
    _ = ‖(A * Matrix.diagonal d) * Matrix.diagonal (fun i : Fin r ↦ (d i)⁻¹)‖ := by rw [← hmul]
    _ ≤ ‖A * Matrix.diagonal d‖ * Matrix.spectralNorm (Matrix.diagonal (fun i ↦ (d i)⁻¹)) :=
        Matrix.frobenius_norm_mul_le_mul_spectralNorm _ _
    _ ≤ Real.sqrt C * s⁻¹ :=
        mul_le_mul hAd hinv_norm (Matrix.spectralNorm_nonneg _) (Real.sqrt_nonneg _)
    _ = δ := by rw [hδ, div_eq_mul_inv]

end CompactAlignmentHelpers

section Lemmas4And5

private lemma alignCostSq_eq {m n r₁ r₂ : ℕ} (Fhat F : FactorTriple m n r₁ r₂)
    (Q : Matrix.GeneralLinearGroup (Fin r₁) ℝ)
    (R : Matrix.GeneralLinearGroup (Fin r₂) ℝ) :
    alignCostSq Fhat F Q R =
      ‖Fhat.X₁ * (Q : Matrix (Fin r₁) (Fin r₁) ℝ) - F.X₁‖ ^ 2 +
      ‖Fhat.X₂ * (R : Matrix (Fin r₂) (Fin r₂) ℝ) - F.X₂‖ ^ 2 +
      tensorFrobNorm (tuckerProd3 Fhat.G
        ((Q⁻¹ : Matrix.GeneralLinearGroup (Fin r₁) ℝ) : Matrix (Fin r₁) (Fin r₁) ℝ)
        ((R⁻¹ : Matrix.GeneralLinearGroup (Fin r₂) ℝ) : Matrix (Fin r₂) (Fin r₂) ℝ)
        ((Q⁻¹ : Matrix.GeneralLinearGroup (Fin r₁) ℝ) : Matrix (Fin r₁) (Fin r₁) ℝ) -
        F.G) ^ 2 := by
  rw [alignCostSq_def, groupActFactor_def]

/-- **Lemma 8 (`lem:inf`)**: If `IsGroundTruthTucker F` (`1 ≤ r₁`, `1 ≤ r₂`) and
`factorDist Fhat F < min 1 (tensorSigmaMin F.tensor)`, there exist optimal alignment matrices
`Q ∈ GL(r₁)` and `R ∈ GL(r₂)` such that `IsAligned (groupActFactor Q R Fhat) F`. -/
theorem exists_optimal_alignment {m n r₁ r₂ : ℕ}
    {Fhat F : FactorTriple m n r₁ r₂}
    (hr₁ : 1 ≤ r₁) (hr₂ : 1 ≤ r₂) (hF : IsGroundTruthTucker F)
    (hdist : factorDist Fhat F < min 1 (tensorSigmaMin F.tensor)) :
    ∃ (Q : Matrix.GeneralLinearGroup (Fin r₁) ℝ)
      (R : Matrix.GeneralLinearGroup (Fin r₂) ℝ),
      IsAligned (groupActFactor Q R Fhat) F := by
  have hd_nn : 0 ≤ factorDist Fhat F := factorDist_nonneg Fhat F
  set d₀ : ℝ := (factorDist Fhat F + min 1 (tensorSigmaMin F.tensor)) / 2
  have hd_lt_d₀ : factorDist Fhat F < d₀ := by dsimp [d₀]; linarith
  have hd₀_lt : d₀ < min 1 (tensorSigmaMin F.tensor) := by dsimp [d₀]; linarith
  have hd₀_lt_one : d₀ < 1 := lt_of_lt_of_le hd₀_lt (min_le_left _ _)
  have hd₀_pos : 0 < d₀ := lt_of_le_of_lt hd_nn hd_lt_d₀
  have hsq_lt : factorDistSq Fhat F < d₀ ^ 2 := by
    have h1 := pow_lt_pow_left₀ hd_lt_d₀ hd_nn two_ne_zero
    rwa [factorDist_def, Real.sq_sqrt (factorDistSq_nonneg Fhat F)] at h1
  have hne : { v : ℝ | ∃ (Q : Matrix.GeneralLinearGroup (Fin r₁) ℝ)
      (R : Matrix.GeneralLinearGroup (Fin r₂) ℝ), v = alignCostSq Fhat F Q R }.Nonempty :=
    ⟨alignCostSq Fhat F 1 1, 1, 1, rfl⟩
  obtain ⟨v₀, ⟨Q₀, R₀, rfl⟩, hv₀⟩ := by
    rw [factorDistSq_def] at hsq_lt
    exact exists_lt_of_csInf_lt hne hsq_lt
  set C : ℝ := alignCostSq Fhat F Q₀ R₀
  have hC_nn : 0 ≤ C := alignCostSq_nonneg Fhat F Q₀ R₀
  have hC_lt_one : C < 1 := by
    have h1 : d₀ ^ 2 < 1 ^ 2 := pow_lt_pow_left₀ hd₀_lt_one hd₀_pos.le two_ne_zero
    linarith
  set δ : ℝ := Real.sqrt C
  have hδ_lt : δ < 1 := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_lt_sqrt hC_nn hC_lt_one
  have hδ_nn : 0 ≤ δ := Real.sqrt_nonneg C
  have hspec₁ : ∀ Q : Matrix (Fin r₁) (Fin r₁) ℝ,
      ‖(Fhat.X₁ * Q - F.X₁) * (1 : Matrix (Fin r₁) (Fin r₁) ℝ)‖ ^ 2 ≤ C →
      Matrix.spectralNorm (Fhat.X₁ * Q - F.X₁) ≤ δ := by
    intro Q hQ; rw [Matrix.mul_one] at hQ
    exact (Matrix.spectralNorm_le_frobenius_norm _).trans <|
      (sq_le_sq₀ (norm_nonneg _) hδ_nn).mp (hQ.trans_eq (Real.sq_sqrt hC_nn).symm)
  have hspec₂ : ∀ R : Matrix (Fin r₂) (Fin r₂) ℝ,
      ‖(Fhat.X₂ * R - F.X₂) * (1 : Matrix (Fin r₂) (Fin r₂) ℝ)‖ ^ 2 ≤ C →
      Matrix.spectralNorm (Fhat.X₂ * R - F.X₂) ≤ δ := by
    intro R hR; rw [Matrix.mul_one] at hR
    exact (Matrix.spectralNorm_le_frobenius_norm _).trans <|
      (sq_le_sq₀ (norm_nonneg _) hδ_nn).mp (hR.trans_eq (Real.sq_sqrt hC_nn).symm)
  have hmem_of_le : ∀ (Q' : Matrix.GeneralLinearGroup (Fin r₁) ℝ)
      (R' : Matrix.GeneralLinearGroup (Fin r₂) ℝ),
      alignCostSq Fhat F Q' R' ≤ C →
      ‖(Fhat.X₁ * (Q' : Matrix (Fin r₁) (Fin r₁) ℝ) - F.X₁) *
          (1 : Matrix (Fin r₁) (Fin r₁) ℝ)‖ ^ 2 ≤ C ∧
      ‖(Fhat.X₂ * (R' : Matrix (Fin r₂) (Fin r₂) ℝ) - F.X₂) *
          (1 : Matrix (Fin r₂) (Fin r₂) ℝ)‖ ^ 2 ≤ C := by
    intro Q' R' hle
    rw [alignCostSq_eq] at hle
    rw [Matrix.mul_one, Matrix.mul_one]
    have n1 := sq_nonneg ‖Fhat.X₁ * (Q' : Matrix (Fin r₁) (Fin r₁) ℝ) - F.X₁‖
    have n2 := sq_nonneg ‖Fhat.X₂ * (R' : Matrix (Fin r₂) (Fin r₂) ℝ) - F.X₂‖
    have n3 := sq_nonneg (tensorFrobNorm (tuckerProd3 Fhat.G
      ((Q'⁻¹ : Matrix.GeneralLinearGroup (Fin r₁) ℝ) : Matrix (Fin r₁) (Fin r₁) ℝ)
      ((R'⁻¹ : Matrix.GeneralLinearGroup (Fin r₂) ℝ) : Matrix (Fin r₂) (Fin r₂) ℝ)
      ((Q'⁻¹ : Matrix.GeneralLinearGroup (Fin r₁) ℝ) : Matrix (Fin r₁) (Fin r₁) ℝ) - F.G))
    exact ⟨by linarith, by linarith⟩
  obtain ⟨hQ₀_mem, hR₀_mem⟩ := hmem_of_le Q₀ R₀ le_rfl
  have hF' := (isGroundTruthTucker_def F).mp hF
  let S₁ : Set (Matrix (Fin r₁) (Fin r₁) ℝ) :=
    { Q | ‖(Fhat.X₁ * Q - F.X₁) * (1 : Matrix (Fin r₁) (Fin r₁) ℝ)‖ ^ 2 ≤ C }
  let S₂ : Set (Matrix (Fin r₂) (Fin r₂) ℝ) :=
    { R | ‖(Fhat.X₂ * R - F.X₂) * (1 : Matrix (Fin r₂) (Fin r₂) ℝ)‖ ^ 2 ≤ C }
  have hS₁_comp : IsCompact S₁ := isCompact_matrix_sublevel hr₁ hF'.1 hδ_lt hspec₁ ⟨_, hQ₀_mem⟩
  have hS₂_comp : IsCompact S₂ := isCompact_matrix_sublevel hr₂ hF'.2.1 hδ_lt hspec₂ ⟨_, hR₀_mem⟩
  have hdet₁ : ∀ Q ∈ S₁, Q.det ≠ 0 := fun Q hQ ↦
    (det_ne_zero_of_spectralNorm_sub_lt_one hr₁ hF'.1 hδ_lt (hspec₁ Q hQ)).1
  have hdet₂ : ∀ R ∈ S₂, R.det ≠ 0 := fun R hR ↦
    (det_ne_zero_of_spectralNorm_sub_lt_one hr₂ hF'.2.1 hδ_lt (hspec₂ R hR)).1
  let obj : Matrix (Fin r₁) (Fin r₁) ℝ × Matrix (Fin r₂) (Fin r₂) ℝ → ℝ := fun p ↦
    ‖Fhat.X₁ * p.1 - F.X₁‖ ^ 2 + ‖Fhat.X₂ * p.2 - F.X₂‖ ^ 2 +
      ‖unfold1 (tuckerProd3 Fhat.G p.1⁻¹ p.2⁻¹ p.1⁻¹ - F.G)‖ ^ 2
  have hobj_cont : ContinuousOn obj (S₁ ×ˢ S₂) := by
    refine ContinuousOn.add (ContinuousOn.add ?_ ?_) ?_
    · exact (continuous_frobenius_norm_sq _
        ((continuous_const.matrix_mul continuous_fst).sub continuous_const)).continuousOn
    · exact (continuous_frobenius_norm_sq _
        ((continuous_const.matrix_mul continuous_snd).sub continuous_const)).continuousOn
    · have hinv₁ := continuousOn_matrix_inv_of_det_ne_zero
        (continuous_fst : Continuous
          (fun p : Matrix (Fin r₁) (Fin r₁) ℝ × Matrix (Fin r₂) (Fin r₂) ℝ ↦ p.1))
        fun p (hp : p ∈ S₁ ×ˢ S₂) ↦ hdet₁ p.1 hp.1
      have hinv₂ := continuousOn_matrix_inv_of_det_ne_zero
        (continuous_snd : Continuous
          (fun p : Matrix (Fin r₁) (Fin r₁) ℝ × Matrix (Fin r₂) (Fin r₂) ℝ ↦ p.2))
        fun p (hp : p ∈ S₁ ×ˢ S₂) ↦ hdet₂ p.2 hp.2
      have hten := continuousOn_tuckerProd3_unfold1 Fhat.G hinv₁ hinv₂ hinv₁
      have heq : (fun p : Matrix (Fin r₁) (Fin r₁) ℝ × Matrix (Fin r₂) (Fin r₂) ℝ ↦
          unfold1 (tuckerProd3 Fhat.G p.1⁻¹ p.2⁻¹ p.1⁻¹ - F.G)) =
          fun p ↦ unfold1 (tuckerProd3 Fhat.G p.1⁻¹ p.2⁻¹ p.1⁻¹) - unfold1 F.G := by
        funext p; ext i col; simp [unfold1_apply]
      exact continuousOn_frobenius_norm_sq _ (by rw [heq]; exact hten.sub continuousOn_const)
  obtain ⟨⟨Qm, Rm⟩, hmem, hmin⟩ :=
    (hS₁_comp.prod hS₂_comp).exists_isMinOn ⟨⟨Q₀, R₀⟩, hQ₀_mem, hR₀_mem⟩ hobj_cont
  let Q := Matrix.GeneralLinearGroup.mk'' Qm (isUnit_iff_ne_zero.mpr (hdet₁ Qm hmem.1))
  let R := Matrix.GeneralLinearGroup.mk'' Rm (isUnit_iff_ne_zero.mpr (hdet₂ Rm hmem.2))
  have hobj_eq : ∀ (Q' : Matrix.GeneralLinearGroup (Fin r₁) ℝ)
      (R' : Matrix.GeneralLinearGroup (Fin r₂) ℝ),
      (Q' : Matrix (Fin r₁) (Fin r₁) ℝ) ∈ S₁ → (R' : Matrix (Fin r₂) (Fin r₂) ℝ) ∈ S₂ →
      alignCostSq Fhat F Q R ≤ alignCostSq Fhat F Q' R' := by
    intro Q' R' hQ' hR'
    have hcost_QR : alignCostSq Fhat F Q R = obj (Qm, Rm) := by
      rw [alignCostSq_eq]; dsimp only [obj]
      rw [tensorFrobNorm_eq_frobeniusNorm_unfold1,
        gl_inv_coe_eq_mat_inv Q (isUnit_iff_ne_zero.mpr (hdet₁ Qm hmem.1)),
        gl_inv_coe_eq_mat_inv R (isUnit_iff_ne_zero.mpr (hdet₂ Rm hmem.2))]
      rfl
    have hcost_Q'R' : alignCostSq Fhat F Q' R' =
        obj ((Q' : Matrix (Fin r₁) (Fin r₁) ℝ), (R' : Matrix (Fin r₂) (Fin r₂) ℝ)) := by
      rw [alignCostSq_eq]; dsimp only [obj]
      rw [tensorFrobNorm_eq_frobeniusNorm_unfold1,
        gl_inv_coe_eq_mat_inv Q' (isUnit_iff_ne_zero.mpr (hdet₁ _ hQ')),
        gl_inv_coe_eq_mat_inv R' (isUnit_iff_ne_zero.mpr (hdet₂ _ hR'))]
    rw [hcost_QR, hcost_Q'R']
    exact hmin ⟨hQ', hR'⟩
  have hle_all : ∀ (Q' : Matrix.GeneralLinearGroup (Fin r₁) ℝ)
      (R' : Matrix.GeneralLinearGroup (Fin r₂) ℝ),
      alignCostSq Fhat F Q R ≤ alignCostSq Fhat F Q' R' := by
    intro Q' R'
    by_cases hsub : alignCostSq Fhat F Q' R' ≤ C
    · obtain ⟨h1, h2⟩ := hmem_of_le Q' R' hsub
      exact hobj_eq Q' R' h1 h2
    · exact le_trans (hobj_eq Q₀ R₀ hQ₀_mem hR₀_mem) (le_of_not_ge hsub)
  refine ⟨Q, R, ?_⟩
  rw [isAligned_def, show alignCostSq (groupActFactor Q R Fhat) F 1 1 = alignCostSq Fhat F Q R by
    rw [alignCostSq_def, alignCostSq_def, groupActFactor_one_one],
    factorDist_groupActFactor Q R Fhat F]
  refine le_antisymm (factorDistSq_le_alignCostSq Fhat F Q R) ?_
  rw [factorDistSq_def]
  refine le_csInf hne ?_
  rintro v ⟨Q', R', rfl⟩
  exact hle_all Q' R'

/-- **Lemma 7 (`lem:scaled_inf`)**: If `X₁`, `X₂`, `X₃` have orthonormal columns,
`(unfold1 F.tensor).rank = r₁`, `(unfold2 F.tensor).rank = r₂`, `(unfold3 F.tensor).rank = r₃`,
and `scaledFactorDist Fhat F < tensor3SigmaMin F.tensor`, then there exist optimal alignment
matrices `Q₁ ∈ GL(r₁)`, `Q₂ ∈ GL(r₂)`, `Q₃ ∈ GL(r₃)` attaining `scaledFactorDistSq Fhat F`. -/
theorem exists_optimal_scaled_alignment {I₁ I₂ I₃ r₁ r₂ r₃ : ℕ}
    {Fhat F : TuckerFactor4 I₁ I₂ I₃ r₁ r₂ r₃}
    (hr₁ : 1 ≤ r₁) (hr₂ : 1 ≤ r₂) (hr₃ : 1 ≤ r₃)
    (hX₁ : F.X₁.IsOrthonormalCols) (hX₂ : F.X₂.IsOrthonormalCols) (hX₃ : F.X₃.IsOrthonormalCols)
    (hrk₁ : (unfold1 F.tensor).rank = r₁) (hrk₂ : (unfold2 F.tensor).rank = r₂)
    (hrk₃ : (unfold3 F.tensor).rank = r₃)
    (hdist : scaledFactorDist Fhat F < tensor3SigmaMin F.tensor) :
    ∃ (Q₁ : Matrix.GeneralLinearGroup (Fin r₁) ℝ)
      (Q₂ : Matrix.GeneralLinearGroup (Fin r₂) ℝ)
      (Q₃ : Matrix.GeneralLinearGroup (Fin r₃) ℝ),
      scaledFactorDistSq Fhat F = scaledAlignCostSq Fhat F Q₁ Q₂ Q₃ := by
  have hcost_nn : ∀ Q₁ Q₂ Q₃, 0 ≤ scaledAlignCostSq Fhat F Q₁ Q₂ Q₃ := by
    intro Q₁ Q₂ Q₃; rw [scaledAlignCostSq_def]; positivity
  have hne : { v : ℝ | ∃ (Q₁ : Matrix.GeneralLinearGroup (Fin r₁) ℝ)
      (Q₂ : Matrix.GeneralLinearGroup (Fin r₂) ℝ)
      (Q₃ : Matrix.GeneralLinearGroup (Fin r₃) ℝ),
      v = scaledAlignCostSq Fhat F Q₁ Q₂ Q₃ }.Nonempty :=
    ⟨scaledAlignCostSq Fhat F 1 1 1, 1, 1, 1, rfl⟩
  have hdistSq_nn : 0 ≤ scaledFactorDistSq Fhat F := by
    rw [scaledFactorDistSq_def]; apply Real.sInf_nonneg
    rintro v ⟨Q₁, Q₂, Q₃, rfl⟩; exact hcost_nn Q₁ Q₂ Q₃
  have hsmin_pos : 0 < tensor3SigmaMin F.tensor := by
    rw [tensor3SigmaMin_def, sigmaMinPos_def, sigmaMinPos_def, sigmaMinPos_def,
      hrk₁, hrk₂, hrk₃]
    simp only [Nat.lt_of_lt_of_le Nat.zero_lt_one hr₁, ↓reduceDIte,
      Nat.lt_of_lt_of_le Nat.zero_lt_one hr₂, Nat.lt_of_lt_of_le Nat.zero_lt_one hr₃]
    exact lt_min (Matrix.singularValue_pos_of_lt_rank (by rw [hrk₁]; omega))
      (lt_min (Matrix.singularValue_pos_of_lt_rank (by rw [hrk₂]; omega))
        (Matrix.singularValue_pos_of_lt_rank (by rw [hrk₃]; omega)))
  have hs₁ : ∀ i : Fin r₁, tensor3SigmaMin F.tensor ≤ (unfold1 F.tensor).singularValue i.1 := by
    intro i
    have hm : tensor3SigmaMin F.tensor ≤ (unfold1 F.tensor).singularValue (r₁ - 1) := by
      rw [tensor3SigmaMin_def, sigmaMinPos_def, hrk₁]
      simp only [Nat.lt_of_lt_of_le Nat.zero_lt_one hr₁, ↓reduceDIte]
      exact min_le_left _ _
    exact hm.trans (Matrix.singularValue_antitone _ (by omega))
  have hs₂ : ∀ i : Fin r₂, tensor3SigmaMin F.tensor ≤ (unfold2 F.tensor).singularValue i.1 := by
    intro i
    have hm : tensor3SigmaMin F.tensor ≤ (unfold2 F.tensor).singularValue (r₂ - 1) := by
      rw [tensor3SigmaMin_def]
      refine le_trans (min_le_right _ _) (le_trans (min_le_left _ _) ?_)
      rw [sigmaMinPos_def, hrk₂]
      simp only [Nat.lt_of_lt_of_le Nat.zero_lt_one hr₂, ↓reduceDIte, le_rfl]
    exact hm.trans (Matrix.singularValue_antitone _ (by omega))
  have hs₃ : ∀ i : Fin r₃, tensor3SigmaMin F.tensor ≤ (unfold3 F.tensor).singularValue i.1 := by
    intro i
    have hm : tensor3SigmaMin F.tensor ≤ (unfold3 F.tensor).singularValue (r₃ - 1) := by
      rw [tensor3SigmaMin_def]
      refine le_trans (min_le_right _ _) (le_trans (min_le_right _ _) ?_)
      rw [sigmaMinPos_def, hrk₃]
      simp only [Nat.lt_of_lt_of_le Nat.zero_lt_one hr₃, ↓reduceDIte, le_rfl]
    exact hm.trans (Matrix.singularValue_antitone _ (by omega))
  set s := tensor3SigmaMin F.tensor
  set d₀ := (scaledFactorDist Fhat F + s) / 2
  have hd_nn : 0 ≤ scaledFactorDist Fhat F := by rw [scaledFactorDist_def]; exact Real.sqrt_nonneg _
  have hd_lt_d₀ : scaledFactorDist Fhat F < d₀ := by dsimp [d₀]; linarith
  have hd₀_lt : d₀ < s := by dsimp [d₀]; linarith
  have hd₀_pos : 0 < d₀ := lt_of_le_of_lt hd_nn hd_lt_d₀
  have hsq_lt : scaledFactorDistSq Fhat F < d₀ ^ 2 := by
    have h1 := pow_lt_pow_left₀ hd_lt_d₀ hd_nn two_ne_zero
    rwa [scaledFactorDist_def, Real.sq_sqrt hdistSq_nn] at h1
  obtain ⟨v₀, ⟨Q₀₁, Q₀₂, Q₀₃, rfl⟩, hv₀⟩ := by
    rw [scaledFactorDistSq_def] at hsq_lt
    exact exists_lt_of_csInf_lt hne hsq_lt
  set C := scaledAlignCostSq Fhat F Q₀₁ Q₀₂ Q₀₃
  have hC_lt_s2 : C < s ^ 2 := lt_trans hv₀ (pow_lt_pow_left₀ hd₀_lt hd₀_pos.le two_ne_zero)
  set δ := Real.sqrt C / s
  have hδ_lt : δ < 1 := by rw [div_lt_one hsmin_pos, Real.sqrt_lt' hsmin_pos]; exact hC_lt_s2
  have hspec₁ : ∀ Q : Matrix (Fin r₁) (Fin r₁) ℝ,
      ‖(Fhat.X₁ * Q - F.X₁) * modeSigmaMat1 F‖ ^ 2 ≤ C →
      Matrix.spectralNorm (Fhat.X₁ * Q - F.X₁) ≤ δ := by
    intro Q hQ; rw [modeSigmaMat1_def] at hQ
    exact spectralNorm_sub_le_of_mul_diag_frob hsmin_pos hs₁ hQ rfl
  have hspec₂ : ∀ Q : Matrix (Fin r₂) (Fin r₂) ℝ,
      ‖(Fhat.X₂ * Q - F.X₂) * modeSigmaMat2 F‖ ^ 2 ≤ C →
      Matrix.spectralNorm (Fhat.X₂ * Q - F.X₂) ≤ δ := by
    intro Q hQ; rw [modeSigmaMat2_def] at hQ
    exact spectralNorm_sub_le_of_mul_diag_frob hsmin_pos hs₂ hQ rfl
  have hspec₃ : ∀ Q : Matrix (Fin r₃) (Fin r₃) ℝ,
      ‖(Fhat.X₃ * Q - F.X₃) * modeSigmaMat3 F‖ ^ 2 ≤ C →
      Matrix.spectralNorm (Fhat.X₃ * Q - F.X₃) ≤ δ := by
    intro Q hQ; rw [modeSigmaMat3_def] at hQ
    exact spectralNorm_sub_le_of_mul_diag_frob hsmin_pos hs₃ hQ rfl
  have hmem0 : ∀ (A₁ : Matrix.GeneralLinearGroup (Fin r₁) ℝ)
      (A₂ : Matrix.GeneralLinearGroup (Fin r₂) ℝ) (A₃ : Matrix.GeneralLinearGroup (Fin r₃) ℝ),
      scaledAlignCostSq Fhat F A₁ A₂ A₃ ≤ C →
      ‖(Fhat.X₁ * (A₁ : Matrix (Fin r₁) (Fin r₁) ℝ) - F.X₁) * modeSigmaMat1 F‖ ^ 2 ≤ C ∧
      ‖(Fhat.X₂ * (A₂ : Matrix (Fin r₂) (Fin r₂) ℝ) - F.X₂) * modeSigmaMat2 F‖ ^ 2 ≤ C ∧
      ‖(Fhat.X₃ * (A₃ : Matrix (Fin r₃) (Fin r₃) ℝ) - F.X₃) * modeSigmaMat3 F‖ ^ 2 ≤ C := by
    intro A₁ A₂ A₃ hle
    rw [scaledAlignCostSq_def] at hle
    have n1 := sq_nonneg ‖(Fhat.X₁ * (A₁ : Matrix (Fin r₁) (Fin r₁) ℝ) - F.X₁) * modeSigmaMat1 F‖
    have n2 := sq_nonneg ‖(Fhat.X₂ * (A₂ : Matrix (Fin r₂) (Fin r₂) ℝ) - F.X₂) * modeSigmaMat2 F‖
    have n3 := sq_nonneg ‖(Fhat.X₃ * (A₃ : Matrix (Fin r₃) (Fin r₃) ℝ) - F.X₃) * modeSigmaMat3 F‖
    have n4 := sq_nonneg (tensorFrobNorm (tuckerProd3 Fhat.G
      ((A₁⁻¹ : Matrix.GeneralLinearGroup (Fin r₁) ℝ) : Matrix (Fin r₁) (Fin r₁) ℝ)
      ((A₂⁻¹ : Matrix.GeneralLinearGroup (Fin r₂) ℝ) : Matrix (Fin r₂) (Fin r₂) ℝ)
      ((A₃⁻¹ : Matrix.GeneralLinearGroup (Fin r₃) ℝ) : Matrix (Fin r₃) (Fin r₃) ℝ) - F.G))
    exact ⟨by linarith, by linarith, by linarith⟩
  obtain ⟨hQ₀₁_mem, hQ₀₂_mem, hQ₀₃_mem⟩ := hmem0 Q₀₁ Q₀₂ Q₀₃ le_rfl
  let S₁ : Set (Matrix (Fin r₁) (Fin r₁) ℝ) :=
    { Q | ‖(Fhat.X₁ * Q - F.X₁) * modeSigmaMat1 F‖ ^ 2 ≤ C }
  let S₂ : Set (Matrix (Fin r₂) (Fin r₂) ℝ) :=
    { Q | ‖(Fhat.X₂ * Q - F.X₂) * modeSigmaMat2 F‖ ^ 2 ≤ C }
  let S₃ : Set (Matrix (Fin r₃) (Fin r₃) ℝ) :=
    { Q | ‖(Fhat.X₃ * Q - F.X₃) * modeSigmaMat3 F‖ ^ 2 ≤ C }
  have hS₁ : IsCompact S₁ := isCompact_matrix_sublevel hr₁ hX₁ hδ_lt hspec₁ ⟨_, hQ₀₁_mem⟩
  have hS₂ : IsCompact S₂ := isCompact_matrix_sublevel hr₂ hX₂ hδ_lt hspec₂ ⟨_, hQ₀₂_mem⟩
  have hS₃ : IsCompact S₃ := isCompact_matrix_sublevel hr₃ hX₃ hδ_lt hspec₃ ⟨_, hQ₀₃_mem⟩
  have hdet₁ : ∀ Q ∈ S₁, Q.det ≠ 0 := fun Q hQ ↦
    (det_ne_zero_of_spectralNorm_sub_lt_one hr₁ hX₁ hδ_lt (hspec₁ Q hQ)).1
  have hdet₂ : ∀ Q ∈ S₂, Q.det ≠ 0 := fun Q hQ ↦
    (det_ne_zero_of_spectralNorm_sub_lt_one hr₂ hX₂ hδ_lt (hspec₂ Q hQ)).1
  have hdet₃ : ∀ Q ∈ S₃, Q.det ≠ 0 := fun Q hQ ↦
    (det_ne_zero_of_spectralNorm_sub_lt_one hr₃ hX₃ hδ_lt (hspec₃ Q hQ)).1
  let P := Matrix (Fin r₁) (Fin r₁) ℝ × Matrix (Fin r₂) (Fin r₂) ℝ × Matrix (Fin r₃) (Fin r₃) ℝ
  let obj : P → ℝ := fun p ↦
    ‖(Fhat.X₁ * p.1 - F.X₁) * modeSigmaMat1 F‖ ^ 2 +
    ‖(Fhat.X₂ * p.2.1 - F.X₂) * modeSigmaMat2 F‖ ^ 2 +
    ‖(Fhat.X₃ * p.2.2 - F.X₃) * modeSigmaMat3 F‖ ^ 2 +
    ‖unfold1 (tuckerProd3 Fhat.G p.1⁻¹ p.2.1⁻¹ p.2.2⁻¹ - F.G)‖ ^ 2
  have hobj_cont : ContinuousOn obj (S₁ ×ˢ (S₂ ×ˢ S₃)) := by
    refine ContinuousOn.add (ContinuousOn.add (ContinuousOn.add ?_ ?_) ?_) ?_
    · exact (continuous_frobenius_norm_sq _ (((continuous_const.matrix_mul continuous_fst).sub
        continuous_const).matrix_mul continuous_const)).continuousOn
    · exact (continuous_frobenius_norm_sq _ (((continuous_const.matrix_mul
        (continuous_fst.comp continuous_snd)).sub continuous_const).matrix_mul
        continuous_const)).continuousOn
    · exact (continuous_frobenius_norm_sq _ (((continuous_const.matrix_mul
        (continuous_snd.comp continuous_snd)).sub continuous_const).matrix_mul
        continuous_const)).continuousOn
    · have hi₁ := continuousOn_matrix_inv_of_det_ne_zero
        (continuous_fst : Continuous (fun p : P ↦ p.1)) fun p (hp : p ∈ S₁ ×ˢ (S₂ ×ˢ S₃)) ↦
        hdet₁ p.1 hp.1
      have hi₂ := continuousOn_matrix_inv_of_det_ne_zero
        (continuous_fst.comp continuous_snd : Continuous (fun p : P ↦ p.2.1))
        fun p (hp : p ∈ S₁ ×ˢ (S₂ ×ˢ S₃)) ↦ hdet₂ p.2.1 hp.2.1
      have hi₃ := continuousOn_matrix_inv_of_det_ne_zero
        (continuous_snd.comp continuous_snd : Continuous (fun p : P ↦ p.2.2))
        fun p (hp : p ∈ S₁ ×ˢ (S₂ ×ˢ S₃)) ↦ hdet₃ p.2.2 hp.2.2
      have hten := continuousOn_tuckerProd3_unfold1 Fhat.G hi₁ hi₂ hi₃
      have heq : (fun p : P ↦ unfold1 (tuckerProd3 Fhat.G p.1⁻¹ p.2.1⁻¹ p.2.2⁻¹ - F.G)) =
          fun p ↦ unfold1 (tuckerProd3 Fhat.G p.1⁻¹ p.2.1⁻¹ p.2.2⁻¹) - unfold1 F.G := by
        funext p; ext i col; simp [unfold1_apply]
      exact continuousOn_frobenius_norm_sq _ (by rw [heq]; exact hten.sub continuousOn_const)
  obtain ⟨⟨Qm₁, Qm₂, Qm₃⟩, hmem, hmin⟩ := (hS₁.prod (hS₂.prod hS₃)).exists_isMinOn
    ⟨⟨Q₀₁, Q₀₂, Q₀₃⟩, hQ₀₁_mem, hQ₀₂_mem, hQ₀₃_mem⟩ hobj_cont
  let Q₁ := Matrix.GeneralLinearGroup.mk'' Qm₁ (isUnit_iff_ne_zero.mpr (hdet₁ Qm₁ hmem.1))
  let Q₂ := Matrix.GeneralLinearGroup.mk'' Qm₂ (isUnit_iff_ne_zero.mpr (hdet₂ Qm₂ hmem.2.1))
  let Q₃ := Matrix.GeneralLinearGroup.mk'' Qm₃ (isUnit_iff_ne_zero.mpr (hdet₃ Qm₃ hmem.2.2))
  have hobj_le : ∀ (Q'₁ : Matrix.GeneralLinearGroup (Fin r₁) ℝ)
      (Q'₂ : Matrix.GeneralLinearGroup (Fin r₂) ℝ)
      (Q'₃ : Matrix.GeneralLinearGroup (Fin r₃) ℝ),
      (Q'₁ : Matrix (Fin r₁) (Fin r₁) ℝ) ∈ S₁ → (Q'₂ : Matrix (Fin r₂) (Fin r₂) ℝ) ∈ S₂ →
      (Q'₃ : Matrix (Fin r₃) (Fin r₃) ℝ) ∈ S₃ →
      scaledAlignCostSq Fhat F Q₁ Q₂ Q₃ ≤ scaledAlignCostSq Fhat F Q'₁ Q'₂ Q'₃ := by
    intro Q'₁ Q'₂ Q'₃ h1 h2 h3
    have hc1 : scaledAlignCostSq Fhat F Q₁ Q₂ Q₃ = obj (Qm₁, Qm₂, Qm₃) := by
      rw [scaledAlignCostSq_def, tensorFrobNorm_eq_frobeniusNorm_unfold1]
      dsimp only [obj]
      rw [gl_inv_coe_eq_mat_inv Q₁ (isUnit_iff_ne_zero.mpr (hdet₁ _ hmem.1)),
        gl_inv_coe_eq_mat_inv Q₂ (isUnit_iff_ne_zero.mpr (hdet₂ _ hmem.2.1)),
        gl_inv_coe_eq_mat_inv Q₃ (isUnit_iff_ne_zero.mpr (hdet₃ _ hmem.2.2))]
      rfl
    have hc2 : scaledAlignCostSq Fhat F Q'₁ Q'₂ Q'₃ = obj (Q'₁, Q'₂, Q'₃) := by
      rw [scaledAlignCostSq_def, tensorFrobNorm_eq_frobeniusNorm_unfold1]
      dsimp only [obj]
      rw [gl_inv_coe_eq_mat_inv Q'₁ (isUnit_iff_ne_zero.mpr (hdet₁ _ h1)),
        gl_inv_coe_eq_mat_inv Q'₂ (isUnit_iff_ne_zero.mpr (hdet₂ _ h2)),
        gl_inv_coe_eq_mat_inv Q'₃ (isUnit_iff_ne_zero.mpr (hdet₃ _ h3))]
    rw [hc1, hc2]
    exact hmin ⟨h1, h2, h3⟩
  refine ⟨Q₁, Q₂, Q₃, le_antisymm ?_ ?_⟩
  · rw [scaledFactorDistSq_def]
    refine csInf_le ⟨0, fun v ⟨A, B, C', hv⟩ ↦ hv ▸ hcost_nn A B C'⟩ ⟨Q₁, Q₂, Q₃, rfl⟩
  · rw [scaledFactorDistSq_def]
    refine le_csInf hne ?_
    rintro v ⟨Q'₁, Q'₂, Q'₃, rfl⟩
    by_cases hle : scaledAlignCostSq Fhat F Q'₁ Q'₂ Q'₃ ≤ C
    · obtain ⟨hm1, hm2, hm3⟩ := hmem0 Q'₁ Q'₂ Q'₃ hle
      exact hobj_le Q'₁ Q'₂ Q'₃ hm1 hm2 hm3
    · exact le_trans (hobj_le Q₀₁ Q₀₂ Q₀₃ hQ₀₁_mem hQ₀₂_mem hQ₀₃_mem) (le_of_not_ge hle)

end Lemmas4And5

end Papers.arxiv_2608_05463

end
