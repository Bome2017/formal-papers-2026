module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Atirat Meunson, Tanapat Deesuwan,
   "Cumulant-based quantum relative Rényi functional", arXiv:2606.31205 (v1),
   https://arxiv.org/abs/2606.31205. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_31205.Defs

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm
import TauCeti.Analysis.Matrix.Exponential.Log
import TauCeti.Analysis.Matrix.FunctionalCalculus
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.Analysis.Matrix.Spectrum
import TauCeti.Analysis.Normed.Algebra.Basic
import TauCeti.Analysis.Normed.Algebra.MatrixExponential

/-!
# Regularization Recovery Limit for the Cumulant-Based Quantum Relative Rényi Functional

Formalizes the `ε → 0⁺` regularization recovery limit of the cumulant-based quantum relative Rényi
functional for all admissible density-matrix pairs (including rank-deficient pairs with strict
support inclusion `supp(ρ) ⊊ supp(σ)`), under standard Lean axioms, from Section 4 of Meunson and
Deesuwan, *"Cumulant-based quantum relative Rényi functional"* (`arXiv:2606.31205v1`).

## Main declarations

- `tendsto_cuQGenFun_regState_zero_right`: `cuQGenFun (regState ρ ε) (regState σ ε) τ` converges to
  `cuQGenFun ρ σ τ` as `ε → 0⁺` for `τ > 0` and any admissible pair `(ρ, σ)`.
- `tendsto_regCuQRenyi_zero_right`: `regCuQRenyi α ρ σ ε → cuQRenyiReal α ρ σ` as `ε → 0⁺` for
  `α > 1` and any admissible pair `(ρ, σ)`.

## Source correspondence

Corresponds to `section04.tex` (`arXiv:2606.31205v1`, lines 70–71):
recovery of `S_α^Q(ρ ‖ σ)` as `ε → 0⁺` from the regularized functional `S_α^Q(ρ_ε ‖ σ_ε)` on the
studied regime `α > 1` and `supp(ρ) ⊆ supp(σ)`.

## Formalization Notes

None.
-/

public section
noncomputable section

open Filter Matrix NormedSpace Topology
open scoped ComplexOrder InnerProductSpace Matrix MatrixOrder

namespace Papers.arxiv_2606_31205

/-! ### Section 1: Matrix Exponential, Functional Calculus, Block, and Duhamel Helpers -/
section MatrixHelpers

open scoped Matrix.Norms.L2Operator

private lemma trace_conj_mul_conj {m k : Type*} [Fintype m] [DecidableEq m] [Fintype k]
    {W : Matrix m k ℂ} (hW2 : W * Wᴴ = 1) (X Y : Matrix m m ℂ) :
    ((Wᴴ * X * W) * (Wᴴ * Y * W)).trace = (X * Y).trace := by
  calc ((Wᴴ * X * W) * (Wᴴ * Y * W)).trace
      = (W * (Wᴴ * X * (W * Wᴴ) * Y)).trace := by
        rw [← Matrix.mul_assoc, trace_mul_comm _ W]; simp only [Matrix.mul_assoc]
    _ = (X * Y).trace := by
        rw [hW2, Matrix.mul_one, ← Matrix.mul_assoc W, ← Matrix.mul_assoc W Wᴴ, hW2, Matrix.one_mul]

private lemma exp_conj_of_unitary {m k : Type*} [Fintype m] [DecidableEq m]
    [Fintype k] [DecidableEq k] {W : Matrix m k ℂ} (hW1 : Wᴴ * W = 1) (hW2 : W * Wᴴ = 1)
    (A : Matrix m m ℂ) : exp (Wᴴ * A * W) = Wᴴ * exp A * W := by
  let _ : NormedAlgebra ℝ (Matrix m m ℂ) := Matrix.l2OpNormedAlgebraReal
  let _ : NormedAlgebra ℝ (Matrix k k ℂ) := Matrix.l2OpNormedAlgebraReal
  have hpow (r : ℕ) : (Wᴴ * A * W) ^ r = Wᴴ * A ^ r * W := by
    induction r with
    | zero => rw [pow_zero, pow_zero, Matrix.mul_one, hW1]
    | succ r ih =>
      rw [pow_succ, pow_succ, ih]
      calc Wᴴ * A ^ r * W * (Wᴴ * A * W) = Wᴴ * A ^ r * (W * Wᴴ) * A * W := by
            simp only [Matrix.mul_assoc]
        _ = Wᴴ * (A ^ r * A) * W := by rw [hW2, Matrix.mul_one]; simp only [Matrix.mul_assoc]
  let f : Matrix m m ℂ →L[ℝ] Matrix k k ℂ :=
    { toFun := fun X ↦ Wᴴ * X * W
      map_add' := fun _ _ ↦ by rw [Matrix.mul_add, Matrix.add_mul]
      map_smul' := fun _ _ ↦ by simp [Matrix.mul_smul, Matrix.smul_mul]
      cont := (continuous_const.matrix_mul continuous_id).matrix_mul continuous_const }
  have hsum : HasSum (fun r : ℕ ↦ (r.factorial⁻¹ : ℝ) • (Wᴴ * A * W) ^ r) (Wᴴ * exp A * W) := by
    convert (exp_series_hasSum_exp' (𝕂 := ℝ) A).map f.toAddMonoidHom f.continuous using 1
    · funext r
      change (r.factorial⁻¹ : ℝ) • (Wᴴ * A * W) ^ r = Wᴴ * ((r.factorial⁻¹ : ℝ) • A ^ r) * W
      rw [hpow r, Matrix.mul_smul, Matrix.smul_mul]
    · rfl
  exact (exp_series_hasSum_exp' (𝕂 := ℝ) (Wᴴ * A * W)).unique hsum

private lemma cfc_conj_of_unitary {m k : Type*} [Fintype m] [DecidableEq m]
    [Fintype k] [DecidableEq k] {W : Matrix m k ℂ} (hW1 : Wᴴ * W = 1) (hW2 : W * Wᴴ = 1)
    {A : Matrix m m ℂ} (hA : A.IsHermitian) (f : ℝ → ℝ) :
    cfc f (Wᴴ * A * W) = Wᴴ * cfc f A * W := by
  have hB : (Wᴴ * A * W).IsHermitian := by
    rw [IsHermitian, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, hA.eq,
      Matrix.mul_assoc]
  have hint : A * W = W * (Wᴴ * A * W) := by
    rw [← Matrix.mul_assoc W, ← Matrix.mul_assoc W Wᴴ, hW2, Matrix.one_mul]
  calc cfc f (Wᴴ * A * W) = Wᴴ * (W * cfc f (Wᴴ * A * W)) := by
        rw [← Matrix.mul_assoc, hW1, Matrix.one_mul]
    _ = Wᴴ * cfc f A * W := by rw [← hA.cfc_mul_eq_mul_cfc hB hint f, Matrix.mul_assoc]

private lemma cfc_diagonal_ofReal {s : Type*} [Fintype s] [DecidableEq s] (f : ℝ → ℝ) (d : s → ℝ) :
    cfc f (diagonal fun k : s ↦ (d k : ℂ)) = diagonal fun k : s ↦ (f (d k) : ℂ) := by
  set D : Matrix s s ℂ := diagonal fun k ↦ (d k : ℂ)
  have hD : D.IsHermitian := by
    ext i j; by_cases h : i = j
    · subst h; simp [D, conjTranspose_apply]
    · simp [D, conjTranspose_apply, h, Ne.symm h]
  ext i k
  have heig : toEuclideanLin D (PiLp.single 2 k (1 : ℂ)) = (d k : ℂ) • PiLp.single 2 k (1 : ℂ) := by
    apply WithLp.ofLp_injective 2; ext j; simp [D, toLpLin_apply, PiLp.single_apply, eq_comm]
  have hact := congrArg (fun v : EuclideanSpace ℂ s ↦ v.ofLp i)
    (hD.toEuclideanLin_cfc_apply_of_apply_eq_smul f heig)
  by_cases hik : i = k
  · subst hik; simpa [toLpLin_apply, mulVec_single, PiLp.single_apply] using hact
  · simpa [toLpLin_apply, mulVec_single, PiLp.single_apply, hik] using hact

private lemma exp_diagonal_ofReal {s : Type*} [Fintype s] [DecidableEq s] (d : s → ℝ) :
    exp (diagonal fun k : s ↦ (d k : ℂ)) = diagonal fun k : s ↦ Complex.exp (d k : ℂ) := by
  rw [exp_diagonal]; congr 1; funext k
  simpa only [Pi.coe_exp] using (congrFun Complex.exp_eq_exp_ℂ (d k : ℂ)).symm

private lemma exp_real_smul_one {s : Type*} [Fintype s] [DecidableEq s] (c : ℝ) :
    exp (c • (1 : Matrix s s ℂ)) = Real.exp c • (1 : Matrix s s ℂ) := by
  rw [show c • (1 : Matrix s s ℂ) = diagonal fun _ : s ↦ (c : ℂ) by
      ext i j; by_cases h : i = j <;> simp [h], exp_diagonal_ofReal]
  ext i j; by_cases h : i = j
  · subst h; simp [Complex.ofReal_exp]
  · simp [h]

private lemma isHermitian_real_smul {s : Type*} {A : Matrix s s ℂ} (hA : A.IsHermitian) (r : ℝ) :
    (r • A).IsHermitian := by rw [IsHermitian, conjTranspose_smul, star_trivial, hA.eq]

private lemma l2_opNorm_exp_smul_le_of_eigenvalues_le {s : Type*} [Fintype s] [DecidableEq s]
    {A : Matrix s s ℂ} (hA : A.IsHermitian) {C t : ℝ} (ht : 0 ≤ t)
    (hC : ∀ i, hA.eigenvalues i ≤ C) : ‖exp (t • A)‖ ≤ Real.exp (t * C) := by
  have h1 : exp (t • A) = cfc (fun x : ℝ ↦ Real.exp (t * x)) A := by
    rw [← (isHermitian_real_smul hA t).cfc_exp,
      ← cfc_comp_smul t Real.exp _ Real.continuous_exp.continuousOn hA.isSelfAdjoint]; rfl
  rw [h1, hA.cfc_eq, IsHermitian.cfc, Unitary.conjStarAlgAut_apply, ← Unitary.coe_star,
    CStarRing.norm_mul_coe_unitary, CStarRing.norm_coe_unitary_mul, l2_opNorm_diagonal]
  refine (pi_norm_le_iff_of_nonneg (Real.exp_pos _).le).mpr fun i ↦ ?_
  dsimp only [Function.comp_apply]
  rw [RCLike.norm_ofReal, abs_of_pos (Real.exp_pos _)]
  exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hC i) ht)

private lemma l2_opNorm_exp_smul_le_of_norm {s : Type*} [Fintype s] [DecidableEq s]
    {A : Matrix s s ℂ} (hA : A.IsHermitian) {C t : ℝ} (ht : 0 ≤ t) (hA_le : ‖A‖ ≤ C) :
    ‖exp (t • A)‖ ≤ Real.exp (t * C) :=
  l2_opNorm_exp_smul_le_of_eigenvalues_le hA ht fun i ↦ by
    have h1 : |hA.eigenvalues i| ≤ ‖A‖ := by
      rw [hA.l2_opNorm_eq_norm_eigenvalues]
      simpa [Real.norm_eq_abs] using norm_le_pi_norm hA.eigenvalues i
    exact (le_abs_self _).trans (h1.trans hA_le)

private lemma eigenvalues_le_of_diag_sub {s : Type*} [Fintype s] [DecidableEq s]
    {H L : Matrix s s ℂ} {d : s → ℝ} (hH : H.IsHermitian) (hd : ∀ x, d x ≤ 0)
    (heq : H = diagonal (fun x ↦ (d x : ℂ)) - L) (i : s) : hH.eigenvalues i ≤ ‖L‖ := by
  let v : EuclideanSpace ℂ s := hH.eigenvectorBasis i
  have hv1 : ‖v‖ = 1 := hH.eigenvectorBasis.norm_eq_one i
  have hHv : H.toEuclideanLin v = (hH.eigenvalues i : ℂ) • v := by
    apply WithLp.ofLp_injective 2
    simpa [v, toLpLin_apply, RCLike.real_smul_eq_coe_smul] using hH.mulVec_eigenvectorBasis i
  have hre_H : (⟪v, H.toEuclideanLin v⟫_ℂ).re = hH.eigenvalues i := by
    rw [hHv, inner_smul_right, inner_self_eq_norm_sq_to_K, hv1]; simp
  have hre_D : (⟪v, (diagonal fun x ↦ (d x : ℂ)).toEuclideanLin v⟫_ℂ).re ≤ 0 := by
    have hsum : (⟪v, (diagonal fun x ↦ (d x : ℂ)).toEuclideanLin v⟫_ℂ).re =
        ∑ x : s, d x * ‖v.ofLp x‖ ^ 2 := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Complex.re_sum]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      simp only [toLpLin_apply, mulVec_diagonal, Pi.star_apply, RCLike.star_def]
      rw [show (d x : ℂ) * v.ofLp x * starRingEnd ℂ (v.ofLp x) =
          ((d x * ‖v.ofLp x‖ ^ 2 : ℝ) : ℂ) by
        rw [mul_assoc, Complex.mul_conj, Complex.normSq_eq_norm_sq, ← Complex.ofReal_mul]]
      exact Complex.ofReal_re _
    rw [hsum]; exact Finset.sum_nonpos fun x _ ↦ mul_nonpos_of_nonpos_of_nonneg (hd x) (sq_nonneg _)
  have hLv : ‖L.toEuclideanLin v‖ ≤ ‖L‖ := by
    change ‖(EuclideanSpace.equiv s ℂ).symm (L *ᵥ v.ofLp)‖ ≤ ‖L‖
    simpa [hv1] using L.l2_opNorm_mulVec v
  have hre_L : -(⟪v, L.toEuclideanLin v⟫_ℂ).re ≤ ‖L‖ :=
    calc -(⟪v, L.toEuclideanLin v⟫_ℂ).re ≤ |(⟪v, L.toEuclideanLin v⟫_ℂ).re| := neg_le_abs _
      _ ≤ ‖⟪v, L.toEuclideanLin v⟫_ℂ‖ := Complex.abs_re_le_norm _
      _ ≤ ‖v‖ * ‖L.toEuclideanLin v‖ := norm_inner_le_norm _ _
      _ ≤ ‖L‖ := by rwa [hv1, one_mul]
  rw [← hre_H, heq, map_sub, LinearMap.sub_apply, inner_sub_right, Complex.sub_re]; linarith

private lemma fromBlocks_sub {a b : Type*} (A₁ A₂ : Matrix a a ℂ) (B₁ B₂ : Matrix a b ℂ)
    (C₁ C₂ : Matrix b a ℂ) (D₁ D₂ : Matrix b b ℂ) :
    fromBlocks A₁ B₁ C₁ D₁ - fromBlocks A₂ B₂ C₂ D₂ =
      fromBlocks (A₁ - A₂) (B₁ - B₂) (C₁ - C₂) (D₁ - D₂) := by
  ext (i | i) (j | j) <;> simp

private lemma fromBlocks_zero_pow {a b : Type*} [Fintype a] [DecidableEq a]
    [Fintype b] [DecidableEq b] (A : Matrix a a ℂ) (B : Matrix b b ℂ) (k : ℕ) :
    (fromBlocks A 0 0 B) ^ k = fromBlocks (A ^ k) 0 0 (B ^ k) := by
  induction k with
  | zero => rw [pow_zero, pow_zero, pow_zero, fromBlocks_one]
  | succ k ih => rw [pow_succ, pow_succ, pow_succ, ih, fromBlocks_multiply]; simp

private lemma exp_fromBlocks_zero {a b : Type*} [Fintype a] [DecidableEq a]
    [Fintype b] [DecidableEq b] (A : Matrix a a ℂ) (B : Matrix b b ℂ) :
    exp (fromBlocks A 0 0 B) = fromBlocks (exp A) 0 0 (exp B) := by
  ext (i | i) (j | j)
  · exact exp_apply_eq_of_forall_pow_apply_eq (fromBlocks A 0 0 B) A
      (Sum.inl i) (Sum.inl j) i j (fun k ↦ by rw [fromBlocks_zero_pow]; rfl)
  · rw [fromBlocks_apply₁₂, Matrix.zero_apply]
    refine (exp_series_hasSum_exp_apply (fromBlocks A 0 0 B) (Sum.inl i) (Sum.inr j)).unique ?_
    convert hasSum_zero with k
    rw [fromBlocks_zero_pow, fromBlocks_apply₁₂, Matrix.zero_apply, smul_zero]
  · rw [fromBlocks_apply₂₁, Matrix.zero_apply]
    refine (exp_series_hasSum_exp_apply (fromBlocks A 0 0 B) (Sum.inr i) (Sum.inl j)).unique ?_
    convert hasSum_zero with k
    rw [fromBlocks_zero_pow, fromBlocks_apply₂₁, Matrix.zero_apply, smul_zero]
  · exact exp_apply_eq_of_forall_pow_apply_eq (fromBlocks A 0 0 B) B
      (Sum.inr i) (Sum.inr j) i j (fun k ↦ by rw [fromBlocks_zero_pow]; rfl)

private lemma cfc_fromBlocks_zero {a b : Type*} [Fintype a] [DecidableEq a]
    [Fintype b] [DecidableEq b] {A : Matrix a a ℂ} {B : Matrix b b ℂ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) (f : ℝ → ℝ) :
    cfc f (fromBlocks A 0 0 B) = fromBlocks (cfc f A) 0 0 (cfc f B) := by
  have hH : (fromBlocks A 0 0 B).IsHermitian := by
    simp only [IsHermitian, fromBlocks_conjTranspose, conjTranspose_zero, hA.eq, hB.eq]
  let ι₁ : Matrix (a ⊕ b) a ℂ := Matrix.of fun i j ↦
    Sum.elim (fun i' ↦ if i' = j then 1 else 0) (fun _ ↦ 0) i
  let ι₂ : Matrix (a ⊕ b) b ℂ := Matrix.of fun i j ↦
    Sum.elim (fun _ ↦ 0) (fun i' ↦ if i' = j then 1 else 0) i
  have hc1 := hH.cfc_mul_eq_mul_cfc (V := ι₁) hA (by
    ext (i | i) j <;> simp [ι₁, Matrix.mul_apply, Fintype.sum_sum_type]) f
  have hc2 := hH.cfc_mul_eq_mul_cfc (V := ι₂) hB (by
    ext (i | i) j <;> simp [ι₂, Matrix.mul_apply, Fintype.sum_sum_type]) f
  ext (i | i) (j | j)
  · simpa [ι₁, Matrix.mul_apply, Fintype.sum_sum_type] using congr_fun₂ hc1 (Sum.inl i) j
  · simpa [ι₂, Matrix.mul_apply, Fintype.sum_sum_type] using congr_fun₂ hc2 (Sum.inl i) j
  · simpa [ι₁, Matrix.mul_apply, Fintype.sum_sum_type] using congr_fun₂ hc1 (Sum.inr i) j
  · simpa [ι₂, Matrix.mul_apply, Fintype.sum_sum_type] using congr_fun₂ hc2 (Sum.inr i) j

private lemma l2_opNorm_submatrix_le {a b c d : Type*} [Fintype a] [Fintype b]
    [DecidableEq b] [Fintype c] [Fintype d] [DecidableEq d]
    (X : Matrix c d ℂ) {f : a → c} {g : b → d} (hf : Function.Injective f)
    (hg : Function.Injective g) : ‖X.submatrix f g‖ ≤ ‖X‖ := by
  classical
  rw [Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg X) fun x ↦ ?_
  let y : EuclideanSpace ℂ d := WithLp.toLp 2 (Function.extend g x.ofLp 0)
  have hzero : ∀ j : d, j ∉ Finset.univ.image g → y.ofLp j = 0 := fun j hj ↦ by
    have hne : ¬ ∃ k, g k = j := by
      rintro ⟨k, rfl⟩; exact hj (Finset.mem_image.mpr ⟨k, Finset.mem_univ _, rfl⟩)
    exact Function.extend_apply' _ _ _ hne
  have hy_sq : ‖y‖ ^ 2 = ‖x‖ ^ 2 := by
    simp only [EuclideanSpace.norm_sq_eq]
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image g))
        fun j _ hj ↦ by simp [hzero j hj], Finset.sum_image fun _ _ _ _ h ↦ hg h]
    exact Finset.sum_congr rfl fun k _ ↦ by simp [y, hg.extend_apply]
  have hy : ‖y‖ = ‖x‖ := by
    rw [← Real.sqrt_sq (norm_nonneg y), ← Real.sqrt_sq (norm_nonneg x), hy_sq]
  have hmul : ∀ i : a, ((X.submatrix f g) *ᵥ x.ofLp) i = (X *ᵥ y.ofLp) (f i) := fun i ↦ by
    simp only [mulVec, dotProduct, submatrix_apply]
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image g))
        fun j _ hj ↦ by simp [hzero j hj], Finset.sum_image fun _ _ _ _ h ↦ hg h]
    exact Finset.sum_congr rfl fun k _ ↦ by simp [y, hg.extend_apply]
  have hle_sq : ‖WithLp.toLp 2 ((X.submatrix f g) *ᵥ x.ofLp)‖ ^ 2 ≤
      ‖WithLp.toLp 2 (X *ᵥ y.ofLp)‖ ^ 2 := by
    simp only [EuclideanSpace.norm_sq_eq, hmul]
    rw [← Finset.sum_image (f := fun i : c ↦ ‖(X *ᵥ y.ofLp) i‖ ^ 2) fun _ _ _ _ h ↦ hf h]
    exact Finset.sum_le_univ_sum_of_nonneg fun _ ↦ sq_nonneg _
  have hle : ‖WithLp.toLp 2 ((X.submatrix f g) *ᵥ x.ofLp)‖ ≤
      ‖WithLp.toLp 2 (X *ᵥ y.ofLp)‖ :=
    calc ‖WithLp.toLp 2 ((X.submatrix f g) *ᵥ x.ofLp)‖
        = √(‖WithLp.toLp 2 ((X.submatrix f g) *ᵥ x.ofLp)‖ ^ 2) :=
          (Real.sqrt_sq (norm_nonneg _)).symm
      _ ≤ √(‖WithLp.toLp 2 (X *ᵥ y.ofLp)‖ ^ 2) := Real.sqrt_le_sqrt hle_sq
      _ = ‖WithLp.toLp 2 (X *ᵥ y.ofLp)‖ := Real.sqrt_sq (norm_nonneg _)
  change ‖WithLp.toLp 2 ((X.submatrix f g) *ᵥ x.ofLp)‖ ≤ ‖X‖ * ‖x‖
  exact hle.trans (by simpa [hy] using X.l2_opNorm_mulVec y)

private lemma l2_opNorm_toBlocks₁₁_le {a b : Type*} [Fintype a] [DecidableEq a] [Fintype b]
    [DecidableEq b] (X : Matrix (a ⊕ b) (a ⊕ b) ℂ) : ‖X.toBlocks₁₁‖ ≤ ‖X‖ :=
  l2_opNorm_submatrix_le X Sum.inl_injective Sum.inl_injective

private lemma l2_opNorm_toBlocks₁₂_le {a b : Type*} [Fintype a] [DecidableEq a] [Fintype b]
    [DecidableEq b] (X : Matrix (a ⊕ b) (a ⊕ b) ℂ) : ‖X.toBlocks₁₂‖ ≤ ‖X‖ :=
  l2_opNorm_submatrix_le X Sum.inl_injective Sum.inr_injective

private lemma l2_opNorm_toBlocks₂₁_le {a b : Type*} [Fintype a] [DecidableEq a] [Fintype b]
    [DecidableEq b] (X : Matrix (a ⊕ b) (a ⊕ b) ℂ) : ‖X.toBlocks₂₁‖ ≤ ‖X‖ :=
  l2_opNorm_submatrix_le X Sum.inr_injective Sum.inl_injective

private lemma l2_opNorm_toBlocks₂₂_le {a b : Type*} [Fintype a] [DecidableEq a] [Fintype b]
    [DecidableEq b] (X : Matrix (a ⊕ b) (a ⊕ b) ℂ) : ‖X.toBlocks₂₂‖ ≤ ‖X‖ :=
  l2_opNorm_submatrix_le X Sum.inr_injective Sum.inr_injective

private def toBlocks₁₁CLM {a b : Type*} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b] :
    Matrix (a ⊕ b) (a ⊕ b) ℂ →L[ℝ] Matrix a a ℂ :=
  LinearMap.mkContinuous
    { toFun := fun X ↦ X.toBlocks₁₁, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    1 fun X ↦ by rw [one_mul]; exact l2_opNorm_toBlocks₁₁_le X

private def toBlocks₂₁CLM {a b : Type*} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b] :
    Matrix (a ⊕ b) (a ⊕ b) ℂ →L[ℝ] Matrix b a ℂ :=
  LinearMap.mkContinuous
    { toFun := fun X ↦ X.toBlocks₂₁, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    1 fun X ↦ by rw [one_mul]; exact l2_opNorm_toBlocks₂₁_le X

private lemma hasDerivAt_exp_sub_mul_smul {s : Type*} [Fintype s] [DecidableEq s]
    (A : Matrix s s ℂ) (t u : ℝ) :
    let _ : NormedAlgebra ℝ (Matrix s s ℂ) := Matrix.l2OpNormedAlgebraReal
    HasDerivAt (fun x : ℝ ↦ exp ((t - x) • A)) (-(exp ((t - u) • A) * A)) u := by
  let _ : NormedAlgebra ℝ (Matrix s s ℂ) := Matrix.l2OpNormedAlgebraReal
  have h1 : HasDerivAt (fun x : ℝ ↦ t - x) (-1) u := by
    simpa using (hasDerivAt_const u t).fun_sub (hasDerivAt_id u)
  simpa only [Function.comp_def, neg_smul, one_smul] using
    (hasDerivAt_exp_smul_const (𝕂 := ℝ) A (t - u)).scomp u h1

private lemma duhamel_exp_sub_exp_left {s : Type*} [Fintype s] [DecidableEq s]
    (H K : Matrix s s ℂ) (t : ℝ) :
    exp (t • H) - exp (t • K) =
      ∫ u in (0 : ℝ)..t, exp (u • K) * (H - K) * exp ((t - u) • H) := by
  let _ : NormedAlgebra ℝ (Matrix s s ℂ) := Matrix.l2OpNormedAlgebraReal
  let _ : NormedAlgebra ℚ (Matrix s s ℂ) := TauCeti.normedAlgebraRatOfReal
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun u : ℝ ↦ -(exp (u • K) * exp ((t - u) • H)))
    (f' := fun u : ℝ ↦ exp (u • K) * (H - K) * exp ((t - u) • H))
    (fun u _ ↦ by
      refine ((hasDerivAt_exp_smul_const (𝕂 := ℝ) K u).mul
        (hasDerivAt_exp_sub_mul_smul H t u)).neg.congr_deriv ?_
      have hcomm : exp ((t - u) • H) * H = H * exp ((t - u) • H) :=
        ((Commute.refl H).smul_left (t - u)).exp_left
      simp only [Matrix.mul_neg, neg_add_rev, neg_neg, hcomm, Matrix.mul_sub, Matrix.sub_mul,
        Matrix.mul_assoc]; abel)
    (Continuous.intervalIntegrable (by fun_prop) 0 t)
  simp only [sub_self, zero_smul, exp_zero, Matrix.mul_one, Matrix.one_mul, sub_zero,
    sub_neg_eq_add] at hftc
  rw [hftc, add_comm, ← sub_eq_add_neg]

private lemma duhamel_exp_sub_exp_right {s : Type*} [Fintype s] [DecidableEq s]
    (H K : Matrix s s ℂ) (t : ℝ) :
    exp (t • H) - exp (t • K) =
      ∫ u in (0 : ℝ)..t, exp ((t - u) • H) * (H - K) * exp (u • K) := by
  have h := duhamel_exp_sub_exp_left K H t
  have h1 := intervalIntegral.integral_comp_sub_left
    (fun u ↦ exp (u • H) * (K - H) * exp ((t - u) • K)) t (a := 0) (b := t)
  simp only [sub_zero, sub_self] at h1
  rw [← h1] at h
  have hneg := congrArg Neg.neg h
  rw [neg_sub, ← intervalIntegral.integral_neg] at hneg
  rw [hneg]; refine intervalIntegral.integral_congr fun u _ ↦ ?_
  simp [sub_sub_cancel, Matrix.mul_sub, Matrix.sub_mul]

private abbrev KerIdx {m : Type*} [Fintype m] [DecidableEq m] {A : Matrix m m ℂ}
    (hA : A.PosSemidef) : Type _ :=
  { j : m // ¬ 0 < hA.isHermitian.eigenvalues j }

private def supportSplitUnitary {m : Type*} [Fintype m] [DecidableEq m] {A : Matrix m m ℂ}
    (hA : A.PosSemidef) : Matrix m (SupportIdx hA ⊕ KerIdx hA) ℂ :=
  (hA.isHermitian.eigenvectorUnitary : Matrix m m ℂ).submatrix id
    (Equiv.sumCompl fun j : m ↦ 0 < hA.isHermitian.eigenvalues j)

private lemma supportSplitUnitary_conjTranspose_mul {m : Type*} [Fintype m] [DecidableEq m]
    {A : Matrix m m ℂ} (hA : A.PosSemidef) :
    (supportSplitUnitary hA)ᴴ * supportSplitUnitary hA = 1 := by
  let e := Equiv.sumCompl fun j : m ↦ 0 < hA.isHermitian.eigenvalues j
  ext i j
  simpa [supportSplitUnitary, Matrix.mul_apply, conjTranspose_apply, Matrix.one_apply,
    e.injective.eq_iff, e] using
    congr_fun₂ (Unitary.coe_star_mul_self hA.isHermitian.eigenvectorUnitary) (e i) (e j)

private lemma supportSplitUnitary_mul_conjTranspose {m : Type*} [Fintype m] [DecidableEq m]
    {A : Matrix m m ℂ} (hA : A.PosSemidef) :
    supportSplitUnitary hA * (supportSplitUnitary hA)ᴴ = 1 := by
  set U : Matrix m m ℂ := ↑hA.isHermitian.eigenvectorUnitary
  let e := Equiv.sumCompl fun j : m ↦ 0 < hA.isHermitian.eigenvalues j
  ext i j
  have h := congr_fun₂ (Unitary.coe_mul_star_self hA.isHermitian.eigenvectorUnitary) i j
  change ∑ k, U i (e k) * star (U j (e k)) = (1 : Matrix m m ℂ) i j
  rw [Equiv.sum_comp e (fun k ↦ U i k * star (U j k))]
  simpa [U, Matrix.mul_apply, star_apply] using h

private lemma supportSplitUnitary_conj_self {m : Type*} [Fintype m] [DecidableEq m]
    {A : Matrix m m ℂ} (hA : A.PosSemidef) :
    (supportSplitUnitary hA)ᴴ * A * supportSplitUnitary hA =
      fromBlocks (supportState hA) 0 0 0 := by
  let e := Equiv.sumCompl fun j : m ↦ 0 < hA.isHermitian.eigenvalues j
  have hdiag := hA.isHermitian.conjStarAlgAut_star_eigenvectorUnitary
  rw [Unitary.conjStarAlgAut_star_apply] at hdiag
  ext i j
  have h1 := congr_fun₂ hdiag (e i) (e j)
  change ((star (hA.isHermitian.eigenvectorUnitary : Matrix m m ℂ) * A) *
    (hA.isHermitian.eigenvectorUnitary : Matrix m m ℂ)) (e i) (e j) = _ at h1
  simp_rw [Matrix.mul_apply] at h1
  have hentry : ((supportSplitUnitary hA)ᴴ * A * supportSplitUnitary hA) i j =
      diagonal (Complex.ofReal ∘ hA.isHermitian.eigenvalues) (e i) (e j) := by
    simpa [supportSplitUnitary, Matrix.mul_apply, conjTranspose_apply, e] using h1
  rw [hentry, supportState_eq_diagonal]
  cases i with
  | inl i =>
    cases j with
    | inl j => simp [e, diagonal_apply, Subtype.ext_iff]
    | inr j => simp [e, show (i : m) ≠ j.1 from fun h ↦ j.2 (h ▸ i.2)]
  | inr i =>
    have hi0 : hA.isHermitian.eigenvalues i.1 = 0 :=
      le_antisymm (not_lt.mp i.2) (hA.eigenvalues_nonneg i.1)
    cases j with
    | inl j => simp [e, show (i : m) ≠ j.1 from fun h ↦ i.2 (h ▸ j.2)]
    | inr j =>
      by_cases hij : i = j
      · subst hij; simp [e, hi0]
      · simp [e, diagonal_apply_ne _ (fun h0 ↦ hij (Subtype.ext h0))]

private lemma supportSplitUnitary_toBlocks₁₁ {m : Type*} [Fintype m] [DecidableEq m]
    {A : Matrix m m ℂ} (hA : A.PosSemidef) (X : Matrix m m ℂ) :
    ((supportSplitUnitary hA)ᴴ * X * supportSplitUnitary hA).toBlocks₁₁ =
      (supportIsometry hA)ᴴ * X * supportIsometry hA := by
  ext i j
  simp [toBlocks₁₁, supportSplitUnitary, Matrix.mul_apply, conjTranspose_apply,
    supportIsometry_apply]

private lemma supportSplitUnitary_conj_of_ker_le {m : Type*} [Fintype m] [DecidableEq m]
    {A B : Matrix m m ℂ} (hA : A.PosSemidef) (hB : B.IsHermitian)
    (hker : LinearMap.ker A.mulVecLin ≤ LinearMap.ker B.mulVecLin) :
    (supportSplitUnitary hA)ᴴ * B * supportSplitUnitary hA =
      fromBlocks ((supportIsometry hA)ᴴ * B * supportIsometry hA) 0 0 0 := by
  have hBv : ∀ k : KerIdx hA, B *ᵥ (hA.isHermitian.eigenvectorBasis k.1).ofLp = 0 := fun k ↦
    hker (by
      have hk0 : hA.isHermitian.eigenvalues k.1 = 0 :=
        le_antisymm (not_lt.mp k.2) (hA.eigenvalues_nonneg k.1)
      simpa [LinearMap.mem_ker, mulVecLin_apply, hk0] using
        hA.isHermitian.mulVec_eigenvectorBasis k.1)
  have hcol : ∀ (x : SupportIdx hA ⊕ KerIdx hA) (k : KerIdx hA),
      ((supportSplitUnitary hA)ᴴ * B * supportSplitUnitary hA) x (Sum.inr k) = 0 := fun x k ↦ by
    rw [Matrix.mul_assoc, Matrix.mul_apply]
    refine Finset.sum_eq_zero fun a _ ↦ ?_
    have hmul : (B * supportSplitUnitary hA) a (Sum.inr k) = 0 := by
      simpa [supportSplitUnitary, Matrix.mul_apply, mulVec, dotProduct,
        IsHermitian.eigenvectorUnitary_apply] using congrFun (hBv k) a
    rw [hmul, mul_zero]
  have hHerm : ((supportSplitUnitary hA)ᴴ * B * supportSplitUnitary hA).IsHermitian := by
    rw [IsHermitian, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, hB.eq,
      Matrix.mul_assoc]
  ext (i | i) (j | j)
  · simpa [fromBlocks_apply₁₁, toBlocks₁₁] using
      congr_fun₂ (supportSplitUnitary_toBlocks₁₁ hA B) i j
  · simp [hcol]
  · have := congr_fun₂ hHerm.eq (Sum.inr i) (Sum.inl j)
    rw [conjTranspose_apply, hcol _ i, star_zero] at this; simpa using this.symm
  · simp [hcol]

end MatrixHelpers

/-! ### Section 2: Regularization Recovery Limit `ε → 0⁺` -/
section RegularizationLimit

open scoped Matrix.Norms.L2Operator

private lemma tendsto_re_trace_mul {s : Type*} [Fintype s] {l : Filter ℝ}
    {F G : ℝ → Matrix s s ℂ} {A B : Matrix s s ℂ}
    (hF : Tendsto F l (𝓝 A)) (hG : Tendsto G l (𝓝 B)) :
    Tendsto (fun ε ↦ (F ε * G ε).trace.re) l (𝓝 (A * B).trace.re) := by
  classical
  let trCLM : Matrix s s ℂ →L[ℂ] ℂ :=
    LinearMap.mkContinuous
      { toFun := Matrix.trace, map_add' := trace_add, map_smul' := fun c X ↦ trace_smul c X }
      (Fintype.card s : ℝ) fun X ↦ norm_trace_le_card_mul_l2_opNorm X
  exact ((Complex.continuous_re.comp trCLM.continuous).tendsto (A * B)).comp (hF.mul hG)

private lemma tendsto_exp_smul {s : Type*} [Fintype s] [DecidableEq s] {l : Filter ℝ} (τ : ℝ)
    {F : ℝ → Matrix s s ℂ} {A : Matrix s s ℂ} (hF : Tendsto F l (𝓝 A)) :
    Tendsto (fun ε ↦ exp (τ • F ε)) l (𝓝 (exp (τ • A))) := by
  let _ : NormedAlgebra ℝ (Matrix s s ℂ) := Matrix.l2OpNormedAlgebraReal
  let _ : NormedAlgebra ℚ (Matrix s s ℂ) := TauCeti.normedAlgebraRatOfReal
  exact ((show Continuous (fun X : Matrix s s ℂ ↦ exp (τ • X)) by fun_prop).tendsto A).comp hF

private lemma tendsto_cfc_log_posDef {m : Type*} [Fintype m] [DecidableEq m]
    {X : ℝ → Matrix m m ℂ} {A : Matrix m m ℂ} (hA : A.PosDef)
    (hX_lim : Tendsto X (𝓝[>] (0 : ℝ)) (𝓝 A))
    (hX_pd : ∀ᶠ ε : ℝ in 𝓝[>] 0, (X ε).PosDef) :
    Tendsto (fun ε ↦ cfc Real.log (X ε)) (𝓝[>] 0) (𝓝 (cfc Real.log A)) :=
  (((Matrix.contDiffOn_cfc_log (n := m) (𝕜 := ℂ) (k := 0)).continuousOn) A hA).tendsto.comp
    (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hX_lim hX_pd)

private lemma integral_exp_mul_le_inv_neg {c t : ℝ} (hc : c < 0) :
    ∫ u in (0 : ℝ)..t, Real.exp (u * c) ≤ (-c)⁻¹ := by
  have hderiv : ∀ u ∈ Set.uIcc 0 t,
      HasDerivAt (fun x : ℝ ↦ Real.exp (x * c) / c) (Real.exp (u * c)) u := fun u _ ↦ by
    have h1 : HasDerivAt (fun x : ℝ ↦ Real.exp (x * c)) (Real.exp (u * c) * c) u := by
      simpa [Function.comp_def] using
        (Real.hasDerivAt_exp (u * c)).comp u ((hasDerivAt_id u).mul_const c)
    simpa [mul_div_cancel_right₀ _ hc.ne] using h1.div_const c
  have hint : IntervalIntegrable (fun u : ℝ ↦ Real.exp (u * c)) MeasureTheory.volume 0 t :=
    (Real.continuous_exp.comp (continuous_id.mul continuous_const)).intervalIntegrable 0 t
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint, zero_mul, Real.exp_zero,
    ← sub_div, show (Real.exp (t * c) - 1) / c = (1 - Real.exp (t * c)) / (-c) by
      field_simp [hc.ne]; ring, div_eq_mul_inv]
  simpa only [one_mul] using mul_le_mul_of_nonneg_right
    (show 1 - Real.exp (t * c) ≤ 1 by linarith [Real.exp_pos (t * c)])
    (inv_nonneg.mpr (by linarith))

private lemma duhamel_block_exp_bounds {a b : Type*} [Fintype a] [DecidableEq a]
    [Fintype b] [DecidableEq b] {M : Matrix a a ℂ} {B : Matrix a b ℂ} {N : Matrix b b ℂ}
    (hM : M.IsHermitian) (hN : N.IsHermitian) {c τ C_L C_M : ℝ} (hc : c < 0) (hτ : 0 < τ)
    (hCL : 0 < C_L) (hCM : 0 < C_M) (hM_le : ‖M‖ ≤ C_M) (hB_le : ‖B‖ ≤ C_L) (hN_le : ‖N‖ ≤ C_L)
    (hH_up : ∀ s : ℝ, 0 ≤ s →
      ‖exp (s • fromBlocks M B Bᴴ (c • (1 : Matrix b b ℂ) + N))‖ ≤ Real.exp (s * C_L)) :
    ‖(exp (τ • fromBlocks M B Bᴴ (c • (1 : Matrix b b ℂ) + N))).toBlocks₁₁ - exp (τ • M)‖ ≤
      (τ * (C_L * Real.exp (2 * τ * C_L)) * C_L * Real.exp (τ * C_M)) * (-c)⁻¹ := by
  let _ : NormedAlgebra ℝ (Matrix (a ⊕ b) (a ⊕ b) ℂ) := Matrix.l2OpNormedAlgebraReal
  let _ : NormedAlgebra ℚ (Matrix (a ⊕ b) (a ⊕ b) ℂ) := TauCeti.normedAlgebraRatOfReal
  set H : Matrix (a ⊕ b) (a ⊕ b) ℂ := fromBlocks M B Bᴴ (c • (1 : Matrix b b ℂ) + N)
  set K : Matrix (a ⊕ b) (a ⊕ b) ℂ := fromBlocks M 0 0 (c • (1 : Matrix b b ℂ) + N)
  have hH_herm : H.IsHermitian := by
    rw [IsHermitian, fromBlocks_conjTranspose, conjTranspose_conjTranspose, hM.eq,
      conjTranspose_add, conjTranspose_smul, star_trivial, conjTranspose_one, hN.eq]
  have hE : H - K = fromBlocks 0 B Bᴴ 0 := by simp [H, K, fromBlocks_sub]
  have hKexp : ∀ u : ℝ, exp (u • K) =
      fromBlocks (exp (u • M)) 0 0 (exp (u • (c • (1 : Matrix b b ℂ) + N))) := fun u ↦ by
    rw [show u • K = fromBlocks (u • M) 0 0 (u • (c • (1 : Matrix b b ℂ) + N)) by
        simp [K, fromBlocks_smul], exp_fromBlocks_zero]
  have hBstar : ‖Bᴴ‖ ≤ C_L := by rwa [l2_opNorm_conjTranspose]
  set C₁ : ℝ := C_L * Real.exp (2 * τ * C_L)
  have hC₁_nn : 0 ≤ C₁ := by positivity
  have h21 : ∀ t ∈ Set.Icc (0 : ℝ) τ, ‖(exp (t • H)).toBlocks₂₁‖ ≤ C₁ * (-c)⁻¹ := fun t ht ↦ by
    have hduh := congrArg toBlocks₂₁CLM (duhamel_exp_sub_exp_left H K t)
    have hint : IntervalIntegrable (fun u : ℝ ↦ exp (u • K) * (H - K) * exp ((t - u) • H))
        MeasureTheory.volume 0 t := Continuous.intervalIntegrable (by fun_prop) 0 t
    rw [← toBlocks₂₁CLM.intervalIntegral_comp_comm hint] at hduh
    have hEq21 : (exp (t • H)).toBlocks₂₁ =
        ∫ u in (0 : ℝ)..t, exp (u • (c • (1 : Matrix b b ℂ) + N)) * Bᴴ *
          (exp ((t - u) • H)).toBlocks₁₁ := by
      have hlhs : toBlocks₂₁CLM (exp (t • H) - exp (t • K)) = (exp (t • H)).toBlocks₂₁ := by
        change (exp (t • H) - exp (t • K)).toBlocks₂₁ = _; rw [hKexp t]; ext i j; simp [toBlocks₂₁]
      rw [← hlhs, hduh]; refine intervalIntegral.integral_congr fun u _ ↦ ?_
      change (exp (u • K) * (H - K) * exp ((t - u) • H)).toBlocks₂₁ = _
      rw [hKexp u, hE, fromBlocks_multiply]
      conv_lhs => arg 1; rhs; rw [← fromBlocks_toBlocks (exp ((t - u) • H))]
      rw [fromBlocks_multiply]; ext i j; simp [toBlocks₂₁]
    rw [hEq21]
    have hpt : ∀ u ∈ Set.Ioc (0 : ℝ) t,
        ‖exp (u • (c • (1 : Matrix b b ℂ) + N)) * Bᴴ * (exp ((t - u) • H)).toBlocks₁₁‖ ≤
          C₁ * Real.exp (u * c) := fun u hu ↦ by
      have hK2 : exp (u • (c • (1 : Matrix b b ℂ) + N)) = Real.exp (u * c) • exp (u • N) := by
        rw [smul_add, smul_smul,
          Matrix.exp_add_of_commute _ _ (((Commute.one_left N).smul_left (u * c)).smul_right u),
          exp_real_smul_one, Matrix.smul_mul, Matrix.one_mul]
      have hK2_n : ‖exp (u • (c • (1 : Matrix b b ℂ) + N))‖ ≤
          Real.exp (u * c) * Real.exp (τ * C_L) := by
        rw [hK2, RCLike.real_smul_eq_coe_smul (K := ℂ), norm_smul, RCLike.norm_ofReal,
          abs_of_pos (Real.exp_pos _)]
        exact mul_le_mul_of_nonneg_left
          ((l2_opNorm_exp_smul_le_of_norm hN hu.1.le hN_le).trans
            (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (hu.2.trans ht.2) hCL.le)))
          (Real.exp_pos _).le
      have hH11 : ‖(exp ((t - u) • H)).toBlocks₁₁‖ ≤ Real.exp (τ * C_L) :=
        (l2_opNorm_toBlocks₁₁_le _).trans ((hH_up (t - u) (sub_nonneg.mpr hu.2)).trans
          (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by linarith [ht.2, hu.1]) hCL.le)))
      have hnn0 : 0 ≤ Real.exp (u * c) * Real.exp (τ * C_L) := by positivity
      have hnn1 : 0 ≤ Real.exp (u * c) * Real.exp (τ * C_L) * C_L := by positivity
      calc ‖exp (u • (c • (1 : Matrix b b ℂ) + N)) * Bᴴ * (exp ((t - u) • H)).toBlocks₁₁‖
          ≤ ‖exp (u • (c • (1 : Matrix b b ℂ) + N))‖ * ‖Bᴴ‖ * ‖(exp ((t - u) • H)).toBlocks₁₁‖ :=
            (l2_opNorm_mul _ _).trans
              (mul_le_mul_of_nonneg_right (l2_opNorm_mul _ _) (norm_nonneg _))
        _ ≤ (Real.exp (u * c) * Real.exp (τ * C_L)) * C_L * Real.exp (τ * C_L) :=
            mul_le_mul (mul_le_mul hK2_n hBstar (norm_nonneg _) hnn0) hH11 (norm_nonneg _) hnn1
        _ = C₁ * Real.exp (u * c) := by simp only [C₁, two_mul, add_mul, Real.exp_add]; ring
    have hle := intervalIntegral.norm_integral_le_of_norm_le (μ := MeasureTheory.volume) ht.1
      (MeasureTheory.ae_of_all MeasureTheory.volume hpt)
      ((continuous_const.mul
        (Real.continuous_exp.comp (continuous_id.mul continuous_const))).intervalIntegrable
          (μ := MeasureTheory.volume) 0 t)
    rw [intervalIntegral.integral_const_mul] at hle
    exact hle.trans (mul_le_mul_of_nonneg_left (integral_exp_mul_le_inv_neg hc) hC₁_nn)
  have hduh := congrArg toBlocks₁₁CLM (duhamel_exp_sub_exp_right H K τ)
  have hint : IntervalIntegrable (fun s : ℝ ↦ exp ((τ - s) • H) * (H - K) * exp (s • K))
      MeasureTheory.volume 0 τ := Continuous.intervalIntegrable (by fun_prop) 0 τ
  rw [← toBlocks₁₁CLM.intervalIntegral_comp_comm hint] at hduh
  have hEq11 : (exp (τ • H)).toBlocks₁₁ - exp (τ • M) =
      ∫ s in (0 : ℝ)..τ, (exp ((τ - s) • H)).toBlocks₁₂ * Bᴴ * exp (s • M) := by
    have hlhs : toBlocks₁₁CLM (exp (τ • H) - exp (τ • K)) =
        (exp (τ • H)).toBlocks₁₁ - exp (τ • M) := by
      change (exp (τ • H) - exp (τ • K)).toBlocks₁₁ = _; rw [hKexp τ]; ext i j; simp [toBlocks₁₁]
    rw [← hlhs, hduh]; refine intervalIntegral.integral_congr fun s _ ↦ ?_
    change (exp ((τ - s) • H) * (H - K) * exp (s • K)).toBlocks₁₁ = _
    rw [Matrix.mul_assoc, hE, hKexp s, fromBlocks_multiply]
    conv_lhs => arg 1; lhs; rw [← fromBlocks_toBlocks (exp ((τ - s) • H))]
    rw [fromBlocks_multiply]; ext i j; simp [toBlocks₁₁, Matrix.mul_assoc]
  rw [hEq11]
  have hnnA : 0 ≤ C₁ * (-c)⁻¹ := mul_nonneg hC₁_nn (inv_nonneg.mpr (by linarith))
  have hnnB : 0 ≤ C₁ * (-c)⁻¹ * C_L := mul_nonneg hnnA hCL.le
  have hbd : ∀ s ∈ Set.uIoc (0 : ℝ) τ,
      ‖(exp ((τ - s) • H)).toBlocks₁₂ * Bᴴ * exp (s • M)‖ ≤
        C₁ * (-c)⁻¹ * C_L * Real.exp (τ * C_M) := fun s hs ↦ by
    rw [Set.uIoc_of_le hτ.le] at hs
    have h12_eq : (exp ((τ - s) • H)).toBlocks₁₂ = ((exp ((τ - s) • H)).toBlocks₂₁)ᴴ := by
      have hEh := (isHermitian_real_smul hH_herm (τ - s)).posDef_exp.isHermitian
      ext i j; simpa [toBlocks₁₂, toBlocks₂₁, conjTranspose_apply] using
        (congr_fun₂ hEh.eq (Sum.inl i) (Sum.inr j)).symm
    have h12_n : ‖(exp ((τ - s) • H)).toBlocks₁₂‖ ≤ C₁ * (-c)⁻¹ := by
      rw [h12_eq, l2_opNorm_conjTranspose]
      exact h21 (τ - s) ⟨by linarith [hs.2], by linarith [hs.1]⟩
    have hMexp : ‖exp (s • M)‖ ≤ Real.exp (τ * C_M) :=
      (l2_opNorm_exp_smul_le_of_norm hM hs.1.le hM_le).trans
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hs.2 hCM.le))
    calc ‖(exp ((τ - s) • H)).toBlocks₁₂ * Bᴴ * exp (s • M)‖
        ≤ ‖(exp ((τ - s) • H)).toBlocks₁₂‖ * ‖Bᴴ‖ * ‖exp (s • M)‖ :=
          (l2_opNorm_mul _ _).trans (mul_le_mul_of_nonneg_right (l2_opNorm_mul _ _) (norm_nonneg _))
      _ ≤ (C₁ * (-c)⁻¹) * C_L * Real.exp (τ * C_M) :=
          mul_le_mul (mul_le_mul h12_n hBstar (norm_nonneg _) hnnA) hMexp (norm_nonneg _) hnnB
  have hni := intervalIntegral.norm_integral_le_of_norm_le_const hbd
  rw [sub_zero, abs_of_pos hτ] at hni; linarith

private lemma regBlock_exp_norm_le {m : Type*} [Fintype m] [DecidableEq m]
    {ρ : Matrix m m ℂ} (hρ : ρ.PosSemidef) (htrρ : ρ.trace.re ≤ 1)
    {L H : Matrix (SupportIdx hρ ⊕ KerIdx hρ) (SupportIdx hρ ⊕ KerIdx hρ) ℂ} (hH : H.IsHermitian)
    {ε d C_L s : ℝ} (hε : ε ∈ Set.Ioo (0 : ℝ) (1 / 2)) (hd : 1 ≤ d) (hL : ‖L‖ ≤ C_L) (hs : 0 ≤ s)
    (hHeq : H = fromBlocks (cfc Real.log ((1 - ε) • supportState hρ + (ε / d) • 1)) 0 0
      (Real.log (ε / d) • (1 : Matrix (KerIdx hρ) (KerIdx hρ) ℂ)) - L) :
    ‖exp (s • H)‖ ≤ Real.exp (s * C_L) := by
  have hd_pos : 0 < d := zero_lt_one.trans_le hd
  have hδ_pos : 0 < ε / d := div_pos hε.1 hd_pos
  have hδ_leε : ε / d ≤ ε := by simpa using div_le_div_of_nonneg_left hε.1.le zero_lt_one hd
  let d_ε : SupportIdx hρ ⊕ KerIdx hρ → ℝ :=
    Sum.elim (fun i ↦ Real.log ((1 - ε) * hρ.isHermitian.eigenvalues i.1 + ε / d))
      (fun _ ↦ Real.log (ε / d))
  have hd_le0 : ∀ x, d_ε x ≤ 0 := fun x ↦ by
    cases x with
    | inl i =>
      have heig_le1 : hρ.isHermitian.eigenvalues i.1 ≤ 1 := by
        have hsum : ∑ j : m, hρ.isHermitian.eigenvalues j = ρ.trace.re := by
          simpa using (congrArg Complex.re hρ.isHermitian.trace_eq_sum_eigenvalues).symm
        exact (Finset.single_le_sum (fun j _ ↦ hρ.eigenvalues_nonneg j)
          (Finset.mem_univ i.1)).trans (hsum ▸ htrρ)
      exact Real.log_nonpos (by nlinarith [hε.2, hρ.eigenvalues_nonneg i.1]) (by nlinarith [hε.2])
    | inr _ => exact Real.log_nonpos hδ_pos.le (by linarith [hε.2])
  have hH_diag : H = diagonal (fun x ↦ (d_ε x : ℂ)) - L := by
    have hA_diag : cfc Real.log ((1 - ε) • supportState hρ + (ε / d) • 1) =
        diagonal fun i : SupportIdx hρ ↦
          (Real.log ((1 - ε) * hρ.isHermitian.eigenvalues i.1 + ε / d) : ℂ) := by
      rw [show (1 - ε) • supportState hρ + (ε / d) • 1 = diagonal fun i : SupportIdx hρ ↦
          (((1 - ε) * hρ.isHermitian.eigenvalues i.1 + ε / d : ℝ) : ℂ) by
        ext i j; simp only [supportState_eq_diagonal]
        by_cases h : i = j <;> simp [h, Complex.real_smul], cfc_diagonal_ofReal]
    rw [hHeq, hA_diag]; congr 1
    ext (i | i) (j | j)
    · simp [d_ε, diagonal_apply]
    · simp [d_ε]
    · simp [d_ε]
    · by_cases h : i = j <;> simp [d_ε, Complex.real_smul, h]
  exact l2_opNorm_exp_smul_le_of_eigenvalues_le hH hs fun i ↦
    (eigenvalues_le_of_diag_sub hH hd_le0 hH_diag i).trans hL

private lemma tendsto_regTrace_of_posDef_right {m : Type*} [Fintype m] [DecidableEq m]
    {ρ σ : Matrix m m ℂ} (hρ : ρ.PosSemidef) (htrρ : ρ.trace.re ≤ 1) (hσ : σ.PosDef)
    {d τ : ℝ} (hd : 1 ≤ d) (hτ : 0 < τ) :
    Tendsto (fun ε : ℝ ↦
        (((1 - ε) • ρ + (ε / d) • (1 : Matrix m m ℂ)) *
          exp (τ • (cfc Real.log ((1 - ε) • ρ + (ε / d) • (1 : Matrix m m ℂ)) -
            cfc Real.log ((1 - ε) • σ + (ε / d) • (1 : Matrix m m ℂ))))).trace.re)
      (𝓝[>] 0) (𝓝 (cuQGenFun ρ σ τ)) := by
  let W := supportSplitUnitary hρ
  have hW1 : Wᴴ * W = 1 := supportSplitUnitary_conjTranspose_mul hρ
  have hW2 : W * Wᴴ = 1 := supportSplitUnitary_mul_conjTranspose hρ
  have hd_pos : 0 < d := zero_lt_one.trans_le hd
  let δ : ℝ → ℝ := fun ε ↦ ε / d
  let A : ℝ → Matrix (SupportIdx hρ) (SupportIdx hρ) ℂ :=
    fun ε ↦ (1 - ε) • supportState hρ + δ ε • (1 : Matrix (SupportIdx hρ) (SupportIdx hρ) ℂ)
  let σ_reg : ℝ → Matrix m m ℂ := fun ε ↦ (1 - ε) • σ + δ ε • (1 : Matrix m m ℂ)
  let L : ℝ → Matrix (SupportIdx hρ ⊕ KerIdx hρ) (SupportIdx hρ ⊕ KerIdx hρ) ℂ :=
    fun ε ↦ Wᴴ * cfc Real.log (σ_reg ε) * W
  let L₀ : Matrix (SupportIdx hρ ⊕ KerIdx hρ) (SupportIdx hρ ⊕ KerIdx hρ) ℂ :=
    Wᴴ * cfc Real.log σ * W
  let M : ℝ → Matrix (SupportIdx hρ) (SupportIdx hρ) ℂ :=
    fun ε ↦ cfc Real.log (A ε) - (L ε).toBlocks₁₁
  let B : ℝ → Matrix (SupportIdx hρ) (KerIdx hρ) ℂ := fun ε ↦ -(L ε).toBlocks₁₂
  let N : ℝ → Matrix (KerIdx hρ) (KerIdx hρ) ℂ := fun ε ↦ -(L ε).toBlocks₂₂
  let H : ℝ → Matrix (SupportIdx hρ ⊕ KerIdx hρ) (SupportIdx hρ ⊕ KerIdx hρ) ℂ := fun ε ↦
    fromBlocks (M ε) (B ε) (B ε)ᴴ (Real.log (δ ε) • (1 : Matrix (KerIdx hρ) (KerIdx hρ) ℂ) + N ε)
  have hIoo : ∀ᶠ ε : ℝ in 𝓝[>] 0, ε ∈ Set.Ioo (0 : ℝ) (1 / 2) := Ioo_mem_nhdsGT (by norm_num)
  have hA_lim : Tendsto A (𝓝[>] 0) (𝓝 (supportState hρ)) := by
    have hcont : Continuous A := by dsimp only [A, δ]; fun_prop
    simpa [A, δ] using (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
  have hA_pd : ∀ᶠ ε : ℝ in 𝓝[>] 0, (A ε).PosDef := by
    filter_upwards [hIoo] with ε hε
    exact ((posDef_supportState hρ).smul (by linarith [hε.2])).add
      (PosDef.one.smul (div_pos hε.1 hd_pos))
  have hσ_lim : Tendsto σ_reg (𝓝[>] 0) (𝓝 σ) := by
    have hcont : Continuous σ_reg := by dsimp only [σ_reg, δ]; fun_prop
    simpa [σ_reg, δ] using (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
  have hσ_pd : ∀ᶠ ε : ℝ in 𝓝[>] 0, (σ_reg ε).PosDef := by
    filter_upwards [hIoo] with ε hε
    exact (hσ.smul (by linarith [hε.2])).add (PosDef.one.smul (div_pos hε.1 hd_pos))
  have hL_lim : Tendsto L (𝓝[>] 0) (𝓝 L₀) :=
    ((show Continuous (fun X : Matrix m m ℂ ↦ Wᴴ * X * W) by fun_prop).tendsto _).comp
      (tendsto_cfc_log_posDef hσ hσ_lim hσ_pd)
  have hM_lim : Tendsto M (𝓝[>] 0) (𝓝 (supportRelSurprisal hρ σ)) := by
    have hL11 : toBlocks₁₁CLM L₀ = (supportIsometry hρ)ᴴ * cfc Real.log σ * supportIsometry hρ :=
      supportSplitUnitary_toBlocks₁₁ hρ (cfc Real.log σ)
    have hsub := (tendsto_cfc_log_posDef (posDef_supportState hρ) hA_lim hA_pd).sub
      ((toBlocks₁₁CLM.continuous.tendsto L₀).comp hL_lim)
    rw [hL11, ← supportRelSurprisal_def] at hsub; exact hsub
  set C_L : ℝ := ‖L₀‖ + 1
  set C_M : ℝ := ‖supportRelSurprisal hρ σ‖ + 1
  have hCL_pos : 0 < C_L := by positivity
  have hCM_pos : 0 < C_M := by positivity
  have hL_bd : ∀ᶠ ε : ℝ in 𝓝[>] 0, ‖L ε‖ ≤ C_L := by
    filter_upwards [((continuous_norm.tendsto _).comp hL_lim).eventually
      (gt_mem_nhds (lt_add_one ‖L₀‖))] with ε hε using hε.le
  have hM_bd : ∀ᶠ ε : ℝ in 𝓝[>] 0, ‖M ε‖ ≤ C_M := by
    filter_upwards [((continuous_norm.tendsto _).comp hM_lim).eventually
      (gt_mem_nhds (lt_add_one ‖supportRelSurprisal hρ σ‖))] with ε hε using hε.le
  have hL_h : ∀ ε, (L ε).IsHermitian := fun ε ↦ by
    rw [IsHermitian, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose,
      (isHermitian_iff_isSelfAdjoint.mpr (cfc_predicate Real.log (σ_reg ε))).eq, ← Matrix.mul_assoc]
  have hM_h : ∀ ε, (M ε).IsHermitian := fun ε ↦
    (isHermitian_iff_isSelfAdjoint.mpr (cfc_predicate Real.log (A ε))).sub <| by
      ext i j; simpa [toBlocks₁₁, conjTranspose_apply] using
        congr_fun₂ (hL_h ε).eq (Sum.inl i) (Sum.inl j)
  have hN_h : ∀ ε, (N ε).IsHermitian := fun ε ↦ by
    ext i j; simpa [N, toBlocks₂₂, conjTranspose_apply] using
      congrArg Neg.neg (congr_fun₂ (hL_h ε).eq (Sum.inr i) (Sum.inr j))
  have hH_h : ∀ ε, (H ε).IsHermitian := fun ε ↦ by
    rw [IsHermitian, fromBlocks_conjTranspose, conjTranspose_conjTranspose, (hM_h ε).eq,
      conjTranspose_add, conjTranspose_smul, star_trivial, conjTranspose_one, (hN_h ε).eq]
  have hρ_block : ∀ ε : ℝ, Wᴴ * ((1 - ε) • ρ + δ ε • (1 : Matrix m m ℂ)) * W =
      fromBlocks (A ε) 0 0 (δ ε • (1 : Matrix (KerIdx hρ) (KerIdx hρ) ℂ)) := fun ε ↦ by
    rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.smul_mul, Matrix.mul_one, hW1, supportSplitUnitary_conj_self hρ, ← fromBlocks_one,
      fromBlocks_smul, fromBlocks_smul, fromBlocks_add]; simp [A]
  have hlog_ρ_block : ∀ᶠ ε : ℝ in 𝓝[>] 0,
      Wᴴ * cfc Real.log ((1 - ε) • ρ + δ ε • (1 : Matrix m m ℂ)) * W =
        fromBlocks (cfc Real.log (A ε)) 0 0
          (Real.log (δ ε) • (1 : Matrix (KerIdx hρ) (KerIdx hρ) ℂ)) := by
    filter_upwards [hA_pd] with ε hAε
    have hρ_h : ((1 - ε) • ρ + δ ε • (1 : Matrix m m ℂ)).IsHermitian :=
      (isHermitian_real_smul hρ.isHermitian _).add (isHermitian_real_smul isHermitian_one _)
    have hlog_δ : cfc Real.log (δ ε • (1 : Matrix (KerIdx hρ) (KerIdx hρ) ℂ)) =
        Real.log (δ ε) • (1 : Matrix (KerIdx hρ) (KerIdx hρ) ℂ) := by
      rw [show δ ε • (1 : Matrix (KerIdx hρ) (KerIdx hρ) ℂ) = diagonal fun _ ↦ (δ ε : ℂ) by
          ext i j; by_cases h : i = j <;> simp [h], cfc_diagonal_ofReal]
      ext i j; by_cases h : i = j <;> simp [h, Complex.real_smul]
    rw [← cfc_conj_of_unitary hW1 hW2 hρ_h Real.log, hρ_block ε,
      cfc_fromBlocks_zero hAε.isHermitian (isHermitian_real_smul isHermitian_one _), hlog_δ]
  have hH_sub : ∀ ε, H ε = fromBlocks (cfc Real.log (A ε)) 0 0
      (Real.log (δ ε) • (1 : Matrix (KerIdx hρ) (KerIdx hρ) ℂ)) - L ε := fun ε ↦ by
    have hL21 : -(L ε).toBlocks₂₁ = (B ε)ᴴ := by
      ext i j; simpa [B, toBlocks₁₂, toBlocks₂₁, conjTranspose_apply] using
        congrArg Neg.neg (congr_fun₂ (hL_h ε).eq (Sum.inr i) (Sum.inl j)).symm
    conv_rhs => rhs; rw [← fromBlocks_toBlocks (L ε)]
    rw [fromBlocks_sub, zero_sub, zero_sub, hL21]; simp only [H, M, B, N, sub_eq_add_neg]
  have hH_eq : ∀ᶠ ε : ℝ in 𝓝[>] 0,
      Wᴴ * (cfc Real.log ((1 - ε) • ρ + δ ε • (1 : Matrix m m ℂ)) - cfc Real.log (σ_reg ε)) * W =
        H ε := by
    filter_upwards [hlog_ρ_block] with ε hlog
    rw [Matrix.mul_sub, Matrix.sub_mul, hlog, ← hH_sub ε]
  have hH_upper : ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ s : ℝ, 0 ≤ s → ‖exp (s • H ε)‖ ≤ Real.exp (s * C_L) := by
    filter_upwards [hIoo, hL_bd] with ε hε hLε s hs
    exact regBlock_exp_norm_le hρ htrρ (hH_h ε) hε hd hLε hs (hH_sub ε)
  have hExp11_lim : Tendsto (fun ε : ℝ ↦ (exp (τ • H ε)).toBlocks₁₁) (𝓝[>] 0)
      (𝓝 (exp (τ • supportRelSurprisal hρ σ))) := by
    have hδ_gt : Tendsto δ (𝓝[>] 0) (𝓝[>] 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (by simpa [δ] using ((continuous_id.div_const d).tendsto 0).mono_left nhdsWithin_le_nhds)
        (by filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε) using div_pos hε hd_pos)
    have hinvlog := tendsto_inv_atTop_zero.comp
      (tendsto_neg_atBot_atTop.comp (Real.tendsto_log_nhdsGT_zero.comp hδ_gt))
    set K0 : ℝ := τ * (C_L * Real.exp (2 * τ * C_L)) * C_L * Real.exp (τ * C_M)
    have hdiff : Tendsto (fun ε : ℝ ↦ (exp (τ • H ε)).toBlocks₁₁ - exp (τ • M ε))
        (𝓝[>] 0) (𝓝 0) := by
      refine squeeze_zero_norm' ?_ (by simpa only [mul_zero] using hinvlog.const_mul K0)
      filter_upwards [hIoo, hL_bd, hM_bd, hH_upper] with ε hε hLε hMε hHup
      have hδ_lt1 : δ ε < 1 :=
        (div_le_div_of_nonneg_left hε.1.le zero_lt_one hd).trans_lt (by linarith [hε.2])
      exact duhamel_block_exp_bounds (hM_h ε) (hN_h ε) (Real.log_neg (div_pos hε.1 hd_pos) hδ_lt1)
        hτ hCL_pos hCM_pos hMε
        (by simpa [B, norm_neg] using (l2_opNorm_toBlocks₁₂_le (L ε)).trans hLε)
        (by simpa [N, norm_neg] using (l2_opNorm_toBlocks₂₂_le (L ε)).trans hLε) hHup
    simpa only [sub_add_cancel, zero_add] using hdiff.add (tendsto_exp_smul τ hM_lim)
  have hTerm1 : Tendsto (fun ε : ℝ ↦ (A ε * (exp (τ • H ε)).toBlocks₁₁).trace.re)
      (𝓝[>] 0) (𝓝 (cuQGenFun ρ σ τ)) := by
    rw [cuQGenFun_of_posSemidef hρ]
    exact tendsto_re_trace_mul hA_lim hExp11_lim
  have hTerm2 : Tendsto (fun ε : ℝ ↦ (δ ε • (exp (τ • H ε)).toBlocks₂₂).trace.re)
      (𝓝[>] 0) (𝓝 0) := by
    have hδ0 : Tendsto δ (𝓝[>] 0) (𝓝 0) := by
      simpa [δ] using ((continuous_id.div_const d).tendsto 0).mono_left nhdsWithin_le_nhds
    refine squeeze_zero_norm' ?_ (by simpa only [mul_zero, zero_mul] using
      (hδ0.mul_const (Real.exp (τ * C_L))).const_mul (Fintype.card (KerIdx hρ) : ℝ))
    filter_upwards [hIoo, hH_upper] with ε hε hHup
    have hδ_pos : 0 < δ ε := div_pos hε.1 hd_pos
    calc ‖(δ ε • (exp (τ • H ε)).toBlocks₂₂).trace.re‖
        ≤ ‖(δ ε • (exp (τ • H ε)).toBlocks₂₂).trace‖ := Complex.abs_re_le_norm _
      _ ≤ (Fintype.card (KerIdx hρ) : ℝ) * ‖δ ε • (exp (τ • H ε)).toBlocks₂₂‖ :=
          norm_trace_le_card_mul_l2_opNorm _
      _ = (Fintype.card (KerIdx hρ) : ℝ) * (δ ε * ‖(exp (τ • H ε)).toBlocks₂₂‖) := by
          rw [RCLike.real_smul_eq_coe_smul (K := ℂ), norm_smul, RCLike.norm_ofReal,
            abs_of_pos hδ_pos]
      _ ≤ (Fintype.card (KerIdx hρ) : ℝ) * (δ ε * Real.exp (τ * C_L)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
            ((l2_opNorm_toBlocks₂₂_le _).trans (hHup τ hτ.le)) hδ_pos.le) (Nat.cast_nonneg _)
  have hsum := hTerm1.add hTerm2
  rw [add_zero] at hsum
  refine hsum.congr' ?_
  filter_upwards [hH_eq] with ε hHeq
  have hconj : Wᴴ * exp (τ • (cfc Real.log ((1 - ε) • ρ + δ ε • (1 : Matrix m m ℂ)) -
        cfc Real.log (σ_reg ε))) * W = exp (τ • H ε) := by
    rw [← exp_conj_of_unitary hW1 hW2, Matrix.mul_smul, Matrix.smul_mul, hHeq]
  have htr : (((1 - ε) • ρ + δ ε • (1 : Matrix m m ℂ)) *
        exp (τ • (cfc Real.log ((1 - ε) • ρ + δ ε • (1 : Matrix m m ℂ)) -
          cfc Real.log (σ_reg ε)))).trace =
      (A ε * (exp (τ • H ε)).toBlocks₁₁).trace + (δ ε • (exp (τ • H ε)).toBlocks₂₂).trace := by
    rw [← trace_conj_mul_conj hW2, hρ_block ε, hconj]
    conv_lhs => arg 1; rhs; rw [← fromBlocks_toBlocks (exp (τ • H ε))]
    rw [fromBlocks_multiply]; simp [Matrix.trace, Fintype.sum_sum_type, Matrix.smul_mul]
  rw [htr, Complex.add_re]

/-- Regularization recovery limit for `cuQGenFun`: for any admissible pair `(ρ, σ)` and `τ > 0`,
`cuQGenFun (regState ρ ε) (regState σ ε) τ → cuQGenFun ρ σ τ` as `ε → 0⁺`. -/
theorem tendsto_cuQGenFun_regState_zero_right {n : Type*} [Fintype n] [DecidableEq n]
    {ρ σ : Matrix n n ℂ} (hρσ : IsAdmissiblePair ρ σ) {τ : ℝ} (hτ : 0 < τ) :
    Tendsto (fun ε : ℝ ↦ cuQGenFun (regState ρ ε) (regState σ ε) τ)
      (𝓝[>] 0) (𝓝 (cuQGenFun ρ σ τ)) := by
  have : Nonempty n := hρσ.nonempty
  set d : ℝ := (Fintype.card n : ℝ)
  have hd : 1 ≤ d := Nat.one_le_cast.mpr (Nat.one_le_iff_ne_zero.mpr Fintype.card_ne_zero)
  let hσ_psd := hρσ.isDensityMatrix_right.posSemidef
  let W := supportSplitUnitary hσ_psd
  have hW1 : Wᴴ * W = 1 := supportSplitUnitary_conjTranspose_mul hσ_psd
  have hW2 : W * Wᴴ = 1 := supportSplitUnitary_mul_conjTranspose hσ_psd
  let V := supportIsometry hσ_psd
  let ρ_S : Matrix (SupportIdx hσ_psd) (SupportIdx hσ_psd) ℂ := Vᴴ * ρ * V
  let σ_S : Matrix (SupportIdx hσ_psd) (SupportIdx hσ_psd) ℂ := supportState hσ_psd
  have hρ_S_psd : ρ_S.PosSemidef := hρσ.isDensityMatrix_left.posSemidef.conjTranspose_mul_mul_same V
  have hρ_block : Wᴴ * ρ * W = fromBlocks ρ_S 0 0 0 :=
    supportSplitUnitary_conj_of_ker_le hσ_psd hρσ.isDensityMatrix_left.isHermitian hρσ.ker_le
  have hσ_block : Wᴴ * σ * W = fromBlocks σ_S 0 0 0 := supportSplitUnitary_conj_self hσ_psd
  have hVρ : V * ρ_S * Vᴴ = ρ := by
    have h := congrArg (fun X ↦ W * X * Wᴴ) hρ_block
    have hlhs : W * (Wᴴ * ρ * W) * Wᴴ = ρ := by
      calc W * (Wᴴ * ρ * W) * Wᴴ = (W * Wᴴ) * ρ * (W * Wᴴ) := by simp only [Matrix.mul_assoc]
        _ = ρ := by rw [hW2, Matrix.one_mul, Matrix.mul_one]
    rw [hlhs] at h; rw [h]; ext a b
    simp [W, V, supportSplitUnitary, Matrix.mul_apply, Fintype.sum_sum_type,
      conjTranspose_apply, supportIsometry_apply]
  have htr_ρS : ρ_S.trace.re ≤ 1 := by
    have htr : ρ_S.trace = ρ.trace := by
      rw [← hVρ]
      calc ρ_S.trace = (Vᴴ * V * ρ_S).trace := by
            rw [show Vᴴ * V = 1 from conjTranspose_mul_supportIsometry hσ_psd, Matrix.one_mul]
        _ = (V * ρ_S * Vᴴ).trace := by rw [Matrix.mul_assoc, trace_mul_comm Vᴴ, Matrix.mul_assoc]
    rw [htr, hρσ.isDensityMatrix_left.trace, Complex.one_re]
  have hgen_eq : cuQGenFun ρ_S σ_S τ = cuQGenFun ρ σ τ := by
    have h := cuQGenFun_eq_of_isometry_conj (conjTranspose_mul_supportIsometry hσ_psd) ρ_S σ_S τ
    rw [hVρ, supportIsometry_conj_supportState] at h; exact h.symm
  have hS_lim : Tendsto (fun ε : ℝ ↦
      (((1 - ε) • ρ_S + (ε / d) • (1 : Matrix (SupportIdx hσ_psd) (SupportIdx hσ_psd) ℂ)) *
        exp (τ • (cfc Real.log ((1 - ε) • ρ_S + (ε / d) • 1) -
          cfc Real.log ((1 - ε) • σ_S + (ε / d) • 1)))).trace.re)
      (𝓝[>] 0) (𝓝 (cuQGenFun ρ σ τ)) := by
    rw [← hgen_eq]
    exact tendsto_regTrace_of_posDef_right hρ_S_psd htr_ρS (posDef_supportState hσ_psd) hd hτ
  have hK_lim : Tendsto (fun ε : ℝ ↦ (ε / d) * (Fintype.card (KerIdx hσ_psd) : ℝ))
      (𝓝[>] 0) (𝓝 0) := by
    simpa using ((show Continuous (fun ε : ℝ ↦ (ε / d) * (Fintype.card (KerIdx hσ_psd) : ℝ)) by
      fun_prop).tendsto 0).mono_left nhdsWithin_le_nhds
  have hsum := hS_lim.add hK_lim
  rw [add_zero] at hsum
  refine hsum.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT (zero_lt_one : (0 : ℝ) < 1)] with ε hε
  have hεIoc : ε ∈ Set.Ioc (0 : ℝ) 1 := ⟨hε.1, hε.2.le⟩
  rw [cuQGenFun_of_posDef (posDef_regState hρσ.isDensityMatrix_left hεIoc), quantumRelSurprisal_def]
  have hreg_b : ∀ {X : Matrix n n ℂ} {X_S : Matrix (SupportIdx hσ_psd) (SupportIdx hσ_psd) ℂ},
      Wᴴ * X * W = fromBlocks X_S 0 0 0 →
      Wᴴ * regState X ε * W = fromBlocks ((1 - ε) • X_S + (ε / d) • 1) 0 0
        ((ε / d) • (1 : Matrix (KerIdx hσ_psd) (KerIdx hσ_psd) ℂ)) := fun hX ↦ by
    rw [regState_def, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hW1, hX, ← fromBlocks_one,
      fromBlocks_smul, fromBlocks_smul, fromBlocks_add]; simp [d]
  have hρ_reg_b := hreg_b hρ_block
  have hσ_reg_b := hreg_b hσ_block
  have hρ_S_h : ((1 - ε) • ρ_S + (ε / d) • (1 : Matrix (SupportIdx hσ_psd) _ ℂ)).IsHermitian :=
    (isHermitian_real_smul hρ_S_psd.isHermitian _).add (isHermitian_real_smul isHermitian_one _)
  have hσ_S_h : ((1 - ε) • σ_S + (ε / d) • (1 : Matrix (SupportIdx hσ_psd) _ ℂ)).IsHermitian :=
    (isHermitian_real_smul (posDef_supportState hσ_psd).isHermitian _).add
      (isHermitian_real_smul isHermitian_one _)
  have hδ_h : ((ε / d) • (1 : Matrix (KerIdx hσ_psd) _ ℂ)).IsHermitian :=
    isHermitian_real_smul isHermitian_one _
  have hΔ_b : Wᴴ * (cfc Real.log (regState ρ ε) - cfc Real.log (regState σ ε)) * W =
      fromBlocks (cfc Real.log ((1 - ε) • ρ_S + (ε / d) • 1) -
        cfc Real.log ((1 - ε) • σ_S + (ε / d) • 1)) 0 0 0 := by
    rw [Matrix.mul_sub, Matrix.sub_mul,
      ← cfc_conj_of_unitary hW1 hW2 (posDef_regState hρσ.isDensityMatrix_left hεIoc).isHermitian,
      ← cfc_conj_of_unitary hW1 hW2 (posDef_regState hρσ.isDensityMatrix_right hεIoc).isHermitian,
      hρ_reg_b, hσ_reg_b, cfc_fromBlocks_zero hρ_S_h hδ_h, cfc_fromBlocks_zero hσ_S_h hδ_h,
      fromBlocks_sub]
    simp only [sub_self]
  have hexp_b : Wᴴ * exp (τ • (cfc Real.log (regState ρ ε) - cfc Real.log (regState σ ε))) * W =
      fromBlocks (exp (τ • (cfc Real.log ((1 - ε) • ρ_S + (ε / d) • 1) -
        cfc Real.log ((1 - ε) • σ_S + (ε / d) • 1)))) 0 0 1 := by
    rw [← exp_conj_of_unitary hW1 hW2, Matrix.mul_smul, Matrix.smul_mul, hΔ_b, fromBlocks_smul,
      smul_zero, smul_zero, smul_zero, exp_fromBlocks_zero, exp_zero]
  have htr : (regState ρ ε *
        exp (τ • (cfc Real.log (regState ρ ε) - cfc Real.log (regState σ ε)))).trace =
      (((1 - ε) • ρ_S + (ε / d) • 1) *
        exp (τ • (cfc Real.log ((1 - ε) • ρ_S + (ε / d) • 1) -
          cfc Real.log ((1 - ε) • σ_S + (ε / d) • 1)))).trace +
      (((ε / d) * (Fintype.card (KerIdx hσ_psd) : ℝ) : ℝ) : ℂ) := by
    rw [← trace_conj_mul_conj hW2, hρ_reg_b, hexp_b, fromBlocks_multiply]
    simp [Matrix.trace, Fintype.sum_sum_type, Complex.real_smul, mul_comm]
  rw [htr, Complex.add_re, Complex.ofReal_re]

/-- Regularization recovery limit for `regCuQRenyi`: for `α > 1` and any admissible pair `(ρ, σ)`
(`supp(ρ) ⊆ supp(σ)`), `regCuQRenyi α ρ σ ε → cuQRenyiReal α ρ σ` as `ε → 0⁺`. -/
theorem tendsto_regCuQRenyi_zero_right {n : Type*} [Fintype n] [DecidableEq n]
    {α : ℝ} (hα : 1 < α) {ρ σ : Matrix n n ℂ} (hρσ : IsAdmissiblePair ρ σ) :
    Tendsto (fun ε : ℝ ↦ regCuQRenyi α ρ σ ε) (𝓝[>] 0) (𝓝 (cuQRenyiReal α ρ σ)) := by
  have hgen := tendsto_cuQGenFun_regState_zero_right hρσ (sub_pos.mpr hα)
  have hpos := (cuQGenFun_pos_of_isDensityMatrix hρσ.isDensityMatrix_left σ (α - 1)).ne'
  have hlim := ((Real.continuousAt_log hpos).tendsto.comp hgen).const_mul (α - 1)⁻¹
  simpa only [Function.comp_def, regCuQRenyi_def, cuQRenyiReal_def, cuQCGF_def] using hlim

end RegularizationLimit

end Papers.arxiv_2606_31205
