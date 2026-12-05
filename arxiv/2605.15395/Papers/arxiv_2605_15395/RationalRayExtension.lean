module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oscar Peralta, "Equivalence and Separation
   for Multivariate Matrix-Exponential and Phase-Type Distribution Classes", arXiv:2605.15395v1,
   https://arxiv.org/abs/2605.15395v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Papers.arxiv_2605_15395.MultivariateClasses

import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Convex
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Papers.arxiv_2605_15395.BladtNielsenRationality
import Papers.arxiv_2605_15395.LeadingFactorization

/-!
# Maximal-Minor Cramer Realization and Global Rational Extension on $\mathbb{R}_+^n$

This module formalizes the maximal-minor Cramer linear system and complex one-variable analytic
continuation from small rays to the entire nonnegative orthant `nonnegOrthant n` for
Bladt--Nielsen's multivariate matrix-exponential class $\mathrm{MVME}_n$ (`IsMVME`) in Section 2
(`\label{def-bn}`, lines 131–133) of Oscar Peralta, *Equivalence and Separation for Multivariate
Matrix-Exponential and Phase-Type Distribution Classes* (`arXiv:2605.15395`), in Lean with standard
axioms:

1. **Maximal-minor Cramer realization on small rays (`exists_raw_rational_of_isMVME`)**:
   Selecting a maximal nonvanishing Hankel minor of size `m₀ ≤ D` from
   `hankelDetPoly_eq_zero_of_isMVME` and solving the linear system via `Matrix.adjugate` yields
   homogeneous numerator and denominator polynomials satisfying
   `eval (u • a) Q * jointLaplace μ (u • a) = eval (u • a) P` for `a ∈ nonnegOrthant n` and
   `0 ≤ u` with `u * ∑ j, a j ≤ θ / 2`.
2. **Complex line analyticity and global rational identity (`eq_on_nonnegOrthant_of_ray_small`)**:
   Extending `w ↦ ∫ x, exp (-w * (s ⬝ᵥ x)) ∂μ` holomorphically to the open half-plane
   `{w : ℂ | -R < w.re}` and applying identity of analytic functions extends the rational identity
   `jointLaplace μ s * eval s Q = eval s P` to all `s ∈ nonnegOrthant n`.

## Main declarations

* `Papers.«arxiv-2605.15395».exists_raw_rational_of_isMVME`,
  `Papers.«arxiv-2605.15395».eq_on_nonnegOrthant_of_ray_small`.

## Source correspondence

* `MVME_MVPH_Final.tex`, Section 2 (`\label{sec-defs}`),
  Definition 2.4 (`\label{def-bn}`, lines 131–133):
  maximal-minor Cramer rational realization and analytic continuation to `nonnegOrthant n` used in
  `Papers.«arxiv-2605.15395».CoprimeRationalReduction`.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Polynomial Set
open scoped ENNReal NNReal Matrix Topology

namespace Papers.arxiv_2605_15395

/-! ### 1. Maximal-Minor Cramer Realization -/

private lemma adjugate_sPoly_isHomogeneous {n m₀ : ℕ} (μ : Measure (Fin n → ℝ))
    (r₀ : Fin m₀ → ℕ) (i k : Fin m₀) :
    let W : ℕ := (∑ r : Fin m₀, r₀ r) + ∑ c : Fin m₀, c.1
    let M : Matrix (Fin m₀) (Fin m₀) (MvPolynomial (Fin n) ℝ) :=
      Matrix.of fun r c ↦ sPoly μ (r₀ r + c.1)
    (M.adjugate i k).IsHomogeneous (W - r₀ k - i.1) := by
  intro W M
  rw [Matrix.adjugate_apply, Matrix.det_apply']
  refine MvPolynomial.IsHomogeneous.sum _ _ _ fun σ _ ↦ ?_
  have hsign : (↑↑(Equiv.Perm.sign σ) : MvPolynomial (Fin n) ℝ) =
      MvPolynomial.C ((Equiv.Perm.sign σ : ℤ) : ℝ) := by simp
  rw [hsign]
  by_cases hσ : σ i = k
  · have hdiag : (M.updateRow k (Pi.single i 1)) (σ i) i = 1 := by
      rw [hσ]
      simp only [Matrix.updateRow_apply, ↓reduceIte, Pi.single_eq_same]
    have hoff : ∀ c ∈ Finset.univ.erase i,
        (M.updateRow k (Pi.single i 1)) (σ c) c = sPoly μ (r₀ (σ c) + c.1) := by
      intro c hc
      have hne : σ c ≠ k := hσ ▸ σ.injective.ne (Finset.ne_of_mem_erase hc)
      simp only [Matrix.updateRow_apply, hne, ↓reduceIte]
      rfl
    have hprod_split :
        (∏ c : Fin m₀, (M.updateRow k (Pi.single i 1)) (σ c) c) =
          ∏ c ∈ Finset.univ.erase i, sPoly μ (r₀ (σ c) + c.1) := by
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i), hdiag, one_mul]
      exact Finset.prod_congr rfl hoff
    rw [hprod_split]
    have hprod := MvPolynomial.IsHomogeneous.prod (Finset.univ.erase i)
      (fun c ↦ sPoly μ (r₀ (σ c) + c.1)) (fun c ↦ r₀ (σ c) + c.1)
      (fun c _ ↦ isHomogeneous_sPoly μ (r₀ (σ c) + c.1))
    have hdeg : (∑ c ∈ Finset.univ.erase i, (r₀ (σ c) + c.1)) = W - r₀ k - i.1 := by
      have hsum_r : (∑ c ∈ Finset.univ.erase i, r₀ (σ c)) + r₀ k = ∑ r : Fin m₀, r₀ r := by
        calc (∑ c ∈ Finset.univ.erase i, r₀ (σ c)) + r₀ k
            = r₀ (σ i) + ∑ c ∈ Finset.univ.erase i, r₀ (σ c) := by rw [hσ, add_comm]
          _ = ∑ c : Fin m₀, r₀ (σ c) :=
              Finset.add_sum_erase Finset.univ (fun c ↦ r₀ (σ c)) (Finset.mem_univ i)
          _ = ∑ r : Fin m₀, r₀ r := Equiv.sum_comp σ r₀
      have hsum_c : (∑ c ∈ Finset.univ.erase i, c.1) + i.1 = ∑ c : Fin m₀, c.1 := by
        rw [add_comm]
        exact Finset.add_sum_erase Finset.univ (fun c : Fin m₀ ↦ c.1) (Finset.mem_univ i)
      have hk_le : r₀ k ≤ ∑ r : Fin m₀, r₀ r :=
        Finset.single_le_sum (f := fun r : Fin m₀ ↦ r₀ r) (fun _ _ ↦ Nat.zero_le _)
          (Finset.mem_univ k)
      have hi_le : i.1 ≤ ∑ c : Fin m₀, c.1 :=
        Finset.single_le_sum (f := fun c : Fin m₀ ↦ c.1) (fun _ _ ↦ Nat.zero_le _)
          (Finset.mem_univ i)
      rw [Finset.sum_add_distrib]
      dsimp only [W]
      omega
    rw [hdeg] at hprod
    simpa using (MvPolynomial.isHomogeneous_C (Fin n) ((Equiv.Perm.sign σ : ℤ) : ℝ)).mul hprod
  · have hk0 : (M.updateRow k (Pi.single i 1)) (σ (σ.symm k)) (σ.symm k) = 0 := by
      have hne_i : σ.symm k ≠ i := fun h ↦ hσ (h ▸ Equiv.apply_symm_apply σ k)
      simp only [Matrix.updateRow_apply, Equiv.apply_symm_apply, ↓reduceIte,
        Pi.single_eq_of_ne hne_i]
    rw [Finset.prod_eq_zero (f := fun c : Fin m₀ ↦ (M.updateRow k (Pi.single i 1)) (σ c) c)
      (Finset.mem_univ (σ.symm k)) hk0, mul_zero]
    exact MvPolynomial.isHomogeneous_zero (Fin n) ℝ (W - r₀ k - i.1)

private lemma jointLaplace_pos {n : ℕ} {μ : Measure (Fin n → ℝ)}
    (hsupp : IsSupportedOnNonnegOrthant μ) {s : Fin n → ℝ} (hs : s ∈ nonnegOrthant n) :
    0 < jointLaplace μ s := by
  let _ := hsupp.isProbabilityMeasure
  refine lt_of_le_of_ne (jointLaplace_nonneg μ s) (fun h0 ↦ ?_)
  have hint := hsupp.integrable_exp_neg_dotProduct hs
  have hnull : ∀ k : ℕ, μ {x | ((k + 1 : ℝ))⁻¹ ≤ Real.exp (-(s ⬝ᵥ x))} = 0 := by
    intro k
    have hle := mul_meas_ge_le_integral_of_nonneg (Eventually.of_forall fun _ ↦ (Real.exp_pos _).le)
      hint (((k + 1 : ℝ))⁻¹)
    rw [← jointLaplace_def, ← h0] at hle
    have hpos : (0 : ℝ) < ((k + 1 : ℝ))⁻¹ := by positivity
    have hmeas0 : (μ {x | ((k + 1 : ℝ))⁻¹ ≤ Real.exp (-(s ⬝ᵥ x))}).toReal = 0 :=
      le_antisymm (nonpos_of_mul_nonpos_right hle hpos) ENNReal.toReal_nonneg
    have hiff := ENNReal.toReal_eq_zero_iff (x := μ {x | ((k + 1 : ℝ))⁻¹ ≤ Real.exp (-(s ⬝ᵥ x))})
    exact (hiff.mp hmeas0).resolve_right (measure_ne_top μ _)
  have huniv : (Set.univ : Set (Fin n → ℝ)) ⊆
      ⋃ k : ℕ, {x | ((k + 1 : ℝ))⁻¹ ≤ Real.exp (-(s ⬝ᵥ x))} := by
    intro x _
    obtain ⟨k, hk⟩ := exists_nat_gt (Real.exp (-(s ⬝ᵥ x)))⁻¹
    refine Set.mem_iUnion.mpr ⟨k, ?_⟩
    simp only [Set.mem_ofPred_eq]
    have hpos1 : 0 < Real.exp (-(s ⬝ᵥ x)) := Real.exp_pos _
    have hpos2 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    rw [inv_le_comm₀ hpos2 hpos1]
    linarith
  have h1 : μ Set.univ = 0 :=
    le_antisymm ((measure_mono huniv).trans (measure_iUnion_null hnull).le) bot_le
  simp at h1

/-- **Maximal-minor Cramer realization on small rays**:
For `1 ≤ n` and any `IsMVME` measure `μ`, there exist multivariate polynomials `P, Q` with
`Q ≠ 0` such that `eval (u • a) Q * jointLaplace μ (u • a) = eval (u • a) P` for all
`a ∈ nonnegOrthant n` and `0 ≤ u` with `u * ∑ j, a j ≤ θ / 2`. -/
theorem exists_raw_rational_of_isMVME {n : ℕ} (hn : 1 ≤ n)
    {μ : Measure (Fin n → ℝ)} (hμ : IsMVME μ) {θ : ℝ} (hθ : 0 < θ)
    (hint : Integrable (fun x : Fin n → ℝ ↦ Real.exp (θ * ∑ j, x j)) μ) :
    ∃ P Q : MvPolynomial (Fin n) ℝ, Q ≠ 0 ∧
      ∀ a : Fin n → ℝ, a ∈ nonnegOrthant n → ∀ u : ℝ, 0 ≤ u → u * (∑ j, a j) ≤ θ / 2 →
        MvPolynomial.eval (u • a) Q * jointLaplace μ (u • a) = MvPolynomial.eval (u • a) P := by
  classical
  obtain ⟨D, hD_zero⟩ := hankelDetPoly_eq_zero_of_isMVME hn hμ
  let S_rank : Finset ℕ := (Finset.range (D + 1)).filter fun m ↦
    ∃ r : Fin m → ℕ, (∀ i, D ≤ r i) ∧ hankelDetPoly μ m r ≠ 0
  have h0_mem : 0 ∈ S_rank := by
    simp only [S_rank, Finset.mem_filter, Finset.mem_range]
    refine ⟨Nat.succ_pos D, Fin.elim0, fun i ↦ Fin.elim0 i, ?_⟩
    rw [hankelDetPoly_zero]
    exact one_ne_zero
  let m₀ : ℕ := S_rank.max' ⟨0, h0_mem⟩
  have hm₀_mem : m₀ ∈ S_rank := Finset.max'_mem S_rank ⟨0, h0_mem⟩
  simp only [S_rank, Finset.mem_filter, Finset.mem_range] at hm₀_mem
  obtain ⟨hm₀_lt, r₀, hr₀_ge, hH_ne0⟩ := hm₀_mem
  let H : MvPolynomial (Fin n) ℝ := hankelDetPoly μ m₀ r₀
  let W : ℕ := (∑ r : Fin m₀, r₀ r) + ∑ c : Fin m₀, c.1
  have hH_hom : H.IsHomogeneous W := isHomogeneous_hankelDetPoly μ m₀ r₀
  have hmax_vanish : ∀ N : ℕ, D + m₀ ≤ N →
      hankelDetPoly μ (m₀ + 1) (Fin.snoc r₀ (N - m₀)) = 0 := by
    intro N hN
    let r' : Fin (m₀ + 1) → ℕ := Fin.snoc r₀ (N - m₀)
    have hr'_ge : ∀ i : Fin (m₀ + 1), D ≤ r' i :=
      Fin.lastCases (by simp [r', show D ≤ N - m₀ by omega]) (fun i ↦ by simp [r', hr₀_ge i])
    by_cases hmD : m₀ = D
    · have hD' : ∀ m' : ℕ, m' = D → ∀ r'' : Fin (m' + 1) → ℕ, (∀ i, D ≤ r'' i) →
          hankelDetPoly μ (m' + 1) r'' = 0 := by
        rintro _ rfl r'' hr''; exact hD_zero r'' hr''
      exact hD' m₀ hmD r' hr'_ge
    · by_contra hne
      have hmem : m₀ + 1 ∈ S_rank := by
        simp only [S_rank, Finset.mem_filter, Finset.mem_range]
        exact ⟨by omega, r', hr'_ge, hne⟩
      have hle := Finset.le_max' S_rank (m₀ + 1) hmem
      omega
  let M_poly : Matrix (Fin m₀) (Fin m₀) (MvPolynomial (Fin n) ℝ) :=
    Matrix.of fun r c ↦ sPoly μ (r₀ r + c.1)
  let v_poly : Fin m₀ → MvPolynomial (Fin n) ℝ := fun r ↦ -sPoly μ (r₀ r + m₀)
  let q_poly : Fin m₀ → MvPolynomial (Fin n) ℝ := M_poly.adjugate *ᵥ v_poly
  let c : Fin (m₀ + 1) → MvPolynomial (Fin n) ℝ :=
    Fin.cons H (fun j : Fin m₀ ↦ q_poly (Fin.rev j))
  have hc_hom : ∀ t : Fin (m₀ + 1), (c t).IsHomogeneous (W + t.1) := by
    refine Fin.cases (by simpa [c] using hH_hom) fun j ↦ ?_
    simp only [c, Fin.cons_succ, Fin.val_succ, q_poly, Matrix.mulVec, dotProduct]
    refine MvPolynomial.IsHomogeneous.sum _ _ _ fun k _ ↦ ?_
    have hm := (adjugate_sPoly_isHomogeneous μ r₀ (Fin.rev j) k).mul
      (isHomogeneous_sPoly μ (r₀ k + m₀)).neg
    have hdeg : (W - r₀ k - (Fin.rev j).1) + (r₀ k + m₀) = W + (j.1 + 1) := by
      have hr_le : r₀ k ≤ ∑ r : Fin m₀, r₀ r :=
        Finset.single_le_sum (f := fun r : Fin m₀ ↦ r₀ r) (fun _ _ ↦ Nat.zero_le _)
          (Finset.mem_univ k)
      have hc_le : (Fin.rev j).1 ≤ ∑ c : Fin m₀, c.1 :=
        Finset.single_le_sum (f := fun c : Fin m₀ ↦ c.1) (fun _ _ ↦ Nat.zero_le _)
          (Finset.mem_univ (Fin.rev j))
      have hrev : (Fin.rev j).1 + (j.1 + 1) = m₀ := by simp [Fin.val_rev]
      dsimp only [W]
      omega
    rwa [hdeg] at hm
  have hrec_poly : ∀ N : ℕ, D + m₀ ≤ N →
      (∑ t : Fin (m₀ + 1), c t * sPoly μ (N - t.1)) = 0 := by
    intro N hN
    by_contra hne0
    let U_pos : Set (Fin n → ℝ) := {a | ∀ j, 0 < a j}
    have hU_open : IsOpen U_pos := by
      have hEq : U_pos = ⋂ j : Fin n, (fun a : Fin n → ℝ ↦ a j) ⁻¹' Set.Ioi 0 := by
        ext a; simp [U_pos]
      rw [hEq]
      exact isOpen_iInter_of_finite fun j ↦ isOpen_Ioi.preimage (continuous_apply j)
    obtain ⟨a, _, ha_ne⟩ := exists_eval_ne_zero_of_isOpen_nonempty (mul_ne_zero hH_ne0 hne0)
      hU_open ⟨fun _ ↦ 1, fun _ ↦ zero_lt_one⟩
    rw [map_mul] at ha_ne
    have hHa : MvPolynomial.eval a H ≠ 0 := left_ne_zero_of_mul ha_ne
    have hsum_ne : MvPolynomial.eval a (∑ t : Fin (m₀ + 1), c t * sPoly μ (N - t.1)) ≠ 0 :=
      right_ne_zero_of_mul ha_ne
    let Ma : Matrix (Fin m₀) (Fin m₀) ℝ :=
      Matrix.of fun r col ↦ MvPolynomial.eval a (sPoly μ (r₀ r + col.1))
    have hMa_det : Ma.det ≠ 0 := by
      have h1 : MvPolynomial.eval a H = Ma.det := eval_hankelDetPoly μ m₀ r₀ a
      rwa [← h1]
    let u_row : Fin m₀ → ℝ := fun col ↦ MvPolynomial.eval a (sPoly μ ((N - m₀) + col.1))
    have hMaT_det : IsUnit Maᵀ.det := by
      rw [Matrix.det_transpose]; exact isUnit_iff_ne_zero.mpr hMa_det
    let lam : Fin m₀ → ℝ := Maᵀ⁻¹ *ᵥ u_row
    have hlam : ∀ col : Fin m₀, ∑ r : Fin m₀, lam r * Ma r col = u_row col := by
      intro col
      have hmv : Maᵀ *ᵥ lam = u_row := by
        dsimp only [lam]
        rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hMaT_det, Matrix.one_mulVec]
      have hcol := congrFun hmv col
      simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply] at hcol
      rw [← hcol]
      exact Finset.sum_congr rfl fun r _ ↦ mul_comm _ _
    let r_ext : Fin (m₀ + 1) → ℕ := Fin.snoc r₀ (N - m₀)
    let B₀ : Matrix (Fin (m₀ + 1)) (Fin (m₀ + 1)) ℝ :=
      Matrix.of fun r col ↦ MvPolynomial.eval a (sPoly μ (r_ext r + col.1))
    have hB₀_det : B₀.det = 0 := by
      have h1 := eval_hankelDetPoly μ (m₀ + 1) r_ext a
      rw [hmax_vanish N hN, map_zero] at h1
      exact h1.symm
    let e : Fin m₀ ⊕ Fin 1 ≃ Fin (m₀ + 1) := finSumFinEquiv
    let rhs_last : ℝ := MvPolynomial.eval a (sPoly μ ((N - m₀) + m₀))
    let top_col : Matrix (Fin m₀) (Fin 1) ℝ :=
      Matrix.of fun r _ ↦ MvPolynomial.eval a (sPoly μ (r₀ r + m₀))
    let B₁ : Matrix (Fin m₀ ⊕ Fin 1) (Fin m₀ ⊕ Fin 1) ℝ :=
      Matrix.fromBlocks Ma top_col (Matrix.of fun _ col ↦ u_row col) (Matrix.of fun _ _ ↦ rhs_last)
    have hB₁_eq : B₀.submatrix e e = B₁ := by
      ext (r | r) (col | col)
      · simp [e, B₀, B₁, Ma, r_ext, finSumFinEquiv, Fin.snoc]
      · rw [Subsingleton.elim col 0]
        simp [e, B₀, B₁, top_col, r_ext, finSumFinEquiv, Fin.snoc]
      · rw [Subsingleton.elim r 0]
        simp [e, B₀, B₁, u_row, r_ext, finSumFinEquiv, Fin.snoc]
      · rw [Subsingleton.elim r 0, Subsingleton.elim col 0]
        simp [e, B₀, B₁, rhs_last, r_ext, finSumFinEquiv, Fin.snoc]
    have hB₁_det : B₁.det = 0 := by rw [← hB₁_eq, Matrix.det_submatrix_equiv_self, hB₀_det]
    let diff_last : ℝ := rhs_last - ∑ r : Fin m₀, lam r * MvPolynomial.eval a (sPoly μ (r₀ r + m₀))
    let B₂ : Matrix (Fin m₀ ⊕ Fin 1) (Fin m₀ ⊕ Fin 1) ℝ :=
      Matrix.fromBlocks Ma top_col 0 (Matrix.of fun _ _ ↦ diff_last)
    let L_mat : Matrix (Fin m₀ ⊕ Fin 1) (Fin m₀ ⊕ Fin 1) ℝ :=
      Matrix.fromBlocks 1 0 (Matrix.of fun _ r ↦ lam r) 1
    have hB₁_fac : L_mat * B₂ = B₁ := by
      rw [show L_mat = Matrix.fromBlocks 1 0 (Matrix.of fun _ r ↦ lam r) 1 from rfl,
        show B₂ = Matrix.fromBlocks Ma top_col 0 (Matrix.of fun _ _ ↦ diff_last) from rfl,
        Matrix.fromBlocks_multiply]
      ext (r | r) (col | col)
      · simp [B₁]
      · simp [B₁]
      · rw [Subsingleton.elim r 0]; simp [B₁, Matrix.mul_apply, hlam col]
      · rw [Subsingleton.elim r 0, Subsingleton.elim col 0]
        simp [B₁, Matrix.mul_apply, top_col, diff_last]
    dsimp only [L_mat, B₂] at hB₁_fac
    rw [← hB₁_fac, Matrix.det_mul, Matrix.det_fromBlocks_zero₁₂,
      Matrix.det_fromBlocks_zero₂₁, Matrix.det_one] at hB₁_det
    simp only [Matrix.det_unique, Matrix.of_apply, Matrix.one_apply_eq, one_mul,
      mul_eq_zero, hMa_det, false_or] at hB₁_det
    have hrhs_eq :
        rhs_last = ∑ r : Fin m₀, lam r * MvPolynomial.eval a (sPoly μ (r₀ r + m₀)) :=
      sub_eq_zero.mp hB₁_det
    let va : Fin m₀ → ℝ := fun r ↦ -MvPolynomial.eval a (sPoly μ (r₀ r + m₀))
    have hadj_mul : Ma *ᵥ (Ma.adjugate *ᵥ va) = Ma.det • va := by
      rw [Matrix.mulVec_mulVec, Matrix.mul_adjugate, Matrix.smul_mulVec, Matrix.one_mulVec]
    have hdot_eq : (Ma.adjugate *ᵥ va) ⬝ᵥ u_row = -(Ma.det * rhs_last) := by
      have h1 : (Ma.adjugate *ᵥ va) ⬝ᵥ (lam ᵥ* Ma) = (Ma *ᵥ (Ma.adjugate *ᵥ va)) ⬝ᵥ lam := by
        rw [dotProduct_comm, ← Matrix.dotProduct_mulVec, dotProduct_comm]
      have hlam_vec : lam ᵥ* Ma = u_row := funext fun col ↦ hlam col
      rw [← hlam_vec, h1, hadj_mul, smul_dotProduct, smul_eq_mul, hrhs_eq]
      simp only [va, dotProduct, Finset.mul_sum, mul_neg, neg_mul, Finset.sum_neg_distrib, neg_inj]
      refine Finset.sum_congr rfl fun r _ ↦ by ring
    have heval_c_sum :
        MvPolynomial.eval a (∑ t : Fin (m₀ + 1), c t * sPoly μ (N - t.1)) = 0 := by
      rw [map_sum, Fin.sum_univ_succ]
      simp only [c, Fin.cons_zero, Fin.cons_succ, map_mul, Fin.val_succ]
      have hsum_rev :
          (∑ j : Fin m₀,
            MvPolynomial.eval a (q_poly (Fin.rev j)) *
              MvPolynomial.eval a (sPoly μ (N - (j.1 + 1)))) =
          ∑ k : Fin m₀, MvPolynomial.eval a (q_poly k) * u_row k := by
        rw [← Equiv.sum_comp (Fin.revPerm)]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        have hidx : N - ((Fin.revPerm k).1 + 1) = (N - m₀) + k.1 := by
          simp only [Fin.revPerm_apply, Fin.val_rev]; omega
        rw [hidx]
        simp [u_row]
      have hq_eval : ∀ k : Fin m₀, MvPolynomial.eval a (q_poly k) = (Ma.adjugate *ᵥ va) k := by
        intro k
        dsimp only [q_poly, Matrix.mulVec, dotProduct]
        rw [map_sum]
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        rw [map_mul]
        have hadj_entry : MvPolynomial.eval a (M_poly.adjugate k r) = Ma.adjugate k r := by
          have hm := (MvPolynomial.eval a).map_adjugate M_poly
          have hMeq : (MvPolynomial.eval a).mapMatrix M_poly = Ma := by ext i j; simp [M_poly, Ma]
          rw [hMeq] at hm
          exact congrFun (congrFun hm k) r
        rw [hadj_entry]
        simp [v_poly, va]
      rw [hsum_rev]
      simp_rw [hq_eval]
      rw [eval_hankelDetPoly μ m₀ r₀ a, show N = (N - m₀) + m₀ by omega]
      change Ma.det * rhs_last + (Ma.adjugate *ᵥ va) ⬝ᵥ u_row = 0
      rw [hdot_eq]
      ring
    exact hsum_ne heval_c_sum
  let Q : MvPolynomial (Fin n) ℝ := ∑ t : Fin (m₀ + 1), c t
  let P : MvPolynomial (Fin n) ℝ :=
    ∑ k ∈ Finset.range (D + m₀ + 1),
      ∑ t ∈ (Finset.univ : Finset (Fin (m₀ + 1))).filter (fun t ↦ t.1 ≤ k),
        c t * sPoly μ (k - t.1)
  have hQ_ne0 : Q ≠ 0 := by
    intro hQ0
    have hcomp := congrArg (MvPolynomial.homogeneousComponent W) hQ0
    rw [map_zero, map_sum, Fin.sum_univ_succ] at hcomp
    have h0_comp : MvPolynomial.homogeneousComponent W (c 0) = H := by
      simpa [c] using MvPolynomial.homogeneousComponent_eq_self hH_hom
    have hsucc_comp :
        (∑ j : Fin m₀, MvPolynomial.homogeneousComponent W (c j.succ)) = 0 :=
      Finset.sum_eq_zero fun j _ ↦ by
        rw [MvPolynomial.homogeneousComponent_of_mem (hc_hom j.succ)]; simp
    rw [h0_comp, hsucc_comp, add_zero] at hcomp
    exact hH_ne0 hcomp
  have hcs_hom : ∀ (k : ℕ) (t : Fin (m₀ + 1)), t.1 ≤ k →
      (c t * sPoly μ (k - t.1)).IsHomogeneous (W + k) := fun k t hle ↦ by
    have hm := (hc_hom t).mul (isHomogeneous_sPoly μ (k - t.1))
    rwa [show (W + t.1) + (k - t.1) = W + k by omega] at hm
  refine ⟨P, Q, hQ_ne0, fun a ha u hu huθ ↦ ?_⟩
  rcases eq_or_lt_of_le hu with rfl | hu_pos
  · simp only [zero_smul]
    have h0_eq_smul : (0 : Fin n → ℝ) = (0 : ℝ) • (0 : Fin n → ℝ) := by simp
    by_cases hW0 : W = 0
    · have hc_zero : ∀ j : Fin m₀, MvPolynomial.eval 0 (c j.succ) = 0 := fun j ↦ by
        have hhom := hc_hom j.succ; rw [hW0, zero_add] at hhom
        rw [h0_eq_smul, hhom.eval_smul]; simp
      have hQ_eval0 : MvPolynomial.eval 0 Q = MvPolynomial.eval 0 H := by
        dsimp only [Q]
        rw [map_sum, Fin.sum_univ_succ]
        have hsum0 : (∑ j : Fin m₀, MvPolynomial.eval 0 (c j.succ)) = 0 :=
          Finset.sum_eq_zero fun j _ ↦ hc_zero j
        rw [hsum0, add_zero]
        simp only [c, Fin.cons_zero]
      have hP_eval0 : MvPolynomial.eval 0 P = MvPolynomial.eval 0 H := by
        dsimp only [P]; rw [map_sum, Finset.sum_eq_single 0]
        · rw [map_sum, Finset.sum_eq_single (0 : Fin (m₀ + 1))]
          · simp only [c, Fin.cons_zero, Fin.val_zero, Nat.sub_zero, map_mul,
              eval_sPoly_zero hμ.1, mul_one]
          · intro t ht ht0
            have ht_le : t.1 ≤ 0 := (Finset.mem_filter.mp ht).2
            exact absurd (Fin.ext (by simp only [Fin.val_zero]; omega)) ht0
          · intro h0_not; simp at h0_not
        · intro k _ hk0
          rw [map_sum]; refine Finset.sum_eq_zero fun t ht ↦ ?_
          rw [h0_eq_smul, (hcs_hom k t (Finset.mem_filter.mp ht).2).eval_smul,
            zero_pow (by omega), zero_mul]
        · intro h0_not; exact absurd (Finset.mem_range.mpr (Nat.succ_pos _)) h0_not
      let _ := hμ.1.isProbabilityMeasure
      rw [jointLaplace_zero, mul_one, hQ_eval0, hP_eval0]
    · have hQ_eval0 : MvPolynomial.eval 0 Q = 0 := by
        dsimp only [Q]; rw [map_sum]; refine Finset.sum_eq_zero fun t _ ↦ ?_
        rw [h0_eq_smul, (hc_hom t).eval_smul, zero_pow (by omega), zero_mul]
      have hP_eval0 : MvPolynomial.eval 0 P = 0 := by
        dsimp only [P]; rw [map_sum]; refine Finset.sum_eq_zero fun k _ ↦ ?_
        rw [map_sum]; refine Finset.sum_eq_zero fun t ht ↦ ?_
        rw [h0_eq_smul, (hcs_hom k t (Finset.mem_filter.mp ht).2).eval_smul,
          zero_pow (by omega), zero_mul]
      rw [hQ_eval0, zero_mul, hP_eval0]
  · have hu_abs : |u| * (∑ j, |a j|) ≤ θ := by
      have habs_a : (∑ j, |a j|) = ∑ j, a j := Finset.sum_congr rfl fun j _ ↦ abs_of_nonneg (ha j)
      rw [abs_of_pos hu_pos, habs_a]; linarith
    have hL_tsum :
        jointLaplace μ (u • a) = ∑' k : ℕ, MvPolynomial.eval a (sPoly μ k) * u ^ k := by
      rw [← laplaceStieltjes_map_dotProduct]
      exact laplaceStieltjes_dotProduct_eq_tsum_sPoly hμ.1 hθ hint a hu_abs
    let f : ℕ → ℝ := fun k ↦ MvPolynomial.eval a (sPoly μ k)
    have hf_summ : Summable fun k : ℕ ↦ f k * u ^ k := by
      by_contra hns; rw [tsum_eq_zero_of_not_summable hns] at hL_tsum
      have hpos : 0 < jointLaplace μ (u • a) :=
        jointLaplace_pos hμ.1 (smul_mem_nonnegOrthant hu_pos.le ha)
      linarith
    have hQ_eval :
        MvPolynomial.eval (u • a) Q =
          u ^ W * ∑ t : Fin (m₀ + 1), MvPolynomial.eval a (c t) * u ^ t.1 := by
      dsimp only [Q]; rw [map_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun t _ ↦ ?_
      rw [(hc_hom t).eval_smul, pow_add]; ring
    have hterm_hasSum : ∀ t ∈ (Finset.univ : Finset (Fin (m₀ + 1))),
        HasSum
          (fun k : ℕ ↦ if t.1 ≤ k then (MvPolynomial.eval a (c t) * f (k - t.1)) * u ^ k else 0)
          ((MvPolynomial.eval a (c t) * u ^ t.1) * ∑' k : ℕ, f k * u ^ k) := by
      intro t _
      have hs := hf_summ.hasSum.mul_left (MvPolynomial.eval a (c t) * u ^ t.1)
      let g : ℕ → ℝ := fun k ↦
        if k < t.1 then 0 else (MvPolynomial.eval a (c t) * u ^ t.1) * (f (k - t.1) * u ^ (k - t.1))
      have hpre : ∑ j ∈ Finset.range t.1, g j = 0 :=
        Finset.sum_eq_zero fun j hj ↦ by simp [g, Finset.mem_range.mp hj]
      have hg_shift : HasSum (fun k ↦ g (k + t.1))
          ((MvPolynomial.eval a (c t) * u ^ t.1) * ∑' k : ℕ, f k * u ^ k) :=
        hs.congr_fun fun k ↦ by dsimp only [g]; simp [show ¬ (k + t.1 < t.1) by omega]
      rw [hasSum_nat_add_iff t.1, hpre, add_zero] at hg_shift
      refine hg_shift.congr_fun fun k ↦ ?_
      by_cases htk : t.1 ≤ k
      · dsimp only [g]; simp only [htk, show ¬ (k < t.1) by omega, ↓reduceIte]
        have hk_pow : u ^ t.1 * u ^ (k - t.1) = u ^ k := by rw [← pow_add, Nat.add_sub_of_le htk]
        calc MvPolynomial.eval a (c t) * f (k - t.1) * u ^ k
            = MvPolynomial.eval a (c t) * f (k - t.1) * (u ^ t.1 * u ^ (k - t.1)) := by rw [hk_pow]
          _ = MvPolynomial.eval a (c t) * u ^ t.1 * (f (k - t.1) * u ^ (k - t.1)) := by ring
      · dsimp only [g]; simp [htk, show k < t.1 by omega]
    have hsum_all := _root_.hasSum_sum hterm_hasSum
    have hprod_tsum :
        (∑ t : Fin (m₀ + 1), MvPolynomial.eval a (c t) * u ^ t.1) * (∑' k : ℕ, f k * u ^ k) =
          ∑ k ∈ Finset.range (D + m₀ + 1),
            (∑ t ∈ (Finset.univ : Finset (Fin (m₀ + 1))).filter (fun t ↦ t.1 ≤ k),
              MvPolynomial.eval a (c t) * f (k - t.1)) * u ^ k := by
      have hmul_eq :
          (∑ t : Fin (m₀ + 1), MvPolynomial.eval a (c t) * u ^ t.1) * (∑' k : ℕ, f k * u ^ k) =
            ∑ t : Fin (m₀ + 1), (MvPolynomial.eval a (c t) * u ^ t.1) * ∑' k : ℕ, f k * u ^ k :=
        Finset.sum_mul _ _ _
      rw [hmul_eq, ← hsum_all.tsum_eq, tsum_eq_sum]
      · refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [Finset.sum_filter, Finset.sum_mul]
        refine Finset.sum_congr rfl fun t _ ↦ ?_
        split_ifs <;> ring
      · intro k hk
        rw [Finset.mem_range, not_lt] at hk
        have htle : ∀ t : Fin (m₀ + 1), t.1 ≤ k := fun t ↦ by omega
        simp_rw [htle, ite_true, ← Finset.sum_mul]
        have hrec_a := congrArg (MvPolynomial.eval a) (hrec_poly k (by omega))
        rw [map_sum, map_zero] at hrec_a; simp only [map_mul] at hrec_a
        rw [hrec_a, zero_mul]
    rw [hQ_eval, hL_tsum, mul_assoc, hprod_tsum]
    dsimp only [P]; rw [map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [map_sum, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun t ht ↦ ?_
    rw [(hcs_hom k t (Finset.mem_filter.mp ht).2).eval_smul, map_mul, pow_add]
    dsimp only [f]; ring

/-! ### 2. Complex Line Analyticity and Global Rational Identity -/

private lemma analyticOnNhd_complex_laplace_halfPlane {n : ℕ} {μ : Measure (Fin n → ℝ)}
    (hsupp : IsSupportedOnNonnegOrthant μ) {θ : ℝ} (hθ : 0 < θ)
    (hint : Integrable (fun x : Fin n → ℝ ↦ Real.exp (θ * ∑ j, x j)) μ)
    (a : Fin n → ℝ) (ha : a ∈ nonnegOrthant n) :
    let R : ℝ := θ / (2 * (∑ j, a j + 1))
    AnalyticOnNhd ℂ
      (fun w : ℂ ↦ ∫ x : Fin n → ℝ, Complex.exp (-w * ((a ⬝ᵥ x : ℝ) : ℂ)) ∂μ)
      {w : ℂ | -R < w.re} := by
  intro R
  let _ := hsupp.isProbabilityMeasure
  let B_sum : ℝ := ∑ j, a j + 1
  have hB_pos : 0 < B_sum := by
    have hnn : 0 ≤ ∑ j, a j := Finset.sum_nonneg fun j _ ↦ ha j
    linarith
  have hR_pos : 0 < R := div_pos hθ (by positivity)
  have hopen : IsOpen {w : ℂ | -R < w.re} := isOpen_lt continuous_const Complex.continuous_re
  have hdiff :
      DifferentiableOn ℂ
        (fun w : ℂ ↦ ∫ x : Fin n → ℝ, Complex.exp (-w * ((a ⬝ᵥ x : ℝ) : ℂ)) ∂μ)
        {w : ℂ | -R < w.re} := by
    intro w₀ hw₀
    have hw₀_gt : -R < w₀.re := hw₀
    let δ : ℝ := (w₀.re + R) / 2
    have hδ_pos : 0 < δ := half_pos (by linarith)
    let r₁ : ℝ := max 0 ((R - w₀.re) / 2)
    have hr₁_nonneg : 0 ≤ r₁ := le_max_left _ _
    have hr₁_lt : r₁ < R := max_lt hR_pos (by linarith)
    have hball_re : ∀ w ∈ Metric.ball w₀ δ, -w.re ≤ r₁ := by
      intro w hw
      have hw1 : ‖w - w₀‖ < δ := by simpa [Metric.mem_ball, dist_eq_norm] using hw
      have hre_sub : -(w.re - w₀.re) ≤ ‖w - w₀‖ := by
        have h := Complex.abs_re_le_norm (w - w₀)
        simp only [Complex.sub_re] at h
        linarith [(abs_le.mp h).1]
      have hle0 : -w.re ≤ (R - w₀.re) / 2 := by dsimp only [δ] at *; linarith
      exact hle0.trans (le_max_right _ _)
    let η₁ : ℝ := (θ / 2) / B_sum
    have hη₁_pos : 0 < η₁ := div_pos (half_pos hθ) hB_pos
    let bound : (Fin n → ℝ) → ℝ := fun x ↦ η₁⁻¹ * Real.exp (θ * ∑ j, x j)
    have hdot_le : ∀ x ∈ nonnegOrthant n, a ⬝ᵥ x ≤ B_sum * ∑ j, x j := by
      intro x hx
      have hdot1 : a ⬝ᵥ x ≤ (∑ j, a j) * ∑ j, x j := by
        rw [dotProduct]
        calc ∑ j, a j * x j
            ≤ ∑ j, a j * (∑ i, x i) := Finset.sum_le_sum fun j _ ↦
              mul_le_mul_of_nonneg_left
                (Finset.single_le_sum (fun i _ ↦ hx i) (Finset.mem_univ j)) (ha j)
          _ = (∑ j, a j) * ∑ i, x i := (Finset.sum_mul _ _ _).symm
      have hsum_nn : 0 ≤ ∑ j, x j := Finset.sum_nonneg fun j _ ↦ hx j
      dsimp only [B_sum]
      nlinarith
    have hF_meas : ∀ w : ℂ, AEStronglyMeasurable
        (fun x : Fin n → ℝ ↦ Complex.exp (-w * ((a ⬝ᵥ x : ℝ) : ℂ))) μ := fun w ↦
      (Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp
        (continuous_const.dotProduct continuous_id)))).aestronglyMeasurable
    have hF'_meas : AEStronglyMeasurable
        (fun x : Fin n → ℝ ↦ -((a ⬝ᵥ x : ℝ) : ℂ) * Complex.exp (-w₀ * ((a ⬝ᵥ x : ℝ) : ℂ))) μ :=
      ((Complex.continuous_ofReal.comp (continuous_const.dotProduct continuous_id)).neg.mul
        (Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp
          (continuous_const.dotProduct continuous_id))))).aestronglyMeasurable
    have hint_w₀ : Integrable
        (fun x : Fin n → ℝ ↦ Complex.exp (-w₀ * ((a ⬝ᵥ x : ℝ) : ℂ))) μ := by
      refine Integrable.mono' hint (hF_meas w₀) ?_
      filter_upwards [hsupp.ae_mem_nonnegOrthant] with x hx
      rw [Complex.norm_exp, show (-w₀ * ((a ⬝ᵥ x : ℝ) : ℂ)).re = -w₀.re * (a ⬝ᵥ x) by simp]
      refine Real.exp_le_exp.mpr ?_
      have hdot_nn : 0 ≤ a ⬝ᵥ x := dotProduct_nonneg_of_mem_nonnegOrthant ha hx
      have hR_mul : R * B_sum = θ / 2 := by
        dsimp only [R]
        change (θ / (2 * B_sum)) * B_sum = θ / 2
        field_simp [hB_pos.ne']
      calc -w₀.re * (a ⬝ᵥ x) ≤ R * (a ⬝ᵥ x) :=
            mul_le_mul_of_nonneg_right (by linarith) hdot_nn
        _ ≤ R * (B_sum * ∑ j, x j) := mul_le_mul_of_nonneg_left (hdot_le x hx) hR_pos.le
        _ = (R * B_sum) * ∑ j, x j := by ring
        _ = (θ / 2) * ∑ j, x j := by rw [hR_mul]
        _ ≤ θ * ∑ j, x j := by
            have hsum_nn : 0 ≤ ∑ j, x j := Finset.sum_nonneg fun j _ ↦ hx j
            nlinarith
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := μ)
      (F := fun w x ↦ Complex.exp (-w * ((a ⬝ᵥ x : ℝ) : ℂ)))
      (F' := fun w x ↦ -((a ⬝ᵥ x : ℝ) : ℂ) * Complex.exp (-w * ((a ⬝ᵥ x : ℝ) : ℂ)))
      (bound := bound) (Metric.ball_mem_nhds w₀ hδ_pos)
      (Eventually.of_forall hF_meas) hint_w₀ hF'_meas ?_ (hint.const_mul η₁⁻¹)
      (Eventually.of_forall fun x w _ ↦ ?_)).2.differentiableAt.differentiableWithinAt
    · filter_upwards [hsupp.ae_mem_nonnegOrthant] with x hx
      intro w hw
      have hre_le : -w.re ≤ r₁ := hball_re w hw
      have hdot_nn : 0 ≤ a ⬝ᵥ x := dotProduct_nonneg_of_mem_nonnegOrthant ha hx
      rw [norm_mul, norm_neg, Complex.norm_real, Real.norm_of_nonneg hdot_nn, Complex.norm_exp,
        show (-w * ((a ⬝ᵥ x : ℝ) : ℂ)).re = -w.re * (a ⬝ᵥ x) by simp]
      have hlin : η₁ * (a ⬝ᵥ x) ≤ Real.exp (η₁ * (a ⬝ᵥ x)) := by
        linarith [Real.add_one_le_exp (η₁ * (a ⬝ᵥ x))]
      have hR_mul : R * B_sum = θ / 2 := by
        dsimp only [R]
        change (θ / (2 * B_sum)) * B_sum = θ / 2
        field_simp [hB_pos.ne']
      have hsum_exp : (η₁ + r₁) * (a ⬝ᵥ x) ≤ θ * ∑ j, x j := by
        have h1 : (η₁ + r₁) * B_sum ≤ θ := by
          dsimp only [η₁]
          rw [add_mul, div_mul_cancel₀ _ hB_pos.ne']
          nlinarith
        calc (η₁ + r₁) * (a ⬝ᵥ x)
            ≤ (η₁ + r₁) * (B_sum * ∑ j, x j) :=
              mul_le_mul_of_nonneg_left (hdot_le x hx) (add_nonneg hη₁_pos.le hr₁_nonneg)
          _ = ((η₁ + r₁) * B_sum) * ∑ j, x j := by ring
          _ ≤ θ * ∑ j, x j :=
              mul_le_mul_of_nonneg_right h1 (Finset.sum_nonneg fun j _ ↦ hx j)
      calc (a ⬝ᵥ x) * Real.exp (-w.re * (a ⬝ᵥ x))
          ≤ (a ⬝ᵥ x) * Real.exp (r₁ * (a ⬝ᵥ x)) :=
            mul_le_mul_of_nonneg_left
              (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hre_le hdot_nn)) hdot_nn
        _ = η₁⁻¹ * ((η₁ * (a ⬝ᵥ x)) * Real.exp (r₁ * (a ⬝ᵥ x))) := by
            field_simp [hη₁_pos.ne']
        _ ≤ η₁⁻¹ * (Real.exp (η₁ * (a ⬝ᵥ x)) * Real.exp (r₁ * (a ⬝ᵥ x))) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right hlin (Real.exp_pos _).le) (inv_nonneg.mpr hη₁_pos.le)
        _ = η₁⁻¹ * Real.exp ((η₁ + r₁) * (a ⬝ᵥ x)) := by
            rw [← Real.exp_add]; ring_nf
        _ ≤ bound x :=
            mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hsum_exp) (inv_nonneg.mpr hη₁_pos.le)
    · simpa [mul_comm] using (((hasDerivAt_id w).neg.mul_const ((a ⬝ᵥ x : ℝ) : ℂ)).cexp)
  exact hdiff.analyticOnNhd hopen

/-- **Global rational identity on `nonnegOrthant n` from small-ray agreement**:
If `jointLaplace μ (u • a) * eval (u • a) Q = eval (u • a) P` holds on initial ray segments
`0 ≤ u` with `u * ∑ j, a j ≤ θ / 2`, then `jointLaplace μ s * eval s Q = eval s P` holds for
all `s ∈ nonnegOrthant n`. -/
theorem eq_on_nonnegOrthant_of_ray_small {n : ℕ} {μ : Measure (Fin n → ℝ)}
    (hsupp : IsSupportedOnNonnegOrthant μ) {θ : ℝ} (hθ : 0 < θ)
    (hint : Integrable (fun x : Fin n → ℝ ↦ Real.exp (θ * ∑ j, x j)) μ)
    {P Q : MvPolynomial (Fin n) ℝ}
    (hray : ∀ a : Fin n → ℝ, a ∈ nonnegOrthant n → ∀ u : ℝ, 0 ≤ u → u * (∑ j, a j) ≤ θ / 2 →
      MvPolynomial.eval (u • a) Q * jointLaplace μ (u • a) = MvPolynomial.eval (u • a) P) :
    ∀ s : Fin n → ℝ, s ∈ nonnegOrthant n →
      jointLaplace μ s * MvPolynomial.eval s Q = MvPolynomial.eval s P := by
  intro s hs
  let _ := hsupp.isProbabilityMeasure
  let R : ℝ := θ / (2 * (∑ j, s j + 1))
  have hB_pos : 0 < ∑ j, s j + 1 := by
    have hnn : 0 ≤ ∑ j, s j := Finset.sum_nonneg fun j _ ↦ hs j
    linarith
  have hR_pos : 0 < R := div_pos hθ (by positivity)
  let U : Set ℂ := {w : ℂ | -R < w.re}
  let F : ℂ → ℂ := fun w ↦ ∫ x : Fin n → ℝ, Complex.exp (-w * ((s ⬝ᵥ x : ℝ) : ℂ)) ∂μ
  let evalLine : MvPolynomial (Fin n) ℝ → ℂ → ℂ := fun H w ↦
    MvPolynomial.eval (fun j ↦ w * (s j : ℂ)) (H.map (algebraMap ℝ ℂ))
  have hevalLine_diff : ∀ H : MvPolynomial (Fin n) ℝ, Differentiable ℂ (evalLine H) := by
    intro H
    induction H using MvPolynomial.induction_on' with
    | add p q ihp ihq =>
      have hfn : evalLine (p + q) = fun w ↦ evalLine p w + evalLine q w := by
        funext w; simp [evalLine]
      rw [hfn]
      exact ihp.add ihq
    | monomial m r =>
      have hfn : evalLine (MvPolynomial.monomial m r) =
          fun w ↦ (r : ℂ) * m.prod fun j e ↦ (w * (s j : ℂ)) ^ e := by
        funext w
        simp [evalLine, MvPolynomial.eval_map]
      rw [hfn]
      refine (differentiable_const _).mul ?_
      change Differentiable ℂ fun w : ℂ ↦ ∏ j ∈ m.support, (w * (s j : ℂ)) ^ m j
      induction m.support using Finset.induction_on with
      | empty => simp
      | @insert a S ha ih =>
        simp_rw [Finset.prod_insert ha]
        exact ((differentiable_id.mul_const _).pow _).mul ih
  have hF_an : AnalyticOnNhd ℂ F U := analyticOnNhd_complex_laplace_halfPlane hsupp hθ hint s hs
  have hopenU : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  let G : ℂ → ℂ := fun w ↦ F w * evalLine Q w - evalLine P w
  have hG_an : AnalyticOnNhd ℂ G U :=
    (hF_an.mul ((hevalLine_diff Q).differentiableOn.analyticOnNhd hopenU)).sub
      ((hevalLine_diff P).differentiableOn.analyticOnNhd hopenU)
  have hevalLine_real : ∀ (H : MvPolynomial (Fin n) ℝ) (u : ℝ),
      evalLine H (u : ℂ) = ((MvPolynomial.eval (u • s) H : ℝ) : ℂ) := by
    intro H u
    dsimp only [evalLine]
    rw [MvPolynomial.eval_map]
    induction H using MvPolynomial.induction_on' with
    | add p q ihp ihq => simp [ihp, ihq]
    | monomial m r =>
      simp [MvPolynomial.eval₂_monomial, MvPolynomial.eval_monomial, Finsupp.prod]
  have hF_real : ∀ u : ℝ, 0 ≤ u →
      F (u : ℂ) = ((jointLaplace μ (u • s) : ℝ) : ℂ) := by
    intro u hu
    rw [← laplaceStieltjes_map_dotProduct, laplaceStieltjes_map_dotProduct, jointLaplace_def]
    have hint_u := hsupp.integrable_exp_neg_dotProduct (smul_mem_nonnegOrthant hu hs)
    have hfun :
        (fun x : Fin n → ℝ ↦ Complex.exp (-(u : ℂ) * ((s ⬝ᵥ x : ℝ) : ℂ))) =
          fun x : Fin n → ℝ ↦ Complex.ofRealCLM (Real.exp (-((u • s) ⬝ᵥ x))) := by
      funext x
      rw [smul_dotProduct, smul_eq_mul]
      change Complex.exp (-(u : ℂ) * ((s ⬝ᵥ x : ℝ) : ℂ)) = (Real.exp (-(u * (s ⬝ᵥ x))) : ℂ)
      rw [neg_mul, ← Complex.ofReal_mul, ← Complex.ofReal_neg, ← Complex.ofReal_exp]
    dsimp only [F]
    rw [hfun, Complex.ofRealCLM.integral_comp_comm hint_u]
    rfl
  have hG_small : ∀ u : ℝ, 0 ≤ u → u ≤ R → G (u : ℂ) = 0 := by
    intro u hu huR
    have hu_sum : u * (∑ j, s j) ≤ θ / 2 := by
      have hR_mul : R * (∑ j, s j + 1) = θ / 2 := by
        dsimp only [R]
        field_simp [hB_pos.ne']
      have hnn : 0 ≤ ∑ j, s j := Finset.sum_nonneg fun j _ ↦ hs j
      nlinarith
    dsimp only [G]
    rw [hF_real u hu, hevalLine_real Q u, hevalLine_real P u, ← Complex.ofReal_mul,
      ← Complex.ofReal_sub, Complex.ofReal_eq_zero, mul_comm, hray s hs u hu hu_sum, sub_self]
  let c₀ : ℂ := ((R / 2 : ℝ) : ℂ)
  have hc₀_mem : c₀ ∈ U := by
    simp only [U, c₀, Set.mem_ofPred_eq, Complex.ofReal_re]
    linarith
  have hfreq : ∃ᶠ z in 𝓝[≠] c₀, G z = 0 := by
    let seq : ℕ → ℂ := fun m ↦ ((R / 2 + R / (4 * ((m : ℝ) + 1)) : ℝ) : ℂ)
    have htend : Tendsto seq atTop (𝓝[≠] c₀) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, Eventually.of_forall fun m hEq ↦ ?_⟩
      · have h0 : Tendsto (fun m : ℕ ↦ R / 2 + R / (4 * ((m : ℝ) + 1))) atTop (𝓝 (R / 2)) := by
          have hinv : Tendsto (fun m : ℕ ↦ R / (4 * ((m : ℝ) + 1))) atTop (𝓝 0) := by
            have h1 : Tendsto (fun m : ℕ ↦ (4 * ((m : ℝ) + 1))⁻¹) atTop (𝓝 0) :=
              tendsto_inv_atTop_zero.comp (Tendsto.const_mul_atTop (by norm_num)
                (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
            simpa [div_eq_mul_inv] using h1.const_mul R
          simpa using tendsto_const_nhds.add hinv
        exact (Complex.continuous_ofReal.tendsto (R / 2)).comp h0
      · have hre := congrArg Complex.re hEq
        simp only [seq, c₀, Complex.ofReal_re] at hre
        have hpos : 0 < R / (4 * ((m : ℝ) + 1)) := by positivity
        linarith
    refine htend.frequently (Eventually.of_forall fun m ↦ hG_small _ (by positivity) ?_).frequently
    have hpos : R / (4 * ((m : ℝ) + 1)) ≤ R / 4 := by
      refine div_le_div_of_nonneg_left hR_pos.le (by norm_num) ?_
      have hm : (1 : ℝ) ≤ (m : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) m]
      linarith
    linarith
  have hG_U : EqOn G 0 U :=
    hG_an.eqOn_of_preconnected_of_frequently_eq analyticOnNhd_const
      (convex_halfSpace_re_gt (-R)).isPreconnected hc₀_mem hfreq
  have h1_mem : (1 : ℂ) ∈ U := by
    simp only [U, Set.mem_ofPred_eq, Complex.one_re]
    linarith
  have hG1 : G 1 = 0 := hG_U h1_mem
  dsimp only [G] at hG1
  have h1_eq : (1 : ℂ) = ((1 : ℝ) : ℂ) := rfl
  rw [h1_eq, hF_real 1 zero_le_one, hevalLine_real Q 1, hevalLine_real P 1,
    ← Complex.ofReal_mul, ← Complex.ofReal_sub, one_smul] at hG1
  exact sub_eq_zero.mp (Complex.ofReal_eq_zero.mp hG1)

end Papers.arxiv_2605_15395
