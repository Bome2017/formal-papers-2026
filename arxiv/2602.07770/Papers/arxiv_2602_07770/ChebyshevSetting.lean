module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Karl Kunisch, Donato Vásquez-Varas,
   "Structure Preserving Approximation of Semiconcave Functions", arXiv:2602.07770 (v2),
   https://arxiv.org/abs/2602.07770. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_07770.Approximation
public import Papers.arxiv_2602_07770.ExponentialDistance
public import Mathlib.RingTheory.Polynomial.Chebyshev

import Papers.arxiv_2602_07770.BernsteinApprox
import PaperLib.Analysis.OrthogonalPolynomials.ChebyshevBasis
import Mathlib.Analysis.Calculus.ContDiff.Polynomial
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Tensor-Product Chebyshev Universal Setting (`Section 5.2`)

Formalization in Lean with standard Lean axioms of the bivariate tensor-product Chebyshev
parameterized setting `S_m = (Θ_m, ξ_m)` on `Ω = (-1, 1)^2` from Section 5.2 (`subsec:setting`,
lines 1455–1461) of *Structure Preserving Approximation of Semiconcave Functions*
(`arXiv:2602.07770v2`):

1. **Tensor-product Chebyshev setting (`chebyshevTensorSetting`)**:
   `Θ_m = ℝ^{(m+1)×(m+1)}` and
   `ξ_m(θ)(x_1, x_2) = ∑_{i=0}^m ∑_{j=0}^m θ_{i,j} T_i(x_1) T_j(x_2)` on `expDistDomain 2`,
   with smoothness on `ℝ^2` and continuity of `(θ, x) ↦ J_k(ξ_m(θ))(x)` for `k ≤ 2`.
2. **Universal `C²(closure Ω)` density (`isUniversalSettingSeq_chebyshevTensorSetting`)**:
   Constructive proof via bivariate Bernstein polynomial approximation on `[0, 1]^2` rescaled to
   `[-1, 1]^2` and expanded in the bivariate tensor-product Chebyshev basis
   (`Polynomial.Chebyshev.eval_mvPoly_fin_eq_sum_mvChebyshev`).

## Main declarations

* `Papers.«arxiv-2602.07770».chebyshevTensorSetting`
* `Papers.«arxiv-2602.07770».chebyshevTensorSetting_apply`
* `Papers.«arxiv-2602.07770».isUniversalSettingSeq_chebyshevTensorSetting`

## Source correspondence

Corresponds to Section 5.2 (`subsec:setting`, lines 1455–1461) of
`main.tex` (`arXiv:2602.07770v2`).

## Formalization notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2602_07770

open Filter MeasureTheory Metric Set Topology
open scoped ContDiff ENNReal Gradient InnerProductSpace NNReal Polynomial RealInnerProductSpace

/-! ### Tensor-product Chebyshev setting on `(-1, 1)^2` -/

section ChebyshevSettingDef

private lemma contDiff_chebyshevTensorTerm (i j : ℕ) :
    ContDiff ℝ (⊤ : ℕ∞) (fun x : EuclideanSpace ℝ (Fin 2) ↦
      (Polynomial.Chebyshev.T ℝ i).eval (x.ofLp 0) *
        (Polynomial.Chebyshev.T ℝ j).eval (x.ofLp 1)) := by
  let p0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin 2)
  let p1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (1 : Fin 2)
  have hT : ∀ k : ℕ, ContDiff ℝ (⊤ : ℕ∞) (fun t : ℝ ↦ (Polynomial.Chebyshev.T ℝ k).eval t) :=
    fun k ↦ by
      simpa [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map] using
        (Polynomial.Chebyshev.T ℝ k).contDiff_aeval (𝕜 := ℝ) (⊤ : ℕ∞)
  exact ((hT i).comp p0.contDiff).mul ((hT j).comp p1.contDiff)

/-- Bivariate tensor-product Chebyshev parameter setting `S_m = (Θ_m, ξ_m)` on
`expDistDomain 2 = (-1, 1)^2` from Section 5.2 (`main.tex:1459`). -/
def chebyshevTensorSetting (m : ℕ) : ParamSetting 2 (expDistDomain 2) where
  Θ := Fin (m + 1) × Fin (m + 1) → ℝ
  ξ θ x := ∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
    θ (i, j) * (Polynomial.Chebyshev.T ℝ i.1).eval (x.ofLp 0) *
      (Polynomial.Chebyshev.T ℝ j.1).eval (x.ofLp 1)
  contDiffOn_two θ := by
    refine (ContDiff.of_le ?_ (by simp : (2 : WithTop ℕ∞) ≤ (⊤ : ℕ∞))).contDiffOn
    refine ContDiff.sum fun i _ ↦ ContDiff.sum fun j _ ↦ ?_
    simpa [mul_assoc] using contDiff_const.mul (contDiff_chebyshevTensorTerm i.1 j.1)
  continuous_c2 := by
    let Φ : Fin (m + 1) × Fin (m + 1) → EuclideanSpace ℝ (Fin 2) → ℝ := fun ij x ↦
      (Polynomial.Chebyshev.T ℝ ij.1.1).eval (x.ofLp 0) *
        (Polynomial.Chebyshev.T ℝ ij.2.1).eval (x.ofLp 1)
    let ξ : (Fin (m + 1) × Fin (m + 1) → ℝ) → EuclideanSpace ℝ (Fin 2) → ℝ := fun θ x ↦
      ∑ ij : Fin (m + 1) × Fin (m + 1), θ ij * Φ ij x
    let J : (Fin (m + 1) × Fin (m + 1) → ℝ) → EuclideanSpace ℝ (Fin 2) →
        FormalMultilinearSeries ℝ (EuclideanSpace ℝ (Fin 2)) ℝ :=
      fun θ x k ↦ iteratedFDeriv ℝ k (ξ θ) x
    have hξ_eq : (fun θ (x : EuclideanSpace ℝ (Fin 2)) ↦
        ∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
          θ (i, j) * (Polynomial.Chebyshev.T ℝ i.1).eval (x.ofLp 0) *
            (Polynomial.Chebyshev.T ℝ j.1).eval (x.ofLp 1)) = ξ := by
      ext θ x
      simp only [ξ, Φ, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      ring
    have hΦ_cd : ∀ ij, ContDiff ℝ (⊤ : ℕ∞) (Φ ij) :=
      fun ij ↦ contDiff_chebyshevTensorTerm ij.1.1 ij.2.1
    have hξ_cd : ∀ θ, ContDiff ℝ (⊤ : ℕ∞) (ξ θ) := fun θ ↦
      ContDiff.sum fun ij _ ↦ contDiff_const.mul (hΦ_cd ij)
    refine ⟨J, fun θ ↦ ?_, fun θ₀ k hk2 K _ hK ↦ ?_⟩
    · have hp := (((hξ_cd θ).of_le (by simp : (2 : WithTop ℕ∞) ≤ (⊤ : ℕ∞))).contDiffOn
          (s := Set.univ)).ftaylorSeriesWithin uniqueDiffOn_univ
      have heq : ftaylorSeriesWithin ℝ (ξ θ) Set.univ = J θ := by
        funext x r; rw [ftaylorSeriesWithin_univ]; rfl
      have hθ_eq : (fun x : EuclideanSpace ℝ (Fin 2) ↦
          ∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
            θ (i, j) * (Polynomial.Chebyshev.T ℝ i.1).eval (x.ofLp 0) *
              (Polynomial.Chebyshev.T ℝ j.1).eval (x.ofLp 1)) = ξ θ :=
        congrFun hξ_eq θ
      rw [hθ_eq, ← heq]
      exact hp.mono (Set.subset_univ _)
    · have hΦ_k : ∀ ij, ContDiff ℝ (k : WithTop ℕ∞) (Φ ij) := fun ij ↦
        (hΦ_cd ij).of_le
          (le_trans (by exact_mod_cast hk2) (by simp : (2 : WithTop ℕ∞) ≤ (⊤ : ℕ∞)))
      have hJ_lin : ∀ θ x, J θ x k =
          ∑ ij : Fin (m + 1) × Fin (m + 1), θ ij • iteratedFDeriv ℝ k (Φ ij) x := by
        intro θ x
        have hsum_fn : ξ θ = fun y ↦ ∑ ij : Fin (m + 1) × Fin (m + 1), θ ij • Φ ij y := by
          ext y; simp [ξ, smul_eq_mul]
        dsimp only [J]
        rw [hsum_fn, iteratedFDeriv_sum (fun ij _ ↦ (hΦ_k ij).const_smul (θ ij)),
          Finset.sum_apply]
        refine Finset.sum_congr rfl fun ij _ ↦ ?_
        exact iteratedFDeriv_const_smul_apply (f := Φ ij) (a := θ ij) (hΦ_k ij).contDiffAt
      have hbound : ∀ ij, ∃ M : ℝ, 0 ≤ M ∧ ∀ x ∈ K, ‖iteratedFDeriv ℝ k (Φ ij) x‖ ≤ M := by
        intro ij
        have hcont : Continuous (fun x ↦ ‖iteratedFDeriv ℝ k (Φ ij) x‖) :=
          ((hΦ_k ij).continuous_iteratedFDeriv le_rfl).norm
        by_cases hKne : K.Nonempty
        · obtain ⟨x₀, hx₀, hmax⟩ := hK.exists_isMaxOn hKne hcont.continuousOn
          exact ⟨‖iteratedFDeriv ℝ k (Φ ij) x₀‖, norm_nonneg _, fun x hx ↦ hmax hx⟩
        · rw [Set.not_nonempty_iff_eq_empty] at hKne
          exact ⟨0, le_rfl, fun x hx ↦ by simp [hKne] at hx⟩
      choose M hM_nn hM using hbound
      set C_tot : ℝ := ∑ ij : Fin (m + 1) × Fin (m + 1), M ij
      have hC_nn : 0 ≤ C_tot := Finset.sum_nonneg fun ij _ ↦ hM_nn ij
      rw [Metric.tendstoUniformlyOn_iff]
      intro ε hε
      have hδ_pos : 0 < ε / (C_tot + 1) := by positivity
      filter_upwards [Metric.ball_mem_nhds θ₀ hδ_pos] with θ hθ x hx
      rw [dist_eq_norm, norm_sub_rev, hJ_lin θ x, hJ_lin θ₀ x, ← Finset.sum_sub_distrib]
      have hnorm_le : ‖∑ ij : Fin (m + 1) × Fin (m + 1),
          (θ ij • iteratedFDeriv ℝ k (Φ ij) x - θ₀ ij • iteratedFDeriv ℝ k (Φ ij) x)‖ ≤
          C_tot * dist θ θ₀ := by
        calc ‖∑ ij : Fin (m + 1) × Fin (m + 1),
                (θ ij • iteratedFDeriv ℝ k (Φ ij) x - θ₀ ij • iteratedFDeriv ℝ k (Φ ij) x)‖
            ≤ ∑ ij : Fin (m + 1) × Fin (m + 1),
                ‖(θ ij - θ₀ ij) • iteratedFDeriv ℝ k (Φ ij) x‖ := by
              refine (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun ij _ ↦ ?_)
              rw [← sub_smul]
          _ ≤ ∑ ij : Fin (m + 1) × Fin (m + 1), dist θ θ₀ * M ij := by
              refine Finset.sum_le_sum fun ij _ ↦ ?_
              rw [norm_smul, Real.norm_eq_abs]
              have hcoord : |θ ij - θ₀ ij| ≤ dist θ θ₀ := by
                simpa [Real.dist_eq] using dist_le_pi_dist θ θ₀ ij
              exact mul_le_mul hcoord (hM ij x hx) (norm_nonneg _) dist_nonneg
          _ = C_tot * dist θ θ₀ := by rw [← Finset.mul_sum, mul_comm]
      have hdist_lt : dist θ θ₀ < ε / (C_tot + 1) := mem_ball.1 hθ
      calc ‖∑ ij, (θ ij • iteratedFDeriv ℝ k (Φ ij) x - θ₀ ij • iteratedFDeriv ℝ k (Φ ij) x)‖
          ≤ C_tot * dist θ θ₀ := hnorm_le
        _ ≤ C_tot * (ε / (C_tot + 1)) := mul_le_mul_of_nonneg_left hdist_lt.le hC_nn
        _ = (C_tot / (C_tot + 1)) * ε := by ring
        _ < 1 * ε := mul_lt_mul_of_pos_right ((div_lt_one (by linarith)).2 (by linarith)) hε
        _ = ε := one_mul ε

theorem chebyshevTensorSetting_apply (m : ℕ) (θ : Fin (m + 1) × Fin (m + 1) → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    (chebyshevTensorSetting m).ξ θ x =
      ∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
        θ (i, j) * (Polynomial.Chebyshev.T ℝ i.1).eval (x.ofLp 0) *
          (Polynomial.Chebyshev.T ℝ j.1).eval (x.ofLp 1) :=
  rfl

end ChebyshevSettingDef

private def bernsteinMvPoly (N : ℕ) (c : ℕ → ℕ → ℝ) : MvPolynomial (Fin 2) ℝ :=
  ∑ i ∈ Finset.range (N + 1), ∑ j ∈ Finset.range (N + 1),
    MvPolynomial.C (c i j * (N.choose i : ℝ) * (N.choose j : ℝ)) *
      (((MvPolynomial.X 0 + 1) * MvPolynomial.C (1 / 2 : ℝ)) ^ i *
        ((1 - MvPolynomial.X 0) * MvPolynomial.C (1 / 2 : ℝ)) ^ (N - i)) *
      (((MvPolynomial.X 1 + 1) * MvPolynomial.C (1 / 2 : ℝ)) ^ j *
        ((1 - MvPolynomial.X 1) * MvPolynomial.C (1 / 2 : ℝ)) ^ (N - j))

private lemma bernsteinMvPoly_mem_restrictTotalDegree (N : ℕ) (c : ℕ → ℕ → ℝ) :
    bernsteinMvPoly N c ∈ MvPolynomial.restrictTotalDegree (Fin 2) ℝ (2 * N) := by
  rw [MvPolynomial.mem_restrictTotalDegree]
  refine MvPolynomial.totalDegree_finsetSum_le fun i hi ↦ ?_
  refine MvPolynomial.totalDegree_finsetSum_le fun j hj ↦ ?_
  have hi_le : i ≤ N := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
  have hj_le : j ≤ N := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
  have hlin_add : ∀ k : Fin 2, ((MvPolynomial.X k + 1 : MvPolynomial (Fin 2) ℝ) *
      MvPolynomial.C (1 / 2 : ℝ)).totalDegree ≤ 1 := fun k ↦ by
    refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    rw [MvPolynomial.totalDegree_C, add_zero]
    exact (MvPolynomial.totalDegree_add _ _).trans
      (max_le (MvPolynomial.totalDegree_X k).le (by simp))
  have hlin_sub : ∀ k : Fin 2, ((1 - MvPolynomial.X k : MvPolynomial (Fin 2) ℝ) *
      MvPolynomial.C (1 / 2 : ℝ)).totalDegree ≤ 1 := fun k ↦ by
    refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    rw [MvPolynomial.totalDegree_C, add_zero, sub_eq_add_neg,
      show -(MvPolynomial.X k : MvPolynomial (Fin 2) ℝ) = MvPolynomial.C (-1) * MvPolynomial.X k by
        simp]
    exact (MvPolynomial.totalDegree_add _ _).trans (max_le (by simp)
      ((MvPolynomial.totalDegree_mul _ _).trans
        (by rw [MvPolynomial.totalDegree_C, MvPolynomial.totalDegree_X])))
  have hlin0a := hlin_add 0
  have hlin0b := hlin_sub 0
  have hlin1a := hlin_add 1
  have hlin1b := hlin_sub 1
  have h0a : (((MvPolynomial.X 0 + 1 : MvPolynomial (Fin 2) ℝ) *
      MvPolynomial.C (1 / 2 : ℝ)) ^ i).totalDegree ≤ i :=
    (MvPolynomial.totalDegree_pow _ i).trans (by nlinarith)
  have h0b : (((1 - MvPolynomial.X 0 : MvPolynomial (Fin 2) ℝ) *
      MvPolynomial.C (1 / 2 : ℝ)) ^ (N - i)).totalDegree ≤ N - i :=
    (MvPolynomial.totalDegree_pow _ (N - i)).trans (by nlinarith)
  have h1a : (((MvPolynomial.X 1 + 1 : MvPolynomial (Fin 2) ℝ) *
      MvPolynomial.C (1 / 2 : ℝ)) ^ j).totalDegree ≤ j :=
    (MvPolynomial.totalDegree_pow _ j).trans (by nlinarith)
  have h1b : (((1 - MvPolynomial.X 1 : MvPolynomial (Fin 2) ℝ) *
      MvPolynomial.C (1 / 2 : ℝ)) ^ (N - j)).totalDegree ≤ N - j :=
    (MvPolynomial.totalDegree_pow _ (N - j)).trans (by nlinarith)
  have hC0 : (MvPolynomial.C (c i j * (N.choose i : ℝ) *
      (N.choose j : ℝ)) : MvPolynomial (Fin 2) ℝ).totalDegree = 0 :=
    MvPolynomial.totalDegree_C _
  have hd1 := (MvPolynomial.totalDegree_mul _ _).trans (add_le_add
    ((MvPolynomial.totalDegree_mul _ _).trans (add_le_add hC0.le
      ((MvPolynomial.totalDegree_mul _ _).trans (add_le_add h0a h0b))))
    ((MvPolynomial.totalDegree_mul _ _).trans (add_le_add h1a h1b)))
  omega

private lemma eval_bernsteinMvPoly (N : ℕ) (c : ℕ → ℕ → ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    MvPolynomial.eval ![x.ofLp 0, x.ofLp 1] (bernsteinMvPoly N c) =
      ∑ i ∈ Finset.range (N + 1), ∑ j ∈ Finset.range (N + 1),
        c i j * bernsteinBasis N i ((x.ofLp 0 + 1) / 2) *
          bernsteinBasis N j ((x.ofLp 1 + 1) / 2) := by
  simp only [bernsteinMvPoly, map_sum, map_mul, map_pow, map_add, map_sub, map_one,
    MvPolynomial.eval_C, MvPolynomial.eval_X, Matrix.cons_val_zero, Matrix.cons_val_one]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  simp_rw [bernsteinBasis_def]
  have hx0 : 1 - (x.ofLp 0 + 1) / 2 = (1 - x.ofLp 0) * (1 / 2) := by ring
  have hx1 : 1 - (x.ofLp 1 + 1) / 2 = (1 - x.ofLp 1) * (1 / 2) := by ring
  have hxa0 : (x.ofLp 0 + 1) / 2 = (x.ofLp 0 + 1) * (1 / 2) := by ring
  have hxa1 : (x.ofLp 1 + 1) / 2 = (x.ofLp 1 + 1) * (1 / 2) := by ring
  rw [hx0, hx1, hxa0, hxa1]
  ring

private lemma exists_chebyshevTensor_eq_bernstein (N : ℕ) (c : ℕ → ℕ → ℝ) {m : ℕ}
    (hm : 2 * N ≤ m) :
    ∃ θ : (chebyshevTensorSetting m).Θ,
      ∀ x : EuclideanSpace ℝ (Fin 2),
        (chebyshevTensorSetting m).ξ θ x =
          ∑ i ∈ Finset.range (N + 1), ∑ j ∈ Finset.range (N + 1),
            c i j * bernsteinBasis N i ((x.ofLp 0 + 1) / 2) *
              bernsteinBasis N j ((x.ofLp 1 + 1) / 2) := by
  let P := bernsteinMvPoly N c
  have hP := bernsteinMvPoly_mem_restrictTotalDegree N c
  let θ : (chebyshevTensorSetting m).Θ := fun ij ↦
    if h : ij.1.1 + ij.2.1 ≤ 2 * N then
      Polynomial.Chebyshev.mvChebyshevReprCoeff (2 * N) P hP ![ij.1.1, ij.2.1]
    else 0
  refine ⟨θ, fun x ↦ ?_⟩
  rw [← eval_bernsteinMvPoly N c x,
    Polynomial.Chebyshev.eval_mvPoly_fin_eq_sum_mvChebyshev hP ![x.ofLp 0, x.ofLp 1],
    chebyshevTensorSetting_apply]
  have hprod : ∀ α : Fin 2 → ℕ,
      (∏ k : Fin 2, (Polynomial.Chebyshev.T ℝ (α k)).eval
        ((![x.ofLp 0, x.ofLp 1] : Fin 2 → ℝ) k)) =
        (Polynomial.Chebyshev.T ℝ (α 0)).eval (x.ofLp 0) *
          (Polynomial.Chebyshev.T ℝ (α 1)).eval (x.ofLp 1) := fun α ↦ by
    rw [Fin.prod_univ_two]; simp
  simp_rw [hprod]
  have hlhs : (∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
      θ (i, j) * (Polynomial.Chebyshev.T ℝ i.1).eval (x.ofLp 0) *
        (Polynomial.Chebyshev.T ℝ j.1).eval (x.ofLp 1)) =
      ∑ ij : Fin (m + 1) × Fin (m + 1),
        θ ij * (Polynomial.Chebyshev.T ℝ ij.1.1).eval (x.ofLp 0) *
          (Polynomial.Chebyshev.T ℝ ij.2.1).eval (x.ofLp 1) :=
    (Fintype.sum_prod_type (fun ij : Fin (m + 1) × Fin (m + 1) ↦
      θ ij * (Polynomial.Chebyshev.T ℝ ij.1.1).eval (x.ofLp 0) *
        (Polynomial.Chebyshev.T ℝ ij.2.1).eval (x.ofLp 1))).symm
  rw [hlhs]
  let S : Finset (Fin (m + 1) × Fin (m + 1)) :=
    Finset.univ.filter (fun ij ↦ ij.1.1 + ij.2.1 ≤ 2 * N)
  have hsub : (∑ ij : Fin (m + 1) × Fin (m + 1),
      θ ij * (Polynomial.Chebyshev.T ℝ ij.1.1).eval (x.ofLp 0) *
        (Polynomial.Chebyshev.T ℝ ij.2.1).eval (x.ofLp 1)) =
      ∑ ij ∈ S,
        θ ij * (Polynomial.Chebyshev.T ℝ ij.1.1).eval (x.ofLp 0) *
          (Polynomial.Chebyshev.T ℝ ij.2.1).eval (x.ofLp 1) := by
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) fun ij _ hijS ↦ ?_
    have hnot : ¬ (ij.1.1 + ij.2.1 ≤ 2 * N) := fun hle ↦
      hijS (Finset.mem_filter.2 ⟨Finset.mem_univ _, hle⟩)
    simp [θ, hnot]
  rw [hsub]
  symm
  refine Finset.sum_bij (fun α hα ↦
      have hsum : α 0 + α 1 ≤ 2 * N := by
        simpa [Polynomial.Chebyshev.mem_boundedDegreeMultiIndices_iff, Fin.sum_univ_two] using hα
      (⟨α 0, by omega⟩, ⟨α 1, by omega⟩)) ?_ ?_ ?_ ?_
  · intro α hα
    have hsum : α 0 + α 1 ≤ 2 * N := by
      simpa [Polynomial.Chebyshev.mem_boundedDegreeMultiIndices_iff, Fin.sum_univ_two] using hα
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hsum⟩
  · intro α _ β _ h
    ext k; fin_cases k
    · exact congrArg (fun p ↦ p.1.1) h
    · exact congrArg (fun p ↦ p.2.1) h
  · intro ij hij
    have hsum : ij.1.1 + ij.2.1 ≤ 2 * N := (Finset.mem_filter.1 hij).2
    refine ⟨![ij.1.1, ij.2.1], ?_, by ext <;> simp⟩
    rw [Polynomial.Chebyshev.mem_boundedDegreeMultiIndices_iff, Fin.sum_univ_two]
    exact hsum
  · intro α hα
    have hsum : α 0 + α 1 ≤ 2 * N := by
      simpa [Polynomial.Chebyshev.mem_boundedDegreeMultiIndices_iff, Fin.sum_univ_two] using hα
    have hvec : ![α 0, α 1] = α := by ext k; fin_cases k <;> rfl
    dsimp only [θ, P]
    rw [dite_eq_left hsum, hvec, mul_assoc]

private lemma opNorm_clm_fin_two_le (L : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) :
    ‖L‖ ≤ |L (EuclideanSpace.single 0 1)| + |L (EuclideanSpace.single 1 1)| := by
  let e0 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  let e1 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
  refine ContinuousLinearMap.opNorm_le_bound L (by positivity) fun w ↦ ?_
  have hw : w = w.ofLp 0 • e0 + w.ofLp 1 • e1 := by
    ext i; fin_cases i <;> simp [e0, e1]
  have hLw : L w = w.ofLp 0 * L e0 + w.ofLp 1 * L e1 := by
    conv_lhs => rw [hw]
    simp [map_add, map_smul, smul_eq_mul]
  have hw0 : |w.ofLp 0| ≤ ‖w‖ := by simpa using PiLp.norm_apply_le w (0 : Fin 2)
  have hw1 : |w.ofLp 1| ≤ ‖w‖ := by simpa using PiLp.norm_apply_le w (1 : Fin 2)
  rw [Real.norm_eq_abs, hLw]
  calc |w.ofLp 0 * L e0 + w.ofLp 1 * L e1|
      ≤ |w.ofLp 0 * L e0| + |w.ofLp 1 * L e1| := abs_add_le _ _
    _ = |w.ofLp 0| * |L e0| + |w.ofLp 1| * |L e1| := by rw [abs_mul, abs_mul]
    _ ≤ ‖w‖ * |L e0| + ‖w‖ * |L e1| := by gcongr
    _ = (|L e0| + |L e1|) * ‖w‖ := by ring

private lemma opNorm_cmmap2_fin_two_le
    (M : ContinuousMultilinearMap ℝ (fun _ : Fin 2 ↦ EuclideanSpace ℝ (Fin 2)) ℝ) :
    ‖M‖ ≤ |M ![EuclideanSpace.single 0 1, EuclideanSpace.single 0 1]| +
      |M ![EuclideanSpace.single 0 1, EuclideanSpace.single 1 1]| +
      |M ![EuclideanSpace.single 1 1, EuclideanSpace.single 0 1]| +
      |M ![EuclideanSpace.single 1 1, EuclideanSpace.single 1 1]| := by
  let e0 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  let e1 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
  refine ContinuousMultilinearMap.opNorm_le_bound (f := M) (by positivity) fun v ↦ ?_
  have hv_de : ∀ k : Fin 2, v k = (v k).ofLp 0 • e0 + (v k).ofLp 1 • e1 := fun k ↦ by
    ext i; fin_cases i <;> simp [e0, e1]
  have hv_eq : v = ![(v 0).ofLp 0 • e0 + (v 0).ofLp 1 • e1,
      (v 1).ofLp 0 • e0 + (v 1).ofLp 1 • e1] := by
    funext k; fin_cases k
    · exact hv_de 0
    · exact hv_de 1
  have hM_exp : M v =
      (v 0).ofLp 0 * (v 1).ofLp 0 * M ![e0, e0] +
      (v 0).ofLp 0 * (v 1).ofLp 1 * M ![e0, e1] +
      (v 0).ofLp 1 * (v 1).ofLp 0 * M ![e1, e0] +
      (v 0).ofLp 1 * (v 1).ofLp 1 * M ![e1, e1] := by
    let v1 := (v 1).ofLp 0 • e0 + (v 1).ofLp 1 • e1
    have hupd0 : ∀ a b : EuclideanSpace ℝ (Fin 2),
        Function.update ![e0, b] (0 : Fin 2) a = ![a, b] := fun a b ↦ by
      ext i; fin_cases i <;> rfl
    have hupd1 : ∀ a b : EuclideanSpace ℝ (Fin 2),
        Function.update ![a, e0] (1 : Fin 2) b = ![a, b] := fun a b ↦ by
      ext i; fin_cases i <;> rfl
    have h0 : M ![((v 0).ofLp 0 • e0 + (v 0).ofLp 1 • e1), v1] =
        (v 0).ofLp 0 * M ![e0, v1] + (v 0).ofLp 1 * M ![e1, v1] := by
      have ha := M.map_update_add ![e0, v1] (0 : Fin 2) ((v 0).ofLp 0 • e0) ((v 0).ofLp 1 • e1)
      have hs0 := M.map_update_smul ![e0, v1] (0 : Fin 2) ((v 0).ofLp 0) e0
      have hs1 := M.map_update_smul ![e0, v1] (0 : Fin 2) ((v 0).ofLp 1) e1
      rw [hupd0, hupd0, hupd0] at ha
      rw [hupd0, hupd0, smul_eq_mul] at hs0
      rw [hupd0, hupd0, smul_eq_mul] at hs1
      rw [ha, hs0, hs1]
    have h1a : M ![e0, ((v 1).ofLp 0 • e0 + (v 1).ofLp 1 • e1)] =
        (v 1).ofLp 0 * M ![e0, e0] + (v 1).ofLp 1 * M ![e0, e1] := by
      have ha := M.map_update_add ![e0, e0] (1 : Fin 2) ((v 1).ofLp 0 • e0) ((v 1).ofLp 1 • e1)
      have hs0 := M.map_update_smul ![e0, e0] (1 : Fin 2) ((v 1).ofLp 0) e0
      have hs1 := M.map_update_smul ![e0, e0] (1 : Fin 2) ((v 1).ofLp 1) e1
      rw [hupd1, hupd1, hupd1] at ha
      rw [hupd1, hupd1, smul_eq_mul] at hs0
      rw [hupd1, hupd1, smul_eq_mul] at hs1
      rw [ha, hs0, hs1]
    have h1b : M ![e1, ((v 1).ofLp 0 • e0 + (v 1).ofLp 1 • e1)] =
        (v 1).ofLp 0 * M ![e1, e0] + (v 1).ofLp 1 * M ![e1, e1] := by
      have ha := M.map_update_add ![e1, e0] (1 : Fin 2) ((v 1).ofLp 0 • e0) ((v 1).ofLp 1 • e1)
      have hs0 := M.map_update_smul ![e1, e0] (1 : Fin 2) ((v 1).ofLp 0) e0
      have hs1 := M.map_update_smul ![e1, e0] (1 : Fin 2) ((v 1).ofLp 1) e1
      rw [hupd1, hupd1, hupd1] at ha
      rw [hupd1, hupd1, smul_eq_mul] at hs0
      rw [hupd1, hupd1, smul_eq_mul] at hs1
      rw [ha, hs0, hs1]
    conv_lhs => rw [hv_eq]
    rw [h0]; dsimp only [v1]; rw [h1a, h1b]; ring
  have h00 : |(v 0).ofLp 0| ≤ ‖v 0‖ := by simpa using PiLp.norm_apply_le (v 0) (0 : Fin 2)
  have h01 : |(v 0).ofLp 1| ≤ ‖v 0‖ := by simpa using PiLp.norm_apply_le (v 0) (1 : Fin 2)
  have h10 : |(v 1).ofLp 0| ≤ ‖v 1‖ := by simpa using PiLp.norm_apply_le (v 1) (0 : Fin 2)
  have h11 : |(v 1).ofLp 1| ≤ ‖v 1‖ := by simpa using PiLp.norm_apply_le (v 1) (1 : Fin 2)
  rw [Real.norm_eq_abs, hM_exp, Fin.prod_univ_two]
  calc |(v 0).ofLp 0 * (v 1).ofLp 0 * M ![e0, e0] +
          (v 0).ofLp 0 * (v 1).ofLp 1 * M ![e0, e1] +
          (v 0).ofLp 1 * (v 1).ofLp 0 * M ![e1, e0] +
          (v 0).ofLp 1 * (v 1).ofLp 1 * M ![e1, e1]|
      ≤ |(v 0).ofLp 0| * |(v 1).ofLp 0| * |M ![e0, e0]| +
          |(v 0).ofLp 0| * |(v 1).ofLp 1| * |M ![e0, e1]| +
          |(v 0).ofLp 1| * |(v 1).ofLp 0| * |M ![e1, e0]| +
          |(v 0).ofLp 1| * |(v 1).ofLp 1| * |M ![e1, e1]| := by
        have t1 := abs_add_le
          ((v 0).ofLp 0 * (v 1).ofLp 0 * M ![e0, e0] + (v 0).ofLp 0 * (v 1).ofLp 1 * M ![e0, e1] +
            (v 0).ofLp 1 * (v 1).ofLp 0 * M ![e1, e0])
          ((v 0).ofLp 1 * (v 1).ofLp 1 * M ![e1, e1])
        have t2 := abs_add_le
          ((v 0).ofLp 0 * (v 1).ofLp 0 * M ![e0, e0] + (v 0).ofLp 0 * (v 1).ofLp 1 * M ![e0, e1])
          ((v 0).ofLp 1 * (v 1).ofLp 0 * M ![e1, e0])
        have t3 := abs_add_le
          ((v 0).ofLp 0 * (v 1).ofLp 0 * M ![e0, e0])
          ((v 0).ofLp 0 * (v 1).ofLp 1 * M ![e0, e1])
        simp only [abs_mul] at t1 t2 t3
        linarith
    _ ≤ ‖v 0‖ * ‖v 1‖ * |M ![e0, e0]| + ‖v 0‖ * ‖v 1‖ * |M ![e0, e1]| +
          ‖v 0‖ * ‖v 1‖ * |M ![e1, e0]| + ‖v 0‖ * ‖v 1‖ * |M ![e1, e1]| := by
        gcongr
    _ = (|M ![e0, e0]| + |M ![e0, e1]| + |M ![e1, e0]| + |M ![e1, e1]|) * (‖v 0‖ * ‖v 1‖) := by
        ring

private def chebMapSigma (x : EuclideanSpace ℝ (Fin 2)) : ℝ × ℝ :=
  ((x.ofLp 0 + 1) / 2, (x.ofLp 1 + 1) / 2)

private def bp0 (f : ℝ → ℝ → ℝ) (N : ℕ) (u v : ℝ) : ℝ :=
  ∑ i ∈ Finset.range (N + 1), ∑ j ∈ Finset.range (N + 1),
    f ((i : ℝ) / N) ((j : ℝ) / N) * bernsteinBasis N i u * bernsteinBasis N j v

private def bpU (f : ℝ → ℝ → ℝ) (N : ℕ) (u v : ℝ) : ℝ :=
  (N : ℝ) * ∑ i ∈ Finset.range N, ∑ j ∈ Finset.range (N + 1),
    (f (((i + 1 : ℕ) : ℝ) / N) ((j : ℝ) / N) - f ((i : ℝ) / N) ((j : ℝ) / N)) *
      bernsteinBasis (N - 1) i u * bernsteinBasis N j v

private def bpV (f : ℝ → ℝ → ℝ) (N : ℕ) (u v : ℝ) : ℝ :=
  (N : ℝ) * ∑ i ∈ Finset.range (N + 1), ∑ j ∈ Finset.range N,
    (f ((i : ℝ) / N) (((j + 1 : ℕ) : ℝ) / N) - f ((i : ℝ) / N) ((j : ℝ) / N)) *
      bernsteinBasis N i u * bernsteinBasis (N - 1) j v

private def bpUU (f : ℝ → ℝ → ℝ) (N : ℕ) (u v : ℝ) : ℝ :=
  (N : ℝ) * (((N - 1 : ℕ) : ℝ)) * ∑ i ∈ Finset.range (N - 1), ∑ j ∈ Finset.range (N + 1),
    (f (((i + 2 : ℕ) : ℝ) / N) ((j : ℝ) / N) - 2 * f (((i + 1 : ℕ) : ℝ) / N) ((j : ℝ) / N) +
      f ((i : ℝ) / N) ((j : ℝ) / N)) *
      bernsteinBasis (N - 2) i u * bernsteinBasis N j v

private def bpVV (f : ℝ → ℝ → ℝ) (N : ℕ) (u v : ℝ) : ℝ :=
  (N : ℝ) * (((N - 1 : ℕ) : ℝ)) * ∑ i ∈ Finset.range (N + 1), ∑ j ∈ Finset.range (N - 1),
    (f ((i : ℝ) / N) (((j + 2 : ℕ) : ℝ) / N) - 2 * f ((i : ℝ) / N) (((j + 1 : ℕ) : ℝ) / N) +
      f ((i : ℝ) / N) ((j : ℝ) / N)) *
      bernsteinBasis N i u * bernsteinBasis (N - 2) j v

private def bpUV (f : ℝ → ℝ → ℝ) (N : ℕ) (u v : ℝ) : ℝ :=
  (N : ℝ) * ((N : ℝ) * ∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N,
    (f (((i + 1 : ℕ) : ℝ) / N) (((j + 1 : ℕ) : ℝ) / N) -
      f (((i + 1 : ℕ) : ℝ) / N) ((j : ℝ) / N) -
      f ((i : ℝ) / N) (((j + 1 : ℕ) : ℝ) / N) +
      f ((i : ℝ) / N) ((j : ℝ) / N)) *
      bernsteinBasis (N - 1) i u * bernsteinBasis (N - 1) j v)

private lemma hasDerivAt_bp0_u (f : ℝ → ℝ → ℝ) {N : ℕ} (hN : 1 ≤ N) (u v : ℝ) :
    HasDerivAt (fun s ↦ bp0 f N s v) (bpU f N u v) u := by
  have heq : (fun s ↦ bp0 f N s v) = fun s ↦
      ∑ j ∈ Finset.range (N + 1),
        ∑ i ∈ Finset.range (N + 1),
          (f ((i : ℝ) / N) ((j : ℝ) / N) * bernsteinBasis N j v) * bernsteinBasis N i s := by
    ext s; dsimp [bp0]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring
  rw [heq]
  have hd : HasDerivAt (fun s ↦ ∑ j ∈ Finset.range (N + 1),
      ∑ i ∈ Finset.range (N + 1),
        (f ((i : ℝ) / N) ((j : ℝ) / N) * bernsteinBasis N j v) * bernsteinBasis N i s)
      (∑ j ∈ Finset.range (N + 1),
        ((N : ℝ) * ∑ i ∈ Finset.range N,
          ((f (((i + 1 : ℕ) : ℝ) / N) ((j : ℝ) / N) * bernsteinBasis N j v) -
            (f ((i : ℝ) / N) ((j : ℝ) / N) * bernsteinBasis N j v)) *
            bernsteinBasis (N - 1) i u)) u :=
    HasDerivAt.fun_sum fun j (_ : j ∈ Finset.range (N + 1)) ↦
      hasDerivAt_bernsteinPoly hN (fun i ↦ f ((i : ℝ) / N) ((j : ℝ) / N) * bernsteinBasis N j v) u
  refine hd.congr_deriv ?_
  dsimp [bpU]
  rw [Finset.sum_comm, ← Finset.mul_sum]
  refine congrArg _ (Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring)

private lemma hasDerivAt_bp0_v (f : ℝ → ℝ → ℝ) {N : ℕ} (hN : 1 ≤ N) (u v : ℝ) :
    HasDerivAt (fun t ↦ bp0 f N u t) (bpV f N u v) v := by
  have heq : (fun t ↦ bp0 f N u t) = fun t ↦
      ∑ i ∈ Finset.range (N + 1),
        ∑ j ∈ Finset.range (N + 1),
          (f ((i : ℝ) / N) ((j : ℝ) / N) * bernsteinBasis N i u) * bernsteinBasis N j t := by
    ext t; dsimp [bp0]
  rw [heq]
  have hd : HasDerivAt (fun t ↦ ∑ i ∈ Finset.range (N + 1),
      ∑ j ∈ Finset.range (N + 1),
        (f ((i : ℝ) / N) ((j : ℝ) / N) * bernsteinBasis N i u) * bernsteinBasis N j t)
      (∑ i ∈ Finset.range (N + 1),
        ((N : ℝ) * ∑ j ∈ Finset.range N,
          ((f ((i : ℝ) / N) (((j + 1 : ℕ) : ℝ) / N) * bernsteinBasis N i u) -
            (f ((i : ℝ) / N) ((j : ℝ) / N) * bernsteinBasis N i u)) *
            bernsteinBasis (N - 1) j v)) v :=
    HasDerivAt.fun_sum fun i (_ : i ∈ Finset.range (N + 1)) ↦
      hasDerivAt_bernsteinPoly hN (fun j ↦ f ((i : ℝ) / N) ((j : ℝ) / N) * bernsteinBasis N i u) v
  refine hd.congr_deriv ?_
  dsimp [bpV]
  rw [← Finset.mul_sum]
  refine congrArg _ (Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring)

private lemma hasDerivAt_bpU_u (f : ℝ → ℝ → ℝ) {N : ℕ} (hN : 2 ≤ N) (u v : ℝ) :
    HasDerivAt (fun s ↦ bpU f N s v) (bpUU f N u v) u := by
  have hN1 : 1 ≤ N - 1 := by omega
  have hsub_eq : N - 1 + 1 = N := by omega
  have hsub2_eq : N - 1 - 1 = N - 2 := by omega
  have heq : (fun s ↦ bpU f N s v) = fun s ↦
      (N : ℝ) * ∑ j ∈ Finset.range (N + 1),
        ∑ i ∈ Finset.range (N - 1 + 1),
          ((f (((i + 1 : ℕ) : ℝ) / N) ((j : ℝ) / N) - f ((i : ℝ) / N) ((j : ℝ) / N)) *
            bernsteinBasis N j v) * bernsteinBasis (N - 1) i s := by
    ext s; dsimp [bpU]; rw [hsub_eq, Finset.sum_comm]; congr 1
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring
  rw [heq]
  have hd : HasDerivAt (fun s ↦ (N : ℝ) * ∑ j ∈ Finset.range (N + 1),
      ∑ i ∈ Finset.range (N - 1 + 1),
        ((f (((i + 1 : ℕ) : ℝ) / N) ((j : ℝ) / N) - f ((i : ℝ) / N) ((j : ℝ) / N)) *
          bernsteinBasis N j v) * bernsteinBasis (N - 1) i s)
      ((N : ℝ) * ∑ j ∈ Finset.range (N + 1),
        (((N - 1 : ℕ) : ℝ) * ∑ i ∈ Finset.range (N - 1),
          (((f (((i + 1 + 1 : ℕ) : ℝ) / N) ((j : ℝ) / N) -
              f (((i + 1 : ℕ) : ℝ) / N) ((j : ℝ) / N)) * bernsteinBasis N j v) -
            ((f (((i + 1 : ℕ) : ℝ) / N) ((j : ℝ) / N) -
              f ((i : ℝ) / N) ((j : ℝ) / N)) * bernsteinBasis N j v)) *
            bernsteinBasis (N - 1 - 1) i u)) u :=
    (HasDerivAt.fun_sum fun j (_ : j ∈ Finset.range (N + 1)) ↦
      hasDerivAt_bernsteinPoly hN1
        (fun i ↦ (f (((i + 1 : ℕ) : ℝ) / N) ((j : ℝ) / N) - f ((i : ℝ) / N) ((j : ℝ) / N)) *
          bernsteinBasis N j v) u).const_mul (N : ℝ)
  refine hd.congr_deriv ?_
  dsimp [bpUU]
  rw [hsub2_eq, Finset.sum_comm, ← Finset.mul_sum, ← mul_assoc]
  refine congrArg _ (Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
    have hadd : j + 1 + 1 = j + 2 := by omega
    rw [hadd]; ring)

private lemma hasDerivAt_bpV_v (f : ℝ → ℝ → ℝ) {N : ℕ} (hN : 2 ≤ N) (u v : ℝ) :
    HasDerivAt (fun t ↦ bpV f N u t) (bpVV f N u v) v := by
  have hN1 : 1 ≤ N - 1 := by omega
  have hsub_eq : N - 1 + 1 = N := by omega
  have hsub2_eq : N - 1 - 1 = N - 2 := by omega
  have heq : (fun t ↦ bpV f N u t) = fun t ↦
      (N : ℝ) * ∑ i ∈ Finset.range (N + 1),
        ∑ j ∈ Finset.range (N - 1 + 1),
          ((f ((i : ℝ) / N) (((j + 1 : ℕ) : ℝ) / N) - f ((i : ℝ) / N) ((j : ℝ) / N)) *
            bernsteinBasis N i u) * bernsteinBasis (N - 1) j t := by
    ext t; dsimp [bpV]; rw [hsub_eq]
  rw [heq]
  have hd : HasDerivAt (fun t ↦ (N : ℝ) * ∑ i ∈ Finset.range (N + 1),
      ∑ j ∈ Finset.range (N - 1 + 1),
        ((f ((i : ℝ) / N) (((j + 1 : ℕ) : ℝ) / N) - f ((i : ℝ) / N) ((j : ℝ) / N)) *
          bernsteinBasis N i u) * bernsteinBasis (N - 1) j t)
      ((N : ℝ) * ∑ i ∈ Finset.range (N + 1),
        (((N - 1 : ℕ) : ℝ) * ∑ j ∈ Finset.range (N - 1),
          (((f ((i : ℝ) / N) (((j + 1 + 1 : ℕ) : ℝ) / N) -
              f ((i : ℝ) / N) (((j + 1 : ℕ) : ℝ) / N)) * bernsteinBasis N i u) -
            ((f ((i : ℝ) / N) (((j + 1 : ℕ) : ℝ) / N) -
              f ((i : ℝ) / N) ((j : ℝ) / N)) * bernsteinBasis N i u)) *
            bernsteinBasis (N - 1 - 1) j v)) v :=
    (HasDerivAt.fun_sum fun i (_ : i ∈ Finset.range (N + 1)) ↦
      hasDerivAt_bernsteinPoly hN1
        (fun j ↦ (f ((i : ℝ) / N) (((j + 1 : ℕ) : ℝ) / N) - f ((i : ℝ) / N) ((j : ℝ) / N)) *
          bernsteinBasis N i u) v).const_mul (N : ℝ)
  refine hd.congr_deriv ?_
  dsimp [bpVV]
  rw [hsub2_eq, ← Finset.mul_sum, ← mul_assoc]
  refine congrArg _ (Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
    have hadd : j + 1 + 1 = j + 2 := by omega
    rw [hadd]; ring)

private lemma hasDerivAt_bpU_v (f : ℝ → ℝ → ℝ) {N : ℕ} (hN : 1 ≤ N) (u v : ℝ) :
    HasDerivAt (fun t ↦ bpU f N u t) (bpUV f N u v) v := by
  have heq : (fun t ↦ bpU f N u t) = fun t ↦
      (N : ℝ) * ∑ i ∈ Finset.range N,
        ∑ j ∈ Finset.range (N + 1),
          ((f (((i + 1 : ℕ) : ℝ) / N) ((j : ℝ) / N) - f ((i : ℝ) / N) ((j : ℝ) / N)) *
            bernsteinBasis (N - 1) i u) * bernsteinBasis N j t := by
    ext t; dsimp [bpU]
  rw [heq]
  have hd : HasDerivAt (fun t ↦ (N : ℝ) * ∑ i ∈ Finset.range N,
      ∑ j ∈ Finset.range (N + 1),
        ((f (((i + 1 : ℕ) : ℝ) / N) ((j : ℝ) / N) - f ((i : ℝ) / N) ((j : ℝ) / N)) *
          bernsteinBasis (N - 1) i u) * bernsteinBasis N j t)
      ((N : ℝ) * ∑ i ∈ Finset.range N,
        ((N : ℝ) * ∑ j ∈ Finset.range N,
          (((f (((i + 1 : ℕ) : ℝ) / N) (((j + 1 : ℕ) : ℝ) / N) -
              f ((i : ℝ) / N) (((j + 1 : ℕ) : ℝ) / N)) * bernsteinBasis (N - 1) i u) -
            ((f (((i + 1 : ℕ) : ℝ) / N) ((j : ℝ) / N) -
              f ((i : ℝ) / N) ((j : ℝ) / N)) * bernsteinBasis (N - 1) i u)) *
            bernsteinBasis (N - 1) j v)) v :=
    (HasDerivAt.fun_sum fun i (_ : i ∈ Finset.range N) ↦
      hasDerivAt_bernsteinPoly hN
        (fun j ↦ (f (((i + 1 : ℕ) : ℝ) / N) ((j : ℝ) / N) - f ((i : ℝ) / N) ((j : ℝ) / N)) *
          bernsteinBasis (N - 1) i u) v).const_mul (N : ℝ)
  refine hd.congr_deriv ?_
  dsimp [bpUV]
  refine congrArg (fun z ↦ (N : ℝ) * z) ?_
  rw [← Finset.mul_sum]
  refine congrArg (fun z ↦ (N : ℝ) * z)
    (Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring)

private lemma hasDerivAt_bpV_u (f : ℝ → ℝ → ℝ) {N : ℕ} (hN : 1 ≤ N) (u v : ℝ) :
    HasDerivAt (fun s ↦ bpV f N s v) (bpUV f N u v) u := by
  have heq : (fun s ↦ bpV f N s v) = fun s ↦
      (N : ℝ) * ∑ j ∈ Finset.range N,
        ∑ i ∈ Finset.range (N + 1),
          ((f ((i : ℝ) / N) (((j + 1 : ℕ) : ℝ) / N) - f ((i : ℝ) / N) ((j : ℝ) / N)) *
            bernsteinBasis (N - 1) j v) * bernsteinBasis N i s := by
    ext s; dsimp [bpV]; rw [Finset.sum_comm]; congr 1
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring
  rw [heq]
  have hd : HasDerivAt (fun s ↦ (N : ℝ) * ∑ j ∈ Finset.range N,
      ∑ i ∈ Finset.range (N + 1),
        ((f ((i : ℝ) / N) (((j + 1 : ℕ) : ℝ) / N) - f ((i : ℝ) / N) ((j : ℝ) / N)) *
          bernsteinBasis (N - 1) j v) * bernsteinBasis N i s)
      ((N : ℝ) * ∑ j ∈ Finset.range N,
        ((N : ℝ) * ∑ i ∈ Finset.range N,
          (((f (((i + 1 : ℕ) : ℝ) / N) (((j + 1 : ℕ) : ℝ) / N) -
              f (((i + 1 : ℕ) : ℝ) / N) ((j : ℝ) / N)) * bernsteinBasis (N - 1) j v) -
            ((f ((i : ℝ) / N) (((j + 1 : ℕ) : ℝ) / N) -
              f ((i : ℝ) / N) ((j : ℝ) / N)) * bernsteinBasis (N - 1) j v)) *
            bernsteinBasis (N - 1) i u)) u :=
    (HasDerivAt.fun_sum fun j (_ : j ∈ Finset.range N) ↦
      hasDerivAt_bernsteinPoly hN
        (fun i ↦ (f ((i : ℝ) / N) (((j + 1 : ℕ) : ℝ) / N) - f ((i : ℝ) / N) ((j : ℝ) / N)) *
          bernsteinBasis (N - 1) j v) u).const_mul (N : ℝ)
  refine hd.congr_deriv ?_
  dsimp [bpUV]
  refine congrArg (fun z ↦ (N : ℝ) * z) ?_
  rw [Finset.sum_comm, ← Finset.mul_sum]
  refine congrArg (fun z ↦ (N : ℝ) * z)
    (Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring)

private lemma contDiff_bernsteinCoord (n i : ℕ) (p : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) :
    ContDiff ℝ ⊤ (fun x ↦ bernsteinBasis n i ((p x + 1) / 2)) := by
  have hu : ContDiff ℝ ⊤ (fun x ↦ (p x + 1) / 2) := (p.contDiff.add contDiff_const).div_const 2
  exact (contDiff_const.mul (hu.pow i)).mul ((contDiff_const.sub hu).pow (n - i))

private lemma contDiff_bp0 (f : ℝ → ℝ → ℝ) (N : ℕ) :
    ContDiff ℝ ⊤ (fun x : EuclideanSpace ℝ (Fin 2) ↦
      bp0 f N (chebMapSigma x).1 (chebMapSigma x).2) := by
  let p0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin 2)
  let p1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (1 : Fin 2)
  refine ContDiff.sum fun i _ ↦ ContDiff.sum fun j _ ↦ ?_
  exact (contDiff_const.mul (contDiff_bernsteinCoord N i p0)).mul
    (contDiff_bernsteinCoord N j p1)

private lemma contDiff_bpU (f : ℝ → ℝ → ℝ) (N : ℕ) :
    ContDiff ℝ ⊤ (fun x : EuclideanSpace ℝ (Fin 2) ↦
      bpU f N (chebMapSigma x).1 (chebMapSigma x).2) := by
  let p0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin 2)
  let p1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (1 : Fin 2)
  refine contDiff_const.mul (ContDiff.sum fun i _ ↦ ContDiff.sum fun j _ ↦ ?_)
  exact (contDiff_const.mul (contDiff_bernsteinCoord (N - 1) i p0)).mul
    (contDiff_bernsteinCoord N j p1)

private lemma contDiff_bpV (f : ℝ → ℝ → ℝ) (N : ℕ) :
    ContDiff ℝ ⊤ (fun x : EuclideanSpace ℝ (Fin 2) ↦
      bpV f N (chebMapSigma x).1 (chebMapSigma x).2) := by
  let p0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin 2)
  let p1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (1 : Fin 2)
  refine contDiff_const.mul (ContDiff.sum fun i _ ↦ ContDiff.sum fun j _ ↦ ?_)
  exact (contDiff_const.mul (contDiff_bernsteinCoord N i p0)).mul
    (contDiff_bernsteinCoord (N - 1) j p1)

private lemma fderiv_chebMap (G Gu Gv : ℝ → ℝ → ℝ)
    (hGu : ∀ u v, HasDerivAt (fun s ↦ G s v) (Gu u v) u)
    (hGv : ∀ u v, HasDerivAt (fun t ↦ G u t) (Gv u v) v)
    (hGcd : ContDiff ℝ 1 (fun x : EuclideanSpace ℝ (Fin 2) ↦
      G (chebMapSigma x).1 (chebMapSigma x).2))
    (x : EuclideanSpace ℝ (Fin 2)) :
    fderiv ℝ (fun y ↦ G (chebMapSigma y).1 (chebMapSigma y).2) x
        (EuclideanSpace.single (0 : Fin 2) 1) =
      (1 / 2) * Gu (chebMapSigma x).1 (chebMapSigma x).2 ∧
    fderiv ℝ (fun y ↦ G (chebMapSigma y).1 (chebMapSigma y).2) x
        (EuclideanSpace.single (1 : Fin 2) 1) =
      (1 / 2) * Gv (chebMapSigma x).1 (chebMapSigma x).2 := by
  let e0 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single (0 : Fin 2) 1
  let e1 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single (1 : Fin 2) 1
  let H : EuclideanSpace ℝ (Fin 2) → ℝ := fun y ↦ G (chebMapSigma y).1 (chebMapSigma y).2
  have hHdiff : DifferentiableAt ℝ H x := (hGcd.differentiable one_ne_zero) x
  refine ⟨?_, ?_⟩
  · have hline : HasDerivAt (fun s : ℝ ↦ x + s • e0) e0 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const e0).const_add x
    have hH0 : HasFDerivAt H (fderiv ℝ H x) ((fun s : ℝ ↦ x + s • e0) 0) := by
      simpa using hHdiff.hasFDerivAt
    have h1 : HasDerivAt (H ∘ fun s : ℝ ↦ x + s • e0) (fderiv ℝ H x e0) 0 :=
      HasFDerivAt.comp_hasDerivAt 0 hH0 hline
    have hcoord : (H ∘ fun s : ℝ ↦ x + s • e0) =
        fun s ↦ G ((chebMapSigma x).1 + (1 / 2) * s) (chebMapSigma x).2 := by
      ext s; dsimp [H, chebMapSigma, e0]; congr 1
      · simp; ring
      · simp
    have hu0 : HasDerivAt (fun s : ℝ ↦ (chebMapSigma x).1 + (1 / 2) * s) (1 / 2) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).const_mul (1 / 2 : ℝ)).const_add (chebMapSigma x).1
    have h2 : HasDerivAt (fun s : ℝ ↦ G ((chebMapSigma x).1 + (1 / 2) * s) (chebMapSigma x).2)
        ((1 / 2) * Gu (chebMapSigma x).1 (chebMapSigma x).2) 0 := by
      have hGu0 : HasDerivAt (fun s ↦ G s (chebMapSigma x).2)
          (Gu (chebMapSigma x).1 (chebMapSigma x).2) ((chebMapSigma x).1 + (1 / 2) * 0) := by
        simpa using hGu (chebMapSigma x).1 (chebMapSigma x).2
      refine (hGu0.comp 0 hu0).congr_deriv ?_; simp; ring
    rw [hcoord] at h1
    exact h1.unique h2
  · have hline : HasDerivAt (fun t : ℝ ↦ x + t • e1) e1 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const e1).const_add x
    have hH0 : HasFDerivAt H (fderiv ℝ H x) ((fun t : ℝ ↦ x + t • e1) 0) := by
      simpa using hHdiff.hasFDerivAt
    have h1 : HasDerivAt (H ∘ fun t : ℝ ↦ x + t • e1) (fderiv ℝ H x e1) 0 :=
      HasFDerivAt.comp_hasDerivAt 0 hH0 hline
    have hcoord : (H ∘ fun t : ℝ ↦ x + t • e1) =
        fun t ↦ G (chebMapSigma x).1 ((chebMapSigma x).2 + (1 / 2) * t) := by
      ext t; dsimp [H, chebMapSigma, e1]; congr 1
      · simp
      · simp; ring
    have hv0 : HasDerivAt (fun t : ℝ ↦ (chebMapSigma x).2 + (1 / 2) * t) (1 / 2) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).const_mul (1 / 2 : ℝ)).const_add (chebMapSigma x).2
    have h2 : HasDerivAt (fun t : ℝ ↦ G (chebMapSigma x).1 ((chebMapSigma x).2 + (1 / 2) * t))
        ((1 / 2) * Gv (chebMapSigma x).1 (chebMapSigma x).2) 0 := by
      have hGv0 : HasDerivAt (fun t ↦ G (chebMapSigma x).1 t)
          (Gv (chebMapSigma x).1 (chebMapSigma x).2) ((chebMapSigma x).2 + (1 / 2) * 0) := by
        simpa using hGv (chebMapSigma x).1 (chebMapSigma x).2
      refine (hGv0.comp 0 hv0).congr_deriv ?_; simp; ring
    rw [hcoord] at h1
    exact h1.unique h2

private lemma fderiv1_bp0 (f : ℝ → ℝ → ℝ) {N : ℕ} (hN : 2 ≤ N)
    (x : EuclideanSpace ℝ (Fin 2)) :
    fderiv ℝ (fun y ↦ bp0 f N (chebMapSigma y).1 (chebMapSigma y).2) x
        (EuclideanSpace.single (0 : Fin 2) 1) =
      (1 / 2) * bpU f N (chebMapSigma x).1 (chebMapSigma x).2 ∧
    fderiv ℝ (fun y ↦ bp0 f N (chebMapSigma y).1 (chebMapSigma y).2) x
        (EuclideanSpace.single (1 : Fin 2) 1) =
      (1 / 2) * bpV f N (chebMapSigma x).1 (chebMapSigma x).2 :=
  fderiv_chebMap (bp0 f N) (bpU f N) (bpV f N)
    (hasDerivAt_bp0_u f (by omega)) (hasDerivAt_bp0_v f (by omega))
    ((contDiff_bp0 f N).of_le le_top) x

private lemma fderiv2_bp0 (f : ℝ → ℝ → ℝ) {N : ℕ} (hN : 2 ≤ N)
    (x : EuclideanSpace ℝ (Fin 2)) :
    let e0 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single (0 : Fin 2) 1
    let e1 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single (1 : Fin 2) 1
    let B : EuclideanSpace ℝ (Fin 2) → ℝ :=
      fun y ↦ bp0 f N (chebMapSigma y).1 (chebMapSigma y).2
    iteratedFDeriv ℝ 2 B x ![e0, e0] =
      (1 / 4) * bpUU f N (chebMapSigma x).1 (chebMapSigma x).2 ∧
    iteratedFDeriv ℝ 2 B x ![e0, e1] =
      (1 / 4) * bpUV f N (chebMapSigma x).1 (chebMapSigma x).2 ∧
    iteratedFDeriv ℝ 2 B x ![e1, e0] =
      (1 / 4) * bpUV f N (chebMapSigma x).1 (chebMapSigma x).2 ∧
    iteratedFDeriv ℝ 2 B x ![e1, e1] =
      (1 / 4) * bpVV f N (chebMapSigma x).1 (chebMapSigma x).2 := by
  intro e0 e1 B
  have hfd_eq : ∀ v w : EuclideanSpace ℝ (Fin 2),
      iteratedFDeriv ℝ 2 B x ![v, w] = fderiv ℝ (fun y ↦ fderiv ℝ B y w) x v := by
    intro v w
    rw [← iteratedFDerivWithin_univ,
      iteratedFDerivWithin_two_apply' B uniqueDiffOn_univ (Set.mem_univ x) v w,
      fderivWithin_univ, fderivWithin_univ]
    have hfd_cd : ContDiffOn ℝ 1 (fun y ↦ fderivWithin ℝ B Set.univ y) Set.univ :=
      ((contDiff_bp0 f N).contDiffOn (s := Set.univ)).fderivWithin uniqueDiffOn_univ (by simp)
    have hdiff_fd : DifferentiableAt ℝ (fderiv ℝ B) x := by
      have h1 : DifferentiableWithinAt ℝ (fun y ↦ fderivWithin ℝ B Set.univ y) Set.univ x :=
        (hfd_cd.differentiableOn one_ne_zero) x (Set.mem_univ x)
      have h2 := h1.differentiableAt Filter.univ_mem
      simpa only [fderivWithin_univ] using h2
    have hcomp := (ContinuousLinearMap.apply ℝ ℝ w).hasFDerivAt.comp x hdiff_fd.hasFDerivAt
    exact (congrArg (fun L ↦ L v) hcomp.fderiv).symm
  have hfn0 : (fun y ↦ fderiv ℝ B y e0) =
      fun y ↦ (1 / 2) * bpU f N (chebMapSigma y).1 (chebMapSigma y).2 := by
    ext y; exact (fderiv1_bp0 f hN y).1
  have hfn1 : (fun y ↦ fderiv ℝ B y e1) =
      fun y ↦ (1 / 2) * bpV f N (chebMapSigma y).1 (chebMapSigma y).2 := by
    ext y; exact (fderiv1_bp0 f hN y).2
  have hdu_dir := fderiv_chebMap (bpU f N) (bpUU f N) (bpUV f N)
    (hasDerivAt_bpU_u f hN) (hasDerivAt_bpU_v f (by omega)) ((contDiff_bpU f N).of_le le_top) x
  have hdv_dir := fderiv_chebMap (bpV f N) (bpUV f N) (bpVV f N)
    (hasDerivAt_bpV_u f (by omega)) (hasDerivAt_bpV_v f hN) ((contDiff_bpV f N).of_le le_top) x
  have hconst_fd : ∀ (G : EuclideanSpace ℝ (Fin 2) → ℝ) (v : EuclideanSpace ℝ (Fin 2)),
      DifferentiableAt ℝ G x →
        fderiv ℝ (fun y ↦ (1 / 2 : ℝ) * G y) x v = (1 / 2) * fderiv ℝ G x v := by
    intro G v hG
    have h1 : (fun y ↦ (1 / 2 : ℝ) * G y) = (1 / 2 : ℝ) • G := rfl
    rw [h1, fderiv_const_smul hG, smul_apply, smul_eq_mul]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hfd_eq e0 e0, hfn0,
      hconst_fd _ e0 (((contDiff_bpU f N).differentiable (by simp)) x), hdu_dir.1]; ring
  · rw [hfd_eq e0 e1, hfn1,
      hconst_fd _ e0 (((contDiff_bpV f N).differentiable (by simp)) x), hdv_dir.1]; ring
  · rw [hfd_eq e1 e0, hfn0,
      hconst_fd _ e1 (((contDiff_bpU f N).differentiable (by simp)) x), hdu_dir.2]; ring
  · rw [hfd_eq e1 e1, hfn1,
      hconst_fd _ e1 (((contDiff_bpV f N).differentiable (by simp)) x), hdv_dir.2]; ring

private def chebTau (uv : ℝ × ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![2 * uv.1 - 1, 2 * uv.2 - 1]

private lemma chebTau_chebMapSigma (x : EuclideanSpace ℝ (Fin 2)) :
    chebTau (chebMapSigma x) = x := by
  ext i; rcases i with ⟨_ | _ | i, hi⟩
  · simp [chebTau, chebMapSigma]; ring
  · simp [chebTau, chebMapSigma]; ring
  · omega

private lemma closure_expDistDomain_two :
    closure (expDistDomain 2) =
      {x : EuclideanSpace ℝ (Fin 2) | ∀ i : Fin 2, x.ofLp i ∈ Icc (-1 : ℝ) 1} := by
  ext x
  refine ⟨fun hx i ↦ ?_, fun hx ↦ ?_⟩
  · have hcont : Continuous (fun y : EuclideanSpace ℝ (Fin 2) ↦ y.ofLp i) :=
      (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).continuous
    have himg := map_mem_closure hcont hx (fun y hy ↦ mem_image_of_mem _ hy)
    have hsub : (fun y : EuclideanSpace ℝ (Fin 2) ↦ y.ofLp i) '' expDistDomain 2 ⊆
        Icc (-1 : ℝ) 1 := by
      rintro _ ⟨y, hy, rfl⟩; exact Ioo_subset_Icc_self (hy i)
    exact isClosed_Icc.closure_subset_iff.2 hsub himg
  · rw [Metric.mem_closure_iff]
    intro r hr
    let α : ℝ := min (1 / 2) (r / 4)
    have hα_pos : 0 < α := lt_min (by norm_num) (by positivity)
    have hα_lt1 : α < 1 := (min_le_left _ _).trans_lt (by norm_num)
    refine ⟨(1 - α) • x, fun i ↦ ?_, ?_⟩
    · simp only [PiLp.smul_apply, smul_eq_mul]
      have hxi := hx i
      constructor <;> nlinarith [hxi.1, hxi.2]
    · rw [dist_eq_norm, show x - (1 - α) • x = α • x by module, norm_smul,
        Real.norm_of_nonneg hα_pos.le, EuclideanSpace.norm_eq, Fin.sum_univ_two]
      have hx0 : ‖x.ofLp 0‖ ^ 2 ≤ 1 := by
        rw [Real.norm_eq_abs, sq_abs]; nlinarith [(hx 0).1, (hx 0).2]
      have hx1 : ‖x.ofLp 1‖ ^ 2 ≤ 1 := by
        rw [Real.norm_eq_abs, sq_abs]; nlinarith [(hx 1).1, (hx 1).2]
      have hsqrt : √(‖x.ofLp 0‖ ^ 2 + ‖x.ofLp 1‖ ^ 2) ≤ 2 :=
        (Real.sqrt_le_sqrt
          (show ‖x.ofLp 0‖ ^ 2 + ‖x.ofLp 1‖ ^ 2 ≤ 4 by linarith)).trans
          (by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)])
      have hα_le : α ≤ r / 4 := min_le_right _ _
      nlinarith

private lemma chebTau_mapsTo_closure :
    MapsTo chebTau (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) (closure (expDistDomain 2)) := by
  intro uv huv
  rw [closure_expDistDomain_two]
  intro i
  rcases i with ⟨_ | _ | i, hi⟩
  · simp [chebTau]; constructor <;> linarith [huv.1.1, huv.1.2]
  · simp [chebTau]; constructor <;> linarith [huv.2.1, huv.2.2]
  · omega

private lemma chebMapSigma_mapsTo_unitSq :
    MapsTo chebMapSigma (closure (expDistDomain 2)) (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) := by
  intro x hx
  rw [closure_expDistDomain_two] at hx
  have h0 := hx 0
  have h1 := hx 1
  simp only [chebMapSigma, mem_prod, mem_Icc]
  refine ⟨⟨by linarith [h0.1], by linarith [h0.2]⟩, ⟨by linarith [h1.1], by linarith [h1.2]⟩⟩

private lemma contDiff_chebTau : ContDiff ℝ 2 chebTau := by
  have heq : chebTau = fun uv : ℝ × ℝ ↦
      (2 * uv.1 - 1) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
      (2 * uv.2 - 1) • EuclideanSpace.single (1 : Fin 2) (1 : ℝ) := by
    ext ⟨u, v⟩ i
    rcases i with ⟨_ | _ | i, hi⟩
    · simp [chebTau]
    · simp [chebTau]
    · omega
  rw [heq]
  exact (((contDiff_const.mul contDiff_fst).sub contDiff_const).smul contDiff_const).add
    (((contDiff_const.mul contDiff_snd).sub contDiff_const).smul contDiff_const)

private lemma hasDerivAt_chebTau_u (u v : ℝ) :
    HasDerivAt (fun s : ℝ ↦ chebTau (s, v))
      ((2 : ℝ) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) u := by
  let e0 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single (0 : Fin 2) 1
  have heq : (fun s : ℝ ↦ chebTau (s, v)) = fun s ↦ chebTau (u, v) + (s - u) • ((2 : ℝ) • e0) := by
    ext s i; rcases i with ⟨_ | _ | i, hi⟩
    · simp [chebTau, e0]; ring
    · simp [chebTau, e0]
    · omega
  rw [heq]
  simpa using (((hasDerivAt_id u).sub_const u).smul_const ((2 : ℝ) • e0)).const_add (chebTau (u, v))

private lemma hasDerivAt_chebTau_v (u v : ℝ) :
    HasDerivAt (fun t : ℝ ↦ chebTau (u, t))
      ((2 : ℝ) • EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) v := by
  let e1 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single (1 : Fin 2) 1
  have heq : (fun t : ℝ ↦ chebTau (u, t)) = fun t ↦ chebTau (u, v) + (t - v) • ((2 : ℝ) • e1) := by
    ext t i; rcases i with ⟨_ | _ | i, hi⟩
    · simp [chebTau, e1]
    · simp [chebTau, e1]; ring
    · omega
  rw [heq]
  simpa using (((hasDerivAt_id v).sub_const v).smul_const ((2 : ℝ) • e1)).const_add (chebTau (u, v))

private def chebF (φ : EuclideanSpace ℝ (Fin 2) → ℝ) (u v : ℝ) : ℝ := φ (chebTau (u, v))

private def chebDu (φ : EuclideanSpace ℝ (Fin 2) → ℝ) (u v : ℝ) : ℝ :=
  2 * fderivWithin ℝ φ (closure (expDistDomain 2)) (chebTau (u, v))
    (EuclideanSpace.single (0 : Fin 2) 1)

private def chebDv (φ : EuclideanSpace ℝ (Fin 2) → ℝ) (u v : ℝ) : ℝ :=
  2 * fderivWithin ℝ φ (closure (expDistDomain 2)) (chebTau (u, v))
    (EuclideanSpace.single (1 : Fin 2) 1)

private def chebDuu (φ : EuclideanSpace ℝ (Fin 2) → ℝ) (u v : ℝ) : ℝ :=
  4 * iteratedFDerivWithin ℝ 2 φ (closure (expDistDomain 2)) (chebTau (u, v))
    ![EuclideanSpace.single (0 : Fin 2) 1, EuclideanSpace.single (0 : Fin 2) 1]

private def chebDuv (φ : EuclideanSpace ℝ (Fin 2) → ℝ) (u v : ℝ) : ℝ :=
  4 * iteratedFDerivWithin ℝ 2 φ (closure (expDistDomain 2)) (chebTau (u, v))
    ![EuclideanSpace.single (0 : Fin 2) 1, EuclideanSpace.single (1 : Fin 2) 1]

private def chebDvu (φ : EuclideanSpace ℝ (Fin 2) → ℝ) (u v : ℝ) : ℝ :=
  4 * iteratedFDerivWithin ℝ 2 φ (closure (expDistDomain 2)) (chebTau (u, v))
    ![EuclideanSpace.single (1 : Fin 2) 1, EuclideanSpace.single (0 : Fin 2) 1]

private def chebDvv (φ : EuclideanSpace ℝ (Fin 2) → ℝ) (u v : ℝ) : ℝ :=
  4 * iteratedFDerivWithin ℝ 2 φ (closure (expDistDomain 2)) (chebTau (u, v))
    ![EuclideanSpace.single (1 : Fin 2) 1, EuclideanSpace.single (1 : Fin 2) 1]

private lemma continuousOn_chebF {φ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hφ : ContDiffOn ℝ 2 φ (closure (expDistDomain 2))) :
    ContinuousOn (fun uv : ℝ × ℝ ↦ chebF φ uv.1 uv.2) (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) :=
  (hφ.comp contDiff_chebTau.contDiffOn chebTau_mapsTo_closure).continuousOn

private lemma continuousOn_chebD1 {φ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hφ : ContDiffOn ℝ 2 φ (closure (expDistDomain 2))) (k : Fin 2) :
    ContinuousOn (fun uv : ℝ × ℝ ↦
      2 * fderivWithin ℝ φ (closure (expDistDomain 2)) (chebTau uv)
        (EuclideanSpace.single k 1)) (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) := by
  have hΩ := isPaperDomain_expDistDomain (d := 2)
  have hfd := hφ.continuousOn_fderivWithin hΩ.uniqueDiffOn_closure (by norm_num)
  exact continuousOn_const.mul
    ((hfd.comp contDiff_chebTau.continuous.continuousOn chebTau_mapsTo_closure).clm_apply
      continuousOn_const)

private lemma continuousOn_chebD2 {φ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hφ : ContDiffOn ℝ 2 φ (closure (expDistDomain 2))) (j k : Fin 2) :
    ContinuousOn (fun uv : ℝ × ℝ ↦
      4 * iteratedFDerivWithin ℝ 2 φ (closure (expDistDomain 2)) (chebTau uv)
        ![EuclideanSpace.single j 1, EuclideanSpace.single k 1])
      (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) := by
  have hΩ := isPaperDomain_expDistDomain (d := 2)
  have hfd2 := hφ.continuousOn_iteratedFDerivWithin le_rfl hΩ.uniqueDiffOn_closure
  exact continuousOn_const.mul
    ((ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 ↦ EuclideanSpace ℝ (Fin 2)) ℝ
      ![EuclideanSpace.single j 1, EuclideanSpace.single k 1]).continuous.comp_continuousOn
      (hfd2.comp contDiff_chebTau.continuous.continuousOn chebTau_mapsTo_closure))

private lemma hasDerivAt_chebF_u {φ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hφ : ContDiffOn ℝ 2 φ (closure (expDistDomain 2)))
    {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) {v : ℝ} (hv : v ∈ Icc (0 : ℝ) 1) :
    HasDerivAt (fun s ↦ chebF φ s v) (chebDu φ u v) u := by
  have hdiff := (hφ.differentiableOn (by norm_num)) (chebTau (u, v))
    (chebTau_mapsTo_closure ⟨Ioo_subset_Icc_self hu, hv⟩)
  have hcomp := hdiff.hasFDerivWithinAt.comp_hasDerivWithinAt u
    ((hasDerivAt_chebTau_u u v).hasDerivWithinAt (s := Ioo 0 1))
    (fun s hs ↦ chebTau_mapsTo_closure ⟨Ioo_subset_Icc_self hs, hv⟩)
  have h1 : HasDerivWithinAt (fun s ↦ chebF φ s v) (chebDu φ u v) (Ioo 0 1) u := by
    refine hcomp.congr_deriv ?_
    dsimp [chebDu]; rw [map_smul, smul_eq_mul]
  exact h1.hasDerivAt (Ioo_mem_nhds hu.1 hu.2)

private lemma hasDerivAt_chebF_v {φ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hφ : ContDiffOn ℝ 2 φ (closure (expDistDomain 2)))
    {v : ℝ} (hv : v ∈ Ioo (0 : ℝ) 1) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    HasDerivAt (fun t ↦ chebF φ u t) (chebDv φ u v) v := by
  have hdiff := (hφ.differentiableOn (by norm_num)) (chebTau (u, v))
    (chebTau_mapsTo_closure ⟨hu, Ioo_subset_Icc_self hv⟩)
  have hcomp := hdiff.hasFDerivWithinAt.comp_hasDerivWithinAt v
    ((hasDerivAt_chebTau_v u v).hasDerivWithinAt (s := Ioo 0 1))
    (fun t ht ↦ chebTau_mapsTo_closure ⟨hu, Ioo_subset_Icc_self ht⟩)
  have h1 : HasDerivWithinAt (fun t ↦ chebF φ u t) (chebDv φ u v) (Ioo 0 1) v := by
    refine hcomp.congr_deriv ?_
    dsimp [chebDv]; rw [map_smul, smul_eq_mul]
  exact h1.hasDerivAt (Ioo_mem_nhds hv.1 hv.2)

private lemma hasDerivAt_chebDu_u {φ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hφ : ContDiffOn ℝ 2 φ (closure (expDistDomain 2)))
    {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) {v : ℝ} (hv : v ∈ Icc (0 : ℝ) 1) :
    HasDerivAt (fun s ↦ chebDu φ s v) (chebDuu φ u v) u := by
  have hΩ := isPaperDomain_expDistDomain (d := 2)
  have hx_mem : chebTau (u, v) ∈ closure (expDistDomain 2) :=
    chebTau_mapsTo_closure ⟨Ioo_subset_Icc_self hu, hv⟩
  have hfd_cd1 := hφ.fderivWithin hΩ.uniqueDiffOn_closure (m := 1) (by norm_num)
  have hdiff_fd := (hfd_cd1.differentiableOn one_ne_zero) (chebTau (u, v)) hx_mem
  let e0 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single (0 : Fin 2) 1
  have hev_fd := (ContinuousLinearMap.apply ℝ ℝ e0).hasFDerivAt.comp_hasFDerivWithinAt
    (chebTau (u, v)) hdiff_fd.hasFDerivWithinAt
  have hcomp := hev_fd.comp_hasDerivWithinAt u
    ((hasDerivAt_chebTau_u u v).hasDerivWithinAt (s := Ioo 0 1))
    (fun s hs ↦ chebTau_mapsTo_closure ⟨Ioo_subset_Icc_self hs, hv⟩)
  have h1 : HasDerivWithinAt (fun s ↦ chebDu φ s v) (chebDuu φ u v) (Ioo 0 1) u := by
    refine (hcomp.const_mul (2 : ℝ)).congr_deriv ?_
    dsimp [chebDuu]
    simp only [map_smul, smul_apply, smul_eq_mul]
    rw [iteratedFDerivWithin_two_apply' φ hΩ.uniqueDiffOn_closure hx_mem e0 e0]
    ring
  exact h1.hasDerivAt (Ioo_mem_nhds hu.1 hu.2)

private lemma hasDerivAt_chebDv_v {φ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hφ : ContDiffOn ℝ 2 φ (closure (expDistDomain 2)))
    {v : ℝ} (hv : v ∈ Ioo (0 : ℝ) 1) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    HasDerivAt (fun t ↦ chebDv φ u t) (chebDvv φ u v) v := by
  have hΩ := isPaperDomain_expDistDomain (d := 2)
  have hx_mem : chebTau (u, v) ∈ closure (expDistDomain 2) :=
    chebTau_mapsTo_closure ⟨hu, Ioo_subset_Icc_self hv⟩
  have hfd_cd1 := hφ.fderivWithin hΩ.uniqueDiffOn_closure (m := 1) (by norm_num)
  have hdiff_fd := (hfd_cd1.differentiableOn one_ne_zero) (chebTau (u, v)) hx_mem
  let e1 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single (1 : Fin 2) 1
  have hev_fd := (ContinuousLinearMap.apply ℝ ℝ e1).hasFDerivAt.comp_hasFDerivWithinAt
    (chebTau (u, v)) hdiff_fd.hasFDerivWithinAt
  have hcomp := hev_fd.comp_hasDerivWithinAt v
    ((hasDerivAt_chebTau_v u v).hasDerivWithinAt (s := Ioo 0 1))
    (fun t ht ↦ chebTau_mapsTo_closure ⟨hu, Ioo_subset_Icc_self ht⟩)
  have h1 : HasDerivWithinAt (fun t ↦ chebDv φ u t) (chebDvv φ u v) (Ioo 0 1) v := by
    refine (hcomp.const_mul (2 : ℝ)).congr_deriv ?_
    dsimp [chebDvv]
    simp only [map_smul, smul_apply, smul_eq_mul]
    rw [iteratedFDerivWithin_two_apply' φ hΩ.uniqueDiffOn_closure hx_mem e1 e1]
    ring
  exact h1.hasDerivAt (Ioo_mem_nhds hv.1 hv.2)

private lemma hasDerivAt_chebDu_v {φ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hφ : ContDiffOn ℝ 2 φ (closure (expDistDomain 2)))
    {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) {v : ℝ} (hv : v ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (fun t ↦ chebDu φ u t) (chebDvu φ u v) v := by
  have hΩ := isPaperDomain_expDistDomain (d := 2)
  have hx_mem : chebTau (u, v) ∈ closure (expDistDomain 2) :=
    chebTau_mapsTo_closure ⟨Ioo_subset_Icc_self hu, Ioo_subset_Icc_self hv⟩
  have hfd_cd1 := hφ.fderivWithin hΩ.uniqueDiffOn_closure (m := 1) (by norm_num)
  have hdiff_fd := (hfd_cd1.differentiableOn one_ne_zero) (chebTau (u, v)) hx_mem
  let e0 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single (0 : Fin 2) 1
  have hev_fd := (ContinuousLinearMap.apply ℝ ℝ e0).hasFDerivAt.comp_hasFDerivWithinAt
    (chebTau (u, v)) hdiff_fd.hasFDerivWithinAt
  have hcomp := hev_fd.comp_hasDerivWithinAt v
    ((hasDerivAt_chebTau_v u v).hasDerivWithinAt (s := Ioo 0 1))
    (fun t ht ↦ chebTau_mapsTo_closure ⟨Ioo_subset_Icc_self hu, Ioo_subset_Icc_self ht⟩)
  have h1 : HasDerivWithinAt (fun t ↦ chebDu φ u t) (chebDvu φ u v) (Ioo 0 1) v := by
    refine (hcomp.const_mul (2 : ℝ)).congr_deriv ?_
    dsimp [chebDvu]
    simp only [map_smul, smul_apply, smul_eq_mul]
    rw [iteratedFDerivWithin_two_apply' φ hΩ.uniqueDiffOn_closure hx_mem
      (EuclideanSpace.single (1 : Fin 2) 1) e0]
    ring
  exact h1.hasDerivAt (Ioo_mem_nhds hv.1 hv.2)

private lemma chebDuv_eq_chebDvu {φ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hφ : ContDiffOn ℝ 2 φ (closure (expDistDomain 2)))
    {uv : ℝ × ℝ} (huv : uv ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) :
    chebDuv φ uv.1 uv.2 = chebDvu φ uv.1 uv.2 := by
  have hΩ := isPaperDomain_expDistDomain (d := 2)
  have hx_mem : chebTau uv ∈ closure (expDistDomain 2) := chebTau_mapsTo_closure huv
  have hsymm : IsSymmSndFDerivWithinAt ℝ φ (closure (expDistDomain 2)) (chebTau uv) :=
    (hφ (chebTau uv) hx_mem).isSymmSndFDerivWithinAt (by norm_num) hΩ.uniqueDiffOn_closure
      (closure_mono hΩ.isOpen.subset_interior_closure hx_mem) hx_mem
  dsimp only [chebDuv, chebDvu]
  rw [hsymm.iteratedFDerivWithin_cons hΩ.uniqueDiffOn_closure hx_mem]

private lemma tendstoUniformlyOn_bp0_chebF {φ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hφ : ContDiffOn ℝ 2 φ (closure (expDistDomain 2))) :
    TendstoUniformlyOn
      (fun N x ↦ bp0 (chebF φ) N (chebMapSigma x).1 (chebMapSigma x).2)
      φ atTop (closure (expDistDomain 2)) := by
  have h0 := bernstein_2d_uniform_approx (continuousOn_chebF hφ)
    (a := fun N i j ↦ chebF φ ((i : ℝ) / N) ((j : ℝ) / N)) (ε := fun _ ↦ 0)
    (fun _ _ _ _ ↦ by simp) tendsto_const_nhds
  rw [Metric.tendstoUniformlyOn_iff] at h0 ⊢
  intro η hη
  filter_upwards [h0 η hη] with N hN x hx
  have hfx : chebF φ (chebMapSigma x).1 (chebMapSigma x).2 = φ x := by
    dsimp [chebF]; rw [chebTau_chebMapSigma]
  have h1 := hN (chebMapSigma x) (chebMapSigma_mapsTo_unitSq hx)
  rw [hfx] at h1
  simpa [bp0, chebMapSigma] using h1

private lemma tendstoUniformlyOn_bpU_chebDu {φ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hφ : ContDiffOn ℝ 2 φ (closure (expDistDomain 2))) :
    TendstoUniformlyOn (fun N (uv : ℝ × ℝ) ↦ bpU (chebF φ) N uv.1 uv.2)
      (fun uv ↦ chebDu φ uv.1 uv.2) atTop (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) := by
  have hdu := continuousOn_chebD1 hφ 0
  obtain ⟨ε_u, hε_u_lim, hε_u⟩ :=
    diff1_approx_uniform (continuousOn_chebF hφ) (fun _ hu _ hv ↦ hasDerivAt_chebF_u hφ hu hv) hdu
  have hrect := bernstein_2d_rect_uniform_approx hdu
    (N₁ := fun N ↦ N - 1) (N₂ := fun N ↦ N)
    (tendsto_atTop.2 fun b ↦ eventually_atTop.2 ⟨b + 1, fun n hn ↦ by omega⟩)
    tendsto_id
    (a := fun N i j ↦ (N : ℝ) * (chebF φ (((i + 1 : ℕ) : ℝ) / N) ((j : ℝ) / N) -
      chebF φ ((i : ℝ) / N) ((j : ℝ) / N)))
    (ε := ε_u) (fun N hN1 _ i hi j hj ↦ hε_u N (by omega) i hi j hj) hε_u_lim
  rw [Metric.tendstoUniformlyOn_iff] at hrect ⊢
  intro η hη
  filter_upwards [hrect η hη] with N hN uv huv
  have hsum_eq : bpU (chebF φ) N uv.1 uv.2 =
      ∑ i ∈ Finset.range (N - 1 + 1), ∑ j ∈ Finset.range (N + 1),
        ((N : ℝ) * (chebF φ (((i + 1 : ℕ) : ℝ) / N) ((j : ℝ) / N) -
          chebF φ ((i : ℝ) / N) ((j : ℝ) / N))) *
          bernsteinBasis (N - 1) i uv.1 * bernsteinBasis N j uv.2 := by
    rcases eq_or_ne N 0 with rfl | hN0
    · simp [bpU]
    · dsimp [bpU]; rw [show N - 1 + 1 = N by omega, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hsum_eq]; exact hN uv huv

private lemma tendstoUniformlyOn_bpV_chebDv {φ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hφ : ContDiffOn ℝ 2 φ (closure (expDistDomain 2))) :
    TendstoUniformlyOn (fun N (uv : ℝ × ℝ) ↦ bpV (chebF φ) N uv.1 uv.2)
      (fun uv ↦ chebDv φ uv.1 uv.2) atTop (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) := by
  have hdv := continuousOn_chebD1 hφ 1
  obtain ⟨ε_v, hε_v_lim, hε_v⟩ := diff1_approx_uniform
    (g := fun v u ↦ chebF φ u v) (g_u := fun v u ↦ chebDv φ u v)
    ((continuousOn_chebF hφ).comp continuous_swap.continuousOn fun uv huv ↦ ⟨huv.2, huv.1⟩)
    (fun _ hv _ hu ↦ hasDerivAt_chebF_v hφ hv hu)
    (hdv.comp continuous_swap.continuousOn fun uv huv ↦ ⟨huv.2, huv.1⟩)
  have hrect := bernstein_2d_rect_uniform_approx hdv
    (N₁ := fun N ↦ N) (N₂ := fun N ↦ N - 1) tendsto_id
    (tendsto_atTop.2 fun b ↦ eventually_atTop.2 ⟨b + 1, fun n hn ↦ by omega⟩)
    (a := fun N i j ↦ (N : ℝ) * (chebF φ ((i : ℝ) / N) (((j + 1 : ℕ) : ℝ) / N) -
      chebF φ ((i : ℝ) / N) ((j : ℝ) / N)))
    (ε := ε_v) (fun N _ hN2 i hi j hj ↦ hε_v N (by omega) j hj i hi) hε_v_lim
  rw [Metric.tendstoUniformlyOn_iff] at hrect ⊢
  intro η hη
  filter_upwards [hrect η hη] with N hN uv huv
  have hsum_eq : bpV (chebF φ) N uv.1 uv.2 =
      ∑ i ∈ Finset.range (N + 1), ∑ j ∈ Finset.range (N - 1 + 1),
        ((N : ℝ) * (chebF φ ((i : ℝ) / N) (((j + 1 : ℕ) : ℝ) / N) -
          chebF φ ((i : ℝ) / N) ((j : ℝ) / N))) *
          bernsteinBasis N i uv.1 * bernsteinBasis (N - 1) j uv.2 := by
    rcases eq_or_ne N 0 with rfl | hN0
    · simp [bpV]
    · dsimp [bpV]; rw [show N - 1 + 1 = N by omega, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hsum_eq]; exact hN uv huv

private lemma tendstoUniformlyOn_bpUU_chebDuu {φ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hφ : ContDiffOn ℝ 2 φ (closure (expDistDomain 2))) :
    TendstoUniformlyOn (fun N (uv : ℝ × ℝ) ↦ bpUU (chebF φ) N uv.1 uv.2)
      (fun uv ↦ chebDuu φ uv.1 uv.2) atTop (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) := by
  have hdu := continuousOn_chebD1 hφ 0
  have hduu := continuousOn_chebD2 hφ 0 0
  obtain ⟨ε_uu, hε_uu_lim, hε_uu⟩ := diff2_approx_uniform (continuousOn_chebF hφ)
    (fun _ hu _ hv ↦ hasDerivAt_chebF_u hφ hu hv) hdu
    (fun _ hu _ hv ↦ hasDerivAt_chebDu_u hφ hu hv) hduu
  have hrect := bernstein_2d_rect_uniform_approx hduu
    (N₁ := fun N ↦ N - 2) (N₂ := fun N ↦ N)
    (tendsto_atTop.2 fun b ↦ eventually_atTop.2 ⟨b + 2, fun n hn ↦ by omega⟩) tendsto_id
    (a := fun N i j ↦ (N : ℝ) * (((N - 1 : ℕ) : ℝ)) *
      (chebF φ (((i + 2 : ℕ) : ℝ) / N) ((j : ℝ) / N) -
        2 * chebF φ (((i + 1 : ℕ) : ℝ) / N) ((j : ℝ) / N) +
        chebF φ ((i : ℝ) / N) ((j : ℝ) / N)))
    (ε := ε_uu) (fun N hN1 _ i hi j hj ↦ hε_uu N (by omega) i hi j hj) hε_uu_lim
  rw [Metric.tendstoUniformlyOn_iff] at hrect ⊢
  intro η hη
  filter_upwards [hrect η hη, eventually_ge_atTop 2] with N hN hN2 uv huv
  have hsum_eq : bpUU (chebF φ) N uv.1 uv.2 =
      ∑ i ∈ Finset.range (N - 2 + 1), ∑ j ∈ Finset.range (N + 1),
        ((N : ℝ) * (((N - 1 : ℕ) : ℝ)) *
          (chebF φ (((i + 2 : ℕ) : ℝ) / N) ((j : ℝ) / N) -
            2 * chebF φ (((i + 1 : ℕ) : ℝ) / N) ((j : ℝ) / N) +
            chebF φ ((i : ℝ) / N) ((j : ℝ) / N))) *
          bernsteinBasis (N - 2) i uv.1 * bernsteinBasis N j uv.2 := by
    dsimp [bpUU]; rw [show N - 2 + 1 = N - 1 by omega, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hsum_eq]; exact hN uv huv

private lemma tendstoUniformlyOn_bpVV_chebDvv {φ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hφ : ContDiffOn ℝ 2 φ (closure (expDistDomain 2))) :
    TendstoUniformlyOn (fun N (uv : ℝ × ℝ) ↦ bpVV (chebF φ) N uv.1 uv.2)
      (fun uv ↦ chebDvv φ uv.1 uv.2) atTop (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) := by
  have hdv := continuousOn_chebD1 hφ 1
  have hdvv := continuousOn_chebD2 hφ 1 1
  obtain ⟨ε_vv, hε_vv_lim, hε_vv⟩ := diff2_approx_uniform
    (g := fun v u ↦ chebF φ u v) (g_u := fun v u ↦ chebDv φ u v)
    (g_uu := fun v u ↦ chebDvv φ u v)
    ((continuousOn_chebF hφ).comp continuous_swap.continuousOn fun uv huv ↦ ⟨huv.2, huv.1⟩)
    (fun _ hv _ hu ↦ hasDerivAt_chebF_v hφ hv hu)
    (hdv.comp continuous_swap.continuousOn fun uv huv ↦ ⟨huv.2, huv.1⟩)
    (fun _ hv _ hu ↦ hasDerivAt_chebDv_v hφ hv hu)
    (hdvv.comp continuous_swap.continuousOn fun uv huv ↦ ⟨huv.2, huv.1⟩)
  have hrect := bernstein_2d_rect_uniform_approx hdvv
    (N₁ := fun N ↦ N) (N₂ := fun N ↦ N - 2) tendsto_id
    (tendsto_atTop.2 fun b ↦ eventually_atTop.2 ⟨b + 2, fun n hn ↦ by omega⟩)
    (a := fun N i j ↦ (N : ℝ) * (((N - 1 : ℕ) : ℝ)) *
      (chebF φ ((i : ℝ) / N) (((j + 2 : ℕ) : ℝ) / N) -
        2 * chebF φ ((i : ℝ) / N) (((j + 1 : ℕ) : ℝ) / N) +
        chebF φ ((i : ℝ) / N) ((j : ℝ) / N)))
    (ε := ε_vv) (fun N _ hN2 i hi j hj ↦ hε_vv N (by omega) j hj i hi) hε_vv_lim
  rw [Metric.tendstoUniformlyOn_iff] at hrect ⊢
  intro η hη
  filter_upwards [hrect η hη, eventually_ge_atTop 2] with N hN hN2 uv huv
  have hsum_eq : bpVV (chebF φ) N uv.1 uv.2 =
      ∑ i ∈ Finset.range (N + 1), ∑ j ∈ Finset.range (N - 2 + 1),
        ((N : ℝ) * (((N - 1 : ℕ) : ℝ)) *
          (chebF φ ((i : ℝ) / N) (((j + 2 : ℕ) : ℝ) / N) -
            2 * chebF φ ((i : ℝ) / N) (((j + 1 : ℕ) : ℝ) / N) +
            chebF φ ((i : ℝ) / N) ((j : ℝ) / N))) *
          bernsteinBasis N i uv.1 * bernsteinBasis (N - 2) j uv.2 := by
    dsimp [bpVV]; rw [show N - 2 + 1 = N - 1 by omega, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hsum_eq]; exact hN uv huv

private lemma tendstoUniformlyOn_bpUV_chebDvu {φ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hφ : ContDiffOn ℝ 2 φ (closure (expDistDomain 2))) :
    TendstoUniformlyOn (fun N (uv : ℝ × ℝ) ↦ bpUV (chebF φ) N uv.1 uv.2)
      (fun uv ↦ chebDvu φ uv.1 uv.2) atTop (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) := by
  have hdu := continuousOn_chebD1 hφ 0
  have hdvu := continuousOn_chebD2 hφ 1 0
  obtain ⟨ε_uv, hε_uv_lim, hε_uv⟩ := diff_uv_approx_uniform (continuousOn_chebF hφ)
    (fun _ hu _ hv ↦ hasDerivAt_chebF_u hφ hu hv) hdu
    (fun _ hu _ hv ↦ hasDerivAt_chebDu_v hφ hu hv) hdvu
  have hrect := bernstein_2d_rect_uniform_approx hdvu
    (N₁ := fun N ↦ N - 1) (N₂ := fun N ↦ N - 1)
    (tendsto_atTop.2 fun b ↦ eventually_atTop.2 ⟨b + 1, fun n hn ↦ by omega⟩)
    (tendsto_atTop.2 fun b ↦ eventually_atTop.2 ⟨b + 1, fun n hn ↦ by omega⟩)
    (a := fun N i j ↦ (N : ℝ) * ((N : ℝ) *
      (chebF φ (((i + 1 : ℕ) : ℝ) / N) (((j + 1 : ℕ) : ℝ) / N) -
        chebF φ (((i + 1 : ℕ) : ℝ) / N) ((j : ℝ) / N) -
        chebF φ ((i : ℝ) / N) (((j + 1 : ℕ) : ℝ) / N) +
        chebF φ ((i : ℝ) / N) ((j : ℝ) / N))))
    (ε := ε_uv) (fun N hN1 _ i hi j hj ↦ hε_uv N (by omega) i hi j hj) hε_uv_lim
  rw [Metric.tendstoUniformlyOn_iff] at hrect ⊢
  intro η hη
  filter_upwards [hrect η hη, eventually_ge_atTop 2] with N hN hN2 uv huv
  have hsum_eq : bpUV (chebF φ) N uv.1 uv.2 =
      ∑ i ∈ Finset.range (N - 1 + 1), ∑ j ∈ Finset.range (N - 1 + 1),
        ((N : ℝ) * ((N : ℝ) *
          (chebF φ (((i + 1 : ℕ) : ℝ) / N) (((j + 1 : ℕ) : ℝ) / N) -
            chebF φ (((i + 1 : ℕ) : ℝ) / N) ((j : ℝ) / N) -
            chebF φ ((i : ℝ) / N) (((j + 1 : ℕ) : ℝ) / N) +
            chebF φ ((i : ℝ) / N) ((j : ℝ) / N)))) *
          bernsteinBasis (N - 1) i uv.1 * bernsteinBasis (N - 1) j uv.2 := by
    dsimp [bpUV]; rw [show N - 1 + 1 = N by omega, ← mul_assoc, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hsum_eq]; exact hN uv huv

private lemma tendstoUniformlyOn_chebB_c1 {φ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hφ : ContDiffOn ℝ 2 φ (closure (expDistDomain 2))) :
    TendstoUniformlyOn
      (fun N x ↦ fderivWithin ℝ (fun y ↦
        bp0 (chebF φ) N (chebMapSigma y).1 (chebMapSigma y).2) (closure (expDistDomain 2)) x)
      (fun x ↦ fderivWithin ℝ φ (closure (expDistDomain 2)) x)
      atTop (closure (expDistDomain 2)) := by
  have hΩ := isPaperDomain_expDistDomain (d := 2)
  have hPu := tendstoUniformlyOn_bpU_chebDu hφ
  have hPv := tendstoUniformlyOn_bpV_chebDv hφ
  rw [Metric.tendstoUniformlyOn_iff] at hPu hPv ⊢
  intro η hη
  filter_upwards [hPu (η / 2) (half_pos hη), hPv (η / 2) (half_pos hη),
    eventually_ge_atTop 2] with N hPuN hPvN hN2 x hx
  let B : EuclideanSpace ℝ (Fin 2) → ℝ :=
    fun y ↦ bp0 (chebF φ) N (chebMapSigma y).1 (chebMapSigma y).2
  let e0 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single (0 : Fin 2) 1
  let e1 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single (1 : Fin 2) 1
  rw [dist_eq_norm, norm_sub_rev]
  have hfd_eq : fderivWithin ℝ B (closure (expDistDomain 2)) x = fderiv ℝ B x :=
    (((contDiff_bp0 (chebF φ) N).differentiable (by simp)
      x).hasFDerivAt.hasFDerivWithinAt).fderivWithin (hΩ.uniqueDiffOn_closure x hx)
  rw [hfd_eq]
  have h0 : |fderivWithin ℝ φ (closure (expDistDomain 2)) x e0 - fderiv ℝ B x e0| < η / 2 := by
    rw [(fderiv1_bp0 (chebF φ) hN2 x).1]
    have hdu_eq : fderivWithin ℝ φ (closure (expDistDomain 2)) x e0 =
        (1 / 2) * chebDu φ (chebMapSigma x).1 (chebMapSigma x).2 := by
      dsimp [chebDu]; rw [chebTau_chebMapSigma]; ring
    rw [hdu_eq, ← mul_sub, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    have h1 := hPuN (chebMapSigma x) (chebMapSigma_mapsTo_unitSq hx)
    rw [Real.dist_eq] at h1; linarith
  have h1 : |fderivWithin ℝ φ (closure (expDistDomain 2)) x e1 - fderiv ℝ B x e1| < η / 2 := by
    rw [(fderiv1_bp0 (chebF φ) hN2 x).2]
    have hdv_eq : fderivWithin ℝ φ (closure (expDistDomain 2)) x e1 =
        (1 / 2) * chebDv φ (chebMapSigma x).1 (chebMapSigma x).2 := by
      dsimp [chebDv]; rw [chebTau_chebMapSigma]; ring
    rw [hdv_eq, ← mul_sub, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    have h2 := hPvN (chebMapSigma x) (chebMapSigma_mapsTo_unitSq hx)
    rw [Real.dist_eq] at h2; linarith
  have hop := opNorm_clm_fin_two_le (fderivWithin ℝ φ (closure (expDistDomain 2)) x - fderiv ℝ B x)
  rw [norm_sub_rev] at hop
  dsimp only [e0, e1] at h0 h1
  simp only [sub_apply] at hop
  linarith

private lemma tendstoUniformlyOn_chebB_c2 {φ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hφ : ContDiffOn ℝ 2 φ (closure (expDistDomain 2))) :
    TendstoUniformlyOn
      (fun N x ↦ iteratedFDerivWithin ℝ 2 (fun y ↦
        bp0 (chebF φ) N (chebMapSigma y).1 (chebMapSigma y).2) (closure (expDistDomain 2)) x)
      (fun x ↦ iteratedFDerivWithin ℝ 2 φ (closure (expDistDomain 2)) x)
      atTop (closure (expDistDomain 2)) := by
  have hΩ := isPaperDomain_expDistDomain (d := 2)
  have hPuu := tendstoUniformlyOn_bpUU_chebDuu hφ
  have hPvv := tendstoUniformlyOn_bpVV_chebDvv hφ
  have hPuv := tendstoUniformlyOn_bpUV_chebDvu hφ
  rw [Metric.tendstoUniformlyOn_iff] at hPuu hPvv hPuv ⊢
  intro η hη
  filter_upwards [hPuu (η / 2) (half_pos hη), hPvv (η / 2) (half_pos hη),
    hPuv (η / 2) (half_pos hη), eventually_ge_atTop 2] with N hPuuN hPvvN hPuvN hN2 x hx
  let B : EuclideanSpace ℝ (Fin 2) → ℝ :=
    fun y ↦ bp0 (chebF φ) N (chebMapSigma y).1 (chebMapSigma y).2
  let e0 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single (0 : Fin 2) 1
  let e1 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single (1 : Fin 2) 1
  rw [dist_eq_norm, norm_sub_rev]
  have hfd2_eq : iteratedFDerivWithin ℝ 2 B (closure (expDistDomain 2)) x =
      iteratedFDeriv ℝ 2 B x :=
    iteratedFDerivWithin_eq_iteratedFDeriv hΩ.uniqueDiffOn_closure
      ((contDiff_bp0 (chebF φ) N).of_le le_top |>.contDiffAt) hx
  rw [hfd2_eq]
  obtain ⟨h00, h01, h10, h11⟩ := fderiv2_bp0 (chebF φ) hN2 x
  have hb00 : |iteratedFDerivWithin ℝ 2 φ (closure (expDistDomain 2)) x ![e0, e0] -
      iteratedFDeriv ℝ 2 B x ![e0, e0]| < η / 4 := by
    rw [h00]
    have heq : iteratedFDerivWithin ℝ 2 φ (closure (expDistDomain 2)) x ![e0, e0] =
        (1 / 4) * chebDuu φ (chebMapSigma x).1 (chebMapSigma x).2 := by
      dsimp [chebDuu]; rw [chebTau_chebMapSigma]; ring
    rw [heq, ← mul_sub, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)]
    have h1 := hPuuN (chebMapSigma x) (chebMapSigma_mapsTo_unitSq hx)
    rw [Real.dist_eq] at h1; linarith
  have hb11 : |iteratedFDerivWithin ℝ 2 φ (closure (expDistDomain 2)) x ![e1, e1] -
      iteratedFDeriv ℝ 2 B x ![e1, e1]| < η / 4 := by
    rw [h11]
    have heq : iteratedFDerivWithin ℝ 2 φ (closure (expDistDomain 2)) x ![e1, e1] =
        (1 / 4) * chebDvv φ (chebMapSigma x).1 (chebMapSigma x).2 := by
      dsimp [chebDvv]; rw [chebTau_chebMapSigma]; ring
    rw [heq, ← mul_sub, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)]
    have h1 := hPvvN (chebMapSigma x) (chebMapSigma_mapsTo_unitSq hx)
    rw [Real.dist_eq] at h1; linarith
  have hb10 : |iteratedFDerivWithin ℝ 2 φ (closure (expDistDomain 2)) x ![e1, e0] -
      iteratedFDeriv ℝ 2 B x ![e1, e0]| < η / 4 := by
    rw [h10]
    have heq : iteratedFDerivWithin ℝ 2 φ (closure (expDistDomain 2)) x ![e1, e0] =
        (1 / 4) * chebDvu φ (chebMapSigma x).1 (chebMapSigma x).2 := by
      dsimp [chebDvu]; rw [chebTau_chebMapSigma]; ring
    rw [heq, ← mul_sub, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)]
    have h1 := hPuvN (chebMapSigma x) (chebMapSigma_mapsTo_unitSq hx)
    rw [Real.dist_eq] at h1; linarith
  have hb01 : |iteratedFDerivWithin ℝ 2 φ (closure (expDistDomain 2)) x ![e0, e1] -
      iteratedFDeriv ℝ 2 B x ![e0, e1]| < η / 4 := by
    rw [h01]
    have heq : iteratedFDerivWithin ℝ 2 φ (closure (expDistDomain 2)) x ![e0, e1] =
        (1 / 4) * chebDvu φ (chebMapSigma x).1 (chebMapSigma x).2 := by
      have hsym := chebDuv_eq_chebDvu hφ (chebMapSigma_mapsTo_unitSq hx)
      dsimp [chebDuv] at hsym; rw [chebTau_chebMapSigma] at hsym
      dsimp only [e0, e1]; linarith
    rw [heq, ← mul_sub, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)]
    have h1 := hPuvN (chebMapSigma x) (chebMapSigma_mapsTo_unitSq hx)
    rw [Real.dist_eq] at h1; linarith
  have hop := opNorm_cmmap2_fin_two_le
    (iteratedFDerivWithin ℝ 2 φ (closure (expDistDomain 2)) x - iteratedFDeriv ℝ 2 B x)
  rw [norm_sub_rev] at hop
  dsimp only [e0, e1] at hb00 hb11 hb10 hb01
  simp only [sub_apply] at hop
  linarith

/-- **Section 5.2 (`subsec:setting`, line 1460)**: the bivariate tensor-product Chebyshev setting
`chebyshevTensorSetting m` is universal (`IsUniversalSettingSeq`) on
`expDistDomain 2 = (-1, 1)^2`. -/
theorem isUniversalSettingSeq_chebyshevTensorSetting :
    IsUniversalSettingSeq chebyshevTensorSetting := by
  intro φ hφ
  have hΩ := isPaperDomain_expDistDomain (d := 2)
  let B : ℕ → EuclideanSpace ℝ (Fin 2) → ℝ :=
    fun N x ↦ bp0 (chebF φ) N (chebMapSigma x).1 (chebMapSigma x).2
  have hB0_unif := tendstoUniformlyOn_bp0_chebF hφ
  have hB1_unif := tendstoUniformlyOn_chebB_c1 hφ
  have hB2_unif := tendstoUniformlyOn_chebB_c2 hφ
  choose θ_raw hθ_raw using fun m : ℕ ↦
    exists_chebyshevTensor_eq_bernstein (m / 2)
      (fun i j ↦ chebF φ ((i : ℝ) / ((m / 2 : ℕ) : ℝ)) ((j : ℝ) / ((m / 2 : ℕ) : ℝ)))
      (m := m) (by omega)
  have hhalf : Tendsto (fun m : ℕ ↦ m / 2) atTop atTop :=
    tendsto_atTop.2 fun b ↦ eventually_atTop.2 ⟨2 * b, fun m hm ↦ by omega⟩
  have hB_eq : ∀ m y, (chebyshevTensorSetting m).ξ (θ_raw m) y = B (m / 2) y := fun m y ↦ by
    simpa only [B, bp0, chebMapSigma] using hθ_raw m y
  refine ⟨θ_raw, fun k hk ↦ ?_⟩
  rcases k with _ | _ | _ | k
  · rw [Metric.tendstoUniformlyOn_iff] at hB0_unif ⊢
    intro η hη
    filter_upwards [hhalf.eventually (hB0_unif η hη)] with m hm x hx
    let e0 := continuousMultilinearCurryFin0 ℝ (EuclideanSpace ℝ (Fin 2)) ℝ
    have hdist : dist (iteratedFDerivWithin ℝ 0 φ (closure (expDistDomain 2)) x)
        (iteratedFDerivWithin ℝ 0 ((chebyshevTensorSetting m).ξ (θ_raw m))
          (closure (expDistDomain 2)) x) =
        dist (φ x) (B (m / 2) x) := by
      rw [dist_eq_norm, dist_eq_norm, ← LinearIsometryEquiv.norm_map e0, map_sub]
      simp [e0, iteratedFDerivWithin_zero_apply, hB_eq m x]
    rw [hdist]
    exact hm x hx
  · rw [Metric.tendstoUniformlyOn_iff] at hB1_unif ⊢
    intro η hη
    filter_upwards [hhalf.eventually (hB1_unif η hη)] with m hm x hx
    have hu := hΩ.uniqueDiffOn_closure x hx
    rw [dist_iteratedFDerivWithin_one φ ((chebyshevTensorSetting m).ξ (θ_raw m)) hu hu,
      fderivWithin_congr (fun y _ ↦ hB_eq m y) (hB_eq m x)]
    exact hm x hx
  · rw [Metric.tendstoUniformlyOn_iff] at hB2_unif ⊢
    intro η hη
    filter_upwards [hhalf.eventually (hB2_unif η hη)] with m hm x hx
    rw [iteratedFDerivWithin_congr (fun y _ ↦ hB_eq m y) hx 2]
    exact hm x hx
  · omega

end Papers.arxiv_2602_07770
