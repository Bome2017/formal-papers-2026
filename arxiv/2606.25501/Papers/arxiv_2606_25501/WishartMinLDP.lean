module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mihailo Stojnic, "An RDT based approach to
   large deviations of Wishart and Wigner matrices spectral edges", arXiv:2606.25501,
   https://arxiv.org/abs/2606.25501v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_25501.RateFunctions
public import Papers.arxiv_2606_25501.SphereComparison
public import Papers.arxiv_2606_25501.CoulombGasAgreement
public import Papers.arxiv_2606_25501.WishartMaxLDP

import Mathlib.MeasureTheory.Integral.Bochner.Basic
import TauCeti.Analysis.Normed.Group.Cover
import TauCeti.MeasureTheory.Integral.Pi

/-!
# Wishart Minimal Singular Value Expectation and Large Deviation Upper Bound

Under standard Lean axioms, this module formalizes the Random Duality Theory (RDT) expectation
and large-deviation upper bounds for `xiMinusSph m n A` under `stdGaussianMatrix m n`.

## Main declarations

* `xiMinusSph_net_sandwich`, `wishartMin_expectation_ge`, `liminf_expectation_xiMinusSph_ge`:
  symmetric `η`-net sandwich and finite/asymptotic expectation lower bounds.
* `pow_gaussianReal_Ioo_le_stdGaussianMatrix_xiMinusSph_Iic`,
  `stdGaussianMatrix_xiMinusSph_Iic_pos`: column-cube exponential lower bound and positivity.
* `wishartMin_net_mgf_le`, `limsup_inv_mul_log_prob_xiMinusSph_le_phiWishartMin`:
  truncated Gordon MGF comparison and variational Chernoff bound.
* `wishartMin_ldp_upper_bound`, `wishartMin_ldp_coulomb`, `table2_wishartMin_enclosures`:
  lower-edge LDP (`1 < α`, `0 < u`), Coulomb gas agreement (`0 < u ≤ √α - 1`), and `< 1e-4`
  rational enclosures at `α = 4`, `u ∈ {0.2, 0.5, 0.8}`.

## Source correspondence

* Stojnic, M. (2026), *An RDT based approach to large deviations of Wishart and Wigner matrices
  spectral edges*, `arXiv:2606.25501`:
  - Section 2.2 (`(eq:minmt5a1)`): `wishartMin_expectation_ge`, `liminf_expectation_xiMinusSph_ge`.
  - Section 2.2 (`(eq:minmr1)`–`(eq:minmr9)`, `(eq:minldpeq2)`–`(eq:minldpeq6)`):
    `wishartMin_net_mgf_le`, `limsup_inv_mul_log_prob_xiMinusSph_le_phiWishartMin`.
  - Section 2.2 (Theorem 4, `(eq:minthm1eq1)`, `(eq:minthm1eq2)`):
    `wishartMin_ldp_upper_bound`.
  - Section 2.3.2 (Table 2): `wishartMin_ldp_coulomb`,
    `table2_wishartMin_enclosures`.

## Formalization Notes

* Theorem 4 (`\label{thm:thm2}`, `(eq:minthm1eq2)`) omits `0 < u` in `min_{c_3 ≥ 0} \phi_l(u)`;
  by `not_bddBelow_phiWishartMin_of_nonpos` (`RateFunctions.lean`), `phiWishartMin α u c3 → -∞`
  for `1 < α` and `u ≤ 0`, so `limsup_inv_mul_log_prob_xiMinusSph_le_phiWishartMin` and
  `wishartMin_ldp_upper_bound` require `0 < u`.
* Theorem 5 states only diagonal equality `𝔼(X_{ii}²) = 𝔼(Y_{ii}²)`
  instead of full entrywise equality; see `counterexample_thm_minGordonpos1_diag_only`.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set TauCeti TauCeti.Probability
open scoped BigOperators ENNReal Matrix NNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2606_25501

/-! ### 1. Symmetric net discretization and expectation lower bounds -/

section ExpectationBounds

private lemma inv_add_three_bounds (k : ℕ) :
    let η : ℝ≥0 := ⟨((k : ℝ) + 3)⁻¹, by positivity⟩
    0 < η ∧ η < (1 / 2 : ℝ≥0) ∧ 0 < 1 - (η : ℝ) := by
  intro η; have h1 : η < (1 / 2 : ℝ≥0) := by
    change ((k : ℝ) + 3)⁻¹ < (1 / 2 : ℝ)
    rw [inv_lt_comm₀ (by positivity) (by positivity)]; linarith
  exact ⟨by change (0 : ℝ) < ((k : ℝ) + 3)⁻¹; positivity, h1,
    by linarith [show (η : ℝ) < 1 / 2 from h1]⟩

private lemma tendsto_inv_add_three : Tendsto (fun k : ℕ ↦ ((k : ℝ) + 3)⁻¹) atTop (𝓝 0) :=
  tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)

private lemma eventually_pos_m_and_n {m : ℕ → ℕ} {α : ℝ} (hα : 0 < α)
    (hm : Tendsto (fun n : ℕ ↦ (m n : ℝ) / n) atTop (𝓝 α)) :
    ∀ᶠ n : ℕ in atTop, 0 < m n ∧ 0 < n := by
  filter_upwards [eventually_gt_atTop 0, hm (Ioi_mem_nhds hα)] with n hn hdiv
  have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hmR : (0 : ℝ) < m n := by rcases div_pos_iff.mp hdiv with ⟨h1, _⟩ | ⟨_, h2⟩ <;> linarith
  exact ⟨Nat.cast_pos.mp hmR, hn⟩

private lemma integrable_xiMinusSph {m n : ℕ} (hn : 0 < n) :
    Integrable (xiMinusSph m n) (stdGaussianMatrix m n) := by
  refine ((integrable_opNorm_stdGaussianMatrix m n).const_mul (√(n : ℝ))⁻¹).mono'
    (continuous_xiMinusSph m n).aestronglyMeasurable (ae_of_all _ fun A ↦ ?_)
  rw [Real.norm_of_nonneg (xiMinusSph_nonneg m n A), ← xiPlusSph_def]
  exact xiMinusSph_le_xiPlusSph hn A

private lemma net_setup_min {m n : ℕ}
    {U : Finset (EuclideanSpace ℝ (Fin n))} {V : Finset (EuclideanSpace ℝ (Fin m))}
    (hU_sub : (U : Set (EuclideanSpace ℝ (Fin n))) ⊆ Metric.sphere 0 1) (hU_ne : U.Nonempty)
    (hV_sub : (V : Set (EuclideanSpace ℝ (Fin m))) ⊆ Metric.sphere 0 1) (hV_ne : V.Nonempty)
    [Nonempty ↥U] [Nonempty ↥V] :
    let c : ↥U → ↥V → Fin m × Fin n → ℝ := fun x y q ↦ y.1 q.1 * x.1 q.2
    let u : ↥U → ↥V → Fin m ⊕ Fin n → ℝ :=
      fun x y ↦ Sum.elim (fun i ↦ y.1 i) (fun j ↦ -(x.1 j))
    (∀ x y, ∑ a, u x y a ^ 2 = ∑ q, c x y q ^ 2 + 1) ∧
      (∀ x y₁ y₂, ∑ q, c x y₁ q * c x y₂ q + 1 ≤ ∑ a, u x y₁ a * u x y₂ a) ∧
      (∀ x₁ x₂ y₁ y₂, x₁ ≠ x₂ → ∑ a, u x₁ y₁ a * u x₂ y₂ a ≤ ∑ q, c x₁ y₁ q * c x₂ y₂ q + 1) ∧
      (∀ A : Matrix (Fin m) (Fin n) ℝ,
        (U.inf' hU_ne fun x ↦ V.sup' hV_ne fun y ↦ ⟪y, A.toEuclideanLin x⟫) =
          Finset.univ.inf' Finset.univ_nonempty fun x : ↥U ↦
            Finset.univ.sup' Finset.univ_nonempty fun y : ↥V ↦ ∑ q, c x y q * A q.1 q.2) ∧
      Continuous (fun A : Matrix (Fin m) (Fin n) ℝ ↦
        U.inf' hU_ne fun x ↦ V.sup' hV_ne fun y ↦ ⟪y, A.toEuclideanLin x⟫) ∧
      (∀ (g : Fin m ⊕ Fin n → ℝ) (x : ↥U) (y : ↥V), |∑ a, u x y a * g a| ≤
        √(∑ i : Fin m, g (.inl i) ^ 2) + √(∑ j : Fin n, g (.inr j) ^ 2)) := by
  intro c u
  have hx : ∀ x : ↥U, ‖x.1‖ = 1 := fun x ↦ by simpa [dist_zero_right] using hU_sub x.2
  have hy : ∀ y : ↥V, ‖y.1‖ = 1 := fun y ↦ by simpa [dist_zero_right] using hV_sub y.2
  have hdu : ∀ x₁ x₂ : ↥U, ∀ y₁ y₂ : ↥V,
      ∑ a, u x₁ y₁ a * u x₂ y₂ a = ⟪y₁.1, y₂.1⟫ + ⟪x₁.1, x₂.1⟫ := fun _ _ _ _ ↦ by
    rw [Fintype.sum_sum_type]
    simp only [u, Sum.elim_inl, Sum.elim_inr, neg_mul, mul_neg, neg_neg,
      ← inner_euclideanSpace_eq_sum]
  have hdc : ∀ x₁ x₂ : ↥U, ∀ y₁ y₂ : ↥V,
      ∑ q, c x₁ y₁ q * c x₂ y₂ q + 1 = ⟪x₁.1, x₂.1⟫ * ⟪y₁.1, y₂.1⟫ + 1 := fun x₁ x₂ y₁ y₂ ↦ by
    rw [Fintype.sum_prod_type]
    have hmul : (∑ i : Fin m, ∑ j : Fin n, (y₁.1 i * x₁.1 j) * (y₂.1 i * x₂.1 j)) =
        (∑ i : Fin m, y₁.1 i * y₂.1 i) * (∑ j : Fin n, x₁.1 j * x₂.1 j) := by
      rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hmul, ← inner_euclideanSpace_eq_sum y₁.1 y₂.1, ← inner_euclideanSpace_eq_sum x₁.1 x₂.1,
      mul_comm]
  refine ⟨fun x y ↦ ?_, fun x y₁ y₂ ↦ ?_, fun x₁ x₂ y₁ y₂ _ ↦ ?_,
      fun A ↦ le_antisymm ?_ ?_, ?_, fun g x y ↦ ?_⟩
  · simp_rw [sq]; rw [hdu, hdc, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq,
      hx x, hy y]; ring
  · rw [hdc, hdu]; exact (wishart_cov_same_row_eq (hx x) y₁.1 y₂.1).le
  · rw [hdu, hdc]; exact wishart_cov_sub_nonneg (hx x₁) (hx x₂) (hy y₁) (hy y₂)
  · refine Finset.le_inf' _ _ fun x _ ↦ Finset.inf'_le_of_le _ x.2 (Finset.sup'_le _ _ fun y h ↦ ?_)
    rw [inner_toEuclideanLin_eq_sum]
    exact Finset.le_sup' (fun y' : ↥V ↦ ∑ q, c x y' q * A q.1 q.2) (Finset.mem_univ ⟨y, h⟩)
  · refine Finset.le_inf' _ _ fun x h ↦ Finset.inf'_le_of_le _ (Finset.mem_univ ⟨x, h⟩)
      (Finset.sup'_le _ _ fun y _ ↦ ?_)
    rw [← inner_toEuclideanLin_eq_sum]
    exact Finset.le_sup' (fun y' : EuclideanSpace ℝ (Fin m) ↦ ⟪y', A.toEuclideanLin x⟫) y.2
  · refine Continuous.finset_inf'_apply hU_ne fun x _ ↦
      Continuous.finset_sup'_apply hV_ne fun y _ ↦ LinearMap.continuous_of_finiteDimensional
        ({ toFun := fun A ↦ ⟪y, A.toEuclideanLin x⟫
           map_add' := fun A B ↦ by simp [map_add, inner_add_right]
           map_smul' := fun c A ↦ by simp [map_smul, inner_smul_right] } :
          Matrix (Fin m) (Fin n) ℝ →ₗ[ℝ] ℝ)
  · rw [Fintype.sum_sum_type]
    simp only [u, Sum.elim_inl, Sum.elim_inr, neg_mul, Finset.sum_neg_distrib]
    exact (abs_add_le _ _).trans (add_le_add (abs_sum_mul_le_sqrt_sum_sq (hy y) _)
      (by rw [abs_neg]; exact abs_sum_mul_le_sqrt_sum_sq (hx x) _))

private lemma net_chi_lower_witness {m n : ℕ} {η : ℝ≥0}
    {U : Finset (EuclideanSpace ℝ (Fin n))} {V : Finset (EuclideanSpace ℝ (Fin m))}
    (hU_sub : (U : Set (EuclideanSpace ℝ (Fin n))) ⊆ Metric.sphere 0 1)
    (hV_cov : Metric.IsCover η (Metric.sphere (0 : EuclideanSpace ℝ (Fin m)) 1) V)
    (hV_ne : V.Nonempty) (g : Fin m ⊕ Fin n → ℝ) (x : ↥U) :
    ∃ y ∈ V, (1 - (η : ℝ)) * √(∑ i : Fin m, g (.inl i) ^ 2) - √(∑ j : Fin n, g (.inr j) ^ 2) ≤
      ∑ a : Fin m ⊕ Fin n, Sum.elim (fun i ↦ y i) (fun j ↦ -(x.1 j)) a * g a := by
  let g₁ : EuclideanSpace ℝ (Fin m) := WithLp.toLp 2 (fun i ↦ g (.inl i))
  obtain ⟨y, hyV, hy_ge⟩ := exists_inner_ge_one_sub_mul_norm hV_ne hV_cov g₁
  have hg₁ : ‖g₁‖ = √(∑ i : Fin m, g (.inl i) ^ 2) := by
    rw [EuclideanSpace.norm_eq]; simp [g₁, Real.norm_eq_abs, sq_abs]
  have hin1 : ⟪y, g₁⟫ = ∑ i : Fin m, y i * g (.inl i) := by rw [inner_euclideanSpace_eq_sum]
  have hx : ‖x.1‖ = 1 := by simpa [dist_zero_right] using hU_sub x.2
  have hin2 := (le_abs_self _).trans (abs_sum_mul_le_sqrt_sum_sq hx fun j ↦ g (.inr j))
  have hsum : ∑ a : Fin m ⊕ Fin n, Sum.elim (fun i ↦ y i) (fun j ↦ -(x.1 j)) a * g a =
      (∑ i : Fin m, y i * g (.inl i)) - ∑ j : Fin n, x.1 j * g (.inr j) := by
    rw [Fintype.sum_sum_type]; simp [sub_eq_add_neg]
  rw [hg₁, hin1] at hy_ge; exact ⟨y, hyV, by linarith⟩

/-- Symmetric `η`-net min-max sandwich for `√n * xiMinusSph m n A` when `η < 1 / 2`. -/
theorem xiMinusSph_net_sandwich {m n : ℕ} (hn : 0 < n) {η : ℝ≥0} (hη : η < (1 / 2 : ℝ≥0))
    {U : Finset (EuclideanSpace ℝ (Fin n))} {V : Finset (EuclideanSpace ℝ (Fin m))}
    (hU_sub : (U : Set (EuclideanSpace ℝ (Fin n))) ⊆ Metric.sphere 0 1)
    (hU_cov : Metric.IsCover η (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) U)
    (hU_ne : U.Nonempty)
    (hV_sub : (V : Set (EuclideanSpace ℝ (Fin m))) ⊆ Metric.sphere 0 1)
    (hV_cov : Metric.IsCover η (Metric.sphere (0 : EuclideanSpace ℝ (Fin m)) 1) V)
    (hV_ne : V.Nonempty) (A : Matrix (Fin m) (Fin n) ℝ) :
    let F := U.inf' hU_ne fun x ↦ V.sup' hV_ne fun y ↦ ⟪y, A.toEuclideanLin x⟫
    (1 - (η : ℝ)) * (√(n : ℝ) * xiMinusSph m n A) ≤ F ∧
      F ≤ √(n : ℝ) * xiMinusSph m n A + (η : ℝ) * ‖A.toEuclideanLin.toContinuousLinearMap‖ := by
  intro F; let T := A.toEuclideanLin.toContinuousLinearMap
  let S : Set ℝ := {r : ℝ | ∃ x : EuclideanSpace ℝ (Fin n), ‖x‖ = 1 ∧ ‖A.toEuclideanLin x‖ = r}
  have hS_ne : S.Nonempty := ⟨‖A.toEuclideanLin (EuclideanSpace.single ⟨0, hn⟩ 1)‖,
    EuclideanSpace.single ⟨0, hn⟩ 1, by simp, rfl⟩
  have hS_bdd : BddBelow S := ⟨0, by rintro r ⟨x, _, rfl⟩; exact norm_nonneg _⟩
  have hsn : √(n : ℝ) * xiMinusSph m n A = sInf S := by
    rw [xiMinusSph_eq_sInf_norm hn A, ← mul_assoc,
      mul_inv_cancel₀ (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)).ne', one_mul]
  have hη1 : 0 ≤ 1 - (η : ℝ) := by linarith [show (η : ℝ) < 1 / 2 from hη]
  rw [hsn]; refine ⟨Finset.le_inf' hU_ne _ fun x hx ↦ ?_, ?_⟩
  · have hx_norm : ‖x‖ = 1 := by simpa [dist_zero_right] using hU_sub hx
    obtain ⟨y, hy, hy_ge⟩ := exists_inner_ge_one_sub_mul_norm hV_ne hV_cov (A.toEuclideanLin x)
    exact (mul_le_mul_of_nonneg_left (csInf_le hS_bdd ⟨x, hx_norm, rfl⟩) hη1).trans
      (hy_ge.trans (Finset.le_sup' (fun y' ↦ ⟪y', A.toEuclideanLin x⟫) hy))
  · rw [← sub_le_iff_le_add]; refine le_csInf hS_ne ?_; rintro r ⟨x₀, hx₀, rfl⟩
    obtain ⟨x, hxU, hx_dist⟩ := hU_cov.exists_norm_sub_le (by simpa [dist_zero_right] using hx₀)
    have hsup : (V.sup' hV_ne fun y ↦ ⟪y, A.toEuclideanLin x⟫) ≤
        ‖A.toEuclideanLin x₀‖ + (η : ℝ) * ‖T‖ := by
      refine Finset.sup'_le hV_ne _ fun y hyV ↦ ?_
      have hy_norm : ‖y‖ = 1 := by simpa [dist_zero_right] using hV_sub hyV
      have hdecomp : ⟪y, A.toEuclideanLin x⟫ = ⟪y, A.toEuclideanLin x₀⟫ + ⟪y, T (x - x₀)⟫ := by
        change ⟪y, A.toEuclideanLin x⟫ = ⟪y, A.toEuclideanLin x₀⟫ + ⟪y, A.toEuclideanLin (x - x₀)⟫
        rw [map_sub, inner_sub_right]; ring
      have h1 : ⟪y, A.toEuclideanLin x₀⟫ ≤ ‖A.toEuclideanLin x₀‖ := by
        simpa [hy_norm] using real_inner_le_norm y (A.toEuclideanLin x₀)
      have hb1 : ⟪y, T (x - x₀)⟫ ≤ ‖y‖ * ‖T (x - x₀)‖ := real_inner_le_norm y _
      have hb3 : ‖x - x₀‖ ≤ (η : ℝ) := by simpa [norm_sub_rev] using hx_dist
      rw [hy_norm, one_mul] at hb1
      have h2 : ⟪y, T (x - x₀)⟫ ≤ (η : ℝ) * ‖T‖ :=
        (hb1.trans (T.le_opNorm _)).trans
          ((mul_le_mul_of_nonneg_left hb3 (norm_nonneg T)).trans_eq (mul_comm _ _))
      linarith
    linarith [Finset.inf'_le (fun x' ↦ V.sup' hV_ne fun y ↦ ⟪y, A.toEuclideanLin x'⟫) hxU]

/-- Non-asymptotic expectation lower bound for the scaled minimal singular value of a standard
Gaussian `m × n` matrix (`0 < n`, `n ≤ m`). -/
theorem wishartMin_expectation_ge {m n : ℕ} (hn : 0 < n) (hnm : n ≤ m) :
    (√(m : ℝ) - √(n : ℝ)) / √(n : ℝ) ≤
      ∫ A : Matrix (Fin m) (Fin n) ℝ, xiMinusSph m n A ∂(stdGaussianMatrix m n) := by
  have hm : 0 < m := hn.trans_le hnm
  let E : ℝ := ∫ A : Matrix (Fin m) (Fin n) ℝ, xiMinusSph m n A ∂(stdGaussianMatrix m n)
  let O : ℝ := ∫ A : Matrix (Fin m) (Fin n) ℝ,
    ‖A.toEuclideanLin.toContinuousLinearMap‖ ∂(stdGaussianMatrix m n)
  let Im : ℝ := ∫ g₁ : Fin m → ℝ, √(∑ i, g₁ i ^ 2) ∂(Measure.pi fun _ : Fin m ↦ gaussianReal 0 1)
  let In : ℝ := ∫ g₂ : Fin n → ℝ, √(∑ j, g₂ j ^ 2) ∂(Measure.pi fun _ : Fin n ↦ gaussianReal 0 1)
  have hstep : ∀ k : ℕ, (1 - ((k : ℝ) + 3)⁻¹) * Im - In ≤
      √(n : ℝ) * E + ((k : ℝ) + 3)⁻¹ * O := fun k ↦ by
    let η : ℝ≥0 := ⟨((k : ℝ) + 3)⁻¹, by positivity⟩
    obtain ⟨hη0, hη, h1η⟩ := inv_add_three_bounds k
    obtain ⟨U, hU_sub, hU_cov, hU_ne, _⟩ := exists_symm_finset_isCover_sphere hn hη0
    obtain ⟨V, hV_sub, hV_cov, hV_ne, _⟩ := exists_symm_finset_isCover_sphere hm hη0
    let ⟨x₀, hx₀⟩ := hU_ne; let ⟨y₀, hy₀⟩ := hV_ne
    let _ : Nonempty ↥U := ⟨⟨x₀, hx₀⟩⟩; let _ : Nonempty ↥V := ⟨⟨y₀, hy₀⟩⟩
    let c : ↥U → ↥V → Fin m × Fin n → ℝ := fun x y q ↦ y.1 q.1 * x.1 q.2
    let u : ↥U → ↥V → Fin m ⊕ Fin n → ℝ :=
      fun x y ↦ Sum.elim (fun i ↦ y.1 i) (fun j ↦ -(x.1 j))
    let F : Matrix (Fin m) (Fin n) ℝ → ℝ :=
      fun A ↦ U.inf' hU_ne fun x ↦ V.sup' hV_ne fun y ↦ ⟪y, A.toEuclideanLin x⟫
    obtain ⟨hdiag, hsame, hdiff, hF_eq, hF_cont, hU_abs⟩ :=
      net_setup_min hU_sub hU_ne hV_sub hV_ne
    have hF_sand := xiMinusSph_net_sandwich hn hη hU_sub hU_cov hU_ne hV_sub hV_cov hV_ne
    have hF_int : Integrable F (stdGaussianMatrix m n) := by
      refine (integrable_opNorm_stdGaussianMatrix m n |>.const_mul (1 + (η : ℝ))).mono'
        hF_cont.aestronglyMeasurable (ae_of_all _ fun A ↦ ?_)
      have hnn : 0 ≤ F A := (mul_nonneg h1η.le (mul_nonneg (Real.sqrt_nonneg _)
        (xiMinusSph_nonneg m n A))).trans (hF_sand A).1
      have hsqrt : √(n : ℝ) * xiMinusSph m n A ≤ ‖A.toEuclideanLin.toContinuousLinearMap‖ := by
        have := mul_le_mul_of_nonneg_left (xiMinusSph_le_xiPlusSph hn A) (Real.sqrt_nonneg n)
        rwa [xiPlusSph_def, ← mul_assoc,
          mul_inv_cancel₀ (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)).ne', one_mul] at this
      rw [Real.norm_of_nonneg hnn]; linarith [(hF_sand A).2]
    let Φ : (Fin m ⊕ Fin n → ℝ) → ℝ :=
      fun g ↦ (1 - (η : ℝ)) * √(∑ i : Fin m, g (.inl i) ^ 2) + -√(∑ j : Fin n, g (.inr j) ^ 2)
    have hΦ_int : Integrable Φ (Measure.pi fun _ : Fin m ⊕ Fin n ↦ gaussianReal 0 1) :=
      integrable_sum_chi_add Φ ((continuous_const.mul (Real.continuous_sqrt.comp (by fun_prop))).add
        (Real.continuous_sqrt.comp (by fun_prop)).neg) fun z ↦ by
        refine (abs_add_le _ _).trans (add_le_add ?_
          (by rw [abs_neg, abs_of_nonneg (sqrt_nonneg _)]))
        rw [abs_mul, abs_of_nonneg h1η.le, abs_of_nonneg (Real.sqrt_nonneg _)]
        exact mul_le_of_le_one_left (Real.sqrt_nonneg _) (by linarith [η.coe_nonneg])
    have hU_int : Integrable (fun g : Fin m ⊕ Fin n → ℝ ↦
        Finset.univ.inf' Finset.univ_nonempty fun x : ↥U ↦
          Finset.univ.sup' Finset.univ_nonempty fun y : ↥V ↦ ∑ a, u x y a * g a)
        (Measure.pi fun _ : Fin m ⊕ Fin n ↦ gaussianReal 0 1) :=
      integrable_sum_chi_add _ (Continuous.finset_inf'_apply _ fun x _ ↦
        Continuous.finset_sup'_apply _ fun y _ ↦ by fun_prop) fun g ↦ by
        obtain ⟨x, _, hx_eq⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
          (fun x : ↥U ↦ Finset.univ.sup' Finset.univ_nonempty fun y : ↥V ↦ ∑ a, u x y a * g a)
        obtain ⟨y, _, hy_eq⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
          (fun y : ↥V ↦ ∑ a, u x y a * g a)
        rw [hx_eq, hy_eq]; exact hU_abs g x y
    have hΦ_le : ∀ g : Fin m ⊕ Fin n → ℝ, Φ g ≤ Finset.univ.inf' Finset.univ_nonempty
        fun x : ↥U ↦ Finset.univ.sup' Finset.univ_nonempty fun y : ↥V ↦ ∑ a, u x y a * g a :=
      fun g ↦ Finset.le_inf' _ _ fun x _ ↦ by
        obtain ⟨y, hyV, hy_ge⟩ := net_chi_lower_witness hU_sub hV_cov hV_ne g x
        have h1 : Φ g ≤ ∑ a, u x ⟨y, hyV⟩ a * g a := by dsimp only [Φ]; linarith
        exact h1.trans (Finset.le_sup' (fun y' : ↥V ↦ ∑ a, u x y' a * g a)
          (Finset.mem_univ ⟨y, hyV⟩))
    have hgordon := matrixNetGordon_integral_ge c u hdiag hsame hdiff F hF_eq hF_int hΦ_int
      hU_int hΦ_le
    have hΦ_eq : ∫ g, Φ g ∂(Measure.pi fun _ : Fin m ⊕ Fin n ↦ gaussianReal 0 1) =
        (1 - (η : ℝ)) * Im - In := by
      have hsplit := integral_pi_sum_add
        (fun x : Fin m → ℝ ↦ (1 - (η : ℝ)) * √(∑ i : Fin m, x i ^ 2))
        (fun y : Fin n → ℝ ↦ -√(∑ j : Fin n, y j ^ 2))
        ((integrable_norm_chi m).const_mul _) (integrable_norm_chi n).neg
      dsimp only [Φ, Im, In] at hsplit ⊢
      rw [hsplit, integral_const_mul, integral_neg, ← sub_eq_add_neg]
    have hF_up : ∫ A, F A ∂(stdGaussianMatrix m n) ≤ √(n : ℝ) * E + (η : ℝ) * O := by
      have hint_rhs := ((integrable_xiMinusSph hn).const_mul (√(n : ℝ))).add
        ((integrable_opNorm_stdGaussianMatrix m n).const_mul (η : ℝ))
      calc ∫ A, F A ∂(stdGaussianMatrix m n)
          ≤ ∫ A, (√(n : ℝ) * xiMinusSph m n A +
              (η : ℝ) * ‖A.toEuclideanLin.toContinuousLinearMap‖) ∂(stdGaussianMatrix m n) :=
            integral_mono hF_int hint_rhs fun A ↦ (hF_sand A).2
        _ = √(n : ℝ) * E + (η : ℝ) * O := by
            rw [integral_add ((integrable_xiMinusSph hn).const_mul _)
              ((integrable_opNorm_stdGaussianMatrix m n).const_mul _),
              integral_const_mul, integral_const_mul]
    exact (hΦ_eq ▸ hgordon).trans hF_up
  have hlhs : Tendsto (fun k : ℕ ↦ (1 - ((k : ℝ) + 3)⁻¹) * Im - In) atTop (𝓝 (Im - In)) := by
    simpa using (((tendsto_const_nhds (x := (1 : ℝ))).sub tendsto_inv_add_three).mul_const Im).sub
      tendsto_const_nhds
  have hrhs : Tendsto (fun k : ℕ ↦ √(n : ℝ) * E + ((k : ℝ) + 3)⁻¹ * O)
      atTop (𝓝 (√(n : ℝ) * E)) := by
    simpa using (tendsto_const_nhds (x := √(n : ℝ) * E)).add (tendsto_inv_add_three.mul_const O)
  exact (div_le_iff₀' (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn))).mpr
    ((sqrt_sub_sqrt_le_integral_norm_chi_sub hn hnm).trans
      (le_of_tendsto_of_tendsto hlhs hrhs (Eventually.of_forall hstep)))

/-- Asymptotic expectation lower bound for the Wishart minimal singular value in the proportional
regime `m n / n → α ≥ 1`: `√α - 1 ≤ liminf 𝔼[xiMinusSph (m n) n A]`. -/
theorem liminf_expectation_xiMinusSph_ge {m : ℕ → ℕ} {α : ℝ} (hα : 1 ≤ α)
    (hm : Tendsto (fun n : ℕ ↦ (m n : ℝ) / n) atTop (𝓝 α)) :
    √α - 1 ≤ Filter.liminf (fun n : ℕ ↦
      ∫ A : Matrix (Fin (m n)) (Fin n) ℝ, xiMinusSph (m n) n A ∂(stdGaussianMatrix (m n) n))
      atTop := by
  let E : ℕ → ℝ := fun n ↦
    ∫ A : Matrix (Fin (m n)) (Fin n) ℝ, xiMinusSph (m n) n A ∂(stdGaussianMatrix (m n) n)
  have hα_pos : 0 < α := by linarith
  have hup_ev : ∀ᶠ n : ℕ in atTop, E n ≤ √((m n : ℝ) / n) + 1 := by
    filter_upwards [eventually_pos_m_and_n hα_pos hm] with n ⟨hm_pos, hn_pos⟩
    have hrew : (√(m n : ℝ) + √(n : ℝ)) / √(n : ℝ) = √((m n : ℝ) / n) + 1 := by
      rw [add_div, Real.sqrt_div (Nat.cast_nonneg _),
        div_self (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn_pos)).ne']
    exact (integral_mono (integrable_xiMinusSph hn_pos)
      ((integrable_opNorm_stdGaussianMatrix (m n) n).const_mul _)
      fun A ↦ xiMinusSph_le_xiPlusSph hn_pos A).trans
      ((wishartMax_expectation_le hm_pos hn_pos).trans_eq hrew)
  have hup_tend : Tendsto (fun n : ℕ ↦ √((m n : ℝ) / n) + 1) atTop (𝓝 (√α + 1)) :=
    ((Real.continuous_sqrt.tendsto α).comp hm).add tendsto_const_nhds
  have hcob : atTop.IsCoboundedUnder (· ≥ ·) E := by
    refine (isBoundedUnder_of_eventually_le (a := √α + 2) ?_).isCoboundedUnder_ge
    filter_upwards [hup_ev, hup_tend (Iio_mem_nhds (by linarith : √α + 1 < √α + 2))]
      with n h1 h2
    change √((m n : ℝ) / n) + 1 < √α + 2 at h2; linarith
  rcases hα.eq_or_lt with rfl | hα_gt
  · rw [Real.sqrt_one, sub_self]
    exact le_liminf_of_le hcob (Eventually.of_forall fun n ↦
      integral_nonneg (xiMinusSph_nonneg (m n) n))
  · have hlo_ev : ∀ᶠ n : ℕ in atTop, √((m n : ℝ) / n) - 1 ≤ E n := by
      filter_upwards [eventually_gt_atTop 0, hm (Ioi_mem_nhds hα_gt)] with n hn hdiv
      have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn
      have hrew : (√(m n : ℝ) - √(n : ℝ)) / √(n : ℝ) = √((m n : ℝ) / n) - 1 := by
        rw [sub_div, Real.sqrt_div (Nat.cast_nonneg _), div_self (Real.sqrt_pos.mpr hnR).ne']
      rw [← hrew]; exact wishartMin_expectation_ge hn (Nat.cast_le.mp ((one_lt_div hnR).mp hdiv).le)
    have hlo_tend : Tendsto (fun n : ℕ ↦ √((m n : ℝ) / n) - 1) atTop (𝓝 (√α - 1)) :=
      ((Real.continuous_sqrt.tendsto α).comp hm).sub tendsto_const_nhds
    exact hlo_tend.liminf_eq ▸ liminf_le_liminf hlo_ev hlo_tend.isBoundedUnder_ge hcob

end ExpectationBounds

/-! ### 2. Sublevel positivity, column-cube bound, and Wishart lower-edge LDP -/

section WishartMinLDP

/-- Quantitative column-cube lower bound on `ℙ(xiMinusSph m n A ≤ u)` for `0 < m, 0 < n, 0 < u`. -/
theorem pow_gaussianReal_Ioo_le_stdGaussianMatrix_xiMinusSph_Iic {m n : ℕ} (hm : 0 < m)
    (hn : 0 < n) {u : ℝ} (hu : 0 < u) :
    let r := u * √((n : ℝ) / (m : ℝ))
    ((gaussianReal 0 1).real (Ioo (-r) r)) ^ m ≤
      (stdGaussianMatrix m n).real {A : Matrix (Fin m) (Fin n) ℝ | xiMinusSph m n A ≤ u} := by
  intro r; have hmR : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  let j₀ : Fin n := ⟨0, hn⟩
  let cube : Set (Matrix (Fin m) (Fin n) ℝ) := {A | ∀ i : Fin m, A i j₀ ∈ Ioo (-r) r}
  have hsub : cube ⊆ {A : Matrix (Fin m) (Fin n) ℝ | xiMinusSph m n A ≤ u} := by
    intro A hA; let e₀ : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single j₀ 1
    have hnorm_e₀ : ‖A.toEuclideanLin e₀‖ = √(∑ i : Fin m, (A i j₀) ^ 2) := by
      rw [EuclideanSpace.norm_eq]; congr 1
      exact Finset.sum_congr rfl fun i _ ↦ by simp [e₀, Matrix.toLpLin_apply, sq_abs]
    have hsum_le : ∑ i : Fin m, (A i j₀) ^ 2 ≤ u ^ 2 * (n : ℝ) := by
      have h1 : ∑ i : Fin m, (A i j₀) ^ 2 ≤ (m : ℝ) * r ^ 2 :=
        (Finset.sum_le_sum (g := fun _ ↦ r ^ 2) fun i _ ↦ by
          have hi := hA i; nlinarith [hi.1, hi.2]).trans_eq (by simp)
      have hmr : (m : ℝ) * r ^ 2 = u ^ 2 * (n : ℝ) := by
        dsimp only [r]; rw [mul_pow, Real.sq_sqrt (div_nonneg hnR.le hmR.le)]; field_simp [hmR.ne']
      exact h1.trans_eq hmr
    have hnorm_le : ‖A.toEuclideanLin e₀‖ ≤ u * √(n : ℝ) := by
      rw [hnorm_e₀]
      exact (Real.sqrt_le_sqrt hsum_le).trans_eq
        (by rw [Real.sqrt_mul (sq_nonneg u), Real.sqrt_sq hu.le])
    change xiMinusSph m n A ≤ u; rw [xiMinusSph_eq_sInf_norm hn A]
    have hS_bdd : BddBelow
        {s : ℝ | ∃ x : EuclideanSpace ℝ (Fin n), ‖x‖ = 1 ∧ ‖A.toEuclideanLin x‖ = s} :=
      ⟨0, by rintro s ⟨x, _, rfl⟩; exact norm_nonneg _⟩
    calc (√(n : ℝ))⁻¹ * sInf _ ≤ (√(n : ℝ))⁻¹ * ‖A.toEuclideanLin e₀‖ :=
          mul_le_mul_of_nonneg_left (csInf_le hS_bdd ⟨e₀, by simp [e₀], rfl⟩) (by positivity)
      _ ≤ (√(n : ℝ))⁻¹ * (u * √(n : ℝ)) := mul_le_mul_of_nonneg_left hnorm_le (by positivity)
      _ = u := by field_simp [(Real.sqrt_pos.mpr hnR).ne']
  let cubePi : Set (Fin m × Fin n → ℝ) :=
    Set.univ.pi fun q : Fin m × Fin n ↦ if q.2 = j₀ then Ioo (-r) r else Set.univ
  have hpre : (fun G : Matrix (Fin m) (Fin n) ℝ ↦ fun p : Fin m × Fin n ↦ G p.1 p.2) ⁻¹'
      cubePi = cube := by
    ext A; simp only [cubePi, cube, Set.mem_preimage, Set.mem_univ_pi, Set.mem_ofPred_eq]
    refine ⟨fun h i ↦ by simpa using h (i, j₀), fun h q ↦ ?_⟩
    split_ifs with hq; · rw [hq]; exact h q.1
    · trivial
  have hmeas_cubePi : MeasurableSet cubePi := MeasurableSet.univ_pi fun q ↦ by
    split_ifs <;> [exact measurableSet_Ioo; exact MeasurableSet.univ]
  have hcube_eq :
      (stdGaussianMatrix m n).real cube = ((gaussianReal 0 1).real (Ioo (-r) r)) ^ m := by
    rw [measureReal_def, ← hpre,
      (measurePreserving_entry_stdGaussianMatrix m n).measure_preimage
        hmeas_cubePi.nullMeasurableSet]
    dsimp only [cubePi]; rw [Measure.pi_pi, Fintype.prod_prod_type]
    have hprod : (∏ x : Fin m, ∏ y : Fin n,
        gaussianReal 0 1 (if (x, y).2 = j₀ then Ioo (-r) r else Set.univ)) =
        (gaussianReal 0 1 (Ioo (-r) r)) ^ m := by
      calc (∏ x : Fin m, ∏ y : Fin n,
              gaussianReal 0 1 (if (x, y).2 = j₀ then Ioo (-r) r else Set.univ))
          = ∏ _ : Fin m, gaussianReal 0 1 (Ioo (-r) r) := Finset.prod_congr rfl fun _ _ ↦ by
              dsimp only; rw [Finset.prod_eq_single j₀ (fun j _ hj ↦ by simp [hj])
                (fun hj ↦ absurd (Finset.mem_univ _) hj)]; simp
        _ = (gaussianReal 0 1 (Ioo (-r) r)) ^ m := by simp
    rw [hprod, ENNReal.toReal_pow, ← measureReal_def]
  exact hcube_eq ▸ measureReal_mono hsub (measure_ne_top _ _)

/-- Strict positivity of `ℙ(xiMinusSph m n A ≤ u)` for all `0 < m, 0 < n`, and `0 < u`. -/
theorem stdGaussianMatrix_xiMinusSph_Iic_pos {m n : ℕ} (hm : 0 < m) (hn : 0 < n) {u : ℝ}
    (hu : 0 < u) :
    0 < (stdGaussianMatrix m n).real {A : Matrix (Fin m) (Fin n) ℝ | xiMinusSph m n A ≤ u} := by
  let r : ℝ := u * √((n : ℝ) / (m : ℝ))
  have hr_pos : 0 < r := by
    have hmR : (0 : ℝ) < m := Nat.cast_pos.mpr hm; have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    positivity
  have hIoo_pos : 0 < (gaussianReal 0 1).real (Ioo (-r) r) := by
    rw [measureReal_def]
    exact ENNReal.toReal_pos (gaussianReal_Ioo_pos (by linarith)).ne' (measure_ne_top _ _)
  exact (pow_pos hIoo_pos m).trans_le
    (pow_gaussianReal_Ioo_le_stdGaussianMatrix_xiMinusSph_Iic hm hn hu)

private lemma isCoboundedUnder_inv_mul_log_prob_xiMinusSph {m : ℕ → ℕ} {α : ℝ} (hα : 0 < α)
    (hm : Tendsto (fun n : ℕ ↦ (m n : ℝ) / n) atTop (𝓝 α)) {u : ℝ} (hu : 0 < u) :
    atTop.IsCoboundedUnder (· ≤ ·) (fun n : ℕ ↦ (n : ℝ)⁻¹ * Real.log
      ((stdGaussianMatrix (m n) n).real
        {A : Matrix (Fin (m n)) (Fin n) ℝ | xiMinusSph (m n) n A ≤ u})) := by
  let r₀ : ℝ := u / (2 * √α); have hr₀_pos : 0 < r₀ := by positivity
  let p₀ : ℝ := (gaussianReal 0 1).real (Ioo (-r₀) r₀)
  have hp₀_pos : 0 < p₀ := by
    dsimp only [p₀]; rw [measureReal_def]
    exact ENNReal.toReal_pos (gaussianReal_Ioo_pos (by linarith)).ne' (measure_ne_top _ _)
  refine (isBoundedUnder_of_eventually_ge (a := (α + 1) * Real.log p₀) ?_).isCoboundedUnder_le
  have hr_tend : Tendsto (fun n : ℕ ↦ u * √(((m n : ℝ) / n)⁻¹)) atTop (𝓝 (u / √α)) := by
    rw [show u / √α = u * √(α⁻¹) by rw [Real.sqrt_inv, div_eq_mul_inv]]
    exact (tendsto_const_nhds (x := u)).mul
      ((Real.continuous_sqrt.tendsto (α⁻¹)).comp (hm.inv₀ hα.ne'))
  have hr₀_lt : r₀ < u / √α := by
    have hsqrt_pos : 0 < √α := Real.sqrt_pos.mpr hα
    dsimp only [r₀]; rw [div_lt_div_iff₀ (by positivity) hsqrt_pos]; nlinarith
  filter_upwards [eventually_pos_m_and_n hα hm, hr_tend (Ioi_mem_nhds hr₀_lt),
    hm (Iio_mem_nhds (by linarith : α < α + 1))] with n ⟨hm_pos, hn_pos⟩ hr_gt hm_lt
  have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn_pos
  change r₀ < u * √(((m n : ℝ) / n)⁻¹) at hr_gt; rw [inv_div] at hr_gt
  have hp_ge : p₀ ≤ (gaussianReal 0 1).real
      (Ioo (-(u * √((n : ℝ) / (m n : ℝ)))) (u * √((n : ℝ) / (m n : ℝ)))) :=
    measureReal_mono (Set.Ioo_subset_Ioo (by linarith) (by linarith)) (measure_ne_top _ _)
  have hpow : p₀ ^ (m n) ≤ (stdGaussianMatrix (m n) n).real
      {A : Matrix (Fin (m n)) (Fin n) ℝ | xiMinusSph (m n) n A ≤ u} :=
    (pow_le_pow_left₀ hp₀_pos.le hp_ge (m n)).trans
      (pow_gaussianReal_Ioo_le_stdGaussianMatrix_xiMinusSph_Iic hm_pos hn_pos hu)
  have hlog := Real.log_le_log (pow_pos hp₀_pos (m n)) hpow; rw [Real.log_pow] at hlog
  have hbound : (α + 1) * Real.log p₀ ≤ ((m n : ℝ) / n) * Real.log p₀ :=
    mul_le_mul_of_nonpos_right hm_lt.le (Real.log_nonpos hp₀_pos.le measureReal_le_one)
  have hmul := mul_le_mul_of_nonneg_left hlog (inv_nonneg.mpr hnR.le)
  exact hbound.trans ((by ring : (n : ℝ)⁻¹ * ((m n : ℝ) * Real.log p₀) =
    ((m n : ℝ) / n) * Real.log p₀) ▸ hmul)

/-- Non-asymptotic Gordon negative-exponential MGF bound on the operator-norm-truncated sublevel
set `{A | xiMinusSph m n A ≤ u ∧ xiPlusSph m n A ≤ K}` via symmetric `η`-nets. -/
theorem wishartMin_net_mgf_le {m n : ℕ} (hm : 0 < m) (hn : 0 < n) {η : ℝ≥0} (hη0 : 0 < η)
    (hη : η < (1 / 2 : ℝ≥0)) {c3 : ℝ} (hc3 : 0 ≤ c3) (u K : ℝ) :
    let t := c3 * √(n : ℝ)
    (stdGaussianMatrix m n).real
        {A : Matrix (Fin m) (Fin n) ℝ | xiMinusSph m n A ≤ u ∧ xiPlusSph m n A ≤ K} ≤
      Real.exp (c3 * (n : ℝ) * (u + (η : ℝ) * K) - t ^ 2 / 2) *
        ((∫ g₁ : Fin m → ℝ,
            Real.exp (-(c3 * (1 - (η : ℝ))) * √(n : ℝ) * √(∑ i : Fin m, g₁ i ^ 2))
            ∂(Measure.pi fun _ : Fin m ↦ gaussianReal 0 1)) *
          (∫ g₂ : Fin n → ℝ, Real.exp (t * √(∑ j : Fin n, g₂ j ^ 2))
            ∂(Measure.pi fun _ : Fin n ↦ gaussianReal 0 1))) := by
  intro t; have h1η : 0 ≤ 1 - (η : ℝ) := by linarith [show (η : ℝ) < 1 / 2 from hη]
  have ht : 0 ≤ t := by positivity
  obtain ⟨U, hU_sub, hU_cov, hU_ne, _⟩ := exists_symm_finset_isCover_sphere hn hη0
  obtain ⟨V, hV_sub, hV_cov, hV_ne, _⟩ := exists_symm_finset_isCover_sphere hm hη0
  let ⟨x₀, hx₀⟩ := hU_ne; let ⟨y₀, hy₀⟩ := hV_ne
  let _ : Nonempty ↥U := ⟨⟨x₀, hx₀⟩⟩; let _ : Nonempty ↥V := ⟨⟨y₀, hy₀⟩⟩
  let c : ↥U → ↥V → Fin m × Fin n → ℝ := fun x y q ↦ y.1 q.1 * x.1 q.2
  let u' : ↥U → ↥V → Fin m ⊕ Fin n → ℝ :=
    fun x y ↦ Sum.elim (fun i ↦ y.1 i) (fun j ↦ -(x.1 j))
  let F : Matrix (Fin m) (Fin n) ℝ → ℝ :=
    fun A ↦ U.inf' hU_ne fun x ↦ V.sup' hV_ne fun y ↦ ⟪y, A.toEuclideanLin x⟫
  obtain ⟨hdiag, hsame, hdiff, hF_eq, hF_cont, _⟩ := net_setup_min hU_sub hU_ne hV_sub hV_ne
  have hF_sand := xiMinusSph_net_sandwich hn hη hU_sub hU_cov hU_ne hV_sub hV_cov hV_ne
  let Φ : (Fin m ⊕ Fin n → ℝ) → ℝ := fun g ↦
    Real.exp (-t * (1 - (η : ℝ)) * √(∑ i : Fin m, g (.inl i) ^ 2)) *
      Real.exp (t * √(∑ j : Fin n, g (.inr j) ^ 2))
  have hΦ_int : Integrable Φ (Measure.pi fun _ : Fin m ⊕ Fin n ↦ gaussianReal 0 1) := by
    refine (integrable_exp_mul_sqrt_sum_sq_pi_sum le_rfl ht).mono'
      ((Real.continuous_exp.comp (by fun_prop)).mul
        (Real.continuous_exp.comp (by fun_prop))).aestronglyMeasurable (ae_of_all _ fun g ↦ ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le), zero_mul,
      Real.exp_zero, one_mul]
    exact mul_le_of_le_one_left (Real.exp_pos _).le (Real.exp_le_one_iff.mpr (by
      have hnn : 0 ≤ t * (1 - (η : ℝ)) * √(∑ i : Fin m, g (.inl i) ^ 2) := by positivity
      linarith))
  have hU_ge : ∀ g : Fin m ⊕ Fin n → ℝ,
      (Finset.univ.sup' Finset.univ_nonempty fun x : ↥U ↦
        Finset.univ.inf' Finset.univ_nonempty fun y : ↥V ↦ Real.exp (-t * ∑ a, u' x y a * g a)) ≤
      Φ g := fun g ↦
    Finset.sup'_le Finset.univ_nonempty _ fun x _ ↦ by
      obtain ⟨y, hyV, hy_ge⟩ := net_chi_lower_witness hU_sub hV_cov hV_ne g x
      refine (Finset.inf'_le (fun y' : ↥V ↦ Real.exp (-t * ∑ a, u' x y' a * g a))
        (Finset.mem_univ ⟨y, hyV⟩)).trans ?_
      dsimp only [Φ]; rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by
        calc -t * ∑ a, u' x ⟨y, hyV⟩ a * g a
            ≤ -t * ((1 - (η : ℝ)) * √(∑ i : Fin m, g (.inl i) ^ 2) -
                √(∑ j : Fin n, g (.inr j) ^ 2)) := by nlinarith
          _ = _ := by ring)
  have hU_int : Integrable (fun g : Fin m ⊕ Fin n → ℝ ↦
      Finset.univ.sup' Finset.univ_nonempty fun x : ↥U ↦
        Finset.univ.inf' Finset.univ_nonempty fun y : ↥V ↦ Real.exp (-t * ∑ a, u' x y a * g a))
      (Measure.pi fun _ : Fin m ⊕ Fin n ↦ gaussianReal 0 1) := by
    refine hΦ_int.mono' (Continuous.finset_sup'_apply Finset.univ_nonempty fun x _ ↦
      Continuous.finset_inf'_apply Finset.univ_nonempty fun y _ ↦ by fun_prop).aestronglyMeasurable
      (ae_of_all _ fun g ↦ ?_)
    rw [Real.norm_of_nonneg ((Finset.le_inf' Finset.univ_nonempty _ fun _ _ ↦
      (Real.exp_pos _).le).trans (Finset.le_sup' (fun x : ↥U ↦
        Finset.univ.inf' Finset.univ_nonempty fun y : ↥V ↦
          Real.exp (-t * ∑ a, u' x y a * g a)) (Finset.mem_univ ⟨x₀, hx₀⟩)))]
    exact hU_ge g
  have hgordon := matrixNetGordon_exp_neg_le c u' hdiag hsame hdiff F hF_eq ht hΦ_int hU_int hU_ge
  have hprod_eq : ∫ g : Fin m ⊕ Fin n → ℝ, Φ g ∂(Measure.pi fun _ ↦ gaussianReal 0 1) =
      (∫ g₁ : Fin m → ℝ,
          Real.exp (-(c3 * (1 - (η : ℝ))) * √(n : ℝ) * √(∑ i : Fin m, g₁ i ^ 2))
          ∂(Measure.pi fun _ : Fin m ↦ gaussianReal 0 1)) *
        (∫ g₂ : Fin n → ℝ, Real.exp (t * √(∑ j : Fin n, g₂ j ^ 2))
          ∂(Measure.pi fun _ : Fin n ↦ gaussianReal 0 1)) := by
    have hsp := integral_pi_sum_mul (fun _ : Fin m ⊕ Fin n ↦ gaussianReal 0 1)
      (fun g₁ : Fin m → ℝ ↦ Real.exp (-t * (1 - (η : ℝ)) * √(∑ i : Fin m, g₁ i ^ 2)))
      (fun g₂ : Fin n → ℝ ↦ Real.exp (t * √(∑ j : Fin n, g₂ j ^ 2)))
    have hrew : (fun g₁ : Fin m → ℝ ↦
          Real.exp (-t * (1 - (η : ℝ)) * √(∑ i : Fin m, g₁ i ^ 2))) =
        fun g₁ ↦ Real.exp (-(c3 * (1 - (η : ℝ))) * √(n : ℝ) * √(∑ i : Fin m, g₁ i ^ 2)) := by
      funext g₁; dsimp only [t]; congr 1; ring
    dsimp only [Φ]; rw [hsp, hrew]
  have hF_exp_int : Integrable (fun A : Matrix (Fin m) (Fin n) ℝ ↦ Real.exp (-t * F A))
      (stdGaussianMatrix m n) := by
    refine (integrable_const (1 : ℝ)).mono'
      (Real.continuous_exp.comp (continuous_const.mul hF_cont)).aestronglyMeasurable
      (ae_of_all _ fun A ↦ ?_)
    have hnn : 0 ≤ F A := (mul_nonneg h1η (mul_nonneg (Real.sqrt_nonneg _)
      (xiMinusSph_nonneg m n A))).trans (hF_sand A).1
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]; exact Real.exp_le_one_iff.mpr (by nlinarith)
  let eps : ℝ := Real.exp (-(c3 * (n : ℝ) * (u + (η : ℝ) * K)))
  have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hsub : {A : Matrix (Fin m) (Fin n) ℝ | xiMinusSph m n A ≤ u ∧ xiPlusSph m n A ≤ K} ⊆
      {A : Matrix (Fin m) (Fin n) ℝ | eps ≤ Real.exp (-t * F A)} := fun A ⟨hA1, hA2⟩ ↦ by
    have hop_le : ‖A.toEuclideanLin.toContinuousLinearMap‖ ≤ K * √(n : ℝ) := by
      have h1 := mul_le_mul_of_nonneg_left hA2 (Real.sqrt_nonneg n)
      rwa [xiPlusSph_def, ← mul_assoc, mul_inv_cancel₀ (Real.sqrt_pos.mpr hnR).ne', one_mul,
        mul_comm] at h1
    have hF_le : F A ≤ (u + (η : ℝ) * K) * √(n : ℝ) := by
      calc F A ≤ √(n : ℝ) * xiMinusSph m n A +
            (η : ℝ) * ‖A.toEuclideanLin.toContinuousLinearMap‖ := (hF_sand A).2
        _ ≤ √(n : ℝ) * u + (η : ℝ) * (K * √(n : ℝ)) :=
            add_le_add (mul_le_mul_of_nonneg_left hA1 (Real.sqrt_nonneg n))
              (mul_le_mul_of_nonneg_left hop_le η.coe_nonneg)
        _ = (u + (η : ℝ) * K) * √(n : ℝ) := by ring
    have hexp_le : -(c3 * (n : ℝ) * (u + (η : ℝ) * K)) ≤ -t * F A := by
      calc -(c3 * (n : ℝ) * (u + (η : ℝ) * K)) = -t * ((u + (η : ℝ) * K) * √(n : ℝ)) := by
            dsimp only [t]
            rw [neg_mul, show (c3 * √(n : ℝ)) * ((u + (η : ℝ) * K) * √(n : ℝ)) =
              c3 * (√(n : ℝ) * √(n : ℝ)) * (u + (η : ℝ) * K) by ring, Real.mul_self_sqrt hnR.le]
        _ ≤ -t * F A := mul_le_mul_of_nonpos_left hF_le (neg_nonpos.mpr ht)
    exact Real.exp_le_exp.mpr hexp_le
  have hmarkov : eps * (stdGaussianMatrix m n).real
        {A : Matrix (Fin m) (Fin n) ℝ | xiMinusSph m n A ≤ u ∧ xiPlusSph m n A ≤ K} ≤
      ∫ A : Matrix (Fin m) (Fin n) ℝ, Real.exp (-t * F A) ∂(stdGaussianMatrix m n) :=
    (mul_le_mul_of_nonneg_left (measureReal_mono hsub (measure_ne_top _ _))
      (Real.exp_pos _).le).trans (mul_meas_ge_le_integral_of_nonneg
        (ae_of_all _ fun _ ↦ (Real.exp_pos _).le) hF_exp_int _)
  have hmul := mul_le_mul_of_nonneg_left (hmarkov.trans (hgordon.trans_eq (by rw [hprod_eq])))
    (Real.exp_pos (c3 * (n : ℝ) * (u + (η : ℝ) * K))).le
  have hleft : Real.exp (c3 * (n : ℝ) * (u + (η : ℝ) * K)) * (eps * (stdGaussianMatrix m n).real
        {A | xiMinusSph m n A ≤ u ∧ xiPlusSph m n A ≤ K}) =
      (stdGaussianMatrix m n).real {A | xiMinusSph m n A ≤ u ∧ xiPlusSph m n A ≤ K} := by
    dsimp only [eps]; rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
  have hright : Real.exp (c3 * (n : ℝ) * (u + (η : ℝ) * K)) * Real.exp (-(t ^ 2 / 2)) =
      Real.exp (c3 * (n : ℝ) * (u + (η : ℝ) * K) - t ^ 2 / 2) := by
    rw [← Real.exp_add, sub_eq_add_neg]
  rwa [hleft, ← mul_assoc, hright] at hmul

/-- Variational exponential upper bound for the Wishart minimal singular value sublevel probability
for `1 < α`, `m n / n → α`, `0 < u`, and `0 ≤ c3`. -/
theorem limsup_inv_mul_log_prob_xiMinusSph_le_phiWishartMin {m : ℕ → ℕ} {α u : ℝ} (hα : 1 < α)
    (hm : Tendsto (fun n : ℕ ↦ (m n : ℝ) / n) atTop (𝓝 α)) (hu : 0 < u) {c3 : ℝ}
    (hc3 : 0 ≤ c3) :
    Filter.limsup (fun n : ℕ ↦ (n : ℝ)⁻¹ * Real.log
        ((stdGaussianMatrix (m n) n).real
          {A : Matrix (Fin (m n)) (Fin n) ℝ | xiMinusSph (m n) n A ≤ u})) atTop ≤
      phiWishartMin α u c3 := by
  have hα_pos : 0 < α := by linarith
  let f : ℕ → ℝ := fun n ↦ (n : ℝ)⁻¹ * Real.log
    ((stdGaussianMatrix (m n) n).real
      {A : Matrix (Fin (m n)) (Fin n) ℝ | xiMinusSph (m n) n A ≤ u})
  have hcob := isCoboundedUnder_inv_mul_log_prob_xiMinusSph hα_pos hm hu
  obtain ⟨K, _, hK_lim⟩ := exists_threshold_limsup_xiPlusSph_le hα_pos hm (phiWishartMin α u c3)
  let b : ℕ → ℝ := fun n ↦ (n : ℝ)⁻¹ * Real.log
    ((stdGaussianMatrix (m n) n).real
      {A : Matrix (Fin (m n)) (Fin n) ℝ | K ≤ xiPlusSph (m n) n A})
  have hb_bdd : atTop.IsBoundedUnder (· ≤ ·) b := isBoundedUnder_of_eventually_le (a := 0)
    (Eventually.of_forall fun n ↦ mul_nonpos_of_nonneg_of_nonpos (by positivity)
      (Real.log_nonpos measureReal_nonneg measureReal_le_one))
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  let L : ℝ → ℝ := fun r ↦ -(c3 ^ 2 / 2) +
    phiNeg (c3 * (1 - r)) α (hatGammaNeg (c3 * (1 - r)) α) +
    phiPos c3 1 (hatGammaPos c3 1) + c3 * (u + r * K)
  have hL0 : L 0 = phiWishartMin α u c3 := by
    dsimp only [L]; rw [sub_zero, mul_one, zero_mul, add_zero, phiWishartMin_def]
  have hL_cont : ContinuousAt L 0 := by
    have hγ_pos : 0 < hatGammaNeg c3 α := hatGammaNeg_pos c3 hα_pos
    have harg_ne : 1 + c3 / (2 * hatGammaNeg c3 α) ≠ 0 := by positivity
    have hcont_c : ContinuousAt (fun c : ℝ ↦ phiNeg c α (hatGammaNeg c α)) c3 := by
      have hphi_eq : (fun c : ℝ ↦ phiNeg c α (hatGammaNeg c α)) =
          fun c ↦ -hatGammaNeg c α * c - (α / 2) * Real.log (1 + c / (2 * hatGammaNeg c α)) :=
        funext fun c ↦ phiNeg_def c α (hatGammaNeg c α)
      have hγ_cont : ContinuousAt (fun c : ℝ ↦ hatGammaNeg c α) c3 := by
        rw [show (fun c : ℝ ↦ hatGammaNeg c α) = fun c ↦ (-c + √(c ^ 2 + 4 * α)) / 4 from
          funext fun c ↦ hatGammaNeg_def c α]; fun_prop
      rw [hphi_eq]
      exact ((hγ_cont.neg.mul continuousAt_id).sub (continuousAt_const.mul
        ((continuousAt_const.add (continuousAt_id.div (continuousAt_const.mul hγ_cont)
          (mul_ne_zero two_ne_zero hγ_pos.ne'))).log harg_ne)))
    have hlin_cont : ContinuousAt (fun r : ℝ ↦ c3 * (1 - r)) 0 := by fun_prop
    have hcont_c0 : ContinuousAt (fun c : ℝ ↦ phiNeg c α (hatGammaNeg c α)) (c3 * (1 - 0)) := by
      simpa using hcont_c
    have hcomp := ContinuousAt.comp (g := fun c : ℝ ↦ phiNeg c α (hatGammaNeg c α))
      (f := fun r : ℝ ↦ c3 * (1 - r)) hcont_c0 hlin_cont
    exact (((continuousAt_const.add hcomp).add continuousAt_const).add (by fun_prop))
  obtain ⟨k, hk⟩ := ((hL_cont.tendsto.comp tendsto_inv_add_three).eventually
    (Iio_mem_nhds (by linarith [hL0] : L 0 < phiWishartMin α u c3 + ε / 2))).exists
  let η : ℝ≥0 := ⟨((k : ℝ) + 3)⁻¹, by positivity⟩
  obtain ⟨hη0, hη, h1η⟩ := inv_add_three_bounds k
  have hcη : 0 ≤ c3 * (1 - (η : ℝ)) := mul_nonneg hc3 h1η.le
  let I₁ : ℕ → ℝ := fun n ↦ ∫ g₁ : Fin (m n) → ℝ,
    Real.exp (-(c3 * (1 - (η : ℝ))) * √(n : ℝ) * √(∑ i : Fin (m n), g₁ i ^ 2))
    ∂(Measure.pi fun _ : Fin (m n) ↦ gaussianReal 0 1)
  let I₂ : ℕ → ℝ := fun n ↦ ∫ g₂ : Fin n → ℝ,
    Real.exp (c3 * √(n : ℝ) * √(∑ j : Fin n, g₂ j ^ 2))
    ∂(Measure.pi fun _ : Fin n ↦ gaussianReal 0 1)
  let a : ℕ → ℝ := fun n ↦ c3 * (u + (η : ℝ) * K) - c3 ^ 2 / 2 +
    (n : ℝ)⁻¹ * Real.log (I₁ n) + (n : ℝ)⁻¹ * Real.log (I₂ n)
  have h1 := tendsto_inv_mul_log_integral_exp_neg_norm_pi_gaussianReal hα_pos hm hcη
  have hm_id : Tendsto (fun n : ℕ ↦ ((n : ℕ) : ℝ) / n) atTop (𝓝 1) :=
    tendsto_const_nhds.congr' (by
      filter_upwards [eventually_gt_atTop 0] with n hn
      exact (div_self (Nat.cast_pos.mpr hn).ne').symm)
  have h2 := tendsto_inv_mul_log_integral_exp_pos_norm_pi_gaussianReal (m := id) one_pos hm_id hc3
  have ha_tend : Tendsto a atTop (𝓝 (L (η : ℝ))) := by
    have hlim : L (η : ℝ) = c3 * (u + (η : ℝ) * K) - c3 ^ 2 / 2 +
        phiNeg (c3 * (1 - (η : ℝ))) α (hatGammaNeg (c3 * (1 - (η : ℝ))) α) +
        phiPos c3 1 (hatGammaPos c3 1) := by dsimp only [L]; ring
    rw [hlim]; exact ((tendsto_const_nhds.add h1).add h2)
  have ha_ev : ∀ᶠ n : ℕ in atTop, a n < phiWishartMin α u c3 + ε / 2 := ha_tend (Iio_mem_nhds hk)
  have hb_ev : ∀ᶠ n : ℕ in atTop, b n < phiWishartMin α u c3 + ε / 2 :=
    eventually_lt_of_limsup_lt (lt_of_le_of_lt hK_lim (by linarith)) hb_bdd
  have hlog2_ev : ∀ᶠ n : ℕ in atTop, (n : ℝ)⁻¹ * Real.log 2 < ε / 2 := by
    have ht : Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * Real.log 2) atTop (𝓝 0) := by
      simpa using (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).mul_const (Real.log 2)
    exact ht (Iio_mem_nhds (by positivity : (0 : ℝ) < ε / 2))
  have hf_ev : ∀ᶠ n : ℕ in atTop, f n ≤ phiWishartMin α u c3 + ε := by
    filter_upwards [eventually_pos_m_and_n hα_pos hm, ha_ev, hb_ev, hlog2_ev]
      with n ⟨hm_pos, hn_pos⟩ han hbn hlog2
    have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn_pos
    let En : Set (Matrix (Fin (m n)) (Fin n) ℝ) := {A | xiMinusSph (m n) n A ≤ u}
    let Sn : Set (Matrix (Fin (m n)) (Fin n) ℝ) :=
      {A | xiMinusSph (m n) n A ≤ u ∧ xiPlusSph (m n) n A ≤ K}
    let Bn : Set (Matrix (Fin (m n)) (Fin n) ℝ) := {A | K ≤ xiPlusSph (m n) n A}
    have hsplit : En ⊆ Sn ∪ Bn := fun A hA ↦ by
      by_cases hK : xiPlusSph (m n) n A ≤ K
      · exact Or.inl ⟨hA, hK⟩
      · exact Or.inr (le_of_not_ge hK)
    have hmeas_le : (stdGaussianMatrix (m n) n).real En ≤
        (stdGaussianMatrix (m n) n).real Sn + (stdGaussianMatrix (m n) n).real Bn :=
      (measureReal_mono hsplit (measure_ne_top _ _)).trans (measureReal_union_le _ _)
    have hmgf := wishartMin_net_mgf_le hm_pos hn_pos hη0 hη hc3 u K
    let Mn : ℝ := Real.exp (c3 * (n : ℝ) * (u + (η : ℝ) * K) - (c3 * √(n : ℝ)) ^ 2 / 2) *
      (I₁ n * I₂ n)
    have hI1_pos : 0 < I₁ n := integral_exp_pos
      (integrable_exp_mul_sqrt_sum_sq_pi_gaussianReal (m n) (-(c3 * (1 - (η : ℝ))) * √(n : ℝ)))
    have hI2_pos : 0 < I₂ n := integral_exp_pos
      (integrable_exp_mul_sqrt_sum_sq_pi_gaussianReal n (c3 * √(n : ℝ)))
    have hMn_pos : 0 < Mn := mul_pos (Real.exp_pos _) (mul_pos hI1_pos hI2_pos)
    have hMn_log : (n : ℝ)⁻¹ * Real.log Mn = a n := by
      dsimp only [Mn, a]
      rw [Real.log_mul (Real.exp_ne_zero _) (mul_pos hI1_pos hI2_pos).ne',
        Real.log_mul hI1_pos.ne' hI2_pos.ne', Real.log_exp, mul_pow, Real.sq_sqrt hnR.le]
      field_simp [hnR.ne']; ring
    have hPE_pos := stdGaussianMatrix_xiMinusSph_Iic_pos hm_pos hn_pos hu
    have hPB_pos := stdGaussianMatrix_xiPlusSph_Ici_pos hm_pos hn_pos K
    rcases le_total Mn ((stdGaussianMatrix (m n) n).real Bn) with hle | hle
    · have hlog := Real.log_le_log hPE_pos (by linarith [hmgf] :
        (stdGaussianMatrix (m n) n).real En ≤ 2 * (stdGaussianMatrix (m n) n).real Bn)
      rw [Real.log_mul two_ne_zero hPB_pos.ne'] at hlog
      have hmul := mul_le_mul_of_nonneg_left hlog (inv_nonneg.mpr hnR.le)
      rw [mul_add] at hmul; change f n ≤ _ at hmul
      change (n : ℝ)⁻¹ * Real.log ((stdGaussianMatrix (m n) n).real Bn) < _ at hbn; linarith
    · have hlog := Real.log_le_log hPE_pos (by linarith [hmgf] :
        (stdGaussianMatrix (m n) n).real En ≤ 2 * Mn)
      rw [Real.log_mul two_ne_zero hMn_pos.ne'] at hlog
      have hmul := mul_le_mul_of_nonneg_left hlog (inv_nonneg.mpr hnR.le)
      rw [mul_add, hMn_log] at hmul; change f n ≤ _ at hmul; linarith
  exact limsup_le_of_le hcob hf_ev

/-- RDT large-deviation upper bound for the Wishart minimal singular value for `1 < α`,
`m n / n → α`, and all `0 < u`:
`limsup n⁻¹ log ℙ(xiMinusSph (m n) n A ≤ u) ≤ -zetaWishartMin α u`. -/
theorem wishartMin_ldp_upper_bound {m : ℕ → ℕ} {α u : ℝ} (hα : 1 < α)
    (hm : Tendsto (fun n : ℕ ↦ (m n : ℝ) / n) atTop (𝓝 α)) (hu : 0 < u) :
    Filter.limsup (fun n : ℕ ↦ (n : ℝ)⁻¹ * Real.log
        ((stdGaussianMatrix (m n) n).real
          {A : Matrix (Fin (m n)) (Fin n) ℝ | xiMinusSph (m n) n A ≤ u})) atTop ≤
      -zetaWishartMin α u := by
  rw [zetaWishartMin_def, neg_neg]; refine le_csInf ⟨phiWishartMin α u 0, 0, le_rfl, rfl⟩ ?_
  rintro _ ⟨c3, hc3, rfl⟩; exact limsup_inv_mul_log_prob_xiMinusSph_le_phiWishartMin hα hm hu hc3

/-- Coulomb gas specialization of the Wishart lower-edge LDP for `1 < α` and `0 < u ≤ √α - 1`,
with strict positivity of the rate function strictly below the lower spectral edge `√α - 1`. -/
theorem wishartMin_ldp_coulomb {m : ℕ → ℕ} {α u : ℝ} (hα : 1 < α)
    (hm : Tendsto (fun n : ℕ ↦ (m n : ℝ) / n) atTop (𝓝 α))
    (hu0 : 0 < u) (hu : u ≤ √α - 1) :
    Filter.limsup (fun n : ℕ ↦ (n : ℝ)⁻¹ * Real.log
        ((stdGaussianMatrix (m n) n).real
          {A : Matrix (Fin (m n)) (Fin n) ℝ | xiMinusSph (m n) n A ≤ u})) atTop ≤
      -phiWishartMinCoulomb α u ∧
    (u < √α - 1 → 0 < zetaWishartMin α u ∧ 0 < phiWishartMinCoulomb α u) := by
  have heq : phiWishartMinCoulomb α u = zetaWishartMin α u :=
    phiWishartMinCoulomb_eq_zetaWishartMin hα hu0 hu
  refine ⟨heq ▸ wishartMin_ldp_upper_bound hα hm hu0, fun hlt ↦ ?_⟩
  have hpos := zetaWishartMin_pos_of_lt hα hu0 hlt; exact ⟨hpos, heq.symm ▸ hpos⟩

end WishartMinLDP

/-! ### 3. Numerical verification of Wishart lower-edge rate-function parameters -/

section NumericalVerification

private lemma wishartMin_alpha4_eval {u : ℝ} (hu0 : 0 < u) (hu : u ≤ 1) :
    let S := √((1 - u ^ 2) * (9 - u ^ 2))
    hatC3WishartMin 4 u = S / u ∧ hatGammaNeg (hatC3WishartMin 4 u) 4 = (3 + u ^ 2 - S) / (4 * u) ∧
      hatGammaPos (hatC3WishartMin 4 u) 1 = (3 - u ^ 2 + S) / (4 * u) ∧
      zetaWishartMin 4 u = -(S / 2) + 4 * Real.log ((3 + u ^ 2 + S) / (4 * u)) -
        Real.log ((3 - u ^ 2 + S) / (2 * u)) := by
  intro S
  have h4 : √(4 : ℝ) = 2 := by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have h1 : (2 - 1 : ℝ) ^ 2 = 1 := by norm_num
  have h9 : (2 + 1 : ℝ) ^ 2 = 9 := by norm_num
  have hc3 : hatC3WishartMin 4 u = S / u := by rw [hatC3WishartMin_def, h4, h1, h9]
  have hSsq : S ^ 2 = (1 - u ^ 2) * (9 - u ^ 2) :=
    Real.sq_sqrt (mul_nonneg (by nlinarith) (by nlinarith))
  have hs16 : √((S / u) ^ 2 + 4 * 4) = (3 + u ^ 2) / u := by
    rw [show (S / u) ^ 2 + 4 * 4 = ((3 + u ^ 2) / u) ^ 2 by field_simp [hu0.ne']; linarith,
      Real.sqrt_sq (by positivity)]
  have hs4 : √((S / u) ^ 2 + 4 * 1) = (3 - u ^ 2) / u := by
    rw [show (S / u) ^ 2 + 4 * 1 = ((3 - u ^ 2) / u) ^ 2 by field_simp [hu0.ne']; linarith,
      Real.sqrt_sq (div_nonneg (by nlinarith) hu0.le)]
  have hzeta := zetaWishartMin_eq_closed (α := 4) (u := u) (by norm_num) hu0 (by rw [h4]; linarith)
  rw [h4, h1, h9] at hzeta
  have hinv : (3 - u ^ 2 - S) / (2 * u) = ((3 - u ^ 2 + S) / (2 * u))⁻¹ := by
    refine eq_inv_of_mul_eq_one_left ?_; field_simp [hu0.ne']; linarith
  refine ⟨hc3, by rw [hc3, hatGammaNeg_def, hs16]; ring,
    by rw [hc3, hatGammaPos_def, hs4]; ring, ?_⟩
  rw [hzeta, show (4 - 1 + u ^ 2 + S) / (2 * 2 * u) = (3 + u ^ 2 + S) / (4 * u) by ring,
    show (4 - 1 - u ^ 2 - S) / (2 * u) = (3 - u ^ 2 - S) / (2 * u) by ring, hinv, Real.log_inv]
  ring

private lemma table2_row {u sLo sHi l1Lo l1Hi l2Lo l2Hi t1 t2 t3 t4 : ℝ} {k1 k2 : ℕ}
    (hu0 : 0 < u) (hu1 : u ≤ 1)
    (hsLo : sLo ^ 2 ≤ (1 - u ^ 2) * (9 - u ^ 2))
    (hsHi : (1 - u ^ 2) * (9 - u ^ 2) ≤ sHi ^ 2) (hsHi0 : 0 ≤ sHi)
    (hk1_lo : (2 : ℝ) ^ k1 ≤ (3 + u ^ 2 + sLo) / (4 * u))
    (hk1_hi : (3 + u ^ 2 + sHi) / (4 * u) ≤ 3 * (2 : ℝ) ^ k1)
    (hl1_lo : l1Lo ≤ (k1 : ℝ) * 0.6931471803 +
      (let t := ((3 + u ^ 2 + sLo) / (4 * u) / 2 ^ k1 - 1) /
        ((3 + u ^ 2 + sLo) / (4 * u) / 2 ^ k1 + 1)
      2 * (t + t ^ 3 / 3 + t ^ 5 / 5 + t ^ 7 / 7)))
    (hl1_hi : (k1 : ℝ) * 0.6931471808 +
      (let t := ((3 + u ^ 2 + sHi) / (4 * u) / 2 ^ k1 - 1) /
        ((3 + u ^ 2 + sHi) / (4 * u) / 2 ^ k1 + 1)
      2 * (t + t ^ 3 / 3 + t ^ 5 / 5 + t ^ 7 / 7) + (8 / 27) * t ^ 9) ≤ l1Hi)
    (hk2_lo : (2 : ℝ) ^ k2 ≤ (3 - u ^ 2 + sLo) / (2 * u))
    (hk2_hi : (3 - u ^ 2 + sHi) / (2 * u) ≤ 3 * (2 : ℝ) ^ k2)
    (hl2_lo : l2Lo ≤ (k2 : ℝ) * 0.6931471803 +
      (let t := ((3 - u ^ 2 + sLo) / (2 * u) / 2 ^ k2 - 1) /
        ((3 - u ^ 2 + sLo) / (2 * u) / 2 ^ k2 + 1)
      2 * (t + t ^ 3 / 3 + t ^ 5 / 5 + t ^ 7 / 7)))
    (hl2_hi : (k2 : ℝ) * 0.6931471808 +
      (let t := ((3 - u ^ 2 + sHi) / (2 * u) / 2 ^ k2 - 1) /
        ((3 - u ^ 2 + sHi) / (2 * u) / 2 ^ k2 + 1)
      2 * (t + t ^ 3 / 3 + t ^ 5 / 5 + t ^ 7 / 7) + (8 / 27) * t ^ 9) ≤ l2Hi)
    (ht1 : t1 - 1e-4 < sLo / u ∧ sHi / u < t1 + 1e-4)
    (ht2 : t2 - 1e-4 < (3 + u ^ 2 - sHi) / (4 * u) ∧ (3 + u ^ 2 - sLo) / (4 * u) < t2 + 1e-4)
    (ht3 : t3 - 1e-4 < (3 - u ^ 2 + sLo) / (4 * u) ∧ (3 - u ^ 2 + sHi) / (4 * u) < t3 + 1e-4)
    (ht4 : t4 - 1e-4 < -(sHi / 2) + 4 * l1Lo - l2Hi ∧
      -(sLo / 2) + 4 * l1Hi - l2Lo < t4 + 1e-4) :
    |hatC3WishartMin 4 u - t1| < 1e-4 ∧ |hatGammaNeg (hatC3WishartMin 4 u) 4 - t2| < 1e-4 ∧
      |hatGammaPos (hatC3WishartMin 4 u) 1 - t3| < 1e-4 ∧
      |zetaWishartMin 4 u - t4| < 1e-4 ∧ |phiWishartMinCoulomb 4 u - t4| < 1e-4 := by
  have h4 : √(4 : ℝ) = 2 := by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hagr := phiWishartMinCoulomb_eq_zetaWishartMin (α := 4) (u := u)
    (by norm_num) hu0 (by rw [h4]; linarith)
  have ev := wishartMin_alpha4_eval hu0 hu1; let S := √((1 - u ^ 2) * (9 - u ^ 2))
  have hS_lo : sLo ≤ S := Real.le_sqrt_of_sq_le hsLo
  have hS_hi : S ≤ sHi := Real.sqrt_le_iff.mpr ⟨hsHi0, hsHi⟩
  have hl1 := log_enclosure_of_bounds (k := k1) (x := (3 + u ^ 2 + S) / (4 * u))
    (xLo := (3 + u ^ 2 + sLo) / (4 * u)) (xHi := (3 + u ^ 2 + sHi) / (4 * u))
    (lo := l1Lo) (hi := l1Hi) hk1_lo
    (div_le_div_of_nonneg_right (by linarith [hS_lo]) (by positivity))
    (div_le_div_of_nonneg_right (by linarith [hS_hi]) (by positivity)) hk1_hi hl1_lo hl1_hi
  have hl2 := log_enclosure_of_bounds (k := k2) (x := (3 - u ^ 2 + S) / (2 * u))
    (xLo := (3 - u ^ 2 + sLo) / (2 * u)) (xHi := (3 - u ^ 2 + sHi) / (2 * u))
    (lo := l2Lo) (hi := l2Hi) hk2_lo
    (div_le_div_of_nonneg_right (by linarith [hS_lo]) (by positivity))
    (div_le_div_of_nonneg_right (by linarith [hS_hi]) (by positivity)) hk2_hi hl2_lo hl2_hi
  have hc3_lo : sLo / u ≤ S / u := div_le_div_of_nonneg_right hS_lo hu0.le
  have hc3_hi : S / u ≤ sHi / u := div_le_div_of_nonneg_right hS_hi hu0.le
  have hg1_lo : (3 + u ^ 2 - sHi) / (4 * u) ≤ (3 + u ^ 2 - S) / (4 * u) :=
    div_le_div_of_nonneg_right (by linarith [hS_hi]) (by positivity)
  have hg1_hi : (3 + u ^ 2 - S) / (4 * u) ≤ (3 + u ^ 2 - sLo) / (4 * u) :=
    div_le_div_of_nonneg_right (by linarith [hS_lo]) (by positivity)
  have hg2_lo : (3 - u ^ 2 + sLo) / (4 * u) ≤ (3 - u ^ 2 + S) / (4 * u) :=
    div_le_div_of_nonneg_right (by linarith [hS_lo]) (by positivity)
  have hg2_hi : (3 - u ^ 2 + S) / (4 * u) ≤ (3 - u ^ 2 + sHi) / (4 * u) :=
    div_le_div_of_nonneg_right (by linarith [hS_hi]) (by positivity)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [ev.1, abs_lt]; constructor <;> linarith only [hc3_lo, hc3_hi, ht1.1, ht1.2]
  · rw [ev.2.1, abs_lt]; constructor <;> linarith only [hg1_lo, hg1_hi, ht2.1, ht2.2]
  · rw [ev.2.2.1, abs_lt]; constructor <;> linarith only [hg2_lo, hg2_hi, ht3.1, ht3.2]
  · rw [ev.2.2.2, abs_lt]; constructor <;>
      linarith only [hS_lo, hS_hi, hl1.1, hl1.2, hl2.1, hl2.2, ht4.1, ht4.2]
  · rw [hagr, ev.2.2.2, abs_lt]; constructor <;>
      linarith only [hS_lo, hS_hi, hl1.1, hl1.2, hl2.1, hl2.2, ht4.1, ht4.2]

/-- Verified `< 1e-4` rational enclosures for the RDT optimal parameters, RDT rate function, and
Katzav–Perez-Castillo Coulomb gas rate function at `α = 4` and `u ∈ {0.2, 0.5, 0.8}`. -/
theorem table2_wishartMin_enclosures :
    (|hatC3WishartMin 4 0.2 - 14.6642| < 1e-4 ∧
      |hatGammaNeg (hatC3WishartMin 4 0.2) 4 - 0.1339| < 1e-4 ∧
      |hatGammaPos (hatC3WishartMin 4 0.2) 1 - 7.3661| < 1e-4 ∧
      |zetaWishartMin 4 0.2 - 3.8850| < 1e-4 ∧ |phiWishartMinCoulomb 4 0.2 - 3.8850| < 1e-4) ∧
    (|hatC3WishartMin 4 0.5 - 5.1235| < 1e-4 ∧
      |hatGammaNeg (hatC3WishartMin 4 0.5) 4 - 0.3441| < 1e-4 ∧
      |hatGammaPos (hatC3WishartMin 4 0.5) 1 - 2.6559| < 1e-4 ∧
      |zetaWishartMin 4 0.5 - 1.3161| < 1e-4 ∧ |phiWishartMinCoulomb 4 0.5 - 1.3161| < 1e-4) ∧
    (|hatC3WishartMin 4 0.8 - 2.1685| < 1e-4 ∧
      |hatGammaNeg (hatC3WishartMin 4 0.8) 4 - 0.5954| < 1e-4 ∧
      |hatGammaPos (hatC3WishartMin 4 0.8) 1 - 1.2796| < 1e-4 ∧
      |zetaWishartMin 4 0.8 - 0.2672| < 1e-4 ∧ |phiWishartMinCoulomb 4 0.8 - 0.2672| < 1e-4) := by
  refine ⟨?_, ?_, ?_⟩
  · exact table2_row (u := 0.2) (sLo := 2.93284) (sHi := 2.93285)
      (l1Lo := 2.010359) (l1Hi := 2.010371) (l2Lo := 2.690023) (l2Hi := 2.690033)
      (k1 := 2) (k2 := 3) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact table2_row (u := 0.5) (sLo := 2.56173) (sHi := 2.56174)
      (l1Lo := 1.066729) (l1Hi := 1.066735) (l2Lo := 1.669916) (l2Hi := 1.669921)
      (k1 := 1) (k2 := 2) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact table2_row (u := 0.8) (sLo := 1.73481) (sHi := 1.73482)
      (l1Lo := 0.518569) (l1Hi := 0.518577) (l2Lo := 0.939715) (l2Hi := 0.939721)
      (k1 := 0) (k2 := 1) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

end NumericalVerification

end Papers.arxiv_2606_25501
