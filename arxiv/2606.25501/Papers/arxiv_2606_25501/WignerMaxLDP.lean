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

import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Topology.Order.Lattice
import TauCeti.Analysis.InnerProductSpace.BilinearNet
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Wigner Spectral-Edge Expectation Bounds, LDP Upper Bounds, and Symmetry

Under standard Lean axioms, this module formalizes the Random Duality Theory (RDT) upper bounds
for `xiPlusWig n A` and `xiMinusWig n A` of the symmetrized Wigner matrix `wignerMatrix A`
under `stdGaussianMatrix n n`: expectation upper bounds `≤ √2`, symmetric `η`-net sandwich,
lower tail bounds and exponential integrability, truncated Slepian MGF comparison and LDP upper
bounds for all `u : ℝ`, Coulomb gas agreement for `√2 ≤ u`, the `(eq:wigldpeq4)` missing-`√2`
counterexample, lower-edge negation symmetry, and `< 1e-4` rational enclosures for Table 3.

## Main declarations

* `Papers.arxiv_2606_25501.opNorm_wignerMatrix_le`,
  `Papers.arxiv_2606_25501.xiPlusWig_net_sandwich`:
  operator norm contraction and symmetric `η`-net discretization for `xiPlusWig`.
* `Papers.arxiv_2606_25501.integrable_xiPlusWig`,
  `Papers.arxiv_2606_25501.wignerMax_expectation_le`,
  `Papers.arxiv_2606_25501.limsup_expectation_xiPlusWig_le`:
  integrability and finite-`n` / asymptotic expectation upper bounds `≤ √2`.
* `Papers.arxiv_2606_25501.exp_neg_le_stdGaussianMatrix_xiPlusWig_Ici`,
  `Papers.arxiv_2606_25501.stdGaussianMatrix_xiPlusWig_Ici_pos`,
  `Papers.arxiv_2606_25501.integrable_exp_mul_xiPlusWig`:
  Gaussian entry lower tail bound, positivity, and exponential integrability.
* `Papers.arxiv_2606_25501.limsup_inv_mul_log_prob_xiPlusWig_le_phiWignerMax`,
  `Papers.arxiv_2606_25501.wignerMax_ldp_upper_bound`,
  `Papers.arxiv_2606_25501.wignerMax_ldp_coulomb`,
  `Papers.arxiv_2606_25501.counterexample_eq_wigldpeq4_missing_sqrt2`:
  upper-edge LDP, Coulomb specialization, and `(eq:wigldpeq4)` missing-`√2` counterexample.
* `Papers.arxiv_2606_25501.xiMinusWig`,
  `Papers.arxiv_2606_25501.xiMinusWig_eq_neg_xiPlusWig_neg`,
  `Papers.arxiv_2606_25501.xiMinusWig_eq_eigenvalues₀`,
  `Papers.arxiv_2606_25501.stdGaussianMatrix_xiMinusWig_Iic_eq`,
  `Papers.arxiv_2606_25501.wignerMin_ldp_upper_bound`,
  `Papers.arxiv_2606_25501.wignerMin_ldp_coulomb`:
  scaled minimal Wigner eigenvalue, negation symmetry, and lower-edge LDP upper bound.
* `Papers.arxiv_2606_25501.table3_wigner_enclosures`:
  `< 1e-4` rational enclosures matching Table 3 at `u ∈ {1.7342, 2.2342, 2.7342}`.

## Source correspondence

* Stojnic, M. (2026), *An RDT based approach to large deviations of Wishart and Wigner matrices
  spectral edges*, `arXiv:2606.25501`:
  - Section 3.1 (`(eq:wigmt5a1)`): `wignerMax_expectation_le`, `limsup_expectation_xiPlusWig_le`.
  - Section 3.1 (`(eq:wigmr1)`–`(eq:wigmr9)`, `(eq:wigldpeq2)`–`(eq:wigldpeq6)`):
    `xiPlusWig_net_sandwich`, `limsup_inv_mul_log_prob_xiPlusWig_le_phiWignerMax`.
  - Section 3.1 (Theorem 7, `(eq:wigthm1eq2)`):
    `wignerMax_ldp_upper_bound`, `wignerMax_ldp_coulomb`.
  - Section 3.2.1 (Figure 2, Table 3): `xiMinusWig`,
    `stdGaussianMatrix_xiMinusWig_Iic_eq`, `wignerMin_ldp_upper_bound`,
    `wignerMin_ldp_coulomb`, `table3_wigner_enclosures`.

## Formalization Notes

* Equation `(eq:wigldpeq4)` omits the `√2` factor inside the exponential, equating the limit of
  `n⁻¹ log 𝔼[exp(c_3 √n ‖g^(1)‖_2)]` to `min_{γ_1 > 0} \bar{φ}_1(γ_1)` despite `(eq:wigldpeq3)`
  and `(eq:wigldpeq4a)`/`(eq:wigldpeq6)` carrying `c_3 √2`. For `c_3 > 0`, the true limit
  `phiPos c_3 1 (hatGammaPos c_3 1)` is strictly less than
  `phiPos (c_3 * √2) 1 (hatGammaPos (c_3 * √2) 1)` (`counterexample_eq_wigldpeq4_missing_sqrt2`).
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set TauCeti TauCeti.Probability
open scoped BigOperators ENNReal Matrix NNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2606_25501

/-! ### 1. Net discretization and expectation upper bounds -/

section ExpectationBounds

private lemma tendsto_inv_add_three :
    Tendsto (fun k : ℕ ↦ ((k : ℝ) + 3)⁻¹) atTop (𝓝 0) :=
  tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)

private lemma hm_id_tendsto : Tendsto (fun n : ℕ ↦ ((id n : ℕ) : ℝ) / n) atTop (𝓝 1) :=
  tendsto_const_nhds.congr' (by
    filter_upwards [eventually_gt_atTop 0] with n hn
    exact (div_self (Nat.cast_pos.mpr hn).ne').symm)

private lemma wigner_net_cov_and_sup {n : ℕ} {U : Finset (EuclideanSpace ℝ (Fin n))}
    (hU_sub : (U : Set (EuclideanSpace ℝ (Fin n))) ⊆ Metric.sphere 0 1) (hU_ne : U.Nonempty)
    (hI_ne : (Finset.univ : Finset ↥U).Nonempty) :
    (∀ x : ↥U, ∑ i : Fin n, (√2 * x.1 i) ^ 2 = ∑ q : Fin n × Fin n, (x.1 q.1 * x.1 q.2) ^ 2 + 1) ∧
      (∀ x y : ↥U, ∑ i : Fin n, (√2 * x.1 i) * (√2 * y.1 i) ≤
        ∑ r : Fin n × Fin n, (x.1 r.1 * x.1 r.2) * (y.1 r.1 * y.1 r.2) + 1) ∧
      (∀ A : Matrix (Fin n) (Fin n) ℝ,
        (U.sup' hU_ne fun x ↦ ⟪x, A.toEuclideanLin x⟫) = Finset.univ.sup' hI_ne fun x : ↥U ↦
          ∑ q : Fin n × Fin n, (x.1 q.1 * x.1 q.2) * A q.1 q.2) ∧
      Continuous (fun A : Matrix (Fin n) (Fin n) ℝ ↦
        U.sup' hU_ne fun x ↦ ⟪x, A.toEuclideanLin x⟫) ∧
      (∀ (g : Fin n → ℝ) (x : ↥U),
        |∑ i : Fin n, (√2 * x.1 i) * g i| ≤ √2 * √(∑ i : Fin n, g i ^ 2)) := by
  have hnorm : ∀ x : ↥U, ‖x.1‖ = 1 := fun x ↦ by
    simpa [Metric.mem_sphere, dist_zero_right] using hU_sub x.2
  have hdot_u : ∀ x y : ↥U,
      ∑ i : Fin n, (√2 * x.1 i) * (√2 * y.1 i) = 2 * ⟪x.1, y.1⟫ := fun x y ↦ by
    calc ∑ i : Fin n, (√2 * x.1 i) * (√2 * y.1 i)
        = (√2) ^ 2 * ∑ i : Fin n, x.1 i * y.1 i := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by ring
      _ = 2 * ⟪x.1, y.1⟫ := by rw [Real.sq_sqrt zero_le_two, ← inner_euclideanSpace_eq_sum]
  have hdot_c : ∀ x y : ↥U, ∑ r : Fin n × Fin n, (x.1 r.1 * x.1 r.2) * (y.1 r.1 * y.1 r.2) + 1 =
      ⟪x.1, y.1⟫ ^ 2 + 1 := fun x y ↦ by
    rw [Fintype.sum_prod_type]
    have hmul : (∑ i : Fin n, ∑ j : Fin n, (x.1 i * x.1 j) * (y.1 i * y.1 j)) =
        (∑ i : Fin n, x.1 i * y.1 i) * (∑ j : Fin n, x.1 j * y.1 j) := by
      rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun i _ ↦ by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hmul, ← inner_euclideanSpace_eq_sum x.1 y.1, sq]
  refine ⟨fun x ↦ ?_, fun x y ↦ ?_, fun A ↦ le_antisymm ?_ ?_, ?_, fun g x ↦ ?_⟩
  · simp_rw [sq]; rw [hdot_u x x, hdot_c x x, real_inner_self_eq_norm_sq, hnorm x]; ring
  · rw [hdot_u x y, hdot_c x y]; exact wigner_cov_sub_nonneg x.1 y.1
  · refine Finset.sup'_le hU_ne _ fun x hx ↦ ?_
    rw [inner_toEuclideanLin_eq_sum]
    exact Finset.le_sup' (fun x : ↥U ↦ ∑ q : Fin n × Fin n, (x.1 q.1 * x.1 q.2) * A q.1 q.2)
      (Finset.mem_univ ⟨x, hx⟩)
  · refine Finset.sup'_le hI_ne _ fun x _ ↦ ?_
    rw [← inner_toEuclideanLin_eq_sum]; exact Finset.le_sup' (fun u ↦ ⟪u, A.toEuclideanLin u⟫) x.2
  · exact Continuous.finset_sup'_apply hU_ne fun x _ ↦ LinearMap.continuous_of_finiteDimensional
      ({ toFun := fun A ↦ ⟪x, A.toEuclideanLin x⟫
         map_add' := fun A B ↦ by simp [map_add, inner_add_right]
         map_smul' := fun c A ↦ by simp [map_smul, inner_smul_right] } :
        Matrix (Fin n) (Fin n) ℝ →ₗ[ℝ] ℝ)
  · have hsum : ∑ i : Fin n, (√2 * x.1 i) * g i = √2 * ∑ i : Fin n, x.1 i * g i := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hsum, abs_mul, abs_of_nonneg (Real.sqrt_nonneg 2)]
    exact mul_le_mul_of_nonneg_left (abs_sum_mul_le_sqrt_sum_sq (hnorm x) g) (Real.sqrt_nonneg 2)

private lemma entry_le_sqrt_mul_xiPlusWig {n : ℕ} (hn : 0 < n) (A : Matrix (Fin n) (Fin n) ℝ) :
    A ⟨0, hn⟩ ⟨0, hn⟩ ≤ √(n : ℝ) * xiPlusWig n A := by
  let x₀ : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single ⟨0, hn⟩ 1
  have hx₀ : ‖x₀‖ = 1 := by simp [x₀]
  have hinner : ⟪x₀, A.toEuclideanLin x₀⟫ = A ⟨0, hn⟩ ⟨0, hn⟩ := by
    rw [inner_toEuclideanLin_eq_sum]; simp [x₀, Fintype.sum_prod_type]
  have hS_bdd : BddAbove {r : ℝ | ∃ x : EuclideanSpace ℝ (Fin n),
      ‖x‖ = 1 ∧ ⟪x, A.toEuclideanLin x⟫ = r} :=
    ⟨‖A.toEuclideanLin.toContinuousLinearMap‖, fun r ⟨x, hx, hr⟩ ↦
      hr ▸ (le_abs_self _).trans (abs_inner_toEuclideanLin_le_opNorm A hx hx)⟩
  rw [xiPlusWig_eq_sSup_quad hn A, ← mul_assoc,
    mul_inv_cancel₀ (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)).ne', one_mul]
  exact hinner ▸ le_csSup hS_bdd ⟨x₀, hx₀, rfl⟩

/-- The Euclidean operator norm of the symmetrized Wigner matrix `wignerMatrix A` is at most
that of `A`. -/
theorem opNorm_wignerMatrix_le (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ) :
    ‖(wignerMatrix A).toEuclideanLin.toContinuousLinearMap‖ ≤
      ‖A.toEuclideanLin.toContinuousLinearMap‖ := by
  let T := A.toEuclideanLin.toContinuousLinearMap
  let T' := Aᵀ.toEuclideanLin.toContinuousLinearMap
  have hT'_le : ‖T'‖ ≤ ‖T‖ := by
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg T) fun x ↦ ?_
    by_cases hx : T' x = 0
    · rw [hx, norm_zero]; positivity
    · have hx_pos : 0 < ‖T' x‖ := norm_pos_iff.mpr hx
      have h_adj : ⟪T' x, T' x⟫ = ⟪x, T (T' x)⟫ := by
        change ⟪Aᵀ.toEuclideanLin x, Aᵀ.toEuclideanLin x⟫ =
          ⟪x, A.toEuclideanLin (Aᵀ.toEuclideanLin x)⟫
        rw [← Matrix.conjTranspose_eq_transpose_of_trivial A,
          Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_left]
      have hsq : ‖T' x‖ ^ 2 ≤ ‖x‖ * (‖T‖ * ‖T' x‖) := calc
        ‖T' x‖ ^ 2 = ⟪T' x, T' x⟫ := (real_inner_self_eq_norm_sq _).symm
        _ = ⟪x, T (T' x)⟫ := h_adj
        _ ≤ ‖x‖ * ‖T (T' x)‖ := real_inner_le_norm x (T (T' x))
        _ ≤ ‖x‖ * (‖T‖ * ‖T' x‖) :=
            mul_le_mul_of_nonneg_left (T.le_opNorm (T' x)) (norm_nonneg x)
      rw [sq] at hsq; exact le_of_mul_le_mul_right (by linarith [hsq]) hx_pos
  have hW_eq : (wignerMatrix A).toEuclideanLin.toContinuousLinearMap =
      (1 / 2 : ℝ) • (T' + T) := by
    ext x i; simp [T, T', wignerMatrix_def, Matrix.toLpLin_apply]
  rw [hW_eq, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  calc (1 / 2 : ℝ) * ‖T' + T‖ ≤ (1 / 2 : ℝ) * (‖T'‖ + ‖T‖) :=
        mul_le_mul_of_nonneg_left (norm_add_le T' T) (by norm_num)
    _ ≤ (1 / 2 : ℝ) * (‖T‖ + ‖T‖) := by gcongr
    _ = ‖T‖ := by ring

/-- Symmetric `η`-net sandwich for `√n * xiPlusWig n A`: the net maximum `M` satisfies
`M ≤ √n * xiPlusWig n A ≤ M + 2 * η * ‖A‖_op`. -/
theorem xiPlusWig_net_sandwich {n : ℕ} (hn : 0 < n) {η : ℝ≥0}
    {U : Finset (EuclideanSpace ℝ (Fin n))}
    (hU_sub : (U : Set (EuclideanSpace ℝ (Fin n))) ⊆ Metric.sphere 0 1)
    (hU_cov : Metric.IsCover η (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) U)
    (hU_ne : U.Nonempty) (A : Matrix (Fin n) (Fin n) ℝ) :
    let M := U.sup' hU_ne fun x ↦ ⟪x, A.toEuclideanLin x⟫
    M ≤ √(n : ℝ) * xiPlusWig n A ∧
      √(n : ℝ) * xiPlusWig n A ≤ M + 2 * (η : ℝ) * ‖A.toEuclideanLin.toContinuousLinearMap‖ := by
  let M := U.sup' hU_ne fun x ↦ ⟪x, A.toEuclideanLin x⟫
  let W := (wignerMatrix A).toEuclideanLin.toContinuousLinearMap
  let S : Set ℝ :=
    {r : ℝ | ∃ x : EuclideanSpace ℝ (Fin n), ‖x‖ = 1 ∧ ⟪x, (wignerMatrix A).toEuclideanLin x⟫ = r}
  have hsqrt_ne : √(n : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)).ne'
  have hW_eq : √(n : ℝ) * xiPlusWig n A = sSup S := by
    rw [xiPlusWig_eq_sSup_wigner hn A, ← mul_assoc, mul_inv_cancel₀ hsqrt_ne, one_mul]
  have hS_bdd : BddAbove S := ⟨‖W‖, by
    rintro r ⟨x, hx, rfl⟩
    exact (le_abs_self _).trans (abs_inner_toEuclideanLin_le_opNorm (wignerMatrix A) hx hx)⟩
  have hS_ne : S.Nonempty := by
    let x₀ : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single ⟨0, hn⟩ 1
    exact ⟨⟪x₀, (wignerMatrix A).toEuclideanLin x₀⟫, x₀, by simp [x₀], rfl⟩
  rw [hW_eq]
  refine ⟨Finset.sup'_le hU_ne _ fun u hu ↦ ?_, csSup_le hS_ne ?_⟩
  · have hu_norm : ‖u‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hU_sub hu
    rw [← inner_wignerMatrix_toEuclideanLin A u]; exact le_csSup hS_bdd ⟨u, hu_norm, rfl⟩
  · rintro r ⟨x, hx, rfl⟩
    obtain ⟨u, hu, hxu⟩ :=
      hU_cov.exists_norm_sub_le (by simpa [Metric.mem_sphere, dist_zero_right])
    have hu_norm : ‖u‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hU_sub hu
    have hdiff : ⟪x, (wignerMatrix A).toEuclideanLin x⟫ -
        ⟪u, (wignerMatrix A).toEuclideanLin u⟫ ≤ 2 * (η : ℝ) * ‖W‖ :=
      (le_abs_self _).trans (by simpa [W] using W.abs_real_inner_sub_le hx.le hu_norm.le hxu hxu)
    have hu_le_M : ⟪u, (wignerMatrix A).toEuclideanLin u⟫ ≤ M := by
      rw [inner_wignerMatrix_toEuclideanLin A u]
      exact Finset.le_sup' (fun v ↦ ⟪v, A.toEuclideanLin v⟫) hu
    have hW_le := opNorm_wignerMatrix_le n A
    calc ⟪x, (wignerMatrix A).toEuclideanLin x⟫
        ≤ ⟪u, (wignerMatrix A).toEuclideanLin u⟫ + 2 * (η : ℝ) * ‖W‖ := by linarith
      _ ≤ M + 2 * (η : ℝ) * ‖A.toEuclideanLin.toContinuousLinearMap‖ := by gcongr

/-- Integrability of `xiPlusWig n` under `stdGaussianMatrix n n` for all `n`. -/
theorem integrable_xiPlusWig (n : ℕ) : Integrable (xiPlusWig n) (stdGaussianMatrix n n) := by
  refine ((integrable_opNorm_stdGaussianMatrix n n).const_mul (√(n : ℝ))⁻¹).mono'
    (continuous_xiPlusWig n).aestronglyMeasurable (ae_of_all _ fun A ↦ ?_)
  rw [Real.norm_eq_abs, ← xiPlusSph_def]; exact abs_xiPlusWig_le_xiPlusSph n A

private lemma wigner_net_M_abs_le {n : ℕ} {U : Finset (EuclideanSpace ℝ (Fin n))}
    (hU_sub : (U : Set (EuclideanSpace ℝ (Fin n))) ⊆ Metric.sphere 0 1) (hU_ne : U.Nonempty)
    (A : Matrix (Fin n) (Fin n) ℝ) :
    |U.sup' hU_ne fun x ↦ ⟪x, A.toEuclideanLin x⟫| ≤
      ‖A.toEuclideanLin.toContinuousLinearMap‖ := by
  obtain ⟨x₀, hx₀⟩ := id hU_ne
  have hx₀_norm : ‖x₀‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hU_sub hx₀
  exact abs_le.mpr
    ⟨(abs_le.mp (abs_inner_toEuclideanLin_le_opNorm A hx₀_norm hx₀_norm)).1.trans
        (Finset.le_sup' (fun x ↦ ⟪x, A.toEuclideanLin x⟫) hx₀),
      Finset.sup'_le hU_ne _ fun x hx ↦ (le_abs_self _).trans
        (abs_inner_toEuclideanLin_le_opNorm A
          (by simpa [Metric.mem_sphere, dist_zero_right] using hU_sub hx)
          (by simpa [Metric.mem_sphere, dist_zero_right] using hU_sub hx))⟩

private lemma wigner_net_M_integrable {n : ℕ} {U : Finset (EuclideanSpace ℝ (Fin n))}
    (hU_sub : (U : Set (EuclideanSpace ℝ (Fin n))) ⊆ Metric.sphere 0 1) (hU_ne : U.Nonempty)
    (hM_cont : Continuous (fun A : Matrix (Fin n) (Fin n) ℝ ↦
      U.sup' hU_ne fun x ↦ ⟪x, A.toEuclideanLin x⟫)) :
    Integrable (fun A : Matrix (Fin n) (Fin n) ℝ ↦ U.sup' hU_ne fun x ↦ ⟪x, A.toEuclideanLin x⟫)
      (stdGaussianMatrix n n) :=
  (integrable_opNorm_stdGaussianMatrix n n).mono' hM_cont.aestronglyMeasurable
    (ae_of_all _ fun A ↦ by rw [Real.norm_eq_abs]; exact wigner_net_M_abs_le hU_sub hU_ne A)

/-- Non-asymptotic expectation upper bound for the scaled maximal eigenvalue of a symmetrized
Gaussian Wigner matrix: `𝔼[xiPlusWig n A] ≤ √2` for all `n : ℕ`. -/
theorem wignerMax_expectation_le (n : ℕ) :
    ∫ A : Matrix (Fin n) (Fin n) ℝ, xiPlusWig n A ∂(stdGaussianMatrix n n) ≤ √2 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [xiPlusWig_zero, Real.sqrt_nonneg]
  · let E : ℝ := ∫ A : Matrix (Fin n) (Fin n) ℝ, xiPlusWig n A ∂(stdGaussianMatrix n n)
    let C : ℝ := ∫ A : Matrix (Fin n) (Fin n) ℝ,
      ‖A.toEuclideanLin.toContinuousLinearMap‖ ∂(stdGaussianMatrix n n)
    have hsqrt_pos : 0 < √(n : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)
    have hstep : ∀ k : ℕ, E ≤ √2 + (2 * C / √(n : ℝ)) * ((k : ℝ) + 3)⁻¹ := fun k ↦ by
      let η : ℝ≥0 := ⟨((k : ℝ) + 3)⁻¹, by positivity⟩
      have hη0 : 0 < η := by change (0 : ℝ) < ((k : ℝ) + 3)⁻¹; positivity
      obtain ⟨U, hU_sub, hU_cov, hU_ne, _⟩ := exists_symm_finset_isCover_sphere hn hη0
      obtain ⟨x₀, hx₀⟩ := id hU_ne
      let p₀ : ↥U := ⟨x₀, hx₀⟩
      have _ : Nonempty ↥U := ⟨p₀⟩
      let hI_ne : (Finset.univ : Finset ↥U).Nonempty := ⟨p₀, Finset.mem_univ p₀⟩
      let c : ↥U → Fin n × Fin n → ℝ := fun x q ↦ x.1 q.1 * x.1 q.2
      let v : ↥U → Fin n → ℝ := fun x i ↦ √2 * x.1 i
      let M : Matrix (Fin n) (Fin n) ℝ → ℝ := fun A ↦ U.sup' hU_ne fun x ↦ ⟪x, A.toEuclideanLin x⟫
      obtain ⟨hdiag, hcov, hM_eq, hM_cont, hU_abs⟩ :=
        wigner_net_cov_and_sup hU_sub hU_ne hI_ne
      have hM_int : Integrable M (stdGaussianMatrix n n) :=
        wigner_net_M_integrable hU_sub hU_ne hM_cont
      let Φ : (Fin n → ℝ) → ℝ := fun g ↦ √2 * √(∑ i : Fin n, g i ^ 2)
      have hΦ_int : Integrable Φ (Measure.pi fun _ : Fin n ↦ gaussianReal 0 1) :=
        (integrable_norm_chi n).const_mul (√2)
      have hU_ge : ∀ g, (Finset.univ.sup' hI_ne fun x : ↥U ↦ ∑ i, v x i * g i) ≤ Φ g :=
        fun g ↦ Finset.sup'_le _ _ fun x _ ↦ (le_abs_self _).trans (hU_abs g x)
      have hU_int : Integrable (fun g : Fin n → ℝ ↦
          Finset.univ.sup' hI_ne fun x : ↥U ↦ ∑ i, v x i * g i)
          (Measure.pi fun _ : Fin n ↦ gaussianReal 0 1) := by
        refine hΦ_int.mono' (Continuous.finset_sup'_apply hI_ne
          fun x _ ↦ by fun_prop).aestronglyMeasurable (ae_of_all _ fun g ↦ ?_)
        rw [Real.norm_eq_abs]
        exact abs_le.mpr ⟨(by linarith [(abs_le.mp (hU_abs g p₀)).1] : -(Φ g) ≤ _).trans
          (Finset.le_sup' (fun x : ↥U ↦ ∑ i, v x i * g i) (Finset.mem_univ p₀)), hU_ge g⟩
      have hslep : ∫ A, M A ∂(stdGaussianMatrix n n) ≤ √2 * √(n : ℝ) := by
        refine (matrixNetSlepian_integral_le c v hdiag hcov M hM_eq hM_int hΦ_int
          hU_int hU_ge).trans ?_
        dsimp only [Φ]; rw [integral_const_mul]
        exact mul_le_mul_of_nonneg_left (integral_norm_chi_le_sqrt n) (Real.sqrt_nonneg 2)
      have hint_sand : √(n : ℝ) * E ≤ ∫ A, M A ∂(stdGaussianMatrix n n) + 2 * (η : ℝ) * C := by
        have h1 := integral_mono ((integrable_xiPlusWig n).const_mul (√(n : ℝ)))
          (hM_int.add ((integrable_opNorm_stdGaussianMatrix n n).const_mul (2 * (η : ℝ))))
          fun A ↦ (xiPlusWig_net_sandwich hn hU_sub hU_cov hU_ne A).2
        dsimp only [Pi.add_apply] at h1
        rw [integral_const_mul,
          integral_add hM_int ((integrable_opNorm_stdGaussianMatrix n n).const_mul _),
          integral_const_mul] at h1
        exact h1
      have hmul := mul_le_mul_of_nonneg_left (hint_sand.trans (add_le_add hslep le_rfl))
        (inv_nonneg.mpr hsqrt_pos.le)
      rw [← mul_assoc, inv_mul_cancel₀ hsqrt_pos.ne', one_mul] at hmul
      refine hmul.trans_eq ?_
      change (√(n : ℝ))⁻¹ * (√2 * √(n : ℝ) + 2 * ((k : ℝ) + 3)⁻¹ * C) =
        √2 + (2 * C / √(n : ℝ)) * ((k : ℝ) + 3)⁻¹
      field_simp [hsqrt_pos.ne']
    have hlim : Tendsto (fun k : ℕ ↦ √2 + (2 * C / √(n : ℝ)) * ((k : ℝ) + 3)⁻¹)
        atTop (𝓝 √2) := by
      simpa using (tendsto_const_nhds (x := √2)).add
        (tendsto_inv_add_three.const_mul (2 * C / √(n : ℝ)))
    exact ge_of_tendsto hlim (Eventually.of_forall hstep)

/-- Asymptotic expectation upper bound for the Wigner maximal eigenvalue:
`Filter.limsup (fun n ↦ 𝔼[xiPlusWig n A]) atTop ≤ √2`. -/
theorem limsup_expectation_xiPlusWig_le :
    Filter.limsup (fun n : ℕ ↦
      ∫ A : Matrix (Fin n) (Fin n) ℝ, xiPlusWig n A ∂(stdGaussianMatrix n n)) atTop ≤ √2 := by
  have hcob : atTop.IsCoboundedUnder (· ≤ ·) (fun n : ℕ ↦
      ∫ A : Matrix (Fin n) (Fin n) ℝ, xiPlusWig n A ∂(stdGaussianMatrix n n)) := by
    refine (isBoundedUnder_of_eventually_ge (a := 0) (Eventually.of_forall fun n ↦ ?_))
      |>.isCoboundedUnder_le
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [xiPlusWig_zero]
    · have h0 : ∫ A : Matrix (Fin n) (Fin n) ℝ, A ⟨0, hn⟩ ⟨0, hn⟩ ∂(stdGaussianMatrix n n) =
          0 := by
        have heq : ∫ x : ℝ, x ∂((stdGaussianMatrix n n).map
            fun A : Matrix (Fin n) (Fin n) ℝ ↦ A ⟨0, hn⟩ ⟨0, hn⟩) =
            ∫ A : Matrix (Fin n) (Fin n) ℝ, A ⟨0, hn⟩ ⟨0, hn⟩ ∂(stdGaussianMatrix n n) :=
          integral_map (Matrix.measurable_apply.aemeasurable) continuous_id.aestronglyMeasurable
        rw [map_apply_stdGaussianMatrix n n ⟨0, hn⟩ ⟨0, hn⟩, integral_id_gaussianReal] at heq
        exact heq.symm
      have hint_entry : Integrable (fun A : Matrix (Fin n) (Fin n) ℝ ↦ A ⟨0, hn⟩ ⟨0, hn⟩)
          (stdGaussianMatrix n n) := by
        rw [stdGaussianMatrix_def]
        exact (memLp_apply_matrixNormalMeasure 0 1 1 (⟨0, hn⟩ : Fin n) (⟨0, hn⟩ : Fin n)
          1).integrable le_rfl
      have hle := integral_mono hint_entry ((integrable_xiPlusWig n).const_mul (√(n : ℝ)))
        (entry_le_sqrt_mul_xiPlusWig hn)
      rw [h0, integral_const_mul] at hle
      exact nonneg_of_mul_nonneg_right hle (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn))
  exact limsup_le_of_le hcob (Eventually.of_forall wignerMax_expectation_le)

end ExpectationBounds

/-! ### 2. Tail bounds, MGF comparison, and Wigner upper-edge LDP -/

section WignerMaxLDP

/-- Quantitative Gaussian tail lower bound on `P(u ≤ xiPlusWig n A)` for `0 < n` and `u : ℝ`. -/
theorem exp_neg_le_stdGaussianMatrix_xiPlusWig_Ici {n : ℕ} (hn : 0 < n) (u : ℝ) :
    Real.exp (-((|u * √(n : ℝ)| + 1) ^ 2 / 2 + 2)) ≤
      (stdGaussianMatrix n n).real {A : Matrix (Fin n) (Fin n) ℝ | u ≤ xiPlusWig n A} := by
  have hsqrt_pos : 0 < √(n : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)
  have hsub : {A : Matrix (Fin n) (Fin n) ℝ | u * √(n : ℝ) ≤ A ⟨0, hn⟩ ⟨0, hn⟩} ⊆
      {A : Matrix (Fin n) (Fin n) ℝ | u ≤ xiPlusWig n A} := fun A hA ↦ by
    have hle := hA.trans (entry_le_sqrt_mul_xiPlusWig hn A)
    rw [mul_comm u] at hle; exact le_of_mul_le_mul_left hle hsqrt_pos
  have hmeas_entry : Measurable (fun A : Matrix (Fin n) (Fin n) ℝ ↦ A ⟨0, hn⟩ ⟨0, hn⟩) := by
    fun_prop
  have hmeas : (stdGaussianMatrix n n)
      {A : Matrix (Fin n) (Fin n) ℝ | u * √(n : ℝ) ≤ A ⟨0, hn⟩ ⟨0, hn⟩} =
      (gaussianReal 0 1) (Set.Ici (u * √(n : ℝ))) := by
    rw [← map_apply_stdGaussianMatrix n n ⟨0, hn⟩ ⟨0, hn⟩,
      Measure.map_apply hmeas_entry measurableSet_Ici]; rfl
  exact (gaussianReal_real_Ici_ge_exp (u * √(n : ℝ))).trans_eq
    (by simp only [measureReal_def, hmeas]) |>.trans (measureReal_mono hsub (measure_ne_top _ _))

/-- Positivity of `P(u ≤ xiPlusWig n A)` for all `0 < n` and all `u : ℝ`. -/
theorem stdGaussianMatrix_xiPlusWig_Ici_pos {n : ℕ} (hn : 0 < n) (u : ℝ) :
    0 < (stdGaussianMatrix n n).real {A : Matrix (Fin n) (Fin n) ℝ | u ≤ xiPlusWig n A} :=
  lt_of_lt_of_le (Real.exp_pos _) (exp_neg_le_stdGaussianMatrix_xiPlusWig_Ici hn u)

/-- Exponential integrability of `exp (t * xiPlusWig n A)` under `stdGaussianMatrix n n` for
every `t : ℝ`. -/
theorem integrable_exp_mul_xiPlusWig (n : ℕ) (t : ℝ) :
    Integrable (fun A : Matrix (Fin n) (Fin n) ℝ ↦ Real.exp (t * xiPlusWig n A))
      (stdGaussianMatrix n n) := by
  have hcont : Continuous (fun A : Matrix (Fin n) (Fin n) ℝ ↦ Real.exp (t * xiPlusWig n A)) :=
    Real.continuous_exp.comp (continuous_const.mul (continuous_xiPlusWig n))
  refine (integrable_exp_mul_xiPlusSph n n |t|).mono' hcont.aestronglyMeasurable
    (ae_of_all _ fun A ↦ ?_)
  rw [Real.norm_of_nonneg (Real.exp_pos _).le]
  refine Real.exp_le_exp.mpr ?_
  calc t * xiPlusWig n A ≤ |t * xiPlusWig n A| := le_abs_self _
    _ = |t| * |xiPlusWig n A| := abs_mul t _
    _ ≤ |t| * xiPlusSph n n A :=
        mul_le_mul_of_nonneg_left (abs_xiPlusWig_le_xiPlusSph n A) (abs_nonneg t)

private lemma exp_neg_le_tail_bound {n : ℕ} (hn : 0 < n) (u : ℝ) :
    -(u ^ 2 + 3) ≤ (n : ℝ)⁻¹ * Real.log
      ((stdGaussianMatrix n n).real {A : Matrix (Fin n) (Fin n) ℝ | u ≤ xiPlusWig n A}) := by
  have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hn1 : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn
  have hlog := Real.log_le_log (Real.exp_pos _) (exp_neg_le_stdGaussianMatrix_xiPlusWig_Ici hn u)
  rw [Real.log_exp] at hlog
  have hsq_bnd : (|u * √(n : ℝ)| + 1) ^ 2 / 2 + 2 ≤ (u ^ 2 + 3) * (n : ℝ) := by
    have h2 : |u * √(n : ℝ)| ^ 2 = u ^ 2 * (n : ℝ) := by rw [sq_abs, mul_pow, Real.sq_sqrt hnR.le]
    nlinarith [sq_nonneg (|u * √(n : ℝ)| - 1)]
  have hmul := mul_le_mul_of_nonneg_left ((neg_le_neg hsq_bnd).trans hlog) (inv_nonneg.mpr hnR.le)
  refine le_trans ?_ hmul; field_simp [hnR.ne']; rfl

private lemma isCoboundedUnder_inv_mul_log_prob_xiPlusWig (u : ℝ) :
    atTop.IsCoboundedUnder (· ≤ ·) (fun n : ℕ ↦ (n : ℝ)⁻¹ * Real.log
      ((stdGaussianMatrix n n).real {A : Matrix (Fin n) (Fin n) ℝ | u ≤ xiPlusWig n A})) :=
  (isBoundedUnder_of_eventually_ge (a := -(u ^ 2 + 3))
    (eventually_gt_atTop 0 |>.mono fun _ hn ↦ exp_neg_le_tail_bound hn u)).isCoboundedUnder_le

private lemma truncated_wignerMax_prob_le {n : ℕ} (hn : 0 < n) {η : ℝ≥0} (hη0 : 0 < η)
    (u K : ℝ) {c3 : ℝ} (hc3 : 0 ≤ c3) :
    (stdGaussianMatrix n n).real
        ({A : Matrix (Fin n) (Fin n) ℝ | u ≤ xiPlusWig n A} ∩
          {A : Matrix (Fin n) (Fin n) ℝ | xiPlusSph n n A ≤ K}) ≤
      Real.exp (-(c3 ^ 2 * (n : ℝ) / 2) +
        Real.log (∫ g : Fin n → ℝ, Real.exp (c3 * √2 * √(n : ℝ) * √(∑ i : Fin n, g i ^ 2))
          ∂(Measure.pi fun _ : Fin n ↦ gaussianReal 0 1)) -
        c3 * (n : ℝ) * (u - 2 * (η : ℝ) * K)) := by
  have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hsqrt_pos : 0 < √(n : ℝ) := Real.sqrt_pos.mpr hnR
  obtain ⟨U, hU_sub, hU_cov, hU_ne, _⟩ := exists_symm_finset_isCover_sphere hn hη0
  obtain ⟨x₀, hx₀⟩ := id hU_ne
  let p₀ : ↥U := ⟨x₀, hx₀⟩
  have _ : Nonempty ↥U := ⟨p₀⟩
  let hI_ne : (Finset.univ : Finset ↥U).Nonempty := ⟨p₀, Finset.mem_univ p₀⟩
  let c : ↥U → Fin n × Fin n → ℝ := fun x q ↦ x.1 q.1 * x.1 q.2
  let v : ↥U → Fin n → ℝ := fun x i ↦ √2 * x.1 i
  let M : Matrix (Fin n) (Fin n) ℝ → ℝ := fun A ↦ U.sup' hU_ne fun x ↦ ⟪x, A.toEuclideanLin x⟫
  obtain ⟨hdiag, hcov, hM_eq, hM_cont, hU_abs⟩ :=
    wigner_net_cov_and_sup hU_sub hU_ne hI_ne
  let t : ℝ := c3 * √(n : ℝ); have ht : 0 ≤ t := by positivity
  let Φ : (Fin n → ℝ) → ℝ := fun g ↦ Real.exp (c3 * √2 * √(n : ℝ) * √(∑ i, g i ^ 2))
  have hΦ_int : Integrable Φ (Measure.pi fun _ : Fin n ↦ gaussianReal 0 1) :=
    integrable_exp_mul_sqrt_sum_sq_pi_gaussianReal n (c3 * √2 * √(n : ℝ))
  have hU_ge : ∀ g : Fin n → ℝ, (Finset.univ.sup' hI_ne fun x : ↥U ↦
      Real.exp (t * ∑ i, v x i * g i)) ≤ Φ g := fun g ↦
    Finset.sup'_le _ _ fun x _ ↦ Real.exp_le_exp.mpr
      ((mul_le_mul_of_nonneg_left ((le_abs_self _).trans (hU_abs g x)) ht).trans_eq
        (by dsimp only [t, v]; ring))
  have hU_int : Integrable (fun g : Fin n → ℝ ↦ Finset.univ.sup' hI_ne
      fun x : ↥U ↦ Real.exp (t * ∑ i, v x i * g i))
      (Measure.pi fun _ : Fin n ↦ gaussianReal 0 1) := by
    refine hΦ_int.mono' (Continuous.finset_sup'_apply hI_ne
      fun x _ ↦ by fun_prop).aestronglyMeasurable (ae_of_all _ fun g ↦ ?_)
    rw [Real.norm_of_nonneg ((Real.exp_pos _).le.trans (Finset.le_sup'
      (fun x : ↥U ↦ Real.exp (t * ∑ i, v x i * g i)) (Finset.mem_univ p₀)))]
    exact hU_ge g
  have hslep := matrixNetSlepian_exp_le c v hdiag hcov M hM_eq ht hΦ_int hU_int hU_ge
  have hM_exp_int : Integrable (fun A : Matrix (Fin n) (Fin n) ℝ ↦ Real.exp (t * M A))
      (stdGaussianMatrix n n) := by
    refine (integrable_exp_mul_sum_abs_stdGaussianMatrix n n t).mono'
      (Real.continuous_exp.comp (continuous_const.mul hM_cont)).aestronglyMeasurable
      (ae_of_all _ fun A ↦ ?_)
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
      (((le_abs_self _).trans (wigner_net_M_abs_le hU_sub hU_ne A)).trans
        (opNorm_toEuclideanLin_le_sum_abs A)) ht)
  let E1 : Set (Matrix (Fin n) (Fin n) ℝ) := {A | u ≤ xiPlusWig n A} ∩ {A | xiPlusSph n n A ≤ K}
  have hE1_meas : MeasurableSet E1 :=
    (measurableSet_le measurable_const (measurable_xiPlusWig n)).inter
      (measurableSet_le (measurable_xiPlusSph n n) measurable_const)
  have hE1_bound : ∀ A ∈ E1,
      Real.exp (c3 * (n : ℝ) * (u - 2 * (η : ℝ) * K)) ≤ Real.exp (t * M A) := fun A hA ↦ by
    refine Real.exp_le_exp.mpr ?_
    have hsand := (xiPlusWig_net_sandwich hn hU_sub hU_cov hU_ne A).2
    have hop : ‖A.toEuclideanLin.toContinuousLinearMap‖ ≤ √(n : ℝ) * K := by
      have h1 := mul_le_mul_of_nonneg_left hA.2 hsqrt_pos.le
      rwa [xiPlusSph_def, ← mul_assoc, mul_inv_cancel₀ hsqrt_pos.ne', one_mul] at h1
    have hwig : u * √(n : ℝ) ≤ √(n : ℝ) * xiPlusWig n A :=
      (mul_comm u _).symm ▸ mul_le_mul_of_nonneg_left hA.1 hsqrt_pos.le
    have hM_ge : (u - 2 * (η : ℝ) * K) * √(n : ℝ) ≤ M A := by
      have h2 := mul_le_mul_of_nonneg_left hop (by positivity : 0 ≤ 2 * (η : ℝ)); linarith
    have hid : c3 * (n : ℝ) * (u - 2 * (η : ℝ) * K) =
        t * ((u - 2 * (η : ℝ) * K) * √(n : ℝ)) := by
      calc c3 * (n : ℝ) * (u - 2 * (η : ℝ) * K)
          = c3 * (√(n : ℝ) * √(n : ℝ)) * (u - 2 * (η : ℝ) * K) := by
            rw [Real.mul_self_sqrt hnR.le]
        _ = t * ((u - 2 * (η : ℝ) * K) * √(n : ℝ)) := by dsimp only [t]; ring
    exact hid.symm ▸ (mul_le_mul_of_nonneg_left hM_ge ht)
  have hmarkov :
      Real.exp (c3 * (n : ℝ) * (u - 2 * (η : ℝ) * K)) * (stdGaussianMatrix n n).real E1 ≤
        ∫ A : Matrix (Fin n) (Fin n) ℝ, Real.exp (t * M A) ∂(stdGaussianMatrix n n) := calc
    Real.exp (c3 * (n : ℝ) * (u - 2 * (η : ℝ) * K)) * (stdGaussianMatrix n n).real E1
        = ∫ _ in E1, Real.exp (c3 * (n : ℝ) * (u - 2 * (η : ℝ) * K))
            ∂(stdGaussianMatrix n n) := by
          rw [setIntegral_const, smul_eq_mul, mul_comm]
    _ ≤ ∫ A in E1, Real.exp (t * M A) ∂(stdGaussianMatrix n n) := setIntegral_mono_on
        (integrableOn_const (measure_ne_top _ _)) hM_exp_int.integrableOn hE1_meas hE1_bound
    _ ≤ ∫ A, Real.exp (t * M A) ∂(stdGaussianMatrix n n) :=
        setIntegral_le_integral hM_exp_int (ae_of_all _ fun _ ↦ (Real.exp_pos _).le)
  have hIn_pos : 0 < ∫ g : Fin n → ℝ, Φ g ∂(Measure.pi fun _ : Fin n ↦ gaussianReal 0 1) :=
    integral_exp_pos (integrable_exp_mul_sqrt_sum_sq_pi_gaussianReal n (c3 * √2 * √(n : ℝ)))
  have hdiv := mul_le_mul_of_nonneg_left (hmarkov.trans hslep)
    (Real.exp_pos (-(c3 * (n : ℝ) * (u - 2 * (η : ℝ) * K)))).le
  rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul] at hdiv
  have ht_sq : -(t ^ 2 / 2) = -(c3 ^ 2 * (n : ℝ) / 2) := by
    dsimp only [t]; rw [mul_pow, Real.sq_sqrt hnR.le]
  refine hdiv.trans_eq ?_; conv_lhs => rhs; rw [← Real.exp_log hIn_pos]
  rw [ht_sq, ← Real.exp_add, ← Real.exp_add]; congr 1; dsimp only [Φ]; ring

/-- Variational exponential upper bound for the Wigner maximal eigenvalue tail probability
for every `u : ℝ` and `0 ≤ c3`. -/
theorem limsup_inv_mul_log_prob_xiPlusWig_le_phiWignerMax (u : ℝ) {c3 : ℝ} (hc3 : 0 ≤ c3) :
    Filter.limsup (fun n : ℕ ↦ (n : ℝ)⁻¹ * Real.log
        ((stdGaussianMatrix n n).real {A : Matrix (Fin n) (Fin n) ℝ | u ≤ xiPlusWig n A}))
      atTop ≤ phiWignerMax u c3 := by
  let L : ℝ := phiWignerMax u c3
  let p : ℕ → ℝ := fun n ↦
    (stdGaussianMatrix n n).real {A : Matrix (Fin n) (Fin n) ℝ | u ≤ xiPlusWig n A}
  let f : ℕ → ℝ := fun n ↦ (n : ℝ)⁻¹ * Real.log (p n)
  have hcob : atTop.IsCoboundedUnder (· ≤ ·) f := isCoboundedUnder_inv_mul_log_prob_xiPlusWig u
  obtain ⟨K, hK_gt, hK_lim⟩ :=
    exists_threshold_limsup_xiPlusSph_le (m := id) one_pos hm_id_tendsto (L - 1)
  have hK_pos : 0 < K := by linarith [Real.sqrt_nonneg (1 : ℝ)]
  let P2 : ℕ → ℝ := fun n ↦
    (stdGaussianMatrix n n).real {A : Matrix (Fin n) (Fin n) ℝ | K ≤ xiPlusSph n n A}
  have hP2_bdd : IsBoundedUnder (· ≤ ·) atTop (fun n : ℕ ↦ (n : ℝ)⁻¹ * Real.log (P2 n)) :=
    isBoundedUnder_of_eventually_le (a := 0) (Eventually.of_forall fun n ↦
      mul_nonpos_of_nonneg_of_nonpos (by positivity)
        (Real.log_nonpos measureReal_nonneg measureReal_le_one))
  have hstep : ∀ k : ℕ, Filter.limsup f atTop ≤ L + (2 * c3 * K + 1) * ((k : ℝ) + 3)⁻¹ :=
    fun k ↦ by
      let η : ℝ≥0 := ⟨((k : ℝ) + 3)⁻¹, by positivity⟩
      have hη0 : 0 < η := by change (0 : ℝ) < ((k : ℝ) + 3)⁻¹; positivity
      let B : ℝ := L + (2 * c3 * K + 1) * (η : ℝ)
      have hev_P2 : ∀ᶠ n : ℕ in atTop, P2 n ≤ Real.exp (n * B) := by
        have hB_gt : Filter.limsup (fun n : ℕ ↦ (n : ℝ)⁻¹ * Real.log (P2 n)) atTop < B := by
          have h1 : 0 < (2 * c3 * K + 1) * (η : ℝ) := by positivity
          exact lt_of_le_of_lt hK_lim (by linarith)
        filter_upwards [eventually_gt_atTop 0,
          eventually_lt_of_limsup_lt hB_gt hP2_bdd] with n hn hlt
        have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn
        have hlog_lt : Real.log (P2 n) < (n : ℝ) * B := by
          have := mul_lt_mul_of_pos_left hlt hnR
          rwa [← mul_assoc, mul_inv_cancel₀ hnR.ne', one_mul] at this
        exact (Real.exp_log (stdGaussianMatrix_xiPlusSph_Ici_pos hn hn K)).symm.le.trans
          (Real.exp_le_exp.mpr hlog_lt.le)
      let I_n : ℕ → ℝ := fun n ↦ ∫ g : Fin n → ℝ,
        Real.exp (c3 * √2 * √(n : ℝ) * √(∑ i : Fin n, g i ^ 2))
          ∂(Measure.pi fun _ : Fin n ↦ gaussianReal 0 1)
      let rhs : ℕ → ℝ := fun n ↦ -(c3 ^ 2 / 2) + (n : ℝ)⁻¹ * Real.log (I_n n) -
        c3 * (u - 2 * (η : ℝ) * K)
      have hrhs_tend : Tendsto rhs atTop (𝓝 (L + 2 * c3 * K * (η : ℝ))) := by
        have hI := tendsto_inv_mul_log_integral_exp_pos_norm_pi_gaussianReal (m := id) one_pos
          hm_id_tendsto (by positivity : 0 ≤ c3 * √2)
        have hlim_eq : -(c3 ^ 2 / 2) + phiPos (c3 * √2) 1 (hatGammaPos (c3 * √2) 1) -
            c3 * (u - 2 * (η : ℝ) * K) = L + 2 * c3 * K * (η : ℝ) := by
          dsimp only [L]; rw [phiWignerMax_def]; ring
        rw [← hlim_eq]; exact (tendsto_const_nhds.add hI).sub tendsto_const_nhds
      have hev_P1 : ∀ᶠ n : ℕ in atTop,
          (stdGaussianMatrix n n).real ({A | u ≤ xiPlusWig n A} ∩ {A | xiPlusSph n n A ≤ K}) ≤
            Real.exp (n * B) := by
        have hB_gt : L + 2 * c3 * K * (η : ℝ) < B := by
          dsimp only [B]; linarith [show (0 : ℝ) < (η : ℝ) from hη0]
        filter_upwards [eventually_gt_atTop 0, hrhs_tend (Iio_mem_nhds hB_gt)] with n hn hlt
        have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn
        refine (truncated_wignerMax_prob_le hn hη0 u K hc3).trans (Real.exp_le_exp.mpr ?_)
        have hexp_eq : -(c3 ^ 2 * (n : ℝ) / 2) + Real.log (I_n n) -
            c3 * (n : ℝ) * (u - 2 * (η : ℝ) * K) = (n : ℝ) * rhs n := by
          dsimp only [rhs]; field_simp [hnR.ne']
        rw [hexp_eq]; exact mul_le_mul_of_nonneg_left hlt.le hnR.le
      have hev_p : ∀ᶠ n : ℕ in atTop, f n ≤ (n : ℝ)⁻¹ * Real.log 2 + B := by
        filter_upwards [eventually_gt_atTop 0, hev_P1, hev_P2] with n hn hP1 hP2
        have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn
        have hsub : {A : Matrix (Fin n) (Fin n) ℝ | u ≤ xiPlusWig n A} ⊆
            ({A | u ≤ xiPlusWig n A} ∩ {A | xiPlusSph n n A ≤ K}) ∪
              {A | K ≤ xiPlusSph n n A} := fun A hA ↦ by
          rcases le_total (xiPlusSph n n A) K with hle | hge
          · exact Or.inl ⟨hA, hle⟩
          · exact Or.inr hge
        have hp_le : p n ≤ 2 * Real.exp ((n : ℝ) * B) := by
          have h1 := (measureReal_mono hsub (measure_ne_top _ _)).trans
            (measureReal_union_le (μ := stdGaussianMatrix n n) _ _)
          linarith [h1, hP1, hP2]
        have hlog := Real.log_le_log (stdGaussianMatrix_xiPlusWig_Ici_pos hn u) hp_le
        rw [Real.log_mul two_ne_zero (Real.exp_pos _).ne', Real.log_exp] at hlog
        have hmul := mul_le_mul_of_nonneg_left hlog (inv_nonneg.mpr hnR.le)
        dsimp only [f]; refine hmul.trans_eq ?_; field_simp [hnR.ne']
      have hlim_rhs : Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * Real.log 2 + B) atTop (𝓝 B) := by
        simpa using (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop |>.mul_const
          (Real.log 2)).add (tendsto_const_nhds (x := B))
      refine ((limsup_le_limsup hev_p hcob hlim_rhs.isBoundedUnder_le).trans_eq
        hlim_rhs.limsup_eq).trans_eq ?_
      dsimp only [B]; change L + (2 * c3 * K + 1) * ((k : ℝ) + 3)⁻¹ = _; ring
  have hlim : Tendsto (fun k : ℕ ↦ L + (2 * c3 * K + 1) * ((k : ℝ) + 3)⁻¹) atTop (𝓝 L) := by
    simpa using (tendsto_const_nhds (x := L)).add
      (tendsto_inv_add_three.const_mul (2 * c3 * K + 1))
  exact ge_of_tendsto hlim (Eventually.of_forall hstep)

/-- RDT large-deviation upper bound for the Wigner maximal eigenvalue for all `u : ℝ`:
`limsup n⁻¹ log ℙ(xiPlusWig n A ≥ u) ≤ -zetaWignerMax u`. -/
theorem wignerMax_ldp_upper_bound (u : ℝ) :
    Filter.limsup (fun n : ℕ ↦ (n : ℝ)⁻¹ * Real.log
        ((stdGaussianMatrix n n).real {A : Matrix (Fin n) (Fin n) ℝ | u ≤ xiPlusWig n A}))
      atTop ≤ -zetaWignerMax u := by
  rw [zetaWignerMax_def, neg_neg]
  refine le_csInf ⟨phiWignerMax u 0, 0, le_rfl, rfl⟩ ?_
  rintro _ ⟨c3, hc3, rfl⟩
  exact limsup_inv_mul_log_prob_xiPlusWig_le_phiWignerMax u hc3

/-- Coulomb gas specialization of the Wigner upper-edge LDP for `√2 ≤ u`, with strict positivity
of the rate function for `√2 < u`. -/
theorem wignerMax_ldp_coulomb {u : ℝ} (hu : √2 ≤ u) :
    Filter.limsup (fun n : ℕ ↦ (n : ℝ)⁻¹ * Real.log
        ((stdGaussianMatrix n n).real {A : Matrix (Fin n) (Fin n) ℝ | u ≤ xiPlusWig n A}))
      atTop ≤ -phiWignerMaxCoulomb u ∧
    (√2 < u → 0 < zetaWignerMax u ∧ 0 < phiWignerMaxCoulomb u) := by
  have heq : phiWignerMaxCoulomb u = zetaWignerMax u := phiWignerMaxCoulomb_eq_zetaWignerMax hu
  refine ⟨heq ▸ wignerMax_ldp_upper_bound u, fun hlt ↦ ?_⟩
  have hpos := zetaWignerMax_pos_of_gt hlt
  exact ⟨hpos, heq.symm ▸ hpos⟩

/-- Counterexample showing the omitted `√2` factor discrepancy in the intermediate MGF limit:
at `c3 = 1`, `n⁻¹ log 𝔼[exp(1 * √n * ‖g‖₂)]` converges to `phiPos 1 1 (hatGammaPos 1 1)`, which is
strictly less than `phiPos (1 * √2) 1 (hatGammaPos (1 * √2) 1)`. -/
theorem counterexample_eq_wigldpeq4_missing_sqrt2 :
    Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * Real.log
        (∫ g : Fin n → ℝ, Real.exp (1 * √(n : ℝ) * √(∑ i : Fin n, g i ^ 2))
          ∂(Measure.pi fun _ : Fin n ↦ gaussianReal 0 1)))
      atTop (𝓝 (phiPos 1 1 (hatGammaPos 1 1))) ∧
    phiPos 1 1 (hatGammaPos 1 1) < phiPos (1 * √2) 1 (hatGammaPos (1 * √2) 1) := by
  refine ⟨tendsto_inv_mul_log_integral_exp_pos_norm_pi_gaussianReal
    (m := id) one_pos hm_id_tendsto zero_le_one, ?_⟩
  let γ₂ : ℝ := hatGammaPos (1 * √2) 1
  have h1_lt_s2 : (1 : ℝ) < √2 :=
    (Real.sqrt_one.symm ▸ Real.sqrt_lt_sqrt zero_le_one (by norm_num : (1 : ℝ) < 2))
  have hγ₂_gt : 1 * √2 / 2 < γ₂ := div_two_lt_hatGammaPos (1 * √2) one_pos
  have hγ₂_pos : 0 < γ₂ := lt_trans (by positivity) hγ₂_gt
  have hmin : phiPos 1 1 (hatGammaPos 1 1) ≤ phiPos 1 1 γ₂ :=
    isMinOn_phiPos zero_le_one one_pos (by change (1 : ℝ) / 2 < γ₂; linarith)
  have harg_pos : 0 < 1 - 1 * √2 / (2 * γ₂) :=
    sub_pos.mpr ((div_lt_one (by positivity)).mpr (by linarith))
  have harg_lt : 1 - 1 * √2 / (2 * γ₂) < 1 - 1 / (2 * γ₂) := by gcongr; linarith
  have hlog_lt : Real.log (1 - 1 * √2 / (2 * γ₂)) < Real.log (1 - 1 / (2 * γ₂)) :=
    Real.log_lt_log harg_pos harg_lt
  have hlt : phiPos 1 1 γ₂ < phiPos (1 * √2) 1 γ₂ := by
    rw [phiPos_def, phiPos_def]
    have hmul : γ₂ * 1 < γ₂ * (1 * √2) := mul_lt_mul_of_pos_left (by linarith) hγ₂_pos
    linarith
  exact hmin.trans_lt hlt

end WignerMaxLDP

/-! ### 3. Wigner lower-edge symmetry and minimal eigenvalue LDP -/

section WignerMinSymmetry

/-- Scaled minimal eigenvalue `(√n)⁻¹ * inf_{‖x‖=1} ⟪x, (wignerMatrix A) x⟫` of the symmetrized
Wigner matrix `(1 / 2) • (Aᵀ + A)` (defined as `0` at `n = 0`). -/
def xiMinusWig (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  if 0 < n then
    (√(n : ℝ))⁻¹ * sInf {r : ℝ | ∃ x : EuclideanSpace ℝ (Fin n),
      ‖x‖ = 1 ∧ ⟪x, (wignerMatrix A).toEuclideanLin x⟫ = r}
  else 0

/-- Definitional unfolding of `xiMinusWig` for `0 < n`. -/
theorem xiMinusWig_def {n : ℕ} (hn : 0 < n) (A : Matrix (Fin n) (Fin n) ℝ) :
    xiMinusWig n A = (√(n : ℝ))⁻¹ * sInf {r : ℝ | ∃ x : EuclideanSpace ℝ (Fin n),
      ‖x‖ = 1 ∧ ⟪x, (wignerMatrix A).toEuclideanLin x⟫ = r} :=
  ite_eq_left_iff.mpr fun h ↦ absurd hn h

/-- At `n = 0`, `xiMinusWig` vanishes. -/
@[simp]
theorem xiMinusWig_zero (A : Matrix (Fin 0) (Fin 0) ℝ) : xiMinusWig 0 A = 0 :=
  ite_eq_right_iff.mpr fun h ↦ absurd h (Nat.lt_irrefl 0)

/-- Exact negation symmetry relating the minimal and maximal Wigner eigenvalues:
`xiMinusWig n A = -xiPlusWig n (-A)`. -/
theorem xiMinusWig_eq_neg_xiPlusWig_neg (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ) :
    xiMinusWig n A = -xiPlusWig n (-A) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [xiPlusWig_zero]
  · rw [xiMinusWig_def hn A, xiPlusWig_neg hn A, neg_neg]

/-- `xiMinusWig` is continuous in `A`. -/
@[fun_prop]
theorem continuous_xiMinusWig (n : ℕ) : Continuous (xiMinusWig n) := by
  have hfun : xiMinusWig n = fun A ↦ -xiPlusWig n (-A) :=
    funext (xiMinusWig_eq_neg_xiPlusWig_neg n)
  rw [hfun]; exact ((continuous_xiPlusWig n).comp continuous_neg).neg

/-- `xiMinusWig` is Borel measurable in `A`. -/
@[fun_prop]
theorem measurable_xiMinusWig (n : ℕ) : Measurable (xiMinusWig n) :=
  (continuous_xiMinusWig n).measurable

/-- Eigenvalue characterization of `xiMinusWig`: for `k + 1`, `xiMinusWig (k + 1) A` equals
`(√(k + 1))⁻¹ * λ_min(wignerMatrix A)`. -/
theorem xiMinusWig_eq_eigenvalues₀ (k : ℕ) (A : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ) :
    xiMinusWig (k + 1) A = (√((k + 1 : ℕ) : ℝ))⁻¹ *
      (isHermitian_wignerMatrix A).eigenvalues₀
        (Fin.cast (Fintype.card_fin (k + 1)).symm (Fin.last k)) := by
  let W : selfAdjoint.submodule ℝ (Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ) :=
    ⟨wignerMatrix A, isHermitian_wignerMatrix A⟩
  rw [xiMinusWig_def (Nat.succ_pos k) A, ← wishartMinEigenvalue_succ W]
  congr 1
  have hquad : ∀ x : EuclideanSpace ℝ (Fin (k + 1)),
      ⟪x, (wignerMatrix A).toEuclideanLin x⟫ = x.ofLp ⬝ᵥ (wignerMatrix A *ᵥ x.ofLp) := fun x ↦ by
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]
    simp [Matrix.toLpLin_apply]
  have hle : ∀ x : EuclideanSpace ℝ (Fin (k + 1)), ‖x‖ = 1 →
      wishartMinEigenvalue W ≤ ⟪x, (wignerMatrix A).toEuclideanLin x⟫ := fun x hx ↦ by
    have hxx : x.ofLp ⬝ᵥ x.ofLp = 1 := by
      simpa [dotProduct, sq, EuclideanSpace.real_norm_sq_eq] using
        (EuclideanSpace.real_norm_sq_eq x).symm.trans (by rw [hx, one_pow])
    rw [hquad]; simpa [W, hxx] using wishartMinEigenvalue_mul_dotProduct_le W x.ofLp
  obtain ⟨v, hv_dot, hv_eig⟩ := exists_unit_eigenvector_wishartMinEigenvalue W
  let x₀ : EuclideanSpace ℝ (Fin (k + 1)) := WithLp.toLp 2 v
  have hx₀_norm : ‖x₀‖ = 1 := by
    have hsq : ‖x₀‖ ^ 2 = 1 := by
      rw [EuclideanSpace.real_norm_sq_eq]; simpa [x₀, dotProduct, sq] using hv_dot
    nlinarith [norm_nonneg x₀]
  have hx₀_val : ⟪x₀, (wignerMatrix A).toEuclideanLin x₀⟫ = wishartMinEigenvalue W := by
    rw [hquad]
    change v ⬝ᵥ ((W : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ) *ᵥ v) = _
    rw [hv_eig, dotProduct_smul, smul_eq_mul, hv_dot, mul_one]
  exact le_antisymm
    (csInf_le ⟨wishartMinEigenvalue W, fun r ⟨x, hx, hr⟩ ↦ hr ▸ hle x hx⟩ ⟨x₀, hx₀_norm, hx₀_val⟩)
    (le_csInf ⟨_, x₀, hx₀_norm, rfl⟩ fun r ⟨x, hx, hr⟩ ↦ hr ▸ hle x hx)

/-- Exact lower-tail symmetry under `stdGaussianMatrix n n`:
`ℙ(xiMinusWig n A ≤ u) = ℙ(-u ≤ xiPlusWig n A)`. -/
theorem stdGaussianMatrix_xiMinusWig_Iic_eq (n : ℕ) (u : ℝ) :
    (stdGaussianMatrix n n).real {A : Matrix (Fin n) (Fin n) ℝ | xiMinusWig n A ≤ u} =
      (stdGaussianMatrix n n).real {A : Matrix (Fin n) (Fin n) ℝ | -u ≤ xiPlusWig n A} := by
  have hpre : (-·) ⁻¹' {B : Matrix (Fin n) (Fin n) ℝ | -u ≤ xiPlusWig n B} =
      {A : Matrix (Fin n) (Fin n) ℝ | xiMinusWig n A ≤ u} := by
    ext A; simp only [Set.mem_preimage, Set.mem_ofPred_eq, xiMinusWig_eq_neg_xiPlusWig_neg]
    exact neg_le
  have hmeas_set : MeasurableSet {B : Matrix (Fin n) (Fin n) ℝ | -u ≤ xiPlusWig n B} :=
    measurableSet_le measurable_const (measurable_xiPlusWig n)
  rw [← hpre]
  have hmap := Measure.map_apply (μ := stdGaussianMatrix n n) continuous_neg.measurable hmeas_set
  rw [map_neg_stdGaussianMatrix n n] at hmap
  simp only [measureReal_def, hmap]

/-- RDT large-deviation upper bound for the Wigner minimal eigenvalue for all `u : ℝ`:
`limsup n⁻¹ log ℙ(xiMinusWig n A ≤ u) ≤ -zetaWignerMin u`. -/
theorem wignerMin_ldp_upper_bound (u : ℝ) :
    Filter.limsup (fun n : ℕ ↦ (n : ℝ)⁻¹ * Real.log
        ((stdGaussianMatrix n n).real {A : Matrix (Fin n) (Fin n) ℝ | xiMinusWig n A ≤ u}))
      atTop ≤ -zetaWignerMin u := by
  simp_rw [stdGaussianMatrix_xiMinusWig_Iic_eq]; rw [zetaWignerMin_def]
  exact wignerMax_ldp_upper_bound (-u)

/-- Coulomb gas specialization of the Wigner lower-edge LDP for `u ≤ -√2`, with strict positivity
of the rate function for `u < -√2`. -/
theorem wignerMin_ldp_coulomb {u : ℝ} (hu : u ≤ -√2) :
    Filter.limsup (fun n : ℕ ↦ (n : ℝ)⁻¹ * Real.log
        ((stdGaussianMatrix n n).real {A : Matrix (Fin n) (Fin n) ℝ | xiMinusWig n A ≤ u}))
      atTop ≤ -phiWignerMinCoulomb u ∧
    (u < -√2 → 0 < zetaWignerMin u ∧ 0 < phiWignerMinCoulomb u) := by
  have heq : phiWignerMinCoulomb u = zetaWignerMin u := phiWignerMinCoulomb_eq_zetaWignerMin hu
  refine ⟨heq ▸ wignerMin_ldp_upper_bound u, fun hlt ↦ ?_⟩
  have hpos := zetaWignerMax_pos_of_gt (by linarith : √2 < -u)
  rw [← zetaWignerMin_def u] at hpos
  exact ⟨hpos, heq.symm ▸ hpos⟩

end WignerMinSymmetry

/-! ### 4. Numerical verification for Table 3 -/

section NumericalVerification

private lemma wigner_table3_row {u c3T g1T zT S_lo S_hi l_lo l_hi s2_lo s2_hi : ℝ}
    (hu : √2 ≤ u) (hs2_lo : s2_lo ≤ √2) (hs2_hi : √2 ≤ s2_hi) (hs2_nn : 0 ≤ s2_lo)
    (hS_lo : S_lo ≤ √(u ^ 2 - 2)) (hS_hi : √(u ^ 2 - 2) ≤ S_hi) (hS_nn : 0 ≤ S_lo)
    (hl_lo : l_lo ≤ Real.log ((u + √(u ^ 2 - 2)) * √2 / 2))
    (hl_hi : Real.log ((u + √(u ^ 2 - 2)) * √2 / 2) ≤ l_hi)
    (hc3_1 : c3T - 1e-4 < S_lo) (hc3_2 : S_hi < c3T + 1e-4)
    (hg1_1 : g1T - 1e-4 < (u + S_lo) * s2_lo / 4)
    (hg1_2 : (u + S_hi) * s2_hi / 4 < g1T + 1e-4)
    (hz_1 : zT - 1e-4 < u * S_lo / 2 - l_hi) (hz_2 : u * S_hi / 2 - l_lo < zT + 1e-4) :
    |hatC3WignerMax u - c3T| < 1e-4 ∧
      |hatGammaPos (hatC3WignerMax u * √2) 1 - g1T| < 1e-4 ∧
      |zetaWignerMax u - zT| < 1e-4 ∧ |phiWignerMaxCoulomb u - zT| < 1e-4 ∧
      |zetaWignerMin (-u) - zT| < 1e-4 ∧ |phiWignerMinCoulomb (-u) - zT| < 1e-4 := by
  let S := √(u ^ 2 - 2)
  have h2 : √2 ^ 2 = 2 := Real.sq_sqrt zero_le_two
  have hsqrt2_pos : (0 : ℝ) < √2 := Real.sqrt_pos.mpr zero_lt_two
  have hu_pos : 0 < u := lt_of_lt_of_le hsqrt2_pos hu
  have hdiff : 0 ≤ u ^ 2 - 2 := by nlinarith [Real.sqrt_nonneg 2, h2]
  have hs : √((S * √2) ^ 2 + 4 * 1) = u * √2 := by
    have hid : (S * √2) ^ 2 + 4 * 1 = (u * √2) ^ 2 := by
      dsimp only [S]; nlinarith [Real.sq_sqrt hdiff, h2]
    rw [hid, Real.sqrt_sq (by positivity)]
  have hdiv_eq : (u + S) / √2 = (u + S) * √2 / 2 := by field_simp [hsqrt2_pos.ne']; rw [h2]
  have hgamma : hatGammaPos (hatC3WignerMax u * √2) 1 = (u + S) * √2 / 4 := by
    rw [hatC3WignerMax_def, hatGammaPos_def, hs]; ring
  have hzeta : zetaWignerMax u = u * S / 2 - Real.log ((u + S) * √2 / 2) := by
    rw [zetaWignerMax_eq_closed hu, hdiv_eq]
  have hcoul := phiWignerMaxCoulomb_eq_zetaWignerMax hu
  have hmin1 : zetaWignerMin (-u) = zetaWignerMax u := by rw [zetaWignerMin_def, neg_neg]
  have hmin2 : phiWignerMinCoulomb (-u) = zetaWignerMax u := by
    rw [phiWignerMinCoulomb_def, neg_neg, hcoul]
  have hg_lo : (u + S_lo) * s2_lo / 4 ≤ (u + S) * √2 / 4 := by nlinarith
  have hg_hi : (u + S) * √2 / 4 ≤ (u + S_hi) * s2_hi / 4 := by nlinarith
  have hz_bnd : |zetaWignerMax u - zT| < 1e-4 := by
    have huS_lo : u * S_lo / 2 ≤ u * S / 2 := by nlinarith
    have huS_hi : u * S / 2 ≤ u * S_hi / 2 := by nlinarith
    rw [hzeta, abs_lt]; constructor <;> linarith
  refine ⟨?_, ?_, hz_bnd, hcoul ▸ hz_bnd, hmin1 ▸ hz_bnd, hmin2 ▸ hz_bnd⟩
  · rw [hatC3WignerMax_def, abs_lt]; constructor <;> linarith
  · rw [hgamma, abs_lt]; constructor <;> linarith

/-- Verified `< 1e-4` rational enclosures for `hatC3WignerMax`,
`hatGammaPos (hatC3WignerMax u * √2) 1`, `zetaWignerMax`, `phiWignerMaxCoulomb`,
`zetaWignerMin (-u)`, and `phiWignerMinCoulomb (-u)` at `u ∈ {1.7342, 2.2342, 2.7342}`. -/
theorem table3_wigner_enclosures :
    (|hatC3WignerMax 1.7342 - 1.0037| < 1e-4 ∧
      |hatGammaPos (hatC3WignerMax 1.7342 * √2) 1 - 0.9680| < 1e-4 ∧
      |zetaWignerMax 1.7342 - 0.2097| < 1e-4 ∧
      |phiWignerMaxCoulomb 1.7342 - 0.2097| < 1e-4 ∧
      |zetaWignerMin (-1.7342) - 0.2097| < 1e-4 ∧
      |phiWignerMinCoulomb (-1.7342) - 0.2097| < 1e-4) ∧
    (|hatC3WignerMax 2.2342 - 1.7296| < 1e-4 ∧
      |hatGammaPos (hatC3WignerMax 2.2342 * √2) 1 - 1.4014| < 1e-4 ∧
      |zetaWignerMax 2.2342 - 0.9016| < 1e-4 ∧
      |phiWignerMaxCoulomb 2.2342 - 0.9016| < 1e-4 ∧
      |zetaWignerMin (-2.2342) - 0.9016| < 1e-4 ∧
      |phiWignerMinCoulomb (-2.2342) - 0.9016| < 1e-4) ∧
    (|hatC3WignerMax 2.7342 - 2.3401| < 1e-4 ∧
      |hatGammaPos (hatC3WignerMax 2.7342 * √2) 1 - 1.7940| < 1e-4 ∧
      |zetaWignerMax 2.7342 - 1.9215| < 1e-4 ∧
      |phiWignerMaxCoulomb 2.7342 - 1.9215| < 1e-4 ∧
      |zetaWignerMin (-2.7342) - 1.9215| < 1e-4 ∧
      |phiWignerMinCoulomb (-2.7342) - 1.9215| < 1e-4) := by
  have hs2 : (1.414213 : ℝ) ≤ √2 ∧ √2 ≤ 1.414214 :=
    ⟨Real.le_sqrt_of_sq_le (by norm_num), Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩⟩
  have hS1 : (1.003717 : ℝ) ≤ √((1.7342 : ℝ) ^ 2 - 2) ∧ √((1.7342 : ℝ) ^ 2 - 2) ≤ 1.003718 :=
    ⟨Real.le_sqrt_of_sq_le (by norm_num), Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩⟩
  have hS2 : (1.729638 : ℝ) ≤ √((2.2342 : ℝ) ^ 2 - 2) ∧ √((2.2342 : ℝ) ^ 2 - 2) ≤ 1.729639 :=
    ⟨Real.le_sqrt_of_sq_le (by norm_num), Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩⟩
  have hS3 : (2.340053 : ℝ) ≤ √((2.7342 : ℝ) ^ 2 - 2) ∧ √((2.7342 : ℝ) ^ 2 - 2) ≤ 2.340054 :=
    ⟨Real.le_sqrt_of_sq_le (by norm_num), Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩⟩
  have hl1 := log_enclosure_of_bounds (k := 0) (x := (1.7342 + √((1.7342 : ℝ) ^ 2 - 2)) * √2 / 2)
    (xLo := (1.7342 + 1.003717) * 1.414213 / 2) (xHi := (1.7342 + 1.003718) * 1.414214 / 2)
    (lo := 0.660614) (hi := 0.660628) (by norm_num) (by nlinarith [hs2.1, hS1.1])
    (by nlinarith [hs2.2, hS1.2]) (by norm_num) (by norm_num) (by norm_num)
  have hl2 := log_enclosure_of_bounds (k := 1) (x := (2.2342 + √((2.2342 : ℝ) ^ 2 - 2)) * √2 / 2)
    (xLo := (2.2342 + 1.729638) * 1.414213 / 2) (xHi := (2.2342 + 1.729639) * 1.414214 / 2)
    (lo := 1.030637) (hi := 1.030641) (by norm_num) (by nlinarith [hs2.1, hS2.1])
    (by nlinarith [hs2.2, hS2.2]) (by norm_num) (by norm_num) (by norm_num)
  have hl3 := log_enclosure_of_bounds (k := 1) (x := (2.7342 + √((2.7342 : ℝ) ^ 2 - 2)) * √2 / 2)
    (xLo := (2.7342 + 2.340053) * 1.414213 / 2) (xHi := (2.7342 + 2.340054) * 1.414214 / 2)
    (lo := 1.277601) (hi := 1.277608) (by norm_num) (by nlinarith [hs2.1, hS3.1])
    (by nlinarith [hs2.2, hS3.2]) (by norm_num) (by norm_num) (by norm_num)
  refine ⟨?_, ?_, ?_⟩
  · exact wigner_table3_row (by linarith [hs2.2]) hs2.1 hs2.2 (by norm_num) hS1.1 hS1.2
      (by norm_num) hl1.1 hl1.2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
  · exact wigner_table3_row (by linarith [hs2.2]) hs2.1 hs2.2 (by norm_num) hS2.1 hS2.2
      (by norm_num) hl2.1 hl2.2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
  · exact wigner_table3_row (by linarith [hs2.2]) hs2.1 hs2.2 (by norm_num) hS3.1 hS3.2
      (by norm_num) hl3.1 hl3.2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)

end NumericalVerification

end Papers.arxiv_2606_25501
