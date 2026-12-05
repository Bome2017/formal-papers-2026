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

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Topology.Order.Lattice
import TauCeti.MeasureTheory.Integral.Pi

/-!
# Wishart Maximal Singular Value Expectation and Large Deviation Upper Bound

Under standard Lean axioms, this module formalizes the Random Duality Theory (RDT) upper bounds
for the maximal scaled singular value `xiPlusSph m n A` of a standard real Gaussian `m × n` matrix
`A` under `stdGaussianMatrix m n`: the non-asymptotic and asymptotic expectation upper bounds, the
symmetric `η`-net exponential MGF comparison, the logarithmic large-deviation upper bound for all
real thresholds `u` and proportional aspect ratios `m n / n → α > 0`, the Coulomb gas
specialization for `1 ≤ α` and `√α + 1 ≤ u`, the existence of arbitrarily sharp exponential tail
thresholds, and rigorous rational enclosures for the numerical rate-function evaluations.

## Main declarations

* `Papers.arxiv_2606_25501.wishartMax_expectation_le`, `limsup_expectation_xiPlusSph_le`:
  finite-`(m, n)` and asymptotic expectation upper bounds for `xiPlusSph`.
* `Papers.arxiv_2606_25501.wishartMax_net_mgf_le`,
  `limsup_inv_mul_log_prob_xiPlusSph_le_phiWishartMax`:
  symmetric `η`-net MGF bound and variational Chernoff upper bound via `phiWishartMax`.
* `Papers.arxiv_2606_25501.wishartMax_ldp_upper_bound`, `wishartMax_ldp_coulomb`,
  `exists_threshold_limsup_xiPlusSph_le`:
  RDT large-deviation upper bound, Coulomb gas specialization, and exterior tail thresholds.
* `Papers.arxiv_2606_25501.log_one_add_div_one_sub_bounds`, `log_enclosure_of_bounds`,
  `table1_wishartMax_enclosures`:
  Taylor–artanh logarithm bounds and `< 5e-5` rational enclosures at `α = 4, u ∈ {4, 5, 6}`.

## Source correspondence

* Stojnic, M. (2026), *An RDT based approach to large deviations of Wishart and Wigner matrices
  spectral edges*, `arXiv:2606.25501`:
  - Section 2.1 (`(eq:mt5a1)`): `wishartMax_expectation_le`, `limsup_expectation_xiPlusSph_le`.
  - Section 2.1 (`(eq:mr1)`–`(eq:mr9)`, `(eq:ldpeq2)`–`(eq:ldpeq6)`): `wishartMax_net_mgf_le`,
    `limsup_inv_mul_log_prob_xiPlusSph_le_phiWishartMax`.
  - Section 2.1 (Theorem 1, `(eq:thm1eq1)`, `(eq:thm1eq2)`):
    `wishartMax_ldp_upper_bound`, `exists_threshold_limsup_xiPlusSph_le`.
  - Section 2.3.1 (Table 1): `wishartMax_ldp_coulomb`,
    `table1_wishartMax_enclosures`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set TauCeti TauCeti.Probability
open scoped BigOperators ENNReal Matrix NNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2606_25501

/-! ### 1. Symmetric net comparison and expectation upper bounds -/

section ExpectationBounds

private lemma inv_add_three_bounds (k : ℕ) :
    let η : ℝ≥0 := ⟨((k : ℝ) + 3)⁻¹, by positivity⟩
    0 < η ∧ η < (1 / 2 : ℝ≥0) ∧ 0 < 1 - 2 * (η : ℝ) := by
  intro η
  have h1 : η < (1 / 2 : ℝ≥0) := by
    change ((k : ℝ) + 3)⁻¹ < (1 / 2 : ℝ)
    rw [inv_lt_comm₀ (by positivity) (by positivity)]; linarith
  exact ⟨by change (0 : ℝ) < ((k : ℝ) + 3)⁻¹; positivity, h1,
    by linarith [show (η : ℝ) < 1 / 2 from h1]⟩

private lemma tendsto_inv_add_three :
    Tendsto (fun k : ℕ ↦ ((k : ℝ) + 3)⁻¹) atTop (𝓝 0) :=
  tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)

private lemma eventually_pos_m_and_n {m : ℕ → ℕ} {α : ℝ} (hα : 0 < α)
    (hm : Tendsto (fun n : ℕ ↦ (m n : ℝ) / n) atTop (𝓝 α)) :
    ∀ᶠ n : ℕ in atTop, 0 < m n ∧ 0 < n := by
  filter_upwards [eventually_gt_atTop 0, hm (Ioi_mem_nhds hα)] with n hn hdiv
  have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hmR : (0 : ℝ) < m n := by
    rcases div_pos_iff.mp hdiv with ⟨h1, _⟩ | ⟨_, h2⟩ <;> linarith
  exact ⟨Nat.cast_pos.mp hmR, hn⟩

private lemma net_cov_diag_and_off {m n : ℕ}
    {U : Finset (EuclideanSpace ℝ (Fin n))} {V : Finset (EuclideanSpace ℝ (Fin m))}
    (hU_sub : (U : Set (EuclideanSpace ℝ (Fin n))) ⊆ Metric.sphere 0 1)
    (hV_sub : (V : Set (EuclideanSpace ℝ (Fin m))) ⊆ Metric.sphere 0 1) :
    (∀ p : ↥(U ×ˢ V),
      ∑ a : Fin m ⊕ Fin n, (Sum.elim (fun i ↦ p.1.2 i) (fun j ↦ p.1.1 j) a) ^ 2 =
        ∑ q : Fin m × Fin n, (p.1.2 q.1 * p.1.1 q.2) ^ 2 + 1) ∧
      (∀ p₁ p₂ : ↥(U ×ˢ V),
        ∑ a : Fin m ⊕ Fin n,
          Sum.elim (fun i ↦ p₁.1.2 i) (fun j ↦ p₁.1.1 j) a *
            Sum.elim (fun i ↦ p₂.1.2 i) (fun j ↦ p₂.1.1 j) a ≤
          ∑ r : Fin m × Fin n,
            (p₁.1.2 r.1 * p₁.1.1 r.2) * (p₂.1.2 r.1 * p₂.1.1 r.2) + 1) := by
  have hnorm : ∀ p : ↥(U ×ˢ V), ‖p.1.1‖ = 1 ∧ ‖p.1.2‖ = 1 := fun p ↦
    let ⟨hp1, hp2⟩ := Finset.mem_product.mp p.2
    ⟨by simpa [Metric.mem_sphere, dist_zero_right] using hU_sub hp1,
      by simpa [Metric.mem_sphere, dist_zero_right] using hV_sub hp2⟩
  have hdot_u : ∀ p₁ p₂ : ↥(U ×ˢ V),
      ∑ a : Fin m ⊕ Fin n, Sum.elim (fun i ↦ p₁.1.2 i) (fun j ↦ p₁.1.1 j) a *
          Sum.elim (fun i ↦ p₂.1.2 i) (fun j ↦ p₂.1.1 j) a =
        ⟪p₁.1.2, p₂.1.2⟫ + ⟪p₁.1.1, p₂.1.1⟫ := fun p₁ p₂ ↦ by
    rw [Fintype.sum_sum_type]; simp only [Sum.elim_inl, Sum.elim_inr]
    rw [← inner_euclideanSpace_eq_sum p₁.1.2 p₂.1.2, ← inner_euclideanSpace_eq_sum p₁.1.1 p₂.1.1]
  have hdot_c : ∀ p₁ p₂ : ↥(U ×ˢ V),
      ∑ r : Fin m × Fin n, (p₁.1.2 r.1 * p₁.1.1 r.2) * (p₂.1.2 r.1 * p₂.1.1 r.2) + 1 =
        ⟪p₁.1.1, p₂.1.1⟫ * ⟪p₁.1.2, p₂.1.2⟫ + 1 := fun p₁ p₂ ↦ by
    rw [Fintype.sum_prod_type]
    have hmul : (∑ i : Fin m, ∑ j : Fin n, (p₁.1.2 i * p₁.1.1 j) * (p₂.1.2 i * p₂.1.1 j)) =
        (∑ i : Fin m, p₁.1.2 i * p₂.1.2 i) * (∑ j : Fin n, p₁.1.1 j * p₂.1.1 j) := by
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun i _ ↦ by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hmul, ← inner_euclideanSpace_eq_sum p₁.1.2 p₂.1.2,
      ← inner_euclideanSpace_eq_sum p₁.1.1 p₂.1.1, mul_comm]
  refine ⟨fun p ↦ ?_, fun p₁ p₂ ↦ ?_⟩
  · simp_rw [sq]
    rw [hdot_u p p, hdot_c p p, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq,
      (hnorm p).1, (hnorm p).2]; ring
  · rw [hdot_u p₁ p₂, hdot_c p₁ p₂]
    exact wishart_cov_sub_nonneg (hnorm p₁).1 (hnorm p₂).1 (hnorm p₁).2 (hnorm p₂).2

private lemma net_sup_eq_and_bound {m n : ℕ}
    {U : Finset (EuclideanSpace ℝ (Fin n))} {V : Finset (EuclideanSpace ℝ (Fin m))}
    (hU_sub : (U : Set (EuclideanSpace ℝ (Fin n))) ⊆ Metric.sphere 0 1) (hU_ne : U.Nonempty)
    (hV_sub : (V : Set (EuclideanSpace ℝ (Fin m))) ⊆ Metric.sphere 0 1) (hV_ne : V.Nonempty)
    (hI_ne : (Finset.univ : Finset ↥(U ×ˢ V)).Nonempty) :
    (∀ A : Matrix (Fin m) (Fin n) ℝ,
      ((U ×ˢ V).sup' (hU_ne.product hV_ne) fun p ↦ ⟪p.2, A.toEuclideanLin p.1⟫) =
        Finset.univ.sup' hI_ne fun p : ↥(U ×ˢ V) ↦
          ∑ q : Fin m × Fin n, (p.1.2 q.1 * p.1.1 q.2) * A q.1 q.2) ∧
      Continuous (fun A : Matrix (Fin m) (Fin n) ℝ ↦
        (U ×ˢ V).sup' (hU_ne.product hV_ne) fun p ↦ ⟪p.2, A.toEuclideanLin p.1⟫) ∧
      (∀ (g : Fin m ⊕ Fin n → ℝ) (p : ↥(U ×ˢ V)),
        |∑ a : Fin m ⊕ Fin n, Sum.elim (fun i ↦ p.1.2 i) (fun j ↦ p.1.1 j) a * g a| ≤
          √(∑ i : Fin m, g (.inl i) ^ 2) + √(∑ j : Fin n, g (.inr j) ^ 2)) := by
  refine ⟨fun A ↦ le_antisymm ?_ ?_, ?_, fun g p ↦ ?_⟩
  · refine Finset.sup'_le (hU_ne.product hV_ne) _ fun p hp ↦ ?_
    rw [inner_toEuclideanLin_eq_sum]
    exact Finset.le_sup' (fun p : ↥(U ×ˢ V) ↦
      ∑ q : Fin m × Fin n, (p.1.2 q.1 * p.1.1 q.2) * A q.1 q.2) (Finset.mem_univ ⟨p, hp⟩)
  · refine Finset.sup'_le hI_ne _ fun p _ ↦ ?_
    rw [← inner_toEuclideanLin_eq_sum]
    exact Finset.le_sup' (fun q : _ × _ ↦ ⟪q.2, A.toEuclideanLin q.1⟫) p.2
  · refine Continuous.finset_sup'_apply
        (f := fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) ↦
          fun A : Matrix (Fin m) (Fin n) ℝ ↦ ⟪p.2, A.toEuclideanLin p.1⟫)
        (hU_ne.product hV_ne) fun p _ ↦ LinearMap.continuous_of_finiteDimensional
        ({ toFun := fun A ↦ ⟪p.2, A.toEuclideanLin p.1⟫
           map_add' := fun A B ↦ by simp [map_add, inner_add_right]
           map_smul' := fun c A ↦ by simp [map_smul, inner_smul_right] } :
          Matrix (Fin m) (Fin n) ℝ →ₗ[ℝ] ℝ)
  · obtain ⟨hp1, hp2⟩ := Finset.mem_product.mp p.2
    have hx : ‖p.1.1‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hU_sub hp1
    have hy : ‖p.1.2‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hV_sub hp2
    rw [Fintype.sum_sum_type]; simp only [Sum.elim_inl, Sum.elim_inr]
    exact (abs_add_le _ _).trans (add_le_add
      (abs_sum_mul_le_sqrt_sum_sq hy fun i ↦ g (.inl i))
      (abs_sum_mul_le_sqrt_sum_sq hx fun j ↦ g (.inr j)))

/-- Non-asymptotic expectation upper bound for the scaled maximal singular value of a standard
Gaussian `m × n` matrix (`0 < m, 0 < n`). -/
theorem wishartMax_expectation_le {m n : ℕ} (hm : 0 < m) (hn : 0 < n) :
    ∫ A : Matrix (Fin m) (Fin n) ℝ, xiPlusSph m n A ∂(stdGaussianMatrix m n) ≤
      (√(m : ℝ) + √(n : ℝ)) / √(n : ℝ) := by
  let E : ℝ := ∫ A : Matrix (Fin m) (Fin n) ℝ, xiPlusSph m n A ∂(stdGaussianMatrix m n)
  have hstep : ∀ k : ℕ,
      (1 - 2 * ((k : ℝ) + 3)⁻¹) * E ≤ (√(m : ℝ) + √(n : ℝ)) / √(n : ℝ) := fun k ↦ by
    let η : ℝ≥0 := ⟨((k : ℝ) + 3)⁻¹, by positivity⟩
    obtain ⟨hη0, hη, h12η⟩ := inv_add_three_bounds k
    obtain ⟨U, hU_sub, hU_cov, hU_ne, _⟩ := exists_symm_finset_isCover_sphere hn hη0
    obtain ⟨V, hV_sub, hV_cov, hV_ne, hV_sym⟩ := exists_symm_finset_isCover_sphere hm hη0
    let I := ↥(U ×ˢ V)
    let ⟨x₀, hx₀⟩ := hU_ne; let ⟨y₀, hy₀⟩ := hV_ne
    let p₀ : I := ⟨(x₀, y₀), Finset.mem_product.mpr ⟨hx₀, hy₀⟩⟩
    let _ : Nonempty I := ⟨p₀⟩
    let c : I → Fin m × Fin n → ℝ := fun p q ↦ p.1.2 q.1 * p.1.1 q.2
    let u : I → Fin m ⊕ Fin n → ℝ := fun p ↦ Sum.elim (fun i ↦ p.1.2 i) (fun j ↦ p.1.1 j)
    let M : Matrix (Fin m) (Fin n) ℝ → ℝ :=
      fun A ↦ (U ×ˢ V).sup' (hU_ne.product hV_ne) fun p ↦ ⟪p.2, A.toEuclideanLin p.1⟫
    obtain ⟨hdiag, hcov⟩ := net_cov_diag_and_off hU_sub hV_sub
    obtain ⟨hM_eq, hM_cont, hU_abs⟩ :=
      net_sup_eq_and_bound hU_sub hU_ne hV_sub hV_ne ⟨p₀, Finset.mem_univ p₀⟩
    have hM_sand := xiPlusSph_net_sandwich hη hU_sub hU_cov hU_ne hV_sub hV_cov hV_ne hV_sym
    have hM_int : Integrable M (stdGaussianMatrix m n) := by
      refine (integrable_opNorm_stdGaussianMatrix m n).mono' hM_cont.aestronglyMeasurable
        (ae_of_all _ fun A ↦ ?_)
      rw [Real.norm_of_nonneg (le_trans (mul_nonneg h12η.le (norm_nonneg _)) (hM_sand A).1)]
      exact (hM_sand A).2
    let Φ : (Fin m ⊕ Fin n → ℝ) → ℝ :=
      fun g ↦ √(∑ i : Fin m, g (.inl i) ^ 2) + √(∑ j : Fin n, g (.inr j) ^ 2)
    have hΦ_int : Integrable Φ (Measure.pi fun _ : Fin m ⊕ Fin n ↦ gaussianReal 0 1) :=
      integrable_sum_chi_add Φ
        ((Real.continuous_sqrt.comp (by fun_prop)).add (Real.continuous_sqrt.comp (by fun_prop)))
        fun z ↦ by rw [abs_of_nonneg (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))]
    have hU_ge : ∀ g, (Finset.univ.sup' ⟨p₀, Finset.mem_univ p₀⟩ fun p : I ↦ ∑ a, u p a * g a) ≤
        Φ g := fun g ↦ Finset.sup'_le _ _ fun p _ ↦ (le_abs_self _).trans (hU_abs g p)
    have hU_int : Integrable (fun g : Fin m ⊕ Fin n → ℝ ↦
        Finset.univ.sup' ⟨p₀, Finset.mem_univ p₀⟩ fun p : I ↦ ∑ a, u p a * g a)
        (Measure.pi fun _ : Fin m ⊕ Fin n ↦ gaussianReal 0 1) :=
      integrable_sum_chi_add _
        (Continuous.finset_sup'_apply ⟨p₀, Finset.mem_univ p₀⟩ fun p _ ↦ by fun_prop) fun g ↦
        abs_le.mpr ⟨(by linarith [(abs_le.mp (hU_abs g p₀)).1] : -(Φ g) ≤ _).trans
          (Finset.le_sup' (fun p : I ↦ ∑ a, u p a * g a) (Finset.mem_univ p₀)), hU_ge g⟩
    have hslep : ∫ A, M A ∂(stdGaussianMatrix m n) ≤ √(m : ℝ) + √(n : ℝ) :=
      (matrixNetSlepian_integral_le c u hdiag hcov M hM_eq hM_int hΦ_int hU_int hU_ge).trans
        ((integral_pi_sum_add (fun x : Fin m → ℝ ↦ √(∑ i : Fin m, x i ^ 2))
          (fun y : Fin n → ℝ ↦ √(∑ j : Fin n, y j ^ 2)) (integrable_norm_chi m)
          (integrable_norm_chi n)).trans_le (add_le_add (integral_norm_chi_le_sqrt m)
          (integral_norm_chi_le_sqrt n)))
    have h_op : (1 - 2 * (η : ℝ)) *
        ∫ A, ‖A.toEuclideanLin.toContinuousLinearMap‖ ∂(stdGaussianMatrix m n) ≤
        ∫ A, M A ∂(stdGaussianMatrix m n) := by
      rw [← integral_const_mul]
      exact integral_mono ((integrable_opNorm_stdGaussianMatrix m n).const_mul _) hM_int
        fun A ↦ (hM_sand A).1
    have hE_eq : E = (√(n : ℝ))⁻¹ *
        ∫ A, ‖A.toEuclideanLin.toContinuousLinearMap‖ ∂(stdGaussianMatrix m n) := by
      dsimp only [E]; simp_rw [xiPlusSph_def, integral_const_mul]
    calc (1 - 2 * ((k : ℝ) + 3)⁻¹) * E
        = (√(n : ℝ))⁻¹ * ((1 - 2 * (η : ℝ)) *
            ∫ A, ‖A.toEuclideanLin.toContinuousLinearMap‖ ∂(stdGaussianMatrix m n)) := by
          rw [hE_eq]; change (1 - 2 * (η : ℝ)) * _ = _; ring
      _ ≤ (√(n : ℝ))⁻¹ * (√(m : ℝ) + √(n : ℝ)) := by gcongr; exact h_op.trans hslep
      _ = (√(m : ℝ) + √(n : ℝ)) / √(n : ℝ) := inv_mul_eq_div _ _
  have h1 : Tendsto (fun k : ℕ ↦ (1 : ℝ) - 2 * ((k : ℝ) + 3)⁻¹) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub (tendsto_inv_add_three.const_mul 2)
  exact le_of_tendsto (by simpa using h1.mul_const E) (Eventually.of_forall hstep)

/-- Asymptotic expectation upper bound for the Wishart upper spectral edge in the proportional
regime `m n / n → α > 0`: `limsup 𝔼[xiPlusSph (m n) n A] ≤ √α + 1`. -/
theorem limsup_expectation_xiPlusSph_le {m : ℕ → ℕ} {α : ℝ} (hα : 0 < α)
    (hm : Tendsto (fun n : ℕ ↦ (m n : ℝ) / n) atTop (𝓝 α)) :
    Filter.limsup (fun n : ℕ ↦
      ∫ A : Matrix (Fin (m n)) (Fin n) ℝ, xiPlusSph (m n) n A ∂(stdGaussianMatrix (m n) n))
      atTop ≤ √α + 1 := by
  have hle : ∀ᶠ n : ℕ in atTop,
      (∫ A : Matrix (Fin (m n)) (Fin n) ℝ, xiPlusSph (m n) n A ∂(stdGaussianMatrix (m n) n)) ≤
        √((m n : ℝ) / n) + 1 := by
    filter_upwards [eventually_pos_m_and_n hα hm] with n ⟨hm_pos, hn_pos⟩
    have hsqrt_n : √(n : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn_pos)).ne'
    have hrew : (√(m n : ℝ) + √(n : ℝ)) / √(n : ℝ) = √((m n : ℝ) / n) + 1 := by
      rw [add_div, Real.sqrt_div (Nat.cast_nonneg _), div_self hsqrt_n]
    exact (wishartMax_expectation_le hm_pos hn_pos).trans_eq hrew
  have hcob : atTop.IsCoboundedUnder (· ≤ ·) (fun n : ℕ ↦
      ∫ A : Matrix (Fin (m n)) (Fin n) ℝ, xiPlusSph (m n) n A ∂(stdGaussianMatrix (m n) n)) :=
    (isBoundedUnder_of_eventually_ge (Eventually.of_forall fun n ↦
      integral_nonneg (xiPlusSph_nonneg (m n) n))).isCoboundedUnder_le
  have hrhs : Tendsto (fun n : ℕ ↦ √((m n : ℝ) / n) + 1) atTop (𝓝 (√α + 1)) :=
    ((Real.continuous_sqrt.tendsto α).comp hm).add tendsto_const_nhds
  exact (limsup_le_limsup hle hcob hrhs.isBoundedUnder_le).trans_eq hrhs.limsup_eq

end ExpectationBounds

/-! ### 2. Non-asymptotic exponential MGF and Wishart upper-edge LDP -/

section WishartMaxLDP

/-- Non-asymptotic exponential MGF upper bound for `c3 * n * xiPlusSph m n A` via symmetric
`η`-nets (`0 < η < 1/2`) and Slepian exponential comparison. -/
theorem wishartMax_net_mgf_le {m n : ℕ} (hm : 0 < m) (hn : 0 < n) {η : ℝ≥0} (hη0 : 0 < η)
    (hη : η < (1 / 2 : ℝ≥0)) {c3 : ℝ} (hc3 : 0 ≤ c3) :
    let t := c3 * √(n : ℝ) / (1 - 2 * (η : ℝ))
    ∫ A : Matrix (Fin m) (Fin n) ℝ, Real.exp (c3 * (n : ℝ) * xiPlusSph m n A)
        ∂(stdGaussianMatrix m n) ≤
      Real.exp (-(t ^ 2 / 2)) *
        ((∫ g₁ : Fin m → ℝ, Real.exp (t * √(∑ i : Fin m, g₁ i ^ 2))
            ∂(Measure.pi fun _ : Fin m ↦ gaussianReal 0 1)) *
          (∫ g₂ : Fin n → ℝ, Real.exp (t * √(∑ j : Fin n, g₂ j ^ 2))
            ∂(Measure.pi fun _ : Fin n ↦ gaussianReal 0 1))) := by
  intro t
  have h12η : 0 < 1 - 2 * (η : ℝ) := by linarith [show (η : ℝ) < 1 / 2 from hη]
  have ht : 0 ≤ t := by positivity
  obtain ⟨U, hU_sub, hU_cov, hU_ne, _⟩ := exists_symm_finset_isCover_sphere hn hη0
  obtain ⟨V, hV_sub, hV_cov, hV_ne, hV_sym⟩ := exists_symm_finset_isCover_sphere hm hη0
  let I := ↥(U ×ˢ V)
  let ⟨x₀, hx₀⟩ := hU_ne; let ⟨y₀, hy₀⟩ := hV_ne
  let p₀ : I := ⟨(x₀, y₀), Finset.mem_product.mpr ⟨hx₀, hy₀⟩⟩
  let _ : Nonempty I := ⟨p₀⟩
  let c : I → Fin m × Fin n → ℝ := fun p q ↦ p.1.2 q.1 * p.1.1 q.2
  let u : I → Fin m ⊕ Fin n → ℝ := fun p ↦ Sum.elim (fun i ↦ p.1.2 i) (fun j ↦ p.1.1 j)
  let M : Matrix (Fin m) (Fin n) ℝ → ℝ :=
    fun A ↦ (U ×ˢ V).sup' (hU_ne.product hV_ne) fun p ↦ ⟪p.2, A.toEuclideanLin p.1⟫
  obtain ⟨hdiag, hcov⟩ := net_cov_diag_and_off hU_sub hV_sub
  obtain ⟨hM_eq, hM_cont, hU_abs⟩ :=
    net_sup_eq_and_bound hU_sub hU_ne hV_sub hV_ne ⟨p₀, Finset.mem_univ p₀⟩
  let Φ : (Fin m ⊕ Fin n → ℝ) → ℝ := fun g ↦
    Real.exp (t * √(∑ i : Fin m, g (.inl i) ^ 2)) *
      Real.exp (t * √(∑ j : Fin n, g (.inr j) ^ 2))
  have hΦ_int : Integrable Φ (Measure.pi fun _ : Fin m ⊕ Fin n ↦ gaussianReal 0 1) :=
    integrable_exp_mul_sqrt_sum_sq_pi_sum ht ht
  have hU_ge : ∀ g : Fin m ⊕ Fin n → ℝ,
      (Finset.univ.sup' ⟨p₀, Finset.mem_univ p₀⟩ fun p : I ↦ Real.exp (t * ∑ a, u p a * g a)) ≤
        Φ g := fun g ↦ Finset.sup'_le _ _ fun p _ ↦ by
    dsimp only [Φ]; rw [← Real.exp_add, ← mul_add]
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ((le_abs_self _).trans (hU_abs g p)) ht)
  have hU_int : Integrable (fun g : Fin m ⊕ Fin n → ℝ ↦
      Finset.univ.sup' ⟨p₀, Finset.mem_univ p₀⟩ fun p : I ↦ Real.exp (t * ∑ a, u p a * g a))
      (Measure.pi fun _ : Fin m ⊕ Fin n ↦ gaussianReal 0 1) := by
    refine hΦ_int.mono' (Continuous.finset_sup'_apply ⟨p₀, Finset.mem_univ p₀⟩
      fun p _ ↦ by fun_prop).aestronglyMeasurable (ae_of_all _ fun g ↦ ?_)
    rw [Real.norm_of_nonneg ((Real.exp_pos _).le.trans
      (Finset.le_sup' (fun p : I ↦ Real.exp (t * ∑ a, u p a * g a)) (Finset.mem_univ p₀)))]
    exact hU_ge g
  have hslep := matrixNetSlepian_exp_le c u hdiag hcov M hM_eq ht hΦ_int hU_int hU_ge
  have hprod_eq : ∫ g : Fin m ⊕ Fin n → ℝ, Φ g ∂(Measure.pi fun _ ↦ gaussianReal 0 1) =
      (∫ g₁ : Fin m → ℝ, Real.exp (t * √(∑ i : Fin m, g₁ i ^ 2))
          ∂(Measure.pi fun _ : Fin m ↦ gaussianReal 0 1)) *
        (∫ g₂ : Fin n → ℝ, Real.exp (t * √(∑ j : Fin n, g₂ j ^ 2))
          ∂(Measure.pi fun _ : Fin n ↦ gaussianReal 0 1)) := by
    simpa [Φ] using integral_pi_sum_mul (fun _ : Fin m ⊕ Fin n ↦ gaussianReal 0 1)
      (fun g₁ : Fin m → ℝ ↦ Real.exp (t * √(∑ i : Fin m, g₁ i ^ 2)))
      (fun g₂ : Fin n → ℝ ↦ Real.exp (t * √(∑ j : Fin n, g₂ j ^ 2)))
  have hM_exp_int : Integrable (fun A : Matrix (Fin m) (Fin n) ℝ ↦ Real.exp (t * M A))
      (stdGaussianMatrix m n) := by
    refine (integrable_exp_mul_sum_abs_stdGaussianMatrix m n t).mono'
      (Real.continuous_exp.comp (continuous_const.mul hM_cont)).aestronglyMeasurable
      (ae_of_all _ fun A ↦ ?_)
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
      ((xiPlusSph_net_sandwich hη hU_sub hU_cov hU_ne hV_sub hV_cov hV_ne hV_sym A).2.trans
        (opNorm_toEuclideanLin_le_sum_abs A)) ht)
  have hmono : ∫ A : Matrix (Fin m) (Fin n) ℝ, Real.exp (c3 * (n : ℝ) * xiPlusSph m n A)
      ∂(stdGaussianMatrix m n) ≤
      ∫ A : Matrix (Fin m) (Fin n) ℝ, Real.exp (t * M A) ∂(stdGaussianMatrix m n) := by
    refine integral_mono (integrable_exp_mul_xiPlusSph m n (c3 * (n : ℝ))) hM_exp_int fun A ↦
      Real.exp_le_exp.mpr ?_
    have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hmul : (n : ℝ) * xiPlusSph m n A =
        √(n : ℝ) * ‖A.toEuclideanLin.toContinuousLinearMap‖ := by
      rw [xiPlusSph_def]; nth_rw 1 [← Real.mul_self_sqrt hnR.le]
      field_simp [(Real.sqrt_pos.mpr hnR).ne']
    rw [mul_assoc, hmul, ← mul_assoc, show c3 * √(n : ℝ) = t * (1 - 2 * (η : ℝ)) by
      dsimp only [t]; field_simp [h12η.ne'], mul_assoc]
    exact mul_le_mul_of_nonneg_left
      (xiPlusSph_net_sandwich hη hU_sub hU_cov hU_ne hV_sub hV_cov hV_ne hV_sym A).1 ht
  exact hmono.trans (hslep.trans_eq (by rw [hprod_eq]))

private lemma isCoboundedUnder_inv_mul_log_prob_xiPlusSph {m : ℕ → ℕ} {α : ℝ} (hα : 0 < α)
    (hm : Tendsto (fun n : ℕ ↦ (m n : ℝ) / n) atTop (𝓝 α)) (u : ℝ) :
    atTop.IsCoboundedUnder (· ≤ ·) (fun n : ℕ ↦ (n : ℝ)⁻¹ * Real.log
      ((stdGaussianMatrix (m n) n).real
        {A : Matrix (Fin (m n)) (Fin n) ℝ | u ≤ xiPlusSph (m n) n A})) := by
  refine (isBoundedUnder_of_eventually_ge (a := -(u ^ 2 + 3)) ?_).isCoboundedUnder_le
  filter_upwards [eventually_pos_m_and_n hα hm] with n ⟨hm_pos, hn_pos⟩
  have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn_pos
  have hn1 : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn_pos
  have hlog := Real.log_le_log (Real.exp_pos _)
    (exp_neg_le_stdGaussianMatrix_xiPlusSph_Ici hm_pos hn_pos u)
  rw [Real.log_exp] at hlog
  have hsq_bnd : (|u * √(n : ℝ)| + 1) ^ 2 / 2 + 2 ≤ (u ^ 2 + 3) * (n : ℝ) := by
    have h2 : |u * √(n : ℝ)| ^ 2 = u ^ 2 * (n : ℝ) := by rw [sq_abs, mul_pow, Real.sq_sqrt hnR.le]
    nlinarith [sq_nonneg (|u * √(n : ℝ)| - 1)]
  have hmul := mul_le_mul_of_nonneg_left ((neg_le_neg hsq_bnd).trans hlog) (inv_nonneg.mpr hnR.le)
  refine le_trans ?_ hmul; field_simp [hnR.ne']; rfl

/-- Variational exponential upper bound for the Wishart maximal singular value tail probability
for every `u : ℝ`, `0 < α`, and `0 ≤ c3`. -/
theorem limsup_inv_mul_log_prob_xiPlusSph_le_phiWishartMax {m : ℕ → ℕ} {α : ℝ} (hα : 0 < α)
    (hm : Tendsto (fun n : ℕ ↦ (m n : ℝ) / n) atTop (𝓝 α)) (u : ℝ) {c3 : ℝ} (hc3 : 0 ≤ c3) :
    Filter.limsup (fun n : ℕ ↦ (n : ℝ)⁻¹ * Real.log
        ((stdGaussianMatrix (m n) n).real
          {A : Matrix (Fin (m n)) (Fin n) ℝ | u ≤ xiPlusSph (m n) n A})) atTop ≤
      phiWishartMax α u c3 := by
  let f : ℕ → ℝ := fun n ↦ (n : ℝ)⁻¹ * Real.log
    ((stdGaussianMatrix (m n) n).real
      {A : Matrix (Fin (m n)) (Fin n) ℝ | u ≤ xiPlusSph (m n) n A})
  have hcob := isCoboundedUnder_inv_mul_log_prob_xiPlusSph hα hm u
  rcases le_total u 0 with hu | _
  · have hmin := isMinOn_phiWishartMax_zero hα (hu.trans (by positivity)) hc3
    rw [phiWishartMax_zero] at hmin
    exact (limsup_le_of_le hcob (Eventually.of_forall fun n ↦ mul_nonpos_of_nonneg_of_nonpos
      (by positivity) (Real.log_nonpos measureReal_nonneg measureReal_le_one))).trans hmin
  · have hstep : ∀ k : ℕ,
        Filter.limsup f atTop ≤
          phiWishartMax α 0 (c3 / (1 - 2 * ((k : ℝ) + 3)⁻¹)) - c3 * u := fun k ↦ by
      let cη : ℝ := c3 / (1 - 2 * ((k : ℝ) + 3)⁻¹)
      let η : ℝ≥0 := ⟨((k : ℝ) + 3)⁻¹, by positivity⟩
      obtain ⟨hη0, hη, h12η⟩ := inv_add_three_bounds k
      have hcη : 0 ≤ cη := div_nonneg hc3 h12η.le
      let I₁ : ℕ → ℝ := fun n ↦ ∫ g₁ : Fin (m n) → ℝ, Real.exp (cη * √(n : ℝ) *
        √(∑ i : Fin (m n), g₁ i ^ 2)) ∂(Measure.pi fun _ : Fin (m n) ↦ gaussianReal 0 1)
      let I₂ : ℕ → ℝ := fun n ↦ ∫ g₂ : Fin n → ℝ, Real.exp (cη * √(n : ℝ) *
        √(∑ j : Fin n, g₂ j ^ 2)) ∂(Measure.pi fun _ : Fin n ↦ gaussianReal 0 1)
      let rhs : ℕ → ℝ := fun n ↦
        -(cη ^ 2 / 2) + (n : ℝ)⁻¹ * Real.log (I₁ n) + (n : ℝ)⁻¹ * Real.log (I₂ n) - c3 * u
      have hle_rhs : ∀ᶠ n : ℕ in atTop, f n ≤ rhs n := by
        filter_upwards [eventually_pos_m_and_n hα hm] with n ⟨hm_pos, hn_pos⟩
        have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn_pos
        have hP_pos := stdGaussianMatrix_xiPlusSph_Ici_pos hm_pos hn_pos u
        have hmarkov : Real.exp (c3 * (n : ℝ) * u) * (stdGaussianMatrix (m n) n).real
              {A : Matrix (Fin (m n)) (Fin n) ℝ | u ≤ xiPlusSph (m n) n A} ≤
            ∫ A : Matrix (Fin (m n)) (Fin n) ℝ,
              Real.exp (c3 * (n : ℝ) * xiPlusSph (m n) n A) ∂(stdGaussianMatrix (m n) n) :=
          (mul_le_mul_of_nonneg_left (measureReal_mono (fun _ hA ↦ Real.exp_le_exp.mpr
            (mul_le_mul_of_nonneg_left hA (by positivity))) (measure_ne_top _ _))
            (Real.exp_pos _).le).trans (mul_meas_ge_le_integral_of_nonneg
              (ae_of_all _ fun _ ↦ (Real.exp_pos _).le)
              (integrable_exp_mul_xiPlusSph (m n) n (c3 * (n : ℝ))) _)
        have hmgf := wishartMax_net_mgf_le hm_pos hn_pos hη0 hη hc3
        rw [show c3 * √(n : ℝ) / (1 - 2 * (η : ℝ)) = cη * √(n : ℝ) by
          dsimp only [cη]; change c3 * √(n : ℝ) / (1 - 2 * ((k : ℝ) + 3)⁻¹) = _; ring] at hmgf
        have hI1_pos : 0 < I₁ n := integral_exp_pos
          (integrable_exp_mul_sqrt_sum_sq_pi_gaussianReal (m n) (cη * √(n : ℝ)))
        have hI2_pos : 0 < I₂ n := integral_exp_pos
          (integrable_exp_mul_sqrt_sum_sq_pi_gaussianReal n (cη * √(n : ℝ)))
        have hlog := Real.log_le_log (mul_pos (Real.exp_pos _) hP_pos) (hmarkov.trans hmgf)
        rw [Real.log_mul (Real.exp_ne_zero _) hP_pos.ne',
          Real.log_mul (Real.exp_ne_zero _) (mul_pos hI1_pos hI2_pos).ne',
          Real.log_mul hI1_pos.ne' hI2_pos.ne', Real.log_exp, Real.log_exp] at hlog
        have hmul := mul_le_mul_of_nonneg_left hlog (inv_nonneg.mpr hnR.le)
        have hsq_t : (n : ℝ)⁻¹ * -((cη * √(n : ℝ)) ^ 2 / 2) = -(cη ^ 2 / 2) := by
          rw [mul_pow, Real.sq_sqrt hnR.le]; field_simp [hnR.ne']
        have hcu : (n : ℝ)⁻¹ * (c3 * (n : ℝ) * u) = c3 * u := by field_simp [hnR.ne']
        dsimp only [f, rhs]; linarith
      have h1 := tendsto_inv_mul_log_integral_exp_pos_norm_pi_gaussianReal hα hm hcη
      have hm_id : Tendsto (fun n : ℕ ↦ ((n : ℕ) : ℝ) / n) atTop (𝓝 1) :=
        tendsto_const_nhds.congr' (by
          filter_upwards [eventually_gt_atTop 0] with n hn
          exact (div_self (Nat.cast_pos.mpr hn).ne').symm)
      have h2 := tendsto_inv_mul_log_integral_exp_pos_norm_pi_gaussianReal
        (m := id) one_pos hm_id hcη
      have hrhs : Tendsto rhs atTop (𝓝 (phiWishartMax α 0 cη - c3 * u)) := by
        rw [show phiWishartMax α 0 cη - c3 * u = -(cη ^ 2 / 2) +
            phiPos cη α (hatGammaPos cη α) + phiPos cη 1 (hatGammaPos cη 1) - c3 * u by
          rw [phiWishartMax_def]; ring]
        exact (((tendsto_const_nhds.add h1).add h2).sub tendsto_const_nhds)
      exact (limsup_le_limsup hle_rhs hcob hrhs.isBoundedUnder_le).trans_eq hrhs.limsup_eq
    have htend_cη : Tendsto (fun k : ℕ ↦ c3 / (1 - 2 * ((k : ℝ) + 3)⁻¹)) atTop (𝓝 c3) := by
      have hden : Tendsto (fun k : ℕ ↦ (1 : ℝ) - 2 * ((k : ℝ) + 3)⁻¹) atTop (𝓝 1) := by
        simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub (tendsto_inv_add_three.const_mul 2)
      simpa [Pi.div_def] using (tendsto_const_nhds (x := c3)).div hden one_ne_zero
    have htend_lim : Tendsto (fun k : ℕ ↦ phiWishartMax α 0 (c3 / (1 - 2 * ((k : ℝ) + 3)⁻¹)) -
        c3 * u) atTop (𝓝 (phiWishartMax α u c3)) := by
      rw [show phiWishartMax α u c3 = phiWishartMax α 0 c3 - c3 * u by
        rw [phiWishartMax_def, phiWishartMax_def]; ring]
      exact ((hasDerivAt_phiWishartMax hα 0 c3).continuousAt.sub
        continuousAt_const).tendsto.comp htend_cη
    exact ge_of_tendsto htend_lim (Eventually.of_forall hstep)

/-- RDT large-deviation upper bound for the Wishart maximal singular value for all `0 < α`,
`m n / n → α`, and all `u : ℝ`:
`limsup n⁻¹ log ℙ(xiPlusSph (m n) n A ≥ u) ≤ -zetaWishartMax α u`. -/
theorem wishartMax_ldp_upper_bound {m : ℕ → ℕ} {α : ℝ} (hα : 0 < α)
    (hm : Tendsto (fun n : ℕ ↦ (m n : ℝ) / n) atTop (𝓝 α)) (u : ℝ) :
    Filter.limsup (fun n : ℕ ↦ (n : ℝ)⁻¹ * Real.log
        ((stdGaussianMatrix (m n) n).real
          {A : Matrix (Fin (m n)) (Fin n) ℝ | u ≤ xiPlusSph (m n) n A})) atTop ≤
      -zetaWishartMax α u := by
  rw [zetaWishartMax_def, neg_neg]
  refine le_csInf ⟨phiWishartMax α u 0, 0, le_rfl, rfl⟩ ?_
  rintro _ ⟨c3, hc3, rfl⟩
  exact limsup_inv_mul_log_prob_xiPlusSph_le_phiWishartMax hα hm u hc3

/-- Coulomb gas specialization of the Wishart upper-edge LDP for `1 ≤ α` and `√α + 1 ≤ u`, with
strict positivity of the rate function above the upper edge. -/
theorem wishartMax_ldp_coulomb {m : ℕ → ℕ} {α u : ℝ} (hα : 1 ≤ α)
    (hm : Tendsto (fun n : ℕ ↦ (m n : ℝ) / n) atTop (𝓝 α)) (hu : √α + 1 ≤ u) :
    Filter.limsup (fun n : ℕ ↦ (n : ℝ)⁻¹ * Real.log
        ((stdGaussianMatrix (m n) n).real
          {A : Matrix (Fin (m n)) (Fin n) ℝ | u ≤ xiPlusSph (m n) n A})) atTop ≤
      -phiWishartMaxCoulomb α u ∧
    (√α + 1 < u → 0 < zetaWishartMax α u ∧ 0 < phiWishartMaxCoulomb α u) := by
  have hα_pos : 0 < α := by linarith
  have heq : phiWishartMaxCoulomb α u = zetaWishartMax α u :=
    phiWishartMaxCoulomb_eq_zetaWishartMax hα hu
  refine ⟨heq ▸ wishartMax_ldp_upper_bound hα_pos hm u, fun hlt ↦ ?_⟩
  have hpos := zetaWishartMax_pos_of_gt hα_pos hlt; exact ⟨hpos, heq.symm ▸ hpos⟩

/-- For any prescribed exponent `C : ℝ`, there exists an exterior threshold `K > √α + 1` at which
the exponential upper-tail rate of `xiPlusSph` is at most `C`. -/
theorem exists_threshold_limsup_xiPlusSph_le {m : ℕ → ℕ} {α : ℝ} (hα : 0 < α)
    (hm : Tendsto (fun n : ℕ ↦ (m n : ℝ) / n) atTop (𝓝 α)) (C : ℝ) :
    ∃ K : ℝ, √α + 1 < K ∧ Filter.limsup (fun n : ℕ ↦ (n : ℝ)⁻¹ * Real.log
        ((stdGaussianMatrix (m n) n).real
          {A : Matrix (Fin (m n)) (Fin n) ℝ | K ≤ xiPlusSph (m n) n A})) atTop ≤ C := by
  let K : ℝ := max (√α + 2) (phiWishartMax α 0 1 - C)
  refine ⟨K, by linarith [le_max_left (√α + 2) (phiWishartMax α 0 1 - C)],
    (limsup_inv_mul_log_prob_xiPlusSph_le_phiWishartMax hα hm K zero_le_one).trans ?_⟩
  have heq : phiWishartMax α K 1 = phiWishartMax α 0 1 - K := by
    rw [phiWishartMax_def, phiWishartMax_def]; ring
  linarith [le_max_right (√α + 2) (phiWishartMax α 0 1 - C)]

end WishartMaxLDP

/-! ### 3. Logarithm series enclosures and numerical rate-function verification -/

section NumericalVerification

/-- Rational Taylor–artanh enclosure for `log ((1 + t) / (1 - t))` on `0 ≤ t ≤ 1 / 2`. -/
theorem log_one_add_div_one_sub_bounds {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1 / 2) :
    2 * (t + t ^ 3 / 3 + t ^ 5 / 5 + t ^ 7 / 7) ≤ Real.log ((1 + t) / (1 - t)) ∧
      Real.log ((1 + t) / (1 - t)) ≤
        2 * (t + t ^ 3 / 3 + t ^ 5 / 5 + t ^ 7 / 7) + (8 / 27) * t ^ 9 := by
  let D : Set ℝ := Set.Icc (0 : ℝ) (1 / 2)
  let f : ℝ → ℝ := fun x ↦ Real.log ((1 + x) / (1 - x))
  let p : ℝ → ℝ := fun x ↦ 2 * (x + x ^ 3 / 3 + x ^ 5 / 5 + x ^ 7 / 7)
  have hf : ∀ x ∈ D, HasDerivAt f (2 / (1 - x ^ 2)) x := fun x hx ↦ by
    have hx1 : 0 < 1 + x := by linarith [hx.1]
    have hx2 : 0 < 1 - x := by linarith [hx.2]
    have hsq : 1 - x ^ 2 ≠ 0 := by nlinarith [hx.1, hx.2]
    have hdiv := ((hasDerivAt_id' x).const_add 1).div ((hasDerivAt_id' x).const_sub 1) hx2.ne'
    refine (hdiv.log (div_pos hx1 hx2).ne').congr_deriv ?_
    dsimp only [Pi.div_apply]; field_simp [hx1.ne', hx2.ne', hsq]; ring
  have hp : ∀ x : ℝ, HasDerivAt p (2 * (1 + x ^ 2 + x ^ 4 + x ^ 6)) x := fun x ↦
    (((((hasDerivAt_id' x).add ((hasDerivAt_pow 3 x).div_const 3)).add
      ((hasDerivAt_pow 5 x).div_const 5)).add
      ((hasDerivAt_pow 7 x).div_const 7)).const_mul 2).congr_deriv (by norm_num)
  have hlo : MonotoneOn (fun x ↦ f x - p x) D :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 (1 / 2))
      (fun x hx ↦ ((hf x hx).sub (hp x)).continuousAt.continuousWithinAt)
      (fun x hx ↦ ((hf x (interior_subset hx)).sub (hp x)).hasDerivWithinAt) fun x hx ↦ by
        have hx' := interior_subset hx
        have hden : 0 < 1 - x ^ 2 := by nlinarith [hx'.1, hx'.2]
        rw [show 2 / (1 - x ^ 2) - 2 * (1 + x ^ 2 + x ^ 4 + x ^ 6) = 2 * x ^ 8 / (1 - x ^ 2) by
          field_simp [hden.ne']; ring]; positivity
  have hhi : MonotoneOn (fun x ↦ p x + (8 / 27) * x ^ 9 - f x) D := by
    have h9 : ∀ x : ℝ, HasDerivAt (fun y : ℝ ↦ (8 / 27 : ℝ) * y ^ 9) ((8 / 3 : ℝ) * x ^ 8) x :=
      fun x ↦ ((hasDerivAt_pow 9 x).const_mul (8 / 27)).congr_deriv (by norm_num; ring)
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 (1 / 2))
      (fun x hx ↦ (((hp x).add (h9 x)).sub (hf x hx)).continuousAt.continuousWithinAt)
      (fun x hx ↦ (((hp x).add (h9 x)).sub (hf x (interior_subset hx))).hasDerivWithinAt)
      fun x hx ↦ ?_
    have hx' := interior_subset hx
    have hden : 0 < 1 - x ^ 2 := by nlinarith [hx'.1, hx'.2]
    have hnum : 0 ≤ 1 - 4 * x ^ 2 := by nlinarith [hx'.1, hx'.2]
    rw [show 2 * (1 + x ^ 2 + x ^ 4 + x ^ 6) + (8 / 3 : ℝ) * x ^ 8 - 2 / (1 - x ^ 2) =
        2 * x ^ 8 * (1 - 4 * x ^ 2) / (3 * (1 - x ^ 2)) by field_simp [hden.ne']; ring]
    positivity
  exact ⟨sub_nonneg.mp (by simpa [f, p] using hlo ⟨le_rfl, by norm_num⟩ ⟨ht0, ht1⟩ ht0),
    sub_nonneg.mp (by simpa [f, p] using hhi ⟨le_rfl, by norm_num⟩ ⟨ht0, ht1⟩ ht0)⟩

/-- Rational logarithm enclosure for `x > 0` obtained by dyadic reduction `x / 2^k ∈ [1, 3]` and
degree-7 Taylor–artanh series bounds. -/
theorem log_enclosure_of_bounds {k : ℕ} {x xLo xHi lo hi : ℝ}
    (hy_lo : (2 : ℝ) ^ k ≤ xLo) (hx_lo : xLo ≤ x) (hx_hi : x ≤ xHi) (hy_hi : xHi ≤ 3 * (2 : ℝ) ^ k)
    (hlo : lo ≤ (k : ℝ) * 0.6931471803 +
      (let t := (xLo / 2 ^ k - 1) / (xLo / 2 ^ k + 1)
      2 * (t + t ^ 3 / 3 + t ^ 5 / 5 + t ^ 7 / 7)))
    (hhi : (k : ℝ) * 0.6931471808 +
      (let t := (xHi / 2 ^ k - 1) / (xHi / 2 ^ k + 1)
      2 * (t + t ^ 3 / 3 + t ^ 5 / 5 + t ^ 7 / 7) + (8 / 27) * t ^ 9) ≤ hi) :
    lo ≤ Real.log x ∧ Real.log x ≤ hi := by
  have h2k : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  have hxLo : 0 < xLo := h2k.trans_le hy_lo
  have hxHi : 0 < xHi := hxLo.trans_le (hx_lo.trans hx_hi)
  have hyLo : 1 ≤ xLo / 2 ^ k := (one_le_div h2k).mpr hy_lo
  have hyHi : xHi / 2 ^ k ≤ 3 := (div_le_iff₀ h2k).mpr hy_hi
  have hy_le : xLo / 2 ^ k ≤ xHi / 2 ^ k := by gcongr; exact hx_lo.trans hx_hi
  let tLo := (xLo / 2 ^ k - 1) / (xLo / 2 ^ k + 1)
  let tHi := (xHi / 2 ^ k - 1) / (xHi / 2 ^ k + 1)
  have htLo : 0 ≤ tLo ∧ tLo ≤ 1 / 2 :=
    ⟨div_nonneg (by linarith) (by linarith), (div_le_iff₀ (by linarith)).mpr (by linarith)⟩
  have htHi : 0 ≤ tHi ∧ tHi ≤ 1 / 2 :=
    ⟨div_nonneg (by linarith) (by linarith), (div_le_iff₀ (by linarith)).mpr (by linarith)⟩
  have hbLo := (log_one_add_div_one_sub_bounds htLo.1 htLo.2).1
  have hbHi := (log_one_add_div_one_sub_bounds htHi.1 htHi.2).2
  rw [show (1 + tLo) / (1 - tLo) = xLo / 2 ^ k by
    dsimp only [tLo]; field_simp [(by linarith : xLo / 2 ^ k + 1 ≠ 0)]; ring] at hbLo
  rw [show (1 + tHi) / (1 - tHi) = xHi / 2 ^ k by
    dsimp only [tHi]; field_simp [(by linarith : xHi / 2 ^ k + 1 ≠ 0)]; ring] at hbHi
  refine ⟨?_, ?_⟩
  · calc lo ≤ (k : ℝ) * 0.6931471803 + 2 * (tLo + tLo ^ 3 / 3 + tLo ^ 5 / 5 + tLo ^ 7 / 7) := hlo
      _ ≤ (k : ℝ) * Real.log 2 + Real.log (xLo / 2 ^ k) :=
        add_le_add (mul_le_mul_of_nonneg_left Real.log_two_gt_d9.le (Nat.cast_nonneg k)) hbLo
      _ = Real.log xLo := by
        rw [← Real.log_pow, ← Real.log_mul h2k.ne' (div_pos hxLo h2k).ne',
          mul_div_cancel₀ _ h2k.ne']
      _ ≤ Real.log x := Real.log_le_log hxLo hx_lo
  · calc Real.log x ≤ Real.log xHi := Real.log_le_log (hxLo.trans_le hx_lo) hx_hi
      _ = (k : ℝ) * Real.log 2 + Real.log (xHi / 2 ^ k) := by
        rw [← Real.log_pow, ← Real.log_mul h2k.ne' (div_pos hxHi h2k).ne',
          mul_div_cancel₀ _ h2k.ne']
      _ ≤ (k : ℝ) * 0.6931471808 +
          (2 * (tHi + tHi ^ 3 / 3 + tHi ^ 5 / 5 + tHi ^ 7 / 7) + (8 / 27) * tHi ^ 9) :=
        add_le_add (mul_le_mul_of_nonneg_left Real.log_two_lt_d9.le (Nat.cast_nonneg k)) hbHi
      _ ≤ hi := hhi

private lemma wishartMax_alpha4_eval {u : ℝ} (hu : 3 ≤ u) :
    let S := √((u ^ 2 - 9) * (u ^ 2 - 1))
    hatC3WishartMax 4 u = S / u ∧ hatGammaPos (hatC3WishartMax 4 u) 4 = (u ^ 2 + 3 + S) / (4 * u) ∧
      hatGammaPos (hatC3WishartMax 4 u) 1 = (u ^ 2 - 3 + S) / (4 * u) ∧
      zetaWishartMax 4 u =
        S / 2 - 4 * Real.log ((u ^ 2 + 3 + S) / (4 * u)) -
          Real.log ((u ^ 2 - 3 + S) / (2 * u)) := by
  intro S
  have h4 : √(4 : ℝ) = 2 := by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have h9 : (2 + 1 : ℝ) ^ 2 = 9 := by norm_num
  have h1 : (2 - 1 : ℝ) ^ 2 = 1 := by norm_num
  have hc3 : hatC3WishartMax 4 u = S / u := by rw [hatC3WishartMax_def, h4, h9, h1]
  have hu0 : 0 < u := by linarith
  have hSsq : S ^ 2 = (u ^ 2 - 9) * (u ^ 2 - 1) :=
    Real.sq_sqrt (mul_nonneg (by nlinarith) (by nlinarith))
  have hs16 : √((S / u) ^ 2 + 4 * 4) = (u ^ 2 + 3) / u := by
    rw [show (S / u) ^ 2 + 4 * 4 = ((u ^ 2 + 3) / u) ^ 2 by field_simp [hu0.ne']; linarith,
      Real.sqrt_sq (by positivity)]
  have hs4 : √((S / u) ^ 2 + 4 * 1) = (u ^ 2 - 3) / u := by
    rw [show (S / u) ^ 2 + 4 * 1 = ((u ^ 2 - 3) / u) ^ 2 by field_simp [hu0.ne']; linarith,
      Real.sqrt_sq (div_nonneg (by nlinarith) hu0.le)]
  have hzeta := zetaWishartMax_eq_closed (α := 4) (u := u) (by norm_num) (by rw [h4]; linarith)
  rw [h4, h9, h1] at hzeta
  refine ⟨hc3, by rw [hc3, hatGammaPos_def, hs16]; ring,
    by rw [hc3, hatGammaPos_def, hs4]; ring, ?_⟩
  rw [hzeta, show (u ^ 2 + 4 - 1 + S) / (2 * 2 * u) = (u ^ 2 + 3 + S) / (4 * u) by ring,
    show (u ^ 2 - 4 + 1 + S) / (2 * u) = (u ^ 2 - 3 + S) / (2 * u) by ring]

/-- Verified `< 5e-5` rational enclosures for the RDT optimal parameters, RDT rate function, and
Majumdar–Vergassola Coulomb gas rate function at `α = 4` and `u ∈ {4, 5, 6}`. -/
theorem table1_wishartMax_enclosures :
    (|hatC3WishartMax 4 4 - 2.5617| < 5e-5 ∧
      |hatGammaPos (hatC3WishartMax 4 4) 4 - 1.8279| < 5e-5 ∧
      |hatGammaPos (hatC3WishartMax 4 4) 1 - 1.4529| < 5e-5 ∧
      |zetaWishartMax 4 4 - 1.6440| < 5e-5 ∧ |phiWishartMaxCoulomb 4 4 - 1.6440| < 5e-5) ∧
    (|hatC3WishartMax 4 5 - 3.9192| < 5e-5 ∧
      |hatGammaPos (hatC3WishartMax 4 5) 4 - 2.3798| < 5e-5 ∧
      |hatGammaPos (hatC3WishartMax 4 5) 1 - 2.0798| < 5e-5 ∧
      |zetaWishartMax 4 5 - 4.9045| < 5e-5 ∧ |phiWishartMaxCoulomb 4 5 - 4.9045| < 5e-5) ∧
    (|hatC3WishartMax 4 6 - 5.1235| < 5e-5 ∧
      |hatGammaPos (hatC3WishartMax 4 6) 4 - 2.9059| < 5e-5 ∧
      |hatGammaPos (hatC3WishartMax 4 6) 1 - 2.6559| < 5e-5 ∧
      |zetaWishartMax 4 6 - 9.4336| < 5e-5 ∧ |phiWishartMaxCoulomb 4 6 - 9.4336| < 5e-5) := by
  have hS105 : (10.24695 : ℝ) ≤ √105 ∧ √105 ≤ 10.24696 :=
    ⟨Real.le_sqrt_of_sq_le (by norm_num), Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩⟩
  have hS384 : (19.59591 : ℝ) ≤ √384 ∧ √384 ≤ 19.59592 :=
    ⟨Real.le_sqrt_of_sq_le (by norm_num), Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩⟩
  obtain ⟨hagr4, hagr5, hagr6, _⟩ := table1_wishartMax_agreement
  have ev4 := wishartMax_alpha4_eval (u := 4) (by norm_num)
  have ev5 := wishartMax_alpha4_eval (u := 5) (by norm_num)
  have ev6 := wishartMax_alpha4_eval (u := 6) (by norm_num)
  have h945 : √((6 ^ 2 - 9) * (6 ^ 2 - 1 : ℝ)) = 3 * √105 := by
    rw [show ((6 ^ 2 - 9) * (6 ^ 2 - 1 : ℝ)) = 3 ^ 2 * 105 by norm_num,
      Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
  norm_num at ev4 ev5; rw [h945] at ev6; norm_num at ev6
  rw [show (3 * √105 / 6 : ℝ) = √105 / 2 by ring,
    show ((39 + 3 * √105) / 24 : ℝ) = (13 + √105) / 8 by ring,
    show ((33 + 3 * √105) / 24 : ℝ) = (11 + √105) / 8 by ring,
    show ((33 + 3 * √105) / 12 : ℝ) = (11 + √105) / 4 by ring] at ev6
  have hl1_4 := log_enclosure_of_bounds (k := 0) (x := (19 + √105) / 16)
    (xLo := (19 + 10.24695) / 16) (xHi := (19 + 10.24696) / 16) (lo := 0.603182) (hi := 0.603190)
    (by norm_num) (by linarith) (by linarith) (by norm_num) (by norm_num) (by norm_num)
  have hl13 := log_enclosure_of_bounds (k := 1) (x := (13 + √105) / 8)
    (xLo := (13 + 10.24695) / 8) (xHi := (13 + 10.24696) / 8) (lo := 1.066731) (hi := 1.066735)
    (by norm_num) (by linarith) (by linarith) (by norm_num) (by norm_num) (by norm_num)
  have hl1_5 := log_enclosure_of_bounds (k := 1) (x := (28 + √384) / 20)
    (xLo := (28 + 19.59591) / 20) (xHi := (28 + 19.59592) / 20) (lo := 0.867014) (hi := 0.867016)
    (by norm_num) (by linarith) (by linarith) (by norm_num) (by norm_num) (by norm_num)
  have hl2_5 := log_enclosure_of_bounds (k := 2) (x := (22 + √384) / 10)
    (xLo := (22 + 19.59591) / 10) (xHi := (22 + 19.59592) / 10) (lo := 1.425416) (hi := 1.425418)
    (by norm_num) (by linarith) (by linarith) (by norm_num) (by norm_num) (by norm_num)
  have hl2_6 := log_enclosure_of_bounds (k := 2) (x := (11 + √105) / 4)
    (xLo := (11 + 10.24695) / 4) (xHi := (11 + 10.24696) / 4) (lo := 1.669918) (hi := 1.669921)
    (by norm_num) (by linarith) (by linarith) (by norm_num) (by norm_num) (by norm_num)
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩⟩ <;>
    (try rw [hagr4]) <;> (try rw [hagr5]) <;> (try rw [hagr6]) <;>
    (try simp only [ev4.2.1, ev4.2.2.1, ev4.2.2.2, ev5.2.1, ev5.2.2.1, ev5.2.2.2,
      ev6.2.1, ev6.2.2.1, ev6.2.2.2]) <;>
    (try simp only [ev4.1, ev5.1, ev6.1]) <;> rw [abs_lt] <;> constructor <;> linarith

end NumericalVerification

end Papers.arxiv_2606_25501
