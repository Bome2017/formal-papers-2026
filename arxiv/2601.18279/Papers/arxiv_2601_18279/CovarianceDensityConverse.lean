module
/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Jiale Tang and Bin Zhu,
"Line Spectral Estimation Using a G-Filter: Atomic Norm Minimization with Multiple Output Vectors",
arXiv:2601.18279 (v1), https://arxiv.org/abs/2601.18279.
Original paper copyright (c) 2026 Jiale Tang and Bin Zhu, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors or copyright holders is implied.
See Papers/arxiv_2601_18279/README.md.
-/

public import Papers.arxiv_2601_18279.CovarianceSubspace

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Topology.Algebra.Monoid

/-!
# Converse G-Filter Covariance Subspace Characterization

This module formalizes the converse direction of Ferrante--Ramponi--Ticozzi (2012, Prop. 3.2)
from Section 3.2 (`\label{subsec_C-F dep}`, equation `\eqref{equal_constraint}`) of
`arXiv:2601.18279v1`: every Hermitian matrix $S \in \mathbb{C}^{n \times n}$ satisfying
$(I - \Pi_{\mathbf{b}})(S - A S A^*)(I - \Pi_{\mathbf{b}}) = 0$ for a G-filter $(A, \mathbf{b})$
is realized by a continuous real-valued trigonometric-polynomial power spectral density
$\Phi : \mathbb{R} \to \mathbb{R}$ and therefore lies in the range of $\Gamma$ on finite signed
measures.

## Main declarations

- `exists_continuous_density_gFilterCovarianceOp_of_isGFilterCovarianceSubspace`: realizes any
  $S$ satisfying `IsGFilterCovarianceSubspace A b S` as `gFilterDensityCovarianceOp A b Φ` for a
  continuous real-valued density $\Phi : \mathbb{R} \to \mathbb{R}$ and as
  `gFilterSignedCovarianceOp A b μ₁ μ₂` for finite Borel measures $\mu_1, \mu_2$.
- `isGFilterCovarianceSubspace_iff_exists_finite_measures`: two-way equivalence between the
  linear subspace constraint `\eqref{equal_constraint}` and membership in the range of $\Gamma$
  on finite signed spectral measures.

## Source correspondence

Corresponds to Section 3.2 (`\label{subsec_C-F dep}`, `\eqref{equal_constraint}`) of
`arXiv:2601.18279v1`.

## Formalization Notes

None.
-/

@[expose] public noncomputable section

open Filter Topology MeasureTheory Matrix
open scoped ComplexOrder Matrix.Norms.Frobenius

namespace Papers.arxiv_2601_18279

/-! ### Helper lemmas -/

private lemma norm_exp_I_mul_ofReal_converse (θ : ℝ) :
    ‖Complex.exp (Complex.I * (θ : ℂ))‖ = 1 := by
  rw [mul_comm]; exact Complex.norm_exp_ofReal_mul_I θ

private lemma star_dotProduct_self_eq_ofReal_sum_normSq_converse {n : ℕ} (b : Fin n → ℂ) :
    star b ⬝ᵥ b = ((∑ i : Fin n, Complex.normSq (b i) : ℝ) : ℂ) := by
  simp only [dotProduct, Pi.star_apply, Complex.star_def, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [mul_comm, Complex.mul_conj]

private lemma norm_entry_le_frobenius_converse {n : ℕ}
    (M : Matrix (Fin n) (Fin n) ℂ) (i j : Fin n) :
    ‖M i j‖ ≤ ‖M‖ := by
  have hfn : ‖M‖ ^ 2 = ∑ a : Fin n, ∑ b : Fin n, ‖M a b‖ ^ 2 := by
    rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow,
      Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity)]
    simp
  refine le_of_sq_le_sq ?_ (norm_nonneg M)
  rw [hfn]
  exact (Finset.single_le_sum (fun b _ ↦ sq_nonneg ‖M i b‖) (Finset.mem_univ j)).trans
    (Finset.single_le_sum (fun a _ ↦ Finset.sum_nonneg fun b _ ↦ sq_nonneg ‖M a b‖)
      (Finset.mem_univ i))

private lemma integrableOn_finset_sum_complex_converse {ι : Type*} (t : Finset ι)
    {g : ι → ℝ → ℂ} {s : Set ℝ} {μ : Measure ℝ}
    (hg : ∀ i ∈ t, IntegrableOn (g i) s μ) :
    IntegrableOn (fun θ ↦ ∑ i ∈ t, g i θ) s μ := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    have hfun : (fun θ ↦ ∑ i ∈ insert a t, g i θ) = fun θ ↦ g a θ + ∑ i ∈ t, g i θ :=
      funext fun θ ↦ Finset.sum_insert ha
    rw [hfun]
    exact (hg a (Finset.mem_insert_self a t)).add
      (ih fun i hi ↦ hg i (Finset.mem_insert_of_mem hi))

private lemma integral_finset_sum_complex_converse {ι : Type*} (t : Finset ι)
    {g : ι → ℝ → ℂ} {s : Set ℝ} {μ : Measure ℝ}
    (hg : ∀ i ∈ t, IntegrableOn (g i) s μ) :
    (∫ θ in s, ∑ i ∈ t, g i θ ∂μ) = ∑ i ∈ t, ∫ θ in s, g i θ ∂μ := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    have hfun : (fun θ ↦ ∑ i ∈ insert a t, g i θ) = fun θ ↦ g a θ + ∑ i ∈ t, g i θ :=
      funext fun θ ↦ Finset.sum_insert ha
    rw [hfun, Finset.sum_insert ha,
      integral_add (hg a (Finset.mem_insert_self a t))
        (integrableOn_finset_sum_complex_converse t fun i hi ↦ hg i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hg i (Finset.mem_insert_of_mem hi)]

private lemma integral_Ico_two_pi_exp_I_mul_int (m : ℤ) :
    ∫ θ in Set.Ico (0 : ℝ) (2 * Real.pi), Complex.exp (Complex.I * (m : ℂ) * (θ : ℂ)) =
      if m = 0 then ((2 * Real.pi : ℝ) : ℂ) else 0 := by
  have hpi : (0 : ℝ) ≤ 2 * Real.pi := by positivity
  rw [integral_Ico_eq_integral_Ioo,
    ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hpi]
  split_ifs with hm
  · subst hm; simp [intervalIntegral.integral_const]
  · have hmc : Complex.I * (m : ℂ) ≠ 0 :=
      mul_ne_zero Complex.I_ne_zero (Int.cast_ne_zero.mpr hm)
    let F : ℝ → ℂ :=
      fun θ ↦ (Complex.I * (m : ℂ))⁻¹ * Complex.exp (Complex.I * (m : ℂ) * (θ : ℂ))
    have hderiv : ∀ θ ∈ Set.uIcc (0 : ℝ) (2 * Real.pi),
        HasDerivAt F (Complex.exp (Complex.I * (m : ℂ) * (θ : ℂ))) θ := by
      intro θ _
      have h1 : HasDerivAt (fun t : ℝ ↦ Complex.I * (m : ℂ) * (t : ℂ))
          (Complex.I * (m : ℂ)) θ := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := θ)).const_mul (Complex.I * (m : ℂ))
      convert ((Complex.hasDerivAt_exp _).comp θ h1).const_mul (Complex.I * (m : ℂ))⁻¹ using 1
      · rfl
      · rw [mul_left_comm, inv_mul_cancel₀ hmc]; simp
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      ((by fun_prop : Continuous fun θ : ℝ ↦
        Complex.exp (Complex.I * (m : ℂ) * (θ : ℂ))).intervalIntegrable 0 (2 * Real.pi))]
    dsimp [F]
    have hexp : Complex.exp (Complex.I * (m : ℂ) * ((2 * Real.pi : ℝ) : ℂ)) = 1 := by
      rw [show Complex.I * (m : ℂ) * ((2 * Real.pi : ℝ) : ℂ) =
          (m : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) by push_cast; ring,
        Complex.exp_int_mul, Complex.exp_two_pi_mul_I, _root_.one_zpow]
    push_cast at hexp
    simp [hexp]

/-! ### Fourier-moment identities for normalized G-filters -/

private lemma normalized_gFilterDensityCovarianceOp_exp_nat_entry {n : ℕ}
    {A : Matrix (Fin n) (Fin n) ℂ} (hA : IsComplexSchurStable A) {b : Fin n → ℂ}
    (hnorm : A * Aᴴ + Matrix.vecMulVec b (star b) = 1) (k : ℕ) (i j : Fin n) :
    ((1 / (2 * Real.pi) : ℝ) : ℂ) *
      ∫ θ in Set.Ico (0 : ℝ) (2 * Real.pi),
        Complex.exp (Complex.I * (k : ℂ) * (θ : ℂ)) *
          (gFilterFreqVec A b θ i * star (gFilterFreqVec A b θ j)) = (A ^ k) i j := by
  let s : Set ℝ := Set.Ico (0 : ℝ) (2 * Real.pi)
  let z : ℝ → ℂ := fun θ ↦ Complex.exp (Complex.I * (θ : ℂ))
  let S : ℕ → ℝ → Fin n → ℂ :=
    fun N θ ↦ ∑ p ∈ Finset.range N, (z θ ^ (-(p : ℤ))) • (A ^ p *ᵥ b)
  let f : ℕ → ℝ → ℂ :=
    fun N θ ↦ Complex.exp (Complex.I * (k : ℂ) * (θ : ℂ)) * (S N θ i * star (S N θ j))
  let f_lim : ℝ → ℂ :=
    fun θ ↦ Complex.exp (Complex.I * (k : ℂ) * (θ : ℂ)) *
      (gFilterFreqVec A b θ i * star (gFilterFreqVec A b θ j))
  have hS_tendsto : ∀ θ : ℝ, Tendsto (fun N ↦ S N θ) atTop (𝓝 (gFilterFreqVec A b θ)) := fun θ ↦
    (hA.hasSum_gFilterTransfer b (by rw [norm_exp_I_mul_ofReal_converse])).tendsto_sum_nat
  have hf_tendsto : ∀ θ : ℝ, Tendsto (fun N ↦ f N θ) atTop (𝓝 (f_lim θ)) := fun θ ↦ by
    have hcont : Continuous (fun v : Fin n → ℂ ↦
        Complex.exp (Complex.I * (k : ℂ) * (θ : ℂ)) * (v i * star (v j))) :=
      continuous_const.mul ((continuous_apply i).mul (continuous_apply j).star)
    exact (hcont.tendsto _).comp (hS_tendsto θ)
  obtain ⟨C, _, γ, hγ, hpow⟩ := hA.exists_frobenius_pow_bound
  let B₀ : ℝ := ∑' p : ℕ, ((n : ℝ) * C * ‖b‖) * γ ^ p
  have hB₀_sum : Summable (fun p : ℕ ↦ ((n : ℝ) * C * ‖b‖) * γ ^ p) :=
    (summable_geometric_of_lt_one hγ.1.le hγ.2).mul_left _
  have hS_bound : ∀ N : ℕ, ∀ θ : ℝ, ∀ r : Fin n, ‖S N θ r‖ ≤ B₀ := by
    intro N θ r
    dsimp [S]
    rw [Finset.sum_apply]
    refine (norm_sum_le (Finset.range N) fun p ↦ ((z θ ^ (-(p : ℤ))) • (A ^ p *ᵥ b)) r).trans ?_
    have hterm : ∀ p ∈ Finset.range N, ‖((z θ ^ (-(p : ℤ))) • (A ^ p *ᵥ b)) r‖ ≤
        ((n : ℝ) * C * ‖b‖) * γ ^ p := by
      intro p _
      rw [Pi.smul_apply, norm_smul, norm_zpow, norm_exp_I_mul_ofReal_converse,
        _root_.one_zpow, one_mul]
      have hsum_le : ‖(A ^ p *ᵥ b) r‖ ≤ ∑ l : Fin n, ‖(A ^ p) r l * b l‖ :=
        norm_sum_le Finset.univ fun l ↦ (A ^ p) r l * b l
      refine hsum_le.trans ?_
      calc ∑ l : Fin n, ‖(A ^ p) r l * b l‖
          ≤ ∑ _l : Fin n, ‖A ^ p‖ * ‖b‖ := by
            refine Finset.sum_le_sum fun l _ ↦ ?_
            rw [norm_mul]
            exact mul_le_mul (norm_entry_le_frobenius_converse (A ^ p) r l)
              (norm_le_pi_norm b l) (norm_nonneg _) (norm_nonneg _)
        _ = (n : ℝ) * ‖A ^ p‖ * ‖b‖ := by simp [mul_assoc]
        _ ≤ ((n : ℝ) * C * ‖b‖) * γ ^ p := by
            have := hpow p
            calc (n : ℝ) * ‖A ^ p‖ * ‖b‖ ≤ (n : ℝ) * (C * γ ^ p) * ‖b‖ := by gcongr
              _ = ((n : ℝ) * C * ‖b‖) * γ ^ p := by ring
    exact (Finset.sum_le_sum hterm).trans
      (hB₀_sum.sum_le_tsum (Finset.range N) fun p _ ↦ by have := hγ.1; positivity)
  have hf_bound : ∀ N : ℕ, ∀ θ ∈ s, ‖f N θ‖ ≤ B₀ ^ 2 := by
    intro N θ _
    dsimp [f]
    rw [norm_mul, show Complex.I * (k : ℂ) * (θ : ℂ) =
      Complex.I * (((k : ℝ) * θ : ℝ) : ℂ) by push_cast; ring,
      norm_exp_I_mul_ofReal_converse, one_mul, norm_mul, Complex.norm_conj, sq]
    exact mul_le_mul (hS_bound N θ i) (hS_bound N θ j) (norm_nonneg _)
      (tsum_nonneg fun p ↦ by have := hγ.1; positivity)
  have hdom : Tendsto (fun N ↦ ∫ θ in s, f N θ) atTop (𝓝 (∫ θ in s, f_lim θ)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ B₀ ^ 2)
      (fun N ↦ ?_) (integrableOn_const (hs := measure_Ico_lt_top.ne))
      (fun N ↦ ae_restrict_of_forall_mem measurableSet_Ico (hf_bound N))
      (ae_of_all _ hf_tendsto)
    refine Continuous.aestronglyMeasurable ?_
    dsimp [f, S, z]
    have hSc : Continuous (fun θ : ℝ ↦ ∑ p ∈ Finset.range N,
        (Complex.exp (Complex.I * (θ : ℂ)) ^ (-(p : ℤ))) • (A ^ p *ᵥ b)) := by
      induction N with
      | zero =>
        simp only [Finset.range_zero, _root_.zpow_neg, zpow_natCast, Finset.sum_empty]
        exact continuous_const
      | succ N ih =>
        simp_rw [Finset.sum_range_succ]
        exact ih.add (((by fun_prop : Continuous fun θ : ℝ ↦
          Complex.exp (Complex.I * (θ : ℂ))).zpow₀ _ fun θ ↦
            Or.inl (Complex.exp_ne_zero _)).smul continuous_const)
    exact (by fun_prop : Continuous fun θ : ℝ ↦
      Complex.exp (Complex.I * (k : ℂ) * (θ : ℂ))).mul
      ((continuous_apply i |>.comp hSc).mul (continuous_apply j |>.comp hSc).star)
  have hstein_one : complexSteinSeries A (Matrix.vecMulVec b (star b)) = 1 := by
    refine (eq_complexSteinSeries_of_sub_conj_eq (fun μ hμ ↦ hA μ hμ) ?_).symm
    rw [Matrix.mul_one]
    exact (eq_sub_of_add_eq' hnorm).symm
  have hrhs_tendsto : Tendsto (fun N ↦ ((1 / (2 * Real.pi) : ℝ) : ℂ) * ∫ θ in s, f N θ)
      atTop (𝓝 ((A ^ k) i j)) := by
    have hlim : Tendsto (fun N : ℕ ↦
        (A ^ k * ∑ q ∈ Finset.range (N - k),
          A ^ q * Matrix.vecMulVec b (star b) * (Aᴴ) ^ q) i j)
        atTop (𝓝 ((A ^ k * (1 : Matrix (Fin n) (Fin n) ℂ)) i j)) := by
      have hcont : Continuous (fun M : Matrix (Fin n) (Fin n) ℂ ↦ (A ^ k * M) i j) := by fun_prop
      rw [← hstein_one]
      exact (hcont.tendsto _).comp
        ((hasSum_complexSteinSeries (fun μ hμ ↦ hA μ hμ)
          (Matrix.vecMulVec b (star b))).tendsto_sum_nat.comp (tendsto_sub_atTop_nat k))
    rw [Matrix.mul_one] at hlim
    refine hlim.congr' ?_
    filter_upwards [eventually_ge_atTop k] with N hNk
    have hf_expand : ∀ θ : ℝ, f N θ =
        ∑ p ∈ Finset.range N, ∑ q ∈ Finset.range N,
          Complex.exp (Complex.I * (((q : ℤ) - (p : ℤ) + (k : ℤ) : ℤ) : ℂ) * (θ : ℂ)) *
            ((A ^ p * Matrix.vecMulVec b (star b) * (Aᴴ) ^ q) i j) := by
      intro θ
      simp only [f, S, z, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, star_sum, star_mul',
        Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_
      have hexp1 : star (Complex.exp (Complex.I * (θ : ℂ)) ^ (-(q : ℤ))) =
          Complex.exp (Complex.I * ((q : ℤ) : ℂ) * (θ : ℂ)) := by
        rw [star_zpow₀, Complex.star_def, ← Complex.exp_conj, map_mul, Complex.conj_I,
          Complex.conj_ofReal, ← Complex.exp_int_mul]
        congr 1; push_cast; ring
      have hexp2 : Complex.exp (Complex.I * (k : ℂ) * (θ : ℂ)) *
          (Complex.exp (Complex.I * (θ : ℂ)) ^ (-(p : ℤ)) *
            Complex.exp (Complex.I * ((q : ℤ) : ℂ) * (θ : ℂ))) =
          Complex.exp (Complex.I * (((q : ℤ) - (p : ℤ) + (k : ℤ) : ℤ) : ℂ) * (θ : ℂ)) := by
        rw [← Complex.exp_int_mul, ← Complex.exp_add, ← Complex.exp_add]
        congr 1; push_cast; ring
      have hentry : (A ^ p * Matrix.vecMulVec b (star b) * (Aᴴ) ^ q) i j =
          (A ^ p *ᵥ b) i * star ((A ^ q *ᵥ b) j) := by
        have h1 : A ^ p * Matrix.vecMulVec b (star b) * (Aᴴ) ^ q =
            Matrix.vecMulVec (A ^ p *ᵥ b) (star (A ^ q *ᵥ b)) := by
          ext a c
          simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.mulVec, dotProduct,
            Pi.star_apply, star_sum, star_mul', Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun m _ ↦ ?_
          rw [← conjTranspose_pow, Matrix.conjTranspose_apply]
          ring
        rw [h1]; rfl
      rw [hentry, hexp1, ← hexp2]
      ring
    simp_rw [hf_expand]
    have hint_term : ∀ p ∈ Finset.range N, ∀ q ∈ Finset.range N,
        IntegrableOn (fun θ : ℝ ↦
          Complex.exp (Complex.I * (((q : ℤ) - (p : ℤ) + (k : ℤ) : ℤ) : ℂ) * (θ : ℂ)) *
            ((A ^ p * Matrix.vecMulVec b (star b) * (Aᴴ) ^ q) i j)) s volume := fun p _ q _ ↦
      ((by fun_prop : Continuous fun θ : ℝ ↦
        Complex.exp (Complex.I * (((q : ℤ) - (p : ℤ) + (k : ℤ) : ℤ) : ℂ) *
          (θ : ℂ))).mul continuous_const).continuousOn.integrableOn_Icc.mono_set
        Set.Ico_subset_Icc_self
    rw [integral_finset_sum_complex_converse _ fun p hp ↦
      integrableOn_finset_sum_complex_converse _ (hint_term p hp)]
    have hsum_q : ∀ p ∈ Finset.range N,
        (∫ θ in s, ∑ q ∈ Finset.range N,
          Complex.exp (Complex.I * (((q : ℤ) - (p : ℤ) + (k : ℤ) : ℤ) : ℂ) * (θ : ℂ)) *
            ((A ^ p * Matrix.vecMulVec b (star b) * (Aᴴ) ^ q) i j)) =
        ∑ q ∈ Finset.range N,
          (if (q : ℤ) - (p : ℤ) + (k : ℤ) = 0 then ((2 * Real.pi : ℝ) : ℂ) else 0) *
            ((A ^ p * Matrix.vecMulVec b (star b) * (Aᴴ) ^ q) i j) := by
      intro p hp
      rw [integral_finset_sum_complex_converse _ (fun q hq ↦ hint_term p hp q hq)]
      refine Finset.sum_congr rfl fun q _ ↦ ?_
      rw [integral_mul_const, integral_Ico_two_pi_exp_I_mul_int]
    rw [Finset.sum_congr rfl hsum_q, Finset.mul_sum]
    have hinner : ∀ p ∈ Finset.range N,
        ((1 / (2 * Real.pi) : ℝ) : ℂ) *
          ∑ q ∈ Finset.range N,
            (if (q : ℤ) - (p : ℤ) + (k : ℤ) = 0 then ((2 * Real.pi : ℝ) : ℂ) else 0) *
              ((A ^ p * Matrix.vecMulVec b (star b) * (Aᴴ) ^ q) i j) =
        if k ≤ p then (A ^ p * Matrix.vecMulVec b (star b) * (Aᴴ) ^ (p - k)) i j else 0 := by
      intro p hp
      have hpN : p < N := Finset.mem_range.mp hp
      split_ifs with hkp
      · rw [Finset.sum_eq_single (p - k)]
        · have hzero : ((p - k : ℕ) : ℤ) - (p : ℤ) + (k : ℤ) = 0 := by omega
          simp [hzero, ← mul_assoc, one_div]
        · intro q _ hq
          have hne : (q : ℤ) - (p : ℤ) + (k : ℤ) ≠ 0 := by omega
          rw [ite_eq_right_iff.mpr fun h ↦ absurd h hne, zero_mul]
        · intro hmem; exact False.elim (hmem (Finset.mem_range.mpr (by omega)))
      · rw [Finset.sum_eq_zero, mul_zero]
        intro q _
        have hne : (q : ℤ) - (p : ℤ) + (k : ℤ) ≠ 0 := by omega
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h hne, zero_mul]
    rw [Finset.mul_sum (Finset.range N), Finset.sum_congr rfl hinner, ← Finset.sum_filter,
      Matrix.sum_apply]
    refine Finset.sum_bij (fun i _ ↦ i + k) ?_ ?_ ?_ ?_
    · intro i hi; simp only [Finset.mem_filter, Finset.mem_range] at hi ⊢; omega
    · intro i₁ _ i₂ _ heq; omega
    · intro a ha
      simp only [Finset.mem_filter, Finset.mem_range] at ha
      exact ⟨a - k, Finset.mem_range.mpr (by omega), by omega⟩
    · intro i _
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← pow_add, Nat.add_comm k i, Nat.add_sub_cancel]
  have hlhs_tendsto : Tendsto (fun N ↦ ((1 / (2 * Real.pi) : ℝ) : ℂ) * ∫ θ in s, f N θ)
      atTop (𝓝 (((1 / (2 * Real.pi) : ℝ) : ℂ) * ∫ θ in s, f_lim θ)) :=
    (continuous_const.mul continuous_id).tendsto _ |>.comp hdom
  exact tendsto_nhds_unique hlhs_tendsto hrhs_tendsto

private lemma normalized_gFilterDensityCovarianceOp_exp_neg_nat_entry {n : ℕ}
    {A : Matrix (Fin n) (Fin n) ℂ} (hA : IsComplexSchurStable A) {b : Fin n → ℂ}
    (hnorm : A * Aᴴ + Matrix.vecMulVec b (star b) = 1) (k : ℕ) (i j : Fin n) :
    ((1 / (2 * Real.pi) : ℝ) : ℂ) *
      ∫ θ in Set.Ico (0 : ℝ) (2 * Real.pi),
        Complex.exp (-Complex.I * (k : ℂ) * (θ : ℂ)) *
          (gFilterFreqVec A b θ i * star (gFilterFreqVec A b θ j)) = ((Aᴴ) ^ k) i j := by
  have hconj := congrArg star
    (normalized_gFilterDensityCovarianceOp_exp_nat_entry hA hnorm k j i)
  rw [star_mul', Complex.star_def, Complex.conj_ofReal, ← integral_conj] at hconj
  rw [← conjTranspose_pow, Matrix.conjTranspose_apply, Complex.star_def]
  refine Eq.trans ?_ hconj
  congr 1
  refine setIntegral_congr_fun measurableSet_Ico fun θ _ ↦ ?_
  rw [map_mul, ← Complex.exp_conj, map_mul]
  congr 1
  · congr 1; simp only [map_mul, Complex.conj_I, Complex.conj_natCast, Complex.conj_ofReal]
  · rw [map_mul, starRingEnd_self_apply, mul_comm]

/-! ### Subspace decomposition and normalized density construction -/

private lemma gFilterCovarianceSubspace_decomp_Q {n : ℕ}
    {A : Matrix (Fin n) (Fin n) ℂ} {b : Fin n → ℂ}
    {S : Matrix (Fin n) (Fin n) ℂ} (hS : IsGFilterCovarianceSubspace A b S) :
    let Q := S - A * S * Aᴴ
    let β : ℂ := star b ⬝ᵥ b
    let q₀ : ℝ := (β⁻¹ * (star b ⬝ᵥ (Q *ᵥ b)) * β⁻¹).re
    let w : Fin n → ℂ := β⁻¹ • ((1 - rankOneProj b) *ᵥ (Q *ᵥ b))
    Q = (q₀ : ℂ) • Matrix.vecMulVec b (star b) +
      Matrix.vecMulVec b (star w) + Matrix.vecMulVec w (star b) := by
  dsimp only
  let Q := S - A * S * Aᴴ
  have hQ_herm : Q.IsHermitian := hS.1.sub (isHermitian_mul_mul_conjTranspose A hS.1)
  let P := rankOneProj b
  let Pperp := 1 - P
  have hP_herm : P.IsHermitian := isHermitian_rankOneProj b
  have hPp_herm : Pperp.IsHermitian := isHermitian_one_sub_rankOneProj b
  have hQ_decomp : Q = P * Q * P + P * Q * Pperp + Pperp * Q * P := by
    have h1 : P + Pperp = 1 := add_sub_cancel P 1
    calc Q = (P + Pperp) * Q * (P + Pperp) := by rw [h1, Matrix.one_mul, Matrix.mul_one]
      _ = P * Q * P + P * Q * Pperp + Pperp * Q * P + Pperp * Q * Pperp := by
          rw [Matrix.add_mul, Matrix.mul_add, Matrix.add_mul, Matrix.add_mul]; abel
      _ = P * Q * P + P * Q * Pperp + Pperp * Q * P := by rw [hS.2, add_zero]
  let β : ℂ := star b ⬝ᵥ b
  let q₀ : ℝ := (β⁻¹ * (star b ⬝ᵥ (Q *ᵥ b)) * β⁻¹).re
  let w : Fin n → ℂ := β⁻¹ • (Pperp *ᵥ (Q *ᵥ b))
  have hβ_real : star (β⁻¹) = β⁻¹ := by
    dsimp [β]
    rw [map_inv₀, star_dotProduct_self_eq_ofReal_sum_normSq_converse, Complex.conj_ofReal]
  have hPQP : P * Q * P = (q₀ : ℂ) • Matrix.vecMulVec b (star b) := by
    have hscalar : (q₀ : ℂ) = β⁻¹ * (star b ⬝ᵥ (Q *ᵥ b)) * β⁻¹ := by
      have hconj : star (β⁻¹ * (star b ⬝ᵥ (Q *ᵥ b)) * β⁻¹) =
          β⁻¹ * (star b ⬝ᵥ (Q *ᵥ b)) * β⁻¹ := by
        have hbQb : star (star b ⬝ᵥ (Q *ᵥ b)) = star b ⬝ᵥ (Q *ᵥ b) := by
          simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Complex.star_def, map_sum,
            map_mul, starRingEnd_self_apply, Finset.mul_sum]
          conv_rhs => rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
          rw [← Complex.star_def, hQ_herm.apply j i]; ring
        rw [star_mul, star_mul, hβ_real, hbQb]; ring
      change ((β⁻¹ * (star b ⬝ᵥ (Q *ᵥ b)) * β⁻¹).re : ℂ) = _
      exact Complex.conj_eq_iff_re.mp hconj
    rw [hscalar]; dsimp [β]
    ext i j
    simp only [P, rankOneProj_apply, Matrix.mul_apply, Matrix.smul_apply,
      Matrix.vecMulVec_apply, Matrix.mulVec, dotProduct, Pi.star_apply, smul_eq_mul,
      Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
    ring
  have hPQPp : P * Q * Pperp = Matrix.vecMulVec b (star w) := by
    ext i j
    simp only [P, w, rankOneProj_apply, Matrix.mul_apply, Matrix.vecMulVec_apply,
      Pi.smul_apply, Pi.star_apply, Matrix.mulVec, dotProduct, smul_eq_mul, star_mul',
      star_sum, Finset.mul_sum, Finset.sum_mul]
    rw [hβ_real]
    dsimp [β]
    simp only [dotProduct, Pi.star_apply]
    refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
    rw [show (starRingEnd ℂ) (Pperp j k) = star (Pperp j k) from rfl,
      show (starRingEnd ℂ) (Q k l) = star (Q k l) from rfl,
      hPp_herm.apply k j, hQ_herm.apply l k]
    simp only [Complex.star_def]
    ring
  have hPpQP : Pperp * Q * P = Matrix.vecMulVec w (star b) := by
    have hconj : (P * Q * Pperp)ᴴ = Matrix.vecMulVec w (star b) := by
      rw [hPQPp]; ext i j; simp [Matrix.vecMulVec_apply, mul_comm]
    rw [conjTranspose_mul, conjTranspose_mul, hP_herm.eq, hQ_herm.eq, hPp_herm.eq,
      ← Matrix.mul_assoc] at hconj
    exact hconj
  change Q = _
  rw [hQ_decomp, hPQP, hPQPp, hPpQP]

private lemma exists_continuous_density_of_normalized {n : ℕ} [NeZero n]
    {A : Matrix (Fin n) (Fin n) ℂ} {b : Fin n → ℂ} (hG : IsGFilter A b)
    (hnorm : A * Aᴴ + Matrix.vecMulVec b (star b) = 1)
    {S : Matrix (Fin n) (Fin n) ℂ} (hS : IsGFilterCovarianceSubspace A b S) :
    ∃ Φ : ℝ → ℝ, Continuous Φ ∧ gFilterDensityCovarianceOp A b Φ = S := by
  let Q := S - A * S * Aᴴ
  let β : ℂ := star b ⬝ᵥ b
  let q₀ : ℝ := (β⁻¹ * (star b ⬝ᵥ (Q *ᵥ b)) * β⁻¹).re
  let w : Fin n → ℂ := β⁻¹ • ((1 - rankOneProj b) *ᵥ (Q *ᵥ b))
  have hQ_decomp : Q = (q₀ : ℂ) • Matrix.vecMulVec b (star b) +
      Matrix.vecMulVec b (star w) + Matrix.vecMulVec w (star b) :=
    gFilterCovarianceSubspace_decomp_Q hS
  have hw_mem : w ∈ LinearMap.range (Matrix.controllabilityVectorMatrix A b).mulVecLin := by
    rw [(range_controllabilityVectorMatrix_eq_top_iff A b).mpr hG.isReachablePair]; trivial
  obtain ⟨c_raw, hc_raw⟩ := LinearMap.mem_range.mp hw_mem
  let e : Fin (Fintype.card (Fin n)) ≃ Fin n := finCongr (Fintype.card_fin n)
  let c : Fin n → ℂ := fun k ↦ c_raw (e.symm k)
  have hw_sum : w = ∑ k : Fin n, c k • (A ^ (k : ℕ) *ᵥ b) := by
    rw [← hc_raw]; ext i
    simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct,
      Matrix.controllabilityVectorMatrix_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, c]
    rw [← e.sum_comp
      (fun k : Fin n ↦ c_raw (e.symm k) * ∑ x_1 : Fin n, (A ^ (k : ℕ)) i x_1 * b x_1)]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    simp only [Equiv.symm_apply_apply]
    rw [mul_comm]
    rfl
  have hbb : Matrix.vecMulVec b (star b) = 1 - A * Aᴴ := eq_sub_of_add_eq' hnorm
  let r₀ : ℝ := q₀ + 2 * (c 0).re
  let E : Matrix (Fin n) (Fin n) ℂ :=
    (r₀ : ℂ) • 1 + ∑ k ∈ Finset.univ.erase 0, (c k • A ^ (k : ℕ) + star (c k) • (Aᴴ) ^ (k : ℕ))
  have hE_stein : E - A * E * Aᴴ = Q := by
    have hterm0 : ((r₀ : ℂ) • 1) - A * ((r₀ : ℂ) • 1) * Aᴴ =
        ((q₀ : ℂ) + c 0 + star (c 0)) • Matrix.vecMulVec b (star b) := by
      have hr0_c : (r₀ : ℂ) = (q₀ : ℂ) + c 0 + star (c 0) := by
        dsimp [r₀]; push_cast
        have hcc : c 0 + starRingEnd ℂ (c 0) = 2 * ((c 0).re : ℂ) := by
          apply Complex.ext <;> simp [two_mul]
        rw [← hcc]; ring
      rw [hr0_c, Matrix.mul_smul, Matrix.smul_mul, ← smul_sub, Matrix.mul_one, hbb]
    have hterm_k : ∀ k : Fin n, k ≠ 0 →
        (c k • A ^ (k : ℕ) + star (c k) • (Aᴴ) ^ (k : ℕ)) -
          A * (c k • A ^ (k : ℕ) + star (c k) • (Aᴴ) ^ (k : ℕ)) * Aᴴ =
        c k • Matrix.vecMulVec (A ^ (k : ℕ) *ᵥ b) (star b) +
          star (c k) • Matrix.vecMulVec b (star (A ^ (k : ℕ) *ᵥ b)) := by
      intro k _
      have h1 : A ^ (k : ℕ) - A * A ^ (k : ℕ) * Aᴴ =
          Matrix.vecMulVec (A ^ (k : ℕ) *ᵥ b) (star b) := by
        have hprod : A ^ (k : ℕ) * Matrix.vecMulVec b (star b) =
            Matrix.vecMulVec (A ^ (k : ℕ) *ᵥ b) (star b) := by
          ext i j
          simp [Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.mulVec, dotProduct,
            Finset.sum_mul, mul_assoc]
        have hpow_r : A * A ^ (k : ℕ) * Aᴴ = A ^ (k : ℕ) * (A * Aᴴ) := by
          rw [← pow_succ', pow_succ, Matrix.mul_assoc]
        rw [← hprod, hbb, Matrix.mul_sub, Matrix.mul_one, hpow_r]
      have h2 : (Aᴴ) ^ (k : ℕ) - A * (Aᴴ) ^ (k : ℕ) * Aᴴ =
          Matrix.vecMulVec b (star (A ^ (k : ℕ) *ᵥ b)) := by
        have hconj := congrArg Matrix.conjTranspose h1
        rw [conjTranspose_sub, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose,
          conjTranspose_pow, ← Matrix.mul_assoc] at hconj
        have hvec : (Matrix.vecMulVec (A ^ (k : ℕ) *ᵥ b) (star b))ᴴ =
            Matrix.vecMulVec b (star (A ^ (k : ℕ) *ᵥ b)) := by
          ext i j; simp [Matrix.vecMulVec_apply, mul_comm]
        rwa [hvec] at hconj
      calc (c k • A ^ (k : ℕ) + star (c k) • (Aᴴ) ^ (k : ℕ)) -
            A * (c k • A ^ (k : ℕ) + star (c k) • (Aᴴ) ^ (k : ℕ)) * Aᴴ
          = c k • (A ^ (k : ℕ) - A * A ^ (k : ℕ) * Aᴴ) +
              star (c k) • ((Aᴴ) ^ (k : ℕ) - A * (Aᴴ) ^ (k : ℕ) * Aᴴ) := by
            simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
              sub_eq_add_neg, smul_add, smul_neg]
            abel
        _ = c k • Matrix.vecMulVec (A ^ (k : ℕ) *ᵥ b) (star b) +
              star (c k) • Matrix.vecMulVec b (star (A ^ (k : ℕ) *ᵥ b)) := by rw [h1, h2]
    have hE_expand : E - A * E * Aᴴ =
        (((r₀ : ℂ) • 1) - A * ((r₀ : ℂ) • 1) * Aᴴ) +
          ∑ k ∈ Finset.univ.erase 0,
            ((c k • A ^ (k : ℕ) + star (c k) • (Aᴴ) ^ (k : ℕ)) -
              A * (c k • A ^ (k : ℕ) + star (c k) • (Aᴴ) ^ (k : ℕ)) * Aᴴ) := by
      dsimp [E]
      rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_sum, Matrix.sum_mul, add_sub_add_comm,
        ← Finset.sum_sub_distrib]
    rw [hE_expand, hterm0,
      Finset.sum_congr rfl fun k hk ↦ hterm_k k (Finset.ne_of_mem_erase hk),
      hQ_decomp, hw_sum]
    have hw_left : Matrix.vecMulVec (∑ k : Fin n, c k • (A ^ (k : ℕ) *ᵥ b)) (star b) =
        c 0 • Matrix.vecMulVec b (star b) +
          ∑ k ∈ Finset.univ.erase 0, c k • Matrix.vecMulVec (A ^ (k : ℕ) *ᵥ b) (star b) := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin n))]
      ext i j
      simp only [Matrix.vecMulVec_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul,
        Finset.sum_mul, Matrix.add_apply, Matrix.smul_apply, Matrix.sum_apply, Finset.sum_apply,
        Fin.val_zero, pow_zero, one_mulVec]
      congr 1
      · ring
      · exact Finset.sum_congr rfl fun k _ ↦ by ring
    have hw_right : Matrix.vecMulVec b (star (∑ k : Fin n, c k • (A ^ (k : ℕ) *ᵥ b))) =
        star (c 0) • Matrix.vecMulVec b (star b) +
          ∑ k ∈ Finset.univ.erase 0, star (c k) • Matrix.vecMulVec b (star (A ^ (k : ℕ) *ᵥ b)) := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin n))]
      ext i j
      simp only [Matrix.vecMulVec_apply, Pi.star_apply, Pi.add_apply, Pi.smul_apply, star_add,
        star_sum, star_mul', mul_add, Finset.mul_sum, Matrix.add_apply, Matrix.smul_apply,
        Matrix.sum_apply, Finset.sum_apply, Fin.val_zero, pow_zero, one_mulVec, smul_eq_mul]
      congr 1
      · ring
      · exact Finset.sum_congr rfl fun k _ ↦ by ring
    rw [hw_left, hw_right, Finset.sum_add_distrib]
    simp only [add_smul]; abel
  have hS_eq_E : S = E :=
    (eq_complexSteinSeries_of_sub_conj_eq (fun μ hμ ↦ hG.isComplexSchurStable μ hμ) rfl).trans
      (eq_complexSteinSeries_of_sub_conj_eq (fun μ hμ ↦ hG.isComplexSchurStable μ hμ) hE_stein).symm
  let Φ : ℝ → ℝ := fun θ ↦
    r₀ + ∑ k ∈ Finset.univ.erase 0, 2 * (c k * Complex.exp (Complex.I * (k : ℂ) * (θ : ℂ))).re
  have hΦ_cont : Continuous Φ := by fun_prop
  refine ⟨Φ, hΦ_cont, ?_⟩
  rw [hS_eq_E]
  ext i j
  rw [gFilterDensityCovarianceOp_apply]
  let gij : ℝ → ℂ := fun θ ↦ gFilterFreqVec A b θ i * star (gFilterFreqVec A b θ j)
  have hgij_cont : Continuous gij := by
    have hg := hG.isComplexSchurStable.continuous_gFilterFreqVec b
    exact ((continuous_apply i).comp hg).mul ((continuous_apply j).comp hg).star
  have hΦ_complex : ∀ θ : ℝ, (Φ θ : ℂ) =
      (r₀ : ℂ) + ∑ k ∈ Finset.univ.erase 0,
        (c k * Complex.exp (Complex.I * (k : ℂ) * (θ : ℂ)) +
          star (c k) * Complex.exp (-Complex.I * (k : ℂ) * (θ : ℂ))) := by
    intro θ; dsimp [Φ]; push_cast; congr 1
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hconj : starRingEnd ℂ (c k * Complex.exp (Complex.I * (k : ℂ) * (θ : ℂ))) =
        starRingEnd ℂ (c k) * Complex.exp (-Complex.I * (k : ℂ) * (θ : ℂ)) := by
      rw [map_mul, ← Complex.exp_conj]
      congr 1; simp only [map_mul, Complex.conj_I, Complex.conj_natCast, Complex.conj_ofReal]
    rw [← hconj]
    apply Complex.ext <;> simp [two_mul]
    ring
  have hint_const : IntegrableOn (fun θ : ℝ ↦ (r₀ : ℂ) * gij θ)
      (Set.Ico (0 : ℝ) (2 * Real.pi)) volume :=
    (continuous_const.mul hgij_cont).continuousOn.integrableOn_Icc.mono_set Set.Ico_subset_Icc_self
  have hint_term : ∀ k ∈ Finset.univ.erase (0 : Fin n),
      IntegrableOn (fun θ : ℝ ↦
        (c k * Complex.exp (Complex.I * (k : ℂ) * (θ : ℂ)) +
          star (c k) * Complex.exp (-Complex.I * (k : ℂ) * (θ : ℂ))) * gij θ)
        (Set.Ico (0 : ℝ) (2 * Real.pi)) volume := fun k _ ↦
    ((by fun_prop : Continuous fun θ : ℝ ↦
      c k * Complex.exp (Complex.I * (k : ℂ) * (θ : ℂ)) +
        star (c k) * Complex.exp (-Complex.I * (k : ℂ) * (θ : ℂ))).mul
      hgij_cont).continuousOn.integrableOn_Icc.mono_set Set.Ico_subset_Icc_self
  have h0_eval : ((1 / (2 * Real.pi) : ℝ) : ℂ) *
      ∫ θ in Set.Ico (0 : ℝ) (2 * Real.pi), gij θ = (1 : Matrix (Fin n) (Fin n) ℂ) i j := by
    simpa [gij] using
      normalized_gFilterDensityCovarianceOp_exp_nat_entry hG.isComplexSchurStable hnorm 0 i j
  have hk_eval := normalized_gFilterDensityCovarianceOp_exp_nat_entry hG.isComplexSchurStable hnorm
  have hk_neg_eval :=
    normalized_gFilterDensityCovarianceOp_exp_neg_nat_entry hG.isComplexSchurStable hnorm
  calc ((1 / (2 * Real.pi) : ℝ) : ℂ) *
        ∫ θ in Set.Ico (0 : ℝ) (2 * Real.pi), (Φ θ : ℂ) * gij θ
      = ((1 / (2 * Real.pi) : ℝ) : ℂ) *
          ∫ θ in Set.Ico (0 : ℝ) (2 * Real.pi),
            ((r₀ : ℂ) * gij θ + ∑ k ∈ Finset.univ.erase 0,
              (c k * Complex.exp (Complex.I * (k : ℂ) * (θ : ℂ)) +
                star (c k) * Complex.exp (-Complex.I * (k : ℂ) * (θ : ℂ))) * gij θ) := by
          congr 2; ext θ; rw [hΦ_complex θ, add_mul, Finset.sum_mul]
    _ = (r₀ : ℂ) * (((1 / (2 * Real.pi) : ℝ) : ℂ) * ∫ θ in Set.Ico (0 : ℝ) (2 * Real.pi), gij θ) +
          ∑ k ∈ Finset.univ.erase 0,
            (c k * (((1 / (2 * Real.pi) : ℝ) : ℂ) *
              ∫ θ in Set.Ico (0 : ℝ) (2 * Real.pi),
                Complex.exp (Complex.I * (k : ℂ) * (θ : ℂ)) * gij θ) +
              star (c k) * (((1 / (2 * Real.pi) : ℝ) : ℂ) *
                ∫ θ in Set.Ico (0 : ℝ) (2 * Real.pi),
                  Complex.exp (-Complex.I * (k : ℂ) * (θ : ℂ)) * gij θ)) := by
          rw [integral_add hint_const (integrableOn_finset_sum_complex_converse _ hint_term),
            integral_finset_sum_complex_converse _ hint_term, mul_add, Finset.mul_sum,
            integral_const_mul, mul_left_comm]
          congr 1; refine Finset.sum_congr rfl fun k _ ↦ ?_
          have hint_p : IntegrableOn
              (fun θ : ℝ ↦ (c k * Complex.exp (Complex.I * (k : ℂ) * (θ : ℂ))) * gij θ)
              (Set.Ico (0 : ℝ) (2 * Real.pi)) volume :=
            ((by fun_prop : Continuous fun θ : ℝ ↦
              c k * Complex.exp (Complex.I * (k : ℂ) * (θ : ℂ))).mul
              hgij_cont).continuousOn.integrableOn_Icc.mono_set Set.Ico_subset_Icc_self
          have hint_m : IntegrableOn
              (fun θ : ℝ ↦ (star (c k) * Complex.exp (-Complex.I * (k : ℂ) * (θ : ℂ))) * gij θ)
              (Set.Ico (0 : ℝ) (2 * Real.pi)) volume :=
            ((by fun_prop : Continuous fun θ : ℝ ↦
              star (c k) * Complex.exp (-Complex.I * (k : ℂ) * (θ : ℂ))).mul
              hgij_cont).continuousOn.integrableOn_Icc.mono_set Set.Ico_subset_Icc_self
          simp_rw [add_mul]; rw [integral_add hint_p hint_m, mul_add]
          simp_rw [mul_assoc]; rw [integral_const_mul, integral_const_mul, mul_left_comm,
            mul_left_comm ((1 / (2 * Real.pi) : ℝ) : ℂ)]
    _ = E i j := by
          dsimp [E]
          simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul]
          rw [h0_eval]; congr 1
          exact Finset.sum_congr rfl fun k _ ↦ by rw [hk_eval, hk_neg_eval]

private lemma gFilterDensityCovarianceOp_conj_of_transfer {n : ℕ}
    {A A' M : Matrix (Fin n) (Fin n) ℂ} {b b' : Fin n → ℂ}
    (hA' : IsComplexSchurStable A') (hM_det : IsUnit M.det)
    (htf : ∀ θ : ℝ, gFilterFreqVec A' b' θ = M⁻¹ *ᵥ gFilterFreqVec A b θ)
    {Φ : ℝ → ℝ} (hΦ_cont : Continuous Φ) :
    M * gFilterDensityCovarianceOp A' b' Φ * Mᴴ = gFilterDensityCovarianceOp A b Φ := by
  let s : Set ℝ := Set.Ico (0 : ℝ) (2 * Real.pi)
  let c : ℂ := ((1 / (2 * Real.pi) : ℝ) : ℂ)
  have hg' := hA'.continuous_gFilterFreqVec b'
  have hint' : ∀ k l : Fin n, IntegrableOn
      (fun θ : ℝ ↦ (Φ θ : ℂ) * (gFilterFreqVec A' b' θ k * star (gFilterFreqVec A' b' θ l)))
      s volume := fun k l ↦
    ((Complex.continuous_ofReal.comp hΦ_cont).mul
      (((continuous_apply k).comp hg').mul
        ((continuous_apply l).comp hg').star)).continuousOn.integrableOn_Icc.mono_set
      Set.Ico_subset_Icc_self
  ext i j
  rw [gFilterDensityCovarianceOp_apply]
  simp only [Matrix.mul_apply, gFilterDensityCovarianceOp_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  have hint_inner : ∀ k : Fin n, IntegrableOn (fun θ : ℝ ↦
      ∑ l : Fin n, (c * M i k * Mᴴ l j) *
        ((Φ θ : ℂ) * (gFilterFreqVec A' b' θ k * star (gFilterFreqVec A' b' θ l)))) s volume :=
    fun k ↦ integrableOn_finset_sum_complex_converse _ fun l _ ↦ (hint' k l).const_mul _
  have hpull : (∑ k : Fin n, ∑ l : Fin n,
        M i k * (c * ∫ θ in s,
          (Φ θ : ℂ) * (gFilterFreqVec A' b' θ k * star (gFilterFreqVec A' b' θ l))) * Mᴴ l j) =
      c * ∫ θ in s, ∑ k : Fin n, ∑ l : Fin n,
        (M i k * Mᴴ l j) *
          ((Φ θ : ℂ) * (gFilterFreqVec A' b' θ k * star (gFilterFreqVec A' b' θ l))) := by
    rw [integral_finset_sum_complex_converse _ fun k _ ↦
      integrableOn_finset_sum_complex_converse _ fun l _ ↦ (hint' k l).const_mul _,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [integral_finset_sum_complex_converse _ fun l _ ↦ (hint' k l).const_mul _, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [integral_const_mul]
    ring
  rw [hpull]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ico fun θ _ ↦ ?_
  have hg_rel : gFilterFreqVec A b θ = M *ᵥ gFilterFreqVec A' b' θ := by
    rw [htf θ, mulVec_mulVec, mul_nonsing_inv M hM_det, one_mulVec]
  rw [hg_rel]
  simp only [Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, star_sum,
    star_mul', Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
  ring

/-! ### Main converse theorem and subspace characterization -/

/-- Converse direction of Ferrante--Ramponi--Ticozzi (2012, Prop. 3.2): every matrix $S$ in
the G-filter covariance subspace is realized by a continuous real-valued power spectral density
$\Phi : \mathbb{R} \to \mathbb{R}$ and hence lies in the range of $\Gamma$ on finite signed
measures. -/
theorem exists_continuous_density_gFilterCovarianceOp_of_isGFilterCovarianceSubspace {n : ℕ}
    {A : Matrix (Fin n) (Fin n) ℂ} {b : Fin n → ℂ} (hG : IsGFilter A b)
    {S : Matrix (Fin n) (Fin n) ℂ} (hS : IsGFilterCovarianceSubspace A b S) :
    ∃ Φ : ℝ → ℝ, Continuous Φ ∧ gFilterDensityCovarianceOp A b Φ = S ∧
      ∃ μ₁ μ₂ : Measure ℝ, IsFiniteMeasure μ₁ ∧ IsFiniteMeasure μ₂ ∧
        S = gFilterSignedCovarianceOp A b μ₁ μ₂ := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · refine ⟨0, continuous_const, Subsingleton.elim _ _, 0, 0, inferInstance, inferInstance,
      Subsingleton.elim _ _⟩
  · have : NeZero n := ⟨hn.ne'⟩
    obtain ⟨M, _, hM_unit, _, _, hnorm, hspec, hrank, htf⟩ :=
      exists_hermitian_sqrt_normalization (fun μ hμ ↦ hG.isComplexSchurStable μ hμ)
        hG.isReachablePair
    set A' := M⁻¹ * A * M
    set b' := M⁻¹ *ᵥ b
    have hG' : IsGFilter A' b' := ⟨fun μ hμ ↦ hG.isComplexSchurStable μ (hspec ▸ hμ), hrank⟩
    set S' := M⁻¹ * S * (M⁻¹)ᴴ
    have hM_det : IsUnit M.det := (isUnit_iff_isUnit_det M).mp hM_unit
    have hS'_sub : IsGFilterCovarianceSubspace A' b' S' := by
      refine ⟨isHermitian_mul_mul_conjTranspose M⁻¹ hS.1, ?_⟩
      let Q := S - A * S * Aᴴ
      let β : ℂ := star b ⬝ᵥ b
      let q₀ : ℝ := (β⁻¹ * (star b ⬝ᵥ (Q *ᵥ b)) * β⁻¹).re
      let w : Fin n → ℂ := β⁻¹ • ((1 - rankOneProj b) *ᵥ (Q *ᵥ b))
      have hQ_decomp : Q = (q₀ : ℂ) • Matrix.vecMulVec b (star b) +
          Matrix.vecMulVec b (star w) + Matrix.vecMulVec w (star b) :=
        gFilterCovarianceSubspace_decomp_Q hS
      have hQ'_eq : S' - A' * S' * A'ᴴ = M⁻¹ * Q * (M⁻¹)ᴴ := by
        dsimp [S', A', Q]
        have hconj : (M⁻¹ * A * M)ᴴ = Mᴴ * Aᴴ * (M⁻¹)ᴴ := by
          simp only [conjTranspose_mul, Matrix.mul_assoc]
        rw [hconj, Matrix.mul_sub, Matrix.sub_mul]
        congr 1
        calc (M⁻¹ * A * M) * (M⁻¹ * S * (M⁻¹)ᴴ) * (Mᴴ * Aᴴ * (M⁻¹)ᴴ)
            = M⁻¹ * (A * (M * M⁻¹) * S * ((M⁻¹)ᴴ * Mᴴ) * Aᴴ) * (M⁻¹)ᴴ := by
                simp only [Matrix.mul_assoc]
          _ = M⁻¹ * (A * S * Aᴴ) * (M⁻¹)ᴴ := by
                have h1 : M * M⁻¹ = 1 := mul_nonsing_inv M hM_det
                have h2 : (M⁻¹)ᴴ * Mᴴ = 1 := by rw [← conjTranspose_mul, h1, conjTranspose_one]
                rw [h1, Matrix.mul_one, h2, Matrix.mul_one]
      let Pperp' := 1 - rankOneProj b'
      have hMQM : M⁻¹ * Q * (M⁻¹)ᴴ = (q₀ : ℂ) • Matrix.vecMulVec b' (star b') +
          Matrix.vecMulVec b' (star (M⁻¹ *ᵥ w)) + Matrix.vecMulVec (M⁻¹ *ᵥ w) (star b') := by
        have hvv : ∀ u v : Fin n → ℂ,
            M⁻¹ * Matrix.vecMulVec u (star v) * (M⁻¹)ᴴ =
              Matrix.vecMulVec (M⁻¹ *ᵥ u) (star (M⁻¹ *ᵥ v)) := by
          intro u v; ext i j
          simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.conjTranspose_apply,
            Matrix.mulVec, dotProduct, Pi.star_apply, star_sum, star_mul', Finset.mul_sum,
            Finset.sum_mul]
          refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
          ring
        calc M⁻¹ * Q * (M⁻¹)ᴴ
            = M⁻¹ * ((q₀ : ℂ) • Matrix.vecMulVec b (star b) +
                Matrix.vecMulVec b (star w) + Matrix.vecMulVec w (star b)) * (M⁻¹)ᴴ := by
                rw [hQ_decomp]
          _ = (q₀ : ℂ) • (M⁻¹ * Matrix.vecMulVec b (star b) * (M⁻¹)ᴴ) +
                M⁻¹ * Matrix.vecMulVec b (star w) * (M⁻¹)ᴴ +
                M⁻¹ * Matrix.vecMulVec w (star b) * (M⁻¹)ᴴ := by
                rw [Matrix.mul_add, Matrix.mul_add, Matrix.add_mul, Matrix.add_mul,
                  Matrix.mul_smul, Matrix.smul_mul]
          _ = (q₀ : ℂ) • Matrix.vecMulVec b' (star b') +
                Matrix.vecMulVec b' (star (M⁻¹ *ᵥ w)) +
                Matrix.vecMulVec (M⁻¹ *ᵥ w) (star b') := by
                rw [hvv b b, hvv b w, hvv w b]
      change Pperp' * (S' - A' * S' * A'ᴴ) * Pperp' = 0
      rw [hQ'_eq, hMQM]
      have hvv_left : ∀ v : Fin n → ℂ, Pperp' * Matrix.vecMulVec b' (star v) = 0 := by
        intro v; ext i j
        have hrow : (Pperp' *ᵥ b') i = 0 := by
          dsimp [Pperp']; rw [one_sub_rankOneProj_mulVec_self]; rfl
        calc (Pperp' * Matrix.vecMulVec b' (star v)) i j
            = (∑ k : Fin n, Pperp' i k * b' k) * star (v j) := by
                simp [Matrix.mul_apply, Matrix.vecMulVec_apply, Finset.sum_mul, mul_assoc]
          _ = (Pperp' *ᵥ b') i * star (v j) := rfl
          _ = 0 := by rw [hrow, zero_mul]
      have hvv_right : ∀ u : Fin n → ℂ, Matrix.vecMulVec u (star b') * Pperp' = 0 := by
        intro u
        have hconj := congrArg Matrix.conjTranspose (hvv_left u)
        rw [conjTranspose_mul, (isHermitian_one_sub_rankOneProj b').eq, conjTranspose_zero] at hconj
        have heq : (Matrix.vecMulVec b' (star u))ᴴ = Matrix.vecMulVec u (star b') := by
          ext i j; simp [Matrix.vecMulVec_apply, mul_comm]
        rwa [heq] at hconj
      calc Pperp' * ((q₀ : ℂ) • Matrix.vecMulVec b' (star b') +
              Matrix.vecMulVec b' (star (M⁻¹ *ᵥ w)) +
              Matrix.vecMulVec (M⁻¹ *ᵥ w) (star b')) * Pperp'
          = (q₀ : ℂ) • ((Pperp' * Matrix.vecMulVec b' (star b')) * Pperp') +
              (Pperp' * Matrix.vecMulVec b' (star (M⁻¹ *ᵥ w))) * Pperp' +
              Pperp' * (Matrix.vecMulVec (M⁻¹ *ᵥ w) (star b') * Pperp') := by
              simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
                Matrix.mul_assoc]
        _ = 0 := by
              rw [hvv_left b', zero_mul, smul_zero, hvv_left (M⁻¹ *ᵥ w), zero_mul, add_zero,
                hvv_right (M⁻¹ *ᵥ w), Matrix.mul_zero, add_zero]
    obtain ⟨Φ, hΦ_cont, hΦ_eq'⟩ := exists_continuous_density_of_normalized hG' hnorm hS'_sub
    have hconj := gFilterDensityCovarianceOp_conj_of_transfer hG'.isComplexSchurStable hM_det
      (fun θ ↦ (htf (Complex.exp (Complex.I * (θ : ℂ)))
        (hG.isComplexSchurStable.isUnit_exp_smul_one_sub θ)).2) hΦ_cont
    have hΦ_eq : gFilterDensityCovarianceOp A b Φ = S := by
      calc gFilterDensityCovarianceOp A b Φ
          = M * gFilterDensityCovarianceOp A' b' Φ * Mᴴ := hconj.symm
        _ = M * S' * Mᴴ := by rw [hΦ_eq']
        _ = (M * M⁻¹) * S * ((M⁻¹)ᴴ * Mᴴ) := by dsimp [S']; simp only [Matrix.mul_assoc]
        _ = S := by
            have h1 : M * M⁻¹ = 1 := mul_nonsing_inv M hM_det
            have h2 : (M⁻¹)ᴴ * Mᴴ = 1 := by rw [← conjTranspose_mul, h1, conjTranspose_one]
            rw [h1, Matrix.one_mul, h2, Matrix.mul_one]
    obtain ⟨μ₁, μ₂, hμ₁, hμ₂, hsigned⟩ :=
      exists_finite_measures_gFilterDensityCovarianceOp_eq_signed hG.isComplexSchurStable b hΦ_cont
    exact ⟨Φ, hΦ_cont, hΦ_eq, μ₁, μ₂, hμ₁, hμ₂, hΦ_eq.symm.trans hsigned⟩

/-- Full Ferrante--Ramponi--Ticozzi (2012, Prop. 3.2) subspace characterization
(`\eqref{equal_constraint}`): for a G-filter $(A, \mathbf{b})$, a matrix $S \in \mathbb{C}^{n
\times n}$ satisfies $(I - \Pi_{\mathbf{b}})(S - A S A^*)(I - \Pi_{\mathbf{b}}) = 0$ with $S =
S^*$ if and only if $S = \Gamma(A, \mathbf{b}, \mu_1) - \Gamma(A, \mathbf{b}, \mu_2)$ for finite
Borel measures $\mu_1, \mu_2$ on $\mathbb{R}$. -/
theorem isGFilterCovarianceSubspace_iff_exists_finite_measures {n : ℕ}
    {A : Matrix (Fin n) (Fin n) ℂ} {b : Fin n → ℂ} (hG : IsGFilter A b)
    (S : Matrix (Fin n) (Fin n) ℂ) :
    IsGFilterCovarianceSubspace A b S ↔
      ∃ μ₁ μ₂ : Measure ℝ, IsFiniteMeasure μ₁ ∧ IsFiniteMeasure μ₂ ∧
        S = gFilterSignedCovarianceOp A b μ₁ μ₂ := by
  refine ⟨fun hS ↦ ?_, ?_⟩
  · obtain ⟨_, _, _, μ₁, μ₂, hμ₁, hμ₂, hS_eq⟩ :=
      exists_continuous_density_gFilterCovarianceOp_of_isGFilterCovarianceSubspace hG hS
    exact ⟨μ₁, μ₂, hμ₁, hμ₂, hS_eq⟩
  · rintro ⟨μ₁, μ₂, hμ₁, hμ₂, rfl⟩
    exact isGFilterCovarianceSubspace_gFilterSignedCovarianceOp hG.isComplexSchurStable b μ₁ μ₂

end Papers.arxiv_2601_18279
