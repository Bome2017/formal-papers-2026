module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexey Peregudin, Ngoc Tuan Dinh, "Minimal
   Experiments for Robust Stabilization: Information, Spectral Geometry, and Duration",
   arXiv:2610.02187 (v1), https://arxiv.org/abs/2610.02187v1. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.LeastSingularValue
public import PaperLib.Analysis.Matrix.RealSpectralSplitting
public import PaperLib.Optimization.Control.Controllability.Basic
public import Papers.arxiv_2610_02187.ComplexPerturbations
public import Papers.arxiv_2610_02187.MeasuredEnclosure
public import Papers.arxiv_2610_02187.MinimumDuration
public import Papers.arxiv_2610_02187.Model
public import Papers.arxiv_2610_02187.SpectralBoundaryBezout
public import Papers.arxiv_2610_02187.SpectralBoundaryCRT
public import Papers.arxiv_2610_02187.SpectralFloor
public import Papers.arxiv_2610_02187.SpectralGroupBounds
public import Papers.arxiv_2610_02187.Tolerance
public import Mathlib.Basic.Real.Basic

import Papers.arxiv_2610_02187.TransferAndParseval
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Polynomial.Splits
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.FieldTheory.IsAlgClosed.Spectrum
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import Mathlib.LinearAlgebra.Matrix.Charpoly.Minpoly

/-!
# Spectral Boundary Oracle Ceiling and Competitive Shortest-Experiment Theorem

This module completes the proof of Theorem 3 (`\label{thm:competitive}`,
`\eqref{eq:boundary-oracle}`, `\eqref{eq:boundary-competitive}`) from Section 4-B and Appendix G
of Peregudin and Dinh (`arXiv:2610.02187v1`). All proofs use only
standard Lean axioms.

## Main declarations

- `oracle_boundary_ceiling_controllabilityBlock`: controllability-free causal oracle upper bound
  `\Gamma(A, B) \le \sqrt{m}\,\beta\,\sigma_{\min}(\mathcal{C}_d)` with `\beta(n, M, b_0) > 0`
  independent of `m`.
- `oracle_boundary_ceiling`: Part (ii) of Theorem 3 (`\eqref{eq:boundary-oracle}`),
  `\Gamma(A, B) \le \sqrt{m}\,\beta\,\sigma_{\min}(\mathcal{C})` with `\beta` depending only on
  `n, M, b_0`.
- `theorem_competitive`: Full Theorem 3 (`\label{thm:competitive}`,
  `\eqref{eq:boundary-competitive}`), combining `short_experiment_floor` and
  `oracle_boundary_ceiling` together with the competitive comparison chain
  `\alpha \sigma_{\min}(\mathcal{C}) / \max\{1, \kappa\} \le E_{\mathrm{meas}}^\kappa
  \le \Gamma(A, B) \le \sqrt{m}\,\beta\,\sigma_{\min}(\mathcal{C})`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2610.02187v1`):
- Section 4-B (`\label{thm:competitive}`, `\eqref{eq:boundary-oracle}`,
  `\eqref{eq:boundary-competitive}`): `oracle_boundary_ceiling`, `theorem_competitive`.
- Appendix G: `d = 1` modal ceiling and `d ≥ 2` spectral-group
  recombination using the CRT remainder-matrix bounds in `SpectralBoundaryBezout`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2610_02187

open Matrix
open scoped BigOperators Matrix.Norms.L2Operator

/-! ### 1. Complex Matrix Helpers and `d = 1` Modal Ceiling -/

section HelpersAndDegreeOne

private lemma map_pow_ofReal_sb {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    ∀ k : ℕ, (A ^ k).map Complex.ofRealHom = (A.map Complex.ofRealHom) ^ k
  | 0 => by
    ext i j
    simp only [pow_zero, Matrix.map_apply, Matrix.one_apply, Complex.ofRealHom_eq_coe]
    split_ifs <;> simp
  | k + 1 => by
    rw [pow_succ, pow_succ, ← map_pow_ofReal_sb A k]
    ext i j
    simp only [Matrix.map_apply, Matrix.mul_apply, Complex.ofRealHom_eq_coe, Complex.ofReal_sum,
      Complex.ofReal_mul]

private lemma map_aeval_ofReal_sb {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (q : Polynomial ℝ) :
    (Polynomial.aeval A q).map Complex.ofRealHom =
      Polynomial.aeval (A.map Complex.ofRealHom) (q.map (algebraMap ℝ ℂ)) := by
  rw [Polynomial.aeval_eq_sum_range, Polynomial.aeval_eq_sum_range,
    Polynomial.natDegree_map_eq_of_injective (algebraMap ℝ ℂ).injective]
  ext i j
  simp only [Matrix.map_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
    Polynomial.coeff_map, Complex.ofRealHom_eq_coe, Complex.ofReal_sum, Complex.ofReal_mul]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [← map_pow_ofReal_sb A k]
  simp [Complex.ofRealHom_eq_coe]

private lemma l2VecNormC_ofReal {n : ℕ} (q : Fin n → ℝ) :
    l2VecNormC (fun i ↦ (q i : ℂ)) = ‖WithLp.toLp 2 q‖ := by
  refine le_antisymm (le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg _) ?_)
    (le_of_pow_le_pow_left₀ two_ne_zero (l2VecNormC_nonneg _) ?_)
  · rw [l2VecNormC_sq, EuclideanSpace.norm_sq_eq]; simp
  · rw [l2VecNormC_sq, EuclideanSpace.norm_sq_eq]; simp

private lemma l2VecNormC_sum_le {ι : Type*} {n : ℕ} (s : Finset ι) (f : ι → Fin n → ℂ) :
    l2VecNormC (∑ j ∈ s, f j) ≤ ∑ j ∈ s, l2VecNormC (f j) := by
  classical
  induction s using Finset.induction with
  | empty => simp [l2VecNormC_def]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    have htri : l2VecNormC (f a + ∑ j ∈ s, f j) ≤ l2VecNormC (f a) + l2VecNormC (∑ j ∈ s, f j) := by
      rw [l2VecNormC_def, l2VecNormC_def, l2VecNormC_def, WithLp.toLp_add]
      exact norm_add_le (WithLp.toLp 2 (f a)) (WithLp.toLp 2 (∑ j ∈ s, f j))
    exact htri.trans (add_le_add le_rfl ih)

private lemma sum_fin_singleton_list (l : List ℂ) :
    ∑ i : Fin l.length, ({l[i.1]} : Multiset ℂ) = (l : Multiset ℂ) := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [Fintype.sum_equiv (finCongr List.length_cons)
      (fun i : Fin (a :: l).length ↦ ({(a :: l)[i.1]} : Multiset ℂ))
      (fun i : Fin (l.length + 1) ↦ ({(a :: l)[i.1]} : Multiset ℂ)) (fun _ ↦ rfl),
      Fin.sum_univ_succ]
    change ({a} : Multiset ℂ) + ∑ i : Fin l.length, ({l[i.1]} : Multiset ℂ) = (a :: l : Multiset ℂ)
    rw [ih, Multiset.singleton_add, Multiset.cons_coe]

private lemma prod_finset_linear_eq_sum_sb {ι : Type*} (s : Finset ι) (S : ι → Multiset ℂ) :
    ∏ j ∈ s, ((S j).map (fun μ ↦ Polynomial.X - Polynomial.C μ)).prod =
      ((∑ j ∈ s, S j).map (fun μ ↦ Polynomial.X - Polynomial.C μ)).prod := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, Multiset.map_add, Multiset.prod_add, ih]

private lemma roots_prod_X_sub_C_multiset (S : Multiset ℂ) :
    (S.map (fun μ ↦ Polynomial.X - Polynomial.C μ)).prod.roots = S := by
  induction S using Multiset.induction with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.map_cons, Multiset.prod_cons, Polynomial.roots_mul
      (mul_ne_zero (Polynomial.X_sub_C_ne_zero a) (monic_prod_X_sub_C_multiset s).ne_zero),
      Polynomial.roots_X_sub_C, ih]
    simp

private lemma certified_level_natDegree_eq_one_ceiling {n m T : ℕ} [NeZero n]
    (hT : 1 ≤ T)
    {π : Matrix (Fin n) (Fin (T + 1)) ℝ → Matrix (Fin m) (Fin T) ℝ} (hπ : IsCausalPolicy π)
    {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ} {eps : ℝ}
    (hcert : IsCertifiedLevel 0 T π A B eps) (hdeg : (minpoly ℝ A).natDegree = 1) :
    eps ≤ Real.sqrt m *
      Matrix.leastSingularValue (controllabilityBlock A B (minpoly ℝ A).natDegree) := by
  have hInt : IsIntegral ℝ A :=
    ⟨A.charpoly, Matrix.charpoly_monic A, Matrix.aeval_self_charpoly A⟩
  have hmp_monic : (minpoly ℝ A).Monic := minpoly.monic hInt
  let μ : ℝ := -(minpoly ℝ A).coeff 0
  have hmp_eq : minpoly ℝ A = Polynomial.X - Polynomial.C μ := by
    have hsum := (minpoly ℝ A).as_sum_range' 2 (by omega)
    rw [Finset.sum_range_succ, Finset.sum_range_one] at hsum
    have hc1 : (minpoly ℝ A).coeff 1 = 1 := by
      rw [← hdeg, Polynomial.coeff_natDegree]; exact hmp_monic.leadingCoeff
    rw [hsum, hc1, Polynomial.monomial_zero_left, Polynomial.monomial_one_one_eq_X]
    dsimp only [μ]; rw [map_neg, sub_neg_eq_add, add_comm]
  have hA_eq : A = μ • (1 : Matrix (Fin n) (Fin n) ℝ) := by
    have haeval : Polynomial.aeval A (minpoly ℝ A) = 0 := minpoly.aeval ℝ A
    rw [hmp_eq, map_sub, Polynomial.aeval_X, Polynomial.aeval_C, Algebra.algebraMap_eq_smul_one]
      at haeval
    exact sub_eq_zero.mp haeval
  have hAc_eq : A.map Complex.ofRealHom = (μ : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ) := by
    rw [hA_eq]; ext i j
    simp only [Matrix.map_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
      Complex.ofRealHom_eq_coe]
    split_ifs <;> simp
  obtain ⟨q, hq_norm, hq_sv⟩ := Matrix.exists_unit_norm_transpose_mulVec_eq_leastSingularValue B
  let vc : Fin n → ℂ := fun i ↦ (q i : ℂ)
  have hvc_norm : l2VecNormC vc = 1 := by rw [l2VecNormC_ofReal, hq_norm]
  have hvc_eig : vc ᵥ* (A.map Complex.ofRealHom) = (μ : ℂ) • vc := by
    rw [hAc_eq, Matrix.vecMul_smul, Matrix.vecMul_one]
  have hmod := modal_bound_of_isCertifiedLevel hT hπ hcert hvc_eig
  rw [hvc_norm, mul_one] at hmod
  have hvcB_eq : l2VecNormC (fun r : Fin m ↦ (vc ᵥ* (B.map Complex.ofRealHom)) r) =
      Matrix.leastSingularValue B := by
    have hvec : (fun r : Fin m ↦ (vc ᵥ* (B.map Complex.ofRealHom)) r) =
        fun r : Fin m ↦ ((Bᵀ *ᵥ q) r : ℂ) := by
      ext r
      simp only [vc, Matrix.vecMul, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
        Matrix.map_apply, Complex.ofRealHom_eq_coe, Complex.ofReal_sum, Complex.ofReal_mul]
      exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
    rw [hvec, l2VecNormC_ofReal, hq_sv]
  rw [hvcB_eq] at hmod
  have hdiv_le : Real.sqrt m * Matrix.leastSingularValue B / max 1 ‖(μ : ℂ)‖ ≤
      Real.sqrt m * Matrix.leastSingularValue B :=
    div_le_self (mul_nonneg (Real.sqrt_nonneg m) (Matrix.leastSingularValue_nonneg B))
      (le_max_left 1 _)
  rw [hdeg, leastSingularValue_controllabilityBlock_one]
  exact hmod.trans hdiv_le

private lemma minpoly_complex_roots_le {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    {M : ℝ} (hρ : A.realSpectralRadius ≤ M) :
    ∀ μ ∈ ((minpoly ℝ A).map (algebraMap ℝ ℂ)).roots, ‖μ‖ ≤ M := by
  have hInt : IsIntegral ℝ A :=
    ⟨A.charpoly, Matrix.charpoly_monic A, Matrix.aeval_self_charpoly A⟩
  let p := (minpoly ℝ A).map (algebraMap ℝ ℂ)
  have hp_monic : p.Monic := (minpoly.monic hInt).map (algebraMap ℝ ℂ)
  have hdvd_char : p ∣ (A.map Complex.ofRealHom).charpoly := by
    have hdvdR : minpoly ℝ A ∣ A.charpoly := minpoly.dvd ℝ A (Matrix.aeval_self_charpoly A)
    have hdvdC : p ∣ A.charpoly.map (algebraMap ℝ ℂ) :=
      Polynomial.map_dvd (algebraMap ℝ ℂ) hdvdR
    have hcmap : (A.map Complex.ofRealHom).charpoly = A.charpoly.map (algebraMap ℝ ℂ) :=
      Matrix.charpoly_map A (algebraMap ℝ ℂ)
    rwa [hcmap]
  intro μ hμ
  have hroot_p : p.IsRoot μ := (Polynomial.mem_roots hp_monic.ne_zero).mp hμ
  have hroot_char : (A.map Complex.ofRealHom).charpoly.IsRoot μ := by
    rcases hdvd_char with ⟨q, hq⟩
    rw [Polynomial.IsRoot.def, hq, Polynomial.eval_mul, hroot_p.eq_zero, zero_mul]
  exact (Matrix.norm_le_realSpectralRadius_of_mem_spectrum
    (Matrix.mem_spectrum_of_isRoot_charpoly hroot_char)).trans hρ

private lemma frobeniusNormC_Hq_eq_leastSingularValue {n m : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (d : ℕ) {q : Fin n → ℝ}
    (hq_sv : ‖WithLp.toLp 2 ((controllabilityBlock A B d)ᵀ *ᵥ q)‖ =
      Matrix.leastSingularValue (controllabilityBlock A B d)) :
    frobeniusNormC (Matrix.of fun (k : Fin d) (r : Fin m) ↦
      ((fun i ↦ (q i : ℂ)) ᵥ* (A.map Complex.ofRealHom ^ k.1 * B.map Complex.ofRealHom)) r) =
      Matrix.leastSingularValue (controllabilityBlock A B d) := by
  let Hq : Matrix (Fin d) (Fin m) ℂ := Matrix.of fun (k : Fin d) (r : Fin m) ↦
    ((fun i ↦ (q i : ℂ)) ᵥ* (A.map Complex.ofRealHom ^ k.1 * B.map Complex.ofRealHom)) r
  have hsq : frobeniusNormC Hq ^ 2 =
      ‖WithLp.toLp 2 ((controllabilityBlock A B d)ᵀ *ᵥ q)‖ ^ 2 := by
    rw [frobeniusNormC_sq, EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun r _ ↦ ?_
    have hentry : Hq k r = ((((controllabilityBlock A B d)ᵀ *ᵥ q) (k, r) : ℝ) : ℂ) := by
      dsimp only [Hq, Matrix.of_apply]
      rw [← map_pow_ofReal_sb A k.1]
      simp only [Matrix.vecMul, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
        controllabilityBlock_apply, Matrix.mul_apply, Matrix.map_apply, Complex.ofRealHom_eq_coe,
        Complex.ofReal_sum, Complex.ofReal_mul]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [mul_comm]
    rw [hentry, Complex.norm_real]
  rw [hq_sv] at hsq
  exact le_antisymm
    (le_of_pow_le_pow_left₀ two_ne_zero (Matrix.leastSingularValue_nonneg _) hsq.le)
    (le_of_pow_le_pow_left₀ two_ne_zero (frobeniusNormC_nonneg _) hsq.ge)

private lemma row_proj_eq_rem_mul_Hq {n m d : ℕ}
    {Ac : Matrix (Fin n) (Fin n) ℂ} {Bc : Matrix (Fin n) (Fin m) ℂ}
    {p : Polynomial ℂ} (hp_monic : p.Monic) (hp_deg : p.natDegree = d) (hd2 : 2 ≤ d)
    (hp_aeval : Polynomial.aeval Ac p = 0)
    (qc : Fin n → ℂ) (ψ : Polynomial ℂ) (k : ℕ) :
    let Hq : Matrix (Fin d) (Fin m) ℂ :=
      Matrix.of fun (i : Fin d) (r : Fin m) ↦ (qc ᵥ* (Ac ^ i.1 * Bc)) r
    ((qc ᵥ* Polynomial.aeval Ac ψ) ᵥ* (Ac ^ k * Bc)) =
      fun r : Fin m ↦ ∑ i : Fin d, ((Polynomial.X ^ k * ψ) %ₘ p).coeff i.1 * Hq i r := by
  intro Hq
  let rem := (Polynomial.X ^ k * ψ) %ₘ p
  have hdiv := Polynomial.modByMonic_add_div (Polynomial.X ^ k * ψ) p
  have haeval_rem : Polynomial.aeval Ac (Polynomial.X ^ k * ψ) = Polynomial.aeval Ac rem := by
    have h1 := congrArg (Polynomial.aeval Ac) hdiv
    rw [map_add, map_mul, hp_aeval, zero_mul, add_zero] at h1
    exact h1.symm
  have hrem_deg : rem.natDegree < d := by
    have hp1 : p ≠ 1 := fun h1 ↦ by
      have := congrArg Polynomial.natDegree h1; rw [hp_deg, Polynomial.natDegree_one] at this; omega
    rw [← hp_deg]
    exact Polynomial.natDegree_modByMonic_lt _ hp_monic hp1
  have hrem_sum : Polynomial.aeval Ac rem = ∑ i : Fin d, rem.coeff i.1 • Ac ^ i.1 := by
    conv_lhs => rw [rem.as_sum_range' d hrem_deg, map_sum, ← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Polynomial.aeval_monomial, Algebra.smul_def]
  have hcomm : Polynomial.aeval Ac ψ * Ac ^ k = Polynomial.aeval Ac rem := by
    rw [← haeval_rem, mul_comm, map_mul, map_pow, Polynomial.aeval_X]
  ext r
  rw [Matrix.vecMul_vecMul, ← Matrix.mul_assoc, hcomm, hrem_sum, Matrix.sum_mul, Matrix.vecMul_sum,
    Finset.sum_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Matrix.smul_mul, Matrix.vecMul_smul, Pi.smul_apply, smul_eq_mul]
  rfl

end HelpersAndDegreeOne

/-! ### 2. Spectral-Boundary Causal Oracle Ceiling -/

section OracleCeiling

/-- Controllability-free spectral-boundary causal oracle ceiling (`\eqref{eq:boundary-oracle}`):
for fixed `n ≥ 1`, `M ≥ 0`, and `b₀ > 0`, there exists `β > 0` depending only on `n, M, b₀`
such that every real pair `(A, B)` with `ρ(A) ≤ M` and `b_∂(A) ≥ b₀` satisfies
`Γ(A, B) ≤ √m · β · σ_min(𝒞_d)`. -/
theorem oracle_boundary_ceiling_controllabilityBlock (n : ℕ) [NeZero n] {M b₀ : ℝ}
    (hM : 0 ≤ M) (hb₀ : 0 < b₀) :
    ∃ β : ℝ, 0 < β ∧
      ∀ (m : ℕ) [NeZero m] (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ),
        A.realSpectralRadius ≤ M → b₀ ≤ boundaryMargin A →
        oracleTolerance A B ≤
          Real.sqrt m * β *
            Matrix.leastSingularValue (controllabilityBlock A B (minpoly ℝ A).natDegree) := by
  let θ : ℝ := spectralGap n M b₀
  have hθ_pos : 0 < θ := spectralGap_pos n hM hb₀
  obtain ⟨β₀, hβ₀_ge1, hβ₀_bd⟩ := exists_uniform_transfer_bound n hM hθ_pos
  have hβ₀_pos : 0 < β₀ := lt_of_lt_of_le zero_lt_one hβ₀_ge1
  let δ₂ : ℝ := min 1 (2 * θ)
  let Cstep : ℝ :=
    max 1 (δ₂⁻¹ ^ n * ((n : ℝ) * (1 + M) ^ (2 * n)) * (1 + (1 + M) ^ n) ^ (2 * n + 1))
  let Cψ : ℝ := Cstep ^ n * (1 + (1 + M) ^ n) ^ (n + 1) * (1 + M) ^ n
  let CR : ℝ := (n : ℝ) * (Cψ * (1 + (1 + M) ^ n) ^ (2 * n + 1))
  let β : ℝ := max 1 (β₀ * ((n + 2 : ℕ) : ℝ) * CR)
  have hβ_pos : 0 < β := lt_of_lt_of_le zero_lt_one (le_max_left 1 _)
  refine ⟨β, hβ_pos, fun m _ A B hρ hb ↦ ?_⟩
  let d := (minpoly ℝ A).natDegree
  have hInt : IsIntegral ℝ A :=
    ⟨A.charpoly, Matrix.charpoly_monic A, Matrix.aeval_self_charpoly A⟩
  have hd_pos : 1 ≤ d := minpoly.natDegree_pos hInt
  have hdn : d ≤ n := minpoly_natDegree_le_card A
  have hcert_bound : ∀ (T : ℕ) (_ : 1 ≤ T)
      (π : Matrix (Fin n) (Fin (T + 1)) ℝ → Matrix (Fin m) (Fin T) ℝ) (_ : IsCausalPolicy π)
      (eps : ℝ) (_ : IsCertifiedLevel 0 T π A B eps),
      eps ≤ Real.sqrt m * β * Matrix.leastSingularValue (controllabilityBlock A B d) := by
    intro T hT π hπ eps hcert
    have heps0 : 0 ≤ eps := (isCertifiedLevel_iff.mp hcert).1
    by_cases hd1 : d = 1
    · have h1 := certified_level_natDegree_eq_one_ceiling hT hπ hcert hd1
      have hβ1 : 1 ≤ β := le_max_left 1 _
      calc eps ≤ Real.sqrt m * Matrix.leastSingularValue (controllabilityBlock A B d) := h1
        _ = Real.sqrt m * 1 * Matrix.leastSingularValue (controllabilityBlock A B d) := by ring
        _ ≤ Real.sqrt m * β * Matrix.leastSingularValue (controllabilityBlock A B d) := by
            have hsv := Matrix.leastSingularValue_nonneg (controllabilityBlock A B d)
            nlinarith [Real.sqrt_nonneg m]
    · have hd2 : 2 ≤ d := by omega
      let Ac := A.map Complex.ofRealHom
      let Bc := B.map Complex.ofRealHom
      let p : Polynomial ℂ := (minpoly ℝ A).map (algebraMap ℝ ℂ)
      have hp_monic : p.Monic := (minpoly.monic hInt).map (algebraMap ℝ ℂ)
      have hp_deg : p.natDegree = d := (minpoly.monic hInt).natDegree_map (algebraMap ℝ ℂ)
      have hp_aeval : Polynomial.aeval Ac p = 0 := by
        rw [← map_aeval_ofReal_sb A (minpoly ℝ A), minpoly.aeval ℝ A]; ext i j; simp
      have hroots_M : ∀ μ ∈ p.roots, ‖μ‖ ≤ M := minpoly_complex_roots_le A hρ
      have hb_p : b₀ ≤ polyBoundaryMargin p := by rwa [boundaryMargin_def] at hb
      have hcard_p : p.roots.card = d := by rw [IsAlgClosed.card_roots_eq_natDegree, hp_deg]
      -- Three-group partition of roots of `p`
      let Rs : Multiset ℂ := p.roots.filter (fun μ ↦ ‖μ‖ < 1 - θ)
      let Ru : Multiset ℂ := p.roots.filter (fun μ ↦ 1 + θ < ‖μ‖)
      let Rc : Multiset ℂ := p.roots.filter (fun μ ↦ |‖μ‖ - 1| ≤ θ)
      have hpart : Rs + Ru + Rc = p.roots := by
        have h1 := Multiset.filter_add_not (fun μ : ℂ ↦ ‖μ‖ < 1 - θ) p.roots
        have h2 := Multiset.filter_add_not (fun μ : ℂ ↦ 1 + θ < ‖μ‖)
          (p.roots.filter (fun μ : ℂ ↦ ¬ ‖μ‖ < 1 - θ))
        have hRu_eq : (p.roots.filter (fun μ : ℂ ↦ ¬ ‖μ‖ < 1 - θ)).filter
            (fun μ : ℂ ↦ 1 + θ < ‖μ‖) = Ru := by
          rw [Multiset.filter_filter]
          refine Multiset.filter_congr fun μ _ ↦ ?_
          constructor
          · exact fun h ↦ h.1
          · intro h; exact ⟨h, by linarith⟩
        have hRc_eq : (p.roots.filter (fun μ : ℂ ↦ ¬ ‖μ‖ < 1 - θ)).filter
            (fun μ : ℂ ↦ ¬ 1 + θ < ‖μ‖) = Rc := by
          rw [Multiset.filter_filter]
          refine Multiset.filter_congr fun μ _ ↦ ?_
          rw [abs_le]; constructor <;> intro h <;> constructor <;> linarith
        rw [hRu_eq, hRc_eq] at h2
        rw [add_assoc, h2, h1]
      have hRc_nodup : Rc.Nodup := by
        rw [Multiset.nodup_iff_count_le_one]
        intro μ
        by_cases hμ : μ ∈ Rc
        · have hμ_p : μ ∈ p.roots := (Multiset.mem_filter.mp hμ).1
          have hnear : |‖μ‖ - 1| ≤ θ := (Multiset.mem_filter.mp hμ).2
          have hmult : p.rootMultiplicity μ = 1 :=
            rootMultiplicity_eq_one_of_near_circle hM hb₀ hp_monic (by omega) (by omega)
              hroots_M hb_p hμ_p hnear
          have hle : Multiset.count μ Rc ≤ Multiset.count μ p.roots :=
            Multiset.count_le_of_le μ (Multiset.filter_le _ _)
          rw [Polynomial.count_roots p, hmult] at hle
          exact hle
        · rw [Multiset.count_eq_zero.mpr hμ]; exact Nat.zero_le 1
      let lc : List ℂ := Rc.toList
      have hlc_coe : (lc : Multiset ℂ) = Rc := Multiset.coe_toList Rc
      have hlc_nodup : lc.Nodup := by
        rwa [← Multiset.coe_nodup, hlc_coe]
      let ι := Fin 2 ⊕ Fin lc.length
      let S : ι → Multiset ℂ := fun j ↦ match j with
        | Sum.inl 0 => Rs
        | Sum.inl 1 => Ru
        | Sum.inr i => {lc[i.1]}
      have hsum_S : ∑ j : ι, S j = p.roots := by
        rw [Fintype.sum_sum_type, Fin.sum_univ_two]
        change Rs + Ru + ∑ i : Fin lc.length, ({lc[i.1]} : Multiset ℂ) = p.roots
        rw [sum_fin_singleton_list lc, hlc_coe, hpart]
      have hsum_card : ∑ j : ι, (S j).card = d := by
        rw [← Multiset.card_sum, hsum_S, hcard_p]
      have hS_M : ∀ j : ι, ∀ μ ∈ S j, ‖μ‖ ≤ M := fun j μ hμ ↦ by
        have hmem : μ ∈ p.roots := by
          rw [← hsum_S]; exact Multiset.mem_sum.mpr ⟨j, Finset.mem_univ j, hμ⟩
        exact hroots_M μ hmem
      have hsep : ∀ j₁ j₂ : ι, j₁ ≠ j₂ → ∀ μ ∈ S j₁, ∀ ν ∈ S j₂, 2 * θ ≤ ‖μ - ν‖ := by
        have hnear_sep : ∀ (μ ν : ℂ), μ ∈ Rc → ν ∈ p.roots → μ ≠ ν → 2 * θ ≤ ‖μ - ν‖ :=
          fun μ ν hμ hν hne ↦ by
            have hμ_p : μ ∈ p.roots := (Multiset.mem_filter.mp hμ).1
            have hnear : |‖μ‖ - 1| ≤ θ := (Multiset.mem_filter.mp hμ).2
            have hν_er : ν ∈ p.roots.erase μ := (Multiset.mem_erase_of_ne hne.symm).mpr hν
            exact sep_near_circle_roots_of_polyBoundaryMargin hM hb₀ hp_monic (by omega) (by omega)
              hroots_M hb_p hμ_p hnear hν_er
        intro j₁ j₂ hne μ hμ ν hν
        have hμ_p : μ ∈ p.roots := by
          rw [← hsum_S]; exact Multiset.mem_sum.mpr ⟨j₁, Finset.mem_univ j₁, hμ⟩
        have hν_p : ν ∈ p.roots := by
          rw [← hsum_S]; exact Multiset.mem_sum.mpr ⟨j₂, Finset.mem_univ j₂, hν⟩
        rcases j₁ with a | i₁ <;> rcases j₂ with b | i₂
        · fin_cases a <;> fin_cases b
          · exact absurd rfl hne
          · have h1 : ‖μ‖ < 1 - θ := (Multiset.mem_filter.mp hμ).2
            have h2 : 1 + θ < ‖ν‖ := (Multiset.mem_filter.mp hν).2
            have htri : ‖ν‖ - ‖μ‖ ≤ ‖μ - ν‖ := by
              rw [norm_sub_rev]; exact norm_sub_norm_le ν μ
            linarith
          · have h1 : 1 + θ < ‖μ‖ := (Multiset.mem_filter.mp hμ).2
            have h2 : ‖ν‖ < 1 - θ := (Multiset.mem_filter.mp hν).2
            have htri : ‖μ‖ - ‖ν‖ ≤ ‖μ - ν‖ := norm_sub_norm_le μ ν
            linarith
          · exact absurd rfl hne
        · fin_cases a
          · have h1 : ‖μ‖ < 1 - θ := (Multiset.mem_filter.mp hμ).2
            have hν_eq : ν = lc[i₂.1] := Multiset.mem_singleton.mp hν
            have hν_c : ν ∈ Rc := by
              rw [hν_eq, ← hlc_coe, Multiset.mem_coe]; exact List.getElem_mem _
            have h2 : 1 - θ ≤ ‖ν‖ := by
              have := (abs_le.mp (Multiset.mem_filter.mp hν_c).2).1; linarith
            rw [norm_sub_rev]
            exact hnear_sep ν μ hν_c hμ_p (fun heq ↦ by rw [heq] at h2; linarith)
          · have h1 : 1 + θ < ‖μ‖ := (Multiset.mem_filter.mp hμ).2
            have hν_eq : ν = lc[i₂.1] := Multiset.mem_singleton.mp hν
            have hν_c : ν ∈ Rc := by
              rw [hν_eq, ← hlc_coe, Multiset.mem_coe]; exact List.getElem_mem _
            have h2 : ‖ν‖ ≤ 1 + θ := by
              have := (abs_le.mp (Multiset.mem_filter.mp hν_c).2).2; linarith
            rw [norm_sub_rev]
            exact hnear_sep ν μ hν_c hμ_p (fun heq ↦ by rw [heq] at h2; linarith)
        · fin_cases b
          · have hμ_eq : μ = lc[i₁.1] := Multiset.mem_singleton.mp hμ
            have hμ_c : μ ∈ Rc := by
              rw [hμ_eq, ← hlc_coe, Multiset.mem_coe]; exact List.getElem_mem _
            have h1 : 1 - θ ≤ ‖μ‖ := by
              have := (abs_le.mp (Multiset.mem_filter.mp hμ_c).2).1; linarith
            have h2 : ‖ν‖ < 1 - θ := (Multiset.mem_filter.mp hν).2
            exact hnear_sep μ ν hμ_c hν_p (fun heq ↦ by rw [heq] at h1; linarith)
          · have hμ_eq : μ = lc[i₁.1] := Multiset.mem_singleton.mp hμ
            have hμ_c : μ ∈ Rc := by
              rw [hμ_eq, ← hlc_coe, Multiset.mem_coe]; exact List.getElem_mem _
            have h1 : ‖μ‖ ≤ 1 + θ := by
              have := (abs_le.mp (Multiset.mem_filter.mp hμ_c).2).2; linarith
            have h2 : 1 + θ < ‖ν‖ := (Multiset.mem_filter.mp hν).2
            exact hnear_sep μ ν hμ_c hν_p (fun heq ↦ by rw [heq] at h1; linarith)
        · have hi_ne : i₁ ≠ i₂ := fun h ↦ hne (congrArg Sum.inr h)
          have hμ_eq : μ = lc[i₁.1] := Multiset.mem_singleton.mp hμ
          have hν_eq : ν = lc[i₂.1] := Multiset.mem_singleton.mp hν
          have hμ_c : μ ∈ Rc := by
            rw [hμ_eq, ← hlc_coe, Multiset.mem_coe]; exact List.getElem_mem _
          have hμν_ne : μ ≠ ν := by
            rw [hμ_eq, hν_eq]
            intro heq
            exact hi_ne (Fin.ext ((List.Nodup.getElem_inj_iff hlc_nodup).mp heq))
          exact hnear_sep μ ν hμ_c hν_p hμν_ne
      let P : ι → Polynomial ℂ := fun j ↦ ((S j).map (fun μ ↦ Polynomial.X - Polynomial.C μ)).prod
      have hprod_P : ∏ j : ι, P j = p := by
        rw [prod_finset_linear_eq_sum_sb Finset.univ S, hsum_S,
          ← (IsAlgClosed.splits p).eq_prod_roots_of_monic hp_monic]
      obtain ⟨ψ, hψ_sum, hψ_dvd, hRj_bd⟩ := exists_crt_idempotents_and_rem_bound n d hM hθ_pos
        S p hsum_card hd2 hdn hprod_P hS_M hsep
      -- Unit left singular vector `q` of `𝒞_d`
      obtain ⟨q, hq_norm, hq_sv⟩ :=
        Matrix.exists_unit_norm_transpose_mulVec_eq_leastSingularValue (controllabilityBlock A B d)
      let qc : Fin n → ℂ := fun i ↦ (q i : ℂ)
      have hqc_norm : l2VecNormC qc = 1 := by rw [l2VecNormC_ofReal, hq_norm]
      let Hq : Matrix (Fin d) (Fin m) ℂ :=
        Matrix.of fun (i : Fin d) (r : Fin m) ↦ (qc ᵥ* (Ac ^ i.1 * Bc)) r
      have hHq_frob : frobeniusNormC Hq =
          Matrix.leastSingularValue (controllabilityBlock A B d) :=
        frobeniusNormC_Hq_eq_leastSingularValue A B d hq_sv
      let qj : ι → (Fin n → ℂ) := fun j ↦ qc ᵥ* Polynomial.aeval Ac (ψ j)
      have hqj_sum : ∑ j : ι, qj j = qc := by
        dsimp only [qj]
        rw [← Matrix.vecMul_sum, ← map_sum, hψ_sum, map_one, Matrix.vecMul_one]
      have hqj_ann : ∀ j : ι, qj j ᵥ* Polynomial.aeval Ac (P j) = 0 := fun j ↦ by
        obtain ⟨r, hr⟩ := hψ_dvd j
        dsimp only [qj]
        rw [Matrix.vecMul_vecMul, ← map_mul, hr, map_mul, hp_aeval, zero_mul, Matrix.vecMul_zero]
      -- Groupwise bound for every `j : ι`
      let Rmat : (j : ι) → Matrix (Fin (P j).natDegree) (Fin d) ℂ := fun j ↦
        Matrix.of fun k i ↦ ((Polynomial.X ^ k.1 * ψ j) %ₘ p).coeff i.1
      have hgroup_bd : ∀ j : ι,
          eps * l2VecNormC (qj j) ≤ Real.sqrt m * β₀ * frobeniusNormC (Rmat j * Hq) := by
        intro j
        have hRH_frob :
            Real.sqrt (∑ k : Fin (P j).natDegree, l2VecNormC (qj j ᵥ* (Ac ^ k.1 * Bc)) ^ 2) =
              frobeniusNormC (Rmat j * Hq) := by
          rw [frobeniusNormC_def]; congr 1
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [l2VecNormC_sq]
          refine Finset.sum_congr rfl fun r _ ↦ ?_
          have hrow := congrFun
            (row_proj_eq_rem_mul_Hq (Bc := Bc) hp_monic hp_deg hd2 hp_aeval qc (ψ j) k.1) r
          dsimp only [qj, Rmat, Hq, Matrix.mul_apply, Matrix.of_apply] at hrow ⊢
          rw [hrow]
        have hP_monic : (P j).Monic := monic_prod_X_sub_C_multiset (S j)
        have hP_deg : (P j).natDegree = (S j).card := natDegree_prod_X_sub_C_multiset (S j)
        have hP_roots_mem : ∀ μ : ℂ, (P j).IsRoot μ → μ ∈ S j := fun μ hμ ↦ by
          have hroot_mem : μ ∈ (P j).roots := (Polynomial.mem_roots hP_monic.ne_zero).mpr hμ
          rwa [roots_prod_X_sub_C_multiset (S j)] at hroot_mem
        rcases j with a | i
        · fin_cases a
          · by_cases hRs0 : Rs = 0
            · have hP1 : P (Sum.inl 0) = 1 := by simp [P, S, hRs0]
              have hq0 : qj (Sum.inl 0) = 0 := by
                have hann := hqj_ann (Sum.inl 0)
                rwa [hP1, map_one, Matrix.vecMul_one] at hann
              change eps * l2VecNormC (qj (Sum.inl 0)) ≤ _
              rw [hq0, l2VecNormC_def]; simp only [WithLp.toLp_zero, norm_zero, mul_zero]
              exact mul_nonneg (by positivity) (frobeniusNormC_nonneg _)
            · have hdeg1 : 1 ≤ (P (Sum.inl 0)).natDegree := by
                rw [hP_deg]
                exact Nat.pos_of_ne_zero (Multiset.card_eq_zero.not.mpr hRs0)
              have hdegn : (P (Sum.inl 0)).natDegree ≤ n := by
                rw [hP_deg]
                exact (Finset.single_le_sum (f := fun l ↦ (S l).card) (fun _ _ ↦ Nat.zero_le _)
                  (Finset.mem_univ (Sum.inl 0 : ι))).trans (by omega)
              have hroots_lt1 : ∀ μ : ℂ, (P (Sum.inl 0)).IsRoot μ → ‖μ‖ < 1 := fun μ hμ ↦ by
                have hlt : ‖μ‖ < 1 - θ := (Multiset.mem_filter.mp (hP_roots_mem μ hμ)).2
                linarith
              have hroots_tr : ∀ μ : ℂ, (P (Sum.inl 0)).IsRoot μ → ‖μ‖ ≤ M ∧ θ < |‖μ‖ - 1| :=
                fun μ hμ ↦ by
                  have hmem := hP_roots_mem μ hμ
                  have hlt : ‖μ‖ < 1 - θ := (Multiset.mem_filter.mp hmem).2
                  exact ⟨hS_M (Sum.inl 0) μ hmem, by rw [abs_of_neg (by linarith)]; linarith⟩
              rw [← hRH_frob]
              exact stable_group_bound hT hπ hcert hP_monic hroots_lt1 hβ₀_pos
                (hβ₀_bd (P (Sum.inl 0)) hP_monic hdeg1 hdegn hroots_tr) (hqj_ann (Sum.inl 0))
          · by_cases hRu0 : Ru = 0
            · have hP1 : P (Sum.inl 1) = 1 := by simp [P, S, hRu0]
              have hq0 : qj (Sum.inl 1) = 0 := by
                have hann := hqj_ann (Sum.inl 1)
                rwa [hP1, map_one, Matrix.vecMul_one] at hann
              change eps * l2VecNormC (qj (Sum.inl 1)) ≤ _
              rw [hq0, l2VecNormC_def]; simp only [WithLp.toLp_zero, norm_zero, mul_zero]
              exact mul_nonneg (by positivity) (frobeniusNormC_nonneg _)
            · have hdeg1 : 1 ≤ (P (Sum.inl 1)).natDegree := by
                rw [hP_deg]
                exact Nat.pos_of_ne_zero (Multiset.card_eq_zero.not.mpr hRu0)
              have hdegn : (P (Sum.inl 1)).natDegree ≤ n := by
                rw [hP_deg]
                exact (Finset.single_le_sum (f := fun l ↦ (S l).card) (fun _ _ ↦ Nat.zero_le _)
                  (Finset.mem_univ (Sum.inl 1 : ι))).trans (by omega)
              have hroots_gt1 : ∀ μ : ℂ, (P (Sum.inl 1)).IsRoot μ → 1 < ‖μ‖ := fun μ hμ ↦ by
                have hgt : 1 + θ < ‖μ‖ := (Multiset.mem_filter.mp (hP_roots_mem μ hμ)).2
                linarith
              have hroots_tr : ∀ μ : ℂ, (P (Sum.inl 1)).IsRoot μ → ‖μ‖ ≤ M ∧ θ < |‖μ‖ - 1| :=
                fun μ hμ ↦ by
                  have hmem := hP_roots_mem μ hμ
                  have hgt : 1 + θ < ‖μ‖ := (Multiset.mem_filter.mp hmem).2
                  exact ⟨hS_M (Sum.inl 1) μ hmem, by rw [abs_of_pos (by linarith)]; linarith⟩
              rw [← hRH_frob]
              exact unstable_group_bound hπ hcert hroots_gt1 hβ₀_pos
                (hβ₀_bd (P (Sum.inl 1)) hP_monic hdeg1 hdegn hroots_tr) (hqj_ann (Sum.inl 1))
        · have hP_lin : P (Sum.inr i) = Polynomial.X - Polynomial.C lc[i.1] := by simp [P, S]
          have heig : qj (Sum.inr i) ᵥ* Ac = lc[i.1] • qj (Sum.inr i) := by
            have hann := hqj_ann (Sum.inr i)
            rw [hP_lin, map_sub, Polynomial.aeval_X, Polynomial.aeval_C,
              Algebra.algebraMap_eq_smul_one, Matrix.vecMul_sub, Matrix.vecMul_smul,
              Matrix.vecMul_one] at hann
            exact sub_eq_zero.mp hann
          have hmod := modal_bound_of_isCertifiedLevel hT hπ hcert heig
          have hdiv_le : Real.sqrt m * l2VecNormC (fun r : Fin m ↦ (qj (Sum.inr i) ᵥ* Bc) r) /
              max 1 ‖lc[i.1]‖ ≤ Real.sqrt m * l2VecNormC (qj (Sum.inr i) ᵥ* Bc) :=
            div_le_self (mul_nonneg (Real.sqrt_nonneg m) (l2VecNormC_nonneg _)) (le_max_left 1 _)
          have hdeg_one : (P (Sum.inr i)).natDegree = 1 := by rw [hP_deg]; simp [S]
          have hnorm_eq : l2VecNormC (qj (Sum.inr i) ᵥ* Bc) =
              Real.sqrt (∑ k : Fin (P (Sum.inr i)).natDegree,
                l2VecNormC (qj (Sum.inr i) ᵥ* (Ac ^ k.1 * Bc)) ^ 2) := by
            have hsum_eq :
                (∑ k : Fin (P (Sum.inr i)).natDegree,
                  l2VecNormC (qj (Sum.inr i) ᵥ* (Ac ^ k.1 * Bc)) ^ 2) =
                l2VecNormC (qj (Sum.inr i) ᵥ* Bc) ^ 2 := by
              rw [Fin.sum_univ_eq_sum_range
                (fun k ↦ l2VecNormC (qj (Sum.inr i) ᵥ* (Ac ^ k * Bc)) ^ 2),
                hdeg_one, Finset.sum_range_one, pow_zero, Matrix.one_mul]
            rw [hsum_eq, Real.sqrt_sq (l2VecNormC_nonneg _)]
          rw [← hRH_frob, ← hnorm_eq]
          calc eps * l2VecNormC (qj (Sum.inr i))
              ≤ Real.sqrt m * l2VecNormC (qj (Sum.inr i) ᵥ* Bc) := hmod.trans hdiv_le
            _ = Real.sqrt m * 1 * l2VecNormC (qj (Sum.inr i) ᵥ* Bc) := by ring
            _ ≤ Real.sqrt m * β₀ * l2VecNormC (qj (Sum.inr i) ᵥ* Bc) := by
                have h0 : 0 ≤ Real.sqrt m * l2VecNormC (qj (Sum.inr i) ᵥ* Bc) :=
                  mul_nonneg (Real.sqrt_nonneg m) (l2VecNormC_nonneg _)
                nlinarith [hβ₀_ge1, h0]
      -- Recombine along `q`
      have hcard_ι : (Fintype.card ι : ℝ) ≤ ((n + 2 : ℕ) : ℝ) := by
        have hlc_le : lc.length ≤ n := by
          have : lc.length = Rc.card := by rw [← Multiset.coe_card, hlc_coe]
          have hle : Rc.card ≤ p.roots.card := Multiset.card_le_card (Multiset.filter_le _ _)
          omega
        have hc : Fintype.card ι = 2 + lc.length := by simp [ι]
        exact_mod_cast (show Fintype.card ι ≤ n + 2 by omega)
      have hsum_R : ∑ j : ι, frobeniusNormC (Rmat j) ≤ ((n + 2 : ℕ) : ℝ) * CR := by
        calc ∑ j : ι, frobeniusNormC (Rmat j)
            ≤ ∑ _j : ι, CR := Finset.sum_le_sum fun j _ ↦ hRj_bd j
          _ = (Fintype.card ι : ℝ) * CR := by simp
          _ ≤ ((n + 2 : ℕ) : ℝ) * CR := mul_le_mul_of_nonneg_right hcard_ι (by positivity)
      have hRH_le : ∀ j : ι,
          frobeniusNormC (Rmat j * Hq) ≤ frobeniusNormC (Rmat j) * frobeniusNormC Hq := fun j ↦
        (frobeniusNormC_mul_le (Rmat j) Hq).trans
          (mul_le_mul_of_nonneg_right (l2OpNorm_le_frobeniusNormC (Rmat j))
            (frobeniusNormC_nonneg Hq))
      calc eps = eps * l2VecNormC qc := by rw [hqc_norm, mul_one]
        _ = eps * l2VecNormC (∑ j : ι, qj j) := by rw [hqj_sum]
        _ ≤ eps * ∑ j : ι, l2VecNormC (qj j) :=
            mul_le_mul_of_nonneg_left (l2VecNormC_sum_le Finset.univ qj) heps0
        _ = ∑ j : ι, eps * l2VecNormC (qj j) := Finset.mul_sum _ _ _
        _ ≤ ∑ j : ι, Real.sqrt m * β₀ * frobeniusNormC (Rmat j * Hq) :=
            Finset.sum_le_sum fun j _ ↦ hgroup_bd j
        _ ≤ ∑ j : ι, Real.sqrt m * β₀ * (frobeniusNormC (Rmat j) * frobeniusNormC Hq) :=
            Finset.sum_le_sum fun j _ ↦
              mul_le_mul_of_nonneg_left (hRH_le j) (by positivity)
        _ = Real.sqrt m * β₀ * (∑ j : ι, frobeniusNormC (Rmat j)) * frobeniusNormC Hq := by
            rw [← Finset.mul_sum, ← Finset.sum_mul]; ring
        _ ≤ Real.sqrt m * β₀ * (((n + 2 : ℕ) : ℝ) * CR) * frobeniusNormC Hq := by
            refine mul_le_mul_of_nonneg_right ?_ (frobeniusNormC_nonneg Hq)
            exact mul_le_mul_of_nonneg_left hsum_R (by positivity)
        _ = Real.sqrt m * (β₀ * ((n + 2 : ℕ) : ℝ) * CR) *
              Matrix.leastSingularValue (controllabilityBlock A B d) := by
            rw [hHq_frob]; ring
        _ ≤ Real.sqrt m * β * Matrix.leastSingularValue (controllabilityBlock A B d) := by
            refine mul_le_mul_of_nonneg_right ?_ (Matrix.leastSingularValue_nonneg _)
            exact mul_le_mul_of_nonneg_left (le_max_right 1 _) (Real.sqrt_nonneg m)
  -- Take supremum over certified levels, durations, and causal policies
  let π₀ := predeterminedPolicy (n := n) (0 : Matrix (Fin m) (Fin 1) ℝ)
  have hπ₀ : IsCausalPolicy π₀ := isCausalPolicy_predeterminedPolicy fun t ↦ by
    have hc0 : colVec (0 : Matrix (Fin m) (Fin 1) ℝ) t = 0 := by ext; simp [colVec_apply]
    rw [hc0, norm_zero]; exact zero_le_one
  rw [oracleTolerance_def]
  refine csSup_le ⟨tolerance 0 1 π₀ A B, ⟨1, le_rfl, π₀, hπ₀, rfl⟩⟩ ?_
  rintro val ⟨T, hT, π, hπ, rfl⟩
  rw [tolerance_def]
  refine csSup_le ⟨0, fun eps h0 hlt ↦ False.elim (not_lt.mpr h0 hlt)⟩ fun e he ↦ ?_
  by_contra hgt
  push Not at hgt
  let C := Real.sqrt m * β * Matrix.leastSingularValue (controllabilityBlock A B d)
  have hC0 : 0 ≤ C := mul_nonneg (mul_nonneg (Real.sqrt_nonneg m) hβ_pos.le)
    (Matrix.leastSingularValue_nonneg _)
  let eps := (C + e) / 2
  have heps0 : 0 ≤ eps := by dsimp only [eps]; linarith
  have heps_lt : eps < e := by dsimp only [eps]; linarith
  have hC_lt : C < eps := by dsimp only [eps]; linarith
  exact (not_le_of_gt hC_lt) (hcert_bound T hT π hπ eps (he eps heps0 heps_lt))

/-- Spectral-boundary causal oracle comparison (`\label{thm:boundary}`,
`\eqref{eq:boundary-oracle}`): for fixed `n ≥ 1`, `M ≥ 0`, and `b₀ > 0`, there exists `β > 0`
depending only on `n, M, b₀` (independent of the input dimension `m`) such that every controllable
real pair `(A, B)` with `ρ(A) ≤ M` and `b_∂(A) ≥ b₀` satisfies `Γ(A, B) ≤ √m · β · σ_min(𝒞)`. -/
theorem oracle_boundary_ceiling (n : ℕ) [NeZero n] {M b₀ : ℝ} (hM : 0 ≤ M) (hb₀ : 0 < b₀) :
    ∃ β : ℝ, 0 < β ∧
      ∀ (m : ℕ) [NeZero m] (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ),
        A.IsControllable B → A.realSpectralRadius ≤ M → b₀ ≤ boundaryMargin A →
        oracleTolerance A B ≤
          Real.sqrt m * β * Matrix.leastSingularValue (Matrix.controllabilityMatrix A B) := by
  obtain ⟨β, hβ_pos, hbd⟩ := oracle_boundary_ceiling_controllabilityBlock n hM hb₀
  refine ⟨β, hβ_pos, fun m _ A B _ hρ hb ↦ ?_⟩
  have hsv : Matrix.leastSingularValue (controllabilityBlock A B (minpoly ℝ A).natDegree) ≤
      Matrix.leastSingularValue (Matrix.controllabilityMatrix A B) := by
    rw [leastSingularValue_controllabilityMatrix_eq]
    exact leastSingularValue_controllabilityBlock_mono A B (minpoly_natDegree_le_card A)
  exact (hbd m A B hρ hb).trans (mul_le_mul_of_nonneg_left hsv (by positivity))

end OracleCeiling

/-! ### 3. Shortest Universal Sequences versus the Causal Oracle -/

section TheoremCompetitive

/-- Shortest universal sequences versus the causal oracle (`\label{thm:competitive}`,
`\eqref{eq:boundary-competitive}`): for fixed `n, m ≥ 1` and `M ≥ 0`:
1. **(Uniform short-experiment guarantee)** There exists `α > 0` (depending only on `n, m, M`) such
   that for all `κ ≥ 0` and every controllable real pair `(A, B)` with `ρ(A) ≤ M`,
   `E_exact ≥ α · σ_min(𝒞)` and `E_meas^κ ≥ α · σ_min(𝒞) / max 1 κ`, and both lower bounds are
   guaranteed by the data-based certificate procedures `dataNormalizedExactCert` and
   `dataNormalizedMeasuredCert` of Section 4-A.
2. **(Oracle comparison & competitive ratio)** For every `b₀ > 0`, there exists `β > 0` (depending
   only on `n, M, b₀`, independent of `m`) such that every controllable real pair `(A, B)` with
   `ρ(A) ≤ M` and `b_∂(A) ≥ b₀` satisfies the full comparison chain
   `α · σ_min(𝒞) / max 1 κ ≤ E_meas^κ ≤ Γ(A, B) ≤ √m · β · σ_min(𝒞)` and
   `α · σ_min(𝒞) ≤ E_exact ≤ Γ(A, B) ≤ √m · β · σ_min(𝒞)`, hence retaining at least the fraction
   `α / (max 1 κ · √m · β)` of `Γ(A, B)` (and `α / (√m · β)` for exact states). -/
theorem theorem_competitive (n m : ℕ) [NeZero n] [NeZero m] {M : ℝ} (hM : 0 ≤ M) :
    (∃ α : ℝ, 0 < α ∧
      (∀ {κ : ℝ}, 0 ≤ κ →
        ∀ (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ),
          A.IsControllable B → A.realSpectralRadius ≤ M →
            α * Matrix.leastSingularValue (Matrix.controllabilityMatrix A B) ≤
              exactPulseTolerance A B ∧
            α * Matrix.leastSingularValue (Matrix.controllabilityMatrix A B) / max 1 κ ≤
              measPulseTolerance κ A B ∧
            (∀ {eps : ℝ} {W : Matrix (Fin n) (Fin (m * n + 1)) ℝ}
                {V : Matrix (Fin n) (Fin (m * n + 1 + 1)) ℝ}
                {x xTilde : Matrix (Fin n) (Fin (m * n + 1 + 1)) ℝ}
                {U : Matrix (Fin m) (Fin (m * n + 1)) ℝ},
              0 ≤ eps →
              eps ≤
                α * Matrix.leastSingularValue (Matrix.controllabilityMatrix A B) →
              IsPhysicalRun (predeterminedPolicy (exactPulseInput n m)) A B W V x xTilde U →
              ‖W‖ ≤ eps * Real.sqrt (m * n + 1 : ℝ) →
              ‖V‖ ≤ 0 * eps * Real.sqrt (m * n + 1 : ℝ) →
              ∃ K P,
                dataNormalizedExactCert xTilde (exactPulseInput n m)
                  (eps * Real.sqrt (m * n + 1 : ℝ)) = some (K, P) ∧
                IsCertificate
                  (compatibilitySet (eps * Real.sqrt (m * n + 1 : ℝ)) 0 xTilde
                    (exactPulseInput n m)) K P) ∧
            (∀ {eps : ℝ} {W : Matrix (Fin n) (Fin (m * (n + 1))) ℝ}
                {V : Matrix (Fin n) (Fin (m * (n + 1) + 1)) ℝ}
                {x xTilde : Matrix (Fin n) (Fin (m * (n + 1) + 1)) ℝ}
                {U : Matrix (Fin m) (Fin (m * (n + 1))) ℝ},
              0 ≤ eps →
              eps * max 1 κ ≤
                α * Matrix.leastSingularValue (Matrix.controllabilityMatrix A B) →
              IsPhysicalRun (predeterminedPolicy (measPulseInput n m)) A B W V x xTilde U →
              ‖W‖ ≤ eps * Real.sqrt (m * (n + 1) : ℝ) →
              ‖V‖ ≤ κ * eps * Real.sqrt (m * (n + 1) : ℝ) →
              ∃ K P,
                dataNormalizedMeasuredCert xTilde (measPulseInput n m)
                  (eps * Real.sqrt (m * (n + 1) : ℝ))
                  (κ * eps * Real.sqrt (m * (n + 1) : ℝ)) = some (K, P) ∧
                IsCertificate
                  (compatibilitySet (eps * Real.sqrt (m * (n + 1) : ℝ))
                    (κ * eps * Real.sqrt (m * (n + 1) : ℝ)) xTilde
                    (measPulseInput n m)) K P)) ∧
      (∀ {b₀ : ℝ}, 0 < b₀ →
        ∃ β : ℝ, 0 < β ∧
          (∀ (m' : ℕ) [NeZero m'] (A : Matrix (Fin n) (Fin n) ℝ)
              (B : Matrix (Fin n) (Fin m') ℝ),
            A.IsControllable B → A.realSpectralRadius ≤ M → b₀ ≤ boundaryMargin A →
            oracleTolerance A B ≤
              Real.sqrt m' * β * Matrix.leastSingularValue (Matrix.controllabilityMatrix A B)) ∧
          (∀ {κ : ℝ}, 0 ≤ κ →
            ∀ (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ),
              A.IsControllable B → A.realSpectralRadius ≤ M → b₀ ≤ boundaryMargin A →
                α * Matrix.leastSingularValue (Matrix.controllabilityMatrix A B) / max 1 κ ≤
                  measPulseTolerance κ A B ∧
                measPulseTolerance κ A B ≤ oracleTolerance A B ∧
                exactPulseTolerance A B ≤ oracleTolerance A B ∧
                oracleTolerance A B ≤
                  Real.sqrt m * β * Matrix.leastSingularValue (Matrix.controllabilityMatrix A B) ∧
                α / (max 1 κ * Real.sqrt m * β) * oracleTolerance A B ≤
                  measPulseTolerance κ A B ∧
                α / (Real.sqrt m * β) * oracleTolerance A B ≤
                  exactPulseTolerance A B))) := by
  obtain ⟨α, hα_pos, hfloor⟩ := short_experiment_floor n m hM
  refine ⟨α, hα_pos, fun {κ} hκ A B hctrl hρ ↦ hfloor hκ A B hctrl hρ, fun {b₀} hb₀ ↦ ?_⟩
  · obtain ⟨β, hβ_pos, hceil⟩ := oracle_boundary_ceiling n hM hb₀
    refine ⟨β, hβ_pos, hceil, fun {κ} hκ A B hctrl hρ hb ↦ ?_⟩
    have hfl := hfloor hκ A B hctrl hρ
    have hcl := hceil m A B hctrl hρ hb
    have hT_exact : 1 ≤ m * n + 1 := Nat.succ_le_succ (Nat.zero_le _)
    have hT_meas : 1 ≤ m * (n + 1) :=
      Nat.mul_pos (NeZero.pos m) (Nat.succ_pos n)
    have hmeas_le_Γ : measPulseTolerance κ A B ≤ oracleTolerance A B := by
      rw [measPulseTolerance_def]
      exact tolerance_le_oracleTolerance hκ hT_meas
        (isCausalPolicy_predeterminedPolicy (measPulseInput_colVec_norm_le_one n m)) A B
    have hexact_le_Γ : exactPulseTolerance A B ≤ oracleTolerance A B := by
      rw [exactPulseTolerance_def]
      exact tolerance_le_oracleTolerance le_rfl hT_exact
        (isCausalPolicy_predeterminedPolicy (exactPulseInput_colVec_norm_le_one n m)) A B
    have hm_pos : (0 : ℝ) < Real.sqrt m := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (NeZero.pos m))
    have hmax_pos : (0 : ℝ) < max 1 κ := lt_of_lt_of_le zero_lt_one (le_max_left 1 κ)
    have hfrac_meas : α / (max 1 κ * Real.sqrt m * β) * oracleTolerance A B ≤
        measPulseTolerance κ A B := by
      calc α / (max 1 κ * Real.sqrt m * β) * oracleTolerance A B
          ≤ α / (max 1 κ * Real.sqrt m * β) *
              (Real.sqrt m * β * Matrix.leastSingularValue (Matrix.controllabilityMatrix A B)) :=
            mul_le_mul_of_nonneg_left hcl (by positivity)
        _ = α * Matrix.leastSingularValue (Matrix.controllabilityMatrix A B) / max 1 κ := by
            field_simp [hmax_pos.ne', hm_pos.ne', hβ_pos.ne']
        _ ≤ measPulseTolerance κ A B := hfl.2.1
    have hfrac_exact : α / (Real.sqrt m * β) * oracleTolerance A B ≤ exactPulseTolerance A B := by
      calc α / (Real.sqrt m * β) * oracleTolerance A B
          ≤ α / (Real.sqrt m * β) *
              (Real.sqrt m * β * Matrix.leastSingularValue (Matrix.controllabilityMatrix A B)) :=
            mul_le_mul_of_nonneg_left hcl (by positivity)
        _ = α * Matrix.leastSingularValue (Matrix.controllabilityMatrix A B) := by
            field_simp [hm_pos.ne', hβ_pos.ne']
        _ ≤ exactPulseTolerance A B := hfl.1
    exact ⟨hfl.2.1, hmeas_le_Γ, hexact_le_Γ, hcl, hfrac_meas, hfrac_exact⟩

end TheoremCompetitive

end Papers.arxiv_2610_02187
