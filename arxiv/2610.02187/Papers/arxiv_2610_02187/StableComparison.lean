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
public import Papers.arxiv_2610_02187.Model
public import Papers.arxiv_2610_02187.Tolerance
public import Papers.arxiv_2610_02187.TransferAndParseval
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Basic.Real.Basic

import Papers.arxiv_2610_02187.InformationCriteria
import Papers.arxiv_2610_02187.RecordDuality
import Mathlib.Algebra.Polynomial.Splits
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import Mathlib.LinearAlgebra.Matrix.Charpoly.Minpoly

/-!
# Stable-Disk Causal Oracle Comparison and Stability-Gap Ceiling

This module proves the sharper stable-disk causal oracle upper bound (`\eqref{eq:stable-sharper}`)
and Corollary 1 (`\label{thm:stable}`, `\eqref{eq:stable-ceiling}`) from Section 4-C and
Appendix F of Peregudin and Dinh (`arXiv:2610.02187v1`). All proofs use only standard
Lean axioms.

## Main declarations

- `oracleTolerance_le_stable_sharper`: sharper stable-disk bound
  `\Gamma(A, B) \le \sqrt{m} R_d(r) (1 - r)^{-(d - 1)} \sigma_{\min}(\mathcal{C}_d)` from
  `\eqref{eq:stable-sharper}`.
- `stable_sharper_le_ceiling`: central-binomial comparison bounding the sharper stable-disk
  constant by `\sqrt{m \binom{2d - 2}{d - 1}} (1 - r)^{-(d - 1)} \sigma_{\min}(\mathcal{C}_d)`.
- `oracleTolerance_le_stable_ceiling`: controllability-free stable-disk oracle ceiling.
- `corollary_stable`: Corollary 1 (`\label{thm:stable}`, `\eqref{eq:stable-ceiling}`) for
  controllable pairs `(A, B)` with `\rho(A) \le r < 1`.
- `oracleTolerance_le_stable_ceiling_controllabilityMatrix`: full-controllability-matrix form
  with `\sigma_{\min}(\mathcal{C})` in place of `\sigma_{\min}(\mathcal{C}_d)`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2610.02187v1`):
- Section 4-C (`\label{thm:stable}`, `\eqref{eq:stable-ceiling}`).
- Appendix F (`\label{app:stable}`, `\eqref{eq:stable-coefficient}`, `\eqref{eq:stable-sharper}`).

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2610_02187

open Matrix
open scoped BigOperators Matrix.Norms.L2Operator

section Helpers

private lemma map_pow_ofReal {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    ∀ k : ℕ, (A ^ k).map Complex.ofRealHom = (A.map Complex.ofRealHom) ^ k
  | 0 => by
    ext i j
    simp only [pow_zero, Matrix.map_apply, Matrix.one_apply, Complex.ofRealHom_eq_coe]
    split_ifs <;> simp
  | k + 1 => by
    rw [pow_succ, pow_succ, ← map_pow_ofReal A k]
    ext i j
    simp only [Matrix.map_apply, Matrix.mul_apply, Complex.ofRealHom_eq_coe, Complex.ofReal_sum,
      Complex.ofReal_mul]

private lemma map_aeval_ofReal {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (q : Polynomial ℝ) :
    (Polynomial.aeval A q).map Complex.ofRealHom =
      Polynomial.aeval (A.map Complex.ofRealHom) (q.map (algebraMap ℝ ℂ)) := by
  rw [Polynomial.aeval_eq_sum_range, Polynomial.aeval_eq_sum_range,
    Polynomial.natDegree_map_eq_of_injective (algebraMap ℝ ℂ).injective]
  ext i j
  simp only [Matrix.map_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
    Polynomial.coeff_map, Complex.ofRealHom_eq_coe, Complex.ofReal_sum, Complex.ofReal_mul]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [← map_pow_ofReal A k]
  simp [Complex.ofRealHom_eq_coe]

private lemma list_prod_map_eq_prod_range {α M : Type*} [CommMonoid M] (f : α → M) (d : α) :
    ∀ (l : List α), (l.map f).prod = ∏ j ∈ Finset.range l.length, f (l.getD j d)
  | [] => by simp
  | a :: l => by
    rw [List.map_cons, List.prod_cons, List.length_cons, Finset.prod_range_succ',
      list_prod_map_eq_prod_range f d l]
    simp [mul_comm]

private lemma list_prod_map_eq_fin_prod {α M : Type*} [CommMonoid M] (f : α → M) (d : α)
    (l : List α) : (l.map f).prod = ∏ j : Fin l.length, f l[j.1] := by
  rw [list_prod_map_eq_prod_range f d l, ← Fin.prod_univ_eq_prod_range]
  exact Finset.prod_congr rfl fun j _ ↦ by simp

private lemma exists_minpoly_complex_roots_le {n : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) {r : ℝ} (hρ : A.realSpectralRadius ≤ r) :
    ∃ lam : Fin (minpoly ℝ A).natDegree → ℂ,
      (minpoly ℝ A).map (algebraMap ℝ ℂ) =
        ∏ j : Fin (minpoly ℝ A).natDegree, (Polynomial.X - Polynomial.C (lam j)) ∧
      ∀ j : Fin (minpoly ℝ A).natDegree, ‖lam j‖ ≤ r := by
  have hInt : IsIntegral ℝ A :=
    ⟨A.charpoly, Matrix.charpoly_monic A, Matrix.aeval_self_charpoly A⟩
  have hpR_monic : (minpoly ℝ A).Monic := minpoly.monic hInt
  let pC : Polynomial ℂ := (minpoly ℝ A).map (algebraMap ℝ ℂ)
  have hpC_monic : pC.Monic := hpR_monic.map (algebraMap ℝ ℂ)
  have hpC_deg : pC.natDegree = (minpoly ℝ A).natDegree :=
    hpR_monic.natDegree_map (algebraMap ℝ ℂ)
  have hpC_splits : pC.Splits := IsAlgClosed.splits pC
  have hcard : pC.roots.card = (minpoly ℝ A).natDegree := by
    rw [← hpC_splits.natDegree_eq_card_roots, hpC_deg]
  let l : List ℂ := pC.roots.toList
  have hl : (l : Multiset ℂ) = pC.roots := Multiset.coe_toList pC.roots
  have hl_len : l.length = (minpoly ℝ A).natDegree := by
    rw [← Multiset.coe_card, hl, hcard]
  let lam : Fin (minpoly ℝ A).natDegree → ℂ := fun j ↦ l[j.1]'(by omega)
  have hpC_prod : pC =
      ∏ j : Fin (minpoly ℝ A).natDegree, (Polynomial.X - Polynomial.C (lam j)) := by
    calc pC = (pC.roots.map fun a ↦ Polynomial.X - Polynomial.C a).prod :=
          hpC_splits.eq_prod_roots_of_monic hpC_monic
      _ = (((l : Multiset ℂ)).map fun a ↦ Polynomial.X - Polynomial.C a).prod := by rw [← hl]
      _ = (l.map fun a ↦ Polynomial.X - Polynomial.C a).prod := by
          rw [Multiset.map_coe, Multiset.prod_coe]
      _ = ∏ j : Fin l.length, (Polynomial.X - Polynomial.C l[j.1]) :=
          list_prod_map_eq_fin_prod (fun a ↦ Polynomial.X - Polynomial.C a) 0 l
      _ = ∏ j : Fin (minpoly ℝ A).natDegree, (Polynomial.X - Polynomial.C (lam j)) := by
          refine Fintype.prod_equiv (finCongr hl_len) _ _ fun j ↦ ?_
          simp [lam]
  have hdvd_char : pC ∣ (A.map Complex.ofRealHom).charpoly := by
    have hdvdR : minpoly ℝ A ∣ A.charpoly := minpoly.dvd ℝ A (Matrix.aeval_self_charpoly A)
    have hdvdC : pC ∣ A.charpoly.map (algebraMap ℝ ℂ) :=
      Polynomial.map_dvd (algebraMap ℝ ℂ) hdvdR
    have hcmap : (A.map Complex.ofRealHom).charpoly = A.charpoly.map (algebraMap ℝ ℂ) :=
      Matrix.charpoly_map A (algebraMap ℝ ℂ)
    rwa [hcmap]
  refine ⟨lam, hpC_prod, fun j ↦ ?_⟩
  have hmem_roots : lam j ∈ pC.roots := by
    rw [← hl, Multiset.mem_coe]
    exact List.getElem_mem _
  have hroot_pC : pC.IsRoot (lam j) := (Polynomial.mem_roots hpC_monic.ne_zero).mp hmem_roots
  have hroot_char : (A.map Complex.ofRealHom).charpoly.IsRoot (lam j) := by
    rcases hdvd_char with ⟨q, hq⟩
    rw [Polynomial.IsRoot.def, hq, Polynomial.eval_mul, hroot_pC.eq_zero, zero_mul]
  have hspec : lam j ∈ spectrum ℂ (A.map Complex.ofRealHom) :=
    Matrix.mem_spectrum_of_isRoot_charpoly hroot_char
  exact (Matrix.norm_le_realSpectralRadius_of_mem_spectrum hspec).trans hρ

private lemma frobeniusNormC_map_ofReal_le_sqrt_mul {m T : ℕ}
    (U : Matrix (Fin m) (Fin T) ℝ) (hU : ∀ t : Fin T, ‖colVec U t‖ ≤ 1) :
    frobeniusNormC (U.map Complex.ofRealHom) ≤ Real.sqrt m * Real.sqrt T := by
  rw [frobeniusNormC_map_ofReal, ← Real.sqrt_mul (Nat.cast_nonneg m), frobeniusNorm_def]
  refine Real.sqrt_le_sqrt ?_
  calc ∑ i : Fin m, ∑ t : Fin T, U i t ^ 2
      ≤ ∑ _i : Fin m, ∑ _t : Fin T, (1 : ℝ) := by
        refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun t _ ↦ ?_
        have hi : |U i t| ≤ 1 := by
          simpa only [colVec_apply, Real.norm_eq_abs] using
            (norm_le_pi_norm (colVec U t) i).trans (hU t)
        nlinarith [sq_abs (U i t), abs_nonneg (U i t)]
    _ = (m * T : ℝ) := by simp

private lemma complex_rowNorm_sq_sum_eq_leastSingularValue {n m : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    {p : Polynomial ℂ} (hp_deg : p.natDegree = (minpoly ℝ A).natDegree)
    {q : Fin n → ℝ}
    (hq_sv : ‖WithLp.toLp 2 ((controllabilityBlock A B (minpoly ℝ A).natDegree)ᵀ *ᵥ q)‖ =
      Matrix.leastSingularValue (controllabilityBlock A B (minpoly ℝ A).natDegree)) :
    Real.sqrt (∑ k : Fin p.natDegree,
        l2VecNormC ((fun i ↦ (q i : ℂ)) ᵥ*
          (A.map Complex.ofRealHom ^ k.1 * B.map Complex.ofRealHom)) ^ 2) =
      Matrix.leastSingularValue (controllabilityBlock A B (minpoly ℝ A).natDegree) := by
  let d := (minpoly ℝ A).natDegree
  let vc : Fin n → ℂ := fun i ↦ (q i : ℂ)
  have hsum :
      (∑ k : Fin p.natDegree,
          l2VecNormC (vc ᵥ* (A.map Complex.ofRealHom ^ k.1 * B.map Complex.ofRealHom)) ^ 2) =
        ‖WithLp.toLp 2 ((controllabilityBlock A B d)ᵀ *ᵥ q)‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
    refine Fintype.sum_equiv (finCongr hp_deg) _ _ fun k ↦ ?_
    rw [l2VecNormC_sq]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hentry :
        (vc ᵥ* (A.map Complex.ofRealHom ^ k.1 * B.map Complex.ofRealHom)) j =
          ((((controllabilityBlock A B d)ᵀ *ᵥ q) (finCongr hp_deg k, j) : ℝ) : ℂ) := by
      rw [← map_pow_ofReal A k.1]
      simp only [vc, Matrix.vecMul, dotProduct, Matrix.mul_apply, Matrix.map_apply,
        Complex.ofRealHom_eq_coe, Matrix.mulVec, Matrix.transpose_apply,
        controllabilityBlock_apply, finCongr_apply, Complex.ofReal_sum, Complex.ofReal_mul]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [mul_comm]
      rfl
    rw [hentry, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  rw [hsum, Real.sqrt_sq (norm_nonneg _), hq_sv]

private lemma causal_policy_certified_le_stable_sharper {n m T : ℕ} [NeZero n]
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    {r : ℝ} (hρ : A.realSpectralRadius ≤ r) (hr1 : r < 1)
    (hT : 1 ≤ T) {π : Matrix (Fin n) (Fin (T + 1)) ℝ → Matrix (Fin m) (Fin T) ℝ}
    (hπ : IsCausalPolicy π) {eps : ℝ} (heps : IsCertifiedLevel 0 T π A B eps) :
    eps ≤ Real.sqrt m * stableGapNorm (minpoly ℝ A).natDegree r /
        (1 - r) ^ ((minpoly ℝ A).natDegree - 1) *
        Matrix.leastSingularValue (controllabilityBlock A B (minpoly ℝ A).natDegree) := by
  have hInt : IsIntegral ℝ A :=
    ⟨A.charpoly, Matrix.charpoly_monic A, Matrix.aeval_self_charpoly A⟩
  let d := (minpoly ℝ A).natDegree
  have hpR_monic : (minpoly ℝ A).Monic := minpoly.monic hInt
  have hd_pos : 0 < d := minpoly.natDegree_pos hInt
  have hd : 1 ≤ d := hd_pos
  let pC : Polynomial ℂ := (minpoly ℝ A).map (algebraMap ℝ ℂ)
  have hpC_monic : pC.Monic := hpR_monic.map (algebraMap ℝ ℂ)
  have hpC_deg : pC.natDegree = d := hpR_monic.natDegree_map (algebraMap ℝ ℂ)
  have hpC_aeval : Polynomial.aeval (A.map Complex.ofRealHom) pC = 0 := by
    rw [← map_aeval_ofReal A (minpoly ℝ A), minpoly.aeval ℝ A]
    ext i j; simp
  obtain ⟨lam, hpC_prod, hlam⟩ := exists_minpoly_complex_roots_le A hρ
  have hr0 : 0 ≤ r := (norm_nonneg (lam ⟨0, hd⟩)).trans (hlam ⟨0, hd⟩)
  have hpC_roots : ∀ μ : ℂ, pC.IsRoot μ → ‖μ‖ < 1 := by
    intro μ hμ
    have hmem : μ ∈ (∏ j : Fin d, (Polynomial.X - Polynomial.C (lam j))).roots :=
      hpC_prod ▸ (Polynomial.mem_roots hpC_monic.ne_zero).mpr hμ
    have hmem' : μ ∈ Finset.univ.val.bind
        (fun j : Fin d ↦ (Polynomial.X - Polynomial.C (lam j)).roots) := by
      rwa [Polynomial.roots_prod (fun j : Fin d ↦ Polynomial.X - Polynomial.C (lam j))
        Finset.univ (Finset.prod_ne_zero_iff.mpr fun j _ ↦
          (Polynomial.monic_X_sub_C (lam j)).ne_zero)] at hmem
    obtain ⟨j, _, hμ_fac⟩ := Multiset.mem_bind.mp hmem'
    have hμ_eq : μ = lam j := by simpa [Polynomial.roots_X_sub_C] using hμ_fac
    rw [hμ_eq]
    exact (hlam j).trans_lt hr1
  let τ : ℂ := star (lam ⟨0, hd⟩)
  have hτ_le_r : ‖τ‖ ≤ r := by
    simpa [τ] using hlam ⟨0, hd⟩
  have hτ_le_one : ‖τ‖ ≤ 1 := hτ_le_r.trans hr1.le
  let Cd := controllabilityBlock A B d
  obtain ⟨q, hq_norm, hq_sv⟩ := Matrix.exists_unit_norm_transpose_mulVec_eq_leastSingularValue Cd
  let vc : Fin n → ℂ := fun i ↦ (q i : ℂ)
  have hvc_norm : l2VecNormC vc = 1 := by
    have hsq : l2VecNormC vc ^ 2 = 1 := by
      rw [l2VecNormC_sq]
      have hq_sq : ‖WithLp.toLp 2 q‖ ^ 2 = 1 := by rw [hq_norm]; norm_num
      rw [EuclideanSpace.norm_sq_eq] at hq_sq
      simpa [vc] using hq_sq
    nlinarith [l2VecNormC_nonneg vc, hsq]
  have hvc_ann : vc ᵥ* Polynomial.aeval (A.map Complex.ofRealHom) pC = 0 := by
    rw [hpC_aeval, Matrix.vecMul_zero]
  obtain ⟨⟨x0, xTilde0, U0⟩, hrun, _⟩ := existsUnique_physicalRun hπ A B 0 0
  dsimp only at hrun
  have hrun_unpacked := isPhysicalRun_iff.mp hrun
  have hxTilde0 : xTilde0 = x0 := by rw [hrun_unpacked.2.1, add_zero]
  have hU0_eq : U0 = π xTilde0 := hrun_unpacked.2.2.1
  have hdyn0 : nextBlock x0 = A * prevBlock x0 + B * U0 := by
    simpa only [add_zero] using hrun_unpacked.2.2.2
  have hU0_col : ∀ t : Fin T, ‖colVec U0 t‖ ≤ 1 := fun t ↦ by
    rw [hU0_eq]
    exact (isCausalPolicy_iff.mp hπ).1 xTilde0 t
  have hx0_eq : x0 = stateTrajMat A B U0 0 := by
    obtain ⟨pU, _, hpU_uniq⟩ :=
      existsUnique_physicalRun (isCausalPolicy_predeterminedPolicy hU0_col) A B 0 0
    have h1 : (x0, xTilde0, U0) = pU :=
      hpU_uniq (x0, xTilde0, U0) (isPhysicalRun_iff.mpr
        ⟨hrun_unpacked.1, hrun_unpacked.2.1, (predeterminedPolicy_apply U0 xTilde0).symm,
          hrun_unpacked.2.2.2⟩)
    have h2 : (stateTrajMat A B U0 0, stateTrajMat A B U0 0, U0) = pU :=
      hpU_uniq (stateTrajMat A B U0 0, stateTrajMat A B U0 0, U0) (isPhysicalRun_iff.mpr
        ⟨stateTrajMat_zero A B U0 0, (add_zero _).symm,
          (predeterminedPolicy_apply U0 _).symm, nextBlock_stateTrajMat A B U0 0⟩)
    exact congrArg Prod.fst (h1.trans h2.symm)
  have heps_unpacked := isCertifiedLevel_iff.mp heps
  have hcert : IsCertifiable (compatibilitySet (eps * Real.sqrt T) 0 x0 U0) := by
    have hc := heps_unpacked.2 0 0 x0 xTilde0 U0 hrun
      (by rw [norm_zero]; exact mul_nonneg heps_unpacked.1 (Real.sqrt_nonneg _))
      (by rw [norm_zero]; simp)
    rwa [zero_mul, zero_mul, hxTilde0] at hc
  rw [compatibilitySet_zero_eq_algCompatibilitySet (eps * Real.sqrt T) hrun_unpacked.1 U0,
    isCertifiable_algCompatibilitySet_iff_lt_recordMargin_of_exactFit
      (mul_nonneg heps_unpacked.1 (Real.sqrt_nonneg _)) hdyn0] at hcert
  have hpencil := recordMargin_mul_le_pencil (prevBlock x0) (nextBlock x0) vc τ hτ_le_one
  rw [hvc_norm, mul_one] at hpencil
  have hproj_eq :
      (fun t : Fin T ↦
          ∑ i : Fin n, star (vc i) * ((prevBlock x0 i t : ℂ) - τ * (nextBlock x0 i t : ℂ))) =
        ((prevBlock (stateTrajMat A B U0 0)).map Complex.ofRealHom)ᵀ *ᵥ vc -
          τ • (((nextBlock (stateTrajMat A B U0 0)).map Complex.ofRealHom)ᵀ *ᵥ vc) := by
    ext t
    rw [hx0_eq]
    simp only [vc, Complex.star_def, Complex.conj_ofReal, Pi.sub_apply, Pi.smul_apply,
      smul_eq_mul, Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.map_apply,
      Complex.ofRealHom_eq_coe, mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
    refine congrArg₂ (· - ·) ?_ ?_
    · refine Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
    · refine Finset.sum_congr rfl fun i _ ↦ by ring
  have hB_tr0 : 0 ≤ stableGapNorm d r / (1 - r) ^ (d - 1) :=
    div_nonneg (stableGapNorm_nonneg d r) (pow_nonneg (sub_nonneg.mpr hr1.le) _)
  have hB_tr : ∀ z : ℂ, ‖z‖ = 1 →
      ‖1 - τ * z‖ * l2VecNormC (phiVec pC z) / ‖pC.eval z‖ ≤
        stableGapNorm d r / (1 - r) ^ (d - 1) := by
    intro z hz
    have h1 := stable_disk_transfer_bound hd hr0 hr1 lam hlam hz
    have hcongr : ∀ q : Polynomial ℂ,
        q = ∏ j : Fin d, (Polynomial.X - Polynomial.C (lam j)) →
        ‖1 - star (lam ⟨0, hd⟩) * z‖ * l2VecNormC (phiVec q z) / ‖q.eval z‖ ≤
          stableGapNorm d r / (1 - r) ^ (d - 1) := by
      rintro q rfl
      exact h1
    exact hcongr pC hpC_prod
  have hparseval := parseval_projected_traj_le_rowNorms A B U0 hpC_monic hpC_roots hvc_ann τ
    hB_tr0 hB_tr
  rw [← hproj_eq,
    complex_rowNorm_sq_sum_eq_leastSingularValue A B hpC_deg hq_sv] at hparseval
  have hU0_norm := frobeniusNormC_map_ofReal_le_sqrt_mul U0 hU0_col
  have hcomb :
      eps * Real.sqrt T ≤
        (Real.sqrt m * stableGapNorm d r / (1 - r) ^ (d - 1) *
          Matrix.leastSingularValue Cd) * Real.sqrt T := by
    calc eps * Real.sqrt T
        ≤ recordMargin (prevBlock x0) (nextBlock x0) := hcert.le
      _ ≤ (stableGapNorm d r / (1 - r) ^ (d - 1)) * Matrix.leastSingularValue Cd *
            frobeniusNormC (U0.map Complex.ofRealHom) := hpencil.trans hparseval
      _ ≤ (stableGapNorm d r / (1 - r) ^ (d - 1)) * Matrix.leastSingularValue Cd *
            (Real.sqrt m * Real.sqrt T) :=
          mul_le_mul_of_nonneg_left hU0_norm
            (mul_nonneg hB_tr0 (Matrix.leastSingularValue_nonneg Cd))
      _ = (Real.sqrt m * stableGapNorm d r / (1 - r) ^ (d - 1) *
            Matrix.leastSingularValue Cd) * Real.sqrt T := by ring
  have hsqrtT_pos : 0 < Real.sqrt T :=
    Real.sqrt_pos.mpr (Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hT))
  exact le_of_mul_le_mul_right hcomb hsqrtT_pos

private lemma tolerance_zero_le_stable_sharper {n m T : ℕ} [NeZero n]
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    {r : ℝ} (hρ : A.realSpectralRadius ≤ r) (hr1 : r < 1)
    (hT : 1 ≤ T) {π : Matrix (Fin n) (Fin (T + 1)) ℝ → Matrix (Fin m) (Fin T) ℝ}
    (hπ : IsCausalPolicy π) :
    tolerance 0 T π A B ≤
      Real.sqrt m * stableGapNorm (minpoly ℝ A).natDegree r /
        (1 - r) ^ ((minpoly ℝ A).natDegree - 1) *
        Matrix.leastSingularValue (controllabilityBlock A B (minpoly ℝ A).natDegree) := by
  let B_st := Real.sqrt m * stableGapNorm (minpoly ℝ A).natDegree r /
    (1 - r) ^ ((minpoly ℝ A).natDegree - 1) *
    Matrix.leastSingularValue (controllabilityBlock A B (minpoly ℝ A).natDegree)
  have hB_nonneg : 0 ≤ B_st := by
    dsimp only [B_st]
    have h1r : 0 < 1 - r := sub_pos.mpr hr1
    have hR := stableGapNorm_nonneg (minpoly ℝ A).natDegree r
    have hsv := Matrix.leastSingularValue_nonneg
      (controllabilityBlock A B (minpoly ℝ A).natDegree)
    positivity
  rw [tolerance_def]
  refine csSup_le ⟨0, fun eps h0 hlt ↦ False.elim (not_lt.mpr h0 hlt)⟩ fun e he ↦ ?_
  by_contra hgt
  push Not at hgt
  let eps := (B_st + e) / 2
  have heps0 : 0 ≤ eps := by dsimp only [eps]; linarith
  have heps_lt : eps < e := by dsimp only [eps]; linarith
  have hle := causal_policy_certified_le_stable_sharper A B hρ hr1 hT hπ (he eps heps0 heps_lt)
  change eps ≤ B_st at hle
  dsimp only [eps] at hle
  linarith

end Helpers

/-! ### Stable-Disk Causal Oracle Comparison (`\label{thm:stable}`, `\eqref{eq:stable-sharper}`) -/

section StableDiskComparison

/-- Sharper stable-disk causal oracle bound (`\eqref{eq:stable-sharper}`, first inequality):
for any real pair `(A, B)` with `n ≥ 1` states and `\rho(A) \le r < 1`,
`\Gamma(A, B) \le \sqrt{m} R_d(r) (1 - r)^{-(d - 1)} \sigma_{\min}(\mathcal{C}_d)`. -/
theorem oracleTolerance_le_stable_sharper {n m : ℕ} [NeZero n]
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    {r : ℝ} (hρ : A.realSpectralRadius ≤ r) (hr1 : r < 1) :
    oracleTolerance A B ≤
      Real.sqrt m * stableGapNorm (minpoly ℝ A).natDegree r /
        (1 - r) ^ ((minpoly ℝ A).natDegree - 1) *
        Matrix.leastSingularValue (controllabilityBlock A B (minpoly ℝ A).natDegree) := by
  let π₀ := predeterminedPolicy (n := n) (0 : Matrix (Fin m) (Fin 1) ℝ)
  have hπ₀ : IsCausalPolicy π₀ := isCausalPolicy_predeterminedPolicy fun t ↦ by
    have hc0 : colVec (0 : Matrix (Fin m) (Fin 1) ℝ) t = 0 := by ext; simp [colVec_apply]
    rw [hc0, norm_zero]
    exact zero_le_one
  rw [oracleTolerance_def]
  refine csSup_le ⟨tolerance 0 1 π₀ A B, ⟨1, le_rfl, π₀, hπ₀, rfl⟩⟩ ?_
  rintro val ⟨T, hT, π, hπ, rfl⟩
  exact tolerance_zero_le_stable_sharper A B hρ hr1 hT hπ

/-- Central-binomial domination (`\eqref{eq:stable-sharper}`, second inequality): for `1 \le d`
and `0 \le r < 1`, the sharper stable-disk factor is bounded above by the central-binomial
ceiling factor `\sqrt{m \binom{2d - 2}{d - 1}} \sigma_{\min}(\mathcal{C}_d) (1 - r)^{-(d - 1)}`. -/
theorem stable_sharper_le_ceiling {n m : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Real.sqrt m * stableGapNorm (minpoly ℝ A).natDegree r /
        (1 - r) ^ ((minpoly ℝ A).natDegree - 1) *
        Matrix.leastSingularValue (controllabilityBlock A B (minpoly ℝ A).natDegree) ≤
      Real.sqrt (m * (((2 * (minpoly ℝ A).natDegree - 2).choose
          ((minpoly ℝ A).natDegree - 1) : ℕ) : ℝ)) *
        Matrix.leastSingularValue (controllabilityBlock A B (minpoly ℝ A).natDegree) /
        (1 - r) ^ ((minpoly ℝ A).natDegree - 1) := by
  let d := (minpoly ℝ A).natDegree
  have h1r : 0 < 1 - r := sub_pos.mpr hr1
  have hsv := Matrix.leastSingularValue_nonneg (controllabilityBlock A B d)
  by_cases hd0 : d = 0
  · simp only [d, hd0, stableGapNorm_def, Finset.range_zero, Finset.sum_empty, Real.sqrt_zero,
      mul_zero, zero_mul, Nat.zero_sub, pow_zero, div_one, Nat.choose_self, Nat.cast_one,
      mul_one]
    exact mul_nonneg (Real.sqrt_nonneg _) hsv
  · have hd : 1 ≤ d := Nat.pos_of_ne_zero hd0
    have hR := stableGapNorm_le_sqrt_centralBinom hd hr0 hr1
    have hmul :
        Real.sqrt m * stableGapNorm d r ≤
          Real.sqrt (m * (((2 * d - 2).choose (d - 1) : ℕ) : ℝ)) := by
      rw [Real.sqrt_mul (Nat.cast_nonneg m)]
      exact mul_le_mul_of_nonneg_left hR (Real.sqrt_nonneg _)
    calc Real.sqrt m * stableGapNorm d r / (1 - r) ^ (d - 1) *
            Matrix.leastSingularValue (controllabilityBlock A B d)
        = (Real.sqrt m * stableGapNorm d r) *
            Matrix.leastSingularValue (controllabilityBlock A B d) / (1 - r) ^ (d - 1) := by ring
      _ ≤ Real.sqrt (m * (((2 * d - 2).choose (d - 1) : ℕ) : ℝ)) *
            Matrix.leastSingularValue (controllabilityBlock A B d) / (1 - r) ^ (d - 1) := by
          gcongr

/-- Controllability-free stable-disk oracle ceiling (`\eqref{eq:stable-ceiling}`): for any real
pair `(A, B)` with `n \ge 1` states and `\rho(A) \le r < 1`,
`\Gamma(A, B) \le \sqrt{m \binom{2d - 2}{d - 1}} \sigma_{\min}(\mathcal{C}_d) (1 - r)^{-(d -
  1)}`. -/
theorem oracleTolerance_le_stable_ceiling {n m : ℕ} [NeZero n]
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    {r : ℝ} (hρ : A.realSpectralRadius ≤ r) (hr1 : r < 1) :
    oracleTolerance A B ≤
      Real.sqrt (m * (((2 * (minpoly ℝ A).natDegree - 2).choose
          ((minpoly ℝ A).natDegree - 1) : ℕ) : ℝ)) *
        Matrix.leastSingularValue (controllabilityBlock A B (minpoly ℝ A).natDegree) /
        (1 - r) ^ ((minpoly ℝ A).natDegree - 1) := by
  have hr0 : 0 ≤ r := by
    have hInt : IsIntegral ℝ A :=
      ⟨A.charpoly, Matrix.charpoly_monic A, Matrix.aeval_self_charpoly A⟩
    have hd : 1 ≤ (minpoly ℝ A).natDegree := minpoly.natDegree_pos hInt
    obtain ⟨lam, _, hlam⟩ := exists_minpoly_complex_roots_le A hρ
    exact (norm_nonneg (lam ⟨0, hd⟩)).trans (hlam ⟨0, hd⟩)
  exact (oracleTolerance_le_stable_sharper A B hρ hr1).trans
    (stable_sharper_le_ceiling A B hr0 hr1)

/-- Corollary 1 (`\label{thm:stable}`, `\eqref{eq:stable-ceiling}`): if `(A, B)` is controllable
and `\rho(A) \le r < 1`, then `\sigma_{\min}(\mathcal{C}_d) > 0` and the causal oracle tolerance
satisfies `\Gamma(A, B) \le \sqrt{m \binom{2d - 2}{d - 1}} \sigma_{\min}(\mathcal{C}_d)
(1 - r)^{-(d - 1)}`. -/
theorem corollary_stable {n m : ℕ} [NeZero n]
    {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ}
    (hctrl : A.IsControllable B) {r : ℝ} (hρ : A.realSpectralRadius ≤ r) (hr1 : r < 1) :
    oracleTolerance A B ≤
        Real.sqrt (m * (((2 * (minpoly ℝ A).natDegree - 2).choose
            ((minpoly ℝ A).natDegree - 1) : ℕ) : ℝ)) *
          Matrix.leastSingularValue (controllabilityBlock A B (minpoly ℝ A).natDegree) /
          (1 - r) ^ ((minpoly ℝ A).natDegree - 1) ∧
      0 < Matrix.leastSingularValue (controllabilityBlock A B (minpoly ℝ A).natDegree) :=
  ⟨oracleTolerance_le_stable_ceiling A B hρ hr1,
    leastSingularValue_controllabilityBlock_minpoly_pos hctrl⟩

/-- Full-controllability-matrix corollary of Corollary 1: since `d \le n` implies
`\sigma_{\min}(\mathcal{C}_d) \le \sigma_{\min}(\mathcal{C})`, the stable-disk oracle ceiling
also holds with `\sigma_{\min}(\mathcal{C})`. -/
theorem oracleTolerance_le_stable_ceiling_controllabilityMatrix {n m : ℕ} [NeZero n]
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    {r : ℝ} (hρ : A.realSpectralRadius ≤ r) (hr1 : r < 1) :
    oracleTolerance A B ≤
      Real.sqrt (m * (((2 * (minpoly ℝ A).natDegree - 2).choose
          ((minpoly ℝ A).natDegree - 1) : ℕ) : ℝ)) *
        Matrix.leastSingularValue (Matrix.controllabilityMatrix A B) /
        (1 - r) ^ ((minpoly ℝ A).natDegree - 1) := by
  have h1r : 0 < 1 - r := sub_pos.mpr hr1
  have hsv_le :
      Matrix.leastSingularValue (controllabilityBlock A B (minpoly ℝ A).natDegree) ≤
        Matrix.leastSingularValue (Matrix.controllabilityMatrix A B) := by
    rw [leastSingularValue_controllabilityMatrix_eq]
    exact leastSingularValue_controllabilityBlock_mono A B (minpoly_natDegree_le_card A)
  refine (oracleTolerance_le_stable_ceiling A B hρ hr1).trans ?_
  gcongr

end StableDiskComparison

end Papers.arxiv_2610_02187
