module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Ahmad F. Taha, Mohamad H. Kazma, and
Abdallah A. Albustami, "Revisiting The PBH Test: Fast Uncontrollability Certificates via Krylov
Methods", arXiv:2606.15181 (v1), https://arxiv.org/abs/2606.15181v1. Original paper copyright (c)
2026 Ahmad F. Taha, Mohamad H. Kazma, and Abdallah A. Albustami, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2606_15181.InfeasibilityCertificates

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Charpoly.ToMatrix
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.LinearAlgebra.Vandermonde

/-!
# Spectral Decomposition of Dual Infeasibility Certificates

This module formalizes Section III (spectral decomposition of dual infeasibility certificates into
Popov–Belevitch–Hautus uncontrollable generalized left eigenvectors, geometric properties of the
certificate set, and the Vandermonde diagonalizable specialization) together with the real-data
complex-conjugate invariant decomposition from Section IV of Taha, Kazma, and Albustami,
*Revisiting The PBH Test: Fast Uncontrollability Certificates via Krylov Methods*
(`arXiv:2606.15181v1`).

## Main declarations

- **Uncontrollable generalized-eigenvector subspace**:
  `Matrix.uncontrollableGenEigVecSet`, `Matrix.uncontrollableGenEigVecSet_def`,
  `Matrix.mem_uncontrollableGenEigVecSet_iff`, `Matrix.uncontrollableSubspace`,
  `Matrix.uncontrollableSubspace_def`, `Matrix.span_pos_pow_eq_uncontrollableSubspace`,
  `Matrix.uncontrollableSubspace_le_ker_transpose`,
  `Matrix.isPBHUncontrollableMode_of_mem_uncontrollableGenEigVecSet`.
- **Spectral decomposition of the transpose nullspace and MECP infeasibility**:
  `Matrix.ker_transpose_eq_uncontrollableSubspace_of_splits`,
  `Matrix.not_isMECPFeasible_iff_exists_mem_uncontrollableSubspace_of_splits`,
  `Matrix.ker_transpose_eq_uncontrollableSubspace`,
  `Matrix.not_isMECPFeasible_iff_exists_mem_uncontrollableSubspace`.
- **Unconditional real invariant-subspace decomposition**:
  `Matrix.realUncontrollableModeSubspace`, `Matrix.realUncontrollableModeSubspace_def`,
  `Matrix.mem_ker_transpose_real_iff_map_mem_uncontrollableSubspace_complex`,
  `Matrix.ker_transpose_real_eq_realUncontrollableModeSubspace`,
  `Matrix.not_isMECPFeasible_real_iff_exists_mem_realUncontrollableModeSubspace`.
- **Geometric properties of infeasibility certificates and zero-displacement feasibility**:
  `Matrix.zero_notMem_setOf_isInfeasibilityCertificate`, `Matrix.IsInfeasibilityCertificate.neg`,
  `Matrix.isMECPFeasible_zero`.
- **Diagonalizable distinct-eigenvalue case via Vandermonde**:
  `Matrix.ker_transpose_eq_span_uncontrollable_eigenbasis`,
  `Matrix.uncontrollableSubspace_eq_span_uncontrollable_eigenbasis`,
  `Matrix.not_isMECPFeasible_iff_exists_sum_uncontrollable_eigenbasis`.
- **Three-state oscillatory real-scalar benchmark**:
  `Matrix.oscillatoryCounterexampleA`, `Matrix.oscillatoryCounterexampleB`,
  `Matrix.oscillatoryCounterexampleDeltaX`, `Matrix.oscillatoryCounterexample_discrepancy`.

## Source correspondence

- `\label{sec:pbh_cert}`, `\label{eq:uncontrollable_subspace}`:
  `Matrix.uncontrollableGenEigVecSet`, `Matrix.uncontrollableSubspace`,
  `Matrix.span_pos_pow_eq_uncontrollableSubspace`,
  `Matrix.uncontrollableSubspace_le_ker_transpose`,
  `Matrix.isPBHUncontrollableMode_of_mem_uncontrollableGenEigVecSet`.
- `\label{thm:PBHcert}`:
  `Matrix.ker_transpose_eq_uncontrollableSubspace`,
  `Matrix.not_isMECPFeasible_iff_exists_mem_uncontrollableSubspace`,
  `Matrix.ker_transpose_eq_uncontrollableSubspace_of_splits`,
  `Matrix.not_isMECPFeasible_iff_exists_mem_uncontrollableSubspace_of_splits`,
  `Matrix.zero_notMem_setOf_isInfeasibilityCertificate`,
  `Matrix.IsInfeasibilityCertificate.neg`, `Matrix.isMECPFeasible_zero`.
- `\label{thm:PBHcert}` + `\label{rem:complex}`:
  `Matrix.realUncontrollableModeSubspace`,
  `Matrix.mem_ker_transpose_real_iff_map_mem_uncontrollableSubspace_complex`,
  `Matrix.ker_transpose_real_eq_realUncontrollableModeSubspace`,
  `Matrix.not_isMECPFeasible_real_iff_exists_mem_realUncontrollableModeSubspace`.
- `\label{thm:PBHcertnond}`, `\label{cor:interpretuncont}`:
  `Matrix.ker_transpose_eq_span_uncontrollable_eigenbasis`,
  `Matrix.uncontrollableSubspace_eq_span_uncontrollable_eigenbasis`,
  `Matrix.not_isMECPFeasible_iff_exists_sum_uncontrollable_eigenbasis`.

-/

@[expose] public section

open Matrix

namespace Papers.arxiv_2606_15181

/-! ### 1. Uncontrollable generalized-eigenvector subspace -/

section UncontrollableSubspaceCommRing
variable {R n m : Type*} [CommRing R] [Fintype n] [DecidableEq n]

/-- The set of generalized left eigenvectors of $A$ annihilating the $N$-step controllability
matrix $\boldsymbol{\mathcal{C}}_N(A, B)$: vectors $v \in R^n$ admitting $\lambda \in R$ and
$k \in \mathbb{N}$ such that $(A^\top - \lambda I)^k v = 0$ and
$v^\top \boldsymbol{\mathcal{C}}_N(A, B) = 0$. -/
def uncontrollableGenEigVecSet (A : Matrix n n R) (B : Matrix n m R) (N : ℕ) : Set (n → R) :=
  { v : n → R | ∃ (lam : R) (k : ℕ),
    ((Aᵀ - lam • 1) ^ k) *ᵥ v = 0 ∧ v ᵥ* horizonControllabilityMatrix A B N = 0 }

/-- Definitional set-builder formula for `Matrix.uncontrollableGenEigVecSet`. -/
theorem uncontrollableGenEigVecSet_def (A : Matrix n n R) (B : Matrix n m R) (N : ℕ) :
    uncontrollableGenEigVecSet A B N =
      { v : n → R | ∃ (lam : R) (k : ℕ),
        ((Aᵀ - lam • 1) ^ k) *ᵥ v = 0 ∧ v ᵥ* horizonControllabilityMatrix A B N = 0 } := rfl

/-- Membership characterization for `Matrix.uncontrollableGenEigVecSet`. -/
@[simp, grind =] lemma mem_uncontrollableGenEigVecSet_iff {A : Matrix n n R} {B : Matrix n m R}
    {N : ℕ} {v : n → R} :
    v ∈ uncontrollableGenEigVecSet A B N ↔
      ∃ (lam : R) (k : ℕ),
        ((Aᵀ - lam • 1) ^ k) *ᵥ v = 0 ∧ v ᵥ* horizonControllabilityMatrix A B N = 0 := Iff.rfl

/-- The uncontrollable generalized-eigenvector submodule $\bm{\mathcal{V}}_{\mathrm{unc}}(A, B, N)$
over $R$, defined as the $R$-linear span of `Matrix.uncontrollableGenEigVecSet A B N`. -/
def uncontrollableSubspace (A : Matrix n n R) (B : Matrix n m R) (N : ℕ) : Submodule R (n → R) :=
  Submodule.span R (uncontrollableGenEigVecSet A B N)

/-- Definitional span formula for `Matrix.uncontrollableSubspace`. -/
theorem uncontrollableSubspace_def (A : Matrix n n R) (B : Matrix n m R) (N : ℕ) :
    uncontrollableSubspace A B N = Submodule.span R (uncontrollableGenEigVecSet A B N) := rfl

/-- Restricting the exponent $k$ to $1 \le k$ in the generalized-eigenvector generators produces the
same submodule `Matrix.uncontrollableSubspace`, because $k = 0$ forces $v = 0$. -/
theorem span_pos_pow_eq_uncontrollableSubspace (A : Matrix n n R) (B : Matrix n m R) (N : ℕ) :
    Submodule.span R
      { v : n → R | ∃ (lam : R) (k : ℕ), 1 ≤ k ∧
        ((Aᵀ - lam • 1) ^ k) *ᵥ v = 0 ∧ v ᵥ* horizonControllabilityMatrix A B N = 0 } =
      uncontrollableSubspace A B N := by
  rw [uncontrollableSubspace_def]
  refine le_antisymm (Submodule.span_mono fun v ⟨lam, k, _, hpow, hker⟩ ↦ ⟨lam, k, hpow, hker⟩) ?_
  rw [Submodule.span_le]
  rintro v ⟨lam, k, hpow, hker⟩
  rcases eq_or_ne k 0 with rfl | hk
  · rw [pow_zero, one_mulVec] at hpow; rw [hpow]; exact zero_mem _
  · exact Submodule.subset_span ⟨lam, k, Nat.one_le_iff_ne_zero.mpr hk, hpow, hker⟩

/-- Every vector in `Matrix.uncontrollableSubspace A B N` lies in
$\ker(\boldsymbol{\mathcal{C}}_N(A, B)^\top)$ for arbitrary horizon $N \in \mathbb{N}$. -/
theorem uncontrollableSubspace_le_ker_transpose (A : Matrix n n R) (B : Matrix n m R) (N : ℕ) :
    uncontrollableSubspace A B N ≤
      LinearMap.ker (horizonControllabilityMatrix A B N)ᵀ.mulVecLin := by
  rw [uncontrollableSubspace_def, Submodule.span_le]
  rintro v ⟨_, _, _, hv⟩
  rwa [SetLike.mem_coe, LinearMap.mem_ker, mulVecLin_apply,
    ← vecMul_horizonControllabilityMatrix_eq_zero_iff]

end UncontrollableSubspaceCommRing

section JordanChainPBHMode
variable {K n m : Type*} [Field K] [Fintype n] [DecidableEq n]

private lemma mem_ker_transpose_pow_sub_smul {A : Matrix n n K} {B : Matrix n m K} {N : ℕ}
    (hN : Fintype.card n ≤ N) (lam : K) {v : n → K}
    (hv : v ∈ LinearMap.ker (horizonControllabilityMatrix A B N)ᵀ.mulVecLin) :
    ∀ j : ℕ, ((Aᵀ - lam • 1) ^ j) *ᵥ v ∈
      LinearMap.ker (horizonControllabilityMatrix A B N)ᵀ.mulVecLin
  | 0 => by simpa only [pow_zero, one_mulVec] using hv
  | j + 1 => by
    have ih := mem_ker_transpose_pow_sub_smul hN lam hv j
    have hA : Aᵀ *ᵥ (((Aᵀ - lam • 1) ^ j) *ᵥ v) ∈
        LinearMap.ker (horizonControllabilityMatrix A B N)ᵀ.mulVecLin :=
      map_transpose_mulVecLin_ker_transpose_horizonControllabilityMatrix_le hN
        (Submodule.mem_map_of_mem ih)
    rw [pow_succ', ← mulVec_mulVec, sub_mulVec, smul_mulVec, one_mulVec]
    exact Submodule.sub_mem _ hA (Submodule.smul_mem _ lam ih)

/-- **Jordan-chain PBH mode extraction**: over a field $K$ at horizon $N \ge |n|$, if a nonzero
vector $v \in K^n$ satisfies $(A^\top - \lambda I)^k v = 0$ and
$v^\top \boldsymbol{\mathcal{C}}_N(A, B) = 0$, then $\lambda$ is a PBH uncontrollable mode of
$(A, B)$. -/
theorem isPBHUncontrollableMode_of_mem_uncontrollableGenEigVecSet
    {A : Matrix n n K} {B : Matrix n m K} {N k : ℕ} {lam : K} {v : n → K}
    (hN : Fintype.card n ≤ N) (hv_ne : v ≠ 0) (hpow : ((Aᵀ - lam • 1) ^ k) *ᵥ v = 0)
    (hker : v ᵥ* horizonControllabilityMatrix A B N = 0) :
    IsPBHUncontrollableMode A B lam := by
  classical
  have hex : ∃ r : ℕ, ((Aᵀ - lam • 1) ^ r) *ᵥ v = 0 := ⟨k, hpow⟩
  let r : ℕ := Nat.find hex
  have hr_spec : ((Aᵀ - lam • 1) ^ r) *ᵥ v = 0 := Nat.find_spec hex
  have hr_pos : 1 ≤ r := by
    refine Nat.one_le_iff_ne_zero.mpr fun hr0 ↦ hv_ne ?_
    simpa only [hr0, pow_zero, one_mulVec] using hr_spec
  let w : n → K := ((Aᵀ - lam • 1) ^ (r - 1)) *ᵥ v
  have hw_ne : w ≠ 0 := Nat.find_min hex (Nat.sub_one_lt_of_lt hr_pos)
  have hAw : Aᵀ *ᵥ w = lam • w := by
    have hsub : (Aᵀ - lam • 1) *ᵥ w = 0 := by
      dsimp only [w]
      rw [mulVec_mulVec, ← pow_succ', Nat.sub_add_cancel hr_pos, hr_spec]
    rwa [sub_mulVec, smul_mulVec, one_mulVec, sub_eq_zero] at hsub
  have hv_ker : v ∈ LinearMap.ker (horizonControllabilityMatrix A B N)ᵀ.mulVecLin := by
    rwa [LinearMap.mem_ker, mulVecLin_apply, ← vecMul_horizonControllabilityMatrix_eq_zero_iff]
  have hw_ker : (horizonControllabilityMatrix A B N)ᵀ *ᵥ w = 0 :=
    LinearMap.mem_ker.mp (mem_ker_transpose_pow_sub_smul hN lam hv_ker (r - 1))
  obtain ⟨i₀, hi₀⟩ : ∃ i₀ : n, v i₀ ≠ 0 := Function.ne_iff.mp hv_ne
  have hcard_pos : 0 < Fintype.card n := @Fintype.card_pos n _ ⟨i₀⟩
  have hN_pos : 0 < N := lt_of_lt_of_le hcard_pos hN
  have hBw : Bᵀ *ᵥ w = 0 := by
    have h0 := (transpose_horizonControllabilityMatrix_mulVec_eq_zero_iff.mp hw_ker) 0 hN_pos
    simpa only [pow_zero, Matrix.mul_one] using h0
  exact isPBHUncontrollableMode_iff.mpr ⟨w, isPBHUncontrollableVec_iff.mpr ⟨hw_ne, hAw, hBw⟩⟩

end JordanChainPBHMode

/-! ### 2. Spectral decomposition of the transpose nullspace and MECP infeasibility -/

section PrimaryKernelSplit

private lemma ker_aeval_prod_X_sub_C_pow_le_iSup_maxGenEigenspace {K V : Type*} [Field K]
    [AddCommGroup V] [Module K V] (f : Module.End K V) (e : K → ℕ) (S : Finset K) :
    LinearMap.ker (Polynomial.aeval f (∏ μ ∈ S, (Polynomial.X - Polynomial.C μ) ^ e μ)) ≤
      ⨆ μ : K, f.maxGenEigenspace μ := by
  classical
  refine Finset.induction_on S ?_ fun a T ha ih ↦ ?_
  · rw [Finset.prod_empty, map_one]
    intro x hx; rw [LinearMap.mem_ker, one_apply_eq_self] at hx; rw [hx]; exact zero_mem _
  · rw [Finset.prod_insert ha]
    have hcop : IsCoprime ((Polynomial.X - Polynomial.C a) ^ e a)
        (∏ μ ∈ T, (Polynomial.X - Polynomial.C μ) ^ e μ) :=
      IsCoprime.prod_right fun μ hμ ↦
        (Polynomial.isCoprime_X_sub_C_of_isUnit_sub
          (Ne.isUnit (sub_ne_zero.mpr (ne_of_mem_of_not_mem hμ ha).symm))).pow
    rw [← Polynomial.sup_ker_aeval_eq_ker_aeval_mul_of_coprime f hcop]
    refine sup_le ?_ ih
    intro x hx
    rw [LinearMap.mem_ker, map_pow, map_sub, Polynomial.aeval_X, Polynomial.aeval_C,
      Algebra.algebraMap_eq_smul_one] at hx
    exact le_iSup f.maxGenEigenspace a ((f.mem_maxGenEigenspace a x).mpr ⟨e a, hx⟩)

end PrimaryKernelSplit

section SpectralDecompositionField
variable {K n m : Type*} [Field K] [Fintype n] [DecidableEq n]

private lemma end_pow_sub_smul_apply {A : Matrix n n K} (lam : K) (v : n → K) :
    ∀ k : ℕ, (((Aᵀ.mulVecLin - lam • (1 : Module.End K (n → K))) ^ k) v) =
      ((Aᵀ - lam • 1) ^ k) *ᵥ v
  | 0 => by simp
  | k + 1 => by
    rw [pow_succ', mul_apply_eq_comp, end_pow_sub_smul_apply lam v k, LinearMap.sub_apply,
      LinearMap.smul_apply, one_apply_eq_self, mulVecLin_apply, pow_succ', ← mulVec_mulVec,
      sub_mulVec, smul_mulVec, one_mulVec]

private lemma iSup_maxGenEigenspace_mulVecLin_transpose_eq_top {A : Matrix n n K}
    (hsplit : A.charpoly.Splits) :
    ⨆ μ : K, Module.End.maxGenEigenspace Aᵀ.mulVecLin μ = ⊤ := by
  classical
  let f : Module.End K (n → K) := Aᵀ.mulVecLin
  have hchar : f.charpoly = A.charpoly := by
    rw [Matrix.charpoly_mulVecLin, Matrix.charpoly_transpose]
  have hf_split : f.charpoly.Splits := hchar ▸ hsplit
  have hprod : f.charpoly =
      ∏ μ ∈ f.charpoly.roots.toFinset,
        (Polynomial.X - Polynomial.C μ) ^ f.charpoly.roots.count μ := by
    conv_lhs => rw [hf_split.eq_prod_roots_of_monic f.charpoly_monic]
    rw [← Finset.prod_multiset_map_count]
  have hker_top : LinearMap.ker (Polynomial.aeval f f.charpoly) = ⊤ := by
    rw [LinearMap.aeval_self_charpoly f, LinearMap.ker_zero]
  refine top_unique ?_; rw [← hker_top, hprod]
  exact ker_aeval_prod_X_sub_C_pow_le_iSup_maxGenEigenspace f _ _

/-- **Spectral decomposition under split characteristic polynomial**: over any field $K$, if
`A.charpoly` splits over $K$ and $N \ge |n|$, then $\ker(\boldsymbol{\mathcal{C}}_N(A, B)^\top)$
coincides with `Matrix.uncontrollableSubspace A B N`. -/
theorem ker_transpose_eq_uncontrollableSubspace_of_splits {A : Matrix n n K} {B : Matrix n m K}
    {N : ℕ} (hsplit : A.charpoly.Splits) (hN : Fintype.card n ≤ N) :
    LinearMap.ker (horizonControllabilityMatrix A B N)ᵀ.mulVecLin =
      uncontrollableSubspace A B N := by
  refine le_antisymm ?_ (uncontrollableSubspace_le_ker_transpose A B N)
  let f : Module.End K (n → K) := Aᵀ.mulVecLin
  let p : Submodule K (n → K) := LinearMap.ker (horizonControllabilityMatrix A B N)ᵀ.mulVecLin
  have hinv : ∀ x ∈ p, f x ∈ p := fun x hx ↦
    map_transpose_mulVecLin_ker_transpose_horizonControllabilityMatrix_le hN
      (Submodule.mem_map_of_mem hx)
  have htop : ⨆ μ : K, f.genEigenspace μ ⊤ = ⊤ :=
    iSup_maxGenEigenspace_mulVecLin_transpose_eq_top hsplit
  change p ≤ uncontrollableSubspace A B N
  rw [Submodule.eq_iSup_inf_genEigenspace (⊤ : ℕ∞) hinv htop]
  refine iSup_le fun μ v hv ↦ ?_
  rcases hv with ⟨hvp, hv_gen⟩
  obtain ⟨k, hk⟩ := (f.mem_maxGenEigenspace μ v).mp hv_gen
  rw [end_pow_sub_smul_apply] at hk
  have hker : v ᵥ* horizonControllabilityMatrix A B N = 0 :=
    vecMul_horizonControllabilityMatrix_eq_zero_iff.mpr (LinearMap.mem_ker.mp hvp)
  exact Submodule.subset_span ⟨μ, k, hk, hker⟩

/-- **Spectral characterization of MECP infeasibility under split characteristic polynomial**: over
any field $K$ with `A.charpoly.Splits` and $N \ge |n|$, the $N$-step MECP for $\Delta x$ is
infeasible if and only if there exists a nonzero vector $y \in \bm{\mathcal{V}}_{\mathrm{unc}}(A, B,
N)$ with $y \cdot \Delta x \neq 0$. -/
theorem not_isMECPFeasible_iff_exists_mem_uncontrollableSubspace_of_splits [Fintype m]
    {A : Matrix n n K} {B : Matrix n m K} {N : ℕ} {Δx : n → K}
    (hsplit : A.charpoly.Splits) (hN : Fintype.card n ≤ N) :
    ¬ IsMECPFeasible A B N Δx ↔
      ∃ y : n → K, y ≠ 0 ∧ y ∈ uncontrollableSubspace A B N ∧ y ⬝ᵥ Δx ≠ 0 := by
  rw [not_isMECPFeasible_iff_exists_isInfeasibilityCertificate]
  refine exists_congr fun y ↦ ?_
  rw [isInfeasibilityCertificate_iff, ← mulVecLin_apply, ← LinearMap.mem_ker,
    ker_transpose_eq_uncontrollableSubspace_of_splits hsplit hN]
  exact ⟨fun ⟨hy, hdot⟩ ↦ ⟨by rintro rfl; exact hdot (zero_dotProduct Δx), hy, hdot⟩,
    fun ⟨_, hy, hdot⟩ ↦ ⟨hy, hdot⟩⟩

/-- **Spectral decomposition over an algebraically closed field**: over any algebraically closed
field $K$ at horizon $N \ge |n|$, the transpose nullspace
$\ker(\boldsymbol{\mathcal{C}}_N(A, B)^\top)$ equals `Matrix.uncontrollableSubspace A B N`. -/
theorem ker_transpose_eq_uncontrollableSubspace [IsAlgClosed K] {A : Matrix n n K}
    {B : Matrix n m K} {N : ℕ} (hN : Fintype.card n ≤ N) :
    LinearMap.ker (horizonControllabilityMatrix A B N)ᵀ.mulVecLin =
      uncontrollableSubspace A B N :=
  ker_transpose_eq_uncontrollableSubspace_of_splits (IsAlgClosed.splits A.charpoly) hN

/-- **Spectral characterization of MECP infeasibility over an algebraically closed field**: for
$N \ge |n|$ over an algebraically closed field $K$, the $N$-step MECP for $\Delta x$ is infeasible
if and only if there exists $y \neq 0$ in `Matrix.uncontrollableSubspace A B N` satisfying
$y \cdot \Delta x \neq 0$. -/
theorem not_isMECPFeasible_iff_exists_mem_uncontrollableSubspace [IsAlgClosed K] [Fintype m]
    {A : Matrix n n K} {B : Matrix n m K} {N : ℕ} {Δx : n → K} (hN : Fintype.card n ≤ N) :
    ¬ IsMECPFeasible A B N Δx ↔
      ∃ y : n → K, y ≠ 0 ∧ y ∈ uncontrollableSubspace A B N ∧ y ⬝ᵥ Δx ≠ 0 :=
  not_isMECPFeasible_iff_exists_mem_uncontrollableSubspace_of_splits
    (IsAlgClosed.splits A.charpoly) hN

end SpectralDecompositionField

/-! ### 3. Unconditional real invariant-subspace decomposition -/

section RealComplexHelpers
variable {n p : Type*} [Fintype n]

private lemma map_complex_transpose_mulVec_real (M : Matrix n p ℝ) (y : n → ℝ) :
    (M.map (algebraMap ℝ ℂ))ᵀ *ᵥ (fun i ↦ (y i : ℂ)) = fun q ↦ ((Mᵀ *ᵥ y) q : ℂ) := by
  ext q; simp [Matrix.mulVec, dotProduct]

private lemma re_im_mem_ker_of_mem_ker_complex (M : Matrix n p ℝ) {v : n → ℂ}
    (hv : (M.map (algebraMap ℝ ℂ))ᵀ *ᵥ v = 0) :
    Mᵀ *ᵥ (fun i ↦ (v i).re) = 0 ∧ Mᵀ *ᵥ (fun i ↦ (v i).im) = 0 := by
  constructor <;> ext q
  · simpa [Matrix.mulVec, dotProduct] using congrArg Complex.re (congrFun hv q)
  · simpa [Matrix.mulVec, dotProduct] using congrArg Complex.im (congrFun hv q)

end RealComplexHelpers

section RealUncontrollableModeSubspace
variable {n m : Type*} [Fintype n] [DecidableEq n]

/-- The real uncontrollable mode subspace of a real pair $(A, B)$ at horizon $N$, defined as the
$\mathbb{R}$-linear span of the coordinatewise real and imaginary parts $\mathrm{Re}(v)$ and
$\mathrm{Im}(v)$ of all complex uncontrollable generalized left eigenvectors
$v \in \mathrm{uncontrollableGenEigVecSet}(A_{\mathbb{C}}, B_{\mathbb{C}}, N)$. -/
noncomputable def realUncontrollableModeSubspace (A : Matrix n n ℝ) (B : Matrix n m ℝ) (N : ℕ) :
    Submodule ℝ (n → ℝ) :=
  Submodule.span ℝ
    (((fun (v : n → ℂ) i ↦ (v i).re) ''
        uncontrollableGenEigVecSet (A.map (algebraMap ℝ ℂ)) (B.map (algebraMap ℝ ℂ)) N) ∪
      ((fun (v : n → ℂ) i ↦ (v i).im) ''
        uncontrollableGenEigVecSet (A.map (algebraMap ℝ ℂ)) (B.map (algebraMap ℝ ℂ)) N))

/-- Definitional span formula for `Matrix.realUncontrollableModeSubspace`. -/
theorem realUncontrollableModeSubspace_def (A : Matrix n n ℝ) (B : Matrix n m ℝ) (N : ℕ) :
    realUncontrollableModeSubspace A B N =
      Submodule.span ℝ
        (((fun (v : n → ℂ) i ↦ (v i).re) ''
            uncontrollableGenEigVecSet (A.map (algebraMap ℝ ℂ)) (B.map (algebraMap ℝ ℂ)) N) ∪
          ((fun (v : n → ℂ) i ↦ (v i).im) ''
            uncontrollableGenEigVecSet (A.map (algebraMap ℝ ℂ)) (B.map (algebraMap ℝ ℂ)) N)) := rfl

/-- For any real pair $(A, B)$ and horizon $N \ge |n|$, a real vector $y \in \mathbb{R}^n$ lies in
$\ker(\boldsymbol{\mathcal{C}}_N(A, B)^\top)$ if and only if its complexification lies in the
complex uncontrollable generalized-eigenvector subspace
`Matrix.uncontrollableSubspace (A.map (algebraMap ℝ ℂ)) (B.map (algebraMap ℝ ℂ)) N`. -/
theorem mem_ker_transpose_real_iff_map_mem_uncontrollableSubspace_complex
    {A : Matrix n n ℝ} {B : Matrix n m ℝ} {N : ℕ} {y : n → ℝ} (hN : Fintype.card n ≤ N) :
    y ∈ LinearMap.ker (horizonControllabilityMatrix A B N)ᵀ.mulVecLin ↔
      (fun i ↦ (y i : ℂ)) ∈
        uncontrollableSubspace (A.map (algebraMap ℝ ℂ)) (B.map (algebraMap ℝ ℂ)) N := by
  rw [← ker_transpose_eq_uncontrollableSubspace hN, horizonControllabilityMatrix_map,
    LinearMap.mem_ker, LinearMap.mem_ker, mulVecLin_apply, mulVecLin_apply,
    map_complex_transpose_mulVec_real]
  exact ⟨fun hy ↦ funext fun q ↦ by simp [congrFun hy q],
    fun hy ↦ funext fun q ↦ Complex.ofReal_eq_zero.mp (congrFun hy q)⟩

/-- **Unconditional real spectral decomposition**: for every real system $(A, B)$ and horizon
$N \ge |n|$ (without any eigenvalue-splitting hypothesis), $\ker(\boldsymbol{\mathcal{C}}_N(A,
B)^\top)$ coincides with `Matrix.realUncontrollableModeSubspace A B N`. -/
theorem ker_transpose_real_eq_realUncontrollableModeSubspace
    {A : Matrix n n ℝ} {B : Matrix n m ℝ} {N : ℕ} (hN : Fintype.card n ≤ N) :
    LinearMap.ker (horizonControllabilityMatrix A B N)ᵀ.mulVecLin =
      realUncontrollableModeSubspace A B N := by
  let S := uncontrollableGenEigVecSet (A.map (algebraMap ℝ ℂ)) (B.map (algebraMap ℝ ℂ)) N
  let W := realUncontrollableModeSubspace A B N
  refine le_antisymm (fun y hy ↦ ?_) ?_
  · have hy_c : (fun i ↦ (y i : ℂ)) ∈ Submodule.span ℂ S := by
      rw [← uncontrollableSubspace_def]
      exact (mem_ker_transpose_real_iff_map_mem_uncontrollableSubspace_complex hN).mp hy
    have hre_im : ∀ z ∈ Submodule.span ℂ S,
        ((fun i ↦ (z i).re) ∈ W ∧ (fun i ↦ (z i).im) ∈ W) := fun z hz ↦
      Submodule.span_induction
        (fun v hv ↦ ⟨Submodule.subset_span (Set.mem_union_left _ ⟨v, hv, rfl⟩),
          Submodule.subset_span (Set.mem_union_right _ ⟨v, hv, rfl⟩)⟩)
        ⟨by simpa only [Pi.zero_apply, Complex.zero_re, ← Pi.zero_def] using W.zero_mem,
          by simpa only [Pi.zero_apply, Complex.zero_im, ← Pi.zero_def] using W.zero_mem⟩
        (fun u v _ _ hu hv ↦
          ⟨by simpa [Pi.add_def] using W.add_mem hu.1 hv.1,
            by simpa [Pi.add_def] using W.add_mem hu.2 hv.2⟩)
        (fun c u _ hu ↦ by
          have hre : (fun i ↦ ((c • u) i).re) =
              c.re • (fun i ↦ (u i).re) - c.im • (fun i ↦ (u i).im) := by
            ext i; simp [Complex.mul_re]
          have him : (fun i ↦ ((c • u) i).im) =
              c.re • (fun i ↦ (u i).im) + c.im • (fun i ↦ (u i).re) := by
            ext i; simp [Complex.mul_im]
          exact ⟨hre ▸ W.sub_mem (W.smul_mem c.re hu.1) (W.smul_mem c.im hu.2),
            him ▸ W.add_mem (W.smul_mem c.re hu.2) (W.smul_mem c.im hu.1)⟩)
        hz
    simpa using (hre_im (fun i ↦ (y i : ℂ)) hy_c).1
  · rw [realUncontrollableModeSubspace_def, Submodule.span_le]
    rintro u (⟨v, ⟨_, _, _, hv⟩, rfl⟩ | ⟨v, ⟨_, _, _, hv⟩, rfl⟩) <;>
    · rw [vecMul_horizonControllabilityMatrix_eq_zero_iff, horizonControllabilityMatrix_map] at hv
      have hre_im := re_im_mem_ker_of_mem_ker_complex (horizonControllabilityMatrix A B N) hv
      simp only [SetLike.mem_coe, LinearMap.mem_ker, mulVecLin_apply, hre_im.1, hre_im.2]

/-- **Unconditional real MECP infeasibility decomposition**: for any real system $(A, B)$, target
displacement $\Delta x \in \mathbb{R}^n$, and horizon $N \ge |n|$, the $N$-step MECP is infeasible
if and only if there exists a nonzero real vector $y \in \mathrm{realUncontrollableModeSubspace}(A,
B, N)$ satisfying $y \cdot \Delta x \neq 0$. -/
theorem not_isMECPFeasible_real_iff_exists_mem_realUncontrollableModeSubspace [Fintype m]
    {A : Matrix n n ℝ} {B : Matrix n m ℝ} {N : ℕ} {Δx : n → ℝ} (hN : Fintype.card n ≤ N) :
    ¬ IsMECPFeasible A B N Δx ↔
      ∃ y : n → ℝ, y ≠ 0 ∧ y ∈ realUncontrollableModeSubspace A B N ∧ y ⬝ᵥ Δx ≠ 0 := by
  rw [not_isMECPFeasible_iff_exists_isInfeasibilityCertificate]
  refine exists_congr fun y ↦ ?_
  rw [isInfeasibilityCertificate_iff, ← mulVecLin_apply, ← LinearMap.mem_ker,
    ker_transpose_real_eq_realUncontrollableModeSubspace hN]
  exact ⟨fun ⟨hy, hdot⟩ ↦ ⟨by rintro rfl; exact hdot (zero_dotProduct Δx), hy, hdot⟩,
    fun ⟨_, hy, hdot⟩ ↦ ⟨hy, hdot⟩⟩

end RealUncontrollableModeSubspace

/-! ### 4. Geometric properties of infeasibility certificates -/

section CertificateGeometry
variable {R n m : Type*} [CommRing R] [Fintype n] [DecidableEq n]

/-- The zero vector never belongs to the set of valid infeasibility certificates, so the set of
valid certificates is never a submodule. -/
theorem zero_notMem_setOf_isInfeasibilityCertificate (A : Matrix n n R) (B : Matrix n m R)
    (N : ℕ) (Δx : n → R) :
    (0 : n → R) ∉ { y : n → R | IsInfeasibilityCertificate A B N Δx y } :=
  fun h ↦ h.ne_zero rfl

/-- Negating a valid infeasibility certificate yields another valid infeasibility certificate
(whereas $y + (-y) = 0$ is not a certificate, witnessing non-closure under addition). -/
theorem IsInfeasibilityCertificate.neg {A : Matrix n n R} {B : Matrix n m R} {N : ℕ}
    {Δx y : n → R} (hy : IsInfeasibilityCertificate A B N Δx y) :
    IsInfeasibilityCertificate A B N Δx (-y) := by
  rw [isInfeasibilityCertificate_iff] at hy ⊢
  exact ⟨by rw [mulVec_neg, hy.1, neg_zero], by rw [neg_dotProduct, neg_ne_zero]; exact hy.2⟩

/-- The zero target displacement $\Delta x = 0$ is always MECP-feasible at every horizon $N$,
even when the uncontrollable subspace is nontrivial. -/
theorem isMECPFeasible_zero [Fintype m] (A : Matrix n n R) (B : Matrix n m R) (N : ℕ) :
    IsMECPFeasible A B N 0 :=
  isMECPFeasible_iff.mpr ⟨0, mulVec_zero _⟩

end CertificateGeometry

/-! ### 5. Diagonalizable distinct-eigenvalue case via Vandermonde -/

section DiagonalizableDistinctEigenvalues
variable {K n m : Type*} [Field K] [Fintype n] [DecidableEq n]

private lemma transpose_pow_mulVec_of_eigenvector {A : Matrix n n K} {lam : K} {v : n → K}
    (hv : Aᵀ *ᵥ v = lam • v) : ∀ k : ℕ, (Aᵀ ^ k) *ᵥ v = (lam ^ k) • v
  | 0 => by simp
  | k + 1 => by rw [pow_succ', ← mulVec_mulVec, transpose_pow_mulVec_of_eigenvector hv k,
      mulVec_smul, hv, smul_smul, ← pow_succ]

private lemma span_uncontrollable_eigenbasis_le_uncontrollableSubspace
    {A : Matrix n n K} {B : Matrix n m K} {N : ℕ} {w : Module.Basis n K (n → K)} {lam : n → K}
    (hw : ∀ j : n, Aᵀ *ᵥ w j = lam j • w j) :
    Submodule.span K ((fun j ↦ w j) '' { j : n | Bᵀ *ᵥ w j = 0 }) ≤
      uncontrollableSubspace A B N := by
  rw [uncontrollableSubspace_def, Submodule.span_le]
  rintro _ ⟨j, hjB : Bᵀ *ᵥ w j = 0, rfl⟩
  refine Submodule.subset_span ⟨lam j, 1, ?_, ?_⟩
  · rw [pow_one, sub_mulVec, smul_mulVec, one_mulVec, hw j, sub_self]
  · rw [vecMul_horizonControllabilityMatrix_eq_zero_iff,
      transpose_horizonControllabilityMatrix_mulVec_eq_zero_iff]
    intro k _
    rw [← mulVec_mulVec, transpose_pow_mulVec_of_eigenvector (hw j) k, mulVec_smul, hjB, smul_zero]

private lemma mulVec_finset_sum {ι α β : Type*} [Fintype β] (M : Matrix α β K) (s : Finset ι)
    (g : ι → β → K) :
    M *ᵥ (∑ j ∈ s, g j) = ∑ j ∈ s, M *ᵥ g j := by
  simpa only [mulVecLin_apply] using map_sum M.mulVecLin g s

private lemma repr_eq_zero_of_mem_ker_transpose_of_distinct
    {A : Matrix n n K} {B : Matrix n m K} {N : ℕ} {w : Module.Basis n K (n → K)} {lam : n → K}
    (hw : ∀ j : n, Aᵀ *ᵥ w j = lam j • w j) (hlam : Function.Injective lam)
    (hN : Fintype.card n ≤ N) {y : n → K}
    (hy : y ∈ LinearMap.ker (horizonControllabilityMatrix A B N)ᵀ.mulVecLin) {j₀ : n}
    (hb : Bᵀ *ᵥ w j₀ ≠ 0) :
    w.repr y j₀ = 0 := by
  obtain ⟨ℓ, hℓ⟩ : ∃ ℓ : m, (Bᵀ *ᵥ w j₀) ℓ ≠ 0 := Function.ne_iff.mp hb
  let γ : n → K := fun j ↦ w.repr y j * (Bᵀ *ᵥ w j) ℓ
  let e : Fin (Fintype.card n) ≃ n := (Fintype.equivFin n).symm
  have hvan : (γ ∘ e) ᵥ* Matrix.vandermonde (lam ∘ e) = 0 := by
    ext i
    have hiN : (i : ℕ) < N := lt_of_lt_of_le i.isLt hN
    have hyk : (Bᵀ * Aᵀ ^ (i : ℕ)) *ᵥ y = 0 :=
      (transpose_horizonControllabilityMatrix_mulVec_eq_zero_iff.mp (LinearMap.mem_ker.mp hy))
        (i : ℕ) hiN
    have hsum_y : y = ∑ j : n, w.repr y j • w j := (w.sum_repr y).symm
    have hcoord := congrFun hyk ℓ
    rw [hsum_y, mulVec_finset_sum] at hcoord
    simp only [Finset.sum_apply, Pi.zero_apply, mulVec_smul, ← mulVec_mulVec,
      transpose_pow_mulVec_of_eigenvector (hw _), Pi.smul_apply, smul_eq_mul] at hcoord
    have hsum_n : ∑ j : n, γ j * lam j ^ (i : ℕ) = 0 := by
      rw [← hcoord]
      exact Finset.sum_congr rfl fun j _ ↦ by dsimp only [γ]; ring
    rw [Matrix.vecMul, dotProduct, Pi.zero_apply]
    simpa only [Matrix.vandermonde_apply, Function.comp_apply] using
      (Equiv.sum_comp e (fun j ↦ γ j * lam j ^ (i : ℕ))).trans hsum_n
  have hdet : (Matrix.vandermonde (lam ∘ e)).det ≠ 0 := by
    rw [Matrix.det_vandermonde]
    refine Finset.prod_ne_zero_iff.mpr fun r _ ↦ Finset.prod_ne_zero_iff.mpr fun s hs ↦ ?_
    exact sub_ne_zero.mpr fun heq ↦ (Finset.mem_Ioi.mp hs).ne' ((hlam.comp e.injective) heq)
  have hγ0 : γ ∘ e = 0 := Matrix.eq_zero_of_vecMul_eq_zero hdet hvan
  have hj₀ : γ j₀ = 0 := by
    simpa only [Function.comp_apply, e.apply_symm_apply, Pi.zero_apply] using
      congrFun hγ0 (e.symm j₀)
  exact (mul_eq_zero.mp hj₀).resolve_right hℓ

/-- **Vandermonde eigenbasis characterization of the transpose nullspace**: over any field $K$ at
horizon $N \ge |n|$, if $w$ is a basis of $K^n$ consisting of left eigenvectors of $A$ with
pairwise distinct eigenvalues $\lambda_j$, then $\ker(\boldsymbol{\mathcal{C}}_N(A, B)^\top)$ is
spanned by $\{w_j \mid B^\top w_j = 0\}$. -/
theorem ker_transpose_eq_span_uncontrollable_eigenbasis
    {A : Matrix n n K} {B : Matrix n m K} {N : ℕ} {w : Module.Basis n K (n → K)} {lam : n → K}
    (hw : ∀ j : n, Aᵀ *ᵥ w j = lam j • w j) (hlam : Function.Injective lam)
    (hN : Fintype.card n ≤ N) :
    LinearMap.ker (horizonControllabilityMatrix A B N)ᵀ.mulVecLin =
      Submodule.span K ((fun j ↦ w j) '' { j : n | Bᵀ *ᵥ w j = 0 }) := by
  refine le_antisymm (fun y hy ↦ ?_)
    ((span_uncontrollable_eigenbasis_le_uncontrollableSubspace hw).trans
      (uncontrollableSubspace_le_ker_transpose A B N))
  rw [← w.sum_repr y]
  refine Submodule.sum_mem _ fun j _ ↦ ?_
  by_cases hj : Bᵀ *ᵥ w j = 0
  · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, hj, rfl⟩)
  · rw [repr_eq_zero_of_mem_ker_transpose_of_distinct hw hlam hN hy hj, zero_smul]
    exact zero_mem _

/-- **Vandermonde eigenbasis characterization of `Matrix.uncontrollableSubspace`**: over any field
$K$ at horizon $N \ge |n|$, if $w$ is a left-eigenvector basis of $A$ with pairwise distinct
eigenvalues $\lambda_j$, then `Matrix.uncontrollableSubspace A B N` equals
$\mathrm{span}\{w_j \mid B^\top w_j = 0\}$. -/
theorem uncontrollableSubspace_eq_span_uncontrollable_eigenbasis
    {A : Matrix n n K} {B : Matrix n m K} {N : ℕ} {w : Module.Basis n K (n → K)} {lam : n → K}
    (hw : ∀ j : n, Aᵀ *ᵥ w j = lam j • w j) (hlam : Function.Injective lam)
    (hN : Fintype.card n ≤ N) :
    uncontrollableSubspace A B N =
      Submodule.span K ((fun j ↦ w j) '' { j : n | Bᵀ *ᵥ w j = 0 }) :=
  le_antisymm
    ((uncontrollableSubspace_le_ker_transpose A B N).trans
      (ker_transpose_eq_span_uncontrollable_eigenbasis hw hlam hN).le)
    (span_uncontrollable_eigenbasis_le_uncontrollableSubspace hw)

/-- **Diagonalizable distinct-eigenvalue MECP infeasibility characterization**: over any field $K$
at horizon $N \ge |n|$, if $w$ is a left-eigenvector basis of $A$ with pairwise distinct eigenvalues
$\lambda_j$, then the $N$-step MECP for $\Delta x$ is infeasible if and only if there exist scalars
$\alpha : n \to K$ vanishing on all actuated modes ($B^\top w_j \neq 0 \Rightarrow \alpha_j = 0$)
such that $\sum_j \alpha_j w_j \neq 0$ and $(\sum_j \alpha_j w_j) \cdot \Delta x \neq 0$. -/
theorem not_isMECPFeasible_iff_exists_sum_uncontrollable_eigenbasis [Fintype m]
    {A : Matrix n n K} {B : Matrix n m K} {N : ℕ} {Δx : n → K}
    {w : Module.Basis n K (n → K)} {lam : n → K}
    (hw : ∀ j : n, Aᵀ *ᵥ w j = lam j • w j) (hlam : Function.Injective lam)
    (hN : Fintype.card n ≤ N) :
    ¬ IsMECPFeasible A B N Δx ↔
      ∃ α : n → K, (∀ j : n, Bᵀ *ᵥ w j ≠ 0 → α j = 0) ∧
        (∑ j : n, α j • w j) ≠ 0 ∧ (∑ j : n, α j • w j) ⬝ᵥ Δx ≠ 0 := by
  rw [not_isMECPFeasible_iff_exists_isInfeasibilityCertificate]
  constructor
  · rintro ⟨y, hy⟩
    refine ⟨fun j ↦ w.repr y j, fun j hj ↦
      repr_eq_zero_of_mem_ker_transpose_of_distinct hw hlam hN hy.mem_ker_transpose hj, ?_, ?_⟩
    · simpa only [w.sum_repr y] using hy.ne_zero
    · simpa only [w.sum_repr y] using hy.2
  · rintro ⟨α, hα, _, hdot⟩
    refine ⟨∑ j : n, α j • w j, isInfeasibilityCertificate_iff.mpr ⟨?_, hdot⟩⟩
    rw [← mulVecLin_apply, ← LinearMap.mem_ker,
      ker_transpose_eq_span_uncontrollable_eigenbasis hw hlam hN]
    refine Submodule.sum_mem _ fun j _ ↦ ?_
    by_cases hj : Bᵀ *ᵥ w j = 0
    · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, hj, rfl⟩)
    · rw [hα j hj, zero_smul]
      exact zero_mem _

end DiagonalizableDistinctEigenvalues

/-! ### 6. Three-state oscillatory real-scalar benchmark -/

section OscillatoryCounterexample

/-- Three-state real transition matrix $\mathrm{blkdiag}(1, \begin{bsmallmatrix} 0 & -1 \\ 1 & 0
\end{bsmallmatrix})$ with an unactuated oscillatory block whose eigenvalues $\pm i$ do not lie in
$\mathbb{R}$. -/
def oscillatoryCounterexampleA : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦ match i, j with | 0, 0 => 1 | 1, 2 => -1 | 2, 1 => 1 | _, _ => 0
/-- Definitional formula for `Matrix.oscillatoryCounterexampleA`. -/
theorem oscillatoryCounterexampleA_def :
    oscillatoryCounterexampleA =
      Matrix.of fun i j ↦ match i, j with | 0, 0 => 1 | 1, 2 => -1 | 2, 1 => 1 | _, _ => 0 := rfl
/-- Entrywise evaluation of `Matrix.oscillatoryCounterexampleA`. -/
@[simp, grind =] lemma oscillatoryCounterexampleA_apply (i j : Fin 3) :
    oscillatoryCounterexampleA i j =
      match i, j with | 0, 0 => 1 | 1, 2 => -1 | 2, 1 => 1 | _, _ => 0 := rfl

/-- Single-input actuation matrix $[1, 0, 0]^\top$ actuating only the first state of
`Matrix.oscillatoryCounterexampleA`. -/
def oscillatoryCounterexampleB : Matrix (Fin 3) (Fin 1) ℝ :=
  Matrix.of fun i _ ↦ if i = 0 then 1 else 0
/-- Definitional formula for `Matrix.oscillatoryCounterexampleB`. -/
theorem oscillatoryCounterexampleB_def :
    oscillatoryCounterexampleB =
      Matrix.of fun (i : Fin 3) (_ : Fin 1) ↦ if i = 0 then 1 else 0 := rfl
/-- Entrywise evaluation of `Matrix.oscillatoryCounterexampleB`. -/
@[simp, grind =] lemma oscillatoryCounterexampleB_apply (i : Fin 3) (j : Fin 1) :
    oscillatoryCounterexampleB i j = if i = 0 then 1 else 0 := rfl

/-- Target displacement $\Delta x = [0, 1, 0]^\top$ exciting the unactuated oscillatory plane. -/
def oscillatoryCounterexampleDeltaX : Fin 3 → ℝ := ![0, 1, 0]
/-- Definitional formula for `Matrix.oscillatoryCounterexampleDeltaX`. -/
theorem oscillatoryCounterexampleDeltaX_def :
    oscillatoryCounterexampleDeltaX = (![0, 1, 0] : Fin 3 → ℝ) := rfl
/-- Coordinate evaluation of `Matrix.oscillatoryCounterexampleDeltaX`. -/
@[simp, grind =] lemma oscillatoryCounterexampleDeltaX_apply (i : Fin 3) :
    oscillatoryCounterexampleDeltaX i = (![0, 1, 0] : Fin 3 → ℝ) i := rfl

private lemma oscillatoryCounterexampleA_pow_mul_B :
    ∀ k : ℕ, oscillatoryCounterexampleA ^ k * oscillatoryCounterexampleB =
      oscillatoryCounterexampleB
  | 0 => Matrix.one_mul _
  | k + 1 => by
    rw [pow_succ', Matrix.mul_assoc, oscillatoryCounterexampleA_pow_mul_B k]
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply]

private lemma oscillatoryCounterexample_transpose_mulVec_eq_zero_iff (y : Fin 3 → ℝ) :
    (horizonControllabilityMatrix oscillatoryCounterexampleA oscillatoryCounterexampleB 3)ᵀ *ᵥ y =
      0 ↔ y 0 = 0 := by
  refine ⟨fun hy ↦ ?_, fun hy0 ↦ ?_⟩
  · simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_three, oscillatoryCounterexampleA_pow_mul_B]
      using congrFun hy (0, 0)
  · ext p; simp [Matrix.mulVec, dotProduct, oscillatoryCounterexampleA_pow_mul_B, hy0]

private lemma not_isPBHUncontrollableMode_oscillatoryCounterexample (lam : ℝ) :
    ¬ IsPBHUncontrollableMode oscillatoryCounterexampleA oscillatoryCounterexampleB lam := by
  rintro ⟨w, hw⟩
  rcases isPBHUncontrollableVec_iff.mp hw with ⟨hw_ne, hAw, hBw⟩
  have hw0 : w 0 = 0 := by
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_three] using congrFun hBw 0
  have h1 : w 2 = lam * w 1 := by
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_three, hw0] using congrFun hAw 1
  have h2 : -w 1 = lam * w 2 := by
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_three, hw0] using congrFun hAw 2
  have hw1 : w 1 = 0 := by
    have hsq : (lam ^ 2 + 1) * w 1 = 0 := by linear_combination -h2 - lam * h1
    exact (mul_eq_zero.mp hsq).resolve_left (by positivity)
  have hw2 : w 2 = 0 := by rw [h1, hw1, mul_zero]
  exact hw_ne (funext fun i ↦ by fin_cases i; exacts [hw0, hw1, hw2])

/-- **Real-scalar oscillatory discrepancy benchmark**: on `Fin 3`, the nonzero-input pair
`(oscillatoryCounterexampleA, oscillatoryCounterexampleB)` with target
`oscillatoryCounterexampleDeltaX` is MECP-infeasible at horizon $3$ and has a two-dimensional
transpose nullspace $\ker(\boldsymbol{\mathcal{C}}_3^\top)$, whereas the strictly real
generalized-eigenvector span `Matrix.uncontrollableSubspace` over $\mathbb{R}$ is `⊥`, so
$\ker(\boldsymbol{\mathcal{C}}_3^\top) \neq \bm{\mathcal{V}}_{\mathrm{unc}}$ over $\mathbb{R}$
alone (prior to taking real and imaginary parts of complex modes in
`Matrix.realUncontrollableModeSubspace`). -/
theorem oscillatoryCounterexample_discrepancy :
    oscillatoryCounterexampleB ≠ 0 ∧
    ¬ IsMECPFeasible oscillatoryCounterexampleA oscillatoryCounterexampleB 3
      oscillatoryCounterexampleDeltaX ∧
    Module.finrank ℝ
      (LinearMap.ker
        (horizonControllabilityMatrix oscillatoryCounterexampleA
          oscillatoryCounterexampleB 3)ᵀ.mulVecLin) = 2 ∧
    uncontrollableSubspace oscillatoryCounterexampleA oscillatoryCounterexampleB 3 = ⊥ ∧
    LinearMap.ker
      (horizonControllabilityMatrix oscillatoryCounterexampleA
        oscillatoryCounterexampleB 3)ᵀ.mulVecLin ≠
      uncontrollableSubspace oscillatoryCounterexampleA oscillatoryCounterexampleB 3 := by
  have hB_ne : oscillatoryCounterexampleB ≠ 0 := fun h ↦ by
    have h00 := congrFun (congrFun h 0) 0; norm_num at h00
  have hcert : IsInfeasibilityCertificate oscillatoryCounterexampleA oscillatoryCounterexampleB 3
      oscillatoryCounterexampleDeltaX (![0, 1, 0]) := by
    rw [isInfeasibilityCertificate_iff, oscillatoryCounterexample_transpose_mulVec_eq_zero_iff]
    simp [dotProduct, Fin.sum_univ_three]
  let K3 : Submodule ℝ (Fin 3 → ℝ) :=
    LinearMap.ker
      (horizonControllabilityMatrix oscillatoryCounterexampleA
        oscillatoryCounterexampleB 3)ᵀ.mulVecLin
  let e : (Fin 2 → ℝ) ≃ₗ[ℝ] K3 :=
    { toFun := fun u ↦ ⟨![0, u 0, u 1],
        LinearMap.mem_ker.mpr ((oscillatoryCounterexample_transpose_mulVec_eq_zero_iff _).mpr rfl)⟩
      map_add' := fun u v ↦ Subtype.ext (funext fun i ↦ by fin_cases i <;> simp)
      map_smul' := fun c u ↦ Subtype.ext (funext fun i ↦ by fin_cases i <;> simp)
      invFun := fun y ↦ ![y.1 1, y.1 2]
      left_inv := fun u ↦ funext fun j ↦ by fin_cases j <;> simp
      right_inv := fun y ↦ Subtype.ext (funext fun i ↦ by
        have hy0 : y.1 0 = 0 :=
          (oscillatoryCounterexample_transpose_mulVec_eq_zero_iff y.1).mp (LinearMap.mem_ker.mp y.2)
        fin_cases i <;> simp [hy0]) }
  have hfinrank : Module.finrank ℝ K3 = 2 := by rw [← e.finrank_eq, Module.finrank_fin_fun]
  have hunc_bot :
      uncontrollableSubspace oscillatoryCounterexampleA oscillatoryCounterexampleB 3 = ⊥ := by
    rw [uncontrollableSubspace_def, Submodule.span_eq_bot]
    rintro v ⟨lam, k, hpow, hker⟩; by_contra hv_ne
    exact not_isPBHUncontrollableMode_oscillatoryCounterexample lam
      (isPBHUncontrollableMode_of_mem_uncontrollableGenEigVecSet
        (by decide : Fintype.card (Fin 3) ≤ 3) hv_ne hpow hker)
  have hne_sub : K3 ≠
      uncontrollableSubspace oscillatoryCounterexampleA oscillatoryCounterexampleB 3 := by
    intro heq; rw [heq, hunc_bot, finrank_bot] at hfinrank; omega
  exact ⟨hB_ne, hcert.not_isMECPFeasible, hfinrank, hunc_bot, hne_sub⟩

end OscillatoryCounterexample

end Papers.arxiv_2606_15181
