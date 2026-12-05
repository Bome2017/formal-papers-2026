module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xi Wang, Parastoo Sadeghi, Guodong Shi,
   "How Entanglement Reshapes the Geometry of Quantum Differential Privacy", arXiv:2601.19126
   (v2), https://arxiv.org/abs/2601.19126. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2601_19126.MatrixBounds
public import TauCeti.Analysis.CStarAlgebra.MatrixOrder

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.Matrix.Kronecker
import TauCeti.Analysis.CStarAlgebra.CStarMatrix
import TauCeti.Analysis.Matrix.Eigenvalues.Basic

/-!
# Optimal Privacy Budget Characterization (Theorem 2)

Formalization of Section 1, Section 2.2, Section 3.1, and Appendix C of `arXiv:2601.19126v2`:

1. **Heisenberg dual and spectral decomposition for product channels**:
   `localMeasProb_kronecker_eq_privacyEnergy` and `localMeasEventProb_kronecker_decomp`
   (Equation `\label{eq:app2-sum-tr}`).
2. **Optimal privacy budget characterization (Theorem 2)**:
   `isECLMQLDP_of_optimalPrivacyRatio_le`, `optimalPrivacyRatio_le_of_isECLMQLDP`, and
   `optimalPrivacyBudget_eq_sInf_isECLMQLDP`, proving that a product mechanism
   $\mathcal{E} = \mathcal{E}_A \otimes \mathcal{E}_B$ satisfies
   $\mathrm{ECLM}\text{-}\varepsilon\text{-QLDP}$ on $\mathbb{H}_s$ if and only if
   $\varepsilon \ge \varepsilon^*(s)$ with
   $$\varepsilon^*(s) = \log \sup_{\ket{\phi_a}, \ket{\phi_b}}
     \frac{J_{\max}(\mathcal{K}_\phi, s)}{J_{\min}(\mathcal{K}_\phi, s)}.$$

## Main declarations

- `localMeasProb_kronecker_eq_privacyEnergy`, `localMeasEventProb_kronecker_decomp`: Heisenberg
  dual and spectral expansion of local measurement probabilities.
- `privacyEnergy_inducedObsAB_le_one`, `one_le_optimalPrivacyRatio`: uniform upper and lower
  bounds on privacy energies and optimal privacy ratios.
- `isECLMQLDP_of_optimalPrivacyRatio_le`, `optimalPrivacyRatio_le_of_isECLMQLDP`,
  `isECLMQLDP_of_optimalPrivacyBudget_le`, `optimalPrivacyBudget_le_of_isECLMQLDP`,
  `isECLMQLDP_iff_optimalPrivacyBudget_le`, `optimalPrivacyBudget_eq_sInf_isECLMQLDP`,
  `exists_isECLMQLDP_nontrivial_witness`: Theorem 2.
- `IsQLDPOn.isLocalQLDPOn`: general `ε`-QLDP (Definition 1) implies local-measurement `ε`-QLDP
  (Definition 3) on the same state domain.

## Source correspondence

From `main.tex` (`arXiv:2601.19126v2`):
- Section 1 (`Definition 1`, `main.tex:94-102`) & Section 2.2 (`Definition 3`,
  `main.tex:296-305`): `IsQLDPOn.isLocalQLDPOn`.
- Section 3.1 (`\label{thm:ldp-characterization}`, `main.tex:342-351`) &
  Appendix C (`\label{eq:app2-sum-tr}`, `main.tex:831-913`):
  `localMeasProb_kronecker_eq_privacyEnergy`, `localMeasEventProb_kronecker_decomp`,
  `isECLMQLDP_of_optimalPrivacyRatio_le`, `optimalPrivacyRatio_le_of_isECLMQLDP`,
  `isECLMQLDP_of_optimalPrivacyBudget_le`, `optimalPrivacyBudget_le_of_isECLMQLDP`,
  `isECLMQLDP_iff_optimalPrivacyBudget_le`, `optimalPrivacyBudget_eq_sInf_isECLMQLDP`.

## Formalization Notes

None.
-/

public section

noncomputable section

open scoped CStarAlgebra ComplexOrder InnerProductSpace Kronecker Matrix MatrixOrder

namespace Papers.arxiv_2601_19126

private lemma cp_map_nonneg {n m : Type*} [Fintype n] [Fintype m]
    (φ : CStarMatrix n n ℂ →CP CStarMatrix m m ℂ) {X : CStarMatrix n n ℂ} (hX : 0 ≤ X) :
    0 ≤ φ X := by
  obtain ⟨K, hK⟩ := φ.exists_schrodingerKraus
  rw [hK X, CStarMatrix.nonneg_iff_posSemidef]
  have hX' : (CStarMatrix.ofMatrix.symm X).PosSemidef :=
    CStarMatrix.nonneg_iff_posSemidef.mp hX
  have heq : CStarMatrix.ofMatrix.symm (∑ s, K s * X * (K s).conjTranspose) =
      ∑ s, CStarMatrix.ofMatrix.symm (K s) * CStarMatrix.ofMatrix.symm X *
        (CStarMatrix.ofMatrix.symm (K s)).conjTranspose := by
    ext i j; rfl
  rw [heq]
  exact Matrix.posSemidef_sum _ fun s _ ↦
    hX'.mul_mul_conjTranspose_same (CStarMatrix.ofMatrix.symm (K s))

private lemma cstar_trace_sub {n : Type*} [Fintype n] (A B : CStarMatrix n n ℂ) :
    CStarMatrix.trace (A - B) = CStarMatrix.trace A - CStarMatrix.trace B := by
  simp only [CStarMatrix.trace_def]
  exact Matrix.trace_sub _ _

private lemma cstar_trace_smul {n : Type*} [Fintype n] (c : ℂ) (A : CStarMatrix n n ℂ) :
    CStarMatrix.trace (c • A) = c * CStarMatrix.trace A := by
  simp only [CStarMatrix.trace_def]
  exact Matrix.trace_smul c (CStarMatrix.ofMatrix.symm A)

private lemma cstar_trace_sum {n ι : Type*} [Fintype n] (s : Finset ι) (f : ι → CStarMatrix n n ℂ) :
    CStarMatrix.trace (∑ i ∈ s, f i) = ∑ i ∈ s, CStarMatrix.trace (f i) := by
  simp only [CStarMatrix.trace_def]
  exact Matrix.trace_sum _ _

private lemma cstar_trace_real_smul {n : Type*} [Fintype n] (r : ℝ) (A : CStarMatrix n n ℂ) :
    CStarMatrix.trace (r • A) = (r : ℂ) * CStarMatrix.trace A := by
  have h : CStarMatrix.ofMatrix.symm (r • A) = (r : ℂ) • CStarMatrix.ofMatrix.symm A := by
    ext i j; simp [Algebra.smul_def]
  simp only [CStarMatrix.trace_def, h]
  exact Matrix.trace_smul (r : ℂ) _

private lemma cstar_ofMatrix_kronecker_mul {n₁ k₁ m₁ n₂ k₂ m₂ : Type*}
    [Fintype k₁] [Fintype k₂]
    (A₁ : Matrix n₁ k₁ ℂ) (B₁ : Matrix k₁ m₁ ℂ)
    (A₂ : Matrix n₂ k₂ ℂ) (B₂ : Matrix k₂ m₂ ℂ) :
    CStarMatrix.ofMatrix (A₁ ⊗ₖ A₂) * CStarMatrix.ofMatrix (B₁ ⊗ₖ B₂) =
      CStarMatrix.ofMatrix ((A₁ * B₁) ⊗ₖ (A₂ * B₂)) := by
  ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
  change ((A₁ ⊗ₖ A₂) * (B₁ ⊗ₖ B₂)) (i₁, i₂) (j₁, j₂) = ((A₁ * B₁) ⊗ₖ (A₂ * B₂)) (i₁, i₂) (j₁, j₂)
  simp only [Matrix.mul_apply, Matrix.kroneckerMap_apply, Fintype.sum_prod_type,
    Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r₁ _ ↦ Finset.sum_congr rfl fun r₂ _ ↦ by ring

/-! ### Heisenberg Dual and Spectral Expansion of Local Measurements -/

section HeisenbergDual

private lemma kronecker_dual_ofMatrix_kronecker {n₁ k₁ n₂ k₂ : Type*}
    [Fintype n₁] [Fintype k₁] [Fintype n₂] [Fintype k₂]
    (Φ₁ : CStarMatrix n₁ n₁ ℂ →CP CStarMatrix k₁ k₁ ℂ)
    (Φ₂ : CStarMatrix n₂ n₂ ℂ →CP CStarMatrix k₂ k₂ ℂ)
    (B₁ : CStarMatrix k₁ k₁ ℂ) (B₂ : CStarMatrix k₂ k₂ ℂ) :
    (Φ₁.kronecker Φ₂).dual
      (CStarMatrix.ofMatrix ((CStarMatrix.ofMatrix.symm B₁) ⊗ₖ (CStarMatrix.ofMatrix.symm B₂))) =
      CStarMatrix.ofMatrix
        ((CStarMatrix.ofMatrix.symm (Φ₁.dual B₁)) ⊗ₖ (CStarMatrix.ofMatrix.symm (Φ₂.dual B₂))) := by
  classical
  refine CStarMatrix.ext_iff_trace_mul_right.mpr fun X ↦ ?_
  have hX_expand :
      X = ∑ p : n₁ × n₂, ∑ q : n₁ × n₂,
        X p q • CStarMatrix.ofMatrix
          (Matrix.single p.1 q.1 (1 : ℂ) ⊗ₖ Matrix.single p.2 q.2 (1 : ℂ)) := by
    ext a b
    simp only [Fintype.sum_prod_type, CStarMatrix.sum_apply, CStarMatrix.smul_apply,
      CStarMatrix.ofMatrix_apply, Matrix.kroneckerMap_apply, Matrix.single_apply,
      smul_eq_mul]
    simp [ite_and]
  rw [hX_expand]
  simp only [Finset.mul_sum, CStarMatrix.mul_smul, cstar_trace_sum, cstar_trace_smul]
  refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_
  congr 1
  set A₁ : Matrix n₁ n₁ ℂ := Matrix.single p.1 q.1 1
  set A₂ : Matrix n₂ n₂ ℂ := Matrix.single p.2 q.2 1
  have hL :
      CStarMatrix.trace
        ((Φ₁.kronecker Φ₂).dual
          (CStarMatrix.ofMatrix
            ((CStarMatrix.ofMatrix.symm B₁) ⊗ₖ (CStarMatrix.ofMatrix.symm B₂))) *
          CStarMatrix.ofMatrix (A₁ ⊗ₖ A₂)) =
        CStarMatrix.trace (B₁ * Φ₁ (CStarMatrix.ofMatrix A₁)) *
          CStarMatrix.trace (B₂ * Φ₂ (CStarMatrix.ofMatrix A₂)) := by
    rw [CStarMatrix.trace_mul_comm,
      CompletelyPositiveMap.trace_mul_dual (Φ₁.kronecker Φ₂)
        (CStarMatrix.ofMatrix (A₁ ⊗ₖ A₂))
        (CStarMatrix.ofMatrix ((CStarMatrix.ofMatrix.symm B₁) ⊗ₖ (CStarMatrix.ofMatrix.symm B₂))),
      CompletelyPositiveMap.kronecker_ofMatrix_kronecker,
      CStarMatrix.trace_mul_comm, cstar_ofMatrix_kronecker_mul,
      CStarMatrix.trace_ofMatrix, Matrix.trace_kronecker]
    rfl
  have hR :
      CStarMatrix.trace
        (CStarMatrix.ofMatrix
          ((CStarMatrix.ofMatrix.symm (Φ₁.dual B₁)) ⊗ₖ (CStarMatrix.ofMatrix.symm (Φ₂.dual B₂))) *
          CStarMatrix.ofMatrix (A₁ ⊗ₖ A₂)) =
        CStarMatrix.trace (B₁ * Φ₁ (CStarMatrix.ofMatrix A₁)) *
          CStarMatrix.trace (B₂ * Φ₂ (CStarMatrix.ofMatrix A₂)) := by
    rw [cstar_ofMatrix_kronecker_mul, CStarMatrix.trace_ofMatrix, Matrix.trace_kronecker]
    have ht1 :
        ((CStarMatrix.ofMatrix.symm (Φ₁.dual B₁)) * A₁).trace =
          CStarMatrix.trace (B₁ * Φ₁ (CStarMatrix.ofMatrix A₁)) :=
      (CStarMatrix.trace_mul_comm (Φ₁.dual B₁) (CStarMatrix.ofMatrix A₁)).trans
        ((CompletelyPositiveMap.trace_mul_dual Φ₁ (CStarMatrix.ofMatrix A₁) B₁).trans
          (CStarMatrix.trace_mul_comm _ _))
    have ht2 :
        ((CStarMatrix.ofMatrix.symm (Φ₂.dual B₂)) * A₂).trace =
          CStarMatrix.trace (B₂ * Φ₂ (CStarMatrix.ofMatrix A₂)) :=
      (CStarMatrix.trace_mul_comm (Φ₂.dual B₂) (CStarMatrix.ofMatrix A₂)).trans
        ((CompletelyPositiveMap.trace_mul_dual Φ₂ (CStarMatrix.ofMatrix A₂) B₂).trans
          (CStarMatrix.trace_mul_comm _ _))
    rw [ht1, ht2]
  exact hL.trans hR.symm

/-- Heisenberg-picture representation of local measurement probabilities under a product channel
`ℰA.kronecker ℰB`:
`Pr[(a, b) | (ℰ_A ⊗ ℰ_B)(|ψ⟩⟨ψ|)] = ⟨ψ| (ℰ_A†(M_a) ⊗ ℰ_B†(M_b)) |ψ⟩`. -/
theorem localMeasProb_kronecker_eq_privacyEnergy {ιA ιB OA OB : Type*}
    [Fintype ιA] [DecidableEq ιA] [Fintype ιB] [DecidableEq ιB] [Fintype OA] [Fintype OB]
    (ℰA : QuantumInformation.QuantumChannel ιA ιA)
    (ℰB : QuantumInformation.QuantumChannel ιB ιB)
    (M : LocalMeasurement ιA ιB OA OB) (ψ : ιA × ιB → ℂ) (ab : OA × OB) :
    localMeasProb (ℰA.kronecker ℰB) M ψ ab =
      privacyEnergy
        (CStarMatrix.ofMatrix
          ((CStarMatrix.ofMatrix.symm (ℰA.toCP.dual (M.1 ab.1))) ⊗ₖ
            (CStarMatrix.ofMatrix.symm (ℰB.toCP.dual (M.2 ab.2))))) ψ := by
  have h1 :
      CStarMatrix.trace (localMeasOp M ab * (ℰA.kronecker ℰB) (CStarMatrix.pureState ψ)) =
        CStarMatrix.trace
          (CStarMatrix.pureState ψ * (ℰA.kronecker ℰB).toCP.dual (localMeasOp M ab)) := by
    rw [CStarMatrix.trace_mul_comm,
      CompletelyPositiveMap.trace_mul_dual (ℰA.kronecker ℰB).toCP (CStarMatrix.pureState ψ)
        (localMeasOp M ab)]
    rfl
  dsimp only [localMeasProb_def, privacyEnergy_def]
  congr 1
  refine h1.trans ?_
  congr 1
  rw [QuantumInformation.QuantumChannel.toCP_kronecker, localMeasOp_def,
    kronecker_dual_ofMatrix_kronecker]

/-- Orthonormal eigenvector `j` of a Hermitian matrix `A : Matrix (Fin N) (Fin N) ℂ`, ordered
consistently with `sortedEigvals A hA`. -/
def hermEigvec {N : ℕ} {A : Matrix (Fin N) (Fin N) ℂ} (hA : A.IsHermitian) (j : Fin N) :
    Fin N → ℂ :=
  ((Matrix.isSymmetric_toEuclideanLin_iff.mpr hA).eigenvectorBasis finrank_euclideanSpace
    (Fin.cast (Fintype.card_fin N).symm j)).ofLp

theorem isUnitVec_hermEigvec {N : ℕ}
    {A : Matrix (Fin N) (Fin N) ℂ} (hA : A.IsHermitian) (j : Fin N) :
    IsUnitVec (hermEigvec hA j) := by
  let b := ((Matrix.isSymmetric_toEuclideanLin_iff.mpr hA).eigenvectorBasis
    finrank_euclideanSpace).reindex (finCongr (Fintype.card_fin N))
  have horth := b.orthonormal.1 j
  rw [EuclideanSpace.norm_eq, Real.sqrt_eq_one] at horth
  rw [isUnitVec_iff]
  refine Eq.trans ?_ horth
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [← Complex.normSq_eq_norm_sq]
  simp only [b, hermEigvec, OrthonormalBasis.reindex_apply, finCongr_symm, finCongr_apply]

theorem mulVec_hermEigvec {N : ℕ}
    {A : Matrix (Fin N) (Fin N) ℂ} (hA : A.IsHermitian) (j : Fin N) :
    A.mulVec (hermEigvec hA j) = (sortedEigvals A hA j : ℂ) • hermEigvec hA j := by
  have h := (Matrix.isSymmetric_toEuclideanLin_iff.mpr hA).apply_eigenvectorBasis
    finrank_euclideanSpace (Fin.cast (Fintype.card_fin N).symm j)
  have h' := congr_arg (fun v ↦ v.ofLp) h
  simp only [hermEigvec, sortedEigvals, Matrix.IsHermitian.eigenvalues₀,
    Matrix.toLpLin_apply] at h' ⊢
  exact h'

theorem orthonormal_hermEigvec {N : ℕ}
    {A : Matrix (Fin N) (Fin N) ℂ} (hA : A.IsHermitian) (j k : Fin N) :
    ∑ r : Fin N, star (hermEigvec hA j r) * hermEigvec hA k r = if j = k then 1 else 0 := by
  let b := ((Matrix.isSymmetric_toEuclideanLin_iff.mpr hA).eigenvectorBasis
    finrank_euclideanSpace).reindex (finCongr (Fintype.card_fin N))
  have horth := orthonormal_iff_ite.mp b.orthonormal j k
  rw [PiLp.inner_apply] at horth
  simp only [b, hermEigvec, OrthonormalBasis.reindex_apply, finCongr_symm, finCongr_apply,
    RCLike.inner_apply] at horth ⊢
  rw [← horth]
  refine Finset.sum_congr rfl fun r _ ↦ mul_comm _ _

private lemma spectral_decomp_cstarMatrix {N : ℕ} (X : CStarMatrix (Fin N) (Fin N) ℂ)
    (hX : (CStarMatrix.ofMatrix.symm X).IsHermitian) :
    X = ∑ j : Fin N,
      (sortedEigvals (CStarMatrix.ofMatrix.symm X) hX j : ℂ) •
        CStarMatrix.pureState (hermEigvec hX j) := by
  set A : Matrix (Fin N) (Fin N) ℂ := CStarMatrix.ofMatrix.symm X
  set R : Matrix (Fin N) (Fin N) ℂ :=
    fun r c ↦ ∑ j : Fin N, (sortedEigvals A hX j : ℂ) *
      (hermEigvec hX j r * star (hermEigvec hX j c))
  suffices hAR : A = R by
    ext p q
    have hpq := congr_fun (congr_fun hAR p) q
    change A p q = _
    simpa [R, CStarMatrix.sum_apply, CStarMatrix.smul_apply, CStarMatrix.pureState_def,
      smul_eq_mul] using hpq
  have hmul : ∀ k : Fin N, A.mulVec (hermEigvec hX k) = R.mulVec (hermEigvec hX k) := by
    intro k
    rw [mulVec_hermEigvec]
    ext r
    simp only [R, Matrix.mulVec, dotProduct, Finset.sum_mul, Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_comm]
    have hterm (j : Fin N) :
        ∑ c : Fin N, (sortedEigvals A hX j : ℂ) * (hermEigvec hX j r * star (hermEigvec hX j c)) *
          hermEigvec hX k c =
        (sortedEigvals A hX j : ℂ) * hermEigvec hX j r * (if j = k then 1 else 0) := by
      have hfactor :
          ∑ c : Fin N, (sortedEigvals A hX j : ℂ) * (hermEigvec hX j r * star (hermEigvec hX j c)) *
            hermEigvec hX k c =
          (sortedEigvals A hX j : ℂ) * hermEigvec hX j r *
            ∑ c : Fin N, star (hermEigvec hX j c) * hermEigvec hX k c := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun c _ ↦ by ring
      rw [hfactor, orthonormal_hermEigvec]
    simp only [hterm, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  let b := ((Matrix.isSymmetric_toEuclideanLin_iff.mpr hX).eigenvectorBasis
    finrank_euclideanSpace).reindex (finCongr (Fintype.card_fin N))
  ext r c
  let e_c : EuclideanSpace ℂ (Fin N) := WithLp.toLp 2 (Pi.single c (1 : ℂ))
  have hdecomp : e_c = ∑ k : Fin N, (b.repr e_c).ofLp k • b k := (b.sum_repr e_c).symm
  have hvec : (Pi.single c (1 : ℂ) : Fin N → ℂ) =
      ∑ k : Fin N, (b.repr e_c).ofLp k • hermEigvec hX k := by
    have hof := congr_arg (fun v : EuclideanSpace ℂ (Fin N) ↦ v.ofLp) hdecomp
    simpa [e_c, b, hermEigvec, OrthonormalBasis.reindex_apply, finCongr_symm,
      finCongr_apply] using hof
  have hcol : A.mulVec (Pi.single c (1 : ℂ)) = R.mulVec (Pi.single c (1 : ℂ)) := by
    rw [hvec, Matrix.mulVec_sum, Matrix.mulVec_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Matrix.mulVec_smul, Matrix.mulVec_smul, hmul k]
  simpa [Matrix.mulVec_single] using congr_fun hcol r

/-- **Equation**: spectral decomposition of local measurement event
probabilities into rank-one induced privacy energies. -/
theorem localMeasEventProb_kronecker_decomp {N : ℕ} {OA OB : Type*} [Fintype OA] [Fintype OB]
    (ℰA : QuantumInformation.QuantumChannel (Fin N) (Fin N))
    (ℰB : QuantumInformation.QuantumChannel (Fin N) (Fin N))
    (M : LocalMeasurement (Fin N) (Fin N) OA OB)
    (ψ : Fin N × Fin N → ℂ) (T : Finset (OA × OB)) :
    let hMa (a : OA) : (CStarMatrix.ofMatrix.symm (M.1 a)).IsHermitian :=
      (CStarMatrix.nonneg_iff_posSemidef.mp (M.1.nonneg a)).1
    let hMb (b : OB) : (CStarMatrix.ofMatrix.symm (M.2 b)).IsHermitian :=
      (CStarMatrix.nonneg_iff_posSemidef.mp (M.2.nonneg b)).1
    localMeasEventProb (ℰA.kronecker ℰB) M ψ T =
      ∑ ab ∈ T, ∑ j : Fin N, ∑ k : Fin N,
        sortedEigvals (CStarMatrix.ofMatrix.symm (M.1 ab.1)) (hMa ab.1) j *
          sortedEigvals (CStarMatrix.ofMatrix.symm (M.2 ab.2)) (hMb ab.2) k *
          privacyEnergy
            (inducedObsAB ℰA ℰB (hermEigvec (hMa ab.1) j) (hermEigvec (hMb ab.2) k)) ψ := by
  intro hMa hMb
  rw [localMeasEventProb_def]
  refine Finset.sum_congr rfl fun ab _ ↦ ?_
  rw [localMeasProb_kronecker_eq_privacyEnergy]
  have hspecA := spectral_decomp_cstarMatrix (M.1 ab.1) (hMa ab.1)
  have hspecB := spectral_decomp_cstarMatrix (M.2 ab.2) (hMb ab.2)
  have hobs :
      CStarMatrix.ofMatrix
        ((CStarMatrix.ofMatrix.symm (ℰA.toCP.dual (M.1 ab.1))) ⊗ₖ
          (CStarMatrix.ofMatrix.symm (ℰB.toCP.dual (M.2 ab.2)))) =
      ∑ j : Fin N, ∑ k : Fin N,
        (sortedEigvals (CStarMatrix.ofMatrix.symm (M.1 ab.1)) (hMa ab.1) j *
          sortedEigvals (CStarMatrix.ofMatrix.symm (M.2 ab.2)) (hMb ab.2) k : ℂ) •
          inducedObsAB ℰA ℰB (hermEigvec (hMa ab.1) j) (hermEigvec (hMb ab.2) k) := by
    ext ⟨i₁, i₂⟩ ⟨r₁, r₂⟩
    have hA_entry :
        (ℰA.toCP.dual (M.1 ab.1)) i₁ r₁ =
          ∑ j : Fin N, (sortedEigvals (CStarMatrix.ofMatrix.symm (M.1 ab.1)) (hMa ab.1) j : ℂ) *
            (inducedObsA ℰA (hermEigvec (hMa ab.1) j)) i₁ r₁ := by
      have h1 := congr_arg (fun Z : CStarMatrix (Fin N) (Fin N) ℂ ↦ (ℰA.toCP.dual Z) i₁ r₁) hspecA
      simpa only [map_sum, map_smul, CStarMatrix.sum_apply, CStarMatrix.smul_apply,
        smul_eq_mul, inducedObsA_def] using h1
    have hB_entry :
        (ℰB.toCP.dual (M.2 ab.2)) i₂ r₂ =
          ∑ k : Fin N, (sortedEigvals (CStarMatrix.ofMatrix.symm (M.2 ab.2)) (hMb ab.2) k : ℂ) *
            (inducedObsB ℰB (hermEigvec (hMb ab.2) k)) i₂ r₂ := by
      have h1 := congr_arg (fun Z : CStarMatrix (Fin N) (Fin N) ℂ ↦ (ℰB.toCP.dual Z) i₂ r₂) hspecB
      simpa only [map_sum, map_smul, CStarMatrix.sum_apply, CStarMatrix.smul_apply,
        smul_eq_mul, inducedObsB_def] using h1
    simp only [CStarMatrix.sum_apply, CStarMatrix.smul_apply, smul_eq_mul, inducedObsAB_def]
    change (ℰA.toCP.dual (M.1 ab.1)) i₁ r₁ * (ℰB.toCP.dual (M.2 ab.2)) i₂ r₂ =
      ∑ j : Fin N, ∑ k : Fin N,
        (sortedEigvals (CStarMatrix.ofMatrix.symm (M.1 ab.1)) (hMa ab.1) j *
          sortedEigvals (CStarMatrix.ofMatrix.symm (M.2 ab.2)) (hMb ab.2) k : ℂ) *
          ((inducedObsA ℰA (hermEigvec (hMa ab.1) j)) i₁ r₁ *
            (inducedObsB ℰB (hermEigvec (hMb ab.2) k)) i₂ r₂)
    rw [hA_entry, hB_entry, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ by ring
  rw [hobs]
  simp only [privacyEnergy_def, Finset.mul_sum, CStarMatrix.mul_smul, cstar_trace_sum,
    cstar_trace_smul, Complex.re_sum, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, mul_zero, add_zero, sub_zero]

end HeisenbergDual

/-! ### Boundedness of Privacy Energies and Theorem 2 -/

section OptimalPrivacyBudget

private lemma pureState_le_one_of_isUnitVec {N : ℕ} {v : Fin N → ℂ} (hv : IsUnitVec v) :
    CStarMatrix.pureState v ≤ 1 := by
  rw [← sub_nonneg, CStarMatrix.nonneg_iff_posSemidef]
  refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr ⟨?_, fun x ↦ ?_⟩
  · ext i j
    have hmat : CStarMatrix.ofMatrix.symm
        ((1 : CStarMatrix (Fin N) (Fin N) ℂ) - CStarMatrix.pureState v) =
        1 - Matrix.of fun a b ↦ v a * star (v b) := by
      ext a b; rfl
    rw [hmat]
    simp only [Matrix.conjTranspose_apply, Matrix.sub_apply, Matrix.one_apply, Matrix.of_apply,
      star_sub, star_mul, star_star]
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij, Ne.symm hij]
  · have hmat : CStarMatrix.ofMatrix.symm
        ((1 : CStarMatrix (Fin N) (Fin N) ℂ) - CStarMatrix.pureState v) =
        1 - Matrix.of fun i j ↦ v i * star (v j) := by
      ext i j; rfl
    rw [hmat]
    simp only [dotProduct, Matrix.mulVec, Matrix.sub_apply, Matrix.one_apply, Matrix.of_apply,
      ite_mul, one_mul, zero_mul, sub_mul, Finset.sum_sub_distrib, Finset.sum_ite_eq,
      Finset.mem_univ, ↓reduceIte, mul_sub, Finset.mul_sum, Pi.star_apply]
    have h1 :
        ∑ i : Fin N, star (x i) * x i = ((∑ i : Fin N, Complex.normSq (x i) : ℝ) : ℂ) := by
      rw [Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [mul_comm, Complex.star_def, Complex.mul_conj]
    have h2 :
        ∑ i : Fin N, ∑ j : Fin N, star (x i) * (v i * star (v j) * x j) =
          ((Complex.normSq (∑ i : Fin N, star (x i) * v i) : ℝ) : ℂ) := by
      have hprod :
          (∑ i : Fin N, star (x i) * v i) * star (∑ j : Fin N, star (x j) * v j) =
            ∑ i : Fin N, ∑ j : Fin N, star (x i) * (v i * star (v j) * x j) := by
        simp only [star_sum, star_mul, star_star, Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
      rw [← hprod, Complex.star_def, Complex.mul_conj]
    rw [h1, h2, ← Complex.ofReal_sub, Complex.nonneg_iff]
    refine ⟨sub_nonneg.mpr ?_, rfl⟩
    have hcs : ∑ i : Fin N, ‖x i‖ * ‖v i‖ ≤
        Real.sqrt (∑ i : Fin N, ‖x i‖ ^ 2) * Real.sqrt (∑ i : Fin N, ‖v i‖ ^ 2) := by
      simpa using Real.sum_mul_le_sqrt_mul_sqrt Finset.univ
        (fun i : Fin N ↦ ‖x i‖) (fun i : Fin N ↦ ‖v i‖)
    have hcs_sq : (∑ i : Fin N, ‖x i‖ * ‖v i‖) ^ 2 ≤
        (∑ i : Fin N, ‖x i‖ ^ 2) * (∑ i : Fin N, ‖v i‖ ^ 2) := by
      calc (∑ i : Fin N, ‖x i‖ * ‖v i‖) ^ 2
          ≤ (Real.sqrt (∑ i : Fin N, ‖x i‖ ^ 2) *
              Real.sqrt (∑ i : Fin N, ‖v i‖ ^ 2)) ^ 2 :=
            pow_le_pow_left₀
              (Finset.sum_nonneg fun _ _ ↦ mul_nonneg (norm_nonneg _) (norm_nonneg _)) hcs 2
        _ = (∑ i : Fin N, ‖x i‖ ^ 2) * (∑ i : Fin N, ‖v i‖ ^ 2) := by
            rw [mul_pow, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
              Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
    have hnorm_sum : ‖∑ i : Fin N, star (x i) * v i‖ ≤ ∑ i : Fin N, ‖x i‖ * ‖v i‖ := by
      calc ‖∑ i : Fin N, star (x i) * v i‖
          ≤ ∑ i : Fin N, ‖star (x i) * v i‖ := norm_sum_le _ _
        _ = ∑ i : Fin N, ‖x i‖ * ‖v i‖ := by
            refine Finset.sum_congr rfl fun i _ ↦ by rw [norm_mul, norm_star]
    calc Complex.normSq (∑ i : Fin N, star (x i) * v i)
        = ‖∑ i : Fin N, star (x i) * v i‖ ^ 2 := Complex.normSq_eq_norm_sq _
      _ ≤ (∑ i : Fin N, ‖x i‖ * ‖v i‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hnorm_sum 2
      _ ≤ (∑ i : Fin N, ‖x i‖ ^ 2) * (∑ i : Fin N, ‖v i‖ ^ 2) := hcs_sq
      _ = (∑ i : Fin N, Complex.normSq (x i)) * (∑ i : Fin N, Complex.normSq (v i)) := by
          simp_rw [← Complex.normSq_eq_norm_sq]
      _ = ∑ i : Fin N, Complex.normSq (x i) := by rw [hv, mul_one]

private lemma inducedObsA_le_one {N : ℕ}
    (ℰA : QuantumInformation.QuantumChannel (Fin N) (Fin N))
    {φA : Fin N → ℂ} (hφA : IsUnitVec φA) :
    inducedObsA ℰA φA ≤ 1 := by
  rw [inducedObsA_def, ← sub_nonneg]
  have hd : ℰA.toCP.dual 1 = 1 :=
    (QuantumInformation.isTracePreserving_iff_dual_one ℰA.toCP).mp ℰA.isTracePreserving
  rw [← hd, ← map_sub]
  exact cp_map_nonneg ℰA.toCP.dual (sub_nonneg.mpr (pureState_le_one_of_isUnitVec hφA))

private lemma inducedObsB_le_one {N : ℕ}
    (ℰB : QuantumInformation.QuantumChannel (Fin N) (Fin N))
    {φB : Fin N → ℂ} (hφB : IsUnitVec φB) :
    inducedObsB ℰB φB ≤ 1 := by
  rw [inducedObsB_def, ← sub_nonneg]
  have hd : ℰB.toCP.dual 1 = 1 :=
    (QuantumInformation.isTracePreserving_iff_dual_one ℰB.toCP).mp ℰB.isTracePreserving
  rw [← hd, ← map_sub]
  exact cp_map_nonneg ℰB.toCP.dual (sub_nonneg.mpr (pureState_le_one_of_isUnitVec hφB))

private lemma inducedObsAB_le_one {N : ℕ}
    (ℰA : QuantumInformation.QuantumChannel (Fin N) (Fin N))
    (ℰB : QuantumInformation.QuantumChannel (Fin N) (Fin N))
    {φA φB : Fin N → ℂ} (hφA : IsUnitVec φA) (hφB : IsUnitVec φB) :
    inducedObsAB ℰA ℰB φA φB ≤ 1 := by
  set A : Matrix (Fin N) (Fin N) ℂ := CStarMatrix.ofMatrix.symm (inducedObsA ℰA φA)
  set B : Matrix (Fin N) (Fin N) ℂ := CStarMatrix.ofMatrix.symm (inducedObsB ℰB φB)
  have hA0 : A.PosSemidef := CStarMatrix.nonneg_iff_posSemidef.mp (inducedObsA_nonneg ℰA φA)
  have hB0 : B.PosSemidef := CStarMatrix.nonneg_iff_posSemidef.mp (inducedObsB_nonneg ℰB φB)
  have h1A : (1 - A).PosSemidef :=
    CStarMatrix.nonneg_iff_posSemidef.mp (sub_nonneg.mpr (inducedObsA_le_one ℰA hφA))
  have h1B : (1 - B).PosSemidef :=
    CStarMatrix.nonneg_iff_posSemidef.mp (sub_nonneg.mpr (inducedObsB_le_one ℰB hφB))
  have hsum : ((1 - A) ⊗ₖ (1 : Matrix (Fin N) (Fin N) ℂ)) + (A ⊗ₖ (1 - B)) = 1 - (A ⊗ₖ B) := by
    ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.kroneckerMap_apply, Matrix.one_apply,
      Prod.mk.injEq]
    by_cases h₁ : i₁ = j₁ <;> by_cases h₂ : i₂ = j₂ <;> simp [h₁, h₂] <;> ring
  rw [inducedObsAB_def, ← sub_nonneg, CStarMatrix.nonneg_iff_posSemidef]
  have hsub_eq : CStarMatrix.ofMatrix.symm
      ((1 : CStarMatrix (Fin N × Fin N) (Fin N × Fin N) ℂ) -
        CStarMatrix.ofMatrix (A ⊗ₖ B)) = 1 - (A ⊗ₖ B) := by
    ext i j; rfl
  rw [hsub_eq, ← hsum]
  exact (h1A.kronecker Matrix.PosSemidef.one).add (hA0.kronecker h1B)

/-- Every rank-one induced privacy energy on unit vectors lies in `[0, 1]`. -/
theorem privacyEnergy_inducedObsAB_le_one {N : ℕ}
    (ℰA : QuantumInformation.QuantumChannel (Fin N) (Fin N))
    (ℰB : QuantumInformation.QuantumChannel (Fin N) (Fin N))
    {φA φB : Fin N → ℂ} (hφA : IsUnitVec φA) (hφB : IsUnitVec φB)
    {ψ : Fin N × Fin N → ℂ} (hψ : IsUnitVec ψ) :
    privacyEnergy (inducedObsAB ℰA ℰB φA φB) ψ ≤ 1 := by
  have hsub :
      0 ≤ (1 : CStarMatrix (Fin N × Fin N) (Fin N × Fin N) ℂ) - inducedObsAB ℰA ℰB φA φB :=
    sub_nonneg.mpr (inducedObsAB_le_one ℰA ℰB hφA hφB)
  have htr_nonneg := CStarMatrix.trace_mul_nonneg (CStarMatrix.pureState_nonneg ψ) hsub
  have hre : 0 ≤ (CStarMatrix.trace (CStarMatrix.pureState ψ *
      (1 - inducedObsAB ℰA ℰB φA φB))).re :=
    (Complex.nonneg_iff.mp htr_nonneg).1
  rw [mul_sub, mul_one, cstar_trace_sub, Complex.sub_re,
    CStarMatrix.trace_pureState, hψ.sum_mul_star_eq_one, Complex.one_re] at hre
  rw [privacyEnergy_def]
  linarith

theorem jMax_inducedObsAB_bddAbove {N : ℕ}
    (ℰA : QuantumInformation.QuantumChannel (Fin N) (Fin N))
    (ℰB : QuantumInformation.QuantumChannel (Fin N) (Fin N))
    {φA φB : Fin N → ℂ} (hφA : IsUnitVec φA) (hφB : IsUnitVec φB) (s : ℝ) :
    BddAbove (privacyEnergy (inducedObsAB ℰA ℰB φA φB) '' entangledPureSet (Fin N) (Fin N) s) :=
  ⟨1, by rintro _ ⟨ψ, hψ, rfl⟩; exact privacyEnergy_inducedObsAB_le_one ℰA ℰB hφA hφB hψ.1⟩

theorem jMin_inducedObsAB_bddBelow {N : ℕ}
    (ℰA : QuantumInformation.QuantumChannel (Fin N) (Fin N))
    (ℰB : QuantumInformation.QuantumChannel (Fin N) (Fin N))
    (φA φB : Fin N → ℂ) (s : ℝ) :
    BddBelow (privacyEnergy (inducedObsAB ℰA ℰB φA φB) '' entangledPureSet (Fin N) (Fin N) s) :=
  ⟨0, by
    rintro _ ⟨ψ, _, rfl⟩
    exact privacyEnergy_nonneg (inducedObsAB_nonneg ℰA ℰB φA φB) ψ⟩

theorem jMin_inducedObsAB_nonneg {N : ℕ}
    (ℰA : QuantumInformation.QuantumChannel (Fin N) (Fin N))
    (ℰB : QuantumInformation.QuantumChannel (Fin N) (Fin N))
    (φA φB : Fin N → ℂ) (s : ℝ) :
    0 ≤ jMin (inducedObsAB ℰA ℰB φA φB) s :=
  Real.sInf_nonneg (by
    rintro _ ⟨ψ, _, rfl⟩
    exact privacyEnergy_nonneg (inducedObsAB_nonneg ℰA ℰB φA φB) ψ)

theorem jMin_inducedObsAB_le_jMax {N : ℕ} (hN : 0 < N)
    (ℰA : QuantumInformation.QuantumChannel (Fin N) (Fin N))
    (ℰB : QuantumInformation.QuantumChannel (Fin N) (Fin N))
    {φA φB : Fin N → ℂ} (hφA : IsUnitVec φA) (hφB : IsUnitVec φB)
    {s : ℝ} (hs : s ≤ Real.log N) :
    jMin (inducedObsAB ℰA ℰB φA φB) s ≤ jMax (inducedObsAB ℰA ℰB φA φB) s := by
  obtain ⟨ψ₀, hψ₀⟩ := nonempty_entangledPureSet_fin hN hs
  exact (csInf_le (jMin_inducedObsAB_bddBelow ℰA ℰB φA φB s) ⟨ψ₀, hψ₀, rfl⟩).trans
    (le_csSup (jMax_inducedObsAB_bddAbove ℰA ℰB hφA hφB s) ⟨ψ₀, hψ₀, rfl⟩)

/-- For `0 < N` and `s ≤ log N`, the optimal privacy ratio satisfies `1 ≤ optimalPrivacyRatio`. -/
theorem one_le_optimalPrivacyRatio {N : ℕ} (hN : 0 < N)
    (ℰA : QuantumInformation.QuantumChannel (Fin N) (Fin N))
    (ℰB : QuantumInformation.QuantumChannel (Fin N) (Fin N))
    {s : ℝ} (hs : s ≤ Real.log N) :
    1 ≤ optimalPrivacyRatio ℰA ℰB s := by
  obtain ⟨ψ₀, hψ₀⟩ := nonempty_entangledPureSet_fin hN hs
  have hsum_one :
      ∑ a : Fin N, ∑ b : Fin N,
        privacyEnergy (inducedObsAB ℰA ℰB (Pi.single a 1) (Pi.single b 1)) ψ₀ = 1 := by
    have h1A : ∑ a : Fin N, CStarMatrix.pureState (Pi.single a (1 : ℂ)) = 1 := by
      ext i j
      simp [CStarMatrix.sum_apply, CStarMatrix.pureState_def, CStarMatrix.one_apply,
        Pi.single_apply, eq_comm]
    have h1B : ∑ b : Fin N, CStarMatrix.pureState (Pi.single b (1 : ℂ)) = 1 := by
      ext i j
      simp [CStarMatrix.sum_apply, CStarMatrix.pureState_def, CStarMatrix.one_apply,
        Pi.single_apply, eq_comm]
    have hdA : ℰA.toCP.dual 1 = 1 :=
      (QuantumInformation.isTracePreserving_iff_dual_one ℰA.toCP).mp ℰA.isTracePreserving
    have hdB : ℰB.toCP.dual 1 = 1 :=
      (QuantumInformation.isTracePreserving_iff_dual_one ℰB.toCP).mp ℰB.isTracePreserving
    have hsumA : ∑ a : Fin N, inducedObsA ℰA (Pi.single a 1) = 1 := by
      simp only [inducedObsA_def, ← map_sum, h1A, hdA]
    have hsumB : ∑ b : Fin N, inducedObsB ℰB (Pi.single b 1) = 1 := by
      simp only [inducedObsB_def, ← map_sum, h1B, hdB]
    have hsum_obs :
        ∑ a : Fin N, ∑ b : Fin N, inducedObsAB ℰA ℰB (Pi.single a 1) (Pi.single b 1) = 1 := by
      ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
      simp only [CStarMatrix.sum_apply, inducedObsAB_def]
      have hA_ij : ∑ a : Fin N, (inducedObsA ℰA (Pi.single a 1)) i₁ j₁ =
          (1 : CStarMatrix (Fin N) (Fin N) ℂ) i₁ j₁ := by
        have := congr_fun (congr_fun hsumA i₁) j₁
        simpa [CStarMatrix.sum_apply] using this
      have hB_ij : ∑ b : Fin N, (inducedObsB ℰB (Pi.single b 1)) i₂ j₂ =
          (1 : CStarMatrix (Fin N) (Fin N) ℂ) i₂ j₂ := by
        have := congr_fun (congr_fun hsumB i₂) j₂
        simpa [CStarMatrix.sum_apply] using this
      change ∑ a : Fin N, ∑ b : Fin N,
          (inducedObsA ℰA (Pi.single a 1)) i₁ j₁ * (inducedObsB ℰB (Pi.single b 1)) i₂ j₂ =
        (1 : CStarMatrix (Fin N × Fin N) (Fin N × Fin N) ℂ) (i₁, i₂) (j₁, j₂)
      simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
      rw [hA_ij, hB_ij]
      simp only [CStarMatrix.one_apply, Prod.mk.injEq]
      by_cases h₁ : i₁ = j₁
      · subst h₁; by_cases h₂ : i₂ = j₂ <;> simp [h₂]
      · simp [h₁]
    have htr_sum :
        ∑ a : Fin N, ∑ b : Fin N,
          CStarMatrix.trace (CStarMatrix.pureState ψ₀ *
            inducedObsAB ℰA ℰB (Pi.single a 1) (Pi.single b 1)) = 1 := by
      have hfactor :
          ∑ a : Fin N, ∑ b : Fin N,
            CStarMatrix.trace (CStarMatrix.pureState ψ₀ *
              inducedObsAB ℰA ℰB (Pi.single a 1) (Pi.single b 1)) =
          CStarMatrix.trace (CStarMatrix.pureState ψ₀ *
            ∑ a : Fin N, ∑ b : Fin N, inducedObsAB ℰA ℰB (Pi.single a 1) (Pi.single b 1)) := by
        rw [Finset.mul_sum, cstar_trace_sum]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [Finset.mul_sum, cstar_trace_sum]
      rw [hfactor, hsum_obs, mul_one, CStarMatrix.trace_pureState, hψ₀.1.sum_mul_star_eq_one]
    simp only [privacyEnergy_def, ← Complex.re_sum, htr_sum, Complex.one_re]
  have hex : ∃ ab : Fin N × Fin N,
      0 < privacyEnergy (inducedObsAB ℰA ℰB (Pi.single ab.1 1) (Pi.single ab.2 1)) ψ₀ := by
    by_contra hall
    push Not at hall
    have hle0 :
        ∑ a : Fin N, ∑ b : Fin N,
          privacyEnergy (inducedObsAB ℰA ℰB (Pi.single a 1) (Pi.single b 1)) ψ₀ ≤ 0 :=
      Finset.sum_nonpos fun a _ ↦ Finset.sum_nonpos fun b _ ↦ hall (a, b)
    linarith
  obtain ⟨⟨a₀, b₀⟩, hpos⟩ := hex
  set φA : Fin N → ℂ := Pi.single a₀ 1
  set φB : Fin N → ℂ := Pi.single b₀ 1
  have hφA : IsUnitVec φA := isUnitVec_single a₀
  have hφB : IsUnitVec φB := isUnitVec_single b₀
  set K := inducedObsAB ℰA ℰB φA φB
  have hjmax_pos : 0 < jMax K s :=
    hpos.trans_le (le_csSup (jMax_inducedObsAB_bddAbove ℰA ℰB hφA hφB s) ⟨ψ₀, hψ₀, rfl⟩)
  have hjmin0 : 0 ≤ jMin K s := jMin_inducedObsAB_nonneg ℰA ℰB φA φB s
  have hjle : jMin K s ≤ jMax K s := jMin_inducedObsAB_le_jMax hN ℰA ℰB hφA hφB hs
  have hratio_ge : 1 ≤ privacyRatio ℰA ℰB s φA φB := by
    rw [privacyRatio_def]
    by_cases hj0 : jMin K s = 0
    · rw [hj0, ENNReal.ofReal_zero, ENNReal.div_zero]
      · exact le_top
      · exact ne_of_gt (ENNReal.ofReal_pos.mpr hjmax_pos)
    · have hjpos : 0 < jMin K s := lt_of_le_of_ne hjmin0 (Ne.symm hj0)
      rw [← ENNReal.ofReal_div_of_pos hjpos, ← ENNReal.ofReal_one,
        ENNReal.ofReal_le_ofReal_iff (div_nonneg hjmax_pos.le hjpos.le)]
      exact (one_le_div₀ hjpos).mpr hjle
  exact hratio_ge.trans (le_iSup₂ (f := fun (u : {v : Fin N → ℂ // IsUnitVec v})
    (w : {v : Fin N → ℂ // IsUnitVec v}) ↦ privacyRatio ℰA ℰB s u.1 w.1)
    ⟨φA, hφA⟩ ⟨φB, hφB⟩)

/-- **Theorem 2 (Sufficiency direction)**:
if `optimalPrivacyRatio ℰA ℰB s ≤ ENNReal.ofReal (Real.exp ε)`, then `ℰA.kronecker ℰB` is
`ECLM-ε-QLDP` on `entangledPureSet (Fin N) (Fin N) s`. -/
theorem isECLMQLDP_of_optimalPrivacyRatio_le {N : ℕ} (hN : 0 < N)
    (ℰA : QuantumInformation.QuantumChannel (Fin N) (Fin N))
    (ℰB : QuantumInformation.QuantumChannel (Fin N) (Fin N))
    {s ε : ℝ} (hs : s ≤ Real.log N)
    (hratio : optimalPrivacyRatio ℰA ℰB s ≤ ENNReal.ofReal (Real.exp ε)) :
    IsECLMQLDP (ℰA.kronecker ℰB) s ε := by
  intro OA OB _ _ M T ψ ψ' hψ hψ'
  rw [localMeasEventProb_kronecker_decomp, localMeasEventProb_kronecker_decomp, Finset.mul_sum]
  refine Finset.sum_le_sum fun ab _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun k _ ↦ ?_
  have hPsdA : (CStarMatrix.ofMatrix.symm (M.1 ab.1)).PosSemidef :=
    CStarMatrix.nonneg_iff_posSemidef.mp (M.1.nonneg ab.1)
  have hPsdB : (CStarMatrix.ofMatrix.symm (M.2 ab.2)).PosSemidef :=
    CStarMatrix.nonneg_iff_posSemidef.mp (M.2.nonneg ab.2)
  set hMa := hPsdA.isHermitian
  set hMb := hPsdB.isHermitian
  set ηA : ℝ := sortedEigvals (CStarMatrix.ofMatrix.symm (M.1 ab.1)) hMa j
  set ηB : ℝ := sortedEigvals (CStarMatrix.ofMatrix.symm (M.2 ab.2)) hMb k
  set φA : Fin N → ℂ := hermEigvec hMa j
  set φB : Fin N → ℂ := hermEigvec hMb k
  have hηA : 0 ≤ ηA := Matrix.PosSemidef.eigenvalues₀_nonneg hPsdA _
  have hηB : 0 ≤ ηB := Matrix.PosSemidef.eigenvalues₀_nonneg hPsdB _
  have hφA : IsUnitVec φA := isUnitVec_hermEigvec hMa j
  have hφB : IsUnitVec φB := isUnitVec_hermEigvec hMb k
  set K := inducedObsAB ℰA ℰB φA φB
  have hmax : privacyEnergy K ψ ≤ jMax K s :=
    le_csSup (jMax_inducedObsAB_bddAbove ℰA ℰB hφA hφB s) ⟨ψ, hψ, rfl⟩
  have hmin : jMin K s ≤ privacyEnergy K ψ' :=
    csInf_le (jMin_inducedObsAB_bddBelow ℰA ℰB φA φB s) ⟨ψ', hψ', rfl⟩
  have hjmin0 : 0 ≤ jMin K s := jMin_inducedObsAB_nonneg ℰA ℰB φA φB s
  have hjmax0 : 0 ≤ jMax K s := hjmin0.trans (jMin_inducedObsAB_le_jMax hN ℰA ℰB hφA hφB hs)
  have hpr : privacyRatio ℰA ℰB s φA φB ≤ ENNReal.ofReal (Real.exp ε) :=
    (le_iSup₂ (f := fun (u : {v : Fin N → ℂ // IsUnitVec v})
      (w : {v : Fin N → ℂ // IsUnitVec v}) ↦ privacyRatio ℰA ℰB s u.1 w.1)
      ⟨φA, hφA⟩ ⟨φB, hφB⟩).trans hratio
  have hdiv_le : jMax K s ≤ Real.exp ε * jMin K s := by
    rw [privacyRatio_def] at hpr
    by_cases hj0 : jMin K s = 0
    · by_cases hjmax_eq : jMax K s = 0
      · rw [hj0, hjmax_eq, mul_zero]
      · have hne0 : ENNReal.ofReal (jMax K s) ≠ 0 :=
          ne_of_gt (ENNReal.ofReal_pos.mpr (lt_of_le_of_ne hjmax0 (Ne.symm hjmax_eq)))
        rw [hj0, ENNReal.ofReal_zero, ENNReal.div_zero hne0] at hpr
        exact absurd (top_le_iff.mp hpr) ENNReal.ofReal_ne_top
    · have hjpos : 0 < jMin K s := lt_of_le_of_ne hjmin0 (Ne.symm hj0)
      have hdiv_eq : ENNReal.ofReal (jMax K s) / ENNReal.ofReal (jMin K s) =
          ENNReal.ofReal (jMax K s / jMin K s) :=
        (ENNReal.ofReal_div_of_pos hjpos).symm
      rw [hdiv_eq, ENNReal.ofReal_le_ofReal_iff (Real.exp_pos ε).le] at hpr
      exact (div_le_iff₀ hjpos).mp hpr
  have hpair : privacyEnergy K ψ ≤ Real.exp ε * privacyEnergy K ψ' :=
    hmax.trans (hdiv_le.trans (mul_le_mul_of_nonneg_left hmin (Real.exp_pos ε).le))
  calc ηA * ηB * privacyEnergy K ψ
      ≤ ηA * ηB * (Real.exp ε * privacyEnergy K ψ') :=
        mul_le_mul_of_nonneg_left hpair (mul_nonneg hηA hηB)
    _ = Real.exp ε * (ηA * ηB * privacyEnergy K ψ') := by ring

private def binaryProjObs {N : ℕ} {φ : Fin N → ℂ} (hφ : IsUnitVec φ) :
    QuantumInformation.QuantumObservable (Fin N) (Fin 2) :=
  ⟨fun i ↦ if i = 0 then CStarMatrix.pureState φ else 1 - CStarMatrix.pureState φ,
   ⟨fun i ↦ by
      fin_cases i
      · exact CStarMatrix.pureState_nonneg φ
      · exact sub_nonneg.mpr (pureState_le_one_of_isUnitVec hφ),
    by simp [Fin.sum_univ_two]⟩⟩

/-- **Theorem 2 (Necessity / tightness direction)**:
if `ℰA.kronecker ℰB` is `ECLM-ε-QLDP` on `entangledPureSet (Fin N) (Fin N) s`, then
`optimalPrivacyRatio ℰA ℰB s ≤ ENNReal.ofReal (Real.exp ε)`. -/
theorem optimalPrivacyRatio_le_of_isECLMQLDP {N : ℕ} (hN : 0 < N)
    (ℰA : QuantumInformation.QuantumChannel (Fin N) (Fin N))
    (ℰB : QuantumInformation.QuantumChannel (Fin N) (Fin N))
    {s ε : ℝ} (hs : s ≤ Real.log N)
    (hldp : IsECLMQLDP (ℰA.kronecker ℰB) s ε) :
    optimalPrivacyRatio ℰA ℰB s ≤ ENNReal.ofReal (Real.exp ε) := by
  refine iSup₂_le fun φA φB ↦ ?_
  set K := inducedObsAB ℰA ℰB φA.1 φB.1
  let M : LocalMeasurement (Fin N) (Fin N) (Fin 2) (Fin 2) :=
    (binaryProjObs φA.2, binaryProjObs φB.2)
  have hpoint (ψ : Fin N × Fin N → ℂ) :
      localMeasEventProb (ℰA.kronecker ℰB) M ψ {(0, 0)} = privacyEnergy K ψ := by
    rw [localMeasEventProb_def, Finset.sum_singleton, localMeasProb_kronecker_eq_privacyEnergy]
    rfl
  have hpair (ψ ψ' : Fin N × Fin N → ℂ) (hψ : ψ ∈ entangledPureSet (Fin N) (Fin N) s)
      (hψ' : ψ' ∈ entangledPureSet (Fin N) (Fin N) s) :
      privacyEnergy K ψ ≤ Real.exp ε * privacyEnergy K ψ' := by
    simpa [hpoint] using hldp (Fin 2) (Fin 2) M {(0, 0)} hψ hψ'
  obtain ⟨ψ₀, hψ₀⟩ := nonempty_entangledPureSet_fin hN hs
  have hjmax_le (ψ' : Fin N × Fin N → ℂ) (hψ' : ψ' ∈ entangledPureSet (Fin N) (Fin N) s) :
      jMax K s ≤ Real.exp ε * privacyEnergy K ψ' :=
    csSup_le ⟨privacyEnergy K ψ₀, ⟨ψ₀, hψ₀, rfl⟩⟩ (by
      rintro _ ⟨ψ, hψ, rfl⟩; exact hpair ψ ψ' hψ hψ')
  have hdiv_le : jMax K s ≤ Real.exp ε * jMin K s := by
    have hle_inf : jMax K s / Real.exp ε ≤ jMin K s :=
      le_csInf ⟨privacyEnergy K ψ₀, ⟨ψ₀, hψ₀, rfl⟩⟩ (by
        rintro _ ⟨ψ', hψ', rfl⟩
        exact (div_le_iff₀ (Real.exp_pos ε)).mpr (by simpa [mul_comm] using hjmax_le ψ' hψ'))
    linarith [(div_le_iff₀ (Real.exp_pos ε)).mp hle_inf]
  rw [privacyRatio_def]
  have hjmin0 : 0 ≤ jMin K s := jMin_inducedObsAB_nonneg ℰA ℰB φA.1 φB.1 s
  have hjmax0 : 0 ≤ jMax K s := hjmin0.trans (jMin_inducedObsAB_le_jMax hN ℰA ℰB φA.2 φB.2 hs)
  by_cases hj0 : jMin K s = 0
  · rw [hj0, mul_zero] at hdiv_le
    have hjmax_eq : jMax K s = 0 := le_antisymm hdiv_le hjmax0
    rw [hj0, hjmax_eq, ENNReal.ofReal_zero, ENNReal.zero_div]
    simp
  · have hjpos : 0 < jMin K s := lt_of_le_of_ne hjmin0 (Ne.symm hj0)
    rw [← ENNReal.ofReal_div_of_pos hjpos, ENNReal.ofReal_le_ofReal_iff (Real.exp_pos ε).le]
    exact (div_le_iff₀ hjpos).mpr hdiv_le

/-- **Theorem 2 (Sufficiency in terms of `optimalPrivacyBudget`)**:
if `optimalPrivacyBudget ℰA ℰB s ≤ (ε : EReal)`, then `ℰA.kronecker ℰB` is `ECLM-ε-QLDP` on
`entangledPureSet (Fin N) (Fin N) s`. -/
theorem isECLMQLDP_of_optimalPrivacyBudget_le {N : ℕ} (hN : 0 < N)
    (ℰA : QuantumInformation.QuantumChannel (Fin N) (Fin N))
    (ℰB : QuantumInformation.QuantumChannel (Fin N) (Fin N))
    {s : ℝ} (hs : s ≤ Real.log N) {ε : ℝ}
    (hbudget : optimalPrivacyBudget ℰA ℰB s ≤ (ε : EReal)) :
    IsECLMQLDP (ℰA.kronecker ℰB) s ε := by
  have hone := one_le_optimalPrivacyRatio hN ℰA ℰB hs
  by_cases htop : optimalPrivacyRatio ℰA ℰB s = ⊤
  · simp [optimalPrivacyBudget_def, htop] at hbudget
  · simp only [optimalPrivacyBudget_def, htop, ↓reduceIte, EReal.coe_le_coe_iff] at hbudget
    have htoReal_pos : 0 < (optimalPrivacyRatio ℰA ℰB s).toReal :=
      lt_of_lt_of_le zero_lt_one
        ((ENNReal.toReal_le_toReal ENNReal.one_ne_top htop).mpr hone)
    have htoReal_le : (optimalPrivacyRatio ℰA ℰB s).toReal ≤ Real.exp ε :=
      (Real.log_le_iff_le_exp htoReal_pos).mp hbudget
    exact isECLMQLDP_of_optimalPrivacyRatio_le hN ℰA ℰB hs
      ((ENNReal.le_ofReal_iff_toReal_le htop (Real.exp_pos ε).le).mpr htoReal_le)

/-- **Theorem 2 (Necessity in terms of `optimalPrivacyBudget`)**:
if `ℰA.kronecker ℰB` is `ECLM-ε-QLDP` on `entangledPureSet (Fin N) (Fin N) s`, then
`optimalPrivacyBudget ℰA ℰB s ≤ (ε : EReal)`. -/
theorem optimalPrivacyBudget_le_of_isECLMQLDP {N : ℕ} (hN : 0 < N)
    (ℰA : QuantumInformation.QuantumChannel (Fin N) (Fin N))
    (ℰB : QuantumInformation.QuantumChannel (Fin N) (Fin N))
    {s : ℝ} (hs : s ≤ Real.log N) {ε : ℝ}
    (hldp : IsECLMQLDP (ℰA.kronecker ℰB) s ε) :
    optimalPrivacyBudget ℰA ℰB s ≤ (ε : EReal) := by
  have hone := one_le_optimalPrivacyRatio hN ℰA ℰB hs
  have hratio := optimalPrivacyRatio_le_of_isECLMQLDP hN ℰA ℰB hs hldp
  have hne_top : optimalPrivacyRatio ℰA ℰB s ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top hratio
  simp only [optimalPrivacyBudget_def, hne_top, ↓reduceIte, EReal.coe_le_coe_iff]
  have htoReal_pos : 0 < (optimalPrivacyRatio ℰA ℰB s).toReal :=
    lt_of_lt_of_le zero_lt_one
      ((ENNReal.toReal_le_toReal ENNReal.one_ne_top hne_top).mpr hone)
  have htoReal_le : (optimalPrivacyRatio ℰA ℰB s).toReal ≤ Real.exp ε :=
    (ENNReal.le_ofReal_iff_toReal_le hne_top (Real.exp_pos ε).le).mp hratio
  exact (Real.log_le_iff_le_exp htoReal_pos).mpr htoReal_le

/-- **Theorem 2**:
`ℰA.kronecker ℰB` is `ECLM-ε-QLDP` on `entangledPureSet (Fin N) (Fin N) s` if and only if
`optimalPrivacyBudget ℰA ℰB s ≤ (ε : EReal)`. -/
theorem isECLMQLDP_iff_optimalPrivacyBudget_le {N : ℕ} (hN : 0 < N)
    (ℰA : QuantumInformation.QuantumChannel (Fin N) (Fin N))
    (ℰB : QuantumInformation.QuantumChannel (Fin N) (Fin N))
    {s : ℝ} (hs : s ≤ Real.log N) (ε : ℝ) :
    IsECLMQLDP (ℰA.kronecker ℰB) s ε ↔ optimalPrivacyBudget ℰA ℰB s ≤ (ε : EReal) :=
  ⟨optimalPrivacyBudget_le_of_isECLMQLDP hN ℰA ℰB hs,
   isECLMQLDP_of_optimalPrivacyBudget_le hN ℰA ℰB hs⟩

/-- **Theorem 2**:
for `0 < N` and `s ≤ log N`, the optimal privacy leakage budget `optimalPrivacyBudget ℰA ℰB s`
equals the infimum in `EReal` of all `ε : ℝ` for which `ℰA.kronecker ℰB` is `ECLM-ε-QLDP`
on `entangledPureSet (Fin N) (Fin N) s`. -/
theorem optimalPrivacyBudget_eq_sInf_isECLMQLDP {N : ℕ} (hN : 0 < N)
    (ℰA : QuantumInformation.QuantumChannel (Fin N) (Fin N))
    (ℰB : QuantumInformation.QuantumChannel (Fin N) (Fin N))
    {s : ℝ} (hs : s ≤ Real.log N) :
    optimalPrivacyBudget ℰA ℰB s =
      sInf { x : EReal | ∃ ε : ℝ, IsECLMQLDP (ℰA.kronecker ℰB) s ε ∧ x = (ε : EReal) } := by
  have hone := one_le_optimalPrivacyRatio hN ℰA ℰB hs
  refine le_antisymm ?_ ?_
  · refine le_sInf ?_
    rintro _ ⟨ε, hldp, rfl⟩
    exact optimalPrivacyBudget_le_of_isECLMQLDP hN ℰA ℰB hs hldp
  · by_cases htop : optimalPrivacyRatio ℰA ℰB s = ⊤
    · simp [optimalPrivacyBudget_def, htop]
    · simp only [optimalPrivacyBudget_def, htop, ↓reduceIte]
      refine sInf_le ⟨Real.log (optimalPrivacyRatio ℰA ℰB s).toReal, ?_, rfl⟩
      refine isECLMQLDP_of_optimalPrivacyRatio_le hN ℰA ℰB hs ?_
      have htoReal_pos : 0 < (optimalPrivacyRatio ℰA ℰB s).toReal :=
        lt_of_lt_of_le zero_lt_one
          ((ENNReal.toReal_le_toReal ENNReal.one_ne_top htop).mpr hone)
      rw [Real.exp_log htoReal_pos, ENNReal.ofReal_toReal htop]

/-- Non-degenerate witness on `Fin 2` showing that for the completely depolarizing channel
`ℰ` and `s = Real.log 2 / 2 > 0`, `entangledPureSet (Fin 2) (Fin 2) s` is nonempty,
`optimalPrivacyBudget ℰ ℰ s = 0`, and `IsECLMQLDP (ℰ.kronecker ℰ) s 0`. -/
theorem exists_isECLMQLDP_nontrivial_witness :
    ∃ (ℰ : QuantumInformation.QuantumChannel (Fin 2) (Fin 2)) (s : ℝ),
      0 < s ∧ (entangledPureSet (Fin 2) (Fin 2) s).Nonempty ∧
        optimalPrivacyBudget ℰ ℰ s = 0 ∧ IsECLMQLDP (ℰ.kronecker ℰ) s 0 := by
  have h2 : 0 < (2 : ℕ) := by decide
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let σ : CStarMatrix (Fin 2) (Fin 2) ℂ := (2 : ℝ)⁻¹ • (1 : CStarMatrix (Fin 2) (Fin 2) ℂ)
  have hσ : CStarMatrix.IsDensityMatrix σ := by
    simpa [σ, Fintype.card_fin] using CStarMatrix.isDensityMatrix_inv_card_smul_one (n := Fin 2)
  let ℰ : QuantumInformation.QuantumChannel (Fin 2) (Fin 2) :=
    QuantumInformation.QuantumChannel.replace σ hσ
  let s : ℝ := Real.log 2 / 2
  have hs_pos : 0 < s := half_pos hlog2
  have hs_le : s ≤ Real.log 2 := by dsimp only [s]; linarith
  have hne : (entangledPureSet (Fin 2) (Fin 2) s).Nonempty :=
    nonempty_entangledPureSet_fin h2 hs_le
  have hdual (φ : Fin 2 → ℂ) (hφ : IsUnitVec φ) :
      ℰ.toCP.dual (CStarMatrix.pureState φ) =
        ((2 : ℝ)⁻¹ : ℝ) • (1 : CStarMatrix (Fin 2) (Fin 2) ℂ) := by
    refine CStarMatrix.ext_iff_trace_mul_left.mpr fun Y ↦ ?_
    have h1 : CStarMatrix.trace (Y * ℰ.toCP.dual (CStarMatrix.pureState φ)) =
        CStarMatrix.trace (ℰ Y * CStarMatrix.pureState φ) :=
      CompletelyPositiveMap.trace_mul_dual ℰ.toCP Y (CStarMatrix.pureState φ)
    rw [h1]
    change CStarMatrix.trace (QuantumInformation.QuantumChannel.replace σ hσ Y *
      CStarMatrix.pureState φ) = _
    rw [QuantumInformation.QuantumChannel.replace_apply, CStarMatrix.smul_mul,
      cstar_trace_smul]
    have hσ_mul : σ * CStarMatrix.pureState φ = (2 : ℝ)⁻¹ • CStarMatrix.pureState φ := by
      simp only [σ, CStarMatrix.smul_mul, one_mul]
    rw [hσ_mul, cstar_trace_real_smul, CStarMatrix.trace_pureState, hφ.sum_mul_star_eq_one,
      mul_one, CStarMatrix.mul_smul, mul_one, cstar_trace_real_smul, mul_comm]
  have hobs (φA φB : Fin 2 → ℂ) (hφA : IsUnitVec φA) (hφB : IsUnitVec φB) :
      inducedObsAB ℰ ℰ φA φB =
        ((4 : ℝ)⁻¹ : ℝ) • (1 : CStarMatrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) := by
    rw [inducedObsAB_def, inducedObsA_def, inducedObsB_def, hdual φA hφA, hdual φB hφB]
    ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
    change ((CStarMatrix.ofMatrix.symm ((2 : ℝ)⁻¹ • (1 : CStarMatrix (Fin 2) (Fin 2) ℂ))) ⊗ₖ
        (CStarMatrix.ofMatrix.symm ((2 : ℝ)⁻¹ • (1 : CStarMatrix (Fin 2) (Fin 2) ℂ))))
        (i₁, i₂) (j₁, j₂) =
      (((4 : ℝ)⁻¹ : ℝ) • (1 : CStarMatrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)) (i₁, i₂) (j₁, j₂)
    simp only [Matrix.kroneckerMap_apply, CStarMatrix.smul_apply, CStarMatrix.one_apply,
      Prod.mk.injEq]
    by_cases h₁ : i₁ = j₁ <;> by_cases h₂ : i₂ = j₂ <;> simp [h₁, h₂]
    norm_num
  have henergy (φA φB : Fin 2 → ℂ) (hφA : IsUnitVec φA) (hφB : IsUnitVec φB)
      {ψ : Fin 2 × Fin 2 → ℂ} (hψ : IsUnitVec ψ) :
      privacyEnergy (inducedObsAB ℰ ℰ φA φB) ψ = (4 : ℝ)⁻¹ := by
    rw [privacyEnergy_def, hobs φA φB hφA hφB, CStarMatrix.mul_smul, mul_one,
      cstar_trace_real_smul, CStarMatrix.trace_pureState, hψ.sum_mul_star_eq_one, mul_one,
      Complex.ofReal_re]
  have hratio_le : optimalPrivacyRatio ℰ ℰ s ≤ 1 := by
    refine iSup₂_le fun φA φB ↦ ?_
    set K := inducedObsAB ℰ ℰ φA.1 φB.1
    have himg : privacyEnergy K '' entangledPureSet (Fin 2) (Fin 2) s = {(4 : ℝ)⁻¹} := by
      ext x
      simp only [Set.mem_image, Set.mem_singleton_iff]
      refine ⟨?_, ?_⟩
      · rintro ⟨ψ, hψ, rfl⟩
        exact henergy φA.1 φB.1 φA.2 φB.2 hψ.1
      · rintro rfl
        obtain ⟨ψ₀, hψ₀⟩ := hne
        exact ⟨ψ₀, hψ₀, henergy φA.1 φB.1 φA.2 φB.2 hψ₀.1⟩
    rw [privacyRatio_def, jMax_def, jMin_def, himg, csSup_singleton, csInf_singleton]
    have hpos : (0 : ℝ) < (4 : ℝ)⁻¹ := by norm_num
    exact (ENNReal.div_self (ne_of_gt (ENNReal.ofReal_pos.mpr hpos)) ENNReal.ofReal_ne_top).le
  have hratio_eq : optimalPrivacyRatio ℰ ℰ s = 1 :=
    le_antisymm hratio_le (one_le_optimalPrivacyRatio h2 ℰ ℰ hs_le)
  have hbudget : optimalPrivacyBudget ℰ ℰ s = 0 := by
    simp [optimalPrivacyBudget_def, hratio_eq]
  refine ⟨ℰ, s, hs_pos, hne, hbudget, ?_⟩
  exact isECLMQLDP_of_optimalPrivacyBudget_le h2 ℰ ℰ hs_le (by simp [hbudget])

/-- **Theorem 2 (density-operator form)**:
`ℰA.kronecker ℰB` is `IsLocalQLDPOn` on `entangledDensitySet (Fin N) (Fin N) s` if and only if
`optimalPrivacyBudget ℰA ℰB s ≤ (ε : EReal)`. -/
theorem isLocalQLDPOn_entangledDensitySet_iff_optimalPrivacyBudget_le {N : ℕ} (hN : 0 < N)
    (ℰA : QuantumInformation.QuantumChannel (Fin N) (Fin N))
    (ℰB : QuantumInformation.QuantumChannel (Fin N) (Fin N))
    {s : ℝ} (hs : s ≤ Real.log N) (ε : ℝ) :
    IsLocalQLDPOn (ℰA.kronecker ℰB) (entangledDensitySet (Fin N) (Fin N) s) ε ↔
      optimalPrivacyBudget ℰA ℰB s ≤ (ε : EReal) :=
  (isLocalQLDPOn_entangledDensitySet_iff_isECLMQLDP (ℰA.kronecker ℰB) s ε).trans
    (isECLMQLDP_iff_optimalPrivacyBudget_le hN ℰA ℰB hs ε)

/-- **Theorem 2 (density-operator infimum form)**:
for `0 < N` and `s ≤ log N`, `optimalPrivacyBudget ℰA ℰB s` equals the infimum in `EReal` of all
`ε : ℝ` for which `ℰA.kronecker ℰB` is `IsLocalQLDPOn` on `entangledDensitySet (Fin N) (Fin N) s`.
-/
theorem optimalPrivacyBudget_eq_sInf_isLocalQLDPOn {N : ℕ} (hN : 0 < N)
    (ℰA : QuantumInformation.QuantumChannel (Fin N) (Fin N))
    (ℰB : QuantumInformation.QuantumChannel (Fin N) (Fin N))
    {s : ℝ} (hs : s ≤ Real.log N) :
    optimalPrivacyBudget ℰA ℰB s =
      sInf { x : EReal | ∃ ε : ℝ,
        IsLocalQLDPOn (ℰA.kronecker ℰB) (entangledDensitySet (Fin N) (Fin N) s) ε ∧
          x = (ε : EReal) } := by
  have hset :
      { x : EReal | ∃ ε : ℝ,
          IsLocalQLDPOn (ℰA.kronecker ℰB) (entangledDensitySet (Fin N) (Fin N) s) ε ∧
            x = (ε : EReal) } =
        { x : EReal | ∃ ε : ℝ, IsECLMQLDP (ℰA.kronecker ℰB) s ε ∧ x = (ε : EReal) } := by
    ext x
    simp [isLocalQLDPOn_entangledDensitySet_iff_isECLMQLDP]
  rw [hset]
  exact optimalPrivacyBudget_eq_sInf_isECLMQLDP hN ℰA ℰB hs

/-- General `ε`-QLDP (`IsQLDPOn`, Definition 1) implies local-measurement `ε`-QLDP
(`IsLocalQLDPOn`, Definition 3) on the same state domain `D`. -/
theorem IsQLDPOn.isLocalQLDPOn {ιA ιB : Type*} [Fintype ιA] [DecidableEq ιA]
    [Fintype ιB] [DecidableEq ιB]
    {ℰ : QuantumInformation.QuantumChannel (ιA × ιB) (ιA × ιB)}
    {D : Set (CStarMatrix (ιA × ιB) (ιA × ιB) ℂ)} {ε : ℝ}
    (h : IsQLDPOn ℰ D ε) : IsLocalQLDPOn ℰ D ε := by
  rw [isLocalQLDPOn_def]
  rw [isQLDPOn_def] at h
  intro OA OB _ _ M T ρ ρ' hρ hρ'
  have hsum : ∑ ab : OA × OB, localMeasOp M ab = 1 := by
    ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
    simp only [CStarMatrix.sum_apply, localMeasOp_def, Fintype.sum_prod_type]
    have hA : ∑ a : OA, (M.1 a) i₁ j₁ = (1 : CStarMatrix ιA ιA ℂ) i₁ j₁ := by
      simpa [CStarMatrix.sum_apply] using congr_fun (congr_fun M.1.sum_eq_one i₁) j₁
    have hB : ∑ b : OB, (M.2 b) i₂ j₂ = (1 : CStarMatrix ιB ιB ℂ) i₂ j₂ := by
      simpa [CStarMatrix.sum_apply] using congr_fun (congr_fun M.2.sum_eq_one i₂) j₂
    change ∑ a : OA, ∑ b : OB, (M.1 a) i₁ j₁ * (M.2 b) i₂ j₂ =
      (1 : CStarMatrix (ιA × ιB) (ιA × ιB) ℂ) (i₁, i₂) (j₁, j₂)
    simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
    rw [hA, hB]
    simp only [CStarMatrix.one_apply, Prod.mk.injEq]
    by_cases h₁ : i₁ = j₁
    · subst h₁; by_cases h₂ : i₂ = j₂ <;> simp [h₂]
    · simp [h₁]
  let M_joint : QuantumInformation.QuantumObservable (ιA × ιB) (OA × OB) :=
    QuantumInformation.QuantumObservable.mk (localMeasOp M) (localMeasOp_nonneg M) hsum
  simpa only [measEventProb_def, M_joint, QuantumInformation.QuantumObservable.mk_apply] using
    h (OA × OB) M_joint T hρ hρ'

end OptimalPrivacyBudget

end Papers.arxiv_2601_19126
