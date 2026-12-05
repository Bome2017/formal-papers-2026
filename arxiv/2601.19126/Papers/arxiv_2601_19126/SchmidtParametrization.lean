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

public import Papers.arxiv_2601_19126.PrivacyCharacterization

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.Matrix.Kronecker
import TauCeti.Analysis.CStarAlgebra.CStarMatrix
import TauCeti.Analysis.CStarAlgebra.MatrixOrder

/-!
# Schmidt Parametrization of Bipartite Pure States and Privacy Energy

Formalization of Section 1.1 (`main.tex:110-120`) and Section 3.2 (`main.tex:382-396`) of
`arXiv:2601.19126v2`:
every bipartite pure state $\ket{\psi} \in \mathbb{H}_s$ admits a Schmidt decomposition
$\ket{\psi} = \sum_{j=1}^N \sqrt{\lambda_j} \ket{j_A} \otimes \ket{j_B}$ with nonincreasing
Schmidt weights $\lambda_j \ge 0$, $\sum_{j=1}^N \lambda_j = 1$, entanglement entropy
$\mathbf{E}(\psi) = \mathbf{H}(\lambda)$, and privacy energy
$$\bra{\psi}\mathcal{K}_\phi\ket{\psi}
  = \mathrm{Tr}\bigl(\Lambda^{1/2}\widetilde{\mathcal{K}}_A
    \Lambda^{1/2}\widetilde{\mathcal{K}}_B\bigr),$$
where $\widetilde{\mathcal{K}}_A = U_A \mathcal{K}_{\phi,a} U_A^\dagger$ and
$\widetilde{\mathcal{K}}_B = U_B \mathcal{K}_{\phi,b} U_B^\dagger$.

## Main declarations

- `schmidtVec`: Schmidt-parametrized bipartite state vector on `Fin N × Fin N`.
- `isUnitVec_schmidtVec`, `reducedLeft_schmidtVec`, `reducedRight_schmidtVec`,
  `entanglementEntropy_schmidtVec`: normalization, reduced states, and Shannon-entropy
  characterization of `schmidtVec` for arbitrary nonnegative Schmidt weights.
- `entanglementEntropy_eq_zero_iff_separable`: zero entanglement entropy characterizes separable
  pure states.
- `privacyEnergy_inducedObsAB_schmidtVec`: trace representation of privacy energy under
  unitary rotations (Section 3.2, `main.tex:382-396`).
- `exists_schmidt_parametrization`: existence of Schmidt weights and unitaries for every unit
  bipartite state.

## Source correspondence

From `main.tex` (`arXiv:2601.19126v2`):
- Section 1.1 (`main.tex:110-120`): entanglement entropy (`main.tex:110-115`), reduced states
  `reducedLeft_schmidtVec`, `reducedRight_schmidtVec`, and
  `entanglementEntropy_eq_zero_iff_separable`.
- Section 3.2 (`main.tex:382-396`): Schmidt decomposition, Shannon entropy identity, and privacy
  energy trace (`schmidtVec`, `isUnitVec_schmidtVec`, `entanglementEntropy_schmidtVec`,
  `privacyEnergy_inducedObsAB_schmidtVec`, `exists_schmidt_parametrization`).

## Formalization Notes

None in this module; see `Papers/arxiv_2601_19126/README.md`.
-/

public section

noncomputable section

open scoped ComplexOrder Kronecker Matrix

namespace Papers.arxiv_2601_19126

/-! ### Schmidt Parametrization of Pure States and Privacy Energy (Section 3.2) -/

section SchmidtParametrization

/-- Schmidt-parametrized bipartite pure state vector
`ψ(a, b) = ∑ j, √(λ_j) * star (U_A j a) * star (U_B j b)` on `Fin N × Fin N`. -/
@[expose] def schmidtVec {N : ℕ} (lam : Fin N → ℝ) (UA UB : Matrix.unitaryGroup (Fin N) ℂ) :
    Fin N × Fin N → ℂ :=
  fun ab ↦ ∑ j : Fin N, (Real.sqrt (lam j) : ℂ) * star (UA.1 j ab.1) * star (UB.1 j ab.2)

private lemma unitary_row_orthonormal {N : ℕ} (U : Matrix.unitaryGroup (Fin N) ℂ) (j k : Fin N) :
    ∑ a : Fin N, U.1 j a * star (U.1 k a) = if j = k then 1 else 0 := by
  have hu : U.1 * U.1ᴴ = 1 := by simpa [Matrix.star_eq_conjTranspose] using U.2.2
  have hentry := congr_fun (congr_fun hu j) k
  simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] using hentry

/-- For any probability vector `lam : Fin N → ℝ` and unitaries `UA, UB`, `schmidtVec lam UA UB`
is a unit vector. -/
theorem isUnitVec_schmidtVec {N : ℕ} {lam : Fin N → ℝ}
    (hlam0 : ∀ j, 0 ≤ lam j) (hlam1 : ∑ j, lam j = 1)
    (UA UB : Matrix.unitaryGroup (Fin N) ℂ) :
    IsUnitVec (schmidtVec lam UA UB) := by
  rw [isUnitVec_iff, Fintype.sum_prod_type]
  have hnormSq (z : ℂ) : (Complex.normSq z : ℂ) = z * star z := by
    rw [Complex.star_def, Complex.mul_conj]
  have hterm (a b : Fin N) :
      (Complex.normSq (schmidtVec lam UA UB (a, b)) : ℂ) =
        ∑ j : Fin N, ∑ k : Fin N,
          (Real.sqrt (lam j) : ℂ) * star (UA.1 j a) * star (UB.1 j b) *
            ((Real.sqrt (lam k) : ℂ) * UA.1 k a * UB.1 k b) := by
    rw [hnormSq, schmidtVec, star_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [star_mul, Complex.star_def, starRingEnd_self_apply, Complex.conj_ofReal]
    ring
  suffices hcomplex :
      ((∑ a : Fin N, ∑ b : Fin N, Complex.normSq (schmidtVec lam UA UB (a, b)) : ℝ) : ℂ) = 1 from
    Complex.ofReal_injective hcomplex
  simp_rw [Complex.ofReal_sum, hterm]
  have hswap1 :
      ∑ a : Fin N, ∑ b : Fin N, ∑ j : Fin N, ∑ k : Fin N,
        (Real.sqrt (lam j) : ℂ) * star (UA.1 j a) * star (UB.1 j b) *
          ((Real.sqrt (lam k) : ℂ) * UA.1 k a * UB.1 k b) =
      ∑ j : Fin N, ∑ k : Fin N,
        (Real.sqrt (lam j) : ℂ) * (Real.sqrt (lam k) : ℂ) *
          (∑ a : Fin N, UA.1 k a * star (UA.1 j a)) *
          (∑ b : Fin N, UB.1 k b * star (UB.1 j b)) := by
    have h1 :
        ∑ a : Fin N, ∑ b : Fin N, ∑ j : Fin N, ∑ k : Fin N,
          (Real.sqrt (lam j) : ℂ) * star (UA.1 j a) * star (UB.1 j b) *
            ((Real.sqrt (lam k) : ℂ) * UA.1 k a * UB.1 k b) =
        ∑ j : Fin N, ∑ k : Fin N, ∑ a : Fin N, ∑ b : Fin N,
          (Real.sqrt (lam j) : ℂ) * star (UA.1 j a) * star (UB.1 j b) *
            ((Real.sqrt (lam k) : ℂ) * UA.1 k a * UB.1 k b) := by
      have s1 :
          ∑ a : Fin N, ∑ b : Fin N, ∑ j : Fin N, ∑ k : Fin N,
            (Real.sqrt (lam j) : ℂ) * star (UA.1 j a) * star (UB.1 j b) *
              ((Real.sqrt (lam k) : ℂ) * UA.1 k a * UB.1 k b) =
          ∑ a : Fin N, ∑ j : Fin N, ∑ b : Fin N, ∑ k : Fin N,
            (Real.sqrt (lam j) : ℂ) * star (UA.1 j a) * star (UB.1 j b) *
              ((Real.sqrt (lam k) : ℂ) * UA.1 k a * UB.1 k b) := by
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [Finset.sum_comm]
      rw [s1, Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have s2 :
          ∑ a : Fin N, ∑ b : Fin N, ∑ k : Fin N,
            (Real.sqrt (lam j) : ℂ) * star (UA.1 j a) * star (UB.1 j b) *
              ((Real.sqrt (lam k) : ℂ) * UA.1 k a * UB.1 k b) =
          ∑ a : Fin N, ∑ k : Fin N, ∑ b : Fin N,
            (Real.sqrt (lam j) : ℂ) * star (UA.1 j a) * star (UB.1 j b) *
              ((Real.sqrt (lam k) : ℂ) * UA.1 k a * UB.1 k b) := by
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [Finset.sum_comm]
      rw [s2, Finset.sum_comm]
    rw [h1]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
    calc ∑ a : Fin N, ∑ b : Fin N,
          (Real.sqrt (lam j) : ℂ) * star (UA.1 j a) * star (UB.1 j b) *
            ((Real.sqrt (lam k) : ℂ) * UA.1 k a * UB.1 k b)
        = ∑ a : Fin N,
            ((Real.sqrt (lam j) : ℂ) * (Real.sqrt (lam k) : ℂ) *
              (UA.1 k a * star (UA.1 j a))) *
            (∑ b : Fin N, UB.1 k b * star (UB.1 j b)) := by
          refine Finset.sum_congr rfl fun a _ ↦ ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun b _ ↦ by ring
      _ = (Real.sqrt (lam j) : ℂ) * (Real.sqrt (lam k) : ℂ) *
            (∑ a : Fin N, UA.1 k a * star (UA.1 j a)) *
            (∑ b : Fin N, UB.1 k b * star (UB.1 j b)) := by
          rw [← Finset.sum_mul, ← Finset.mul_sum]
  rw [hswap1]
  simp_rw [unitary_row_orthonormal, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ← Complex.ofReal_mul, Real.mul_self_sqrt (hlam0 _)]
  simp only [ite_true]
  rw [← Complex.ofReal_sum, hlam1, Complex.ofReal_one]

/-- Reduced density matrix of `schmidtVec lam UA UB` on subsystem `A` equals
`UAᴴ * diagonal lam * UA`. -/
theorem reducedLeft_schmidtVec {N : ℕ} {lam : Fin N → ℝ} (hlam0 : ∀ j, 0 ≤ lam j)
    (UA UB : Matrix.unitaryGroup (Fin N) ℂ) :
    reducedLeft (schmidtVec lam UA UB) =
      UA.1ᴴ * Matrix.diagonal (fun j : Fin N ↦ (lam j : ℂ)) * UA.1 := by
  ext a a'
  have hterm (b : Fin N) :
      schmidtVec lam UA UB (a, b) * star (schmidtVec lam UA UB (a', b)) =
        ∑ j : Fin N, ∑ k : Fin N,
          (Real.sqrt (lam j) : ℂ) * star (UA.1 j a) * star (UB.1 j b) *
            ((Real.sqrt (lam k) : ℂ) * UA.1 k a' * UB.1 k b) := by
    rw [schmidtVec, schmidtVec, star_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [star_mul, Complex.star_def, starRingEnd_self_apply, Complex.conj_ofReal]
    ring
  simp only [reducedLeft_apply, hterm]
  rw [Finset.sum_comm]
  have hrearr :
      ∑ j : Fin N, ∑ b : Fin N, ∑ k : Fin N,
        (Real.sqrt (lam j) : ℂ) * star (UA.1 j a) * star (UB.1 j b) *
          ((Real.sqrt (lam k) : ℂ) * UA.1 k a' * UB.1 k b) =
      ∑ j : Fin N, ∑ k : Fin N,
        (Real.sqrt (lam j) : ℂ) * (Real.sqrt (lam k) : ℂ) *
          star (UA.1 j a) * UA.1 k a' *
          (∑ b : Fin N, UB.1 k b * star (UB.1 j b)) := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ ↦ by ring
  rw [hrearr]
  simp_rw [unitary_row_orthonormal, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ← Complex.ofReal_mul, Real.mul_self_sqrt (hlam0 _)]
  simp [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.conjTranspose_apply, mul_assoc,
    mul_left_comm]

/-- Reduced density matrix of `schmidtVec lam UA UB` on subsystem `B` equals
`UBᴴ * diagonal lam * UB`. -/
theorem reducedRight_schmidtVec {N : ℕ} {lam : Fin N → ℝ} (hlam0 : ∀ j, 0 ≤ lam j)
    (UA UB : Matrix.unitaryGroup (Fin N) ℂ) :
    reducedRight (schmidtVec lam UA UB) =
      UB.1ᴴ * Matrix.diagonal (fun j : Fin N ↦ (lam j : ℂ)) * UB.1 := by
  have hswap : ∀ b a : Fin N, schmidtVec lam UA UB (a, b) = schmidtVec lam UB UA (b, a) := by
    intro b a
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  have hred : reducedRight (schmidtVec lam UA UB) = reducedLeft (schmidtVec lam UB UA) := by
    ext b b'
    simp only [reducedRight_apply, reducedLeft_apply, hswap]
  rw [hred]
  exact reducedLeft_schmidtVec hlam0 UB UA

/-- Entanglement entropy of `schmidtVec lam UA UB` equals the Shannon entropy
`shannonEntropyVec lam` for any nonnegative Schmidt weights `lam` without ordering assumptions. -/
theorem entanglementEntropy_schmidtVec {N : ℕ} {lam : Fin N → ℝ}
    (hlam0 : ∀ j, 0 ≤ lam j) (UA UB : Matrix.unitaryGroup (Fin N) ℂ) :
    entanglementEntropy (schmidtVec lam UA UB) = shannonEntropyVec lam := by
  let σ : Equiv.Perm (Fin N) := Fin.revPerm.trans (Tuple.sort lam)
  have hanti : Antitone (lam ∘ σ) := fun i j hij ↦
    Tuple.monotone_sort lam (Fin.rev_le_rev.mpr hij)
  let permRows : Matrix.unitaryGroup (Fin N) ℂ → Matrix.unitaryGroup (Fin N) ℂ := fun U ↦
    ⟨Matrix.of fun j a ↦ U.1 (σ j) a, by
      refine Matrix.mem_unitaryGroup_iff.mpr ?_
      rw [Matrix.star_eq_conjTranspose]
      ext j k
      rw [Matrix.mul_apply, Matrix.one_apply]
      simpa [Matrix.of_apply, Matrix.conjTranspose_apply, σ.injective.eq_iff] using
        unitary_row_orthonormal U (σ j) (σ k)⟩
  have hvec : schmidtVec (lam ∘ σ) (permRows UA) (permRows UB) = schmidtVec lam UA UB := by
    ext ⟨a, b⟩
    exact Equiv.sum_comp σ
      (fun j ↦ (Real.sqrt (lam j) : ℂ) * star (UA.1 j a) * star (UB.1 j b))
  have hlam0' : ∀ j : Fin N, 0 ≤ (lam ∘ σ) j := fun j ↦ hlam0 (σ j)
  rw [← hvec, entanglementEntropy_def, reducedLeft_schmidtVec hlam0' (permRows UA) (permRows UB)]
  set D : Matrix (Fin N) (Fin N) ℂ := Matrix.diagonal fun j : Fin N ↦ ((lam ∘ σ) j : ℂ)
  have hD_herm : D.IsHermitian :=
    Matrix.isHermitian_diagonal_of_self_adjoint (fun j : Fin N ↦ ((lam ∘ σ) j : ℂ))
      (funext fun j ↦ by simp)
  have hconj_herm : ((permRows UA).1ᴴ * D * (permRows UA).1).IsHermitian :=
    Matrix.isHermitian_conjTranspose_mul_mul (permRows UA).1 hD_herm
  have hu : (permRows UA).1 * (permRows UA).1ᴴ = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using (permRows UA).2.2
  have hchar : ((permRows UA).1ᴴ * D * (permRows UA).1).charpoly = D.charpoly := by
    have h1 := Matrix.charpoly_mul_comm ((permRows UA).1ᴴ * D) (permRows UA).1
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc (permRows UA).1 (permRows UA).1ᴴ D, hu,
      Matrix.one_mul, ← Matrix.mul_assoc] at h1
    exact h1
  have heig_eq : sortedEigvals ((permRows UA).1ᴴ * D * (permRows UA).1) hconj_herm = lam ∘ σ := by
    have heq1 := hconj_herm.sort_roots_charpoly_eq_eigenvalues₀
    have heq2 := hD_herm.sort_roots_charpoly_eq_eigenvalues₀
    rw [hchar] at heq1
    have hlist_eq : List.ofFn hconj_herm.eigenvalues₀ = List.ofFn hD_herm.eigenvalues₀ :=
      heq1.symm.trans heq2
    ext j
    have hj := congrArg (fun l : List ℝ ↦ l[j.1]?) hlist_eq
    simp [j.2] at hj
    exact hj.trans (congrFun (sortedEigvals_diagonal_of_antitone hanti) j)
  rw [hconj_herm.vonNeumannEntropy_eq_sum_negMulLog, shannonEntropyVec_def]
  let e : Fin N ≃ Fin N :=
    (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin N)))).symm.trans
      (finCongr (Fintype.card_fin N))
  rw [← e.symm.sum_comp]
  have hsum_perm : ∑ j : Fin N, Real.negMulLog ((lam ∘ σ) j) =
    ∑ j : Fin N, Real.negMulLog (lam j) :=
    Equiv.sum_comp σ (fun j ↦ Real.negMulLog (lam j))
  rw [← hsum_perm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hx : hconj_herm.eigenvalues (e.symm j) =
      sortedEigvals ((permRows UA).1ᴴ * D * (permRows UA).1) hconj_herm j := by
    simp only [e, Matrix.IsHermitian.eigenvalues, sortedEigvals_def,
      Equiv.symm_trans_apply, Equiv.symm_symm, Equiv.symm_apply_apply,
      finCongr_symm, finCongr_apply]
  rw [hx, heig_eq]

/-- **Schmidt energy representation (Section 3.2, `main.tex:382-396`)**: privacy energy of
`schmidtVec lam UA UB` under `K_φ = K_A ⊗ K_B` equals
`Re Tr(Λ^{1/2} (U_A K_A U_A†) Λ^{1/2} (U_B K_B U_B†)ᵀ)`. -/
theorem privacyEnergy_inducedObsAB_schmidtVec {N : ℕ}
    (ℰA : QuantumInformation.QuantumChannel (Fin N) (Fin N))
    (ℰB : QuantumInformation.QuantumChannel (Fin N) (Fin N))
    (φA φB : Fin N → ℂ) {lam : Fin N → ℝ}
    (UA UB : Matrix.unitaryGroup (Fin N) ℂ) :
    let sqrtLam : Matrix (Fin N) (Fin N) ℂ := Matrix.diagonal fun j ↦ (Real.sqrt (lam j) : ℂ)
    let KA : Matrix (Fin N) (Fin N) ℂ := CStarMatrix.ofMatrix.symm (inducedObsA ℰA φA)
    let KB : Matrix (Fin N) (Fin N) ℂ := CStarMatrix.ofMatrix.symm (inducedObsB ℰB φB)
    privacyEnergy (inducedObsAB ℰA ℰB φA φB) (schmidtVec lam UA UB) =
      (sqrtLam * (UA.1 * KA * UA.1ᴴ) * sqrtLam * (UB.1 * KB * UB.1ᴴ)ᵀ).trace.re := by
  intro sqrtLam KA KB
  rw [privacyEnergy_def, CStarMatrix.trace_mul_comm]
  congr 1
  have hL :
      CStarMatrix.trace (inducedObsAB ℰA ℰB φA φB * CStarMatrix.pureState (schmidtVec lam UA UB)) =
        ∑ a : Fin N, ∑ b : Fin N, ∑ a' : Fin N, ∑ b' : Fin N,
          ∑ j : Fin N, ∑ k : Fin N,
            (Real.sqrt (lam j) : ℂ) * UA.1 j a * UB.1 j b *
              ((Real.sqrt (lam k) : ℂ) * star (UA.1 k a') * star (UB.1 k b')) *
              (KA a a' * KB b b') := by
    simp only [CStarMatrix.trace_def, CStarMatrix.ofMatrix_symm_mul, inducedObsAB_def,
      CStarMatrix.pureState_def, Equiv.symm_apply_apply, Matrix.trace, Matrix.diag,
      Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Matrix.of_apply]
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
    refine Finset.sum_congr rfl fun a' _ ↦ Finset.sum_congr rfl fun b' _ ↦ ?_
    rw [schmidtVec, schmidtVec, star_sum, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [star_mul, Complex.star_def, starRingEnd_self_apply, Complex.conj_ofReal]
    dsimp only [KA, KB]
    ring
  have hR :
      (sqrtLam * (UA.1 * KA * UA.1ᴴ) * sqrtLam * (UB.1 * KB * UB.1ᴴ)ᵀ).trace =
        ∑ j : Fin N, ∑ k : Fin N, ∑ b' : Fin N, ∑ b : Fin N, ∑ a' : Fin N, ∑ a : Fin N,
          (Real.sqrt (lam j) : ℂ) * (UA.1 j a * KA a a' * star (UA.1 k a')) *
            ((Real.sqrt (lam k) : ℂ) * (UB.1 j b * KB b b' * star (UB.1 k b'))) := by
    have hentry (j : Fin N) :
        (sqrtLam * (UA.1 * KA * UA.1ᴴ) * sqrtLam * (UB.1 * KB * UB.1ᴴ)ᵀ) j j =
          ∑ k : Fin N,
            ((Real.sqrt (lam j) : ℂ) * (UA.1 * KA * UA.1ᴴ) j k * (Real.sqrt (lam k) : ℂ)) *
              (UB.1 * KB * UB.1ᴴ) j k := by
      simp only [sqrtLam, Matrix.mul_apply, Matrix.diagonal_apply, Matrix.transpose_apply,
        Finset.sum_mul, ite_mul, zero_mul, mul_ite, mul_zero, Finset.sum_ite_eq,
        Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    simp only [Matrix.trace, Matrix.diag, hentry]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b' _ ↦ Finset.sum_congr rfl fun b _ ↦
      Finset.sum_congr rfl fun a' _ ↦ Finset.sum_congr rfl fun a _ ↦ by ring
  rw [hL, hR]
  have hperm1 :
      ∑ a : Fin N, ∑ b : Fin N, ∑ a' : Fin N, ∑ b' : Fin N, ∑ j : Fin N, ∑ k : Fin N,
        (Real.sqrt (lam j) : ℂ) * UA.1 j a * UB.1 j b *
          ((Real.sqrt (lam k) : ℂ) * star (UA.1 k a') * star (UB.1 k b')) *
          (KA a a' * KB b b') =
      ∑ j : Fin N, ∑ k : Fin N, ∑ a : Fin N, ∑ b : Fin N, ∑ a' : Fin N, ∑ b' : Fin N,
        (Real.sqrt (lam j) : ℂ) * UA.1 j a * UB.1 j b *
          ((Real.sqrt (lam k) : ℂ) * star (UA.1 k a') * star (UB.1 k b')) *
          (KA a a' * KB b b') := by
    have s1 :
        ∑ a : Fin N, ∑ b : Fin N, ∑ a' : Fin N, ∑ b' : Fin N, ∑ j : Fin N, ∑ k : Fin N,
          (Real.sqrt (lam j) : ℂ) * UA.1 j a * UB.1 j b *
            ((Real.sqrt (lam k) : ℂ) * star (UA.1 k a') * star (UB.1 k b')) *
            (KA a a' * KB b b') =
        ∑ j : Fin N, ∑ a : Fin N, ∑ b : Fin N, ∑ a' : Fin N, ∑ b' : Fin N, ∑ k : Fin N,
          (Real.sqrt (lam j) : ℂ) * UA.1 j a * UB.1 j b *
            ((Real.sqrt (lam k) : ℂ) * star (UA.1 k a') * star (UB.1 k b')) *
            (KA a a' * KB b b') := by
      have p1 : ∀ a b a' : Fin N,
          ∑ b' : Fin N, ∑ j : Fin N, ∑ k : Fin N,
            (Real.sqrt (lam j) : ℂ) * UA.1 j a * UB.1 j b *
              ((Real.sqrt (lam k) : ℂ) * star (UA.1 k a') * star (UB.1 k b')) *
              (KA a a' * KB b b') =
          ∑ j : Fin N, ∑ b' : Fin N, ∑ k : Fin N,
            (Real.sqrt (lam j) : ℂ) * UA.1 j a * UB.1 j b *
              ((Real.sqrt (lam k) : ℂ) * star (UA.1 k a') * star (UB.1 k b')) *
              (KA a a' * KB b b') :=
        fun _ _ _ ↦ Finset.sum_comm
      have p2 : ∀ a b : Fin N,
          ∑ a' : Fin N, ∑ j : Fin N, ∑ b' : Fin N, ∑ k : Fin N,
            (Real.sqrt (lam j) : ℂ) * UA.1 j a * UB.1 j b *
              ((Real.sqrt (lam k) : ℂ) * star (UA.1 k a') * star (UB.1 k b')) *
              (KA a a' * KB b b') =
          ∑ j : Fin N, ∑ a' : Fin N, ∑ b' : Fin N, ∑ k : Fin N,
            (Real.sqrt (lam j) : ℂ) * UA.1 j a * UB.1 j b *
              ((Real.sqrt (lam k) : ℂ) * star (UA.1 k a') * star (UB.1 k b')) *
              (KA a a' * KB b b') :=
        fun _ _ ↦ Finset.sum_comm
      have p3 : ∀ a : Fin N,
          ∑ b : Fin N, ∑ j : Fin N, ∑ a' : Fin N, ∑ b' : Fin N, ∑ k : Fin N,
            (Real.sqrt (lam j) : ℂ) * UA.1 j a * UB.1 j b *
              ((Real.sqrt (lam k) : ℂ) * star (UA.1 k a') * star (UB.1 k b')) *
              (KA a a' * KB b b') =
          ∑ j : Fin N, ∑ b : Fin N, ∑ a' : Fin N, ∑ b' : Fin N, ∑ k : Fin N,
            (Real.sqrt (lam j) : ℂ) * UA.1 j a * UB.1 j b *
              ((Real.sqrt (lam k) : ℂ) * star (UA.1 k a') * star (UB.1 k b')) *
              (KA a a' * KB b b') :=
        fun _ ↦ Finset.sum_comm
      simp_rw [p1, p2, p3]
      exact Finset.sum_comm
    rw [s1]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have p1 : ∀ a b a' : Fin N,
        ∑ b' : Fin N, ∑ k : Fin N,
          (Real.sqrt (lam j) : ℂ) * UA.1 j a * UB.1 j b *
            ((Real.sqrt (lam k) : ℂ) * star (UA.1 k a') * star (UB.1 k b')) *
            (KA a a' * KB b b') =
        ∑ k : Fin N, ∑ b' : Fin N,
          (Real.sqrt (lam j) : ℂ) * UA.1 j a * UB.1 j b *
            ((Real.sqrt (lam k) : ℂ) * star (UA.1 k a') * star (UB.1 k b')) *
            (KA a a' * KB b b') :=
      fun _ _ _ ↦ Finset.sum_comm
    have p2 : ∀ a b : Fin N,
        ∑ a' : Fin N, ∑ k : Fin N, ∑ b' : Fin N,
          (Real.sqrt (lam j) : ℂ) * UA.1 j a * UB.1 j b *
            ((Real.sqrt (lam k) : ℂ) * star (UA.1 k a') * star (UB.1 k b')) *
            (KA a a' * KB b b') =
        ∑ k : Fin N, ∑ a' : Fin N, ∑ b' : Fin N,
          (Real.sqrt (lam j) : ℂ) * UA.1 j a * UB.1 j b *
            ((Real.sqrt (lam k) : ℂ) * star (UA.1 k a') * star (UB.1 k b')) *
            (KA a a' * KB b b') :=
      fun _ _ ↦ Finset.sum_comm
    have p3 : ∀ a : Fin N,
        ∑ b : Fin N, ∑ k : Fin N, ∑ a' : Fin N, ∑ b' : Fin N,
          (Real.sqrt (lam j) : ℂ) * UA.1 j a * UB.1 j b *
            ((Real.sqrt (lam k) : ℂ) * star (UA.1 k a') * star (UB.1 k b')) *
            (KA a a' * KB b b') =
        ∑ k : Fin N, ∑ b : Fin N, ∑ a' : Fin N, ∑ b' : Fin N,
          (Real.sqrt (lam j) : ℂ) * UA.1 j a * UB.1 j b *
            ((Real.sqrt (lam k) : ℂ) * star (UA.1 k a') * star (UB.1 k b')) *
            (KA a a' * KB b b') :=
      fun _ ↦ Finset.sum_comm
    simp_rw [p1, p2, p3]
    exact Finset.sum_comm
  rw [hperm1]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
  have hswap4 : ∀ f : Fin N → Fin N → Fin N → Fin N → ℂ,
      ∑ a : Fin N, ∑ b : Fin N, ∑ a' : Fin N, ∑ b' : Fin N, f a b a' b' =
        ∑ b' : Fin N, ∑ b : Fin N, ∑ a' : Fin N, ∑ a : Fin N, f a b a' b' := by
    intro f
    have s1 : ∀ a b : Fin N, ∑ a' : Fin N, ∑ b' : Fin N, f a b a' b' =
        ∑ b' : Fin N, ∑ a' : Fin N, f a b a' b' := fun _ _ ↦ Finset.sum_comm
    have s2 : ∀ a : Fin N, ∑ b : Fin N, ∑ b' : Fin N, ∑ a' : Fin N, f a b a' b' =
        ∑ b' : Fin N, ∑ b : Fin N, ∑ a' : Fin N, f a b a' b' := fun _ ↦ Finset.sum_comm
    simp_rw [s1, s2]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b' _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ ↦ Finset.sum_comm
  rw [hswap4]
  refine Finset.sum_congr rfl fun b' _ ↦ Finset.sum_congr rfl fun b _ ↦
    Finset.sum_congr rfl fun a' _ ↦ Finset.sum_congr rfl fun a _ ↦ by ring

/-- **Schmidt decomposition existence (`main.tex:382-385`)**: every bipartite unit vector
`ψ : Fin N × Fin N → ℂ` admits nonincreasing Schmidt weights `lam : Fin N → ℝ` (`lam_j ≥ 0`,
`∑ lam_j = 1`, `shannonEntropyVec lam = entanglementEntropy ψ`) and unitaries
`UA, UB : Matrix.unitaryGroup (Fin N) ℂ` such that `ψ = schmidtVec lam UA UB`. -/
theorem exists_schmidt_parametrization {N : ℕ} {ψ : Fin N × Fin N → ℂ} (hψ : IsUnitVec ψ) :
    ∃ (lam : Fin N → ℝ) (UA UB : Matrix.unitaryGroup (Fin N) ℂ),
      (∀ j, 0 ≤ lam j) ∧ Antitone lam ∧ ∑ j, lam j = 1 ∧
      shannonEntropyVec lam = entanglementEntropy ψ ∧
      ψ = schmidtVec lam UA UB := by
  set ρA : Matrix (Fin N) (Fin N) ℂ := reducedLeft ψ
  have hρA_dm : ρA.IsDensityMatrix := hψ.isDensityMatrix_reducedLeft
  have hρA_psd : ρA.PosSemidef := hρA_dm.posSemidef
  have hρA_herm : ρA.IsHermitian := hρA_psd.isHermitian
  set lam : Fin N → ℝ := sortedEigvals ρA hρA_herm
  let e : Fin N ≃ Fin N :=
    (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin N)))).symm.trans
      (finCongr (Fintype.card_fin N))
  have heig_e (j : Fin N) : hρA_herm.eigenvalues (e.symm j) = lam j := by
    simp only [e, lam, Matrix.IsHermitian.eigenvalues, sortedEigvals_def,
      Equiv.symm_trans_apply, Equiv.symm_symm, Equiv.symm_apply_apply,
      finCongr_symm, finCongr_apply]
  have hlam0 : ∀ j : Fin N, 0 ≤ lam j := fun j ↦ by
    rw [← heig_e j]; exact hρA_psd.eigenvalues_nonneg _
  have hlam_anti : Antitone lam := sortedEigvals_antitone hρA_herm
  have hlam1 : ∑ j : Fin N, lam j = 1 := by
    have htr : ρA.trace = 1 := hρA_dm.trace
    rw [hρA_herm.trace_eq_sum_eigenvalues, ← e.symm.sum_comp] at htr
    have hsum_c : (∑ j : Fin N, (lam j : ℂ)) = 1 := by
      rw [← htr]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [heig_e j]
      rfl
    rw [← Complex.ofReal_sum] at hsum_c
    exact Complex.ofReal_injective hsum_c
  have hent : shannonEntropyVec lam = entanglementEntropy ψ := by
    rw [entanglementEntropy_def, hρA_herm.vonNeumannEntropy_eq_sum_negMulLog,
      shannonEntropyVec_def]
    have hsum_ent :
        ∑ i : Fin N, Real.negMulLog (hρA_herm.eigenvalues i) =
          ∑ j : Fin N, Real.negMulLog (lam j) := by
      rw [← e.symm.sum_comp]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [heig_e j]
    exact hsum_ent.symm
  let UA_mat : Matrix (Fin N) (Fin N) ℂ := fun j a ↦ star (hermEigvec hρA_herm j a)
  have hUA_unit : UA_mat ∈ Matrix.unitaryGroup (Fin N) ℂ := by
    refine Matrix.mem_unitaryGroup_iff.mpr ?_
    ext j k
    rw [Matrix.mul_apply, Matrix.one_apply, ← orthonormal_hermEigvec hρA_herm j k]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    change UA_mat j a * star (UA_mat k a) = star (hermEigvec hρA_herm j a) * hermEigvec hρA_herm k a
    dsimp only [UA_mat]
    rw [star_star]
  let UA : Matrix.unitaryGroup (Fin N) ℂ := ⟨UA_mat, hUA_unit⟩
  let uB_raw : Fin N → Fin N → ℂ := fun j b ↦
    if 0 < lam j then
      ((Real.sqrt (lam j))⁻¹ : ℂ) * ∑ a : Fin N, UA_mat j a * ψ (a, b)
    else 0
  have hρA_conj_eig (j : Fin N) :
      ∑ a : Fin N, ∑ a' : Fin N, UA_mat j a * ρA a a' * star (UA_mat j a') = (lam j : ℂ) := by
    have hinner :
        ∑ a : Fin N, UA_mat j a * ∑ a' : Fin N, ρA a a' * star (UA_mat j a') =
          (lam j : ℂ) * ∑ a : Fin N, star (hermEigvec hρA_herm j a) * hermEigvec hρA_herm j a := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      have ha := congr_fun (mulVec_hermEigvec hρA_herm j) a
      have hrow : ∑ a' : Fin N, ρA a a' * hermEigvec hρA_herm j a' =
          (lam j : ℂ) * hermEigvec hρA_herm j a := by
        simpa [Matrix.mulVec, dotProduct] using ha
      have hsym_row : ∑ a' : Fin N, ρA a a' * star (UA_mat j a') =
          (lam j : ℂ) * hermEigvec hρA_herm j a := by
        calc ∑ a' : Fin N, ρA a a' * star (UA_mat j a')
            = ∑ a' : Fin N, ρA a a' * hermEigvec hρA_herm j a' := by
              refine Finset.sum_congr rfl fun a' _ ↦ ?_
              dsimp only [UA_mat]
              rw [star_star]
          _ = (lam j : ℂ) * hermEigvec hρA_herm j a := hrow
      calc UA_mat j a * ∑ a' : Fin N, ρA a a' * star (UA_mat j a')
          = star (hermEigvec hρA_herm j a) * ((lam j : ℂ) * hermEigvec hρA_herm j a) := by
            rw [hsym_row]
        _ = (lam j : ℂ) * (star (hermEigvec hρA_herm j a) * hermEigvec hρA_herm j a) := by
            ring
    calc ∑ a : Fin N, ∑ a' : Fin N, UA_mat j a * ρA a a' * star (UA_mat j a')
        = ∑ a : Fin N, UA_mat j a * ∑ a' : Fin N, ρA a a' * star (UA_mat j a') := by
          simp only [Finset.mul_sum, mul_assoc]
      _ = (lam j : ℂ) * ∑ a : Fin N, star (hermEigvec hρA_herm j a) * hermEigvec hρA_herm j a :=
          hinner
      _ = (lam j : ℂ) := by rw [orthonormal_hermEigvec]; simp
  have hρA_off_eig {j k : Fin N} (hjk : j ≠ k) :
      ∑ a : Fin N, ∑ a' : Fin N, UA_mat j a * ρA a a' * star (UA_mat k a') = 0 := by
    have hinner :
        ∑ a : Fin N, UA_mat j a * ∑ a' : Fin N, ρA a a' * star (UA_mat k a') =
          (lam k : ℂ) * ∑ a : Fin N, star (hermEigvec hρA_herm j a) * hermEigvec hρA_herm k a := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      have ha := congr_fun (mulVec_hermEigvec hρA_herm k) a
      have hrow : ∑ a' : Fin N, ρA a a' * hermEigvec hρA_herm k a' =
          (lam k : ℂ) * hermEigvec hρA_herm k a := by
        simpa [Matrix.mulVec, dotProduct] using ha
      have hsym_row : ∑ a' : Fin N, ρA a a' * star (UA_mat k a') =
          (lam k : ℂ) * hermEigvec hρA_herm k a := by
        calc ∑ a' : Fin N, ρA a a' * star (UA_mat k a')
            = ∑ a' : Fin N, ρA a a' * hermEigvec hρA_herm k a' := by
              refine Finset.sum_congr rfl fun a' _ ↦ ?_
              dsimp only [UA_mat]
              rw [star_star]
          _ = (lam k : ℂ) * hermEigvec hρA_herm k a := hrow
      calc UA_mat j a * ∑ a' : Fin N, ρA a a' * star (UA_mat k a')
          = star (hermEigvec hρA_herm j a) * ((lam k : ℂ) * hermEigvec hρA_herm k a) := by
            rw [hsym_row]
        _ = (lam k : ℂ) * (star (hermEigvec hρA_herm j a) * hermEigvec hρA_herm k a) := by
            ring
    calc ∑ a : Fin N, ∑ a' : Fin N, UA_mat j a * ρA a a' * star (UA_mat k a')
        = ∑ a : Fin N, UA_mat j a * ∑ a' : Fin N, ρA a a' * star (UA_mat k a') := by
          simp only [Finset.mul_sum, mul_assoc]
      _ = (lam k : ℂ) * ∑ a : Fin N, star (hermEigvec hρA_herm j a) * hermEigvec hρA_herm k a :=
          hinner
      _ = 0 := by rw [orthonormal_hermEigvec, ite_eq_right (fun h ↦ absurd h hjk), mul_zero]
  let supp : Set (Fin N) := { j | 0 < lam j }
  let vLp : Fin N → EuclideanSpace ℂ (Fin N) := fun j ↦ WithLp.toLp 2 (fun b ↦ uB_raw j b)
  have hv_orth : Orthonormal ℂ (supp.domRestrict vLp) := by
    rw [orthonormal_iff_ite]
    rintro ⟨j, hj⟩ ⟨k, hk⟩
    have hjpos : 0 < lam j := hj
    have hkpos : 0 < lam k := hk
    rw [PiLp.inner_apply]
    have hterm_inner (b : Fin N) :
        inner ℂ ((supp.domRestrict vLp ⟨j, hj⟩).ofLp b) ((supp.domRestrict vLp ⟨k, hk⟩).ofLp b) =
          uB_raw k b * star (uB_raw j b) := by
      simp only [Set.domRestrict_apply, vLp, WithLp.ofLp_toLp, RCLike.inner_apply]
      rw [← Complex.star_def, mul_comm]
    simp_rw [hterm_inner]
    have hexp :
        ∑ b : Fin N, uB_raw k b * star (uB_raw j b) =
          ((Real.sqrt (lam k))⁻¹ : ℂ) * ((Real.sqrt (lam j))⁻¹ : ℂ) *
            (∑ a : Fin N, ∑ a' : Fin N, UA_mat k a * ρA a a' * star (UA_mat j a')) := by
      have hb_term (b : Fin N) :
          uB_raw k b * star (uB_raw j b) =
            ((Real.sqrt (lam k))⁻¹ : ℂ) * ((Real.sqrt (lam j))⁻¹ : ℂ) *
              (∑ a : Fin N, ∑ a' : Fin N,
                UA_mat k a * (ψ (a, b) * star (ψ (a', b))) * star (UA_mat j a')) := by
        dsimp only [uB_raw]
        simp only [hjpos, hkpos, ite_true, star_mul, star_sum, map_inv₀,
          Complex.star_def, Complex.conj_ofReal, Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun a' _ ↦ by ring
      simp_rw [hb_term, ← Finset.mul_sum]
      congr 1
      simp only [ρA, reducedLeft_apply]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a' _ ↦ ?_
      simp only [Finset.mul_sum, Finset.sum_mul, mul_assoc]
    rw [hexp]
    by_cases hjk : j = k
    · subst hjk
      simp only [ite_true, hρA_conj_eig j]
      exact_mod_cast (show (Real.sqrt (lam j))⁻¹ * (Real.sqrt (lam j))⁻¹ * lam j = 1 by
        rw [← mul_inv, Real.mul_self_sqrt hjpos.le, inv_mul_cancel₀ hjpos.ne'])
    · have hsub : (⟨j, hj⟩ : supp) ≠ ⟨k, hk⟩ := fun h ↦ hjk (Subtype.mk.inj h)
      rw [ite_eq_right (fun h ↦ absurd h hsub), hρA_off_eig (Ne.symm hjk), mul_zero]
  obtain ⟨bB, hbB⟩ := hv_orth.exists_orthonormalBasis_extension_of_card_eq finrank_euclideanSpace
  let UB_mat : Matrix (Fin N) (Fin N) ℂ := fun j b ↦ star ((bB j).ofLp b)
  have hUB_unit : UB_mat ∈ Matrix.unitaryGroup (Fin N) ℂ := by
    refine Matrix.mem_unitaryGroup_iff.mpr ?_
    ext j k
    have horth := orthonormal_iff_ite.mp bB.orthonormal j k
    rw [PiLp.inner_apply] at horth
    rw [Matrix.mul_apply, Matrix.one_apply, ← horth]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    change UB_mat j b * star (UB_mat k b) = inner ℂ ((bB j).ofLp b) ((bB k).ofLp b)
    dsimp only [UB_mat]
    simp only [RCLike.inner_apply]
    rw [← Complex.star_def, star_star, mul_comm]
  let UB : Matrix.unitaryGroup (Fin N) ℂ := ⟨UB_mat, hUB_unit⟩
  refine ⟨lam, UA, UB, hlam0, hlam_anti, hlam1, hent, ?_⟩
  ext ⟨a, b⟩
  have hzero_outside : ∀ j : Fin N, ¬0 < lam j →
      (Real.sqrt (lam j) : ℂ) * star (UA.1 j a) * star (UB.1 j b) = 0 := by
    intro j hj
    have hle0 : lam j ≤ 0 := not_lt.mp hj
    have heq0 : lam j = 0 := le_antisymm hle0 (hlam0 j)
    simp [heq0]
  have hinside : ∀ j : Fin N, 0 < lam j →
      (Real.sqrt (lam j) : ℂ) * star (UA.1 j a) * star (UB.1 j b) =
        star (UA_mat j a) * ∑ a' : Fin N, UA_mat j a' * ψ (a', b) := by
    intro j hj
    have hb_eq : star (UB.1 j b) = uB_raw j b := by
      have h1 := congr_arg (fun v : EuclideanSpace ℂ (Fin N) ↦ WithLp.ofLp v b) (hbB j hj)
      change star (star ((bB j).ofLp b)) = _
      rw [star_star]
      simpa [vLp] using h1
    rw [hb_eq]
    dsimp only [uB_raw, UA]
    simp only [hj, ite_true]
    have hcancel : (Real.sqrt (lam j) : ℂ) * ((Real.sqrt (lam j))⁻¹ : ℂ) = 1 := by
      exact_mod_cast mul_inv_cancel₀ (Real.sqrt_pos.mpr hj).ne'
    calc (Real.sqrt (lam j) : ℂ) * star (UA_mat j a) *
          (((Real.sqrt (lam j))⁻¹ : ℂ) * ∑ a' : Fin N, UA_mat j a' * ψ (a', b))
        = ((Real.sqrt (lam j) : ℂ) * ((Real.sqrt (lam j))⁻¹ : ℂ)) *
            (star (UA_mat j a) * ∑ a' : Fin N, UA_mat j a' * ψ (a', b)) := by ring
      _ = star (UA_mat j a) * ∑ a' : Fin N, UA_mat j a' * ψ (a', b) := by rw [hcancel, one_mul]
  have hsum_eq :
      schmidtVec lam UA UB (a, b) =
        ∑ j : Fin N, star (UA_mat j a) * ∑ a' : Fin N, UA_mat j a' * ψ (a', b) := by
    rw [schmidtVec]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hj : 0 < lam j
    · exact hinside j hj
    · rw [hzero_outside j hj]
      have hle0 : lam j ≤ 0 := not_lt.mp hj
      have heq0 : lam j = 0 := le_antisymm hle0 (hlam0 j)
      have hdiag0 : ∑ r : Fin N, ∑ r' : Fin N, UA_mat j r * ρA r r' * star (UA_mat j r') = 0 := by
        rw [hρA_conj_eig j, heq0, Complex.ofReal_zero]
      have hnorm0 :
          ∑ b' : Fin N, Complex.normSq (∑ a' : Fin N, UA_mat j a' * ψ (a', b')) = 0 := by
        have hcomplex :
            ((∑ b' : Fin N,
              Complex.normSq (∑ a' : Fin N, UA_mat j a' * ψ (a', b')) : ℝ) : ℂ) = 0 := by
          have hns (z : ℂ) : (Complex.normSq z : ℂ) = z * star z := by
            rw [Complex.star_def, Complex.mul_conj]
          simp_rw [Complex.ofReal_sum, hns]
          have hrearr :
              ∑ b' : Fin N,
                (∑ r : Fin N, UA_mat j r * ψ (r, b')) *
                  star (∑ r' : Fin N, UA_mat j r' * ψ (r', b')) =
              ∑ r : Fin N, ∑ r' : Fin N, UA_mat j r * ρA r r' * star (UA_mat j r') := by
            have hb_prod (b' : Fin N) :
                (∑ r : Fin N, UA_mat j r * ψ (r, b')) *
                  star (∑ r' : Fin N, UA_mat j r' * ψ (r', b')) =
                ∑ r : Fin N, ∑ r' : Fin N,
                  UA_mat j r * (ψ (r, b') * star (ψ (r', b'))) * star (UA_mat j r') := by
              rw [star_sum, Finset.sum_mul]
              refine Finset.sum_congr rfl fun r _ ↦ ?_
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun r' _ ↦ ?_
              rw [star_mul]
              ring
            simp_rw [hb_prod]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun r _ ↦ ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun r' _ ↦ ?_
            simp only [ρA, reducedLeft_apply, Finset.mul_sum, Finset.sum_mul, mul_assoc]
          rw [hrearr, hdiag0]
        exact Complex.ofReal_injective hcomplex
      have hterm0 : ∑ a' : Fin N, UA_mat j a' * ψ (a', b) = 0 := by
        have hle := Finset.single_le_sum
          (fun b' _ ↦ Complex.normSq_nonneg (∑ a' : Fin N, UA_mat j a' * ψ (a', b')))
          (Finset.mem_univ b)
        rw [hnorm0] at hle
        exact Complex.normSq_eq_zero.mp (le_antisymm hle (Complex.normSq_nonneg _))
      rw [hterm0, mul_zero]
  rw [hsum_eq]
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  have hcol_orth (a' : Fin N) :
      ∑ j : Fin N, star (UA_mat j a) * UA_mat j a' = if a = a' then 1 else 0 := by
    have hu : UA_matᴴ * UA_mat = 1 := (Matrix.mem_unitaryGroup_iff'.mp hUA_unit)
    have hentry := congr_fun (congr_fun hu a) a'
    simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] using hentry
  have hfactor (a' : Fin N) :
      ∑ j : Fin N, star (UA_mat j a) * (UA_mat j a' * ψ (a', b)) =
        (if a = a' then 1 else 0) * ψ (a', b) := by
    rw [← hcol_orth a']
    simp only [Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  simp_rw [hfactor, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]

/-- **Zero entanglement entropy characterizes separable pure states**:
`E(ψ) = 0` if and only if `ψ` factors as a tensor product `u ⊗ v` of unit vectors. -/
theorem entanglementEntropy_eq_zero_iff_separable {N : ℕ}
    {ψ : Fin N × Fin N → ℂ} (hψ : IsUnitVec ψ) :
    entanglementEntropy ψ = 0 ↔
      ∃ (u v : Fin N → ℂ), IsUnitVec u ∧ IsUnitVec v ∧ ψ = fun p ↦ u p.1 * v p.2 := by
  constructor
  · intro hent
    obtain ⟨lam, UA, UB, hlam0, _, hlam1, hshannon, rfl⟩ := exists_schmidt_parametrization hψ
    have hsh0 : ∑ j : Fin N, Real.negMulLog (lam j) = 0 := by
      simpa only [shannonEntropyVec_def, hent] using hshannon
    have hterm_nonneg : ∀ j ∈ Finset.univ, 0 ≤ Real.negMulLog (lam j) := fun j _ ↦
      Real.negMulLog_nonneg (hlam0 j)
        ((Finset.single_le_sum (fun i _ ↦ hlam0 i) (Finset.mem_univ j)).trans_eq hlam1)
    have hterm0 : ∀ j : Fin N, lam j = 0 ∨ lam j = 1 := by
      intro j
      have h0 := (Finset.sum_eq_zero_iff_of_nonneg hterm_nonneg).mp hsh0 j (Finset.mem_univ j)
      rw [Real.negMulLog_def] at h0
      dsimp only at h0
      rw [mul_eq_zero, neg_eq_zero, Real.log_eq_zero] at h0
      rcases h0 with h | h | h | h
      · exact Or.inl h
      · exact Or.inl h
      · exact Or.inr h
      · linarith [hlam0 j]
    have hex_j0 : ∃ j₀ : Fin N, lam j₀ = 1 := by
      by_contra hno
      have hall0 : ∀ j : Fin N, lam j = 0 := fun j ↦
        (hterm0 j).resolve_right fun h1 ↦ hno ⟨j, h1⟩
      have hsum0 : ∑ j : Fin N, lam j = 0 := Finset.sum_eq_zero fun j _ ↦ hall0 j
      linarith
    obtain ⟨j₀, hj₀⟩ := hex_j0
    have hother0 : ∀ j : Fin N, j ≠ j₀ → lam j = 0 := by
      intro j hj
      rcases hterm0 j with h0 | h1
      · exact h0
      · have hle : lam j₀ + lam j ≤ ∑ i : Fin N, lam i := by
          have hsub : ({j₀, j} : Finset (Fin N)) ⊆ Finset.univ := Finset.subset_univ _
          have hs := Finset.sum_le_sum_of_subset_of_nonneg hsub fun i _ _ ↦ hlam0 i
          rwa [Finset.sum_pair hj.symm] at hs
        linarith
    have hunit_row : ∀ (U : Matrix.unitaryGroup (Fin N) ℂ) (j : Fin N),
        IsUnitVec (fun a : Fin N ↦ star (U.1 j a)) := by
      intro U j
      rw [isUnitVec_iff]
      apply Complex.ofReal_injective
      have hns (z : ℂ) : (Complex.normSq (star z) : ℂ) = z * star z := by
        rw [Complex.star_def, Complex.normSq_conj, Complex.mul_conj]
      simp_rw [Complex.ofReal_sum, hns]
      simpa using unitary_row_orthonormal U j j
    refine ⟨fun a ↦ star (UA.1 j₀ a), fun b ↦ star (UB.1 j₀ b),
      hunit_row UA j₀, hunit_row UB j₀, ?_⟩
    ext ⟨a, b⟩
    simp only [schmidtVec]
    rw [Fintype.sum_eq_single j₀]
    · simp [hj₀]
    · intro j hj
      simp [hother0 j hj]
  · rintro ⟨u, v, hu, hv, rfl⟩
    exact entanglementEntropy_prod hu hv

end SchmidtParametrization

end Papers.arxiv_2601_19126
