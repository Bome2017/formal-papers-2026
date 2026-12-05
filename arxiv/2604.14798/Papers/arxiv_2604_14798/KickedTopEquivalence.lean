module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Amaro-Alcalá, Carlos Pineda,
   "Integrable, Mixed, and Chaotic Dynamics in a Single All-to-All Ising Spin Model",
   arXiv:2604.14798 (v1), https://arxiv.org/abs/2604.14798v1, DOI:
   https://doi.org/10.1088/1751-8121/ae5ff8. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2604_14798.SpinAlgebra
public import Papers.arxiv_2604_14798.SymmetrySectors

import PaperLib.LinearAlgebra.QuantumInformation.Basic
import PaperLib.LinearAlgebra.QuantumInformation.PauliGroup
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Analysis.Real.Pi.Bounds
import TauCeti.Analysis.Normed.Algebra.Exponential
import TauCeti.Analysis.Normed.Operator.Exponential
import TauCeti.Data.Sym.Basic
import TauCeti.Geometry.Manifold.Instances.UnitsOfNormedAlgebra
import TauCeti.LinearAlgebra.SymmetricPower.Basis
import TauCeti.RepresentationTheory.Continuous.Schur
import TauCeti.RepresentationTheory.SU2.Differential
import TauCeti.RepresentationTheory.SymmetricPower

/-!
# Equivalence of All-to-All Ising Symmetry Sectors and Spin-$j$ Quantum Kicked Tops

Proves the sector-by-sector equivalence between the all-to-all kicked Ising Floquet operator
$U_{\mathrm{KA}}(\tau_{\mathrm{A}}, b_x)$ on `QuantumInformation.QubitSpace N` and spin-$j$
($j = d/2$, dimension $d + 1$) quantum kicked tops $U_{\mathrm{KT}}^{(d)}(\tau_{\mathrm{T}},
\alpha)$ on `EuclideanSpace ℂ (Fin (d + 1))`, establishes the Casimir eigenvalue $j(j + 1)$,
assembles the orthogonal direct-sum block decomposition, proves exact and asymptotic perturbation
bounds, and records finite-dimensional counterexamples to the parameter-mapping discrepancy in
Eq. (`\label{eq:transformation-parameter}`, `summary.tex:470`) of `arXiv:2604.14798v1`, under
standard Lean axioms.

## Main declarations

- `Papers.arxiv_2604_14798.opExp_comp_intertwine`, `opExp_restrict`: intertwining and
  subspace-restriction laws for finite-dimensional operator exponentials.
- `Papers.arxiv_2604_14798.ataFloquetUnitary_mem_of_mem`: $\mathrm{SU}(2)$-subrepresentation
  invariance of $H_{\mathrm{A}}$, $H_{\mathrm{K}}$, $\mathbf{J}^2$, and $U_{\mathrm{KA}}$.
- `Papers.arxiv_2604_14798.spinCasimir_eq`, `totalSpinSq_restrict_eq`: Casimir eigenvalue
  $\mathbf{J}^2 = \frac{d}{2}\bigl(\frac{d}{2} + 1\bigr)\mathbb{1}$ on `symPowerModel d` and
  on every spin-$d/2$ sector.
- `Papers.arxiv_2604_14798.ataFloquetUnitary_intertwine_kickedTop`,
  `ataFloquetUnitary_restrict_conj_eq_kickedTop`,
  `ataFloquetUnitary_orthogonal_kickedTop_decomposition`: single-sector and full orthogonal
  direct-sum equivalence with $\alpha = 2 b_x$ and $\tau_{\mathrm{T}}^{(d)} = 2 \tau_{\mathrm{A}}
  (d + 1)$ and global phase $e^{i \tau_{\mathrm{A}} N / 2}$.
- `Papers.arxiv_2604_14798.kickedTopFloquet_wrong_params_ne`: Case-1 counterexample showing the
  paper's parameter formula (`\label{eq:transformation-parameter}`, `summary.tex:470`) disagrees
  with the true kicked-top evolution even up to any global scalar phase.
- `Papers.arxiv_2604_14798.isingChainFloquet`, `perturbedAtaFloquet`,
  `perturbedAtaFloquet_randomChain_eq`, `isBigO_opExp_perturbation`: nearest-neighbour Floquet
  operator, perturbed evolution, exact Ising-chain exponential factorization, and small-$\delta$
  Trotter asymptotic.

## Source correspondence

- `summary.tex` (`arXiv:2604.14798v1`):
  - Eqs.,:
    `ataFloquetUnitary_orthogonal_kickedTop_decomposition`
  - Eq.: `spinCasimir_eq`, `totalSpinSq_restrict_eq`
  - Eqs.,: `isingChainFloquet`
  - Eqs.,:
    `ataFloquetUnitary_intertwine_kickedTop`, `ataFloquetUnitary_restrict_conj_eq_kickedTop`,
    `kickedTopFloquet_wrong_params_ne`
  - Eqs.,:
    `perturbedAtaFloquet`, `perturbedAtaFloquet_randomChain_eq`, `isBigO_opExp_perturbation`

## Formalization Notes

See `README.md#formalization-notes` for the parameter-mapping error in
`\label{eq:transformation-parameter}` (`summary.tex:470`) refuted in
`kickedTopFloquet_wrong_params_ne`.
-/

public section

open scoped BigOperators DirectSum InnerProductSpace Matrix

namespace Papers.arxiv_2604_14798

open QuantumInformation TauCeti TauCeti.SU2

section SubspaceInvarianceAndExponential

/-- Any linear intertwiner $\varphi \circ A = B \circ \varphi$ intertwines the operator
exponentials: $\varphi \circ \exp(A) = \exp(B) \circ \varphi$. -/
theorem opExp_comp_intertwine {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E] [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
    (φ : E →ₗ[ℂ] F) (A : E →ₗ[ℂ] E) (B : F →ₗ[ℂ] F) (h : φ ∘ₗ A = B ∘ₗ φ) :
    φ ∘ₗ opExp A = opExp B ∘ₗ φ := by
  have : CompleteSpace E := FiniteDimensional.completeSpace ℂ E
  have : CompleteSpace F := FiniteDimensional.completeSpace ℂ F
  let φc : E →L[ℂ] F := φ.toContinuousLinearMap
  let Ac : E →L[ℂ] E := Module.End.toContinuousLinearMap E A
  let Bc : F →L[ℂ] F := Module.End.toContinuousLinearMap F B
  have hpow (n : ℕ) (v : E) : φc ((Ac ^ n) v) = (Bc ^ n) (φc v) := by
    induction n generalizing v with
    | zero => rfl
    | succ n ih =>
      rw [pow_succ, mul_apply_eq_comp, ih (Ac v), pow_succ, mul_apply_eq_comp]
      congr 1; exact DFunLike.congr_fun h v
  ext v
  have hL : HasSum (fun n : ℕ ↦ ((n.factorial : ℂ)⁻¹) • φc ((Ac ^ n) v)) (φc (opExp A v)) := by
    have hs := ((NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) Ac).mapL
      (ContinuousLinearMap.apply ℂ E v)).mapL φc
    simpa only [ContinuousLinearMap.apply_apply, smul_apply, map_smul,
      Ac, ← toContinuousLinearMap_opExp, Module.End.toContinuousLinearMap_apply] using hs
  have hR : HasSum (fun n : ℕ ↦ ((n.factorial : ℂ)⁻¹) • (Bc ^ n) (φc v)) (opExp B (φc v)) := by
    have hs := (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) Bc).mapL
      (ContinuousLinearMap.apply ℂ F (φc v))
    simpa only [ContinuousLinearMap.apply_apply, smul_apply,
      Bc, ← toContinuousLinearMap_opExp, Module.End.toContinuousLinearMap_apply] using hs
  simp_rw [hpow] at hL
  exact hL.unique hR

/-- If a submodule $S$ is invariant under $A$, it is invariant under $\exp(A)$. -/
theorem opExp_mem_of_mem {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E] {S : Submodule ℂ E} {A : E →ₗ[ℂ] E} (hA : ∀ v ∈ S, A v ∈ S)
    {v : E} (hv : v ∈ S) : opExp A v ∈ S := by
  have hint : S.subtype ∘ₗ opExp (A.restrict hA) = opExp A ∘ₗ S.subtype :=
    opExp_comp_intertwine S.subtype (A.restrict hA) A rfl
  have hv' := DFunLike.congr_fun hint ⟨v, hv⟩
  rw [LinearMap.comp_apply, LinearMap.comp_apply, Submodule.subtype_apply,
    Submodule.subtype_apply] at hv'
  rw [← hv']
  exact (opExp (A.restrict hA) ⟨v, hv⟩).2

/-- Restricting $\exp(A)$ to an $A$-invariant submodule equals $\exp(A|_S)$. -/
theorem opExp_restrict {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E] {S : Submodule ℂ E} {A : E →ₗ[ℂ] E} (hA : ∀ v ∈ S, A v ∈ S)
    (hExp : ∀ v ∈ S, opExp A v ∈ S := fun _ hv ↦ opExp_mem_of_mem hA hv) :
    (opExp A).restrict hExp = opExp (A.restrict hA) := by
  apply LinearMap.ext fun v ↦ Subtype.ext ?_
  have hint := opExp_comp_intertwine S.subtype (A.restrict hA) A rfl
  simpa only [LinearMap.comp_apply, Submodule.subtype_apply, LinearMap.restrict_apply] using
    (DFunLike.congr_fun hint v).symm

/-- Every $\mathrm{SU}(2)$ subrepresentation is invariant under $J_z^2$. -/
lemma collectiveSpinZ_sq_mem_of_mem {N : ℕ}
    (U : Subrepresentation (qubitSU2Rep N).toRepresentation) {v : QubitSpace N}
    (hv : v ∈ U.toSubmodule) : (collectiveSpinZ N ^ 2) v ∈ U.toSubmodule := by
  rw [sq, Module.End.mul_eq_comp, LinearMap.comp_apply]
  exact collectiveSpinZ_mem_of_mem U (collectiveSpinZ_mem_of_mem U hv)

/-- Every $\mathrm{SU}(2)$ subrepresentation is invariant under $\mathbf{J}^2$. -/
lemma totalSpinSq_mem_of_mem {N : ℕ} (U : Subrepresentation (qubitSU2Rep N).toRepresentation)
    {v : QubitSpace N} (hv : v ∈ U.toSubmodule) : totalSpinSq N v ∈ U.toSubmodule := by
  rw [totalSpinSq_def, LinearMap.add_apply, LinearMap.add_apply, sq, sq, sq,
    Module.End.mul_eq_comp, Module.End.mul_eq_comp, Module.End.mul_eq_comp]
  exact U.toSubmodule.add_mem (U.toSubmodule.add_mem
    (collectiveSpinX_mem_of_mem U (collectiveSpinX_mem_of_mem U hv))
    (collectiveSpinY_mem_of_mem U (collectiveSpinY_mem_of_mem U hv)))
    (collectiveSpinZ_mem_of_mem U (collectiveSpinZ_mem_of_mem U hv))

/-- Every $\mathrm{SU}(2)$ subrepresentation is invariant under $H_{\mathrm{A}}(\tau_{\mathrm{A}})$.
-/
lemma ataHamiltonian_mem_of_mem {N : ℕ} (U : Subrepresentation (qubitSU2Rep N).toRepresentation)
    (τA : ℝ) {v : QubitSpace N} (hv : v ∈ U.toSubmodule) :
    ataHamiltonian N τA v ∈ U.toSubmodule := by
  rw [ataHamiltonian_eq, LinearMap.smul_apply, LinearMap.sub_apply, LinearMap.smul_apply,
    LinearMap.id_apply]
  exact U.toSubmodule.smul_mem _
    (U.toSubmodule.sub_mem (collectiveSpinZ_sq_mem_of_mem U hv) (U.toSubmodule.smul_mem _ hv))

/-- Every $\mathrm{SU}(2)$ subrepresentation is invariant under $H_{\mathrm{K}}(b_x)$. -/
lemma kickHamiltonian_mem_of_mem {N : ℕ} (U : Subrepresentation (qubitSU2Rep N).toRepresentation)
    (bx : ℝ) {v : QubitSpace N} (hv : v ∈ U.toSubmodule) :
    kickHamiltonian N bx v ∈ U.toSubmodule := by
  rw [kickHamiltonian_eq, LinearMap.smul_apply]
  exact U.toSubmodule.smul_mem _ (collectiveSpinX_mem_of_mem U hv)

/-- Every $\mathrm{SU}(2)$ subrepresentation is invariant under $U_{\mathrm{A}}(\tau_{\mathrm{A}})$.
-/
lemma ataUnitary_mem_of_mem {N : ℕ} (U : Subrepresentation (qubitSU2Rep N).toRepresentation)
    (τA : ℝ) {v : QubitSpace N} (hv : v ∈ U.toSubmodule) :
    ataUnitary N τA v ∈ U.toSubmodule := by
  rw [ataUnitary_def]
  exact opExp_mem_of_mem (fun w hw ↦ U.toSubmodule.smul_mem _ (ataHamiltonian_mem_of_mem U τA hw))
    hv

/-- Every $\mathrm{SU}(2)$ subrepresentation is invariant under $U_{\mathrm{K}}(b_x)$. -/
lemma kickUnitary_mem_of_mem {N : ℕ} (U : Subrepresentation (qubitSU2Rep N).toRepresentation)
    (bx : ℝ) {v : QubitSpace N} (hv : v ∈ U.toSubmodule) :
    kickUnitary N bx v ∈ U.toSubmodule := by
  rw [kickUnitary_def]
  exact opExp_mem_of_mem (fun w hw ↦ U.toSubmodule.smul_mem _ (kickHamiltonian_mem_of_mem U bx hw))
    hv

/-- Every $\mathrm{SU}(2)$ subrepresentation is invariant under
$U_{\mathrm{KA}}(\tau_{\mathrm{A}}, b_x)$. -/
theorem ataFloquetUnitary_mem_of_mem {N : ℕ}
    (U : Subrepresentation (qubitSU2Rep N).toRepresentation) (τA bx : ℝ) {v : QubitSpace N}
    (hv : v ∈ U.toSubmodule) : ataFloquetUnitary N τA bx v ∈ U.toSubmodule := by
  rw [ataFloquetUnitary_apply]
  exact kickUnitary_mem_of_mem U bx (ataUnitary_mem_of_mem U τA hv)

end SubspaceInvarianceAndExponential

section SpinCasimirAndSchur

attribute [local instance 100] LieRing.ofAssociativeRing

private lemma lie_pauliX_pauliY :
    ⁅((1 / 2 : ℝ) : ℂ) • pauliXMat.map Complex.ofReal,
        ((1 / 2 : ℝ) : ℂ) • pauliYMat⁆ =
      Complex.I • (((1 / 2 : ℝ) : ℂ) • pauliZMat.map Complex.ofReal) := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [Ring.lie_def, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

private lemma lie_pauliY_pauliZ :
    ⁅((1 / 2 : ℝ) : ℂ) • pauliYMat,
        ((1 / 2 : ℝ) : ℂ) • pauliZMat.map Complex.ofReal⁆ =
      Complex.I • (((1 / 2 : ℝ) : ℂ) • pauliXMat.map Complex.ofReal) := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [Ring.lie_def, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

private lemma lie_pauliZ_pauliX :
    ⁅((1 / 2 : ℝ) : ℂ) • pauliZMat.map Complex.ofReal,
        ((1 / 2 : ℝ) : ℂ) • pauliXMat.map Complex.ofReal⁆ =
      Complex.I • (((1 / 2 : ℝ) : ℂ) • pauliYMat) := by
  have hXZ : pauliXMat.map Complex.ofReal * pauliZMat.map Complex.ofReal =
      -(pauliZMat.map Complex.ofReal * pauliXMat.map Complex.ofReal) := by
    change pauliXMat.map Complex.ofRealHom * pauliZMat.map Complex.ofRealHom =
      -(pauliZMat.map Complex.ofRealHom * pauliXMat.map Complex.ofRealHom)
    rw [← Matrix.map_mul, pauliXMat_mul_pauliZMat]
    ext i j; simp only [Matrix.map_apply, Matrix.mul_apply, Matrix.neg_apply,
      Complex.ofRealHom_eq_coe, Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_neg]
  rw [Ring.lie_def, Algebra.smul_mul_assoc, Algebra.mul_smul_comm,
    Algebra.smul_mul_assoc, Algebra.mul_smul_comm, hXZ, pauliZMat_map_mul_pauliXMat_map]
  simp only [smul_neg, sub_neg_eq_add, smul_smul, ← add_smul]
  congr 1; push_cast; ring

/-- Spin-$d/2$ Lie algebra relation $[J_x^{(d)}, J_y^{(d)}] = i J_z^{(d)}$. -/
theorem commutatorOp_spinGenX_spinGenY (d : ℕ) :
    commutatorOp (spinGenX d) (spinGenY d) = Complex.I • spinGenZ d := by
  let hσ := (isPolynomialRep_symPowerModelGL d).isRationalRep
  rw [spinGenX_def, spinGenY_def, spinGenZ_def, spinGenOfMatrix_def, spinGenOfMatrix_def,
    spinGenOfMatrix_def, commutatorOp_eq_lie, ← map_smul hσ.differential,
    ← map_smul hσ.differential, ← LieHom.map_lie, lie_pauliX_pauliY, map_smul, map_smul]

/-- Spin-$d/2$ Lie algebra relation $[J_y^{(d)}, J_z^{(d)}] = i J_x^{(d)}$. -/
theorem commutatorOp_spinGenY_spinGenZ (d : ℕ) :
    commutatorOp (spinGenY d) (spinGenZ d) = Complex.I • spinGenX d := by
  let hσ := (isPolynomialRep_symPowerModelGL d).isRationalRep
  rw [spinGenY_def, spinGenZ_def, spinGenX_def, spinGenOfMatrix_def, spinGenOfMatrix_def,
    spinGenOfMatrix_def, commutatorOp_eq_lie, ← map_smul hσ.differential,
    ← map_smul hσ.differential, ← LieHom.map_lie, lie_pauliY_pauliZ, map_smul, map_smul]

/-- Spin-$d/2$ Lie algebra relation $[J_z^{(d)}, J_x^{(d)}] = i J_y^{(d)}$. -/
theorem commutatorOp_spinGenZ_spinGenX (d : ℕ) :
    commutatorOp (spinGenZ d) (spinGenX d) = Complex.I • spinGenY d := by
  let hσ := (isPolynomialRep_symPowerModelGL d).isRationalRep
  rw [spinGenZ_def, spinGenX_def, spinGenY_def, spinGenOfMatrix_def, spinGenOfMatrix_def,
    spinGenOfMatrix_def, commutatorOp_eq_lie, ← map_smul hσ.differential,
    ← map_smul hσ.differential, ← LieHom.map_lie, lie_pauliZ_pauliX, map_smul, map_smul]

private lemma commute_casimir_aux {V : Type*} [AddCommGroup V] [Module ℂ V]
    {A B C : V →ₗ[ℂ] V} {c : ℂ}
    (hAB : commutatorOp A B = c • C) (hCA : commutatorOp C A = c • B) :
    Commute A (A ^ 2 + B ^ 2 + C ^ 2) := by
  rw [← commutatorOp_eq_zero_iff_commute]
  simp only [commutatorOp_add_right, sq, Module.End.mul_eq_comp, commutatorOp_comp_right,
    commutatorOp_self, LinearMap.zero_comp, LinearMap.comp_zero, add_zero, hAB,
    commutatorOp_skew A C, hCA, LinearMap.smul_comp, LinearMap.comp_smul, LinearMap.neg_comp,
    LinearMap.comp_neg, ← smul_add, ← neg_add, add_comm (B ∘ₗ C) (C ∘ₗ B)]; abel

private lemma commute_spinGenX_spinCasimir (d : ℕ) : Commute (spinGenX d) (spinCasimir d) := by
  rw [spinCasimir_def]
  exact commute_casimir_aux (commutatorOp_spinGenX_spinGenY d) (commutatorOp_spinGenZ_spinGenX d)

private lemma commute_spinGenY_spinCasimir (d : ℕ) : Commute (spinGenY d) (spinCasimir d) := by
  have h := commute_casimir_aux (commutatorOp_spinGenY_spinGenZ d)
    (commutatorOp_spinGenX_spinGenY d)
  rw [spinCasimir_def]; simpa only [add_assoc, add_comm (spinGenX d ^ 2)] using h

private lemma commute_spinGenZ_spinCasimir (d : ℕ) : Commute (spinGenZ d) (spinCasimir d) := by
  have h := commute_casimir_aux (commutatorOp_spinGenZ_spinGenX d)
    (commutatorOp_spinGenY_spinGenZ d)
  rw [spinCasimir_def]; simpa only [add_assoc, add_comm (spinGenZ d ^ 2)] using h

private lemma commute_spinGenOfMatrix_one (d : ℕ) (X : Matrix (Fin 2) (Fin 2) ℂ) :
    Commute (spinGenOfMatrix d 1) (spinGenOfMatrix d X) := by
  let hσ := (isPolynomialRep_symPowerModelGL d).isRationalRep
  rw [← commutatorOp_eq_zero_iff_commute, spinGenOfMatrix_def, spinGenOfMatrix_def,
    commutatorOp_eq_lie, ← LieHom.map_lie]
  have hlie : ⁅(1 : Matrix (Fin 2) (Fin 2) ℂ), X⁆ = 0 := by simp [Ring.lie_def]
  rw [hlie, map_zero]

private lemma commute_spinGenOfMatrix_spinCasimir (d : ℕ) (X : Matrix (Fin 2) (Fin 2) ℂ) :
    Commute (spinGenOfMatrix d X) (spinCasimir d) := by
  let c0 : ℂ := (X 0 0 + X 1 1) / 2
  let cZ : ℂ := (X 0 0 - X 1 1) / 2
  let cX : ℂ := (X 0 1 + X 1 0) / 2
  let cY : ℂ := Complex.I * (X 0 1 - X 1 0) / 2
  have hX : X = c0 • (1 : Matrix (Fin 2) (Fin 2) ℂ) + cX • pauliXMat.map Complex.ofReal +
      cY • pauliYMat + cZ • pauliZMat.map Complex.ofReal := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [c0, cZ, cX, cY]
    · ring
    · ring_nf; simp [Complex.I_sq]; ring
    · ring_nf; simp [Complex.I_sq]; ring
    · ring
  have h0 : Commute (spinGenOfMatrix d 1) (spinCasimir d) := by
    rw [spinCasimir_def, spinGenX_def, spinGenY_def, spinGenZ_def]
    refine Commute.add_right (Commute.add_right ?_ ?_) ?_
    · exact ((commute_spinGenOfMatrix_one d (pauliXMat.map Complex.ofReal)).smul_right
        ((1 / 2 : ℝ) : ℂ)).pow_right 2
    · exact ((commute_spinGenOfMatrix_one d pauliYMat).smul_right ((1 / 2 : ℝ) : ℂ)).pow_right 2
    · exact ((commute_spinGenOfMatrix_one d (pauliZMat.map Complex.ofReal)).smul_right
        ((1 / 2 : ℝ) : ℂ)).pow_right 2
  have hcommX : Commute (spinGenOfMatrix d (pauliXMat.map Complex.ofReal)) (spinCasimir d) := by
    have h := (commute_spinGenX_spinCasimir d).smul_left (2 : ℂ)
    rw [spinGenX_def, smul_smul] at h; simpa using h
  have hcommY : Commute (spinGenOfMatrix d pauliYMat) (spinCasimir d) := by
    have h := (commute_spinGenY_spinCasimir d).smul_left (2 : ℂ)
    rw [spinGenY_def, smul_smul] at h; simpa using h
  have hcommZ : Commute (spinGenOfMatrix d (pauliZMat.map Complex.ofReal)) (spinCasimir d) := by
    have h := (commute_spinGenZ_spinCasimir d).smul_left (2 : ℂ)
    rw [spinGenZ_def, smul_smul] at h; simpa using h
  have hlin : spinGenOfMatrix d X = c0 • spinGenOfMatrix d 1 +
      cX • spinGenOfMatrix d (pauliXMat.map Complex.ofReal) +
      cY • spinGenOfMatrix d pauliYMat +
      cZ • spinGenOfMatrix d (pauliZMat.map Complex.ofReal) := by
    rw [hX]; simp only [spinGenOfMatrix_def, map_add, map_smul]
  rw [hlin]
  exact (((h0.smul_left c0).add_left (hcommX.smul_left cX)).add_left
    (hcommY.smul_left cY)).add_left (hcommZ.smul_left cZ)

private lemma exists_spinCasimir_eq_smul_id (d : ℕ) :
    ∃ c : ℂ, spinCasimir d = c • (LinearMap.id :
      EuclideanSpace ℂ (Fin (d + 1)) →ₗ[ℂ] EuclideanSpace ℂ (Fin (d + 1))) := by
  let V := EuclideanSpace ℂ (Fin (d + 1))
  let hσ := (isPolynomialRep_symPowerModelGL d).isRationalRep
  have hintGL : Representation.IsIntertwiningMap (symPowerModelGL d) (symPowerModelGL d)
      (spinCasimir d) := (hσ.isIntertwiningMap_iff_forall_map_differential hσ _).mpr fun X w ↦ by
    have hc := commute_spinGenOfMatrix_spinCasimir d X
    rw [Commute, SemiconjBy, Module.End.mul_eq_comp, Module.End.mul_eq_comp] at hc
    have hc' := (DFunLike.congr_fun hc w).symm
    change spinCasimir d (spinGenOfMatrix d X w) = spinGenOfMatrix d X (spinCasimir d w) at hc'
    rwa [spinGenOfMatrix_def] at hc'
  let f : ContIntertwiningMap (symPowerModel d) (symPowerModel d) :=
    { toContinuousLinearMap := (spinCasimir d).toContinuousLinearMap
      isIntertwining' g := ContinuousLinearMap.ext fun w ↦ by
        have hg := hintGL.isIntertwining (toGL g) w
        simpa [symPowerModel_apply, symPowerModelGL_apply, symPower_apply] using hg }
  obtain ⟨c, hc⟩ := ContRepresentation.exists_eq_smul_one_of_isIrreducible (symPowerModel d)
    (isIrreducible_symPowerModel d) f
  refine ⟨c, LinearMap.ext fun w ↦ ?_⟩
  have hfc := congrArg (fun T : ContIntertwiningMap (symPowerModel d) (symPowerModel d) ↦ T w) hc
  change (spinCasimir d).toContinuousLinearMap w = (c • (1 : ContIntertwiningMap _ _)) w at hfc
  simpa [ContIntertwiningMap.smul_apply, ContIntertwiningMap.one_apply] using hfc

private def upperUniGL (z : ℂ) : GL (Fin 2) ℂ where
  val := Matrix.of fun | 0, 0 => 1 | 0, 1 => z | 1, 0 => 0 | 1, 1 => 1
  inv := Matrix.of fun | 0, 0 => 1 | 0, 1 => -z | 1, 0 => 0 | 1, 1 => 1
  val_inv := by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  inv_val := by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

private lemma upperUniGL_zero : upperUniGL 0 = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [upperUniGL]

private lemma weightEquiv_symm_single_last (d : ℕ) :
    (weightEquiv d).symm (EuclideanSpace.single (Fin.last d) (1 : ℂ)) =
      ⨂ₛ[ℂ] _ : Fin d, Pi.basisFun ℂ (Fin 2) 0 := by
  have hsym : (symFinTwoEquiv d).symm (Fin.last d) = Sym.ofFn (fun _ : Fin d ↦ (0 : Fin 2)) := by
    have hcoe : (((symFinTwoEquiv d).symm (Fin.last d) : Sym (Fin 2) d) : Multiset (Fin 2)) =
        (Sym.ofFn (fun _ : Fin d ↦ (0 : Fin 2)) : Multiset (Fin 2)) := by
      rw [coe_symFinTwoEquiv_symm_apply]
      simp [Multiset.coe_replicate]
    exact Subtype.ext hcoe
  rw [weightEquiv_symm_single, weightBasis_apply, hsym, Module.Basis.symmetricPower_apply,
    SymmetricPower.tprodOfSym_ofFn]

private lemma symPowerModelGL_upperUniGL_last (d : ℕ) (z : ℂ) :
    symPowerModelGL d (upperUniGL z) (EuclideanSpace.single (Fin.last d) (1 : ℂ)) =
      EuclideanSpace.single (Fin.last d) (1 : ℂ) := by
  have hmul : (upperUniGL z : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ Pi.basisFun ℂ (Fin 2) 0 =
      Pi.basisFun ℂ (Fin 2) 0 := by
    ext i; fin_cases i <;> simp [upperUniGL, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  rw [symPowerModelGL_apply, weightEquiv_symm_single_last]
  have hrep : symPowerRep ℂ 2 d (upperUniGL z) (⨂ₛ[ℂ] _ : Fin d, Pi.basisFun ℂ (Fin 2) 0) =
      ⨂ₛ[ℂ] _ : Fin d, Pi.basisFun ℂ (Fin 2) 0 := by
    simpa [symPowerRep, Representation.symmetricPower_apply_tprod, stdRep_apply_apply] using
      congrArg (fun v : Fin 2 → ℂ ↦ ⨂ₛ[ℂ] _ : Fin d, v) hmul
  rw [hrep, ← weightEquiv_symm_single_last, LinearEquiv.apply_symm_apply]

section UpperUniDeriv

open scoped ContDiff Manifold Matrix.Norms.Operator
attribute [local instance] Matrix.linftyOpTopologicalSpace

private lemma spinGen_upper_last (d : ℕ) :
    spinGenOfMatrix d (Matrix.of fun | 0, 0 => (0 : ℂ) | 0, 1 => 1 | 1, 0 => 0 | 1, 1 => 0)
      (EuclideanSpace.single (Fin.last d) (1 : ℂ)) = 0 := by
  let V := EuclideanSpace ℂ (Fin (d + 1)); let σ := symPowerModelGL d
  let hσ := (isPolynomialRep_symPowerModelGL d).isRationalRep
  let w : V := EuclideanSpace.single (Fin.last d) (1 : ℂ)
  let M : Matrix (Fin 2) (Fin 2) ℂ :=
    Matrix.of fun | 0, 0 => (0 : ℂ) | 0, 1 => 1 | 1, 0 => 0 | 1, 1 => 0
  let v₀ : TangentSpace 𝓘(ℂ, ℂ) (0 : ℂ) := (NormedSpace.fromTangentSpace (𝕜 := ℂ) 0).symm 1
  have hv₀ : NormedSpace.fromTangentSpace (𝕜 := ℂ) (0 : ℂ) v₀ = 1 :=
    (NormedSpace.fromTangentSpace (𝕜 := ℂ) 0).apply_symm_apply 1
  have hu_eq : (Units.val ∘ upperUniGL) =
      fun z : ℂ ↦ (1 : Matrix (Fin 2) (Fin 2) ℂ) + z • M := by
    funext z; ext i j; fin_cases i <;> fin_cases j <;> simp [upperUniGL, M]
  have hγ_diff : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ, Matrix (Fin 2) (Fin 2) ℂ) upperUniGL 0 :=
    (ContMDiff.of_comp_isOpenEmbedding (n := ω) Units.isOpenEmbedding_val (by
      rw [hu_eq]
      exact (contDiff_const.add (contDiff_id.smul contDiff_const)).contMDiff :
        ContMDiff 𝓘(ℂ) 𝓘(ℂ, Matrix (Fin 2) (Fin 2) ℂ) ω
          (Units.val ∘ upperUniGL))).mdifferentiable (by simp) 0
  have hact : MDifferentiableAt 𝓘(ℂ, Matrix (Fin 2) (Fin 2) ℂ) 𝓘(ℂ, V)
      (fun g : GL (Fin 2) ℂ ↦ σ g w) 1 := (((ContinuousLinearMap.apply ℂ V
        w).contDiff.contMDiff.comp hσ.contMDiff_toContinuousLinearMap).congr fun g ↦
      Module.End.toContinuousLinearMap_apply _ _).mdifferentiable (by simp) 1
  have hmf : mfderiv 𝓘(ℂ) 𝓘(ℂ, Matrix (Fin 2) (Fin 2) ℂ) upperUniGL 0 v₀ = M := by
    have hu := mvfderiv_comp_apply_of_eq 0 ((Units.contMDiff_val (𝕜 := ℂ)
      (R := Matrix (Fin 2) (Fin 2) ℂ) (n := ω)).mdifferentiable (by simp) 1) hγ_diff
      upperUniGL_zero v₀
    have hfd : fderiv ℂ (Units.val ∘ upperUniGL) 0 =
        ContinuousLinearMap.toSpanSingleton ℂ M := by
      rw [hu_eq]
      simpa using (((hasDerivAt_id' (0 : ℂ)).smul_const M).const_add
        (1 : Matrix (Fin 2) (Fin 2) ℂ)).hasFDerivAt.fderiv
    have hid : mvfderiv 𝓘(ℂ, Matrix (Fin 2) (Fin 2) ℂ)
        (Units.val : GL (Fin 2) ℂ → Matrix (Fin 2) (Fin 2) ℂ) 1
        (mfderiv 𝓘(ℂ) 𝓘(ℂ, Matrix (Fin 2) (Fin 2) ℂ) upperUniGL 0 v₀) =
        mfderiv 𝓘(ℂ) 𝓘(ℂ, Matrix (Fin 2) (Fin 2) ℂ) upperUniGL 0 v₀ := by
      rw [Units.mvfderiv_val]; exact ContinuousLinearMap.id_apply _
    rw [(hu.trans hid).symm, TauCeti.mvfderiv_eq_fderiv_apply]
    change fderiv ℂ (Units.val ∘ upperUniGL) 0 (NormedSpace.fromTangentSpace (𝕜 := ℂ) 0 v₀) = M
    rw [hfd, hv₀, ContinuousLinearMap.toSpanSingleton_apply, one_smul]
  have hconst : (fun z : ℂ ↦ σ (upperUniGL z) w) = fun _ ↦ w :=
    funext (symPowerModelGL_upperUniGL_last d)
  have hder0 : deriv (fun z : ℂ ↦ σ (upperUniGL z) w) 0 = 0 := by rw [hconst, deriv_const]
  have hder1 : deriv (fun z : ℂ ↦ σ (upperUniGL z) w) 0 = spinGenOfMatrix d M w := by
    trans mvfderiv 𝓘(ℂ) (fun z : ℂ ↦ σ (upperUniGL z) w) 0 v₀
    · rw [TauCeti.mvfderiv_eq_fderiv_apply]
      change _ = fderiv ℂ _ 0 (NormedSpace.fromTangentSpace 0 v₀); rw [hv₀]; rfl
    · exact (mvfderiv_comp_apply_of_eq (g := fun g : GL (Fin 2) ℂ ↦ σ g w) 0 hact hγ_diff
        upperUniGL_zero v₀).trans ((hσ.mvfderiv_apply_one w _).trans (by
        rw [hmf, spinGenOfMatrix_def]))
  exact hder1.symm.trans hder0

end UpperUniDeriv

private lemma spinGenZ_last (d : ℕ) :
    spinGenZ d (EuclideanSpace.single (Fin.last d) (1 : ℂ)) =
      ((d : ℂ) / 2) • EuclideanSpace.single (Fin.last d) (1 : ℂ) := by
  let w : EuclideanSpace ℂ (Fin (d + 1)) := EuclideanSpace.single (Fin.last d) (1 : ℂ)
  have horb : (fun t : ℝ ↦ symPowerModel d (su2RotZ t) w) =
      fun t : ℝ ↦ Complex.exp (-Complex.I * ((d : ℂ) / 2) * (t : ℂ)) • w := funext fun t ↦ by
    rw [symPowerModel_apply, su2RotZ_def, torusExp_def, weightEquiv_symm_single,
      symPower_torusHom_weightBasis, weight_last, map_smul, weightEquiv_weightBasis]
    congr 1; simp only [Circle.coe_exp, zpow_natCast, ← Complex.exp_nat_mul]
    congr 1; push_cast; ring
  have hd1 : HasDerivAt (fun t : ℝ ↦ symPowerModel d (su2RotZ t) w)
      (-Complex.I • spinGenZ d w) 0 := hasDerivAt_symPowerModel_su2RotZ d w
  have hd2 : HasDerivAt (fun t : ℝ ↦ Complex.exp (-Complex.I * ((d : ℂ) / 2) * (t : ℂ)) • w)
      ((-Complex.I * ((d : ℂ) / 2)) • w) 0 := by
    have hce : HasDerivAt (fun z : ℂ ↦ Complex.exp ((-Complex.I * ((d : ℂ) / 2)) * z))
        ((-Complex.I * ((d : ℂ) / 2)) * Complex.exp ((-Complex.I * ((d : ℂ) / 2)) * 0)) 0 :=
      (((hasDerivAt_id' (0 : ℂ)).const_mul (-Complex.I * ((d : ℂ) / 2))).cexp).congr_deriv
        (by simp [mul_comm])
    simpa only [mul_zero, Complex.exp_zero, mul_one, Function.comp_def, Complex.ofRealCLM_apply,
      Complex.ofReal_one, Complex.real_smul, one_smul] using
      (hce.scomp_of_eq (0 : ℝ) Complex.ofRealCLM.hasDerivAt (by simp)).smul_const w
  rw [horb] at hd1
  have hu := hd1.unique hd2
  rw [← smul_smul] at hu
  exact smul_right_injective _ (neg_ne_zero.mpr Complex.I_ne_zero) hu

private lemma spinGen_raising_last (d : ℕ) :
    (spinGenX d + Complex.I • spinGenY d) (EuclideanSpace.single (Fin.last d) (1 : ℂ)) = 0 := by
  have hmat : (Matrix.of fun | 0, 0 => (0 : ℂ) | 0, 1 => 1 | 1, 0 => 0 | 1, 1 => 0) =
      ((1 / 2 : ℝ) : ℂ) • pauliXMat.map Complex.ofReal +
        Complex.I • (((1 / 2 : ℝ) : ℂ) • pauliYMat) := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.map_apply, Matrix.of_apply,
        smul_eq_mul, Fin.zero_eta, Fin.mk_one, pauliXMat_apply_zero_zero,
        pauliXMat_apply_zero_one, pauliXMat_apply_one_zero, pauliXMat_apply_one_one,
        pauliYMat_apply_zero_zero, pauliYMat_apply_zero_one, pauliYMat_apply_one_zero,
        pauliYMat_apply_one_one] <;>
      push_cast <;> ring_nf <;> rw [Complex.I_sq] <;> norm_num
  have hlin : spinGenOfMatrix d
      (((1 / 2 : ℝ) : ℂ) • pauliXMat.map Complex.ofReal +
        Complex.I • (((1 / 2 : ℝ) : ℂ) • pauliYMat)) =
      spinGenX d + Complex.I • spinGenY d := by
    simp only [spinGenOfMatrix_def, spinGenX_def, spinGenY_def, map_add, map_smul]
  have h0 := spinGen_upper_last d
  rwa [hmat, hlin] at h0

/-- Exact Casimir eigenvalue on `symPowerModel d`:
$\mathbf{J}^2 = \frac{d}{2}\bigl(\frac{d}{2} + 1\bigr) \mathbb{1}$. -/
theorem spinCasimir_eq (d : ℕ) :
    spinCasimir d = (((d : ℂ) / 2) * ((d : ℂ) / 2 + 1)) •
      (LinearMap.id : EuclideanSpace ℂ (Fin (d + 1)) →ₗ[ℂ] EuclideanSpace ℂ (Fin (d + 1))) := by
  obtain ⟨c, hc⟩ := exists_spinCasimir_eq_smul_id d
  let w : EuclideanSpace ℂ (Fin (d + 1)) := EuclideanSpace.single (Fin.last d) (1 : ℂ)
  have hcas : spinCasimir d =
      (spinGenX d - Complex.I • spinGenY d) ∘ₗ (spinGenX d + Complex.I • spinGenY d) +
        spinGenZ d + spinGenZ d ^ 2 := by
    have hxy := commutatorOp_spinGenX_spinGenY d
    rw [commutatorOp_def] at hxy
    refine LinearMap.ext fun v ↦ ?_
    have h1 := DFunLike.congr_fun hxy v
    have h2 := congrArg (Complex.I • ·) h1
    simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.smul_apply, smul_sub,
      smul_smul, Complex.I_mul_I] at h2
    have h3 : Complex.I • spinGenX d (spinGenY d v) - Complex.I • spinGenY d (spinGenX d v) =
        -spinGenZ d v := by simpa only [neg_one_smul] using h2
    have h4 : Complex.I • spinGenX d (spinGenY d v) =
        Complex.I • spinGenY d (spinGenX d v) - spinGenZ d v :=
      (eq_add_of_sub_eq h3).trans ((add_comm _ _).trans (sub_eq_add_neg _ _).symm)
    simp only [spinCasimir_def, LinearMap.add_apply, LinearMap.sub_apply, LinearMap.comp_apply,
      LinearMap.smul_apply, map_add, map_smul, sq, mul_apply_eq_comp,
      smul_sub, smul_smul, Complex.I_mul_I]
    rw [h4]; module
  have hval : spinCasimir d w = (((d : ℂ) / 2) * ((d : ℂ) / 2 + 1)) • w := by
    rw [hcas, LinearMap.add_apply, LinearMap.add_apply, LinearMap.comp_apply,
      spinGen_raising_last d, map_zero, zero_add, spinGenZ_last d, sq, mul_apply_eq_comp,
      spinGenZ_last d, map_smul, spinGenZ_last d, smul_smul, ← add_smul]
    congr 1; ring
  have hcw : c • w = (((d : ℂ) / 2) * ((d : ℂ) / 2 + 1)) • w := by
    simpa [hc] using hval
  have hw_ne : w ≠ 0 := by
    intro h0
    have hcoord := congr_arg (fun u : EuclideanSpace ℂ (Fin (d + 1)) ↦ u.ofLp (Fin.last d)) h0
    simp [w] at hcoord
  rw [hc, smul_left_injective ℂ hw_ne hcw]

end SpinCasimirAndSchur

section SectorEquivalenceAndDecomposition

/-- Intertwining of $J_z^2$ on a symmetry sector with $(J_z^{(d)})^2$. -/
theorem intertwining_collectiveSpinZ_sq_of_intertwining {N d : ℕ}
    (U : Subrepresentation (qubitSU2Rep N).toRepresentation)
    (φ : (U.toRepresentation).Equiv (symPowerModel d).toRepresentation) :
    φ.toLinearMap ∘ₗ
        (collectiveSpinZ N ^ 2).restrict (fun _ ↦ collectiveSpinZ_sq_mem_of_mem U) =
      (spinGenZ d ^ 2) ∘ₗ φ.toLinearMap := by
  have hz : φ.toLinearMap ∘ₗ
      (collectiveSpinZ N).restrict (fun _ ↦ collectiveSpinZ_mem_of_mem U) =
      spinGenZ d ∘ₗ φ.toLinearMap := LinearMap.ext fun v ↦
    intertwining_collectiveSpinZ_of_intertwining U φ.toLinearMap
      (fun g w ↦ Representation.IntertwiningMap.isIntertwining _ _ φ.toIntertwiningMap g w) v
  have hsq : (collectiveSpinZ N ^ 2).restrict (fun _ ↦ collectiveSpinZ_sq_mem_of_mem U) =
      (collectiveSpinZ N).restrict (fun _ ↦ collectiveSpinZ_mem_of_mem U) ∘ₗ
        (collectiveSpinZ N).restrict (fun _ ↦ collectiveSpinZ_mem_of_mem U) := by
    ext v; simp [sq, mul_apply_eq_comp]
  rw [hsq, ← LinearMap.comp_assoc, hz, LinearMap.comp_assoc, hz, ← LinearMap.comp_assoc, sq,
    Module.End.mul_eq_comp]

/-- Restriction of $\mathbf{J}^2$ on any spin-$d/2$ symmetry sector equals
$\frac{d}{2}\bigl(\frac{d}{2}+1\bigr)\mathbb{1}$. -/
theorem totalSpinSq_restrict_eq {N d : ℕ}
    (U : Subrepresentation (qubitSU2Rep N).toRepresentation)
    (φ : (U.toRepresentation).Equiv (symPowerModel d).toRepresentation) :
    (totalSpinSq N).restrict (fun _ ↦ totalSpinSq_mem_of_mem U) =
      (((d : ℂ) / 2) * ((d : ℂ) / 2 + 1)) •
        (LinearMap.id : U.toSubmodule →ₗ[ℂ] U.toSubmodule) := by
  have hint (A : QubitSpace N →ₗ[ℂ] QubitSpace N) (hA : ∀ v ∈ U.toSubmodule, A v ∈ U.toSubmodule)
      (B : EuclideanSpace ℂ (Fin (d + 1)) →ₗ[ℂ] EuclideanSpace ℂ (Fin (d + 1)))
      (hAB : ∀ v : U.toSubmodule, φ ⟨A v.1, hA v.1 v.2⟩ = B (φ v)) :
      φ.toLinearMap ∘ₗ (A ^ 2).restrict (fun _ hv ↦ hA _ (hA _ hv)) =
        (B ^ 2) ∘ₗ φ.toLinearMap := by
    ext v; simp only [LinearMap.comp_apply, LinearMap.restrict_apply, sq, mul_apply_eq_comp,
      Representation.Equiv.coe_toLinearMap]
    rw [hAB ⟨A v.1, hA v.1 v.2⟩, hAB v]
  have hX := hint (collectiveSpinX N) (fun _ ↦ collectiveSpinX_mem_of_mem U) (spinGenX d) fun v ↦
    intertwining_collectiveSpinX_of_intertwining U φ.toLinearMap
      (fun g w ↦ Representation.IntertwiningMap.isIntertwining _ _ φ.toIntertwiningMap g w) v
  have hY := hint (collectiveSpinY N) (fun _ ↦ collectiveSpinY_mem_of_mem U) (spinGenY d) fun v ↦
    intertwining_collectiveSpinY_of_intertwining U φ.toLinearMap
      (fun g w ↦ Representation.IntertwiningMap.isIntertwining _ _ φ.toIntertwiningMap g w) v
  have hZ := hint (collectiveSpinZ N) (fun _ ↦ collectiveSpinZ_mem_of_mem U) (spinGenZ d) fun v ↦
    intertwining_collectiveSpinZ_of_intertwining U φ.toLinearMap
      (fun g w ↦ Representation.IntertwiningMap.isIntertwining _ _ φ.toIntertwiningMap g w) v
  have hJ : φ.toLinearMap ∘ₗ (totalSpinSq N).restrict (fun _ ↦ totalSpinSq_mem_of_mem U) =
      spinCasimir d ∘ₗ φ.toLinearMap := by
    apply LinearMap.ext; intro v
    have h0 := DFunLike.congr_fun hX v
    have h1 := DFunLike.congr_fun hY v
    have h2 := DFunLike.congr_fun hZ v
    simp only [LinearMap.comp_apply] at h0 h1 h2
    have hsub : ((totalSpinSq N).restrict (fun _ ↦ totalSpinSq_mem_of_mem U)) v =
        (collectiveSpinX N ^ 2).restrict
          (fun _ hv ↦ collectiveSpinX_mem_of_mem U (collectiveSpinX_mem_of_mem U hv)) v +
        (collectiveSpinY N ^ 2).restrict
          (fun _ hv ↦ collectiveSpinY_mem_of_mem U (collectiveSpinY_mem_of_mem U hv)) v +
        (collectiveSpinZ N ^ 2).restrict
          (fun _ hv ↦ collectiveSpinZ_mem_of_mem U (collectiveSpinZ_mem_of_mem U hv)) v :=
      Subtype.ext (by simp [totalSpinSq_def, pow_two])
    rw [LinearMap.comp_apply, LinearMap.comp_apply, hsub, map_add, map_add, h0, h1, h2]
    simp [spinCasimir_def]
  rw [spinCasimir_eq d, LinearMap.smul_comp, LinearMap.id_comp] at hJ
  apply LinearMap.ext; intro v
  refine φ.toLinearEquiv.injective ?_
  have hv := DFunLike.congr_fun hJ v
  simpa [LinearMap.smul_apply] using hv

/-- **Single-Sector Kicked-Top Equivalence (`\label{eq:equivalence-kt-ata}`,
`summary.tex:448–471`, corrected)**: on any irreducible
$\mathrm{SU}(2)$ sector $U \simeq \mathrm{Sym}^d(\mathbb{C}^2)$ ($j = d/2$, $\dim = d + 1$),
$U_{\mathrm{KA}}(\tau_{\mathrm{A}}, b_x)|_U$ intertwines with
$e^{i\tau_{\mathrm{A}} N / 2} U_{\mathrm{KT}}^{(d)}\bigl(2\tau_{\mathrm{A}}(d + 1),
2 b_x\bigr)$. -/
theorem ataFloquetUnitary_intertwine_kickedTop {N d : ℕ}
    (U : Subrepresentation (qubitSU2Rep N).toRepresentation)
    (φ : (U.toRepresentation).Equiv (symPowerModel d).toRepresentation) (τA bx : ℝ) :
    φ.toLinearMap ∘ₗ
        (ataFloquetUnitary N τA bx).restrict (fun _ ↦ ataFloquetUnitary_mem_of_mem U τA bx) =
      (Complex.exp (Complex.I * (τA * N / 2)) •
        kickedTopFloquet d (2 * τA * ((d : ℝ) + 1)) (2 * bx)) ∘ₗ φ.toLinearMap := by
  have hJx : φ.toLinearMap ∘ₗ ((-Complex.I * (2 * bx)) •
      (collectiveSpinX N).restrict (fun _ ↦ collectiveSpinX_mem_of_mem U)) =
      ((-Complex.I * (2 * bx)) • spinGenX d) ∘ₗ φ.toLinearMap := by
    rw [LinearMap.comp_smul, LinearMap.smul_comp]; congr 1
    exact LinearMap.ext fun v ↦ intertwining_collectiveSpinX_of_intertwining U φ.toLinearMap
      (fun g w ↦ Representation.IntertwiningMap.isIntertwining _ _ φ.toIntertwiningMap g w) v
  have hJz2 : φ.toLinearMap ∘ₗ ((-Complex.I * (2 * τA)) •
      (collectiveSpinZ N ^ 2).restrict (fun _ ↦ collectiveSpinZ_sq_mem_of_mem U)) =
      ((-Complex.I * (2 * τA)) • (spinGenZ d ^ 2)) ∘ₗ φ.toLinearMap := by
    rw [LinearMap.comp_smul, LinearMap.smul_comp,
      intertwining_collectiveSpinZ_sq_of_intertwining U φ]
  have hExpX := opExp_comp_intertwine φ.toLinearMap _ _ hJx
  have hExpZ := opExp_comp_intertwine φ.toLinearMap _ _ hJz2
  have hrest :
      (ataFloquetUnitary N τA bx).restrict (fun _ ↦ ataFloquetUnitary_mem_of_mem U τA bx) =
      Complex.exp (Complex.I * (τA * N / 2)) •
        (opExp ((-Complex.I * (2 * bx)) •
            (collectiveSpinX N).restrict (fun _ ↦ collectiveSpinX_mem_of_mem U)) ∘ₗ
          opExp ((-Complex.I * (2 * τA)) •
            (collectiveSpinZ N ^ 2).restrict (fun _ ↦ collectiveSpinZ_sq_mem_of_mem U))) := by
    apply LinearMap.ext fun v ↦ Subtype.ext ?_
    have hfac := DFunLike.congr_fun (ataFloquetUnitary_eq_exp_mul_exp N τA bx) v.1
    have hrx := DFunLike.congr_fun (opExp_restrict (S := U.toSubmodule)
      (A := (-Complex.I * (2 * bx)) • collectiveSpinX N)
      (fun w hw ↦ U.toSubmodule.smul_mem _ (collectiveSpinX_mem_of_mem U hw))) v
    have hrz := DFunLike.congr_fun (opExp_restrict (S := U.toSubmodule)
      (A := (-Complex.I * (2 * τA)) • (collectiveSpinZ N ^ 2))
      (fun w hw ↦ U.toSubmodule.smul_mem _ (collectiveSpinZ_sq_mem_of_mem U hw))) v
    have hrxs : ((-Complex.I * (2 * bx)) • collectiveSpinX N).restrict
        (fun w hw ↦ U.toSubmodule.smul_mem _ (collectiveSpinX_mem_of_mem U hw)) =
        (-Complex.I * (2 * bx)) •
          (collectiveSpinX N).restrict (fun _ ↦ collectiveSpinX_mem_of_mem U) := rfl
    have hrzs : ((-Complex.I * (2 * τA)) • (collectiveSpinZ N ^ 2)).restrict
        (fun w hw ↦ U.toSubmodule.smul_mem _ (collectiveSpinZ_sq_mem_of_mem U hw)) =
        (-Complex.I * (2 * τA)) •
          (collectiveSpinZ N ^ 2).restrict (fun _ ↦ collectiveSpinZ_sq_mem_of_mem U) := rfl
    rw [hrxs] at hrx; rw [hrzs] at hrz
    have hzval : ((opExp ((-Complex.I * (2 * τA)) •
        (collectiveSpinZ N ^ 2).restrict (fun _ ↦ collectiveSpinZ_sq_mem_of_mem U)) v) :
          QubitSpace N) =
        opExp ((-Complex.I * (2 * τA)) • (collectiveSpinZ N ^ 2)) v.1 :=
      congrArg Subtype.val hrz.symm
    have hxval : ((opExp ((-Complex.I * (2 * bx)) •
        (collectiveSpinX N).restrict (fun _ ↦ collectiveSpinX_mem_of_mem U))
        (opExp ((-Complex.I * (2 * τA)) •
        (collectiveSpinZ N ^ 2).restrict (fun _ ↦ collectiveSpinZ_sq_mem_of_mem U)) v)) :
          QubitSpace N) =
        opExp ((-Complex.I * (2 * bx)) • collectiveSpinX N)
          (opExp ((-Complex.I * (2 * τA)) • (collectiveSpinZ N ^ 2)) v.1) := by
      have hrx' := congrArg Subtype.val (DFunLike.congr_fun (opExp_restrict (S := U.toSubmodule)
        (A := (-Complex.I * (2 * bx)) • collectiveSpinX N)
        (fun w hw ↦ U.toSubmodule.smul_mem _ (collectiveSpinX_mem_of_mem U hw)))
        (opExp ((-Complex.I * (2 * τA)) •
          (collectiveSpinZ N ^ 2).restrict (fun _ ↦ collectiveSpinZ_sq_mem_of_mem U)) v))
      rw [hrxs] at hrx'; exact hrx'.symm.trans (congrArg _ hzval)
    rw [LinearMap.restrict_apply, LinearMap.smul_apply, LinearMap.comp_apply, Submodule.coe_smul]
    exact hfac.trans (congrArg (Complex.exp (Complex.I * ((τA : ℂ) * N / 2)) • ·) hxval.symm)
  have hden : ((d : ℂ) + 1) ≠ 0 := Nat.cast_add_one_ne_zero d
  have hτ : ((2 * τA * ((d : ℝ) + 1) : ℝ) : ℂ) / (((d : ℝ) : ℂ) + 1) = (2 * τA : ℂ) := by
    push_cast; field_simp
  rw [hrest, kickedTopFloquet_def, hτ, LinearMap.comp_smul, LinearMap.smul_comp,
    ← LinearMap.comp_assoc, hExpX, LinearMap.comp_assoc, hExpZ, ← LinearMap.comp_assoc]
  push_cast; rfl

/-- Conjugacy form of `ataFloquetUnitary_intertwine_kickedTop` via `LinearEquiv.conj`. -/
theorem ataFloquetUnitary_restrict_conj_eq_kickedTop {N d : ℕ}
    (U : Subrepresentation (qubitSU2Rep N).toRepresentation)
    (φ : (U.toRepresentation).Equiv (symPowerModel d).toRepresentation) (τA bx : ℝ) :
    φ.toLinearEquiv.conj ((ataFloquetUnitary N τA bx).restrict
        (fun _ ↦ ataFloquetUnitary_mem_of_mem U τA bx)) =
      Complex.exp (Complex.I * (τA * N / 2)) •
        kickedTopFloquet d (2 * τA * ((d : ℝ) + 1)) (2 * bx) := by
  apply LinearMap.ext; intro w
  have h := DFunLike.congr_fun (ataFloquetUnitary_intertwine_kickedTop U φ τA bx)
    (φ.toLinearEquiv.symm w)
  simp only [LinearMap.comp_apply, Representation.Equiv.coe_toLinearMap] at h
  rw [show φ (φ.toLinearEquiv.symm w) = w from φ.toLinearEquiv.apply_symm_apply w] at h
  simpa only [LinearEquiv.conj_apply, LinearMap.comp_apply, LinearEquiv.coe_coe,
    Representation.Equiv.coe_toLinearMap] using h

/-- **Full Orthogonal Direct-Sum Kicked-Top Decomposition**: for any $N$ and
$(\tau_{\mathrm{A}}, b_x)$,
`QubitSpace N` decomposes as an orthogonal internal direct sum of irreducible $\mathrm{SU}(2)$
blocks $U_i \simeq \mathrm{Sym}^{d_i}(\mathbb{C}^2)$ with multiplicities `qubitSectorMult N k`,
parity $d_i \le N$ with $2 \mid (N - d_i)$, unique maximal sector $d_i = N$, Casimir eigenvalue
$\frac{d_i}{2}(\frac{d_i}{2}+1)$, and global block-diagonalization of
$U_{\mathrm{KA}}(\tau_{\mathrm{A}}, b_x)$ into
$e^{i \tau_{\mathrm{A}} N / 2} U_{\mathrm{KT}}^{(d_i)}\bigl(2 \tau_{\mathrm{A}}(d_i + 1),
2 b_x\bigr)$. -/
theorem ataFloquetUnitary_orthogonal_kickedTop_decomposition (N : ℕ) (τA bx : ℝ) :
    ∃ (r : ℕ) (U : Fin r → Subrepresentation (qubitSU2Rep N).toRepresentation) (d : Fin r → ℕ)
      (φ : ∀ i : Fin r, (U i).toRepresentation.Equiv (symPowerModel (d i)).toRepresentation)
      (e : QubitSpace N ≃ₗ[ℂ] (⨁ i : Fin r, EuclideanSpace ℂ (Fin (d i + 1)))),
      (∀ i, (U i).toRepresentation.IsIrreducible) ∧
      OrthogonalFamily ℂ (fun i ↦ (U i).toSubmodule) (fun i ↦ ((U i).toSubmodule).subtypeₗᵢ) ∧
      DirectSum.IsInternal (fun i ↦ (U i).toSubmodule) ∧
      (∀ k : ℕ, (Finset.univ.filter fun i : Fin r ↦ d i = k).card = qubitSectorMult N k) ∧
      (∀ i, d i ≤ N ∧ Even (N - d i)) ∧ (∃! i : Fin r, d i = N) ∧
      (∀ i, (φ i).toLinearEquiv.conj
          ((totalSpinSq N).restrict (fun _ ↦ totalSpinSq_mem_of_mem (U i))) =
        (((d i : ℂ) / 2) * ((d i : ℂ) / 2 + 1)) • LinearMap.id) ∧
      (∀ i, (φ i).toLinearEquiv.conj
          ((ataFloquetUnitary N τA bx).restrict
            (fun _ ↦ ataFloquetUnitary_mem_of_mem (U i) τA bx)) =
        Complex.exp (Complex.I * (τA * N / 2)) •
          kickedTopFloquet (d i) (2 * τA * ((d i : ℝ) + 1)) (2 * bx)) ∧
      e.conj (ataFloquetUnitary N τA bx) = DirectSum.lmap fun i ↦
        Complex.exp (Complex.I * (τA * N / 2)) •
          kickedTopFloquet (d i) (2 * τA * ((d i : ℝ) + 1)) (2 * bx) := by
  obtain ⟨r, U, d, hirr, horth, hint, hφ, hcard, hbound, huniq⟩ :=
    exists_orthogonal_symPower_decomposition N
  let φ : ∀ i : Fin r, (U i).toRepresentation.Equiv (symPowerModel (d i)).toRepresentation :=
    fun i ↦ (hφ i).some
  let eInt : (⨁ i : Fin r, (U i).toSubmodule) ≃ₗ[ℂ] QubitSpace N :=
    LinearEquiv.ofBijective (DirectSum.coeLinearMap fun i ↦ (U i).toSubmodule) hint
  let eMap : (⨁ i : Fin r, (U i).toSubmodule) ≃ₗ[ℂ]
      (⨁ i : Fin r, EuclideanSpace ℂ (Fin (d i + 1))) :=
    LinearEquiv.ofLinearMap (DirectSum.lmap fun i ↦ (φ i).toLinearMap)
      (DirectSum.lmap fun i ↦ (φ i).symm.toLinearMap)
      (DirectSum.linearMap_ext ℂ fun i ↦ LinearMap.ext fun w ↦ by simp)
      (DirectSum.linearMap_ext ℂ fun i ↦ LinearMap.ext fun v ↦ by simp)
  let e : QubitSpace N ≃ₗ[ℂ] (⨁ i : Fin r, EuclideanSpace ℂ (Fin (d i + 1))) :=
    eInt.symm.trans eMap
  have hcas : ∀ i : Fin r, (φ i).toLinearEquiv.conj
      ((totalSpinSq N).restrict (fun _ ↦ totalSpinSq_mem_of_mem (U i))) =
      (((d i : ℂ) / 2) * ((d i : ℂ) / 2 + 1)) • LinearMap.id := fun i ↦ by
    rw [totalSpinSq_restrict_eq (U i) (φ i)]
    apply LinearMap.ext; intro w
    simp only [LinearEquiv.conj_apply, LinearMap.comp_apply, LinearEquiv.coe_coe,
      LinearMap.smul_apply, LinearMap.id_apply, map_smul, Representation.Equiv.coe_toLinearMap]
    rw [show (φ i) ((φ i).toLinearEquiv.symm w) = w from (φ i).toLinearEquiv.apply_symm_apply w]
  have hblock : ∀ i : Fin r, (φ i).toLinearEquiv.conj
      ((ataFloquetUnitary N τA bx).restrict (fun _ ↦ ataFloquetUnitary_mem_of_mem (U i) τA bx)) =
      Complex.exp (Complex.I * (τA * N / 2)) •
        kickedTopFloquet (d i) (2 * τA * ((d i : ℝ) + 1)) (2 * bx) :=
    fun i ↦ ataFloquetUnitary_restrict_conj_eq_kickedTop (U i) (φ i) τA bx
  have hglobal : e.conj (ataFloquetUnitary N τA bx) = DirectSum.lmap fun i ↦
      Complex.exp (Complex.I * (τA * N / 2)) •
        kickedTopFloquet (d i) (2 * τA * ((d i : ℝ) + 1)) (2 * bx) := by
    refine DirectSum.linearMap_ext ℂ fun i ↦ LinearMap.ext fun w ↦ ?_
    let v : (U i).toSubmodule := (φ i).symm w
    have heInt_lof : eInt (DirectSum.lof ℂ (Fin r) (fun j ↦ (U j).toSubmodule) i v) = v.1 := by
      change DirectSum.coeLinearMap (fun j ↦ (U j).toSubmodule)
        (DirectSum.lof ℂ (Fin r) (fun j ↦ (U j).toSubmodule) i v) = v.1
      simp [DirectSum.coeLinearMap_lof]
    have hpre : e.symm (DirectSum.lof ℂ (Fin r)
        (fun j ↦ EuclideanSpace ℂ (Fin (d j + 1))) i w) = v.1 := by
      have heMap_lof : eMap (DirectSum.lof ℂ (Fin r) (fun j ↦ (U j).toSubmodule) i v) =
          DirectSum.lof ℂ (Fin r) (fun j ↦ EuclideanSpace ℂ (Fin (d j + 1))) i w := by
        simp [eMap, v]
      rw [← heMap_lof, show e = eInt.symm.trans eMap from rfl,
        LinearEquiv.symm_trans_apply, eMap.symm_apply_apply, LinearEquiv.symm_symm,
        heInt_lof]
    have hlof : e ((ataFloquetUnitary N τA bx) v.1) = DirectSum.lof ℂ (Fin r)
        (fun j ↦ EuclideanSpace ℂ (Fin (d j + 1))) i
        ((φ i) ((ataFloquetUnitary N τA bx).restrict
          (fun _ ↦ ataFloquetUnitary_mem_of_mem (U i) τA bx) v)) := by
      let v' := (ataFloquetUnitary N τA bx).restrict
        (fun _ ↦ ataFloquetUnitary_mem_of_mem (U i) τA bx) v
      have hvin : (ataFloquetUnitary N τA bx) v.1 =
          eInt (DirectSum.lof ℂ (Fin r) (fun j ↦ (U j).toSubmodule) i v') := by
        change (ataFloquetUnitary N τA bx) v.1 = DirectSum.coeLinearMap
          (fun j ↦ (U j).toSubmodule)
          (DirectSum.lof ℂ (Fin r) (fun j ↦ (U j).toSubmodule) i v')
        simp [DirectSum.coeLinearMap_lof, v']
      rw [hvin]
      change eMap (eInt.symm (eInt _)) = _
      rw [eInt.symm_apply_apply]
      simp [eMap, v']
    simp only [LinearMap.comp_apply, LinearEquiv.conj_apply, LinearEquiv.coe_coe]
    rw [hpre, hlof, DirectSum.lmap_lof]
    congr 1
    have hb := DFunLike.congr_fun (hblock i) w
    simp only [LinearEquiv.conj_apply, LinearMap.comp_apply, LinearEquiv.coe_coe,
      Representation.Equiv.coe_toLinearMap] at hb
    exact hb
  exact ⟨r, U, d, φ, e, hirr, horth, hint, hcard, hbound, huniq, hcas, hblock, hglobal⟩

end SectorEquivalenceAndDecomposition

section SmallNWitnessesAndErrata

/-- Explicit $N = 1, 2, 3$ sector multiplicities matching $\sum m_d (d + 1) = 2^N$. -/
theorem qubitSectorMult_witness_small :
    qubitSectorMult 1 1 = 1 ∧ qubitSectorMult 1 0 = 0 ∧
      qubitSectorMult 2 2 = 1 ∧ qubitSectorMult 2 1 = 0 ∧ qubitSectorMult 2 0 = 1 ∧
      qubitSectorMult 3 3 = 1 ∧ qubitSectorMult 3 2 = 0 ∧ qubitSectorMult 3 1 = 2 ∧
      qubitSectorMult 3 0 = 0 := by
  simp [qubitSectorMult_zero, qubitSectorMult_succ_zero, qubitSectorMult_succ_succ]

/-- Concrete $N = 2$ non-vacuity witness: `ataFloquetUnitary_orthogonal_kickedTop_decomposition`
realizes both $d = 2$ (dimension $3$) and $d = 0$ (dimension $1$) with distinct effective kicked-top
twist parameters $2 \tau_{\mathrm{A}} (d + 1)$ whenever $\tau_{\mathrm{A}} \ne 0$. -/
theorem ataFloquetUnitary_decomposition_witness_two {τA : ℝ} (hτ : τA ≠ 0) (bx : ℝ) :
    ∃ (r : ℕ) (U : Fin r → Subrepresentation (qubitSU2Rep 2).toRepresentation) (d : Fin r → ℕ),
      (∀ i, (U i).toRepresentation.IsIrreducible) ∧
      DirectSum.IsInternal (fun i ↦ (U i).toSubmodule) ∧
      (∃ i₀ i₂ : Fin r, d i₀ = 0 ∧ d i₂ = 2 ∧
        (2 * τA * ((d i₀ : ℝ) + 1) ≠ 2 * τA * ((d i₂ : ℝ) + 1)) ∧
        (∀ v ∈ (U i₂).toSubmodule, ataFloquetUnitary 2 τA bx v ∈ (U i₂).toSubmodule)) := by
  obtain ⟨r, U, d, _, _, hirr, _, hint, hcard, _, _, _, _, _⟩ :=
    ataFloquetUnitary_orthogonal_kickedTop_decomposition 2 τA bx
  have h0 : 0 < (Finset.univ.filter fun i : Fin r ↦ d i = 0).card := by
    rw [hcard 0]; exact qubitSectorMult_pos (by decide) ⟨1, rfl⟩
  have h2 : 0 < (Finset.univ.filter fun i : Fin r ↦ d i = 2).card := by
    rw [hcard 2]; exact qubitSectorMult_pos (by decide) ⟨0, rfl⟩
  obtain ⟨i₀, hi₀⟩ := Finset.card_pos.mp h0
  obtain ⟨i₂, hi₂⟩ := Finset.card_pos.mp h2
  have hd0 : d i₀ = 0 := (Finset.mem_filter.mp hi₀).2
  have hd2 : d i₂ = 2 := (Finset.mem_filter.mp hi₂).2
  refine ⟨r, U, d, hirr, hint, i₀, i₂, hd0, hd2, ?_, fun v hv ↦
    ataFloquetUnitary_mem_of_mem (U i₂) τA bx hv⟩
  rw [hd0, hd2]; intro h; apply hτ; norm_num at h; linarith

private lemma spinGenZ_apply_single (d : ℕ) (k : Fin (d + 1)) :
    spinGenZ d (EuclideanSpace.single k (1 : ℂ)) =
      ((weight d k : ℂ) / 2) • EuclideanSpace.single k (1 : ℂ) := by
  let w : EuclideanSpace ℂ (Fin (d + 1)) := EuclideanSpace.single k (1 : ℂ)
  have horb : (fun t : ℝ ↦ symPowerModel d (su2RotZ t) w) =
      fun t : ℝ ↦ Complex.exp (-Complex.I * ((weight d k : ℂ) / 2) * (t : ℂ)) • w := by
    funext t
    rw [symPowerModel_apply, su2RotZ_def, torusExp_def, weightEquiv_symm_single,
      symPower_torusHom_weightBasis, map_smul, weightEquiv_weightBasis]
    congr 1; simp only [Circle.coe_exp, ← Complex.exp_int_mul]
    congr 1; push_cast; ring
  have hd1 : HasDerivAt (fun t : ℝ ↦ symPowerModel d (su2RotZ t) w)
      (-Complex.I • spinGenZ d w) 0 := hasDerivAt_symPowerModel_su2RotZ d w
  have hd2 : HasDerivAt
      (fun t : ℝ ↦ Complex.exp (-Complex.I * ((weight d k : ℂ) / 2) * (t : ℂ)) • w)
      ((-Complex.I * ((weight d k : ℂ) / 2)) • w) 0 := by
    have hce : HasDerivAt (fun z : ℂ ↦ Complex.exp ((-Complex.I * ((weight d k : ℂ) / 2)) * z))
        ((-Complex.I * ((weight d k : ℂ) / 2)) *
          Complex.exp ((-Complex.I * ((weight d k : ℂ) / 2)) * 0)) 0 :=
      (((hasDerivAt_id' (0 : ℂ)).const_mul
        (-Complex.I * ((weight d k : ℂ) / 2))).cexp).congr_deriv (by simp [mul_comm])
    simpa only [mul_zero, Complex.exp_zero, mul_one, Function.comp_def, Complex.ofRealCLM_apply,
      Complex.ofReal_one, Complex.real_smul, one_smul] using
      (hce.scomp_of_eq (0 : ℝ) Complex.ofRealCLM.hasDerivAt (by simp)).smul_const w
  rw [horb] at hd1
  have hu := hd1.unique hd2
  rw [← smul_smul] at hu
  exact smul_right_injective _ (neg_ne_zero.mpr Complex.I_ne_zero) hu

private lemma kickedTopFloquet_zero_single (d : ℕ) (τT : ℝ) (k : Fin (d + 1)) :
    kickedTopFloquet d τT 0 (EuclideanSpace.single k (1 : ℂ)) =
      Complex.exp (-Complex.I * (τT / ((d : ℝ) + 1)) * ((weight d k : ℂ) / 2) ^ 2) •
        EuclideanSpace.single k (1 : ℂ) := by
  have heig : ((-Complex.I * (τT / ((d : ℝ) + 1))) • (spinGenZ d ^ 2))
      (EuclideanSpace.single k (1 : ℂ)) =
      (-Complex.I * (τT / ((d : ℝ) + 1)) * ((weight d k : ℂ) / 2) ^ 2) •
        EuclideanSpace.single k (1 : ℂ) := by
    rw [LinearMap.smul_apply, sq, mul_apply_eq_comp, spinGenZ_apply_single, map_smul,
      spinGenZ_apply_single, smul_smul, smul_smul]
    congr 1; ring
  have hexpZ : opExp ((-Complex.I * (τT / ((d : ℝ) + 1))) • (spinGenZ d ^ 2))
      (EuclideanSpace.single k (1 : ℂ)) =
      Complex.exp (-Complex.I * (τT / ((d : ℝ) + 1)) * ((weight d k : ℂ) / 2) ^ 2) •
        EuclideanSpace.single k (1 : ℂ) := by
    have : CompleteSpace (EuclideanSpace ℂ (Fin (d + 1))) := FiniteDimensional.completeSpace ℂ _
    change Module.End.toContinuousLinearMap _
        (opExp ((-Complex.I * (τT / ((d : ℝ) + 1))) • (spinGenZ d ^ 2)))
        (EuclideanSpace.single k (1 : ℂ)) = _
    rw [toContinuousLinearMap_opExp,
      ContinuousLinearMap.exp_apply_of_apply_eq_smul _ heig, Complex.exp_eq_exp_ℂ]
  rw [kickedTopFloquet_def, LinearMap.comp_apply, hexpZ,
    show (-Complex.I * ((0 : ℝ) : ℂ)) • spinGenX d = 0 by simp, opExp_zero, LinearMap.id_apply]

/-- **Case-1 Source Erratum Counterexample (`\label{eq:transformation-parameter}`,
`summary.tex:468–471`)**: on the spin-$1$ ($d = 2$, $2j + 1 = 3$) kicked-top sector at
$\tau_{\mathrm{A}} = 1/4, b_x = 0$, the corrected effective parameter
$\tau_{\mathrm{T}} = 2 \tau_{\mathrm{A}} (d + 1) = 3/2$ is not equal to the paper's formula
$\tau_{\mathrm{A}} \frac{j}{2(2j + 1)} = \frac{1}{24}$, even up to any global scalar factor
$c \in \mathbb{C}$. -/
theorem kickedTopFloquet_wrong_params_ne (c : ℂ) :
    kickedTopFloquet 2 (2 * (1 / 4 : ℝ) * ((2 : ℕ) + 1)) 0 ≠
      c • kickedTopFloquet 2 ((1 / 4 : ℝ) * ((2 : ℕ) / 2) / (2 * (2 * ((2 : ℕ) / 2) + 1))) 0 := by
  intro heq
  let w₁ : EuclideanSpace ℂ (Fin 3) := EuclideanSpace.single 1 (1 : ℂ)
  let w₂ : EuclideanSpace ℂ (Fin 3) := EuclideanSpace.single 2 (1 : ℂ)
  have hwt1 : weight 2 1 = 0 := by rw [weight_def]; norm_num
  have hwt2 : weight 2 2 = 2 := by rw [weight_def]; norm_num
  have hv1 := congr_arg (fun T : EuclideanSpace ℂ (Fin 3) →ₗ[ℂ] EuclideanSpace ℂ (Fin 3) ↦
    (T w₁).ofLp 1) heq
  have hv2 := congr_arg (fun T : EuclideanSpace ℂ (Fin 3) →ₗ[ℂ] EuclideanSpace ℂ (Fin 3) ↦
    (T w₂).ofLp 2) heq
  simp only [LinearMap.smul_apply, kickedTopFloquet_zero_single, hwt1, hwt2, PiLp.smul_apply,
    smul_eq_mul, w₁, w₂, EuclideanSpace.single, PiLp.single_apply] at hv1 hv2
  norm_num at hv1 hv2
  rw [← hv1, one_mul] at hv2
  have hargL : (-Complex.I * (1 / 2 : ℝ) : ℂ) = ⟨0, -(1 / 2 : ℝ)⟩ := Complex.ext (by simp) (by simp)
  have hargR : (-Complex.I * (1 / 72 : ℝ) : ℂ) = ⟨0, -(1 / 72 : ℝ)⟩ :=
    Complex.ext (by simp) (by simp)
  have hv2' : Complex.exp (-Complex.I * (1 / 2 : ℝ)) = Complex.exp (-Complex.I * (1 / 72 : ℝ)) := by
    convert hv2 using 2 <;> norm_num
  have him' := congr_arg Complex.im hv2'
  rw [hargL, hargR, Complex.exp_im, Complex.exp_im, Real.exp_zero, one_mul, one_mul,
    Real.sin_neg, Real.sin_neg] at him'
  have hsin : Real.sin (1 / 72 : ℝ) < Real.sin (1 / 2 : ℝ) :=
    Real.sin_lt_sin_of_lt_of_le_pi_div_two (by linarith [Real.pi_gt_d2])
      (by linarith [Real.pi_gt_d2]) (by norm_num)
  linarith

/-- Combined Case-1 counterexample to Eq. (`\label{eq:equivalence-kt-ata}`,
`summary.tex:449–453`): at $N = 1, \tau_{\mathrm{A}} = 0, b_x = 1$, the paper's unscaled
$b_x J_x$ exponent with negative global phase does not equal $U_{\mathrm{KA}}(0, 1)$. -/
theorem ataFloquetUnitary_ne_paper_eq :
    ataFloquetUnitary 1 0 1 ≠
      Complex.exp (-Complex.I * ((0 : ℝ) * (1 : ℕ) / 2)) •
        (opExp ((-Complex.I * (1 : ℝ)) • collectiveSpinX 1) ∘ₗ
          opExp ((-Complex.I * (2 * (0 : ℝ))) • (collectiveSpinZ 1 ^ 2))) := by
  have hL : ataFloquetUnitary 1 0 1 = kickUnitary 1 1 := by
    rw [ataFloquetUnitary_def, ataUnitary_def, ataHamiltonian_def]
    simp
  have hR : Complex.exp (-Complex.I * ((0 : ℝ) * (1 : ℕ) / 2)) •
        (opExp ((-Complex.I * (1 : ℝ)) • collectiveSpinX 1) ∘ₗ
          opExp ((-Complex.I * (2 * (0 : ℝ))) • (collectiveSpinZ 1 ^ 2))) =
      opExp ((-Complex.I * (1 : ℝ)) • collectiveSpinX 1) := by
    simp
  rw [hL, hR]
  exact kickUnitary_ne_single_spinX_exp

end SmallNWitnessesAndErrata

section PerturbationModels

/-- Nearest-neighbour Ising-chain Floquet evolution
$U_{\mathrm{KC}}(\tau_{\mathrm{C}}, b_x) = U_{\mathrm{K}}(b_x) U_{\mathrm{C}}(\tau_{\mathrm{C}})$
(Sec. 2.2). -/
noncomputable def isingChainFloquet (N : ℕ) (τC bx : ℝ) : QubitSpace N →ₗ[ℂ] QubitSpace N :=
  kickUnitary N bx ∘ₗ isingChainUnitary N τC

/-- Definitional expansion of `isingChainFloquet`. -/
lemma isingChainFloquet_def (N : ℕ) (τC bx : ℝ) :
    isingChainFloquet N τC bx = kickUnitary N bx ∘ₗ isingChainUnitary N τC := (rfl)

/-- Norm preservation (unitarity) for `isingChainFloquet`. -/
theorem norm_isingChainFloquet (N : ℕ) (τC bx : ℝ) (ψ : QubitSpace N) :
    ‖isingChainFloquet N τC bx ψ‖ = ‖ψ‖ := by
  rw [isingChainFloquet_def, LinearMap.comp_apply, norm_kickUnitary, norm_isingChainUnitary]

/-- General perturbed all-to-all kicked Ising Floquet evolution
$\tilde{U}(\tau_{\mathrm{A}}, b_x; H_{\mathrm{P}}) =
U_{\mathrm{K}}(b_x)\,\exp(-i H_{\mathrm{P}})\,U_{\mathrm{A}}(\tau_{\mathrm{A}})$
(`summary.tex:524–529, 613–618`). -/
noncomputable def perturbedAtaFloquet (N : ℕ) (τA bx : ℝ)
    (HP : QubitSpace N →ₗ[ℂ] QubitSpace N) : QubitSpace N →ₗ[ℂ] QubitSpace N :=
  kickUnitary N bx ∘ₗ opExp (-Complex.I • HP) ∘ₗ ataUnitary N τA

/-- Definitional expansion of `perturbedAtaFloquet`. -/
lemma perturbedAtaFloquet_def (N : ℕ) (τA bx : ℝ) (HP : QubitSpace N →ₗ[ℂ] QubitSpace N) :
    perturbedAtaFloquet N τA bx HP =
      kickUnitary N bx ∘ₗ opExp (-Complex.I • HP) ∘ₗ ataUnitary N τA := (rfl)

/-- At zero perturbation $H_{\mathrm{P}} = 0$, `perturbedAtaFloquet` reduces to
`ataFloquetUnitary`. -/
@[simp] lemma perturbedAtaFloquet_zero (N : ℕ) (τA bx : ℝ) :
    perturbedAtaFloquet N τA bx 0 = ataFloquetUnitary N τA bx := by
  rw [perturbedAtaFloquet_def, smul_zero, opExp_zero, LinearMap.id_comp, ataFloquetUnitary_def]

/-- Norm preservation (unitarity) for `perturbedAtaFloquet` under symmetric perturbations. -/
theorem norm_perturbedAtaFloquet (N : ℕ) (τA bx : ℝ) {HP : QubitSpace N →ₗ[ℂ] QubitSpace N}
    (hHP : HP.IsSymmetric) (ψ : QubitSpace N) :
    ‖perturbedAtaFloquet N τA bx HP ψ‖ = ‖ψ‖ := by
  rw [perturbedAtaFloquet_def, LinearMap.comp_apply, LinearMap.comp_apply, norm_kickUnitary,
    norm_opExp_neg_I_smul hHP, norm_ataUnitary]

/-- Exact Ising-chain perturbation splitting (Sec. 3.2): because $H_{\mathrm{A}}$ and
$H_{\mathrm{RC}}(\boldsymbol{\delta})$ commute, the perturbed evolution equals
$U_{\mathrm{K}}(b_x)\,\exp\bigl(-i(H_{\mathrm{A}}(\tau_{\mathrm{A}}) +
H_{\mathrm{RC}}(\boldsymbol{\delta}))\bigr)$ with zero splitting error. -/
theorem perturbedAtaFloquet_randomChain_eq (N : ℕ) (τA bx : ℝ) (δ : Fin N → ℝ) :
    perturbedAtaFloquet N τA bx (randomChainHamiltonian N δ) =
      kickUnitary N bx ∘ₗ
        opExp (-Complex.I • (ataHamiltonian N τA + randomChainHamiltonian N δ)) := by
  rw [perturbedAtaFloquet_def, opExp_ataHamiltonian_add_randomChainHamiltonian,
    randomChainUnitary_def]

/-- First-order small-$\delta$ operator splitting bound (`\label{eq:deltaHamiltonian}`,
`summary.tex:506`):
$\|\exp(-i(A + \delta B)) - \exp(-i A)\exp(-i\delta B)\| = O(\delta)$ as $\delta \to 0$. -/
theorem isBigO_opExp_perturbation {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E] (A B : E →ₗ[ℂ] E) :
    (fun δ : ℝ ↦
      Module.End.toContinuousLinearMap E (opExp (-Complex.I • (A + (δ : ℂ) • B))) -
        Module.End.toContinuousLinearMap E (opExp (-Complex.I • A)) *
          Module.End.toContinuousLinearMap E (opExp ((-Complex.I * δ) • B))) =O[nhds (0 : ℝ)]
      fun δ : ℝ ↦ δ := by
  have : CompleteSpace E := FiniteDimensional.completeSpace ℂ E
  let Ac : E →L[ℂ] E := Module.End.toContinuousLinearMap E A
  let Bc : E →L[ℂ] E := Module.End.toContinuousLinearMap E B
  let f : ℝ → (E →L[ℂ] E) := fun δ ↦
    NormedSpace.exp (-Complex.I • (Ac + (δ : ℂ) • Bc)) -
      NormedSpace.exp (-Complex.I • Ac) * NormedSpace.exp ((-Complex.I * (δ : ℂ)) • Bc)
  have hf_eq : f = fun δ : ℝ ↦
      Module.End.toContinuousLinearMap E (opExp (-Complex.I • (A + (δ : ℂ) • B))) -
        Module.End.toContinuousLinearMap E (opExp (-Complex.I • A)) *
          Module.End.toContinuousLinearMap E (opExp ((-Complex.I * δ) • B)) := funext fun δ ↦ by
    simp only [f, toContinuousLinearMap_opExp, map_smul, map_add, Ac, Bc]
  have hf0 : f 0 = 0 := by
    let _ : NormedAlgebra ℚ (E →L[ℂ] E) := NormedAlgebra.restrictScalars ℚ ℂ (E →L[ℂ] E)
    simp [f, NormedSpace.exp_zero]
  have hfdiff : DifferentiableAt ℝ f 0 := by
    have h1 : Differentiable ℝ fun δ : ℝ ↦ (-Complex.I • (Ac + (δ : ℂ) • Bc)) :=
      (differentiable_const (-Complex.I : ℂ)).smul ((differentiable_const Ac).add
        ((Complex.ofRealCLM.differentiable).smul_const Bc))
    have h2 : Differentiable ℝ fun δ : ℝ ↦ ((-Complex.I * (δ : ℂ)) • Bc) :=
      ((differentiable_const (-Complex.I : ℂ)).mul
        Complex.ofRealCLM.differentiable).smul_const Bc
    let _ : NormedAlgebra ℚ (E →L[ℂ] E) := NormedAlgebra.restrictScalars ℚ ℂ (E →L[ℂ] E)
    have hexp : Differentiable ℝ (NormedSpace.exp : (E →L[ℂ] E) → (E →L[ℂ] E)) :=
      ((NormedSpace.contDiff_exp (𝕂 := ℂ) (k := (1 : ℕ∞))).restrict_scalars ℝ).differentiable
        one_ne_zero
    exact ((hexp.comp h1).sub ((differentiable_const (NormedSpace.exp (-Complex.I • Ac))).mul
      (hexp.comp h2))) 0
  have hbo : (fun δ : ℝ ↦ f δ - f 0) =O[nhds 0] fun δ : ℝ ↦ δ - 0 := hfdiff.isBigO_sub
  have hbo' : f =O[nhds 0] fun δ : ℝ ↦ δ := by
    simpa only [hf0, sub_zero] using hbo
  rwa [hf_eq] at hbo'

end PerturbationModels

end Papers.arxiv_2604_14798
