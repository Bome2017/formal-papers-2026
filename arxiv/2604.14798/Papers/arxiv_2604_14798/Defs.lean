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

public import PaperLib.LinearAlgebra.QuantumInformation.Defs
public import Mathlib.Analysis.Normed.Algebra.Exponential
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import TauCeti.RepresentationTheory.ClassicalGroups.Differential.Basic
public import TauCeti.RepresentationTheory.SU2.HolomorphicExtension

import PaperLib.LinearAlgebra.QuantumInformation.PauliGroup
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Core Definitions for the All-to-All Ising Model and Kicked Top

This module defines the physical Hamiltonians, Floquet evolution operators, collective spin
operators, classical and quantum kicked-top evolutions, Ising-chain perturbations, and random
matrix spectral statistics from Amaro-Alcalá and Pineda (`arXiv:2604.14798v1`).

## Main declarations

- `Papers.arxiv_2604_14798.opExp`: operator exponential on finite-dimensional complex normed
  spaces via `NormedSpace.exp`.
- `Papers.arxiv_2604_14798.collectiveSpinX`, `collectiveSpinY`, `collectiveSpinZ`, `totalSpinSq`:
  collective spin operators $J_x, J_y, J_z$ and total angular momentum squared $\mathbf{J}^2$
  on `QuantumInformation.QubitSpace N`.
- `Papers.arxiv_2604_14798.ataHamiltonian`, `kickHamiltonian`, `ataUnitary`, `kickUnitary`,
  `ataFloquetUnitary`: all-to-all Ising Hamiltonian $H_{\mathrm{A}}(\tau_{\mathrm{A}})$,
  transverse kick $H_{\mathrm{K}}(b_x)$, and Floquet operator $U_{\mathrm{KA}}$.
- `Papers.arxiv_2604_14798.isingChainHamiltonian`, `isingChainUnitary`,
  `randomChainHamiltonian`, `randomChainUnitary`: nearest-neighbour and random-coupling Ising
  chain perturbations.
- `Papers.arxiv_2604_14798.classicalKickedTopStep`: classical stroboscopic kicked-top map $F$ on
  `EuclideanSpace ℝ (Fin 3)`.
- `Papers.arxiv_2604_14798.spinGenOfMatrix`, `spinGenX`, `spinGenY`, `spinGenZ`, `spinCasimir`,
  `kickedTopFloquet`: spin-$j$ ($j = d/2$) generators and quantum kicked-top Floquet operator on
  `EuclideanSpace ℂ (Fin (d + 1))`.
- `Papers.arxiv_2604_14798.spacingRatio`, `meanSpacingRatio`, `staircaseCount`,
  `spectralRigidityDeviation`, `spectralRigidity`, `poissonRatio`, `goeRatio`, `gueRatio`:
  nearest-neighbour level-spacing ratio $\tilde{r}_n$, average $r$, and Dyson–Mehta $\Delta_3(L)$
  spectral rigidity.

## Source correspondence

- `summary.tex` (`arXiv:2604.14798v1`):
  - Eq.: `ataHamiltonian`
  - Eq.: `kickHamiltonian`
  - Eqs.,: `ataUnitary`, `kickUnitary`,
    `ataFloquetUnitary`
  - Eq.: `classicalKickedTopStep`
  - Eq.: `collectiveSpinX`, `collectiveSpinY`,
    `collectiveSpinZ`, `totalSpinSq`
  - Eq.: `kickedTopFloquet`
  - Eqs.,: `isingChainHamiltonian`,
    `isingChainUnitary`
  - Eq.: `spacingRatio`, `meanSpacingRatio`, `poissonRatio`,
    `goeRatio`, `gueRatio`
  - Section `\label{sec:intro-rmt}` ($\Delta_3(L)$): `staircaseCount`,
    `spectralRigidityDeviation`, `spectralRigidity`
  - Eqs.,:
    `randomChainHamiltonian`, `randomChainUnitary`

## Formalization Notes

None in this definitions module; see `README.md#formalization-notes` for discrepancies in the
subsequent algebraic identities.
-/

public section

open scoped InnerProductSpace Matrix

namespace Papers.arxiv_2604_14798

open QuantumInformation TauCeti TauCeti.SU2

section OperatorExponential

/-- Operator exponential $\exp(A)$ on a finite-dimensional complex normed space $E$, defined by
transporting `NormedSpace.exp` across `Module.End.toContinuousLinearMap E`. -/
noncomputable def opExp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E] (A : E →ₗ[ℂ] E) : E →ₗ[ℂ] E :=
  (Module.End.toContinuousLinearMap E).symm
    (NormedSpace.exp (Module.End.toContinuousLinearMap E A))

/-- Unfolding identity for `opExp`. -/
lemma opExp_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    (A : E →ₗ[ℂ] E) :
    opExp A = (Module.End.toContinuousLinearMap E).symm
      (NormedSpace.exp (Module.End.toContinuousLinearMap E A)) :=
  (rfl)

/-- Converting `opExp A` to a continuous linear map yields `NormedSpace.exp` of `A`. -/
@[simp]
lemma toContinuousLinearMap_opExp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E] (A : E →ₗ[ℂ] E) :
    Module.End.toContinuousLinearMap E (opExp A) =
      NormedSpace.exp (Module.End.toContinuousLinearMap E A) :=
  (Module.End.toContinuousLinearMap E).apply_symm_apply _

/-- The operator exponential of the zero map is the identity map. -/
@[simp]
lemma opExp_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E] :
    opExp (0 : E →ₗ[ℂ] E) = LinearMap.id := by
  rw [opExp_def, map_zero, NormedSpace.exp_zero, map_one]
  rfl

/-- Commuting endomorphisms satisfy $\exp(A + B) = \exp(A) \circ \exp(B)$. -/
lemma opExp_add_of_commute {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E] {A B : E →ₗ[ℂ] E} (hcomm : Commute A B) :
    opExp (A + B) = opExp A ∘ₗ opExp B := by
  let _ : NormedAlgebra ℚ (E →L[ℂ] E) := NormedAlgebra.restrictScalars ℚ ℂ (E →L[ℂ] E)
  rw [opExp_def, map_add, NormedSpace.exp_add_of_commute (hcomm.map _), map_mul]
  rfl

/-- The operator exponential of `-A` composes with `opExp A` to the identity on the left. -/
@[simp]
lemma opExp_neg_comp_self {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E] (A : E →ₗ[ℂ] E) :
    opExp (-A) ∘ₗ opExp A = LinearMap.id := by
  rw [← opExp_add_of_commute (Commute.neg_left rfl), neg_add_cancel, opExp_zero]

/-- The operator exponential of `-A` composes with `opExp A` to the identity on the right. -/
@[simp]
lemma opExp_comp_neg_self {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E] (A : E →ₗ[ℂ] E) :
    opExp A ∘ₗ opExp (-A) = LinearMap.id := by
  rw [← opExp_add_of_commute (Commute.neg_right rfl), add_neg_cancel, opExp_zero]

/-- The operator exponential of a scalar multiple $c \cdot \mathrm{id}$ is
$e^c \cdot \mathrm{id}$. -/
@[simp]
lemma opExp_smul_id {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E] (c : ℂ) :
    opExp (c • (LinearMap.id : E →ₗ[ℂ] E)) = Complex.exp c • (LinearMap.id : E →ₗ[ℂ] E) := by
  apply (Module.End.toContinuousLinearMap E).injective
  rw [toContinuousLinearMap_opExp, map_smul, map_smul]
  change NormedSpace.exp (c • (1 : E →L[ℂ] E)) = Complex.exp c • (1 : E →L[ℂ] E)
  rw [← Algebra.algebraMap_eq_smul_one, ← Algebra.algebraMap_eq_smul_one,
    ← NormedSpace.algebraMap_exp_comm, Complex.exp_eq_exp_ℂ]

end OperatorExponential

section CollectiveSpinAndHamiltonians

/-- Collective $x$-spin operator $J_x = \frac{1}{2} \sum_{i=0}^{N-1} \sigma_i^x$ on
`QubitSpace N`. -/
noncomputable def collectiveSpinX (N : ℕ) : QubitSpace N →ₗ[ℂ] QubitSpace N :=
  ((1 / 2 : ℝ) : ℂ) • ∑ i : Fin N, pauliXOp i

/-- Definitional expansion of `collectiveSpinX`. -/
lemma collectiveSpinX_def (N : ℕ) :
    collectiveSpinX N = ((1 / 2 : ℝ) : ℂ) • ∑ i : Fin N, pauliXOp i :=
  (rfl)

/-- Evaluation of `collectiveSpinX` on a state vector. -/
@[simp]
lemma collectiveSpinX_apply (N : ℕ) (ψ : QubitSpace N) :
    collectiveSpinX N ψ = ((1 / 2 : ℝ) : ℂ) • ∑ i : Fin N, pauliXOp i ψ := by
  simp [collectiveSpinX_def]

/-- Collective $y$-spin operator $J_y = \frac{1}{2} \sum_{i=0}^{N-1} \sigma_i^y$ on
`QubitSpace N`. -/
noncomputable def collectiveSpinY (N : ℕ) : QubitSpace N →ₗ[ℂ] QubitSpace N :=
  ((1 / 2 : ℝ) : ℂ) • ∑ i : Fin N, pauliYOp i

/-- Definitional expansion of `collectiveSpinY`. -/
lemma collectiveSpinY_def (N : ℕ) :
    collectiveSpinY N = ((1 / 2 : ℝ) : ℂ) • ∑ i : Fin N, pauliYOp i :=
  (rfl)

/-- Evaluation of `collectiveSpinY` on a state vector. -/
@[simp]
lemma collectiveSpinY_apply (N : ℕ) (ψ : QubitSpace N) :
    collectiveSpinY N ψ = ((1 / 2 : ℝ) : ℂ) • ∑ i : Fin N, pauliYOp i ψ := by
  simp [collectiveSpinY_def]

/-- Collective $z$-spin operator $J_z = \frac{1}{2} \sum_{i=0}^{N-1} \sigma_i^z$ on
`QubitSpace N`. -/
noncomputable def collectiveSpinZ (N : ℕ) : QubitSpace N →ₗ[ℂ] QubitSpace N :=
  ((1 / 2 : ℝ) : ℂ) • ∑ i : Fin N, pauliZOp i

/-- Definitional expansion of `collectiveSpinZ`. -/
lemma collectiveSpinZ_def (N : ℕ) :
    collectiveSpinZ N = ((1 / 2 : ℝ) : ℂ) • ∑ i : Fin N, pauliZOp i :=
  (rfl)

/-- Evaluation of `collectiveSpinZ` on a state vector. -/
@[simp]
lemma collectiveSpinZ_apply (N : ℕ) (ψ : QubitSpace N) :
    collectiveSpinZ N ψ = ((1 / 2 : ℝ) : ℂ) • ∑ i : Fin N, pauliZOp i ψ := by
  simp [collectiveSpinZ_def]

/-- Total angular momentum squared $\mathbf{J}^2 = J_x^2 + J_y^2 + J_z^2$ on `QubitSpace N`. -/
noncomputable def totalSpinSq (N : ℕ) : QubitSpace N →ₗ[ℂ] QubitSpace N :=
  collectiveSpinX N ^ 2 + collectiveSpinY N ^ 2 + collectiveSpinZ N ^ 2

/-- Definitional expansion of `totalSpinSq`. -/
lemma totalSpinSq_def (N : ℕ) :
    totalSpinSq N = collectiveSpinX N ^ 2 + collectiveSpinY N ^ 2 + collectiveSpinZ N ^ 2 :=
  (rfl)

/-- Evaluation of `totalSpinSq` on a state vector. -/
@[simp]
lemma totalSpinSq_apply (N : ℕ) (ψ : QubitSpace N) :
    totalSpinSq N ψ =
      collectiveSpinX N (collectiveSpinX N ψ) + collectiveSpinY N (collectiveSpinY N ψ) +
        collectiveSpinZ N (collectiveSpinZ N ψ) := by
  simp [totalSpinSq_def, pow_two]

/-- All-to-all Ising Hamiltonian
$H_{\mathrm{A}}(\tau_{\mathrm{A}}) = \tau_{\mathrm{A}} \sum_{i < k} \sigma_i^z \sigma_k^z$
on `QubitSpace N`. -/
noncomputable def ataHamiltonian (N : ℕ) (τA : ℝ) : QubitSpace N →ₗ[ℂ] QubitSpace N :=
  (τA : ℂ) • ∑ p ∈ (Finset.univ : Finset (Fin N × Fin N)).filter (fun p ↦ p.1 < p.2),
    pauliZOp p.1 ∘ₗ pauliZOp p.2

/-- Definitional expansion of `ataHamiltonian`. -/
lemma ataHamiltonian_def (N : ℕ) (τA : ℝ) :
    ataHamiltonian N τA =
      (τA : ℂ) • ∑ p ∈ (Finset.univ : Finset (Fin N × Fin N)).filter (fun p ↦ p.1 < p.2),
        pauliZOp p.1 ∘ₗ pauliZOp p.2 :=
  (rfl)

/-- Coordinate evaluation of `ataHamiltonian` on a state vector. -/
@[simp]
lemma ataHamiltonian_apply (N : ℕ) (τA : ℝ) (ψ : QubitSpace N) (x : Fin N → Bool) :
    (ataHamiltonian N τA ψ).ofLp x =
      (τA : ℂ) * (∑ p ∈ (Finset.univ : Finset (Fin N × Fin N)).filter (fun p ↦ p.1 < p.2),
        ((bitSpin (x p.1) * bitSpin (x p.2) : ℝ) : ℂ)) * ψ.ofLp x := by
  simp only [ataHamiltonian_def, LinearMap.smul_apply, LinearMap.sum_apply, LinearMap.comp_apply,
    PiLp.smul_apply, WithLp.ofLp_sum, Finset.sum_apply, pauliZOp_apply, smul_eq_mul,
    Complex.ofReal_mul, ← mul_assoc]
  rw [← Finset.sum_mul, mul_assoc]

/-- Transverse magnetic kick Hamiltonian
$H_{\mathrm{K}}(b_x) = b_x \sum_{i=0}^{N-1} \sigma_i^x$ on `QubitSpace N`. -/
noncomputable def kickHamiltonian (N : ℕ) (bx : ℝ) : QubitSpace N →ₗ[ℂ] QubitSpace N :=
  (bx : ℂ) • ∑ i : Fin N, pauliXOp i

/-- Definitional expansion of `kickHamiltonian`. -/
lemma kickHamiltonian_def (N : ℕ) (bx : ℝ) :
    kickHamiltonian N bx = (bx : ℂ) • ∑ i : Fin N, pauliXOp i :=
  (rfl)

/-- Evaluation of `kickHamiltonian` on a state vector. -/
@[simp]
lemma kickHamiltonian_apply (N : ℕ) (bx : ℝ) (ψ : QubitSpace N) :
    kickHamiltonian N bx ψ = (bx : ℂ) • ∑ i : Fin N, pauliXOp i ψ := by
  simp [kickHamiltonian_def]

/-- Unitary evolution $U_{\mathrm{A}}(\tau_{\mathrm{A}}) =
\exp(-i H_{\mathrm{A}}(\tau_{\mathrm{A}}))$ generated by the all-to-all Ising Hamiltonian. -/
noncomputable def ataUnitary (N : ℕ) (τA : ℝ) : QubitSpace N →ₗ[ℂ] QubitSpace N :=
  opExp (-Complex.I • ataHamiltonian N τA)

/-- Definitional expansion of `ataUnitary`. -/
lemma ataUnitary_def (N : ℕ) (τA : ℝ) :
    ataUnitary N τA = opExp (-Complex.I • ataHamiltonian N τA) :=
  (rfl)

/-- Unitary evolution $U_{\mathrm{K}}(b_x) = \exp(-i H_{\mathrm{K}}(b_x))$ generated by the
transverse magnetic kick Hamiltonian. -/
noncomputable def kickUnitary (N : ℕ) (bx : ℝ) : QubitSpace N →ₗ[ℂ] QubitSpace N :=
  opExp (-Complex.I • kickHamiltonian N bx)

/-- Definitional expansion of `kickUnitary`. -/
lemma kickUnitary_def (N : ℕ) (bx : ℝ) :
    kickUnitary N bx = opExp (-Complex.I • kickHamiltonian N bx) :=
  (rfl)

/-- Floquet unitary $U_{\mathrm{KA}}(\tau_{\mathrm{A}}, b_x) = U_{\mathrm{K}}(b_x) \circ
U_{\mathrm{A}}(\tau_{\mathrm{A}})$ of the kicked all-to-all Ising spin model. -/
noncomputable def ataFloquetUnitary (N : ℕ) (τA bx : ℝ) : QubitSpace N →ₗ[ℂ] QubitSpace N :=
  kickUnitary N bx ∘ₗ ataUnitary N τA

/-- Definitional expansion of `ataFloquetUnitary`. -/
lemma ataFloquetUnitary_def (N : ℕ) (τA bx : ℝ) :
    ataFloquetUnitary N τA bx = kickUnitary N bx ∘ₗ ataUnitary N τA :=
  (rfl)

/-- Evaluation of `ataFloquetUnitary` on a state vector. -/
@[simp]
lemma ataFloquetUnitary_apply (N : ℕ) (τA bx : ℝ) (ψ : QubitSpace N) :
    ataFloquetUnitary N τA bx ψ = kickUnitary N bx (ataUnitary N τA ψ) :=
  (rfl)

/-- Periodic cyclic successor index $(i + 1) \bmod N$ on `Fin N`. -/
def nextSite {N : ℕ} (i : Fin N) : Fin N :=
  ⟨(i.val + 1) % N, Nat.mod_lt _ i.pos⟩

/-- Nearest-neighbour Ising chain Hamiltonian
$H_{\mathrm{C}} = \sum_{i=0}^{N-1} \sigma_i^z \sigma_{i+1}^z$ with periodic boundary conditions on
`QubitSpace N`. -/
noncomputable def isingChainHamiltonian (N : ℕ) : QubitSpace N →ₗ[ℂ] QubitSpace N :=
  ∑ i : Fin N, pauliZOp i ∘ₗ pauliZOp (nextSite i)

/-- Definitional expansion of `isingChainHamiltonian`. -/
lemma isingChainHamiltonian_def (N : ℕ) :
    isingChainHamiltonian N = ∑ i : Fin N, pauliZOp i ∘ₗ pauliZOp (nextSite i) :=
  (rfl)

/-- Unitary evolution
$U_{\mathrm{C}}(\tau_{\mathrm{C}}) = \exp(-i \tau_{\mathrm{C}} H_{\mathrm{C}})$
for the nearest-neighbour Ising chain. -/
noncomputable def isingChainUnitary (N : ℕ) (τC : ℝ) : QubitSpace N →ₗ[ℂ] QubitSpace N :=
  opExp ((-Complex.I * τC) • isingChainHamiltonian N)

/-- Definitional expansion of `isingChainUnitary`. -/
lemma isingChainUnitary_def (N : ℕ) (τC : ℝ) :
    isingChainUnitary N τC = opExp ((-Complex.I * τC) • isingChainHamiltonian N) :=
  (rfl)

/-- Disordered Ising-chain perturbation Hamiltonian
$H_{\mathrm{RC}}(\boldsymbol{\delta}) = \sum_{i=0}^{N-1} \delta_i \sigma_i^z \sigma_{i+1}^z$ on
`QubitSpace N`. -/
noncomputable def randomChainHamiltonian (N : ℕ) (δ : Fin N → ℝ) :
    QubitSpace N →ₗ[ℂ] QubitSpace N :=
  ∑ i : Fin N, (δ i : ℂ) • (pauliZOp i ∘ₗ pauliZOp (nextSite i))

/-- Definitional expansion of `randomChainHamiltonian`. -/
lemma randomChainHamiltonian_def (N : ℕ) (δ : Fin N → ℝ) :
    randomChainHamiltonian N δ =
      ∑ i : Fin N, (δ i : ℂ) • (pauliZOp i ∘ₗ pauliZOp (nextSite i)) :=
  (rfl)

/-- Unitary perturbation $U_{\mathrm{RC}}(\boldsymbol{\delta}) =
\exp(-i H_{\mathrm{RC}}(\boldsymbol{\delta}))$ generated by the random Ising chain. -/
noncomputable def randomChainUnitary (N : ℕ) (δ : Fin N → ℝ) : QubitSpace N →ₗ[ℂ] QubitSpace N :=
  opExp (-Complex.I • randomChainHamiltonian N δ)

/-- Definitional expansion of `randomChainUnitary`. -/
lemma randomChainUnitary_def (N : ℕ) (δ : Fin N → ℝ) :
    randomChainUnitary N δ = opExp (-Complex.I • randomChainHamiltonian N δ) :=
  (rfl)

end CollectiveSpinAndHamiltonians

section KickedTopModels

/-- Classical stroboscopic kicked-top evolution map $F(\tau_{\mathrm{T}}, \alpha)$ on
`EuclideanSpace ℝ (Fin 3)` (an $x$-rotation followed by a $z$-twist of angle
$\tau_{\mathrm{T}} z'$). -/
noncomputable def classicalKickedTopStep (τT α : ℝ)
    (v : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  let jx := v.ofLp 0
  let jy := v.ofLp 1
  let jz := v.ofLp 2
  let y' := jy * Real.cos α - jz * Real.sin α
  let z' := jy * Real.sin α + jz * Real.cos α
  WithLp.toLp 2 ![
    jx * Real.cos (τT * z') - y' * Real.sin (τT * z'),
    jx * Real.sin (τT * z') + y' * Real.cos (τT * z'),
    z']

/-- Coordinate evaluation of `classicalKickedTopStep` at the $0$-th ($x$) component. -/
@[simp]
lemma classicalKickedTopStep_apply_zero (τT α : ℝ) (v : EuclideanSpace ℝ (Fin 3)) :
    (classicalKickedTopStep τT α v).ofLp 0 =
      v.ofLp 0 * Real.cos (τT * (v.ofLp 1 * Real.sin α + v.ofLp 2 * Real.cos α)) -
        (v.ofLp 1 * Real.cos α - v.ofLp 2 * Real.sin α) *
          Real.sin (τT * (v.ofLp 1 * Real.sin α + v.ofLp 2 * Real.cos α)) :=
  (rfl)

/-- Coordinate evaluation of `classicalKickedTopStep` at the $1$-st ($y$) component. -/
@[simp]
lemma classicalKickedTopStep_apply_one (τT α : ℝ) (v : EuclideanSpace ℝ (Fin 3)) :
    (classicalKickedTopStep τT α v).ofLp 1 =
      v.ofLp 0 * Real.sin (τT * (v.ofLp 1 * Real.sin α + v.ofLp 2 * Real.cos α)) +
        (v.ofLp 1 * Real.cos α - v.ofLp 2 * Real.sin α) *
          Real.cos (τT * (v.ofLp 1 * Real.sin α + v.ofLp 2 * Real.cos α)) :=
  (rfl)

/-- Coordinate evaluation of `classicalKickedTopStep` at the $2$-nd ($z$) component. -/
@[simp]
lemma classicalKickedTopStep_apply_two (τT α : ℝ) (v : EuclideanSpace ℝ (Fin 3)) :
    (classicalKickedTopStep τT α v).ofLp 2 =
      v.ofLp 1 * Real.sin α + v.ofLp 2 * Real.cos α :=
  (rfl)

/-- Infinitesimal Lie-algebra action of $X \in \mathfrak{gl}_2(\mathbb{C})$ on the spin-$j$
($j = d / 2$, dimension $d + 1$) symmetric-power model `EuclideanSpace ℂ (Fin (d + 1))`. -/
noncomputable def spinGenOfMatrix (d : ℕ) (X : Matrix (Fin 2) (Fin 2) ℂ) :
    EuclideanSpace ℂ (Fin (d + 1)) →ₗ[ℂ] EuclideanSpace ℂ (Fin (d + 1)) :=
  (isPolynomialRep_symPowerModelGL d).isRationalRep.differential X

/-- Definitional expansion of `spinGenOfMatrix`. -/
lemma spinGenOfMatrix_def (d : ℕ) (X : Matrix (Fin 2) (Fin 2) ℂ) :
    spinGenOfMatrix d X = (isPolynomialRep_symPowerModelGL d).isRationalRep.differential X :=
  (rfl)

/-- Spin-$d/2$ generator $J_x^{(d)} = d\pi_d(\tfrac{1}{2}\sigma^x)$ on
`EuclideanSpace ℂ (Fin (d + 1))`. -/
noncomputable def spinGenX (d : ℕ) :
    EuclideanSpace ℂ (Fin (d + 1)) →ₗ[ℂ] EuclideanSpace ℂ (Fin (d + 1)) :=
  ((1 / 2 : ℝ) : ℂ) • spinGenOfMatrix d (pauliXMat.map Complex.ofReal)

/-- Definitional expansion of `spinGenX`. -/
lemma spinGenX_def (d : ℕ) :
    spinGenX d = ((1 / 2 : ℝ) : ℂ) • spinGenOfMatrix d (pauliXMat.map Complex.ofReal) :=
  (rfl)

/-- Spin-$d/2$ generator $J_y^{(d)} = d\pi_d(\tfrac{1}{2}\sigma^y)$ on
`EuclideanSpace ℂ (Fin (d + 1))`. -/
noncomputable def spinGenY (d : ℕ) :
    EuclideanSpace ℂ (Fin (d + 1)) →ₗ[ℂ] EuclideanSpace ℂ (Fin (d + 1)) :=
  ((1 / 2 : ℝ) : ℂ) • spinGenOfMatrix d pauliYMat

/-- Definitional expansion of `spinGenY`. -/
lemma spinGenY_def (d : ℕ) :
    spinGenY d = ((1 / 2 : ℝ) : ℂ) • spinGenOfMatrix d pauliYMat :=
  (rfl)

/-- Spin-$d/2$ generator $J_z^{(d)} = d\pi_d(\tfrac{1}{2}\sigma^z)$ on
`EuclideanSpace ℂ (Fin (d + 1))`. -/
noncomputable def spinGenZ (d : ℕ) :
    EuclideanSpace ℂ (Fin (d + 1)) →ₗ[ℂ] EuclideanSpace ℂ (Fin (d + 1)) :=
  ((1 / 2 : ℝ) : ℂ) • spinGenOfMatrix d (pauliZMat.map Complex.ofReal)

/-- Definitional expansion of `spinGenZ`. -/
lemma spinGenZ_def (d : ℕ) :
    spinGenZ d = ((1 / 2 : ℝ) : ℂ) • spinGenOfMatrix d (pauliZMat.map Complex.ofReal) :=
  (rfl)

/-- Casimir operator $\mathbf{J}^2 = (J_x^{(d)})^2 + (J_y^{(d)})^2 + (J_z^{(d)})^2$ on the
spin-$d/2$ model `EuclideanSpace ℂ (Fin (d + 1))`. -/
noncomputable def spinCasimir (d : ℕ) :
    EuclideanSpace ℂ (Fin (d + 1)) →ₗ[ℂ] EuclideanSpace ℂ (Fin (d + 1)) :=
  spinGenX d ^ 2 + spinGenY d ^ 2 + spinGenZ d ^ 2

/-- Definitional expansion of `spinCasimir`. -/
lemma spinCasimir_def (d : ℕ) :
    spinCasimir d = spinGenX d ^ 2 + spinGenY d ^ 2 + spinGenZ d ^ 2 :=
  (rfl)

/-- Quantum kicked-top Floquet unitary operator
$U_{\mathrm{KT}}^{(d)}(\tau_{\mathrm{T}}, \alpha) = \exp(-i\alpha J_x^{(d)})
\exp\!\bigl(-i \frac{\tau_{\mathrm{T}}}{d + 1} (J_z^{(d)})^2\bigr)$ on the spin-$j$
($j = d/2$, dimension $2j + 1 = d + 1$) Hilbert space `EuclideanSpace ℂ (Fin (d + 1))`. -/
noncomputable def kickedTopFloquet (d : ℕ) (τT α : ℝ) :
    EuclideanSpace ℂ (Fin (d + 1)) →ₗ[ℂ] EuclideanSpace ℂ (Fin (d + 1)) :=
  opExp ((-Complex.I * α) • spinGenX d) ∘ₗ
    opExp ((-Complex.I * (τT / ((d : ℝ) + 1))) • (spinGenZ d ^ 2))

/-- Definitional expansion of `kickedTopFloquet`. -/
lemma kickedTopFloquet_def (d : ℕ) (τT α : ℝ) :
    kickedTopFloquet d τT α =
      opExp ((-Complex.I * α) • spinGenX d) ∘ₗ
        opExp ((-Complex.I * (τT / ((d : ℝ) + 1))) • (spinGenZ d ^ 2)) :=
  (rfl)

end KickedTopModels

section RandomMatrixStatistics

/-- Adjacent level-spacing ratio $\tilde{r}(s_1, s_2) = \min(s_1, s_2) / \max(s_1, s_2)$. -/
noncomputable def spacingRatio (s₁ s₂ : ℝ) : ℝ :=
  min s₁ s₂ / max s₁ s₂

/-- Definitional expansion of `spacingRatio`. -/
lemma spacingRatio_def (s₁ s₂ : ℝ) :
    spacingRatio s₁ s₂ = min s₁ s₂ / max s₁ s₂ :=
  (rfl)

/-- Average consecutive level-spacing ratio $r = \langle \tilde{r}_n \rangle$ over $m + 1$
adjacent spacing pairs $(s_{n+1}, s_n)$ from $m + 2$ level spacings. -/
noncomputable def meanSpacingRatio {m : ℕ} (s : Fin (m + 2) → ℝ) : ℝ :=
  (∑ n : Fin (m + 1), spacingRatio (s n.succ) (s n.castSucc)) / ((m : ℝ) + 1)

/-- Definitional expansion of `meanSpacingRatio`. -/
lemma meanSpacingRatio_def {m : ℕ} (s : Fin (m + 2) → ℝ) :
    meanSpacingRatio s =
      (∑ n : Fin (m + 1), spacingRatio (s n.succ) (s n.castSucc)) / ((m : ℝ) + 1) :=
  (rfl)

/-- Spectral staircase function $N_S(s) = \#\{ e \in S \mid e \le s \}$ for a finite unfolded
eigenphase set $S \subset \mathbb{R}$. -/
noncomputable def staircaseCount (S : Finset ℝ) (s : ℝ) : ℕ :=
  (S.filter (· ≤ s)).card

/-- Definitional expansion of `staircaseCount`. -/
lemma staircaseCount_def (S : Finset ℝ) (s : ℝ) :
    staircaseCount S s = (S.filter (· ≤ s)).card :=
  (rfl)

/-- Integrated squared deviation $\int_0^L (a s + b - N_S(s))^2\,ds$ of the spectral staircase
from an affine fit $f(s) = a s + b$. -/
noncomputable def spectralRigidityDeviation (S : Finset ℝ) (a b L : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..L, (a * s + b - (staircaseCount S s : ℝ)) ^ 2

/-- Definitional expansion of `spectralRigidityDeviation`. -/
lemma spectralRigidityDeviation_def (S : Finset ℝ) (a b L : ℝ) :
    spectralRigidityDeviation S a b L =
      ∫ s in (0 : ℝ)..L, (a * s + b - (staircaseCount S s : ℝ)) ^ 2 :=
  (rfl)

/-- Dyson–Mehta spectral rigidity $\Delta_3(L) = \inf_{a, b \in \mathbb{R}} \int_0^L
(a s + b - N_S(s))^2\,ds$. -/
noncomputable def spectralRigidity (S : Finset ℝ) (L : ℝ) : ℝ :=
  sInf { v : ℝ | ∃ a b : ℝ, v = spectralRigidityDeviation S a b L }

/-- Definitional expansion of `spectralRigidity`. -/
lemma spectralRigidity_def (S : Finset ℝ) (L : ℝ) :
    spectralRigidity S L = sInf { v : ℝ | ∃ a b : ℝ, v = spectralRigidityDeviation S a b L } :=
  (rfl)

/-- Ensemble mean spacing ratio for Poisson level statistics: $2 \ln 2 - 1$. -/
noncomputable def poissonRatio : ℝ :=
  2 * Real.log 2 - 1

/-- Definitional expansion of `poissonRatio`. -/
lemma poissonRatio_def : poissonRatio = 2 * Real.log 2 - 1 :=
  (rfl)

/-- Ensemble mean spacing ratio for the Gaussian Orthogonal Ensemble (GOE): $4 - 2\sqrt{3}$. -/
noncomputable def goeRatio : ℝ :=
  4 - 2 * Real.sqrt 3

/-- Definitional expansion of `goeRatio`. -/
lemma goeRatio_def : goeRatio = 4 - 2 * Real.sqrt 3 :=
  (rfl)

/-- Ensemble mean spacing ratio for the Gaussian Unitary Ensemble (GUE):
$2\sqrt{3}/\pi - 1/2$. -/
noncomputable def gueRatio : ℝ :=
  2 * Real.sqrt 3 / Real.pi - 1 / 2

/-- Definitional expansion of `gueRatio`. -/
lemma gueRatio_def : gueRatio = 2 * Real.sqrt 3 / Real.pi - 1 / 2 :=
  (rfl)

end RandomMatrixStatistics

end Papers.arxiv_2604_14798
