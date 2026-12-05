module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sahil Kumar Singh, Abhishek Dhar, Sanjay
   Moudgalya, "Absence of hidden analytic conserved quantities in harmonically confined rods",
   arXiv:2607.18872 (v2), https://arxiv.org/abs/2607.18872v2. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Algebra.Equiv
public import Mathlib.Algebra.Algebra.Subalgebra.Basic
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.MvPolynomial.Equiv
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Algebra.MvPolynomial.Rename
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.RingTheory.MvPowerSeries.Basic

/-!
# Shared Definitions for Harmonically Confined Hard Rods (`arXiv:2607.18872v2`)

Core phase-space polynomial algebras, complex coordinates `(z_i, \bar{z}_i)`, free-motion
time-derivative operator, collision substitution and momentum-swap operators, permutation and
`U(1)` group actions, candidate invariant subalgebras, and polar-coordinate integrals from
Sections 2–6 of Singh, Dhar, and Moudgalya (`arXiv:2607.18872v2`).
-/

namespace Papers.arxiv_2607_18872

open scoped BigOperators

public section

/-- Index type for the `2N` phase-space variables `(x_1, ..., x_N, p_1, ..., p_N)`, where
`Sum.inl i` indexes position `x_i` and `Sum.inr i` indexes momentum `p_i`. -/
abbrev PhaseVar (N : ℕ) : Type := Fin N ⊕ Fin N

/-- The complex polynomial algebra `ℂ[{x_i}, {p_i}]` on the `2N`-dimensional phase space. -/
abbrev PhasePoly (N : ℕ) : Type := MvPolynomial (PhaseVar N) ℂ

/-- The complex polynomial algebra `ℂ[{z_i}, {\bar{z}_i}]` in holomorphic/antiholomorphic
phase-space coordinates. -/
abbrev ComplexPhasePoly (N : ℕ) : Type := MvPolynomial (PhaseVar N) ℂ

/-- Position coordinate polynomial `x_i` (`main2_copy_.tex:360`). -/
noncomputable def xVar {N : ℕ} (i : Fin N) : PhasePoly N :=
  MvPolynomial.X (Sum.inl i)

/-- Momentum coordinate polynomial `p_i` (`main2_copy_.tex:360`). -/
noncomputable def pVar {N : ℕ} (i : Fin N) : PhasePoly N :=
  MvPolynomial.X (Sum.inr i)

/-- Complex coordinate `z_i = x_i + i p_i` (`main2_copy_.tex:429-430`). -/
noncomputable def zVar {N : ℕ} (i : Fin N) : PhasePoly N :=
  xVar i + Complex.I • pVar i

/-- Conjugate complex coordinate `\bar{z}_i = x_i - i p_i`
(`main2_copy_.tex:429-430`). -/
noncomputable def zBarVar {N : ℕ} (i : Fin N) : PhasePoly N :=
  xVar i - Complex.I • pVar i

/-- Formal variable `z_i` in `ComplexPhasePoly N`. -/
noncomputable def zCoord {N : ℕ} (i : Fin N) : ComplexPhasePoly N :=
  MvPolynomial.X (Sum.inl i)

/-- Formal variable `\bar{z}_i` in `ComplexPhasePoly N`. -/
noncomputable def zBarCoord {N : ℕ} (i : Fin N) : ComplexPhasePoly N :=
  MvPolynomial.X (Sum.inr i)

/-- `ℂ`-algebra isomorphism `ℂ[{x_i}, {p_i}] ≃ₐ[ℂ] ℂ[{z_i}, {\bar{z}_i}]` implementing
`(z_i, \bar{z}_i) = (x_i + i p_i, x_i - i p_i)` and
`(x_i, p_i) = ((z_i + \bar{z}_i)/2, -i(z_i - \bar{z}_i)/2)` (`main2_copy_.tex:430`). -/
noncomputable def toComplexAlgEquiv (N : ℕ) : PhasePoly N ≃ₐ[ℂ] ComplexPhasePoly N :=
  AlgEquiv.ofAlgHom
    (MvPolynomial.aeval fun v => match v with
      | Sum.inl i => ((1 / 2 : ℂ)) • (zCoord i + zBarCoord i)
      | Sum.inr i => ((-Complex.I / 2 : ℂ)) • (zCoord i - zBarCoord i))
    (MvPolynomial.aeval fun v => match v with
      | Sum.inl i => zVar i
      | Sum.inr i => zBarVar i)
    (by
      apply MvPolynomial.algHom_ext
      intro v
      cases v with
      | inl i =>
        simp only [AlgHom.comp_apply, AlgHom.id_apply, MvPolynomial.aeval_X, zVar, xVar, pVar,
          zCoord, zBarCoord, map_add, map_smul, smul_smul]
        have hI : Complex.I * (-Complex.I / 2 : ℂ) = 1 / 2 := by
          linear_combination (-1 / 2 : ℂ) * Complex.I_sq
        rw [hI]
        module
      | inr i =>
        simp only [AlgHom.comp_apply, AlgHom.id_apply, MvPolynomial.aeval_X, zBarVar, xVar, pVar,
          zCoord, zBarCoord, map_sub, map_smul, smul_smul]
        have hI : Complex.I * (-Complex.I / 2 : ℂ) = 1 / 2 := by
          linear_combination (-1 / 2 : ℂ) * Complex.I_sq
        rw [hI]
        module)
    (by
      apply MvPolynomial.algHom_ext
      intro v
      cases v with
      | inl i =>
        simp only [AlgHom.comp_apply, AlgHom.id_apply, MvPolynomial.aeval_X, xVar, zVar, zBarVar,
          zCoord, zBarCoord, map_add, map_smul]
        module
      | inr i =>
        simp only [AlgHom.comp_apply, AlgHom.id_apply, MvPolynomial.aeval_X, pVar, zVar, zBarVar,
          zCoord, zBarCoord, map_sub, map_smul, smul_add, smul_sub, smul_smul]
        have hI : (-Complex.I / 2 : ℂ) * Complex.I = 1 / 2 := by
          apply Complex.ext <;> simp
          norm_num
        rw [hI]
        module)

/-- Free harmonic trap Hamiltonian `H_{\mathrm{free}} = \frac{1}{2}\sum_{i=1}^N (p_i^2 + x_i^2)`
for `m = \omega = 1` (`main2_copy_.tex:369-370`). -/
noncomputable def freeHamiltonian (N : ℕ) : PhasePoly N :=
  (1 / 2 : ℂ) • ∑ i : Fin N, (pVar i ^ 2 + xVar i ^ 2)

/-- Total energy `E = \sum_{i=1}^N (x_i^2 + p_i^2)`
(`main2_copy_.tex:420-421`). -/
noncomputable def totalEnergy (N : ℕ) : PhasePoly N :=
  ∑ i : Fin N, (xVar i ^ 2 + pVar i ^ 2)

/-- Center-of-mass energy `E_{\mathrm{cm}} = (\sum_{i=1}^N x_i)^2 + (\sum_{i=1}^N p_i)^2`
(`main2_copy_.tex:420-421`). -/
noncomputable def comEnergy (N : ℕ) : PhasePoly N :=
  (∑ i : Fin N, xVar i) ^ 2 + (∑ i : Fin N, pVar i) ^ 2

/-- Free-motion Poisson bracket / time derivative
`\dot{Q} = \sum_{i=1}^N (p_i \partial_{x_i} Q - x_i \partial_{p_i} Q)`
(`main2_copy_.tex:392`). -/
noncomputable def freeTimeDeriv {N : ℕ} (Q : PhasePoly N) : PhasePoly N :=
  ∑ i : Fin N,
    (pVar i * MvPolynomial.pderiv (Sum.inl i) Q - xVar i * MvPolynomial.pderiv (Sum.inr i) Q)

/-- Conservation during free harmonic motion: `\dot{Q} = 0`
(`main2_copy_.tex:392`). -/
def IsFreeConserved {N : ℕ} (Q : PhasePoly N) : Prop :=
  freeTimeDeriv Q = 0

/-- Infinitesimal `U(1)` generator `\mathcal{L} = \sum_{i=1}^N (z_i \partial_{z_i} -
\bar{z}_i \partial_{\bar{z}_i})` in complex coordinates
(`main2_copy_.tex:563-565`). -/
noncomputable def complexRotGen {N : ℕ} (P : ComplexPhasePoly N) : ComplexPhasePoly N :=
  ∑ i : Fin N,
    (zCoord i * MvPolynomial.pderiv (Sum.inl i) P -
      zBarCoord i * MvPolynomial.pderiv (Sum.inr i) P)

/-- `U(1)` rotation action on phase-space polynomials
`(x_i, p_i) \mapsto (x_i \cos\theta + p_i \sin\theta, -x_i \sin\theta + p_i \cos\theta)`
(`main2_copy_.tex:532`, `556`, `915`). -/
noncomputable def u1Action {N : ℕ} (θ : ℝ) : PhasePoly N →ₐ[ℂ] PhasePoly N :=
  MvPolynomial.aeval fun v => match v with
    | Sum.inl i =>
      (Real.cos θ : ℂ) • xVar i + (Real.sin θ : ℂ) • pVar i
    | Sum.inr i =>
      (-(Real.sin θ : ℂ)) • xVar i + (Real.cos θ : ℂ) • pVar i

/-- Invariance of `Q \in \mathbb{C}[\{x_i\}, \{p_i\}]` under the phase-space `U(1)` rotation
group (`main2_copy_.tex:532`). -/
def IsU1Invariant {N : ℕ} (Q : PhasePoly N) : Prop :=
  ∀ θ : ℝ, u1Action θ Q = Q

/-- Contact distance `b_n = (a_n + a_{n+1}) / 2` between adjacent rods `n` and `n + 1`
(`main2_copy_.tex:377`). -/
noncomputable def contactDist {N : ℕ} (a : Fin N → ℝ) (n : ℕ) (hn : n + 1 < N) : ℝ :=
  (a ⟨n, by omega⟩ + a ⟨n + 1, hn⟩) / 2

/-- Collision-surface substitution operator `\mathcal{X}_n^{(b)}` setting `x_{n+1} \mapsto x_n + b`
while leaving all other variables unchanged (`main2_copy_.tex:400`). -/
noncomputable def collisionSubst {N : ℕ} (n : ℕ) (hn : n + 1 < N) (b : ℝ) :
    PhasePoly N →ₐ[ℂ] PhasePoly N :=
  MvPolynomial.aeval fun v =>
    if v = Sum.inl ⟨n + 1, hn⟩ then xVar ⟨n, by omega⟩ + MvPolynomial.C (b : ℂ)
    else MvPolynomial.X v

/-- Adjacent momentum swap operator `\mathcal{P}_n` exchanging `p_n \leftrightarrow p_{n+1}`
while leaving all positions and remaining momenta unchanged
(`main2_copy_.tex:401`). -/
noncomputable def adjMomSwap {N : ℕ} (n : ℕ) (hn : n + 1 < N) :
    PhasePoly N →ₐ[ℂ] PhasePoly N :=
  MvPolynomial.rename (Sum.map id (Equiv.swap ⟨n, by omega⟩ ⟨n + 1, hn⟩))

/-- Elastic collision conservation for adjacent pair `(n, n + 1)`:
`\mathcal{X}_n^{(b_n)}[Q] = \mathcal{P}_n \mathcal{X}_n^{(b_n)}[Q]`
(`main2_copy_.tex:393`, `409`). -/
def IsPairCollisionConserved {N : ℕ} (a : Fin N → ℝ) (n : ℕ) (hn : n + 1 < N)
    (Q : PhasePoly N) : Prop :=
  collisionSubst n hn (contactDist a n hn) Q =
    adjMomSwap n hn (collisionSubst n hn (contactDist a n hn) Q)

/-- Full elastic collision conservation across all adjacent pairs `(n, n + 1)`
(`main2_copy_.tex:393`). -/
def IsCollisionConserved {N : ℕ} (a : Fin N → ℝ) (Q : PhasePoly N) : Prop :=
  ∀ (n : ℕ) (hn : n + 1 < N), IsPairCollisionConserved a n hn Q

/-- Action of `S_N^{(x)}` permuting positions `x_i \mapsto x_{\sigma(i)}`
(`main2_copy_.tex:1150`). -/
noncomputable def posPermAction {N : ℕ} (σ : Equiv.Perm (Fin N)) :
    PhasePoly N →ₐ[ℂ] PhasePoly N :=
  MvPolynomial.rename (Sum.map σ id)

/-- Action of `S_N^{(p)}` permuting momenta `p_i \mapsto p_{\sigma(i)}`
(`main2_copy_.tex:892`, `1150`). -/
noncomputable def momPermAction {N : ℕ} (σ : Equiv.Perm (Fin N)) :
    PhasePoly N →ₐ[ℂ] PhasePoly N :=
  MvPolynomial.rename (Sum.map id σ)

/-- Action of `S_N^{(x,p)}` jointly permuting `(x_i, p_i) \mapsto (x_{\sigma(i)}, p_{\sigma(i)})`
(`main2_copy_.tex:630`, `1150`). -/
noncomputable def jointPermAction {N : ℕ} (σ : Equiv.Perm (Fin N)) :
    PhasePoly N →ₐ[ℂ] PhasePoly N :=
  MvPolynomial.rename (Sum.map σ σ)

/-- Invariance under `S_N^{(x)}` (`main2_copy_.tex:905`, `1150`). -/
def IsPosPermInvariant {N : ℕ} (Q : PhasePoly N) : Prop :=
  ∀ σ : Equiv.Perm (Fin N), posPermAction σ Q = Q

/-- Invariance under `S_N^{(p)}` (SMED conservation, `main2_copy_.tex:889-890`). -/
def IsMomPermInvariant {N : ℕ} (Q : PhasePoly N) : Prop :=
  ∀ σ : Equiv.Perm (Fin N), momPermAction σ Q = Q

/-- Invariance under `S_N^{(x,p)}` (`main2_copy_.tex:630`, `735`). -/
def IsJointPermInvariant {N : ℕ} (Q : PhasePoly N) : Prop :=
  ∀ σ : Equiv.Perm (Fin N), jointPermAction σ Q = Q

/-- Quadratic free-motion invariant `C_{ij}^+ = x_i x_j + p_i p_j`
(`main2_copy_.tex:512`). -/
noncomputable def quadPlus {N : ℕ} (i j : Fin N) : PhasePoly N :=
  xVar i * xVar j + pVar i * pVar j

/-- Quadratic free-motion invariant `C_{ij}^- = x_i p_j - p_i x_j`
(`main2_copy_.tex:512`). -/
noncomputable def quadMinus {N : ℕ} (i j : Fin N) : PhasePoly N :=
  xVar i * pVar j - pVar i * xVar j

/-- Subalgebra `\mathbb{C}[\{C_{ij}^+, C_{ij}^-\}]` generated by the quadratic free-motion
invariants (`main2_copy_.tex:516`, `532`). -/
noncomputable def freeConservedSubalgebra (N : ℕ) : Subalgebra ℂ (PhasePoly N) :=
  Algebra.adjoin ℂ
    (Set.range (fun p : Fin N × Fin N => quadPlus p.1 p.2) ∪
      Set.range (fun p : Fin N × Fin N => quadMinus p.1 p.2))

/-- Subalgebra `\mathbb{C}[\{z_i \bar{z}_j\}]` generated by balanced quadratic monomials in
complex coordinates (`main2_copy_.tex:534`). -/
noncomputable def balancedComplexSubalgebra (N : ℕ) : Subalgebra ℂ (ComplexPhasePoly N) :=
  Algebra.adjoin ℂ
    (Set.range (fun p : Fin N × Fin N => zCoord p.1 * zBarCoord p.2))

/-- Symmetric power sum `Z_{m,n} = \sum_{j=1}^N z_j^m \bar{z}_j^n` in complex coordinates
(`main2_copy_.tex:728`, `759`). -/
noncomputable def complexPowerSum {N : ℕ} (m n : ℕ) : ComplexPhasePoly N :=
  ∑ j : Fin N, zCoord j ^ m * zBarCoord j ^ n

/-- Symmetric power sum `Z_{m,n} = \sum_{j=1}^N z_j^m \bar{z}_j^n` in `PhasePoly N`
(`main2_copy_.tex:728`). -/
noncomputable def phasePowerSum {N : ℕ} (m n : ℕ) : PhasePoly N :=
  ∑ j : Fin N, zVar j ^ m * zBarVar j ^ n

/-- Point-particle conserved subalgebra
`\mathbb{C}[\{\prod_{\alpha=1}^R Z_{m_\alpha, n_\alpha} : \sum m_\alpha = \sum n_\alpha\}]`
(`main2_copy_.tex:728`). -/
noncomputable def pointParticleSubalgebra (N : ℕ) : Subalgebra ℂ (PhasePoly N) :=
  Algebra.adjoin ℂ
    { Q : PhasePoly N | ∃ L : List (ℕ × ℕ),
      (L.map Prod.fst).sum = (L.map Prod.snd).sum ∧
        Q = (L.map (fun p => phasePowerSum p.1 p.2)).prod }

/-- Subalgebra `\mathbb{C}[E, E_{\mathrm{cm}}]` generated by total energy and center-of-mass
energy (`main2_copy_.tex:460`, `907`, `1127`). -/
noncomputable def energySubalgebra (N : ℕ) : Subalgebra ℂ (PhasePoly N) :=
  Algebra.adjoin ℂ ({totalEnergy N, comEnergy N} : Set (PhasePoly N))

/-- Polar radial conserved quantity `I_k = \sum_{j=1}^N r_j^{2k}` (`main2_copy_.tex:812`). -/
noncomputable def polarI {N : ℕ} (k : ℕ) (r : Fin N → ℝ) : ℝ :=
  ∑ j : Fin N, r j ^ (2 * k)

/-- Polar angular conserved quantity `J_k = \sum_{i,j=1}^N r_i^{2k+1} r_j \sin(\theta_i - \theta_j)`
(`main2_copy_.tex:820`). -/
noncomputable def polarJ {N : ℕ} (k : ℕ) (r θ : Fin N → ℝ) : ℝ :=
  ∑ i : Fin N, ∑ j : Fin N, r i ^ (2 * k + 1) * r j * Real.sin (θ i - θ j)

/-- Polar Jacobian matrix `\mathcal{J}` of `(I_1, ..., I_N, J_1, ..., J_{N-1})` with respect to
`(r_1, ..., r_N, \theta_1, ..., \theta_N)`
(`main2_copy_.tex:824-849`). -/
noncomputable def polarJacobian {N : ℕ} (r θ : Fin N → ℝ) :
    Matrix (Fin N ⊕ Fin (N - 1)) (Fin N ⊕ Fin N) ℝ :=
  Matrix.fromBlocks
    (Matrix.of fun k j : Fin N =>
      (2 * ((k.val + 1 : ℕ) : ℝ)) * r j ^ (2 * k.val + 1))
    0
    (Matrix.of fun (k : Fin (N - 1)) (j : Fin N) =>
      ((2 * (k.val + 1) + 1 : ℕ) : ℝ) * r j ^ (2 * (k.val + 1)) *
        (∑ l : Fin N, r l * Real.sin (θ j - θ l)) +
      (∑ i : Fin N, r i ^ (2 * (k.val + 1) + 1) * Real.sin (θ i - θ j)))
    (Matrix.of fun (k : Fin (N - 1)) (j : Fin N) =>
      r j * ((∑ l : Fin N, r l * Real.cos (θ l - θ j)) * r j ^ (2 * (k.val + 1)) -
        (∑ l : Fin N, r l ^ (2 * (k.val + 1) + 1) * Real.cos (θ l - θ j))))

@[simp]
theorem toComplexAlgEquiv_xVar {N : ℕ} (i : Fin N) :
    toComplexAlgEquiv N (xVar i) = ((1 / 2 : ℂ)) • (zCoord i + zBarCoord i) := by
  simp [toComplexAlgEquiv, xVar]

@[simp]
theorem toComplexAlgEquiv_pVar {N : ℕ} (i : Fin N) :
    toComplexAlgEquiv N (pVar i) = ((-Complex.I / 2 : ℂ)) • (zCoord i - zBarCoord i) := by
  simp [toComplexAlgEquiv, pVar]

@[simp]
theorem toComplexAlgEquiv_zVar {N : ℕ} (i : Fin N) :
    toComplexAlgEquiv N (zVar i) = zCoord i := by
  change (MvPolynomial.aeval _) (zVar i) = zCoord i
  simp only [zVar, xVar, pVar, zCoord, zBarCoord, map_add, map_smul, MvPolynomial.aeval_X,
    smul_smul]
  have hI : Complex.I * (-Complex.I / 2 : ℂ) = 1 / 2 := by
    linear_combination (-1 / 2 : ℂ) * Complex.I_sq
  rw [hI]
  module

@[simp]
theorem toComplexAlgEquiv_zBarVar {N : ℕ} (i : Fin N) :
    toComplexAlgEquiv N (zBarVar i) = zBarCoord i := by
  change (MvPolynomial.aeval _) (zBarVar i) = zBarCoord i
  simp only [zBarVar, xVar, pVar, zCoord, zBarCoord, map_sub, map_smul, MvPolynomial.aeval_X,
    smul_smul]
  have hI : Complex.I * (-Complex.I / 2 : ℂ) = 1 / 2 := by
    linear_combination (-1 / 2 : ℂ) * Complex.I_sq
  rw [hI]
  module

@[simp]
theorem toComplexAlgEquiv_symm_zCoord {N : ℕ} (i : Fin N) :
    (toComplexAlgEquiv N).symm (zCoord i) = zVar i := by
  simp [toComplexAlgEquiv, zCoord]

@[simp]
theorem toComplexAlgEquiv_symm_zBarCoord {N : ℕ} (i : Fin N) :
    (toComplexAlgEquiv N).symm (zBarCoord i) = zBarVar i := by
  simp [toComplexAlgEquiv, zBarCoord]

@[simp]
theorem posPermAction_xVar {N : ℕ} (σ : Equiv.Perm (Fin N)) (i : Fin N) :
    posPermAction σ (xVar i) = xVar (σ i) := by
  simp [posPermAction, xVar]

@[simp]
theorem posPermAction_pVar {N : ℕ} (σ : Equiv.Perm (Fin N)) (i : Fin N) :
    posPermAction σ (pVar i) = pVar i := by
  simp [posPermAction, pVar]

@[simp]
theorem momPermAction_xVar {N : ℕ} (σ : Equiv.Perm (Fin N)) (i : Fin N) :
    momPermAction σ (xVar i) = xVar i := by
  simp [momPermAction, xVar]

@[simp]
theorem momPermAction_pVar {N : ℕ} (σ : Equiv.Perm (Fin N)) (i : Fin N) :
    momPermAction σ (pVar i) = pVar (σ i) := by
  simp [momPermAction, pVar]

@[simp]
theorem jointPermAction_xVar {N : ℕ} (σ : Equiv.Perm (Fin N)) (i : Fin N) :
    jointPermAction σ (xVar i) = xVar (σ i) := by
  simp [jointPermAction, xVar]

@[simp]
theorem jointPermAction_pVar {N : ℕ} (σ : Equiv.Perm (Fin N)) (i : Fin N) :
    jointPermAction σ (pVar i) = pVar (σ i) := by
  simp [jointPermAction, pVar]

@[simp]
theorem adjMomSwap_xVar {N : ℕ} (n : ℕ) (hn : n + 1 < N) (i : Fin N) :
    adjMomSwap n hn (xVar i) = xVar i := by
  simp [adjMomSwap, xVar]

@[simp]
theorem adjMomSwap_pVar {N : ℕ} (n : ℕ) (hn : n + 1 < N) (i : Fin N) :
    adjMomSwap n hn (pVar i) =
      pVar (Equiv.swap ⟨n, by omega⟩ ⟨n + 1, hn⟩ i) := by
  simp [adjMomSwap, pVar]

theorem xVar_def {N : ℕ} (i : Fin N) :
    xVar i = MvPolynomial.X (Sum.inl i) := by rfl

theorem pVar_def {N : ℕ} (i : Fin N) :
    pVar i = MvPolynomial.X (Sum.inr i) := by rfl

theorem zVar_def {N : ℕ} (i : Fin N) :
    zVar i = xVar i + Complex.I • pVar i := by rfl

theorem zBarVar_def {N : ℕ} (i : Fin N) :
    zBarVar i = xVar i - Complex.I • pVar i := by rfl

theorem zCoord_def {N : ℕ} (i : Fin N) :
    zCoord i = MvPolynomial.X (Sum.inl i) := by rfl

theorem zBarCoord_def {N : ℕ} (i : Fin N) :
    zBarCoord i = MvPolynomial.X (Sum.inr i) := by rfl

theorem freeHamiltonian_def (N : ℕ) :
    freeHamiltonian N = (1 / 2 : ℂ) • ∑ i : Fin N, (pVar i ^ 2 + xVar i ^ 2) := by rfl

theorem totalEnergy_def (N : ℕ) :
    totalEnergy N = ∑ i : Fin N, (xVar i ^ 2 + pVar i ^ 2) := by rfl

theorem comEnergy_def (N : ℕ) :
    comEnergy N = (∑ i : Fin N, xVar i) ^ 2 + (∑ i : Fin N, pVar i) ^ 2 := by rfl

theorem freeTimeDeriv_def {N : ℕ} (Q : PhasePoly N) :
    freeTimeDeriv Q =
      ∑ i : Fin N,
        (pVar i * MvPolynomial.pderiv (Sum.inl i) Q -
          xVar i * MvPolynomial.pderiv (Sum.inr i) Q) := by rfl

@[simp]
theorem isFreeConserved_iff {N : ℕ} (Q : PhasePoly N) :
    IsFreeConserved Q ↔ freeTimeDeriv Q = 0 := by rfl

theorem complexRotGen_def {N : ℕ} (P : ComplexPhasePoly N) :
    complexRotGen P =
      ∑ i : Fin N,
        (zCoord i * MvPolynomial.pderiv (Sum.inl i) P -
          zBarCoord i * MvPolynomial.pderiv (Sum.inr i) P) := by rfl

@[simp]
theorem u1Action_xVar {N : ℕ} (θ : ℝ) (i : Fin N) :
    u1Action θ (xVar i) =
      (Real.cos θ : ℂ) • xVar i + (Real.sin θ : ℂ) • pVar i := by
  simp [u1Action, xVar]

@[simp]
theorem u1Action_pVar {N : ℕ} (θ : ℝ) (i : Fin N) :
    u1Action θ (pVar i) =
      (-(Real.sin θ : ℂ)) • xVar i + (Real.cos θ : ℂ) • pVar i := by
  simp [u1Action, pVar]

theorem u1Action_def {N : ℕ} (θ : ℝ) :
    u1Action (N := N) θ =
      MvPolynomial.aeval fun v => match v with
        | Sum.inl i => (Real.cos θ : ℂ) • xVar i + (Real.sin θ : ℂ) • pVar i
        | Sum.inr i => (-(Real.sin θ : ℂ)) • xVar i + (Real.cos θ : ℂ) • pVar i := by rfl

@[simp]
theorem isU1Invariant_iff {N : ℕ} (Q : PhasePoly N) :
    IsU1Invariant Q ↔ ∀ θ : ℝ, u1Action θ Q = Q := by rfl

theorem contactDist_def {N : ℕ} (a : Fin N → ℝ) (n : ℕ) (hn : n + 1 < N) :
    contactDist a n hn = (a ⟨n, by omega⟩ + a ⟨n + 1, hn⟩) / 2 := by rfl

theorem collisionSubst_def {N : ℕ} (n : ℕ) (hn : n + 1 < N) (b : ℝ) :
    collisionSubst (N := N) n hn b =
      MvPolynomial.aeval fun v =>
        if v = Sum.inl ⟨n + 1, hn⟩ then xVar ⟨n, by omega⟩ + MvPolynomial.C (b : ℂ)
        else MvPolynomial.X v := by rfl

@[simp]
theorem collisionSubst_xVar {N : ℕ} (n : ℕ) (hn : n + 1 < N) (b : ℝ) (i : Fin N) :
    collisionSubst n hn b (xVar i) =
      if i = ⟨n + 1, hn⟩ then xVar ⟨n, by omega⟩ + MvPolynomial.C (b : ℂ) else xVar i := by
  simp [collisionSubst, xVar]

@[simp]
theorem collisionSubst_pVar {N : ℕ} (n : ℕ) (hn : n + 1 < N) (b : ℝ) (i : Fin N) :
    collisionSubst n hn b (pVar i) = pVar i := by
  simp [collisionSubst, pVar]

theorem adjMomSwap_def {N : ℕ} (n : ℕ) (hn : n + 1 < N) :
    adjMomSwap (N := N) n hn =
      MvPolynomial.rename (Sum.map id (Equiv.swap ⟨n, by omega⟩ ⟨n + 1, hn⟩)) := by rfl

@[simp]
theorem isPairCollisionConserved_iff {N : ℕ} (a : Fin N → ℝ) (n : ℕ) (hn : n + 1 < N)
    (Q : PhasePoly N) :
    IsPairCollisionConserved a n hn Q ↔
      collisionSubst n hn (contactDist a n hn) Q =
        adjMomSwap n hn (collisionSubst n hn (contactDist a n hn) Q) := by rfl

@[simp]
theorem isCollisionConserved_iff {N : ℕ} (a : Fin N → ℝ) (Q : PhasePoly N) :
    IsCollisionConserved a Q ↔
      ∀ (n : ℕ) (hn : n + 1 < N), IsPairCollisionConserved a n hn Q := by rfl

theorem posPermAction_def {N : ℕ} (σ : Equiv.Perm (Fin N)) :
    posPermAction σ = MvPolynomial.rename (Sum.map σ id) := by rfl

theorem momPermAction_def {N : ℕ} (σ : Equiv.Perm (Fin N)) :
    momPermAction σ = MvPolynomial.rename (Sum.map id σ) := by rfl

theorem jointPermAction_def {N : ℕ} (σ : Equiv.Perm (Fin N)) :
    jointPermAction σ = MvPolynomial.rename (Sum.map σ σ) := by rfl

@[simp]
theorem isPosPermInvariant_iff {N : ℕ} (Q : PhasePoly N) :
    IsPosPermInvariant Q ↔ ∀ σ : Equiv.Perm (Fin N), posPermAction σ Q = Q := by rfl

@[simp]
theorem isMomPermInvariant_iff {N : ℕ} (Q : PhasePoly N) :
    IsMomPermInvariant Q ↔ ∀ σ : Equiv.Perm (Fin N), momPermAction σ Q = Q := by rfl

@[simp]
theorem isJointPermInvariant_iff {N : ℕ} (Q : PhasePoly N) :
    IsJointPermInvariant Q ↔ ∀ σ : Equiv.Perm (Fin N), jointPermAction σ Q = Q := by rfl

theorem quadPlus_def {N : ℕ} (i j : Fin N) :
    quadPlus i j = xVar i * xVar j + pVar i * pVar j := by rfl

theorem quadMinus_def {N : ℕ} (i j : Fin N) :
    quadMinus i j = xVar i * pVar j - pVar i * xVar j := by rfl

theorem freeConservedSubalgebra_def (N : ℕ) :
    freeConservedSubalgebra N =
      Algebra.adjoin ℂ
        (Set.range (fun p : Fin N × Fin N => quadPlus p.1 p.2) ∪
          Set.range (fun p : Fin N × Fin N => quadMinus p.1 p.2)) := by rfl

theorem balancedComplexSubalgebra_def (N : ℕ) :
    balancedComplexSubalgebra N =
      Algebra.adjoin ℂ
        (Set.range (fun p : Fin N × Fin N => zCoord p.1 * zBarCoord p.2)) := by rfl

theorem complexPowerSum_def {N : ℕ} (m n : ℕ) :
    complexPowerSum (N := N) m n = ∑ j : Fin N, zCoord j ^ m * zBarCoord j ^ n := by rfl

theorem phasePowerSum_def {N : ℕ} (m n : ℕ) :
    phasePowerSum (N := N) m n = ∑ j : Fin N, zVar j ^ m * zBarVar j ^ n := by rfl

theorem pointParticleSubalgebra_def (N : ℕ) :
    pointParticleSubalgebra N =
      Algebra.adjoin ℂ
        { Q : PhasePoly N | ∃ L : List (ℕ × ℕ),
          (L.map Prod.fst).sum = (L.map Prod.snd).sum ∧
            Q = (L.map (fun p => phasePowerSum p.1 p.2)).prod } := by rfl

theorem energySubalgebra_def (N : ℕ) :
    energySubalgebra N =
      Algebra.adjoin ℂ ({totalEnergy N, comEnergy N} : Set (PhasePoly N)) := by rfl

theorem polarI_def {N : ℕ} (k : ℕ) (r : Fin N → ℝ) :
    polarI k r = ∑ j : Fin N, r j ^ (2 * k) := by rfl

theorem polarJ_def {N : ℕ} (k : ℕ) (r θ : Fin N → ℝ) :
    polarJ k r θ =
      ∑ i : Fin N, ∑ j : Fin N, r i ^ (2 * k + 1) * r j * Real.sin (θ i - θ j) := by rfl

theorem polarJacobian_def {N : ℕ} (r θ : Fin N → ℝ) :
    polarJacobian r θ =
      Matrix.fromBlocks
        (Matrix.of fun k j : Fin N =>
          (2 * ((k.val + 1 : ℕ) : ℝ)) * r j ^ (2 * k.val + 1))
        0
        (Matrix.of fun (k : Fin (N - 1)) (j : Fin N) =>
          ((2 * (k.val + 1) + 1 : ℕ) : ℝ) * r j ^ (2 * (k.val + 1)) *
            (∑ l : Fin N, r l * Real.sin (θ j - θ l)) +
          (∑ i : Fin N, r i ^ (2 * (k.val + 1) + 1) * Real.sin (θ i - θ j)))
        (Matrix.of fun (k : Fin (N - 1)) (j : Fin N) =>
          r j * ((∑ l : Fin N, r l * Real.cos (θ l - θ j)) * r j ^ (2 * (k.val + 1)) -
            (∑ l : Fin N, r l ^ (2 * (k.val + 1) + 1) * Real.cos (θ l - θ j)))) := by rfl

@[simp]
theorem polarJacobian_inl_inl {N : ℕ} (r θ : Fin N → ℝ) (k j : Fin N) :
    polarJacobian r θ (Sum.inl k) (Sum.inl j) =
      (2 * ((k.val + 1 : ℕ) : ℝ)) * r j ^ (2 * k.val + 1) := by rfl

@[simp]
theorem polarJacobian_inl_inr {N : ℕ} (r θ : Fin N → ℝ) (k j : Fin N) :
    polarJacobian r θ (Sum.inl k) (Sum.inr j) = 0 := by rfl

@[simp]
theorem polarJacobian_inr_inl {N : ℕ} (r θ : Fin N → ℝ) (k : Fin (N - 1)) (j : Fin N) :
    polarJacobian r θ (Sum.inr k) (Sum.inl j) =
      ((2 * (k.val + 1) + 1 : ℕ) : ℝ) * r j ^ (2 * (k.val + 1)) *
        (∑ l : Fin N, r l * Real.sin (θ j - θ l)) +
      (∑ i : Fin N, r i ^ (2 * (k.val + 1) + 1) * Real.sin (θ i - θ j)) := by rfl

@[simp]
theorem polarJacobian_inr_inr {N : ℕ} (r θ : Fin N → ℝ) (k : Fin (N - 1)) (j : Fin N) :
    polarJacobian r θ (Sum.inr k) (Sum.inr j) =
      r j * ((∑ l : Fin N, r l * Real.cos (θ l - θ j)) * r j ^ (2 * (k.val + 1)) -
        (∑ l : Fin N, r l ^ (2 * (k.val + 1) + 1) * Real.cos (θ l - θ j))) := by rfl

end

end Papers.arxiv_2607_18872
