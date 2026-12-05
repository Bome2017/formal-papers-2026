module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrew Lesniewski, "Consistent histories
   and the ultrametric on infinite tensor products", arXiv:2609.37375 (v1),
   https://arxiv.org/abs/2609.37375. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_37375.Basic
public import Papers.arxiv_2609_37375.CoherentRecords
public import Papers.arxiv_2609_37375.IteratedRegister

/-!
# Repeated Registration, Class Operators, and Controlled Unitary Branching

This module formalizes Definition 2.4, Lemma 2.5,
Example 2.6, and Remark 2.7 of Andrew Lesniewski,
*"Consistent histories and the ultrametric on infinite tensor products of Hilbert spaces"*
(`arXiv:2609.37375v1`), under standard Lean axioms.

## Main declarations

* `stepBranchOp`, `stepBranchAdj`, `sum_stepBranchAdj_comp_stepBranchOp`, `classOp`,
  `iteratedBranchStructure`, `classOp_apply_emptyUnit`, `inner_classOp_emptyUnit`,
  `sum_pathWeight_eq_one`: Kraus step branch operators, their adjoints, the operator completeness
  relation $\sum_\omega A^{(m)\dagger}_\omega A^{(m)}_\omega = 1$, class operator chains, and
  classical path probability weights (Definition 2.4 and Lemma 2.5).
* `probeBasisVec`, `probeSuperposition`, `probeProj`, `unitaryRecordFamily`, `controlledBranchOp`,
  `controlledBranchEquiv`, `probeBra`, `probeMatrixElement_controlledBranchOp`: unitary branching
  step realization via $V^{(m)} = P_\uparrow \otimes W_\uparrow + P_\downarrow \otimes
  W_\downarrow$ (Example 2.6).
* `orthogonal_persistent_register_trivial_consistency`, `persistentProbeRecordFamily`,
  `persistentProbe_trivial_consistency`: exact finite-time orthogonality and diagonality of the
  decoherence functional when outcomes are retained in an orthogonal register (Remark 2.7).

## Source correspondence

* Section 2, Definition 2.4, Lemma 2.5,
  Example 2.6 (`\label{ex:minimal}`, Equations `\eqref{branchV}`--`\eqref{eq:probe-element}`),
  and Remark 2.7.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_37375

open scoped Real ComplexInnerProductSpace BigOperators TensorProduct

universe u

/-!
## Definition 2.4 & Lemma 2.5: Repeated Registration, Branch Operators, and Class Operators
-/

section RepeatedRegistration

variable {X : Type*} {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- The step-$m$ branch operator
$A^{(m)}_\omega : \bigotimes_{n < m} \mathcal{H}_{\mathrm{reg}} \to
\bigotimes_{n \le m} \mathcal{H}_{\mathrm{reg}}$ given by
$A^{(m)}_\omega \Psi = a^{(m)}_\omega \Psi \otimes r(\omega)$. -/
noncomputable def stepBranchOp (r : RecordFamily X H) {m : ℕ} (a : X → ℂ) (ω : X) :
    IteratedRegister H m →ₗ[ℂ] IteratedRegister H (m + 1) :=
  a ω • (TensorProduct.mk ℂ (IteratedRegister H m) H).flip (r.vec ω)

theorem stepBranchOp_apply (r : RecordFamily X H) {m : ℕ} (a : X → ℂ) (ω : X)
    (Ψ : IteratedRegister H m) :
    stepBranchOp r a ω Ψ = a ω • (Ψ ⊗ₜ[ℂ] r.vec ω) := by
  rfl

/-- The adjoint step-$m$ branch operator
$A^{(m)\dagger}_\omega : \bigotimes_{n \le m} \mathcal{H}_{\mathrm{reg}} \to
\bigotimes_{n < m} \mathcal{H}_{\mathrm{reg}}$ given on pure tensors by
$A^{(m)\dagger}_\omega (\Psi \otimes \eta) =
\overline{a^{(m)}_\omega} \langle r(\omega), \eta\rangle \Psi$. -/
noncomputable def stepBranchAdj (r : RecordFamily X H) {m : ℕ} (a : X → ℂ) (ω : X) :
    IteratedRegister H (m + 1) →ₗ[ℂ] IteratedRegister H m :=
  starRingEnd ℂ (a ω) •
    ((TensorProduct.rid ℂ (IteratedRegister H m)).toLinearMap.comp
      (TensorProduct.map LinearMap.id (innerₛₗ ℂ (r.vec ω))))

@[simp]
theorem stepBranchAdj_tmul (r : RecordFamily X H) {m : ℕ} (a : X → ℂ) (ω : X)
    (Ψ : IteratedRegister H m) (η : H) :
    stepBranchAdj r a ω (Ψ ⊗ₜ[ℂ] η) = (starRingEnd ℂ (a ω) * ⟪r.vec ω, η⟫) • Ψ := by
  change starRingEnd ℂ (a ω) • (⟪r.vec ω, η⟫ • Ψ) = _
  rw [smul_smul]

/-- Adjoint characterization of `stepBranchAdj`:
$\langle A^{(m)\dagger}_\omega \Phi, \Psi\rangle = \langle \Phi, A^{(m)}_\omega \Psi\rangle$. -/
theorem inner_stepBranchAdj_left (r : RecordFamily X H) {m : ℕ} (a : X → ℂ) (ω : X)
    (Φ : IteratedRegister H (m + 1)) (Ψ : IteratedRegister H m) :
    ⟪stepBranchAdj r a ω Φ, Ψ⟫ = ⟪Φ, stepBranchOp r a ω Ψ⟫ := by
  induction Φ using TensorProduct.inductionOn with
  | tmul u η =>
    rw [stepBranchAdj_tmul, stepBranchOp_apply, inner_smul_left, inner_smul_right]
    change (starRingEnd ℂ (starRingEnd ℂ (a ω) * ⟪r.vec ω, η⟫)) * ⟪u, Ψ⟫ =
      a ω * ⟪u ⊗ₜ[ℂ] η, Ψ ⊗ₜ[ℂ] r.vec ω⟫
    rw [TensorProduct.inner_tmul, map_mul, starRingEnd_self_apply, inner_conj_symm]
    ring
  | add Φ₁ Φ₂ h₁ h₂ =>
    rw [map_add, inner_add_left, inner_add_left, h₁, h₂]

/-- Inner product of two step-$m$ branch operator images:
$\langle A^{(m)}_\omega \Phi, A^{(m)}_{\omega'} \Psi\rangle =
\bar{a}_\omega a_{\omega'} \langle \Phi, \Psi\rangle \langle r(\omega), r(\omega')\rangle$. -/
theorem inner_stepBranchOp (r : RecordFamily X H) {m : ℕ} (a : X → ℂ) (ω ω' : X)
    (Φ Ψ : IteratedRegister H m) :
    ⟪stepBranchOp r a ω Φ, stepBranchOp r a ω' Ψ⟫ =
      (starRingEnd ℂ (a ω) * a ω') * ⟪Φ, Ψ⟫ * ⟪r.vec ω, r.vec ω'⟫ := by
  rw [stepBranchOp_apply, stepBranchOp_apply, inner_smul_left, inner_smul_right]
  change starRingEnd ℂ (a ω) * (a ω' * ⟪Φ ⊗ₜ[ℂ] r.vec ω, Ψ ⊗ₜ[ℂ] r.vec ω'⟫) = _
  rw [TensorProduct.inner_tmul]
  ring

/-- Same-outcome inner product of step-$m$ branch operators:
$\langle A^{(m)}_\omega \Phi, A^{(m)}_\omega \Psi\rangle =
|a_\omega|^2 \langle \Phi, \Psi\rangle$. -/
theorem inner_stepBranchOp_self (r : RecordFamily X H) {m : ℕ} (a : X → ℂ) (ω : X)
    (Φ Ψ : IteratedRegister H m) :
    ⟪stepBranchOp r a ω Φ, stepBranchOp r a ω Ψ⟫ =
      ((‖a ω‖ ^ 2 : ℝ) : ℂ) * ⟪Φ, Ψ⟫ := by
  rw [inner_stepBranchOp, inner_self_eq_norm_sq_to_K, r.norm_vec ω]
  simp [← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq]

/-- Single-outcome composition $A^{(m)\dagger}_\omega A^{(m)}_\omega = |a_\omega|^2 \cdot 1$. -/
theorem stepBranchAdj_comp_stepBranchOp (r : RecordFamily X H) {m : ℕ} (a : X → ℂ) (ω : X) :
    (stepBranchAdj r a ω).comp (stepBranchOp r a ω) =
      ((‖a ω‖ ^ 2 : ℝ) : ℂ) •
        (LinearMap.id : IteratedRegister H m →ₗ[ℂ] IteratedRegister H m) := by
  ext Ψ
  rw [LinearMap.comp_apply, stepBranchOp_apply, LinearMap.smul_apply, LinearMap.id_apply]
  change (stepBranchAdj r a ω) (a ω • (Ψ ⊗ₜ[ℂ] r.vec ω)) = ((‖a ω‖ ^ 2 : ℝ) : ℂ) • Ψ
  rw [map_smul, stepBranchAdj_tmul, inner_self_eq_norm_sq_to_K, r.norm_vec ω, smul_smul]
  congr 1
  simp only [RCLike.ofReal_eq_complex_ofReal, Complex.ofReal_one, one_pow, mul_one]
  rw [mul_comm, ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq]

/-- Per-step Kraus completeness relation (operator identity, Equation `(15)`):
if $\sum_{\omega \in X} |a_\omega|^2 = 1$, then
$\sum_{\omega \in X} A^{(m)\dagger}_\omega A^{(m)}_\omega = 1$. -/
theorem sum_stepBranchAdj_comp_stepBranchOp [Fintype X] (r : RecordFamily X H) {m : ℕ}
    (a : X → ℂ) (ha : ∑ ω : X, ‖a ω‖ ^ 2 = 1) :
    ∑ ω : X, (stepBranchAdj r a ω).comp (stepBranchOp r a ω) =
      (LinearMap.id : IteratedRegister H m →ₗ[ℂ] IteratedRegister H m) := by
  rw [Finset.sum_congr rfl fun ω _ => stepBranchAdj_comp_stepBranchOp r a ω, ← Finset.sum_smul]
  have hsum : (∑ ω : X, ((‖a ω‖ ^ 2 : ℝ) : ℂ)) = 1 := by
    exact_mod_cast ha
  rw [hsum, one_smul]

/-- Per-step Kraus completeness relation in inner-product form:
$\sum_{\omega \in X} \langle A^{(m)}_\omega \Phi, A^{(m)}_\omega \Psi\rangle =
\langle \Phi, \Psi\rangle$. -/
theorem sum_inner_stepBranchOp_eq [Fintype X] (r : RecordFamily X H) {m : ℕ}
    (a : X → ℂ) (ha : ∑ ω : X, ‖a ω‖ ^ 2 = 1) (Φ Ψ : IteratedRegister H m) :
    ∑ ω : X, ⟪stepBranchOp r a ω Φ, stepBranchOp r a ω Ψ⟫ = ⟪Φ, Ψ⟫ := by
  rw [Finset.sum_congr rfl fun ω _ => inner_stepBranchOp_self r a ω Φ Ψ, ← Finset.sum_mul]
  have hsum : (∑ ω : X, ((‖a ω‖ ^ 2 : ℝ) : ℂ)) = 1 := by
    exact_mod_cast ha
  rw [hsum, one_mul]

/-- The class operator $C_{\boldsymbol{\Omega}, N} = A^{(N)}_{\Omega_N} \cdots A^{(1)}_{\Omega_1} :
\mathrm{EmptyRegister} \to \bigotimes_{m < N} \mathcal{H}_{\mathrm{reg}}$ of a history truncated at
$N$ steps. -/
noncomputable def classOp (r : RecordFamily X H) (a : ℕ → X → ℂ) (Ω : History X)
    (N : ℕ) : IteratedRegister H 0 →ₗ[ℂ] IteratedRegister H N :=
  Nat.rec (motive := fun n => IteratedRegister H 0 →ₗ[ℂ] IteratedRegister H n)
    LinearMap.id
    (fun n prev => (stepBranchOp r (a n) (Ω n)).comp prev)
    N

@[simp]
theorem classOp_zero (r : RecordFamily X H) (a : ℕ → X → ℂ) (Ω : History X) :
    classOp r a Ω 0 = LinearMap.id := by
  rfl

@[simp]
theorem classOp_succ (r : RecordFamily X H) (a : ℕ → X → ℂ) (Ω : History X) (N : ℕ) :
    classOp r a Ω (N + 1) = (stepBranchOp r (a N) (Ω N)).comp (classOp r a Ω N) := by
  rfl

/-- Applied to the unit $1 \in \mathrm{EmptyRegister}$ of the empty register line, the class
operator produces the factored branch vector:
$C_{\boldsymbol{\Omega}, N} 1 = \bigl(\prod_{m < N} a^{(m)}_{\Omega_m}\bigr)
R_N(\boldsymbol{\Omega})$. -/
theorem classOp_apply_emptyUnit (r : RecordFamily X H) (a : ℕ → X → ℂ) (Ω : History X) (N : ℕ) :
    classOp r a Ω N emptyUnit =
      (∏ m ∈ Finset.range N, a m (Ω m)) • iteratedRecordVec r Ω N := by
  induction N with
  | zero =>
    rw [classOp_zero, LinearMap.id_apply, Finset.range_zero, Finset.prod_empty, one_smul,
      iteratedRecordVec_zero]
  | succ N ih =>
    rw [classOp_succ, LinearMap.comp_apply, ih, stepBranchOp_apply, iteratedRecordVec_succ]
    change a N (Ω N) • (((∏ m ∈ Finset.range N, a m (Ω m)) • iteratedRecordVec r Ω N) ⊗ₜ[ℂ]
        r.vec (Ω N)) =
      (∏ m ∈ Finset.range (N + 1), a m (Ω m)) • (iteratedRecordVec r Ω N ⊗ₜ[ℂ] r.vec (Ω N))
    rw [TensorProduct.smul_tmul', smul_smul, Finset.prod_range_succ, mul_comm,
      TensorProduct.smul_tmul']

/-- The branch structure realized by the repeated registration collision model with nonzero
per-step amplitudes $a^{(m)}_\omega \neq 0$. -/
noncomputable def iteratedBranchStructure (r : RecordFamily X H) (a : ℕ → X → ℂ)
    (ha : ∀ m ω, a m ω ≠ 0) : BranchStructure X H where
  record := r
  amplitude Ω N := ∏ m ∈ Finset.range N, a m (Ω m)
  amplitude_ne_zero Ω _ := Finset.prod_ne_zero_iff.mpr fun m _ => ha m (Ω m)

/-- Class operators applied to the empty register unit coincide with the branch vectors
$C_{\boldsymbol{\Omega}, N} 1 = \Psi_{\boldsymbol{\Omega}, N}$. -/
theorem classOp_apply_emptyUnit_eq_branchVec (r : RecordFamily X H) (a : ℕ → X → ℂ)
    (ha : ∀ m ω, a m ω ≠ 0) (Ω : History X) (N : ℕ) :
    classOp r a Ω N emptyUnit = (iteratedBranchStructure r a ha).branchVec Ω N := by
  rw [classOp_apply_emptyUnit]
  rfl

/-- Applied to the empty register line, the class operator chains realize the branch structure
and decoherence functional:
$\langle C_{\boldsymbol{\Theta}, N} 1, C_{\boldsymbol{\Omega}, N} 1\rangle =
\mathcal{D}_N(\boldsymbol{\Omega}, \boldsymbol{\Theta})$. -/
theorem inner_classOp_emptyUnit (r : RecordFamily X H) (a : ℕ → X → ℂ)
    (ha : ∀ m ω, a m ω ≠ 0) (Ω Θ : History X) (N : ℕ) :
    ⟪classOp r a Θ N emptyUnit, classOp r a Ω N emptyUnit⟫ =
      (iteratedBranchStructure r a ha).decoherenceFunctional Ω Θ N := by
  rw [classOp_apply_emptyUnit_eq_branchVec r a ha, classOp_apply_emptyUnit_eq_branchVec r a ha,
    inner_branchVec]

/-- The classical path weights $\mu_N(\boldsymbol{\Omega}) = |c_{\boldsymbol{\Omega}, N}|^2 =
\prod_{m < N} |a^{(m)}_{\Omega_m}|^2$ form a probability distribution on $X^N$. -/
theorem sum_pathWeight_eq_one [Fintype X] (a : ℕ → X → ℂ)
    (ha : ∀ m, ∑ ω : X, ‖a m ω‖ ^ 2 = 1) (N : ℕ) :
    ∑ ω : Fin N → X, ‖∏ m : Fin N, a m (ω m)‖ ^ 2 = 1 := by
  simp_rw [norm_prod, ← Finset.prod_pow]
  rw [← Fintype.prod_sum (fun (m : Fin N) (x : X) => ‖a m x‖ ^ 2)]
  exact Finset.prod_eq_one fun m _ => ha m

end RepeatedRegistration

/-!
## Example 2.6: One Branching Step as a Controlled Unitary
-/

section ControlledUnitary

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- The orthonormal basis vectors $\ket{\uparrow} = (1, 0)$ and $\ket{\downarrow} = (0, 1)$
of the transient probe qubit space $\mathcal{H}_{\mathrm{probe}} = \mathbb{C}^2$. -/
noncomputable def probeBasisVec : SpinOutcome → EuclideanSpace ℂ (Fin 2)
  | .up => !₂[(1 : ℂ), 0]
  | .down => !₂[(0 : ℂ), 1]

@[simp]
theorem norm_probeBasisVec (ω : SpinOutcome) : ‖probeBasisVec ω‖ = 1 := by
  cases ω <;> {
    rw [EuclideanSpace.norm_eq]
    simp [probeBasisVec, Fin.sum_univ_two]
  }

@[simp]
theorem inner_probeBasisVec (ω ω' : SpinOutcome) :
    ⟪probeBasisVec ω, probeBasisVec ω'⟫ = if ω = ω' then 1 else 0 := by
  cases ω <;> cases ω' <;> {
    rw [PiLp.inner_apply]
    simp [probeBasisVec, Fin.sum_univ_two]
  }

/-- The probe superposition $\chi^{(m)} = a_\uparrow \ket{\uparrow} +
a_\downarrow \ket{\downarrow} \in \mathbb{C}^2$. -/
noncomputable def probeSuperposition (a : SpinOutcome → ℂ) :
    EuclideanSpace ℂ (Fin 2) :=
  a .up • probeBasisVec .up + a .down • probeBasisVec .down

@[simp]
theorem inner_probeBasisVec_probeSuperposition (a : SpinOutcome → ℂ) (ω : SpinOutcome) :
    ⟪probeBasisVec ω, probeSuperposition a⟫ = a ω := by
  cases ω <;>
    simp [probeSuperposition, inner_add_right, inner_smul_right]

/-- Decomposing any probe vector $\chi \in \mathbb{C}^2$ in the probe basis
$\{\ket{\uparrow}, \ket{\downarrow}\}$. -/
theorem probe_eq_sum_probeBasisVec (χ : EuclideanSpace ℂ (Fin 2)) :
    ⟪probeBasisVec .up, χ⟫ • probeBasisVec .up +
      ⟪probeBasisVec .down, χ⟫ • probeBasisVec .down = χ := by
  ext i
  fin_cases i <;>
    simp [probeBasisVec, PiLp.inner_apply, Fin.sum_univ_two]

/-- The orthogonal rank-one projection $P_\omega = \ket{\omega}\bra{\omega}$ onto the probe basis
state $\ket{\omega}$ in $\mathcal{H}_{\mathrm{probe}} = \mathbb{C}^2$. -/
noncomputable def probeProj (ω : SpinOutcome) :
    EuclideanSpace ℂ (Fin 2) →ₗ[ℂ] EuclideanSpace ℂ (Fin 2) where
  toFun χ := ⟪probeBasisVec ω, χ⟫ • probeBasisVec ω
  map_add' χ₁ χ₂ := by rw [inner_add_right, add_smul]
  map_smul' c χ := by rw [inner_smul_right, RingHom.id_apply, mul_smul]

@[simp]
theorem probeProj_apply (ω : SpinOutcome) (χ : EuclideanSpace ℂ (Fin 2)) :
    probeProj ω χ = ⟪probeBasisVec ω, χ⟫ • probeBasisVec ω := by
  rfl

theorem probeProj_probeBasisVec (ω ω' : SpinOutcome) :
    probeProj ω (probeBasisVec ω') = if ω = ω' then probeBasisVec ω else 0 := by
  rw [probeProj_apply, inner_probeBasisVec]
  split_ifs <;> simp

theorem probeProj_probeSuperposition (a : SpinOutcome → ℂ) (ω : SpinOutcome) :
    probeProj ω (probeSuperposition a) = a ω • probeBasisVec ω := by
  rw [probeProj_apply, inner_probeBasisVec_probeSuperposition]

theorem inner_probeProj_probeProj (ω ω' : SpinOutcome) (χ₁ χ₂ : EuclideanSpace ℂ (Fin 2)) :
    ⟪probeProj ω χ₁, probeProj ω' χ₂⟫ =
      if ω = ω' then starRingEnd ℂ ⟪probeBasisVec ω, χ₁⟫ * ⟪probeBasisVec ω, χ₂⟫ else 0 := by
  rw [probeProj_apply, probeProj_apply, inner_smul_left, inner_smul_right, inner_probeBasisVec]
  split_ifs with h
  · subst h
    ring
  · ring

/-- Decomposition of the probe inner product into orthogonal projections $P_\uparrow$ and
$P_\downarrow$. -/
theorem add_inner_probeProj_eq_inner (χ₁ χ₂ : EuclideanSpace ℂ (Fin 2)) :
    ⟪probeProj .up χ₁, probeProj .up χ₂⟫ +
      ⟪probeProj .down χ₁, probeProj .down χ₂⟫ = ⟪χ₁, χ₂⟫ := by
  conv_rhs =>
    rw [← probe_eq_sum_probeBasisVec χ₁, ← probe_eq_sum_probeBasisVec χ₂]
  simp [probeProj_apply, inner_add_left, inner_add_right, inner_smul_left, inner_smul_right]

/-- The record family $r(\omega) = W_\omega \varphi$ prepared from a unit ready state
$\varphi \in \mathcal{H}_{\mathrm{reg}}$ by unitary operators $W_\uparrow, W_\downarrow$ on
$\mathcal{H}_{\mathrm{reg}}$. -/
noncomputable def unitaryRecordFamily (φ : H) (hφ : ‖φ‖ = 1)
    (W : SpinOutcome → (H ≃ₗᵢ[ℂ] H)) : RecordFamily SpinOutcome H where
  vec ω := W ω φ
  norm_vec ω := by rw [LinearIsometryEquiv.norm_map, hφ]

@[simp]
theorem unitaryRecordFamily_vec (φ : H) (hφ : ‖φ‖ = 1)
    (W : SpinOutcome → (H ≃ₗᵢ[ℂ] H)) (ω : SpinOutcome) :
    (unitaryRecordFamily φ hφ W).vec ω = W ω φ := by
  rfl

/-- The controlled unitary operator
$V^{(m)} = P_\uparrow \otimes W_\uparrow + P_\downarrow \otimes W_\downarrow$ on
$\mathcal{H}_{\mathrm{probe}} \otimes_{\mathbb{C}} \mathcal{H}_{\mathrm{reg}}$. -/
noncomputable def controlledBranchOp (W : SpinOutcome → (H ≃ₗᵢ[ℂ] H)) :
    (EuclideanSpace ℂ (Fin 2) ⊗[ℂ] H) →ₗ[ℂ] (EuclideanSpace ℂ (Fin 2) ⊗[ℂ] H) :=
  TensorProduct.map (probeProj .up) (W .up).toLinearMap +
    TensorProduct.map (probeProj .down) (W .down).toLinearMap

@[simp]
theorem controlledBranchOp_tmul (W : SpinOutcome → (H ≃ₗᵢ[ℂ] H))
    (χ : EuclideanSpace ℂ (Fin 2)) (ψ : H) :
    controlledBranchOp W (χ ⊗ₜ[ℂ] ψ) =
      ⟪probeBasisVec .up, χ⟫ • (probeBasisVec .up ⊗ₜ[ℂ] W .up ψ) +
        ⟪probeBasisVec .down, χ⟫ • (probeBasisVec .down ⊗ₜ[ℂ] W .down ψ) := by
  simp [controlledBranchOp, TensorProduct.smul_tmul']

/-- The controlled branching operator $V^{(m)} = P_\uparrow \otimes W_\uparrow +
P_\downarrow \otimes W_\downarrow$ preserves the inner product on
$\mathcal{H}_{\mathrm{probe}} \otimes_{\mathbb{C}} \mathcal{H}_{\mathrm{reg}}$. -/
theorem inner_controlledBranchOp (W : SpinOutcome → (H ≃ₗᵢ[ℂ] H))
    (x y : EuclideanSpace ℂ (Fin 2) ⊗[ℂ] H) :
    ⟪controlledBranchOp W x, controlledBranchOp W y⟫ = ⟪x, y⟫ := by
  have hW : ∀ (ω : SpinOutcome) (u v : H),
      ⟪(W ω).toLinearMap u, (W ω).toLinearMap v⟫ = ⟪u, v⟫ :=
    fun ω u v => (W ω).inner_map_map u v
  induction x using TensorProduct.inductionOn with
  | tmul χ₁ ψ₁ =>
    induction y using TensorProduct.inductionOn with
    | tmul χ₂ ψ₂ =>
      simp only [controlledBranchOp, LinearMap.add_apply, TensorProduct.map_tmul,
        inner_add_left, inner_add_right, TensorProduct.inner_tmul, hW]
      have h12 : ⟪probeProj .up χ₁, probeProj .down χ₂⟫ = 0 := by
        rw [inner_probeProj_probeProj]
        simp
      have h21 : ⟪probeProj .down χ₁, probeProj .up χ₂⟫ = 0 := by
        rw [inner_probeProj_probeProj]
        simp
      rw [h12, h21, zero_mul, zero_mul, add_zero, zero_add, ← add_mul,
        add_inner_probeProj_eq_inner]
    | add y₁ y₂ hy₁ hy₂ =>
      rw [map_add, inner_add_right, inner_add_right, hy₁, hy₂]
  | add x₁ x₂ hx₁ hx₂ =>
    rw [map_add, inner_add_left, inner_add_left, hx₁, hx₂]

/-- Left/right inverse relation for `controlledBranchOp`. -/
theorem controlledBranchOp_comp_symm (W : SpinOutcome → (H ≃ₗᵢ[ℂ] H)) :
    (controlledBranchOp (fun ω => (W ω).symm)).comp (controlledBranchOp W) =
      LinearMap.id := by
  apply TensorProduct.ext'
  intro χ ψ
  simp only [LinearMap.comp_apply, LinearMap.id_apply, controlledBranchOp_tmul,
    map_add, map_smul, inner_probeBasisVec]
  simp only [↓reduceIte, reduceCtorEq, one_smul, zero_smul, add_zero, zero_add,
    LinearIsometryEquiv.symm_apply_apply]
  rw [TensorProduct.smul_tmul', TensorProduct.smul_tmul', ← TensorProduct.add_tmul,
    probe_eq_sum_probeBasisVec]

/-- The controlled branching operator $V^{(m)}$ bundled as a unitary linear isometric equivalence
(`LinearIsometryEquiv`) on
$\mathcal{H}_{\mathrm{probe}} \otimes_{\mathbb{C}} \mathcal{H}_{\mathrm{reg}}$. -/
noncomputable def controlledBranchEquiv (W : SpinOutcome → (H ≃ₗᵢ[ℂ] H)) :
    (EuclideanSpace ℂ (Fin 2) ⊗[ℂ] H) ≃ₗᵢ[ℂ] (EuclideanSpace ℂ (Fin 2) ⊗[ℂ] H) where
  toLinearEquiv := LinearEquiv.ofLinearMap (controlledBranchOp W)
    (controlledBranchOp (fun ω => (W ω).symm))
    (by
      have h := controlledBranchOp_comp_symm (fun ω => (W ω).symm)
      simpa [LinearIsometryEquiv.symm_symm] using h)
    (controlledBranchOp_comp_symm W)
  norm_map' x := by
    change ‖controlledBranchOp W x‖ = ‖x‖
    have hsq : ‖controlledBranchOp W x‖ ^ 2 = ‖x‖ ^ 2 := by
      rw [norm_sq_eq_re_inner (𝕜 := ℂ), norm_sq_eq_re_inner (𝕜 := ℂ),
        inner_controlledBranchOp W x x]
    nlinarith [norm_nonneg (controlledBranchOp W x), norm_nonneg x]

@[simp]
theorem controlledBranchEquiv_apply (W : SpinOutcome → (H ≃ₗᵢ[ℂ] H))
    (x : EuclideanSpace ℂ (Fin 2) ⊗[ℂ] H) :
    controlledBranchEquiv W x = controlledBranchOp W x := by
  rfl

/-- **Branching equation**:
$$V^{(m)}(\chi^{(m)} \otimes \varphi) = a^{(m)}_\uparrow \ket{\uparrow} \otimes r(\uparrow) +
a^{(m)}_\downarrow \ket{\downarrow} \otimes r(\downarrow).$$ -/
theorem controlledBranchOp_superposition_tmul (φ : H) (hφ : ‖φ‖ = 1)
    (W : SpinOutcome → (H ≃ₗᵢ[ℂ] H)) (a : SpinOutcome → ℂ) :
    controlledBranchOp W (probeSuperposition a ⊗ₜ[ℂ] φ) =
      a .up • (probeBasisVec .up ⊗ₜ[ℂ] (unitaryRecordFamily φ hφ W).vec .up) +
        a .down • (probeBasisVec .down ⊗ₜ[ℂ] (unitaryRecordFamily φ hφ W).vec .down) := by
  rw [controlledBranchOp_tmul, inner_probeBasisVec_probeSuperposition,
    inner_probeBasisVec_probeSuperposition, unitaryRecordFamily_vec, unitaryRecordFamily_vec]

/-- The partial inner product $\bra{\omega} : \mathcal{H}_{\mathrm{probe}} \otimes_{\mathbb{C}}
\mathcal{H}_{\mathrm{reg}} \to \mathcal{H}_{\mathrm{reg}}$ contracting the probe qubit with the
basis vector $\ket{\omega}$. -/
noncomputable def probeBra (ω : SpinOutcome) :
    (EuclideanSpace ℂ (Fin 2) ⊗[ℂ] H) →ₗ[ℂ] H :=
  (TensorProduct.lid ℂ H).toLinearMap.comp
    (TensorProduct.map (innerₛₗ ℂ (probeBasisVec ω)) LinearMap.id)

@[simp]
theorem probeBra_tmul (ω : SpinOutcome) (χ : EuclideanSpace ℂ (Fin 2)) (ψ : H) :
    probeBra ω (χ ⊗ₜ[ℂ] ψ) = ⟪probeBasisVec ω, χ⟫ • ψ := by
  rfl

/-- Contracting $V^{(m)}(\chi^{(m)} \otimes \varphi)$ with $\bra{\omega}$ yields the weighted
record state $a^{(m)}_\omega r(\omega)$. -/
theorem probeBra_controlledBranchOp_superposition (φ : H) (hφ : ‖φ‖ = 1)
    (W : SpinOutcome → (H ≃ₗᵢ[ℂ] H)) (a : SpinOutcome → ℂ) (ω : SpinOutcome) :
    probeBra ω (controlledBranchOp W (probeSuperposition a ⊗ₜ[ℂ] φ)) =
      a ω • (unitaryRecordFamily φ hφ W).vec ω := by
  rw [controlledBranchOp_superposition_tmul φ hφ W a]
  cases ω <;> simp

/-- **Probe matrix-element identity**:
$$A^{(m)}_\omega \Psi = \Psi \otimes \bigl(\bra{\omega} V^{(m)} \ket{\chi^{(m)}}\bigr) \varphi =
a^{(m)}_\omega \Psi \otimes r(\omega).$$ -/
theorem probeMatrixElement_controlledBranchOp {m : ℕ} (φ : H) (hφ : ‖φ‖ = 1)
    (W : SpinOutcome → (H ≃ₗᵢ[ℂ] H)) (a : SpinOutcome → ℂ) (ω : SpinOutcome)
    (Ψ : IteratedRegister H m) :
    Ψ ⊗ₜ[ℂ] probeBra ω (controlledBranchOp W (probeSuperposition a ⊗ₜ[ℂ] φ)) =
      stepBranchOp (unitaryRecordFamily φ hφ W) a ω Ψ := by
  rw [probeBra_controlledBranchOp_superposition φ hφ W a ω, TensorProduct.tmul_smul,
    stepBranchOp_apply]

end ControlledUnitary

/-!
## Remark 2.7: Why No Orthogonal Outcome Register Is Retained
-/

section OrthogonalRegisterTrap

variable {X : Type*} {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- **Trivial consistency for orthogonal persistent outcome registers**: if a branch
structure's record family is pairwise orthogonal
($\langle r(\omega), r(\omega')\rangle = 0$ whenever $\omega \neq \omega'$), then for any two
distinct histories $\boldsymbol{\Omega} \neq \boldsymbol{\Theta}$ there exists $N_0 \ge 1$ such
that for all $N \ge N_0$,
$\langle R_N(\boldsymbol{\Theta}), R_N(\boldsymbol{\Omega})\rangle = 0$,
$\mathcal{D}_N(\boldsymbol{\Omega}, \boldsymbol{\Theta}) = 0$, and
$\mathfrak{d}_N(\boldsymbol{\Omega}, \boldsymbol{\Theta}) = 0$. -/
theorem orthogonal_persistent_register_trivial_consistency (B : BranchStructure X H)
    (horth : ∀ ⦃ω ω' : X⦄, ω ≠ ω' → ⟪B.record.vec ω, B.record.vec ω'⟫ = 0)
    {Ω Θ : History X} (hne : Ω ≠ Θ) :
    ∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N →
      ⟪iteratedRecordVec B.record Θ N, iteratedRecordVec B.record Ω N⟫ = 0 ∧
        B.decoherenceFunctional Ω Θ N = 0 ∧
        B.dowkerHalliwellRatio Ω Θ N = 0 := by
  obtain ⟨m, hm⟩ : ∃ m : ℕ, Ω m ≠ Θ m := Function.ne_iff.mp hne
  refine ⟨m + 1, Nat.succ_pos m, fun N hN => ?_⟩
  have hprod : ∏ k ∈ Finset.range N, ⟪B.record.vec (Θ k), B.record.vec (Ω k)⟫ = 0 :=
    Finset.prod_eq_zero (Finset.mem_range.mpr hN) (horth hm.symm)
  have hrec : ⟪iteratedRecordVec B.record Θ N, iteratedRecordVec B.record Ω N⟫ = 0 := by
    rw [inner_iteratedRecordVec, hprod]
  have hdec : B.decoherenceFunctional Ω Θ N = 0 := by
    rw [B.decoherenceFunctional_def, hprod, mul_zero]
  have hdh : B.dowkerHalliwellRatio Ω Θ N = 0 := by
    rw [B.dowkerHalliwellRatio_def, hdec, zero_div]
  exact ⟨hrec, hdec, hdh⟩

/-- Retaining the probe qubit $\ket{\omega} \in \mathbb{C}^2$ alongside the register state
$r(\omega) \in \mathcal{H}_{\mathrm{reg}}$ yields the composite persistent-probe record family
$\omega \mapsto \ket{\omega} \otimes r(\omega)$. -/
noncomputable def persistentProbeRecordFamily (r : RecordFamily SpinOutcome H) :
    RecordFamily SpinOutcome (EuclideanSpace ℂ (Fin 2) ⊗[ℂ] H) where
  vec ω := probeBasisVec ω ⊗ₜ[ℂ] r.vec ω
  norm_vec ω := by
    rw [TensorProduct.norm_tmul, norm_probeBasisVec, r.norm_vec ω, mul_one]

@[simp]
theorem persistentProbeRecordFamily_vec (r : RecordFamily SpinOutcome H) (ω : SpinOutcome) :
    (persistentProbeRecordFamily r).vec ω = probeBasisVec ω ⊗ₜ[ℂ] r.vec ω := by
  rfl

/-- Distinct outcomes in `persistentProbeRecordFamily r` are strictly orthogonal through their
retained probes alone, regardless of the register overlap $\langle r(\omega), r(\omega')\rangle$. -/
theorem inner_persistentProbeRecordFamily_of_ne (r : RecordFamily SpinOutcome H)
    {ω ω' : SpinOutcome} (hne : ω ≠ ω') :
    ⟪(persistentProbeRecordFamily r).vec ω, (persistentProbeRecordFamily r).vec ω'⟫ = 0 := by
  rw [persistentProbeRecordFamily_vec, persistentProbeRecordFamily_vec, TensorProduct.inner_tmul,
    inner_probeBasisVec]
  simp [hne]

/-- Iterating the controlled-unitary branching step while retaining every probe qubit makes
distinct spin histories orthogonal at finite time and renders the decoherence functional
identically diagonal. -/
theorem persistentProbe_trivial_consistency
    (B : BranchStructure SpinOutcome (EuclideanSpace ℂ (Fin 2) ⊗[ℂ] H))
    (r : RecordFamily SpinOutcome H) (hrec : B.record = persistentProbeRecordFamily r)
    {Ω Θ : History SpinOutcome} (hne : Ω ≠ Θ) :
    ∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N →
      ⟪iteratedRecordVec B.record Θ N, iteratedRecordVec B.record Ω N⟫ = 0 ∧
        B.decoherenceFunctional Ω Θ N = 0 ∧
        B.dowkerHalliwellRatio Ω Θ N = 0 := by
  refine orthogonal_persistent_register_trivial_consistency B (fun ω ω' hω => ?_) hne
  rw [hrec]
  exact inner_persistentProbeRecordFamily_of_ne r hω

end OrthogonalRegisterTrap

end Papers.arxiv_2609_37375
