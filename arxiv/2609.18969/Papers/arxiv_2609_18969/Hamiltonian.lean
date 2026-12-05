module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Swagata Acharya, "A Gauge Sign Rule for
   Quantum Rotor Networks", arXiv:2609.18969 (v1), https://arxiv.org/abs/2609.18969. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Papers.arxiv_2609_18969.SignRule

/-!
# Truncated Charge-Basis Hamiltonian, Gauge Invariance, and Sign Rate

Formalizes the finite-dimensional truncated charge-basis operator (Section 6, lines 501–505),
exact unitary gauge covariance, gauge invariance of the spectrum, ground-state frustration
rate $\Delta_0(W) = E_0(W) - E_0(0)$, partition function $Z(W) = \mathrm{Tr}(e^{-\beta \hat H})$,
finite-temperature average sign $\langle s \rangle = Z(W)/Z(0)$ (Section 3.1, lines 176–196),
and the two-saddle Aharonov–Bohm interference profile $(1 - \cos W)/2$ (Section 3.3, Eq. (5)).

## Main declarations

* `Papers.arxiv_2609_18969.RotorNetwork.rotorMatrix`: truncated charge-basis Hamiltonian
  matrix on $|n_i| \le n_{\max}$ of dimension $(2 n_{\max} + 1)^N$.
* `Papers.arxiv_2609_18969.RotorNetwork.rotorMatrix_isHermitian`: Hermiticity of the
  truncated rotor Hamiltonian for all couplings and $U(1)$ connections.
* `Papers.arxiv_2609_18969.RotorNetwork.rotorMatrix_gaugeTransform`: unitary conjugation
  $\hat H(\theta + d\chi) = U_\chi^* \hat H(\theta) U_\chi$ under site gauge transformations.
* `Papers.arxiv_2609_18969.RotorNetwork.groundEnergy_gaugeTransform`,
  `frustrationRate_gaugeTransform`, `partitionFunction_gaugeTransform`, and
  `averageSign_gaugeTransform`: exact gauge invariance of $E_0$, $\Delta_0$, $Z(\beta)$, and
  $\langle s \rangle$, and dependence solely on Wilson loop fluxes modulo $2\pi$.
* `Papers.arxiv_2609_18969.RotorNetwork.averageSign_eq_one_of_isFluxFree` and
  `frustrationRate_eq_zero_of_isFluxFree`: vanishing frustration rate and unit average sign on
  the flux-free locus.
* `Papers.arxiv_2609_18969.twoSaddleProfile`: the two-saddle interference profile
  $(1 - \cos W)/2 \in [0, 1]$ vanishing at $W = 0$ and peaking at $W = \pi$.

## Source correspondence

* `paper.tex` (Section 3.1 lines 176–196, Section 3.3 Eq. (5)
  lines 281–285, and Section 6 lines 501–524).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2609_18969

open SimpleGraph Matrix

universe u

namespace RotorNetwork

variable {V : Type u} {G : SimpleGraph V}

/-- Predicate stating that truncated charge configuration `n'` is obtained from `n` by a single
Cooper-pair hop from site `j` to site `i` ($i \neq j$, $n'_i = n_i + 1$, $n'_j = n_j - 1$,
and $n'_k = n_k$ for $k \notin \{i, j\}$). -/
def isSingleHop {nMax : ℕ} (n' n : TruncChargeConfig V nMax) (i j : V) : Prop :=
  i ≠ j ∧ (n' i : ℤ) = (n i : ℤ) + 1 ∧ (n' j : ℤ) = (n j : ℤ) - 1 ∧
    ∀ k : V, k ≠ i → k ≠ j → n' k = n k

theorem isSingleHop_symm {nMax : ℕ} {n' n : TruncChargeConfig V nMax} {i j : V}
    (h : isSingleHop n' n i j) : isSingleHop n n' j i := by
  refine ⟨h.1.symm, ?_, ?_, fun k hkj hki ↦ (h.2.2.2 k hki hkj).symm⟩
  · have := h.2.2.1
    omega
  · have := h.2.1
    omega

theorem isSingleHop_ne {nMax : ℕ} {n' n : TruncChargeConfig V nMax} {i j : V}
    (h : isSingleHop n' n i j) : n' ≠ n := by
  intro heq
  have hi := h.2.1
  rw [heq] at hi
  omega

/-- Truncated charge-basis Hamiltonian matrix $\hat H$ on $|n_k| \le n_{\max}$ (Eqs. (1)–(2)
and Section 6, lines 501–505). -/
noncomputable def rotorMatrix [Fintype V]
    (R : RotorNetwork G) (nMax : ℕ) :
    Matrix (TruncChargeConfig V nMax) (TruncChargeConfig V nMax) ℂ := by
  classical
  exact fun n' n ↦
    if n' = n then
      (R.chargingTerm (fun k ↦ (n k : ℤ)) : ℂ)
    else
      ∑ i : V, ∑ j : V, if G.Adj i j ∧ isSingleHop n' n i j then R.hopElement i j else 0

private theorem star_hopElement (R : RotorNetwork G) (i j : V) :
    star (R.hopElement j i) = R.hopElement i j := by
  simp only [hopElement_def, star_mul, star_neg, star_div₀, star_one, star_ofNat,
    Complex.star_def, Complex.conj_ofReal, R.coupling_symm j i, ← Complex.exp_conj,
    map_neg, map_mul, Complex.conj_I, R.connection.skew j i]
  have hexp : Complex.exp (- -Complex.I * ((-R.connection.phase i j : ℝ) : ℂ)) =
      Complex.exp (-Complex.I * (R.connection.phase i j : ℂ)) := by
    congr 1
    push_cast
    ring
  rw [hexp]
  ring

/-- Hermiticity $\hat H^\dagger = \hat H$ of the truncated rotor Hamiltonian in the charge
basis. -/
theorem rotorMatrix_isHermitian [Fintype V]
    (R : RotorNetwork G) (nMax : ℕ) :
    (rotorMatrix R nMax).IsHermitian := by
  classical
  ext n' n
  simp only [conjTranspose_apply, rotorMatrix]
  by_cases hnn : n = n'
  · subst hnn
    simp
  · have hn'n : n' ≠ n := Ne.symm hnn
    simp only [hnn, hn'n, ↓reduceIte, star_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hadj : G.Adj i j
    · have hadj' : G.Adj j i := hadj.symm
      by_cases hhop : isSingleHop n' n i j
      · have hhop' : isSingleHop n n' j i := isSingleHop_symm hhop
        simp [hadj, hadj', hhop, hhop', star_hopElement]
      · have hhop' : ¬isSingleHop n n' j i := fun h ↦ hhop (isSingleHop_symm h)
        simp [hadj, hadj', hhop, hhop']
    · have hadj' : ¬G.Adj j i := fun h ↦ hadj h.symm
      simp [hadj, hadj']

/-- Diagonal unitary matrix $U_\chi |\mathbf{n}\rangle =
e^{i \sum_k \chi_k n_k} |\mathbf{n}\rangle$ implementing a site gauge transformation in the
truncated charge basis. -/
noncomputable def gaugeUnitary [Fintype V] (nMax : ℕ) (χ : V → ℝ) :
    Matrix (TruncChargeConfig V nMax) (TruncChargeConfig V nMax) ℂ :=
  Matrix.diagonal fun n ↦
    Complex.exp (Complex.I * ((∑ k : V, χ k * ((n k : ℤ) : ℝ) : ℝ) : ℂ))

private theorem star_gaugeUnitary_mul_mul_gaugeUnitary_apply [Fintype V] [DecidableEq V]
    (nMax : ℕ) (χ : V → ℝ)
    (M : Matrix (TruncChargeConfig V nMax) (TruncChargeConfig V nMax) ℂ)
    (n' n : TruncChargeConfig V nMax) :
    (star (gaugeUnitary nMax χ) * M * gaugeUnitary nMax χ) n' n =
      Complex.exp (-Complex.I * ((∑ k : V, χ k * ((n' k : ℤ) : ℝ) : ℝ) : ℂ)) *
        M n' n *
        Complex.exp (Complex.I * ((∑ k : V, χ k * ((n k : ℤ) : ℝ) : ℝ) : ℂ)) := by
  simp [gaugeUnitary, Matrix.mul_apply, Matrix.diagonal_apply, apply_ite (starRingEnd ℂ),
    ← Complex.exp_conj]

theorem gaugeUnitary_mem_unitaryGroup [Fintype V] [DecidableEq V]
    (nMax : ℕ) (χ : V → ℝ) :
    gaugeUnitary nMax χ ∈ Matrix.unitaryGroup (TruncChargeConfig V nMax) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff']
  ext n' n
  have h1 := star_gaugeUnitary_mul_mul_gaugeUnitary_apply nMax χ 1 n' n
  rw [Matrix.mul_one] at h1
  rw [h1]
  simp only [Matrix.one_apply]
  by_cases hnn : n' = n
  · subst hnn
    simp only [↓reduceIte, mul_one, ← Complex.exp_add]
    have hzero : -Complex.I * ((∑ k : V, χ k * ((n' k : ℤ) : ℝ) : ℝ) : ℂ) +
        Complex.I * ((∑ k : V, χ k * ((n' k : ℤ) : ℝ) : ℝ) : ℂ) = 0 := by ring
    rw [hzero, Complex.exp_zero]
  · simp [hnn]

/-- **Exact Unitary Gauge Covariance (Section 2.1 lines 93–96 & Section 3.1 lines 189–192)**:
shifting the $U(1)$ connection by a discrete gradient $\theta_{ij} \mapsto \theta_{ij} + \chi_i
- \chi_j$ conjugates the truncated rotor Hamiltonian by the diagonal unitary $U_\chi$:
$\hat H(\theta + d\chi) = U_\chi^* \hat H(\theta) U_\chi$. -/
theorem rotorMatrix_gaugeTransform [Fintype V] [DecidableEq V]
    (R : RotorNetwork G) (nMax : ℕ) (χ : V → ℝ) :
    rotorMatrix (R.withConnection (R.connection.gaugeTransform χ)) nMax =
      star (gaugeUnitary nMax χ) * rotorMatrix R nMax * gaugeUnitary nMax χ := by
  classical
  ext n' n
  rw [star_gaugeUnitary_mul_mul_gaugeUnitary_apply]
  by_cases hnn : n' = n
  · subst hnn
    simp only [rotorMatrix, ↓reduceIte]
    calc
      (R.chargingTerm (fun k ↦ (n' k : ℤ)) : ℂ)
          = (R.chargingTerm (fun k ↦ (n' k : ℤ)) : ℂ) *
              (Complex.exp (-Complex.I * ((∑ k : V, χ k * ((n' k : ℤ) : ℝ) : ℝ) : ℂ)) *
                Complex.exp (Complex.I * ((∑ k : V, χ k * ((n' k : ℤ) : ℝ) : ℝ) : ℂ))) := by
            rw [← Complex.exp_add]
            have hz : -Complex.I * ((∑ k : V, χ k * ((n' k : ℤ) : ℝ) : ℝ) : ℂ) +
                Complex.I * ((∑ k : V, χ k * ((n' k : ℤ) : ℝ) : ℝ) : ℂ) = 0 := by ring
            rw [hz, Complex.exp_zero, mul_one]
      _ = Complex.exp (-Complex.I * ((∑ k : V, χ k * ((n' k : ℤ) : ℝ) : ℝ) : ℂ)) *
            (R.chargingTerm (fun k ↦ (n' k : ℤ)) : ℂ) *
            Complex.exp (Complex.I * ((∑ k : V, χ k * ((n' k : ℤ) : ℝ) : ℝ) : ℂ)) := by ring
  · simp only [rotorMatrix, hnn, ↓reduceIte, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hcond : G.Adj i j ∧ isSingleHop n' n i j
    · simp only [hcond, and_self, ↓reduceIte, hopElement_def, withConnection_coupling,
        withConnection_connection, U1Connection.gaugeTransform_phase]
      have hsum_diff :
          (∑ k : V, χ k * ((n k : ℤ) : ℝ)) - (∑ k : V, χ k * ((n' k : ℤ) : ℝ)) =
            χ j - χ i := by
        rw [← Finset.sum_sub_distrib]
        have hterm : ∀ k ∈ (Finset.univ : Finset V),
            χ k * ((n k : ℤ) : ℝ) - χ k * ((n' k : ℤ) : ℝ) =
              (if k = j then χ j else 0) - (if k = i then χ i else 0) := by
          intro k _
          by_cases hki : k = i
          · subst hki
            have h1 := hcond.2.2.1
            have hkj : k ≠ j := hcond.2.1
            simp only [↓reduceIte, hkj, h1, Int.cast_add, Int.cast_one]
            ring
          · by_cases hkj : k = j
            · subst hkj
              have h2 := hcond.2.2.2.1
              simp only [hki, ↓reduceIte, h2, Int.cast_sub, Int.cast_one]
              ring
            · have h3 := hcond.2.2.2.2 k hki hkj
              simp [hki, hkj, h3]
        rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib]
        simp
      have hexp_eq :
          Complex.exp (-Complex.I * ((R.connection.phase i j + χ i - χ j : ℝ) : ℂ)) =
            Complex.exp (-Complex.I * ((∑ k : V, χ k * ((n' k : ℤ) : ℝ) : ℝ) : ℂ)) *
              Complex.exp (-Complex.I * (R.connection.phase i j : ℂ)) *
              Complex.exp (Complex.I * ((∑ k : V, χ k * ((n k : ℤ) : ℝ) : ℝ) : ℂ)) := by
        rw [mul_assoc, ← Complex.exp_add, ← Complex.exp_add]
        congr 1
        have hcast : (((∑ k : V, χ k * ((n k : ℤ) : ℝ)) -
            (∑ k : V, χ k * ((n' k : ℤ) : ℝ)) : ℝ) : ℂ) = ((χ j - χ i : ℝ) : ℂ) :=
          congrArg (fun r : ℝ ↦ (r : ℂ)) hsum_diff
        push_cast at hcast ⊢
        linear_combination -Complex.I * hcast
      rw [hexp_eq]
      ring
    · simp [hcond]

/-- Gauge invariance of the characteristic polynomial of the truncated rotor Hamiltonian. -/
theorem charpoly_gaugeTransform [Fintype V] [DecidableEq V]
    (R : RotorNetwork G) (nMax : ℕ) (χ : V → ℝ) :
    (rotorMatrix (R.withConnection (R.connection.gaugeTransform χ)) nMax).charpoly =
      (rotorMatrix R nMax).charpoly := by
  rw [rotorMatrix_gaugeTransform]
  have hu : gaugeUnitary nMax χ * star (gaugeUnitary nMax χ) = 1 :=
    Unitary.coe_mul_star_self ⟨gaugeUnitary nMax χ, gaugeUnitary_mem_unitaryGroup nMax χ⟩
  rw [Matrix.charpoly_mul_comm, ← mul_assoc, hu, one_mul]

/-- Gauge invariance of all eigenvalues of the truncated rotor Hamiltonian. -/
theorem eigenvalues_gaugeTransform [Fintype V] [DecidableEq V]
    (R : RotorNetwork G) (nMax : ℕ) (χ : V → ℝ) :
    (rotorMatrix_isHermitian (R.withConnection (R.connection.gaugeTransform χ)) nMax).eigenvalues =
      (rotorMatrix_isHermitian R nMax).eigenvalues :=
  (Matrix.IsHermitian.eigenvalues_eq_eigenvalues_iff _ _).mpr (charpoly_gaugeTransform R nMax χ)

/-- Nonemptiness of the truncated charge configuration space `TruncChargeConfig V nMax`. -/
theorem truncChargeConfig_nonempty (V : Type u) (nMax : ℕ) :
    Nonempty (TruncChargeConfig V nMax) :=
  ⟨fun _ ↦ ⟨0, by omega, by omega⟩⟩

/-- Ground-state energy $E_0(\theta)$ of the truncated rotor Hamiltonian (minimum eigenvalue). -/
noncomputable def groundEnergy [Fintype V] [DecidableEq V]
    (R : RotorNetwork G) (nMax : ℕ) : ℝ :=
  Finset.univ.inf' (Finset.univ_nonempty_iff.mpr (truncChargeConfig_nonempty V nMax))
    (rotorMatrix_isHermitian R nMax).eigenvalues

/-- Exact gauge invariance of the ground-state energy $E_0(\theta + d\chi) = E_0(\theta)$
(Section 3.1 lines 191–192 & Section 6 lines 520–523). -/
@[simp]
theorem groundEnergy_gaugeTransform [Fintype V] [DecidableEq V]
    (R : RotorNetwork G) (nMax : ℕ) (χ : V → ℝ) :
    groundEnergy (R.withConnection (R.connection.gaugeTransform χ)) nMax =
      groundEnergy R nMax := by
  simp [groundEnergy, eigenvalues_gaugeTransform]

/-- Zero-temperature frustration rate $\Delta_0(W) = E_0(W) - E_0(0)$ (Section 3.1, line 178). -/
noncomputable def frustrationRate [Fintype V] [DecidableEq V]
    (R : RotorNetwork G) (nMax : ℕ) : ℝ :=
  groundEnergy R nMax - groundEnergy R.zeroFlux nMax

/-- Exact gauge invariance of the zero-temperature frustration rate $\Delta_0$. -/
@[simp]
theorem frustrationRate_gaugeTransform [Fintype V] [DecidableEq V]
    (R : RotorNetwork G) (nMax : ℕ) (χ : V → ℝ) :
    frustrationRate (R.withConnection (R.connection.gaugeTransform χ)) nMax =
      frustrationRate R nMax := by
  have hzero : (R.withConnection (R.connection.gaugeTransform χ)).zeroFlux = R.zeroFlux := rfl
  simp [frustrationRate, hzero]

/-- Finite-temperature quantum partition function $Z(\beta) = \mathrm{Tr}(e^{-\beta \hat H})$
(Section 3.1, line 176). -/
noncomputable def partitionFunction [Fintype V] [DecidableEq V]
    (R : RotorNetwork G) (nMax : ℕ) (β : ℝ) : ℝ :=
  (NormedSpace.exp ((-β : ℂ) • rotorMatrix R nMax)).trace.re

/-- Spectral expansion $Z(\beta) = \sum_{\mathbf{n}} e^{-\beta E_{\mathbf{n}}}$ of the
partition function via the Hermitian spectral theorem. -/
theorem partitionFunction_eq_sum_exp [Fintype V] [DecidableEq V]
    (R : RotorNetwork G) (nMax : ℕ) (β : ℝ) :
    partitionFunction R nMax β =
      ∑ n : TruncChargeConfig V nMax,
        Real.exp (-β * (rotorMatrix_isHermitian R nMax).eigenvalues n) := by
  let hH := rotorMatrix_isHermitian R nMax
  let U : unitaryGroup (TruncChargeConfig V nMax) ℂ := hH.eigenvectorUnitary
  have hspec : rotorMatrix R nMax =
      (U : Matrix _ _ ℂ) * diagonal (RCLike.ofReal ∘ hH.eigenvalues) *
        star (U : Matrix _ _ ℂ) :=
    hH.spectral_theorem
  have hsmul : (-β : ℂ) • rotorMatrix R nMax =
      (U : Matrix _ _ ℂ) * diagonal (fun n ↦ (-β : ℂ) * (hH.eigenvalues n : ℂ)) *
        star (U : Matrix _ _ ℂ) := by
    have hdiag : (-β : ℂ) • diagonal (RCLike.ofReal ∘ hH.eigenvalues) =
        diagonal (fun n ↦ (-β : ℂ) * (hH.eigenvalues n : ℂ)) := by
      ext i j
      simp [Matrix.diagonal_apply]
    conv_lhs => rw [hspec]
    rw [← Matrix.smul_mul, ← Matrix.mul_smul, hdiag]
  have hexp : NormedSpace.exp ((-β : ℂ) • rotorMatrix R nMax) =
      (U : Matrix _ _ ℂ) *
        diagonal (fun n ↦ Complex.exp ((-β : ℂ) * (hH.eigenvalues n : ℂ))) *
        star (U : Matrix _ _ ℂ) := by
    have hstar : star (U : Matrix _ _ ℂ) = ((Unitary.toUnits U)⁻¹).val := by
      simp
    have hval : (U : Matrix _ _ ℂ) = (Unitary.toUnits U).val := rfl
    have hdiag_exp : NormedSpace.exp (diagonal fun n ↦ (-β : ℂ) * (hH.eigenvalues n : ℂ)) =
        diagonal fun n ↦ Complex.exp ((-β : ℂ) * (hH.eigenvalues n : ℂ)) := by
      rw [Matrix.exp_diagonal]
      congr 1
      ext n
      change Pi.evalRingHom (fun _ : TruncChargeConfig V nMax ↦ ℂ) n
        (NormedSpace.exp fun m ↦ (-β : ℂ) * (hH.eigenvalues m : ℂ)) = _
      rw [NormedSpace.map_exp (Pi.evalRingHom (fun _ : TruncChargeConfig V nMax ↦ ℂ) n)
        (continuous_apply n), ← Complex.exp_eq_exp_ℂ]
      rfl
    rw [hsmul, hstar, hval, Matrix.exp_units_conj (Unitary.toUnits U), hdiag_exp]
  have htrace : (NormedSpace.exp ((-β : ℂ) • rotorMatrix R nMax)).trace =
      ∑ n : TruncChargeConfig V nMax,
        Complex.exp ((-β : ℂ) * (hH.eigenvalues n : ℂ)) := by
    rw [hexp, Matrix.trace_mul_cycle, Unitary.coe_star_mul_self, one_mul, Matrix.trace_diagonal]
  simp only [partitionFunction, htrace, Complex.re_sum]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  have hcast : (-β : ℂ) * (hH.eigenvalues n : ℂ) = ((-β * hH.eigenvalues n : ℝ) : ℂ) := by
    push_cast
    ring
  rw [hcast, Complex.exp_ofReal_re]

/-- Strict positivity $Z(\beta) > 0$ of the quantum partition function at every inverse
temperature $\beta \in \mathbb{R}$. -/
theorem partitionFunction_pos [Fintype V] [DecidableEq V]
    (R : RotorNetwork G) (nMax : ℕ) (β : ℝ) :
    0 < partitionFunction R nMax β := by
  rw [partitionFunction_eq_sum_exp]
  exact Finset.sum_pos (fun n _ ↦ Real.exp_pos _)
    (Finset.univ_nonempty_iff.mpr (truncChargeConfig_nonempty V nMax))

/-- Exact gauge invariance of the quantum partition function $Z(\beta, \theta + d\chi) =
Z(\beta, \theta)$. -/
@[simp]
theorem partitionFunction_gaugeTransform [Fintype V] [DecidableEq V]
    (R : RotorNetwork G) (nMax : ℕ) (β : ℝ) (χ : V → ℝ) :
    partitionFunction (R.withConnection (R.connection.gaugeTransform χ)) nMax β =
      partitionFunction R nMax β := by
  simp [partitionFunction_eq_sum_exp, eigenvalues_gaugeTransform]

/-- Finite-temperature average sign $\langle s \rangle = Z(W) / Z(0)$ (Section 3.1, line 176). -/
noncomputable def averageSign [Fintype V] [DecidableEq V]
    (R : RotorNetwork G) (nMax : ℕ) (β : ℝ) : ℝ :=
  partitionFunction R nMax β / partitionFunction R.zeroFlux nMax β

theorem averageSign_pos [Fintype V] [DecidableEq V]
    (R : RotorNetwork G) (nMax : ℕ) (β : ℝ) :
    0 < averageSign R nMax β :=
  div_pos (partitionFunction_pos R nMax β) (partitionFunction_pos R.zeroFlux nMax β)

/-- Exact gauge invariance of the finite-temperature average sign $\langle s \rangle$. -/
@[simp]
theorem averageSign_gaugeTransform [Fintype V] [DecidableEq V]
    (R : RotorNetwork G) (nMax : ℕ) (β : ℝ) (χ : V → ℝ) :
    averageSign (R.withConnection (R.connection.gaugeTransform χ)) nMax β =
      averageSign R nMax β := by
  have hzero : (R.withConnection (R.connection.gaugeTransform χ)).zeroFlux = R.zeroFlux := rfl
  simp [averageSign, hzero]

private theorem rotorMatrix_eq_of_phase_angle_eq [Fintype V]
    (R₁ R₂ : RotorNetwork G) (nMax : ℕ)
    (hEC : R₁.chargingEnergy = R₂.chargingEnergy)
    (hng : R₁.gateCharge = R₂.gateCharge)
    (hE : R₁.coupling = R₂.coupling)
    (hphase : ∀ ⦃u v : V⦄, G.Adj u v →
      (R₁.connection.phase u v : Real.Angle) = (R₂.connection.phase u v : Real.Angle)) :
    rotorMatrix R₁ nMax = rotorMatrix R₂ nMax := by
  classical
  ext n' n
  simp only [rotorMatrix]
  by_cases hnn : n' = n
  · subst hnn
    simp [chargingTerm_def, hEC, hng]
  · simp only [hnn, ↓reduceIte]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hcond : G.Adj i j ∧ isSingleHop n' n i j
    · simp only [hcond, and_self, ↓reduceIte, hopElement_def, hE]
      congr 1
      have hang := hphase hcond.1
      rw [Real.Angle.angle_eq_iff_two_pi_dvd_sub] at hang
      obtain ⟨k, hk⟩ := hang
      have hexp : -Complex.I * (R₁.connection.phase i j : ℂ) =
          -Complex.I * (R₂.connection.phase i j : ℂ) +
            ((-k : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
        have hk' : ((R₁.connection.phase i j - R₂.connection.phase i j : ℝ) : ℂ) =
            ((2 * Real.pi * (k : ℝ) : ℝ) : ℂ) := congrArg (fun r : ℝ ↦ (r : ℂ)) hk
        push_cast at hk' ⊢
        linear_combination -Complex.I * hk'
      rw [hexp, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
    · simp [hcond]

/-- **Flux-Only Dependence of Spectral and Thermodynamic Observables (Section 3.1,
lines 186–196)**: if two rotor networks on `G` share $E_C$, $n_g$, and $E_{ij}$ and have
identical Wilson loop fluxes modulo $2\pi$ on every cycle, then they have identical
ground-state energy $E_0$, frustration rate $\Delta_0$, partition function $Z(\beta)$, and
average sign $\langle s \rangle$. -/
theorem observables_eq_of_forall_loopFlux_eq [Fintype V] [DecidableEq V]
    (R₁ R₂ : RotorNetwork G) (nMax : ℕ) (β : ℝ)
    (hEC : R₁.chargingEnergy = R₂.chargingEnergy)
    (hng : R₁.gateCharge = R₂.gateCharge)
    (hE : R₁.coupling = R₂.coupling)
    (hflux : ∀ ⦃v : V⦄ (c : G.Walk v v), c.IsCycle →
      R₁.connection.loopFlux c = R₂.connection.loopFlux c) :
    groundEnergy R₁ nMax = groundEnergy R₂ nMax ∧
      frustrationRate R₁ nMax = frustrationRate R₂ nMax ∧
      partitionFunction R₁ nMax β = partitionFunction R₂ nMax β ∧
      averageSign R₁ nMax β = averageSign R₂ nMax β := by
  obtain ⟨χ, hχ⟩ :=
    (U1Connection.forall_loopFlux_eq_iff_gauge_equiv R₁.connection R₂.connection).mp hflux
  have hmat : rotorMatrix R₂ nMax =
      rotorMatrix (R₁.withConnection (R₁.connection.gaugeTransform χ)) nMax :=
    rotorMatrix_eq_of_phase_angle_eq R₂ _ nMax hEC.symm hng.symm hE.symm hχ
  have hE0 : groundEnergy R₂ nMax = groundEnergy R₁ nMax := by
    have heig : (rotorMatrix_isHermitian R₂ nMax).eigenvalues =
        (rotorMatrix_isHermitian
          (R₁.withConnection (R₁.connection.gaugeTransform χ)) nMax).eigenvalues :=
      (Matrix.IsHermitian.eigenvalues_eq_eigenvalues_iff _ _).mpr (by rw [hmat])
    calc
      groundEnergy R₂ nMax
          = groundEnergy (R₁.withConnection (R₁.connection.gaugeTransform χ)) nMax := by
            simp [groundEnergy, heig]
      _ = groundEnergy R₁ nMax := groundEnergy_gaugeTransform R₁ nMax χ
  have hZ : partitionFunction R₂ nMax β = partitionFunction R₁ nMax β := by
    have heig : (rotorMatrix_isHermitian R₂ nMax).eigenvalues =
        (rotorMatrix_isHermitian
          (R₁.withConnection (R₁.connection.gaugeTransform χ)) nMax).eigenvalues :=
      (Matrix.IsHermitian.eigenvalues_eq_eigenvalues_iff _ _).mpr (by rw [hmat])
    calc
      partitionFunction R₂ nMax β
          = partitionFunction (R₁.withConnection (R₁.connection.gaugeTransform χ)) nMax β := by
            simp [partitionFunction_eq_sum_exp, heig]
      _ = partitionFunction R₁ nMax β := partitionFunction_gaugeTransform R₁ nMax β χ
  have hzero : rotorMatrix R₂.zeroFlux nMax = rotorMatrix R₁.zeroFlux nMax :=
    rotorMatrix_eq_of_phase_angle_eq _ _ nMax hEC.symm hng.symm hE.symm (fun _ _ _ ↦ rfl)
  have hE0_zero : groundEnergy R₂.zeroFlux nMax = groundEnergy R₁.zeroFlux nMax := by
    have heig : (rotorMatrix_isHermitian R₂.zeroFlux nMax).eigenvalues =
        (rotorMatrix_isHermitian R₁.zeroFlux nMax).eigenvalues :=
      (Matrix.IsHermitian.eigenvalues_eq_eigenvalues_iff _ _).mpr (by rw [hzero])
    simp [groundEnergy, heig]
  have hZ_zero : partitionFunction R₂.zeroFlux nMax β = partitionFunction R₁.zeroFlux nMax β := by
    have heig : (rotorMatrix_isHermitian R₂.zeroFlux nMax).eigenvalues =
        (rotorMatrix_isHermitian R₁.zeroFlux nMax).eigenvalues :=
      (Matrix.IsHermitian.eigenvalues_eq_eigenvalues_iff _ _).mpr (by rw [hzero])
    simp [partitionFunction_eq_sum_exp, heig]
  refine ⟨hE0.symm, ?_, hZ.symm, ?_⟩
  · simp [frustrationRate, hE0, hE0_zero]
  · simp [averageSign, hZ, hZ_zero]

/-- On the flux-free locus ($W_{\mathcal{C}} \equiv 0 \pmod{2\pi}$ on all cycles), the
zero-temperature frustration rate vanishes ($\Delta_0 = 0$) and the finite-temperature average
sign equals unity ($\langle s \rangle = 1$, Section 3.1 lines 176–178). -/
theorem frustrationRate_eq_zero_and_averageSign_eq_one_of_isFluxFree [Fintype V] [DecidableEq V]
    (R : RotorNetwork G) (nMax : ℕ) (β : ℝ) (hflux : R.connection.IsFluxFree) :
    frustrationRate R nMax = 0 ∧ averageSign R nMax β = 1 := by
  have hobs := observables_eq_of_forall_loopFlux_eq R R.zeroFlux nMax β rfl rfl rfl
    (fun v c hc ↦ by
      rw [hflux c hc, zeroFlux_connection, U1Connection.loopFlux_zero])
  refine ⟨?_, ?_⟩
  · simp [frustrationRate, hobs.1]
  · simp [averageSign, hobs.2.2.1, ne_of_gt (partitionFunction_pos R.zeroFlux nMax β)]

end RotorNetwork

/-- Two-saddle Aharonov–Bohm instanton interference profile $(1 - \cos W)/2$ describing the
leading flux dependence of the single-loop frustration rate $\Delta_0(W)/\Delta_0(\pi)$
(Section 3.3, Eq. (5)). -/
noncomputable def twoSaddleProfile (W : ℝ) : ℝ :=
  (1 - Real.cos W) / 2

theorem twoSaddleProfile_def (W : ℝ) :
    twoSaddleProfile W = (1 - Real.cos W) / 2 :=
  rfl

@[simp]
theorem twoSaddleProfile_zero : twoSaddleProfile 0 = 0 := by
  simp [twoSaddleProfile]

@[simp]
theorem twoSaddleProfile_pi : twoSaddleProfile Real.pi = 1 := by
  simp [twoSaddleProfile]

theorem twoSaddleProfile_nonneg (W : ℝ) : 0 ≤ twoSaddleProfile W := by
  have hcos := Real.cos_le_one W
  unfold twoSaddleProfile
  linarith

theorem twoSaddleProfile_le_one (W : ℝ) : twoSaddleProfile W ≤ 1 := by
  have hcos := Real.neg_one_le_cos W
  unfold twoSaddleProfile
  linarith

theorem twoSaddleProfile_periodic (W : ℝ) :
    twoSaddleProfile (W + 2 * Real.pi) = twoSaddleProfile W := by
  simp [twoSaddleProfile, Real.cos_add_two_pi]

end Papers.arxiv_2609_18969
