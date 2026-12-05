module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Uri Kol, Maor Ben-Shahar, Kfir Sulimany,
   Dirk Englund, "A Machine-Verified Proof of a Quantum-Optimization Conjecture",
   arXiv:2606.29687 (v1), https://arxiv.org/abs/2606.29687. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Data.Matrix.Basic
public import PaperLib.LinearAlgebra.QuantumInformation.Defs
public import PaperLib.LinearAlgebra.QuantumInformation.Basic
public import PaperLib.LinearAlgebra.QuantumInformation.PauliGroup
public import PaperLib.LinearAlgebra.QuantumInformation.QAOA

/-!
# Ring of Disagrees Hamiltonian, Global X-Parity, and Jordan–Wigner Majoranas

This module formalizes the Ring of Disagrees Ising cost function and MaxCut operator on
`QuantumInformation.QubitSpace N`, the alternating antiferromagnetic ground state, the uniform
superposition state $|+\rangle^{\otimes N}$, the global $X$-parity sector invariance of QAOA states,
the Jordan–Wigner Majorana Clifford algebra, and the initial Majorana covariance matrix $\Omega_0$.

## Main declarations

- `Papers.«arxiv-2606.29687».nextSite`, `Papers.«arxiv-2606.29687».prevSite`: cyclic ring site
  shifts on `Fin N`.
- `Papers.«arxiv-2606.29687».ringCost`, `Papers.«arxiv-2606.29687».ringHamiltonian`,
  `Papers.«arxiv-2606.29687».ringCutOp`: Ring of Disagrees Ising cost function, Hamiltonian
  $H_C = \sum_j Z_j Z_{j+1}$, and cut operator $C = \frac{1}{2}(N\,\mathrm{id} - H_C)$.
- `Papers.«arxiv-2606.29687».plusState`, `Papers.«arxiv-2606.29687».ringApproxRatio`,
  `Papers.«arxiv-2606.29687».ringResidualEnergy`: initial uniform superposition state
  $|+\rangle^{\otimes N}$, QAOA approximation ratio, and residual energy.
- `Papers.«arxiv-2606.29687».globalParityX`, `Papers.«arxiv-2606.29687».jwString`,
  `Papers.«arxiv-2606.29687».maj`: global $X$-parity operator $P_X = \prod_m X_m$,
  Jordan–Wigner string $S_j^X$, and $2N$ Hermitian Majorana operators $a_j, b_j$.
- `Papers.«arxiv-2606.29687».initCovMat`, `Papers.«arxiv-2606.29687».plusState_inner_I_maj_mul_maj`:
  initial $2N \times 2N$ skew-symmetric covariance matrix $\Omega_0$ of $|+\rangle^{\otimes N}$ and
  its Majorana expectation characterization.

## Source correspondence

- `FGGring.tex` (`arXiv:2606.29687v1`):
  - `\label{sec:review}`, `\label{eq:qaoa-ring-ratio}`: `ringCost`, `ringHamiltonian`,
    `ringCutOp`, `plusState`, `ringApproxRatio`, `ringResidualEnergy`, `altBitstring`,
    `ringResidualEnergy_eq_qaoaEnergy`.
  - Free-fermion Jordan–Wigner sector reduction (`\label{sec:review}`, `\label{sec:symmetry}`):
    `globalParityX`, `globalParityX_qaoaState`, `maj`, `maj_comp_self`,
    `anticommutatorOp_maj_of_ne`, `pauliXOp_eq_maj`, `pauliZOp_comp_pauliZOp_succ`,
    `pauliZOp_last_comp_pauliZOp_zero_eq`, `initCovMat`, `plusState_inner_I_maj_mul_maj`.

-/

@[expose] public section

namespace Papers.arxiv_2606_29687

open Matrix
open scoped BigOperators InnerProductSpace

section RingHamiltonianAndSpectrum

/-- Cyclic successor site $(j + 1) \bmod N$ on the $N$-site ring. -/
def nextSite (N : ℕ) (j : Fin N) : Fin N :=
  ⟨(j.val + 1) % N, Nat.mod_lt _ j.pos⟩

/-- Cyclic predecessor site $(j + (N - 1)) \bmod N$ on the $N$-site ring. -/
def prevSite (N : ℕ) (j : Fin N) : Fin N :=
  ⟨(j.val + (N - 1)) % N, Nat.mod_lt _ j.pos⟩

lemma nextSite_val (N : ℕ) (j : Fin N) : (nextSite N j).val = (j.val + 1) % N := rfl

lemma prevSite_val (N : ℕ) (j : Fin N) : (prevSite N j).val = (j.val + (N - 1)) % N := rfl

/-- `nextSite N` is left-inverse to `prevSite N`. -/
@[simp]
lemma nextSite_prevSite (N : ℕ) (j : Fin N) : nextSite N (prevSite N j) = j := by
  ext
  have hN : 1 ≤ N := j.pos
  simp only [nextSite, prevSite]
  rw [Nat.mod_add_mod, Nat.add_assoc, Nat.sub_add_cancel hN, Nat.add_mod_right,
    Nat.mod_eq_of_lt j.isLt]

/-- `prevSite N` is left-inverse to `nextSite N`. -/
@[simp]
lemma prevSite_nextSite (N : ℕ) (j : Fin N) : prevSite N (nextSite N j) = j := by
  ext
  have hN : 1 ≤ N := j.pos
  simp only [nextSite, prevSite]
  rw [Nat.mod_add_mod, Nat.add_assoc, Nat.add_sub_cancel' hN, Nat.add_mod_right,
    Nat.mod_eq_of_lt j.isLt]

/-- `nextSite N` is injective on `Fin N`. -/
lemma nextSite_injective (N : ℕ) : Function.Injective (nextSite N) :=
  Function.LeftInverse.injective (prevSite_nextSite N)

/-- Classical Ring of Disagrees Ising cost function
$H_C(x) = \sum_{j=0}^{N-1} s(x_j) s(x_{j+1})$. -/
def ringCost (N : ℕ) (x : Fin N → Bool) : ℝ :=
  ∑ j : Fin N,
    QuantumInformation.bitSpin (x j) * QuantumInformation.bitSpin (x (nextSite N j))

/-- Definitional expansion of `ringCost`. -/
lemma ringCost_def (N : ℕ) (x : Fin N → Bool) :
    ringCost N x =
      ∑ j : Fin N,
        QuantumInformation.bitSpin (x j) * QuantumInformation.bitSpin (x (nextSite N j)) :=
  rfl

/-- Ring of Disagrees Ising Hamiltonian $H_C$ on `QubitSpace N`. -/
def ringHamiltonian (N : ℕ) :
    QuantumInformation.QubitSpace N →ₗ[ℂ] QuantumInformation.QubitSpace N :=
  QuantumInformation.diagBasisOp (ringCost N)

/-- Definitional expansion of `ringHamiltonian`. -/
lemma ringHamiltonian_def (N : ℕ) :
    ringHamiltonian N = QuantumInformation.diagBasisOp (ringCost N) :=
  rfl

/-- Decomposition of `ringHamiltonian N` as $\sum_{j=0}^{N-1} Z_j Z_{j+1}$. -/
theorem ringHamiltonian_eq_sum (N : ℕ) :
    ringHamiltonian N =
      ∑ j : Fin N,
        QuantumInformation.pauliZOp j ∘ₗ QuantumInformation.pauliZOp (nextSite N j) := by
  rw [ringHamiltonian_def]
  have hterm : ∀ j : Fin N,
      QuantumInformation.pauliZOp j ∘ₗ QuantumInformation.pauliZOp (nextSite N j) =
        QuantumInformation.diagBasisOp
          (fun x : Fin N → Bool ↦
            QuantumInformation.bitSpin (x j) * QuantumInformation.bitSpin (x (nextSite N j))) := by
    intro j
    rw [QuantumInformation.pauliZOp_eq_diagBasisOp, QuantumInformation.pauliZOp_eq_diagBasisOp,
      QuantumInformation.diagBasisOp_comp]
    rfl
  simp_rw [hterm, QuantumInformation.sum_diagBasisOp]
  rfl

/-- Ring of Disagrees MaxCut operator $C = \frac{1}{2}(N\,\mathrm{id} - H_C)$. -/
noncomputable def ringCutOp (N : ℕ) :
    QuantumInformation.QubitSpace N →ₗ[ℂ] QuantumInformation.QubitSpace N :=
  ((1 / 2 : ℝ) : ℂ) • ((N : ℂ) • LinearMap.id - ringHamiltonian N)

/-- Definitional expansion of `ringCutOp`. -/
lemma ringCutOp_def (N : ℕ) :
    ringCutOp N = ((1 / 2 : ℝ) : ℂ) • ((N : ℂ) • LinearMap.id - ringHamiltonian N) :=
  rfl

/-- Diagonal computational-basis representation of `ringCutOp N`. -/
lemma ringCutOp_eq_diagBasisOp (N : ℕ) :
    ringCutOp N = QuantumInformation.diagBasisOp (fun x ↦ (1 / 2 : ℝ) * (N - ringCost N x)) := by
  ext ψ x
  simp [ringCutOp_def, ringHamiltonian_def]
  ring

private lemma neg_one_le_bitSpin_mul (a b : Bool) :
    -1 ≤ QuantumInformation.bitSpin a * QuantumInformation.bitSpin b := by
  cases a <;> cases b <;> norm_num

private lemma bitSpin_mul_le_one (a b : Bool) :
    QuantumInformation.bitSpin a * QuantumInformation.bitSpin b ≤ 1 := by
  cases a <;> cases b <;> norm_num

/-- Lower spectral bound on `ringCost N`: $-N \le H_C(x)$ for every bitstring $x$. -/
lemma neg_natCast_le_ringCost (N : ℕ) (x : Fin N → Bool) : -(N : ℝ) ≤ ringCost N x := by
  rw [ringCost_def]
  calc
    -(N : ℝ) = ∑ _j : Fin N, (-1 : ℝ) := by simp
    _ ≤ ∑ j : Fin N,
        QuantumInformation.bitSpin (x j) * QuantumInformation.bitSpin (x (nextSite N j)) :=
      Finset.sum_le_sum fun j _ ↦ neg_one_le_bitSpin_mul (x j) (x (nextSite N j))

/-- Upper spectral bound on `ringCost N`: $H_C(x) \le N$ for every bitstring $x$. -/
lemma ringCost_le_natCast (N : ℕ) (x : Fin N → Bool) : ringCost N x ≤ N := by
  rw [ringCost_def]
  calc
    ∑ j : Fin N, QuantumInformation.bitSpin (x j) * QuantumInformation.bitSpin (x (nextSite N j))
      ≤ ∑ _j : Fin N, (1 : ℝ) :=
        Finset.sum_le_sum fun j _ ↦ bitSpin_mul_le_one (x j) (x (nextSite N j))
    _ = N := by simp

/-- Upper spectral bound on `ringCutOp N` in any computational basis state $|x\rangle$:
$\langle C \rangle_{|x\rangle} \le N$. -/
lemma ringCutOp_ket_le (N : ℕ) (x : Fin N → Bool) :
    QuantumInformation.expectationValue (ringCutOp N) (QuantumInformation.ket x) ≤ N := by
  rw [ringCutOp_eq_diagBasisOp, QuantumInformation.expectationValue_diagBasisOp_ket]
  linarith [neg_natCast_le_ringCost N x]

/-- Alternating antiferromagnetic bitstring $x_j = (j \bmod 2 = 1)$ on `Fin N`. -/
def altBitstring (N : ℕ) : Fin N → Bool :=
  fun j ↦ decide (j.val % 2 = 1)

lemma altBitstring_def (N : ℕ) (j : Fin N) : altBitstring N j = decide (j.val % 2 = 1) := rfl

private lemma altBitstring_nextSite {N : ℕ} (hN : 2 ∣ N) (j : Fin N) :
    altBitstring N (nextSite N j) = !altBitstring N j := by
  simp only [altBitstring, nextSite]
  by_cases hlt : j.val + 1 < N
  · simp only [Nat.mod_eq_of_lt hlt]
    rcases Nat.mod_two_eq_zero_or_one j.val with h | h <;> simp [Nat.add_mod, h]
  · have hj : j.val < N := j.isLt
    have heq : j.val + 1 = N := by omega
    obtain ⟨k, rfl⟩ := hN
    have hjmod : j.val % 2 = 1 := by omega
    simp [heq, hjmod]

/-- For even $N$, the alternating configuration attains the ground-state energy $-N$. -/
lemma ringCost_altBitstring {N : ℕ} (hN : 2 ∣ N) :
    ringCost N (altBitstring N) = -(N : ℝ) := by
  rw [ringCost_def]
  have hterm : ∀ j : Fin N,
      QuantumInformation.bitSpin (altBitstring N j) *
        QuantumInformation.bitSpin (altBitstring N (nextSite N j)) = -1 := by
    intro j
    rw [altBitstring_nextSite hN j, QuantumInformation.bitSpin_not, mul_neg,
      QuantumInformation.bitSpin_mul_self]
  simp [hterm]

/-- For even $N$, the alternating configuration attains the maximum cut value $N$. -/
lemma expectationValue_ringCutOp_ket_altBitstring {N : ℕ} (hN : 2 ∣ N) :
    QuantumInformation.expectationValue (ringCutOp N)
      (QuantumInformation.ket (altBitstring N)) = N := by
  rw [ringCutOp_eq_diagBasisOp, QuantumInformation.expectationValue_diagBasisOp_ket,
    ringCost_altBitstring hN]
  ring

/-- The uniform superposition state $|+\rangle^{\otimes N} \in \mathrm{QubitSpace}(N)$. -/
noncomputable def plusState (N : ℕ) : QuantumInformation.QubitSpace N :=
  WithLp.toLp 2 (fun _ : Fin N → Bool ↦ ((1 / Real.sqrt ((2 : ℝ) ^ N) : ℝ) : ℂ))

/-- Coordinate evaluation of `plusState N`. -/
@[simp]
lemma plusState_apply (N : ℕ) (x : Fin N → Bool) :
    (plusState N).ofLp x = ((1 / Real.sqrt ((2 : ℝ) ^ N) : ℝ) : ℂ) :=
  rfl

/-- The uniform superposition state $|+\rangle^{\otimes N}$ is normalized. -/
lemma isNormalizedState_plusState (N : ℕ) :
    QuantumInformation.IsNormalizedState (plusState N) := by
  rw [← QuantumInformation.isProbDist_bornProb_iff, ProbabilityTheory.isProbDist_iff]
  refine ⟨QuantumInformation.bornProb_nonneg (plusState N), ?_⟩
  have hpos : (0 : ℝ) < (2 : ℝ) ^ N := by positivity
  simp only [QuantumInformation.bornProb_apply, plusState_apply, Complex.norm_real,
    Real.norm_eq_abs, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / Real.sqrt ((2 : ℝ) ^ N)),
    Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_bool,
    nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
  rw [div_pow, one_pow, Real.sq_sqrt hpos.le, mul_one_div_cancel hpos.ne']

/-- Every Pauli-$X_j$ operator stabilizes $|+\rangle^{\otimes N}$. -/
@[simp]
lemma pauliXOp_plusState (N : ℕ) (j : Fin N) :
    QuantumInformation.pauliXOp j (plusState N) = plusState N := by
  ext x
  simp

/-- Depth-$p$ QAOA approximation ratio $r_p(\gamma, \beta) = \langle C \rangle / N$ on the
$N$-site Ring of Disagrees. -/
noncomputable def ringApproxRatio (N : ℕ) {p : ℕ} (γ β : Fin p → ℝ) : ℝ :=
  QuantumInformation.expectationValue (ringCutOp N)
    (QuantumInformation.qaoaState (ringCost N) γ β (plusState N)) / N

/-- Definitional expansion of `ringApproxRatio`. -/
lemma ringApproxRatio_def (N : ℕ) {p : ℕ} (γ β : Fin p → ℝ) :
    ringApproxRatio N γ β =
      QuantumInformation.expectationValue (ringCutOp N)
        (QuantumInformation.qaoaState (ringCost N) γ β (plusState N)) / N :=
  rfl

/-- Depth-$p$ QAOA normalized residual energy $\varepsilon^{\mathrm{res}}_p(\gamma, \beta) =
1 - r_p(\gamma, \beta)$ on the $N$-site Ring of Disagrees. -/
noncomputable def ringResidualEnergy (N : ℕ) {p : ℕ} (γ β : Fin p → ℝ) : ℝ :=
  1 - ringApproxRatio N γ β

/-- Definitional expansion of `ringResidualEnergy`. -/
lemma ringResidualEnergy_def (N : ℕ) {p : ℕ} (γ β : Fin p → ℝ) :
    ringResidualEnergy N γ β = 1 - ringApproxRatio N γ β :=
  rfl

/-- Expressing `ringResidualEnergy N γ β` in terms of `QuantumInformation.qaoaEnergy` for $N > 0$:
$\varepsilon^{\mathrm{res}}_p(\gamma, \beta) = \frac{N + F_p(\gamma, \beta)}{2N}$. -/
theorem ringResidualEnergy_eq_qaoaEnergy {N : ℕ} (hN : 0 < N) {p : ℕ} (γ β : Fin p → ℝ) :
    ringResidualEnergy N γ β =
      (N + QuantumInformation.qaoaEnergy (ringCost N) γ β (plusState N)) / (2 * N) := by
  have hnorm : QuantumInformation.IsNormalizedState
      (QuantumInformation.qaoaState (ringCost N) γ β (plusState N)) :=
    (isNormalizedState_plusState N).qaoaState (ringCost N) γ β
  rw [ringResidualEnergy_def, ringApproxRatio_def, ringCutOp_def,
    QuantumInformation.expectationValue_real_smul, QuantumInformation.expectationValue_sub,
    ← Complex.ofReal_natCast, QuantumInformation.expectationValue_ofReal_smul_id,
    hnorm.norm_sq_eq_one, mul_one, ringHamiltonian_def, ← QuantumInformation.qaoaEnergy_def]
  have hNne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  field_simp
  ring

/-- The QAOA residual energy on the Ring of Disagrees is always nonnegative. -/
lemma ringResidualEnergy_nonneg (N : ℕ) {p : ℕ} (γ β : Fin p → ℝ) :
    0 ≤ ringResidualEnergy N γ β := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp [ringResidualEnergy_def, ringApproxRatio_def]
  · rw [ringResidualEnergy_eq_qaoaEnergy hN γ β]
    have hlow : -(N : ℝ) ≤ QuantumInformation.qaoaEnergy (ringCost N) γ β (plusState N) :=
      QuantumInformation.le_qaoaEnergy (neg_natCast_le_ringCost N) γ β
        (isNormalizedState_plusState N)
    have hnum : 0 ≤ (N : ℝ) + QuantumInformation.qaoaEnergy (ringCost N) γ β (plusState N) := by
      linarith
    exact div_nonneg hnum (by positivity)

/-- The QAOA approximation ratio on the Ring of Disagrees is at most $1$. -/
lemma ringApproxRatio_le_one (N : ℕ) {p : ℕ} (γ β : Fin p → ℝ) :
    ringApproxRatio N γ β ≤ 1 := by
  linarith [ringResidualEnergy_nonneg N γ β, ringResidualEnergy_def N γ β]

/-- Expressing the QAOA approximation ratio as $r_p(\gamma, \beta) =
1 - \varepsilon^{\mathrm{res}}_p(\gamma, \beta)$. -/
lemma ringApproxRatio_eq_one_sub (N : ℕ) {p : ℕ} (γ β : Fin p → ℝ) :
    ringApproxRatio N γ β = 1 - ringResidualEnergy N γ β := by
  rw [ringResidualEnergy_def]
  ring

end RingHamiltonianAndSpectrum

section GlobalParityAndJordanWigner

/-- Global $X$-parity operator $P_X = \prod_{m=0}^{N-1} X_m$ flipping all bits of the
computational-basis coordinate. -/
def globalParityX (N : ℕ) :
    QuantumInformation.QubitSpace N →ₗ[ℂ] QuantumInformation.QubitSpace N where
  toFun ψ := WithLp.toLp 2 (fun x ↦ ψ.ofLp (fun m ↦ !x m))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Definitional expansion of `globalParityX`. -/
lemma globalParityX_def (N : ℕ) (ψ : QuantumInformation.QubitSpace N) :
    globalParityX N ψ = WithLp.toLp 2 (fun x ↦ ψ.ofLp (fun m ↦ !x m)) :=
  rfl

/-- Coordinate evaluation of `globalParityX`. -/
@[simp, grind =]
lemma globalParityX_apply (N : ℕ) (ψ : QuantumInformation.QubitSpace N) (x : Fin N → Bool) :
    (globalParityX N ψ).ofLp x = ψ.ofLp (fun m ↦ !x m) :=
  rfl

/-- `globalParityX N` is an involution: $P_X \circ P_X = \mathrm{id}$. -/
@[simp]
lemma globalParityX_comp_self (N : ℕ) :
    globalParityX N ∘ₗ globalParityX N = LinearMap.id := by
  ext ψ x
  simp

/-- Applying `globalParityX N` twice returns the input state. -/
@[simp]
lemma globalParityX_apply_globalParityX (N : ℕ) (ψ : QuantumInformation.QubitSpace N) :
    globalParityX N (globalParityX N ψ) = ψ :=
  DFunLike.congr_fun (globalParityX_comp_self N) ψ

private def globalParityXEquiv (N : ℕ) : Equiv.Perm (Fin N → Bool) :=
  Function.Involutive.toPerm (fun x m ↦ !x m) fun x ↦ by
    ext m
    simp

@[simp]
private lemma globalParityXEquiv_apply (N : ℕ) (x : Fin N → Bool) (m : Fin N) :
    globalParityXEquiv N x m = !x m :=
  rfl

/-- `globalParityX N` is symmetric (Hermitian) on `QubitSpace N`. -/
lemma isSymmetric_globalParityX (N : ℕ) : (globalParityX N).IsSymmetric := by
  intro ψ φ
  simp only [PiLp.inner_apply, globalParityX_apply, RCLike.inner_apply]
  refine Finset.sum_equiv (globalParityXEquiv N) (fun _ ↦ by simp) fun x _ ↦ ?_
  have h1 : (fun m ↦ !(globalParityXEquiv N x m)) = x := by
    ext m
    simp
  have h2 : (globalParityXEquiv N x) = (fun m ↦ !x m) := by
    ext m
    simp
  rw [h1, h2]

/-- The uniform superposition state $|+\rangle^{\otimes N}$ lies in the $+1$ eigenspace of
$P_X$. -/
@[simp]
lemma globalParityX_plusState (N : ℕ) :
    globalParityX N (plusState N) = plusState N := by
  ext x
  simp

private lemma bitFlip_not_fun {N : ℕ} (j : Fin N) (x : Fin N → Bool) :
    QuantumInformation.bitFlip j (fun m ↦ !x m) = fun m ↦ !(QuantumInformation.bitFlip j x m) := by
  ext m
  by_cases hm : m = j <;> simp [QuantumInformation.bitFlip_eval, hm]

/-- `globalParityX N` commutes with every single-qubit Pauli-$X_j$ operator. -/
lemma globalParityX_comm_pauliXOp (N : ℕ) (j : Fin N) :
    globalParityX N ∘ₗ QuantumInformation.pauliXOp j =
      QuantumInformation.pauliXOp j ∘ₗ globalParityX N := by
  ext ψ x
  simp [bitFlip_not_fun]

private lemma ringCost_not (N : ℕ) (x : Fin N → Bool) :
    ringCost N (fun m ↦ !x m) = ringCost N x := by
  rw [ringCost_def, ringCost_def]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [QuantumInformation.bitSpin_not]
  ring

private lemma globalParityX_comm_diagPhaseUnitary (N : ℕ) (γ : ℝ) :
    globalParityX N ∘ₗ QuantumInformation.diagPhaseUnitary γ (ringCost N) =
      QuantumInformation.diagPhaseUnitary γ (ringCost N) ∘ₗ globalParityX N := by
  ext ψ x
  simp [ringCost_not]

private lemma globalParityX_comm_pauliXRotOp (N : ℕ) (β : ℝ) (j : Fin N) :
    globalParityX N ∘ₗ QuantumInformation.pauliXRotOp β j =
      QuantumInformation.pauliXRotOp β j ∘ₗ globalParityX N := by
  ext ψ x
  simp [QuantumInformation.pauliXRotOp_def, bitFlip_not_fun]

private lemma globalParityX_comm_qaoaMixerUnitary (N : ℕ) (β : ℝ) :
    globalParityX N ∘ₗ QuantumInformation.qaoaMixerUnitary β =
      QuantumInformation.qaoaMixerUnitary β ∘ₗ globalParityX N := by
  rw [QuantumInformation.qaoaMixerUnitary_def]
  induction (List.finRange N) with
  | nil => simp
  | cons j js ih =>
    simp only [List.map_cons, List.foldr_cons]
    rw [← LinearMap.comp_assoc, globalParityX_comm_pauliXRotOp, LinearMap.comp_assoc, ih,
      ← LinearMap.comp_assoc]

private lemma globalParityX_comm_qaoaLayer (N : ℕ) (γ β : ℝ) :
    globalParityX N ∘ₗ QuantumInformation.qaoaLayer (ringCost N) γ β =
      QuantumInformation.qaoaLayer (ringCost N) γ β ∘ₗ globalParityX N := by
  rw [QuantumInformation.qaoaLayer_def, ← LinearMap.comp_assoc, globalParityX_comm_qaoaMixerUnitary,
    LinearMap.comp_assoc, globalParityX_comm_diagPhaseUnitary, ← LinearMap.comp_assoc]

/-- `globalParityX N` commutes with the full depth-$p$ ring QAOA circuit unitary. -/
lemma globalParityX_comm_qaoaUnitary (N : ℕ) {p : ℕ} (γ β : Fin p → ℝ) :
    globalParityX N ∘ₗ QuantumInformation.qaoaUnitary (ringCost N) γ β =
      QuantumInformation.qaoaUnitary (ringCost N) γ β ∘ₗ globalParityX N := by
  induction p with
  | zero => simp
  | succ p ih =>
    rw [QuantumInformation.qaoaUnitary_succ, ← LinearMap.comp_assoc,
      globalParityX_comm_qaoaLayer, LinearMap.comp_assoc, ih, ← LinearMap.comp_assoc]

/-- Every depth-$p$ QAOA state prepared from $|+\rangle^{\otimes N}$ lies in the $+1$ eigenspace
of `globalParityX N`. -/
theorem globalParityX_qaoaState (N : ℕ) {p : ℕ} (γ β : Fin p → ℝ) :
    globalParityX N (QuantumInformation.qaoaState (ringCost N) γ β (plusState N)) =
      QuantumInformation.qaoaState (ringCost N) γ β (plusState N) := by
  rw [QuantumInformation.qaoaState_def, ← LinearMap.comp_apply, globalParityX_comm_qaoaUnitary,
    LinearMap.comp_apply, globalParityX_plusState]

/-- Jordan–Wigner parity string $S_j^X = \prod_{m < j} X_m$ flipping coordinates $m < j$. -/
def jwString (N : ℕ) (j : Fin N) :
    QuantumInformation.QubitSpace N →ₗ[ℂ] QuantumInformation.QubitSpace N where
  toFun ψ := WithLp.toLp 2 (fun x ↦ ψ.ofLp (fun m ↦ if m < j then !x m else x m))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Definitional expansion of `jwString`. -/
lemma jwString_def (N : ℕ) (j : Fin N) (ψ : QuantumInformation.QubitSpace N) :
    jwString N j ψ = WithLp.toLp 2 (fun x ↦ ψ.ofLp (fun m ↦ if m < j then !x m else x m)) :=
  rfl

/-- Coordinate evaluation of `jwString`. -/
@[simp, grind =]
lemma jwString_apply (N : ℕ) (j : Fin N) (ψ : QuantumInformation.QubitSpace N)
    (x : Fin N → Bool) :
    (jwString N j ψ).ofLp x = ψ.ofLp (fun m ↦ if m < j then !x m else x m) :=
  rfl

/-- Every Jordan–Wigner string `jwString N j` is an involution. -/
@[simp]
lemma jwString_comp_self (N : ℕ) (j : Fin N) :
    jwString N j ∘ₗ jwString N j = LinearMap.id := by
  ext ψ x
  simp only [LinearMap.comp_apply, jwString_apply, LinearMap.id_apply]
  have harg : (fun m ↦ if m < j then !(if m < j then !x m else x m)
      else (if m < j then !x m else x m)) = x := by
    ext m
    by_cases hm : m < j <;> simp [hm]
  rw [harg]

private def jwStringEquiv (N : ℕ) (j : Fin N) : Equiv.Perm (Fin N → Bool) :=
  Function.Involutive.toPerm (fun x m ↦ if m < j then !x m else x m) fun x ↦ by
    ext m
    by_cases hm : m < j <;> simp [hm]

@[simp]
private lemma jwStringEquiv_apply (N : ℕ) (j : Fin N) (x : Fin N → Bool) (m : Fin N) :
    jwStringEquiv N j x m = if m < j then !x m else x m :=
  rfl

/-- Every Jordan–Wigner string `jwString N j` is symmetric (Hermitian). -/
lemma isSymmetric_jwString (N : ℕ) (j : Fin N) : (jwString N j).IsSymmetric := by
  intro ψ φ
  simp only [PiLp.inner_apply, jwString_apply, RCLike.inner_apply]
  refine Finset.sum_equiv (jwStringEquiv N j) (fun _ ↦ by simp) fun x _ ↦ ?_
  have h1 : (fun m ↦ if m < j then !jwStringEquiv N j x m else jwStringEquiv N j x m) = x := by
    ext m
    by_cases hm : m < j <;> simp [hm]
  have h2 : jwStringEquiv N j x = (fun m ↦ if m < j then !x m else x m) := by
    ext m
    simp
  rw [h1, h2]

/-- Every Jordan–Wigner string stabilizes `plusState N`. -/
@[simp]
lemma jwString_plusState (N : ℕ) (j : Fin N) :
    jwString N j (plusState N) = plusState N := by
  ext x
  simp

/-- The $2N$ Majorana fermion operators on `QubitSpace N`:
$a_j = S_j^X Z_j$ for even index $2j$, and $b_j = S_j^X Y_j$ for odd index $2j + 1$. -/
noncomputable def maj (N : ℕ) (μ : Fin (2 * N)) :
    QuantumInformation.QubitSpace N →ₗ[ℂ] QuantumInformation.QubitSpace N :=
  let j : Fin N := ⟨μ.val / 2, Nat.div_lt_of_lt_mul (by omega)⟩
  if μ.val % 2 = 0 then jwString N j ∘ₗ QuantumInformation.pauliZOp j
  else jwString N j ∘ₗ QuantumInformation.pauliYOp j

private def majSite {N : ℕ} (μ : Fin (2 * N)) : Fin N :=
  ⟨μ.val / 2, Nat.div_lt_of_lt_mul (by omega)⟩

private def majFlip {N : ℕ} (μ : Fin (2 * N)) (x : Fin N → Bool) : Fin N → Bool :=
  fun m ↦ if 2 * m.val + 1 ≤ μ.val then !x m else x m

private noncomputable def majPhase {N : ℕ} (μ : Fin (2 * N)) : ℂ :=
  if μ.val % 2 = 0 then 1 else -Complex.I

private lemma maj_apply_unified {N : ℕ} (μ : Fin (2 * N))
    (ψ : QuantumInformation.QubitSpace N) (x : Fin N → Bool) :
    (maj N μ ψ).ofLp x =
      majPhase μ * (QuantumInformation.bitSpin (x (majSite μ)) : ℂ) *
        ψ.ofLp (majFlip μ x) := by
  rw [maj]
  split_ifs with hpar
  · simp only [LinearMap.comp_apply, jwString_apply, QuantumInformation.pauliZOp_apply,
      lt_irrefl, ↓reduceIte]
    have hflip : (fun m : Fin N ↦ if m < ⟨μ.val / 2, Nat.div_lt_of_lt_mul (by omega)⟩
        then !x m else x m) = majFlip μ x := by
      ext m
      have hiff : (m : Fin N) < ⟨μ.val / 2, Nat.div_lt_of_lt_mul (by omega)⟩ ↔
          2 * m.val + 1 ≤ μ.val := by
        change m.val < μ.val / 2 ↔ 2 * m.val + 1 ≤ μ.val
        omega
      simp [majFlip, hiff]
    rw [hflip]
    simp [majPhase, hpar, majSite]
  · simp only [LinearMap.comp_apply, jwString_apply, QuantumInformation.pauliYOp_apply,
      lt_irrefl, ↓reduceIte]
    have hflip :
        QuantumInformation.bitFlip ⟨μ.val / 2, Nat.div_lt_of_lt_mul (by omega)⟩
          (fun m : Fin N ↦ if m < ⟨μ.val / 2, Nat.div_lt_of_lt_mul (by omega)⟩
            then !x m else x m) = majFlip μ x := by
      ext m
      have hlt_iff : (m : Fin N) < ⟨μ.val / 2, Nat.div_lt_of_lt_mul (by omega)⟩ ↔
          m.val < μ.val / 2 := Iff.rfl
      have heq_iff : (m = ⟨μ.val / 2, Nat.div_lt_of_lt_mul (by omega)⟩) ↔
          m.val = μ.val / 2 := Fin.ext_iff
      simp only [QuantumInformation.bitFlip_eval, hlt_iff, heq_iff]
      by_cases hm : m.val = μ.val / 2
      · have hm' : m = ⟨μ.val / 2, Nat.div_lt_of_lt_mul (by omega)⟩ := Fin.ext hm
        have hle : 2 * m.val + 1 ≤ μ.val := by omega
        simp only [majFlip, hle, ↓reduceIte]
        rw [hm']
        simp
      · have hiff : m.val < μ.val / 2 ↔ 2 * m.val + 1 ≤ μ.val := by omega
        simp [hm, majFlip, hiff]
    rw [hflip]
    simp [majPhase, hpar, majSite, mul_assoc]

private lemma majFlip_comm {N : ℕ} (μ ν : Fin (2 * N)) (x : Fin N → Bool) :
    majFlip μ (majFlip ν x) = majFlip ν (majFlip μ x) := by
  ext m
  by_cases h1 : 2 * m.val + 1 ≤ μ.val <;> by_cases h2 : 2 * m.val + 1 ≤ ν.val <;>
    simp [majFlip, h1, h2]

private lemma majFlip_self {N : ℕ} (μ : Fin (2 * N)) (x : Fin N → Bool) :
    majFlip μ (majFlip μ x) = x := by
  ext m
  by_cases h : 2 * m.val + 1 ≤ μ.val <;> simp [majFlip, h]

/-- Clifford square relation: every Majorana operator squares to the identity,
$\gamma_\mu^2 = \mathrm{id}$. -/
@[simp]
theorem maj_comp_self (N : ℕ) (μ : Fin (2 * N)) :
    maj N μ ∘ₗ maj N μ = LinearMap.id := by
  ext ψ x
  simp only [LinearMap.comp_apply, maj_apply_unified, majFlip_self, LinearMap.id_apply]
  by_cases hpar : μ.val % 2 = 0
  · have hle : ¬ (2 * (majSite μ).val + 1 ≤ μ.val) := by
      dsimp only [majSite]
      omega
    have hsite : majFlip μ x (majSite μ) = x (majSite μ) := by simp [majFlip, hle]
    rw [hsite]
    have hspin : (QuantumInformation.bitSpin (x (majSite μ)) : ℂ) *
        (QuantumInformation.bitSpin (x (majSite μ)) : ℂ) = 1 := by
      rw [← Complex.ofReal_mul, QuantumInformation.bitSpin_mul_self, Complex.ofReal_one]
    simp only [majPhase, hpar, ↓reduceIte]
    linear_combination ψ.ofLp x * hspin
  · have hle : 2 * (majSite μ).val + 1 ≤ μ.val := by
      dsimp only [majSite]
      omega
    have hsite : majFlip μ x (majSite μ) = !x (majSite μ) := by simp [majFlip, hle]
    rw [hsite, QuantumInformation.bitSpin_not, Complex.ofReal_neg]
    have hspin : (QuantumInformation.bitSpin (x (majSite μ)) : ℂ) *
        (QuantumInformation.bitSpin (x (majSite μ)) : ℂ) = 1 := by
      rw [← Complex.ofReal_mul, QuantumInformation.bitSpin_mul_self, Complex.ofReal_one]
    simp only [majPhase, hpar, ↓reduceIte]
    calc
      -Complex.I * (QuantumInformation.bitSpin (x (majSite μ)) : ℂ) *
          (-Complex.I * -(QuantumInformation.bitSpin (x (majSite μ)) : ℂ) * ψ.ofLp x)
        = (-Complex.I * Complex.I) *
            ((QuantumInformation.bitSpin (x (majSite μ)) : ℂ) *
              (QuantumInformation.bitSpin (x (majSite μ)) : ℂ)) * ψ.ofLp x := by ring
      _ = ψ.ofLp x := by rw [hspin]; simp

private lemma maj_comp_maj_of_lt {N : ℕ} {μ ν : Fin (2 * N)} (h : μ < ν) :
    maj N μ ∘ₗ maj N ν = -(maj N ν ∘ₗ maj N μ) := by
  ext ψ x
  simp only [LinearMap.comp_apply, maj_apply_unified, LinearMap.neg_apply, PiLp.neg_apply]
  have hlt : μ.val < ν.val := h
  have h1 : ¬ (2 * (majSite ν).val + 1 ≤ μ.val) := by
    dsimp only [majSite]
    omega
  have h2 : 2 * (majSite μ).val + 1 ≤ ν.val := by
    dsimp only [majSite]
    omega
  have hs1 : majFlip μ x (majSite ν) = x (majSite ν) := by simp [majFlip, h1]
  have hs2 : majFlip ν x (majSite μ) = !x (majSite μ) := by simp [majFlip, h2]
  rw [hs1, hs2, majFlip_comm μ ν x, QuantumInformation.bitSpin_not, Complex.ofReal_neg]
  ring

/-- Clifford anticommutation relation: distinct Majorana operators anticommute,
$\{\gamma_\mu, \gamma_\nu\} = 0$ for $\mu \ne \nu$. -/
theorem anticommutatorOp_maj_of_ne {N : ℕ} {μ ν : Fin (2 * N)} (h : μ ≠ ν) :
    QuantumInformation.anticommutatorOp (maj N μ) (maj N ν) = 0 := by
  rw [QuantumInformation.anticommutatorOp_def]
  rcases lt_trichotomy μ ν with hlt | heq | hgt
  · rw [maj_comp_maj_of_lt hlt, neg_add_cancel]
  · exact absurd heq h
  · rw [maj_comp_maj_of_lt hgt, add_neg_cancel]

private lemma jwString_comm_pauliZOp (N : ℕ) (j : Fin N) :
    jwString N j ∘ₗ QuantumInformation.pauliZOp j =
      QuantumInformation.pauliZOp j ∘ₗ jwString N j := by
  ext ψ x
  simp

private lemma jwString_comm_pauliYOp (N : ℕ) (j : Fin N) :
    jwString N j ∘ₗ QuantumInformation.pauliYOp j =
      QuantumInformation.pauliYOp j ∘ₗ jwString N j := by
  ext ψ x
  simp only [LinearMap.comp_apply, jwString_apply, QuantumInformation.pauliYOp_apply,
    lt_irrefl, ↓reduceIte]
  have harg : QuantumInformation.bitFlip j (fun m ↦ if m < j then !x m else x m) =
      (fun m ↦ if m < j then !(QuantumInformation.bitFlip j x m)
        else QuantumInformation.bitFlip j x m) := by
    ext m
    by_cases hm : m = j
    · subst hm
      simp [QuantumInformation.bitFlip_same]
    · simp [QuantumInformation.bitFlip_ne _ hm]
  rw [harg]

private lemma isSymmetric_comp_of_comm {H : Type*} [SeminormedAddCommGroup H]
    [InnerProductSpace ℂ H] {A B : H →ₗ[ℂ] H} (hA : A.IsSymmetric) (hB : B.IsSymmetric)
    (hcomm : A ∘ₗ B = B ∘ₗ A) : (A ∘ₗ B).IsSymmetric := by
  intro ψ φ
  rw [LinearMap.comp_apply, LinearMap.comp_apply, hA, hB, ← LinearMap.comp_apply, ← hcomm,
    LinearMap.comp_apply]

/-- Every Majorana operator `maj N μ` is symmetric (Hermitian) on `QubitSpace N`. -/
theorem isSymmetric_maj (N : ℕ) (μ : Fin (2 * N)) : (maj N μ).IsSymmetric := by
  rw [maj]
  split_ifs
  · exact isSymmetric_comp_of_comm (isSymmetric_jwString N _)
      (QuantumInformation.isSymmetric_pauliZOp _) (jwString_comm_pauliZOp N _)
  · exact isSymmetric_comp_of_comm (isSymmetric_jwString N _)
      (QuantumInformation.isSymmetric_pauliYOp _) (jwString_comm_pauliYOp N _)

/-- Pauli-$X_j$ expressed as a Majorana bilinear: $X_j = i a_j b_j$. -/
theorem pauliXOp_eq_maj (N : ℕ) (j : Fin N) :
    QuantumInformation.pauliXOp j =
      Complex.I •
        (maj N ⟨2 * j.val, by omega⟩ ∘ₗ maj N ⟨2 * j.val + 1, by omega⟩) := by
  ext ψ x
  have hpar0 : (2 * j.val) % 2 = 0 := by omega
  have hpar1 : (2 * j.val + 1) % 2 ≠ 0 := by omega
  have hs0 : majSite (⟨2 * j.val, by omega⟩ : Fin (2 * N)) = j :=
    Fin.ext (by dsimp only [majSite]; omega)
  have hs1 : majSite (⟨2 * j.val + 1, by omega⟩ : Fin (2 * N)) = j :=
    Fin.ext (by dsimp only [majSite]; omega)
  have hle : ¬ (2 * j.val + 1 ≤ 2 * j.val) := by omega
  have hflip : majFlip (⟨2 * j.val + 1, by omega⟩ : Fin (2 * N))
      (majFlip (⟨2 * j.val, by omega⟩ : Fin (2 * N)) x) =
      QuantumInformation.bitFlip j x := by
    ext m
    by_cases hm : m = j
    · subst hm
      have h0 : ¬ (2 * m.val + 1 ≤ 2 * m.val) := by omega
      simp [majFlip, h0]
    · have hiff1 : 2 * m.val + 1 ≤ 2 * j.val + 1 ↔ m.val < j.val := by omega
      have hiff0 : 2 * m.val + 1 ≤ 2 * j.val ↔ m.val < j.val := by omega
      by_cases hlt : m.val < j.val <;>
        simp [majFlip, QuantumInformation.bitFlip_eval, hm, hiff1, hiff0, hlt]
  have hspin : (QuantumInformation.bitSpin (x j) : ℂ) *
      (QuantumInformation.bitSpin (x j) : ℂ) = 1 := by
    rw [← Complex.ofReal_mul, QuantumInformation.bitSpin_mul_self, Complex.ofReal_one]
  rw [QuantumInformation.pauliXOp_apply, LinearMap.smul_apply, PiLp.smul_apply, smul_eq_mul,
    LinearMap.comp_apply, maj_apply_unified, maj_apply_unified]
  simp only [majPhase, hpar0, hpar1, hs0, hs1, ↓reduceIte]
  have hsite : majFlip (⟨2 * j.val, by omega⟩ : Fin (2 * N)) x j = x j := by
    simp [majFlip, hle]
  rw [hsite, hflip]
  calc
    ψ.ofLp (QuantumInformation.bitFlip j x)
      = (Complex.I * -Complex.I) *
          ((QuantumInformation.bitSpin (x j) : ℂ) *
            (QuantumInformation.bitSpin (x j) : ℂ)) *
          ψ.ofLp (QuantumInformation.bitFlip j x) := by rw [hspin]; simp
    _ = Complex.I * (1 * (QuantumInformation.bitSpin (x j) : ℂ) *
          (-Complex.I * (QuantumInformation.bitSpin (x j) : ℂ) *
            ψ.ofLp (QuantumInformation.bitFlip j x))) := by ring

/-- Nearest-neighbor Ising bond $Z_j Z_{j+1}$ for $j + 1 < N$ as a Majorana bilinear:
$Z_j Z_{j+1} = i b_j a_{j+1}$. -/
theorem pauliZOp_comp_pauliZOp_succ {N : ℕ} (j : Fin N) (hj : j.val + 1 < N) :
    QuantumInformation.pauliZOp j ∘ₗ QuantumInformation.pauliZOp ⟨j.val + 1, hj⟩ =
      Complex.I •
        (maj N ⟨2 * j.val + 1, by omega⟩ ∘ₗ maj N ⟨2 * (j.val + 1), by omega⟩) := by
  ext ψ x
  have hpar1 : (2 * j.val + 1) % 2 ≠ 0 := by omega
  have hpar0 : (2 * (j.val + 1)) % 2 = 0 := by omega
  have hs1 : majSite (⟨2 * j.val + 1, by omega⟩ : Fin (2 * N)) = j :=
    Fin.ext (by dsimp only [majSite]; omega)
  have hs0 : majSite (⟨2 * (j.val + 1), by omega⟩ : Fin (2 * N)) = ⟨j.val + 1, hj⟩ :=
    Fin.ext (by dsimp only [majSite]; omega)
  have hnotle : ¬ (2 * (j.val + 1) + 1 ≤ 2 * j.val + 1) := by omega
  have hflip : majFlip (⟨2 * (j.val + 1), by omega⟩ : Fin (2 * N))
      (majFlip (⟨2 * j.val + 1, by omega⟩ : Fin (2 * N)) x) = x := by
    ext m
    have hiff : 2 * m.val + 1 ≤ 2 * (j.val + 1) ↔ 2 * m.val + 1 ≤ 2 * j.val + 1 := by omega
    by_cases hm : 2 * m.val + 1 ≤ 2 * j.val + 1 <;> simp [majFlip, hiff, hm]
  have hsite : majFlip (⟨2 * j.val + 1, by omega⟩ : Fin (2 * N)) x ⟨j.val + 1, hj⟩ =
      x ⟨j.val + 1, hj⟩ := by
    simp [majFlip, hnotle]
  rw [LinearMap.comp_apply, QuantumInformation.pauliZOp_apply, QuantumInformation.pauliZOp_apply,
    LinearMap.smul_apply, PiLp.smul_apply, smul_eq_mul, LinearMap.comp_apply,
    maj_apply_unified, maj_apply_unified]
  simp only [majPhase, hpar1, hpar0, hs1, hs0, ↓reduceIte]
  rw [hsite, hflip]
  linear_combination
    (QuantumInformation.bitSpin (x j) : ℂ) *
      (QuantumInformation.bitSpin (x ⟨j.val + 1, hj⟩) : ℂ) * ψ.ofLp x * Complex.I_sq

/-- Boundary Ising bond $Z_{N-1} Z_0$ for $0 < N$ via global $X$-parity:
$Z_{N-1} Z_0 = - (P_X \circ (i b_{N-1} a_0))$. -/
theorem pauliZOp_last_comp_pauliZOp_zero {N : ℕ} (hN : 0 < N) :
    QuantumInformation.pauliZOp ⟨N - 1, Nat.sub_lt hN zero_lt_one⟩ ∘ₗ
        QuantumInformation.pauliZOp ⟨0, hN⟩ =
      -(globalParityX N ∘ₗ
        (Complex.I •
          (maj N ⟨2 * (N - 1) + 1, by omega⟩ ∘ₗ maj N ⟨0, by omega⟩))) := by
  rcases N with _ | k
  · omega
  simp only [Nat.add_sub_cancel]
  ext ψ x
  have hpar1 : (2 * k + 1) % 2 ≠ 0 := by omega
  have hpar0 : (0 : ℕ) % 2 = 0 := by omega
  have hs1 : majSite (⟨2 * k + 1, by omega⟩ : Fin (2 * (k + 1))) = ⟨k, by omega⟩ :=
    Fin.ext (by dsimp only [majSite]; omega)
  have hs0 : majSite (⟨0, by omega⟩ : Fin (2 * (k + 1))) = ⟨0, hN⟩ :=
    Fin.ext (by dsimp only [majSite])
  have hflip1 : majFlip (⟨2 * k + 1, by omega⟩ : Fin (2 * (k + 1))) (fun m ↦ !x m) = x := by
    ext m
    have hm : 2 * m.val + 1 ≤ 2 * k + 1 := by omega
    simp [majFlip, hm]
  have hflip0 : majFlip (⟨0, by omega⟩ : Fin (2 * (k + 1))) x = x := by
    ext m
    have hm : ¬ (2 * m.val + 1 ≤ 0) := by omega
    simp [majFlip, hm]
  rw [LinearMap.comp_apply, QuantumInformation.pauliZOp_apply, QuantumInformation.pauliZOp_apply,
    LinearMap.neg_apply, PiLp.neg_apply, LinearMap.comp_apply, globalParityX_apply,
    LinearMap.smul_apply, PiLp.smul_apply, smul_eq_mul, LinearMap.comp_apply,
    maj_apply_unified, maj_apply_unified]
  simp only [majPhase, hpar1, hpar0, hs1, hs0, ↓reduceIte]
  rw [hflip1, hflip0]
  simp only [QuantumInformation.bitSpin_not, Complex.ofReal_neg]
  linear_combination
    (QuantumInformation.bitSpin (x ⟨k, by omega⟩) : ℂ) *
      (QuantumInformation.bitSpin (x ⟨0, hN⟩) : ℂ) * ψ.ofLp x * Complex.I_sq

/-- Boundary Ising bond $Z_{N-1} Z_0$ for $0 < N$ in ordered form:
$Z_{N-1} Z_0 = P_X \circ (i a_0 b_{N-1})$. -/
theorem pauliZOp_last_comp_pauliZOp_zero_eq {N : ℕ} (hN : 0 < N) :
    QuantumInformation.pauliZOp ⟨N - 1, Nat.sub_lt hN zero_lt_one⟩ ∘ₗ
        QuantumInformation.pauliZOp ⟨0, hN⟩ =
      globalParityX N ∘ₗ
        (Complex.I •
          (maj N ⟨0, by omega⟩ ∘ₗ maj N ⟨2 * (N - 1) + 1, by omega⟩)) := by
  have hbase := pauliZOp_last_comp_pauliZOp_zero hN
  rcases N with _ | k
  · omega
  simp only [Nat.add_sub_cancel] at hbase ⊢
  have hne : (⟨2 * k + 1, by omega⟩ : Fin (2 * (k + 1))) ≠ ⟨0, by omega⟩ := by
    intro h
    have hv := congrArg Fin.val h
    dsimp at hv
    omega
  have hanti := anticommutatorOp_maj_of_ne hne
  rw [QuantumInformation.anticommutatorOp_def, add_eq_zero_iff_eq_neg] at hanti
  rw [hbase, hanti, smul_neg, LinearMap.comp_neg, neg_neg]

end GlobalParityAndJordanWigner

section InitialCovariance

/-- Initial $2N \times 2N$ real skew-symmetric Majorana covariance matrix $\Omega_0$ of
$|+\rangle^{\otimes N}$, with $\Omega_{2j, 2j+1} = 1$ and $\Omega_{2j+1, 2j} = -1$. -/
def initCovMat (N : ℕ) : Matrix (Fin (2 * N)) (Fin (2 * N)) ℝ :=
  Matrix.of fun α β ↦
    if α.val % 2 = 0 ∧ β.val = α.val + 1 then 1
    else if β.val % 2 = 0 ∧ α.val = β.val + 1 then -1
    else 0

/-- Entrywise expansion of `initCovMat N`. -/
lemma initCovMat_apply (N : ℕ) (α β : Fin (2 * N)) :
    initCovMat N α β =
      if α.val % 2 = 0 ∧ β.val = α.val + 1 then 1
      else if β.val % 2 = 0 ∧ α.val = β.val + 1 then -1
      else 0 :=
  rfl

/-- Diagonal entries of `initCovMat N` vanish. -/
@[simp]
lemma initCovMat_diag (N : ℕ) (α : Fin (2 * N)) : initCovMat N α α = 0 := by
  simp [initCovMat]

/-- `initCovMat N` is skew-symmetric: $\Omega_0^T = -\Omega_0$. -/
lemma initCovMat_transpose (N : ℕ) : (initCovMat N)ᵀ = -initCovMat N := by
  ext α β
  rw [Matrix.transpose_apply, Matrix.neg_apply, initCovMat_apply, initCovMat_apply]
  split_ifs with h1 h2
  · exfalso; have := h1.2; have := h2.2; omega
  · norm_num
  · norm_num
  · norm_num

/-- Squaring `initCovMat N` gives minus the identity: $\Omega_0^2 = -I$. -/
lemma initCovMat_mul_self (N : ℕ) : initCovMat N * initCovMat N = -1 := by
  ext α γ
  rw [Matrix.mul_apply, Matrix.neg_apply, Matrix.one_apply]
  by_cases hpar : α.val % 2 = 0
  · let partner : Fin (2 * N) := ⟨α.val + 1, by omega⟩
    have hsum : (∑ β : Fin (2 * N), initCovMat N α β * initCovMat N β γ) =
        initCovMat N α partner * initCovMat N partner γ := by
      refine Finset.sum_eq_single partner (fun β _ hne ↦ ?_) (by simp)
      have hne' : β.val ≠ α.val + 1 := fun hv ↦ hne (Fin.ext hv)
      have h1 : ¬ (α.val % 2 = 0 ∧ β.val = α.val + 1) := fun h ↦ hne' h.2
      have h2 : ¬ (β.val % 2 = 0 ∧ α.val = β.val + 1) := by omega
      simp [initCovMat, h1, h2]
    rw [hsum]
    have hαp : initCovMat N α partner = 1 := by simp [initCovMat, partner, hpar]
    rw [hαp, one_mul]
    by_cases hαγ : α = γ
    · subst hαγ
      have hnot : ¬ (partner.val % 2 = 0 ∧ α.val = partner.val + 1) := by
        dsimp [partner]; omega
      have hyes : α.val % 2 = 0 ∧ partner.val = α.val + 1 := ⟨hpar, rfl⟩
      rw [initCovMat_apply, ite_eq_right_iff.mpr (fun h ↦ (hnot h).elim),
        ite_eq_left_iff.mpr (fun h ↦ (h hyes).elim)]
      simp
    · have hne : α.val ≠ γ.val := fun hv ↦ hαγ (Fin.ext hv)
      have h1 : ¬ (partner.val % 2 = 0 ∧ γ.val = partner.val + 1) := by
        dsimp [partner]; omega
      have h2 : ¬ (γ.val % 2 = 0 ∧ partner.val = γ.val + 1) := by
        dsimp [partner]; omega
      simp [initCovMat, h1, h2, hαγ]
  · let partner : Fin (2 * N) := ⟨α.val - 1, by omega⟩
    have hsum : (∑ β : Fin (2 * N), initCovMat N α β * initCovMat N β γ) =
        initCovMat N α partner * initCovMat N partner γ := by
      refine Finset.sum_eq_single partner (fun β _ hne ↦ ?_) (by simp)
      have hne' : β.val ≠ α.val - 1 := fun hv ↦ hne (Fin.ext hv)
      have h1 : ¬ (α.val % 2 = 0 ∧ β.val = α.val + 1) := by omega
      have h2 : ¬ (β.val % 2 = 0 ∧ α.val = β.val + 1) := by omega
      simp [initCovMat, h1, h2]
    rw [hsum]
    have hnot : ¬ (α.val % 2 = 0 ∧ partner.val = α.val + 1) := by omega
    have hyes : partner.val % 2 = 0 ∧ α.val = partner.val + 1 := by
      dsimp [partner]; omega
    have hαp : initCovMat N α partner = -1 := by
      rw [initCovMat_apply, ite_eq_right_iff.mpr (fun h ↦ (hnot h).elim),
        ite_eq_left_iff.mpr (fun h ↦ (h hyes).elim)]
    rw [hαp]
    by_cases hαγ : α = γ
    · subst hαγ
      have hpγ : initCovMat N partner α = 1 := by simp [initCovMat, hyes.1, hyes.2]
      simp [hpγ]
    · have hne : α.val ≠ γ.val := fun hv ↦ hαγ (Fin.ext hv)
      have h1 : ¬ (partner.val % 2 = 0 ∧ γ.val = partner.val + 1) := by
        dsimp [partner]; omega
      have h2 : ¬ (γ.val % 2 = 0 ∧ partner.val = γ.val + 1) := by
        dsimp [partner]; omega
      simp [initCovMat, h1, h2, hαγ]

private def siteFlipEquiv {N : ℕ} (j : Fin N) : Equiv.Perm (Fin N → Bool) :=
  Function.Involutive.toPerm (QuantumInformation.bitFlip j) (QuantumInformation.bitFlip_bitFlip j)

@[simp]
private lemma siteFlipEquiv_apply {N : ℕ} (j : Fin N) (x : Fin N → Bool) :
    siteFlipEquiv j x = QuantumInformation.bitFlip j x :=
  rfl

private lemma majFlip_siteFlip_of_ne {N : ℕ} (α : Fin (2 * N)) {j k : Fin N} (hjk : j ≠ k)
    (x : Fin N → Bool) :
    majFlip α (QuantumInformation.bitFlip j x) k = majFlip α x k := by
  by_cases h : 2 * k.val + 1 ≤ α.val <;>
    simp [majFlip, QuantumInformation.bitFlip_eval, h, hjk.symm]

/-- Full Majorana quadratic inner product on $|+\rangle^{\otimes N}$ including the diagonal. -/
lemma plusState_inner_I_maj_mul_maj_eq (N : ℕ) (α β : Fin (2 * N)) :
    ⟪plusState N, (Complex.I • (maj N α ∘ₗ maj N β)) (plusState N)⟫_ℂ =
      if α = β then Complex.I else (initCovMat N α β : ℂ) := by
  by_cases hαβ : α = β
  · subst hαβ
    simp only [↓reduceIte, maj_comp_self, LinearMap.smul_apply, LinearMap.id_apply,
      inner_smul_right, (isNormalizedState_plusState N).inner_self_eq_one, mul_one]
  · simp only [hαβ, ↓reduceIte]
    by_cases hsite : majSite α = majSite β
    · set j : Fin N := majSite α with hj_def
      have hj : j.val = α.val / 2 := rfl
      have hval : α.val / 2 = β.val / 2 := congrArg Fin.val hsite
      have hneval : α.val ≠ β.val := fun h ↦ hαβ (Fin.ext h)
      have hj0 : 2 * j.val < 2 * N := by have h := j.isLt; omega
      have hj1 : 2 * j.val + 1 < 2 * N := by have h := j.isLt; omega
      by_cases hpar : α.val % 2 = 0
      · have hαeq : α = ⟨2 * j.val, hj0⟩ := Fin.ext (by dsimp only; omega)
        have hβeq : β = ⟨2 * j.val + 1, hj1⟩ := Fin.ext (by dsimp only; omega)
        have hcov : initCovMat N α β = 1 := by
          simp [initCovMat, hpar, show β.val = α.val + 1 by omega]
        have hpauli : Complex.I • (maj N α ∘ₗ maj N β) =
            QuantumInformation.pauliXOp j := by
          rw [hαeq, hβeq]
          exact (pauliXOp_eq_maj N j).symm
        rw [hcov, Complex.ofReal_one, hpauli, pauliXOp_plusState,
          (isNormalizedState_plusState N).inner_self_eq_one]
      · have hαeq : α = ⟨2 * j.val + 1, hj1⟩ := Fin.ext (by dsimp only; omega)
        have hβeq : β = ⟨2 * j.val, hj0⟩ := Fin.ext (by dsimp only; omega)
        have hnot : ¬ (α.val % 2 = 0 ∧ β.val = α.val + 1) := by omega
        have hyes : β.val % 2 = 0 ∧ α.val = β.val + 1 := by omega
        have hcov : initCovMat N α β = -1 := by
          rw [initCovMat_apply, ite_eq_right_iff.mpr (fun h ↦ (hnot h).elim),
            ite_eq_left_iff.mpr (fun h ↦ (h hyes).elim)]
        have hanti := anticommutatorOp_maj_of_ne hαβ
        rw [QuantumInformation.anticommutatorOp_def, add_eq_zero_iff_eq_neg] at hanti
        have hpauli : Complex.I • (maj N β ∘ₗ maj N α) =
            QuantumInformation.pauliXOp j := by
          rw [hβeq, hαeq]
          exact (pauliXOp_eq_maj N j).symm
        rw [hcov, Complex.ofReal_neg, Complex.ofReal_one, hanti, smul_neg, LinearMap.neg_apply,
          inner_neg_right, hpauli, pauliXOp_plusState,
          (isNormalizedState_plusState N).inner_self_eq_one]
    · have hval : α.val / 2 ≠ β.val / 2 := fun h ↦ hsite (Fin.ext h)
      have h1 : ¬ (α.val % 2 = 0 ∧ β.val = α.val + 1) := by omega
      have h2 : ¬ (β.val % 2 = 0 ∧ α.val = β.val + 1) := by omega
      have hcov : initCovMat N α β = 0 := by
        simp [initCovMat, h1, h2]
      rw [hcov, Complex.ofReal_zero]
      simp only [PiLp.inner_apply, LinearMap.smul_apply, PiLp.smul_apply, smul_eq_mul,
        LinearMap.comp_apply, maj_apply_unified, RCLike.inner_apply]
      set f : (Fin N → Bool) → ℂ := fun x ↦
        (Complex.I * (majPhase α * (QuantumInformation.bitSpin (x (majSite α)) : ℂ) *
          (majPhase β * (QuantumInformation.bitSpin (majFlip α x (majSite β)) : ℂ) *
            (plusState N).ofLp (majFlip β (majFlip α x))))) *
          starRingEnd ℂ ((plusState N).ofLp x)
      have hfneg : ∀ x, f (siteFlipEquiv (majSite α) x) = -f x := by
        intro x
        simp only [f, siteFlipEquiv_apply, QuantumInformation.bitFlip_same,
          QuantumInformation.bitSpin_not, Complex.ofReal_neg, majFlip_siteFlip_of_ne α hsite x,
          plusState_apply]
        ring
      have hsum1 : ∑ x : Fin N → Bool, f (siteFlipEquiv (majSite α) x) =
          ∑ x : Fin N → Bool, f x :=
        Equiv.sum_comp (siteFlipEquiv (majSite α)) f
      have hsum2 : ∑ x : Fin N → Bool, f (siteFlipEquiv (majSite α) x) =
          -(∑ x : Fin N → Bool, f x) := by
        simp_rw [hfneg, Finset.sum_neg_distrib]
      have h2s : (2 : ℂ) * (∑ x : Fin N → Bool, f x) = 0 := by
        linear_combination hsum1.symm.trans hsum2
      have hzero : ∑ x : Fin N → Bool, f x = 0 :=
        (mul_eq_zero.mp h2s).resolve_left (by norm_num)
      exact hzero

/-- Initial covariance identity in $|+\rangle^{\otimes N}$ for distinct Majoranas:
$\langle +^{\otimes N}, i \gamma_\alpha \gamma_\beta +^{\otimes N} \rangle =
(\Omega_0)_{\alpha\beta}$ for all $\alpha \ne \beta$. -/
theorem plusState_inner_I_maj_mul_maj (N : ℕ) {α β : Fin (2 * N)} (hαβ : α ≠ β) :
    ⟪plusState N, (Complex.I • (maj N α ∘ₗ maj N β)) (plusState N)⟫_ℂ =
      (initCovMat N α β : ℂ) := by
  rw [plusState_inner_I_maj_mul_maj_eq]
  simp [hαβ]

/-- Real expectation value of $i \gamma_\alpha \gamma_\beta$ in $|+\rangle^{\otimes N}$ equals
$(\Omega_0)_{\alpha\beta}$ for all $\alpha, \beta \in \mathrm{Fin}(2N)$. -/
theorem expectationValue_I_maj_mul_maj_plusState (N : ℕ) (α β : Fin (2 * N)) :
    QuantumInformation.expectationValue (Complex.I • (maj N α ∘ₗ maj N β)) (plusState N) =
      initCovMat N α β := by
  rw [QuantumInformation.expectationValue_eq_re_complexExpectation,
    QuantumInformation.complexExpectation_apply, plusState_inner_I_maj_mul_maj_eq]
  by_cases hαβ : α = β
  · subst hαβ
    simp
  · simp [hαβ]

end InitialCovariance

end Papers.arxiv_2606_29687
