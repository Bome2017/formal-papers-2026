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

public import Papers.arxiv_2606_29687.FourierDiagonalization
public import Papers.arxiv_2606_29687.QSPCharacterization

import Mathlib.Tactic.LinearCombination

/-!
# Main Theorems: Resolution of the Farhi–Goldstone–Gutmann Conjecture on the Ring of Disagrees

This module establishes the main results of Kol, Ben-Shahar, Sulimany, and Englund
(`arXiv:2606.29687v1`) under the standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`):

1. **Ring Hamiltonian spectrum and true MaxCut (`\label{sec:review}`)**: the Ring of Disagrees
   Ising Hamiltonian `ringHamiltonian N` has expectation range $[-N, N]$ on normalized states,
   with maximum $N$ attained by $|0\dots 0\rangle$ and (for even $N$) ground energy $-N$ and
   maximum cut $C_{\max} = N$ attained by the alternating state `ket (altBitstring N)`.
2. **Simultaneous steering (`\label{eq:gap}`) and FGG conjecture (`\label{conj:main}`,
   `\label{eq:qaoa-ring-ratio}`, `\label{sec:approach}`)**: for all $N, p \in \mathbb{N}$ with
   $2p + 2 \le N$, optimal angles exist simultaneously steering all $p$ critical modes to zero
   residual energy, so `ringResidualEnergy N` has exact minimum `1 / (2 * p + 2)`
   (`ringResidualEnergy_isLeast`) and `ringApproxRatio N` (equivalently normalized by the true
   MaxCut optimum $C_{\max}$ when $2 \mid N$, `fgg_conjecture`) has exact maximum
   `(2 * p + 1) / (2 * p + 2)`.
3. **Intended-domain non-vacuity and $N = 2, p = 1$ benchmark**: explicit joint satisfiability
   at $(N = 4, p = 1)$ with $(\gamma_0, \beta_0) = (\pi/8, -\pi/8)$ and closed-form evaluation
   at $(N = 2, p = 1)$.

## Main declarations

- `Papers.«arxiv-2606.29687».ringHamiltonian_isLeast`,
  `Papers.«arxiv-2606.29687».ringHamiltonian_isGreatest`,
  `Papers.«arxiv-2606.29687».ringCutOp_isGreatest`: spectral extrema and $C_{\max} = N$ for even
  $N$.
- `Papers.«arxiv-2606.29687».exists_angles_steering`: simultaneous zeroing of all $p$ critical
  modes (`\label{eq:gap}`).
- `Papers.«arxiv-2606.29687».ringResidualEnergy_eq_opt_iff_steering`,
  `Papers.«arxiv-2606.29687».ringResidualEnergy_attained`,
  `Papers.«arxiv-2606.29687».ringResidualEnergy_isLeast`: attainment and optimality of
  $\varepsilon^{\mathrm{res}}_p = 1/(2p + 2)$.
- `Papers.«arxiv-2606.29687».ringApproxRatio_le`,
  `Papers.«arxiv-2606.29687».ringApproxRatio_attained`,
  `Papers.«arxiv-2606.29687».ringApproxRatio_isGreatest`,
  `Papers.«arxiv-2606.29687».fgg_conjecture`: resolution of the FGG conjecture
  $r_p^\ast = (2p + 1)/(2p + 2)$ for even $N$ with $2p + 2 \le N$.
- `Papers.«arxiv-2606.29687».fgg_nonvacuity_four_one`,
  `Papers.«arxiv-2606.29687».ringResidualEnergy_two_one`: concrete witness and small-$N$ check.

## Source correspondence

- `FGGring.tex` (`arXiv:2606.29687v1`):
  - `\label{sec:review}`: `ringHamiltonian_isLeast`, `ringHamiltonian_isGreatest`,
    `ringCutOp_isGreatest`.
  - `\label{eq:gap}`: `exists_angles_steering`, `ringResidualEnergy_eq_opt_iff_steering`.
  - `\label{sec:approach}` (`residualEnergy_isLeast`, `residualEnergy_attained`),
    `\label{conj:main}`, `\label{eq:qaoa-ring-ratio}`: `ringResidualEnergy_attained`,
    `ringResidualEnergy_isLeast`, `ringApproxRatio_isGreatest`, `fgg_conjecture`.

## Formalization notes

See `README.md#formalization-notes` for sign and ordering discrepancies in intermediate equations
(Eqs. (8), (10), (12), (27), and (28)).
-/

public section

namespace Papers.arxiv_2606_29687

open Matrix
open scoped BigOperators

section RingSpectrumAndMaxCut

/-- Lower bound $-N \le \langle H_C \rangle_\psi$ on normalized states. -/
theorem le_expectationValue_ringHamiltonian {N : ℕ}
    {ψ : QuantumInformation.QubitSpace N} (hψ : QuantumInformation.IsNormalizedState ψ) :
    -(N : ℝ) ≤ QuantumInformation.expectationValue (ringHamiltonian N) ψ := by
  rw [ringHamiltonian_def]
  exact QuantumInformation.le_expectationValue_diagBasisOp (neg_natCast_le_ringCost N) hψ

/-- Upper bound $\langle H_C \rangle_\psi \le N$ on normalized states. -/
theorem expectationValue_ringHamiltonian_le {N : ℕ}
    {ψ : QuantumInformation.QubitSpace N} (hψ : QuantumInformation.IsNormalizedState ψ) :
    QuantumInformation.expectationValue (ringHamiltonian N) ψ ≤ N := by
  rw [ringHamiltonian_def]
  exact QuantumInformation.expectationValue_diagBasisOp_le (ringCost_le_natCast N) hψ

/-- For even $N$, the alternating configuration attains the ground energy $-N$. -/
lemma expectationValue_ringHamiltonian_ket_altBitstring {N : ℕ} (hN : 2 ∣ N) :
    QuantumInformation.expectationValue (ringHamiltonian N)
        (QuantumInformation.ket (altBitstring N)) =
      -(N : ℝ) := by
  rw [ringHamiltonian_def, QuantumInformation.expectationValue_diagBasisOp_ket,
    ringCost_altBitstring hN]

/-- The ferromagnetic all-false configuration has cost $+N$. -/
lemma ringCost_const_false (N : ℕ) : ringCost N (fun _ ↦ false) = N := by
  rw [ringCost_def]
  simp

/-- The ferromagnetic all-false state attains energy $+N$. -/
lemma expectationValue_ringHamiltonian_ket_allFalse (N : ℕ) :
    QuantumInformation.expectationValue (ringHamiltonian N)
        (QuantumInformation.ket (fun _ ↦ false)) =
      N := by
  rw [ringHamiltonian_def, QuantumInformation.expectationValue_diagBasisOp_ket,
    ringCost_const_false]

/-- For even $N$, the minimum normalized expectation of `ringHamiltonian N` is $-N$. -/
theorem ringHamiltonian_isLeast {N : ℕ} (hN : 2 ∣ N) :
    IsLeast
      {e : ℝ | ∃ ψ : QuantumInformation.QubitSpace N,
        QuantumInformation.IsNormalizedState ψ ∧
          QuantumInformation.expectationValue (ringHamiltonian N) ψ = e}
      (-(N : ℝ)) := by
  refine ⟨⟨QuantumInformation.ket (altBitstring N),
      QuantumInformation.isNormalizedState_ket (altBitstring N),
      expectationValue_ringHamiltonian_ket_altBitstring hN⟩, ?_⟩
  rintro _ ⟨ψ, hψ, rfl⟩
  exact le_expectationValue_ringHamiltonian hψ

/-- For every $N$, the maximum normalized expectation of `ringHamiltonian N` is $+N$. -/
theorem ringHamiltonian_isGreatest (N : ℕ) :
    IsGreatest
      {e : ℝ | ∃ ψ : QuantumInformation.QubitSpace N,
        QuantumInformation.IsNormalizedState ψ ∧
          QuantumInformation.expectationValue (ringHamiltonian N) ψ = e}
      (N : ℝ) := by
  refine ⟨⟨QuantumInformation.ket (fun _ ↦ false),
      QuantumInformation.isNormalizedState_ket (fun _ ↦ false),
      expectationValue_ringHamiltonian_ket_allFalse N⟩, ?_⟩
  rintro _ ⟨ψ, hψ, rfl⟩
  exact expectationValue_ringHamiltonian_le hψ

/-- Upper bound $\langle C \rangle_\psi \le N$ on normalized states. -/
theorem expectationValue_ringCutOp_le {N : ℕ}
    {ψ : QuantumInformation.QubitSpace N} (hψ : QuantumInformation.IsNormalizedState ψ) :
    QuantumInformation.expectationValue (ringCutOp N) ψ ≤ N := by
  rw [ringCutOp_eq_diagBasisOp]
  refine QuantumInformation.expectationValue_diagBasisOp_le (fun x ↦ ?_) hψ
  linarith [neg_natCast_le_ringCost N x]

/-- For even $N$, the unfrustrated MaxCut optimum $C_{\max}$ of `ringCutOp N` equals $N$. -/
theorem ringCutOp_isGreatest {N : ℕ} (hN : 2 ∣ N) :
    IsGreatest
      {c : ℝ | ∃ ψ : QuantumInformation.QubitSpace N,
        QuantumInformation.IsNormalizedState ψ ∧
          QuantumInformation.expectationValue (ringCutOp N) ψ = c}
      (N : ℝ) := by
  refine ⟨⟨QuantumInformation.ket (altBitstring N),
      QuantumInformation.isNormalizedState_ket (altBitstring N),
      expectationValue_ringCutOp_ket_altBitstring hN⟩, ?_⟩
  rintro _ ⟨ψ, hψ, rfl⟩
  exact expectationValue_ringCutOp_le hψ

end RingSpectrumAndMaxCut

section FGGConjectureMainTheorems

/-- **Simultaneous Critical-Mode Steering** (`\label{eq:gap}`): for every depth $p \in \mathbb{N}$,
there exist QAOA parameters $(\gamma, \beta)$ simultaneously driving every critical mode
$k_\ell = (\ell + 1)\pi / (p + 1)$ to zero residual energy. -/
theorem exists_angles_steering (p : ℕ) :
    ∃ γ β : Fin p → ℝ,
      ∀ ℓ : Fin p, modeResidual (((ℓ : ℝ) + 1) * Real.pi / (p + 1 : ℝ)) γ β = 0 := by
  obtain ⟨R, hRT⟩ := exists_isClassLPair_targetT p
  obtain ⟨γ, β, hres⟩ := exists_angles_of_isClassLPair hRT
  refine ⟨γ, β, fun ℓ ↦ ?_⟩
  have hev : (targetT p).eval (Complex.exp (Complex.I *
      ((((ℓ : ℝ) + 1) * Real.pi / (p + 1 : ℝ) : ℝ) : ℂ))) = 0 := by
    simpa only [Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_add, Complex.ofReal_one]
      using eval_targetT_criticalNode p ℓ
  rw [hres, hev, norm_zero, sq, mul_zero, mul_zero]

/-- Exact optimality criterion for $2p + 2 \le N$: the QAOA residual energy equals $1/(2p + 2)$
if and only if every critical mode vanishes at $(-\gamma, \beta)$. -/
theorem ringResidualEnergy_eq_opt_iff_steering {N p : ℕ} (hN : 2 * p + 2 ≤ N)
    (γ β : Fin p → ℝ) :
    ringResidualEnergy N γ β = 1 / (2 * (p : ℝ) + 2) ↔
      ∀ ℓ : Fin p, modeResidual (((ℓ : ℝ) + 1) * Real.pi / (p + 1 : ℝ)) (-γ) β = 0 := by
  constructor
  · intro heq
    rw [ringResidualEnergy_eq_decomp hN] at heq
    have hmul : (1 / (2 * (p : ℝ) + 2)) *
        ∑ ℓ : Fin p, modeResidual (((ℓ : ℝ) + 1) * Real.pi / (p + 1 : ℝ)) (-γ) β = 0 := by
      linarith
    have hc : (1 / (2 * (p : ℝ) + 2)) ≠ 0 := by positivity
    have hsum : ∑ ℓ : Fin p, modeResidual (((ℓ : ℝ) + 1) * Real.pi / (p + 1 : ℝ)) (-γ) β = 0 :=
      (mul_eq_zero.mp hmul).resolve_left hc
    exact fun ℓ ↦ (Finset.sum_eq_zero_iff_of_nonneg fun ℓ' _ ↦
      modeResidual_nonneg _ _ _).mp hsum ℓ (Finset.mem_univ ℓ)
  · intro hzero
    simpa using ringResidualEnergy_eq_opt_of_modeResidual_zero hN (γ := -γ) (β := β) hzero

/-- **Attainability of Optimal Residual Energy** (`residualEnergy_attained`): for every $N, p$ with
$2p + 2 \le N$, there exist depth-$p$ QAOA angles attaining $\varepsilon^{\mathrm{res}}_p =
1/(2p + 2)$. -/
theorem ringResidualEnergy_attained {N p : ℕ} (hP : 2 * p + 2 ≤ N) :
    ∃ γ β : Fin p → ℝ, ringResidualEnergy N γ β = 1 / (2 * (p : ℝ) + 2) := by
  obtain ⟨γ, β, hzero⟩ := exists_angles_steering p
  exact ⟨-γ, β, ringResidualEnergy_eq_opt_of_modeResidual_zero hP hzero⟩

/-- **Exact Minimum Residual Energy** (`residualEnergy_isLeast` of `\label{sec:approach}`):
for $2p + 2 \le N$, $1 / (2p + 2)$ is the exact least value of `ringResidualEnergy N γ β`. -/
theorem ringResidualEnergy_isLeast {N p : ℕ} (hP : 2 * p + 2 ≤ N) :
    IsLeast
      {e : ℝ | ∃ γ β : Fin p → ℝ, ringResidualEnergy N γ β = e}
      (1 / (2 * (p : ℝ) + 2)) := by
  refine ⟨?_, ?_⟩
  · obtain ⟨γ, β, hopt⟩ := ringResidualEnergy_attained hP
    exact ⟨γ, β, hopt⟩
  · rintro _ ⟨γ, β, rfl⟩
    exact ringResidualEnergy_lower_bound hP γ β

/-- Universal approximation-ratio upper bound $r_p(\gamma, \beta) \le (2p + 1)/(2p + 2)$ for
$2p + 2 \le N$. -/
theorem ringApproxRatio_le {N p : ℕ} (hP : 2 * p + 2 ≤ N) (γ β : Fin p → ℝ) :
    ringApproxRatio N γ β ≤ (2 * (p : ℝ) + 1) / (2 * (p : ℝ) + 2) := by
  rw [ringApproxRatio_eq_one_sub]
  have hlow := ringResidualEnergy_lower_bound hP γ β
  have hp2 : (2 * (p : ℝ) + 2) ≠ 0 := by positivity
  have hsub : 1 - 1 / (2 * (p : ℝ) + 2) = (2 * (p : ℝ) + 1) / (2 * (p : ℝ) + 2) := by
    field_simp [hp2]; ring
  linarith

/-- Attainability of the optimal approximation ratio $(2p + 1)/(2p + 2)$ for $2p + 2 \le N$. -/
theorem ringApproxRatio_attained {N p : ℕ} (hP : 2 * p + 2 ≤ N) :
    ∃ γ β : Fin p → ℝ, ringApproxRatio N γ β = (2 * (p : ℝ) + 1) / (2 * (p : ℝ) + 2) := by
  obtain ⟨γ, β, hopt⟩ := ringResidualEnergy_attained hP
  refine ⟨γ, β, ?_⟩
  rw [ringApproxRatio_eq_one_sub, hopt]
  have hp2 : (2 * (p : ℝ) + 2) ≠ 0 := by positivity
  field_simp [hp2]; ring

/-- Optimal approximation ratio $(2p + 1)/(2p + 2)$ for `ringApproxRatio N` when $2p + 2 \le N$. -/
theorem ringApproxRatio_isGreatest {N p : ℕ} (hP : 2 * p + 2 ≤ N) :
    IsGreatest
      {r : ℝ | ∃ γ β : Fin p → ℝ, ringApproxRatio N γ β = r}
      ((2 * (p : ℝ) + 1) / (2 * (p : ℝ) + 2)) := by
  refine ⟨?_, ?_⟩
  · obtain ⟨γ, β, hopt⟩ := ringApproxRatio_attained hP
    exact ⟨γ, β, hopt⟩
  · rintro _ ⟨γ, β, rfl⟩
    exact ringApproxRatio_le hP γ β

/-- **Farhi–Goldstone–Gutmann Conjecture** (`\label{conj:main}`, `\label{eq:qaoa-ring-ratio}`):
for even ring size $N$ with $2p + 2 \le N$ and true MaxCut optimum $C_{\max}$ of `ringCutOp N`,
the depth-$p$ QAOA approximation ratio $\langle C \rangle / C_{\max}$ achieves exact maximum
$(2p + 1)/(2p + 2)$. -/
theorem fgg_conjecture {N p : ℕ} (hN_even : 2 ∣ N) (hP : 2 * p + 2 ≤ N)
    {Cmax : ℝ}
    (hCmax : IsGreatest
      {c : ℝ | ∃ ψ : QuantumInformation.QubitSpace N,
        QuantumInformation.IsNormalizedState ψ ∧
          QuantumInformation.expectationValue (ringCutOp N) ψ = c}
      Cmax) :
    IsGreatest
      {r : ℝ | ∃ γ β : Fin p → ℝ,
        QuantumInformation.expectationValue (ringCutOp N)
          (QuantumInformation.qaoaState (ringCost N) γ β (plusState N)) / Cmax = r}
      ((2 * (p : ℝ) + 1) / (2 * (p : ℝ) + 2)) := by
  have hC_eq : Cmax = N := hCmax.unique (ringCutOp_isGreatest hN_even)
  subst hC_eq
  simpa only [ringApproxRatio_def] using ringApproxRatio_isGreatest hP

end FGGConjectureMainTheorems

section NonVacuityAndSmallBenchmark

/-- Closed-form per-mode residual at the critical mode $k = \pi / 2$ for depth $p = 1$. -/
lemma modeResidual_pi_div_two {γ β : Fin 1 → ℝ} :
    modeResidual (Real.pi / 2) (-γ) β = 1 + Real.sin (4 * γ 0) * Real.sin (4 * β 0) := by
  have hcos_pi2 : Real.cos (Real.pi / 2) = 0 := Real.cos_pi_div_two
  have hsin_pi2 : Real.sin (Real.pi / 2) = 1 := Real.sin_pi_div_two
  have hb : costAxis (Real.pi / 2) = vec3 (-1) 0 0 := by
    rw [costAxis_def, hsin_pi2, hcos_pi2]
  have hneg0 : (-γ) (Fin.last 0) = -γ 0 := rfl
  have hb0 : β (Fin.last 0) = β 0 := rfl
  have hstep1 :
      rodriguesMat (costAxis (Real.pi / 2)) (4 * (-γ) (Fin.last 0)) *ᵥ zHat =
        vec3 0 (-Real.sin (4 * γ 0)) (Real.cos (4 * γ 0)) := by
    have hdot0 : vec3 (-1) 0 0 ⬝ᵥ zHat = 0 := by simp [dotProduct, Fin.sum_univ_three]
    have hcross0 : vec3 (-1) 0 0 ⨯₃ zHat = vec3 0 1 0 := by
      rw [cross_apply]
      ext i; fin_cases i <;> simp
    rw [hneg0, hb, rodriguesMat_mulVec, hdot0, mul_zero, zero_smul, add_zero, hcross0]
    have h4g : 4 * (-γ 0) = -(4 * γ 0) := by ring
    rw [h4g, Real.cos_neg, Real.sin_neg]
    ext i; fin_cases i <;> simp
  have hm :
      blochMagnetization (Real.pi / 2) (-γ) β =
        rodriguesMat zHat (4 * β 0) *ᵥ vec3 0 (-Real.sin (4 * γ 0)) (Real.cos (4 * γ 0)) := by
    rw [blochMagnetization_succ, blochMagnetization_zero_depth, hstep1, hb0]
  have hdot : costAxis (Real.pi / 2) ⬝ᵥ blochMagnetization (Real.pi / 2) (-γ) β =
      -(Real.sin (4 * γ 0) * Real.sin (4 * β 0)) := by
    have hdot1 : zHat ⬝ᵥ vec3 0 (-Real.sin (4 * γ 0)) (Real.cos (4 * γ 0)) =
        Real.cos (4 * γ 0) := by
      simp [dotProduct, Fin.sum_univ_three]
    have hcross1 : zHat ⨯₃ vec3 0 (-Real.sin (4 * γ 0)) (Real.cos (4 * γ 0)) =
        vec3 (Real.sin (4 * γ 0)) 0 0 := by
      rw [cross_apply]
      ext i; fin_cases i <;> simp
    rw [hm, hb, rodriguesMat_mulVec, hdot1, hcross1]
    simp [dotProduct, Fin.sum_univ_three]
    ring
  rw [modeResidual_def, hdot]
  ring

/-- **Joint Satisfiability / Intended-Domain Non-Vacuity Witness**: at $N = 4, p = 1$,
$2 \mid 4$ and $2 \cdot 1 + 2 \le 4$ hold jointly with explicit optimal angles
$\gamma_0 = \pi/8$, $\beta_0 = -\pi/8$, yielding `ringResidualEnergy = 1/4` and
`ringApproxRatio = 3/4`. -/
theorem fgg_nonvacuity_four_one :
    let N : ℕ := 4
    let p : ℕ := 1
    let γ : Fin p → ℝ := fun _ ↦ Real.pi / 8
    let β : Fin p → ℝ := fun _ ↦ -Real.pi / 8
    2 ∣ N ∧ 2 * p + 2 ≤ N ∧
      ringResidualEnergy N γ β = 1 / 4 ∧ ringApproxRatio N γ β = 3 / 4 := by
  refine ⟨⟨2, rfl⟩, by decide, ?_, ?_⟩
  · have hde := ringResidualEnergy_eq_decomp (by decide : 2 * 1 + 2 ≤ 4)
      (fun _ : Fin 1 ↦ Real.pi / 8) (fun _ : Fin 1 ↦ -Real.pi / 8)
    have hmode : modeResidual (Real.pi / 2) (-(fun _ : Fin 1 ↦ Real.pi / 8))
        (fun _ : Fin 1 ↦ -Real.pi / 8) = 0 := by
      rw [modeResidual_pi_div_two]
      have h1 : 4 * (Real.pi / 8) = Real.pi / 2 := by ring
      have h2 : 4 * (-Real.pi / 8) = -(Real.pi / 2) := by ring
      rw [h1, h2, Real.sin_neg, Real.sin_pi_div_two]
      norm_num
    rw [hde, Fin.sum_univ_one]
    have hk : (((0 : Fin 1) : ℝ) + 1) * Real.pi / (((1 : ℕ) : ℝ) + 1) = Real.pi / 2 := by
      norm_num
    rw [hk, hmode]
    norm_num
  · rw [ringApproxRatio_eq_one_sub]
    have hde := ringResidualEnergy_eq_decomp (by decide : 2 * 1 + 2 ≤ 4)
      (fun _ : Fin 1 ↦ Real.pi / 8) (fun _ : Fin 1 ↦ -Real.pi / 8)
    have hmode : modeResidual (Real.pi / 2) (-(fun _ : Fin 1 ↦ Real.pi / 8))
        (fun _ : Fin 1 ↦ -Real.pi / 8) = 0 := by
      rw [modeResidual_pi_div_two]
      have h1 : 4 * (Real.pi / 8) = Real.pi / 2 := by ring
      have h2 : 4 * (-Real.pi / 8) = -(Real.pi / 2) := by ring
      rw [h1, h2, Real.sin_neg, Real.sin_pi_div_two]
      norm_num
    rw [hde, Fin.sum_univ_one]
    have hk : (((0 : Fin 1) : ℝ) + 1) * Real.pi / (((1 : ℕ) : ℝ) + 1) = Real.pi / 2 := by
      norm_num
    rw [hk, hmode]
    norm_num

/-- **Small-$N$ Benchmark Evaluation ($N = 2, p = 1$)**: outside the $2p + 2 \le N$ regime,
$\varepsilon^{\mathrm{res}}_1(\gamma, \beta) = \frac{1}{2}(1 + \sin(4\gamma_0)\sin(4\beta_0))$,
so $r_1(\pi/8, -\pi/8) = 1 > 3/4$. -/
theorem ringResidualEnergy_two_one (γ β : Fin 1 → ℝ) :
    ringResidualEnergy 2 γ β = (1 + Real.sin (4 * γ 0) * Real.sin (4 * β 0)) / 2 := by
  rw [ringResidualEnergy_eq_avg_modeResidual (by decide : 2 ≤ 2) γ β, Fin.sum_univ_two]
  have hm0 : antiperiodicMom 2 0 = Real.pi / 2 := by
    rw [antiperiodicMom_def]; norm_num
  have hm1 : antiperiodicMom 2 1 = -(Real.pi / 2) + 2 * Real.pi := by
    rw [antiperiodicMom_def]; norm_num; ring
  rw [hm0, hm1, modeResidual_add_two_pi, modeResidual_neg, modeResidual_pi_div_two]
  ring

end NonVacuityAndSmallBenchmark

end Papers.arxiv_2606_29687
