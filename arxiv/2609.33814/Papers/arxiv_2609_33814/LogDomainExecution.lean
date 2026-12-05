module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Samuel J. K. Chin, Maximilian Schiffer,
   "Annealed Sinkhorn with Momentum: Certified Unregularized Optimal Transport in Linear
   Memory", arXiv:2609.33814 (v1), https://arxiv.org/abs/2609.33814. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_33814.DualBdrs
public import Papers.arxiv_2609_33814.OverrelaxedBdrs
public import Papers.arxiv_2609_33814.PrimalDualCertificate

/-!
# Log-Domain Execution of Dual O-BDRS and Unconditional BDRS / O-BDRS Certificates

This module formalizes the recovery of Dual BDRS from Dual O-BDRS at `lam = 1`, the
unconditional primal--dual optimality certificates for Dual BDRS and Dual O-BDRS iterates, the
log-domain execution of Dual O-BDRS via rowwise log-sum-exp reductions and shift-stabilized
upper bounds, certified stopping soundness, and a concrete non-degenerate `2 × 2` witness under
standard Lean axioms.

## Main declarations

- `dualObdrsBetaTilde_zero`, `dualObdrs_one_eq_dualBdrs`: initial unit incoming column scaling
  and exact recovery of Dual BDRS from Dual O-BDRS at `lam = 1`.
- `dualBdrs_cert_normalizations`, `dualObdrs_cert_normalizations`,
  `dualBdrs_primalDualCertificate`, `dualObdrs_primalDualCertificate`,
  `dualObdrs_primalDualCertificate_of_mem_Ico`: unconditional normalization equations and
  anytime linear-memory primal--dual certificates for Dual BDRS and Dual O-BDRS.
- `matrixLse`, `log_sub_matrixLse_eq_logSinkhornUpdate`, `logObdrsState`, `logObdrsBetaTilde`,
  `logObdrsAlphaHat`, `logObdrsAlpha`, `logObdrsBetaHat`, `logObdrsBeta`,
  `exp_logObdrs_eq_dualObdrs`: rowwise LogSumExp operator, bridge to `Matrix.logSinkhornUpdate`,
  log-domain Dual O-BDRS recursion, and exact exponential equivalence with Dual O-BDRS.
- `logObdrsLowerBound`, `logObdrsUpperBound`, `logObdrsBounds_eq_certBounds`,
  `logObdrs_stopping_soundness`: log-domain lower and shift-stabilized upper bounds, agreement
  with scaling-domain certificate bounds, and certified `τ`-suboptimality stopping soundness.
- `exists_nondegenerate_obdrs_certificate_witness`: concrete `2 × 2` positive-oscillation
  asymmetric-marginal witness for BDRS/O-BDRS certificates and log-domain execution.

## Source correspondence

- Paper: `arXiv:2609.33814v1`.
- `main_content.tex`:
  - §3.3 (`main_content.tex:255-256`): `dualObdrs_one_eq_dualBdrs`.
  - §3.4 (`\eqref{eq:cert_shared_scalings}`, `\eqref{eq:cert_normalizations}`,
    ): `dualObdrsBetaTilde_zero`,
    `dualBdrs_cert_normalizations`, `dualObdrs_cert_normalizations`,
    `dualBdrs_primalDualCertificate`, `dualObdrs_primalDualCertificate`,
    `dualObdrs_primalDualCertificate_of_mem_Ico`.
  - §3.5: `matrixLse`,
    `log_sub_matrixLse_eq_logSinkhornUpdate`, `logObdrsState`, `exp_logObdrs_eq_dualObdrs`,
    `exp_logObdrs_one_eq_dualBdrs`, `logObdrsLowerBound`, `logObdrsUpperBound`,
    `logObdrsBounds_eq_certBounds`, `logObdrs_stopping_soundness`.
- `appendices/app_dual_state_certificate.tex`:
  `logObdrsUpperBound_eq_certUpperBound`, `certPlan_dualObdrs_eq_exp_logObdrs`.

## Formalization Notes

None.
-/

public section
noncomputable section

namespace Papers.arxiv_2609_33814

open Matrix Set
open scoped BigOperators Matrix

/-! ### 1. Recovery of Dual BDRS at `lam = 1` and unconditional BDRS / O-BDRS certificates -/

section RecoveryAndCertificates

/-- At step `k`, `obdrsKernel C η lam k` equals `gibbsKernel C (overrelaxedTemp η lam k)`. -/
theorem obdrsKernel_eq_gibbsKernel_overrelaxedTemp {ι κ : Type*} (C : Matrix ι κ ℝ)
    {η lam : ℝ} (hη : 0 < η) (hlam : 0 ≤ lam) (k : ℕ) :
    obdrsKernel C η lam k = gibbsKernel C (overrelaxedTemp η lam k) := by
  rw [obdrsKernel_def, gibbsKernel_hadamardRpow_overrelaxedTemp C hη hlam k]

section RecoveryAndNormalizations
variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- At iteration `0`, the incoming extrapolated column scaling of Dual O-BDRS is all ones. -/
@[simp, grind =] theorem dualObdrsBetaTilde_zero (C : Matrix ι κ ℝ) (r : ι → ℝ) (c : κ → ℝ)
    (η lam : ℝ) : dualObdrsBetaTilde C r c η lam 0 = fun _ ↦ 1 := by ext j; simp

private theorem dualObdrs_one_sweeps (C : Matrix ι κ ℝ) (r : ι → ℝ) (c : κ → ℝ) (η : ℝ) {k : ℕ}
    (hb1 : dualObdrsBetaPrev C r c η 1 k = dualBdrsBPrev C r c η k)
    (hb2 : dualObdrsBetaPrev2 C r c η 1 k = dualBdrsBPrev2 C r c η k) :
    dualObdrsBetaTilde C r c η 1 k = dualBdrsT C r c η k ∧
      dualObdrsAlphaHat C r c η 1 k = dualBdrsA C r c η k ∧
      dualObdrsBetaHat C r c η 1 k = dualBdrsB C r c η k := by
  have ht : dualObdrsBetaTilde C r c η 1 k = dualBdrsT C r c η k := by
    ext j; rw [dualObdrsBetaTilde_apply, obdrsExtrap_one, hb1, hb2, dualBdrsT_apply]
  have haH : dualObdrsAlphaHat C r c η 1 k = dualBdrsA C r c η k := by
    ext i; rw [dualObdrsAlphaHat_apply, obdrsKernel_one, ht, dualBdrsA_apply]
  have hbH : dualObdrsBetaHat C r c η 1 k = dualBdrsB C r c η k := by
    ext j; rw [dualObdrsBetaHat_apply, obdrsKernel_one, haH, dualBdrsB_apply]
  exact ⟨ht, haH, hbH⟩

private theorem dualObdrsBetaHistory_one_eq (C : Matrix ι κ ℝ) (r : ι → ℝ) (c : κ → ℝ) (η : ℝ)
    (k : ℕ) :
    dualObdrsBetaPrev C r c η 1 k = dualBdrsBPrev C r c η k ∧
      dualObdrsBetaPrev2 C r c η 1 k = dualBdrsBPrev2 C r c η k := by
  induction k with
  | zero => simp
  | succ k ih =>
    obtain ⟨_, _, hbH⟩ := dualObdrs_one_sweeps C r c η ih.1 ih.2
    exact ⟨by rw [dualObdrsBetaPrev_succ, dualObdrsBeta_def, geomOverrelax_one, hbH,
        dualBdrsBPrev_succ],
      by rw [dualObdrsBetaPrev2_succ, ih.1, dualBdrsBPrev2_succ]⟩

/-- **Exact recovery of Dual BDRS at `lam = 1`.** At unit overrelaxation parameter `lam = 1`, all
relaxed, unrelaxed, and extrapolated scaling vectors and the reconstructed transport plan of Dual
O-BDRS coincide with those of Dual BDRS at every iteration `k`. -/
theorem dualObdrs_one_eq_dualBdrs (C : Matrix ι κ ℝ) (r : ι → ℝ) (c : κ → ℝ) (η : ℝ) (k : ℕ) :
    dualObdrsAlpha C r c η 1 k = dualBdrsA C r c η k ∧
      dualObdrsBeta C r c η 1 k = dualBdrsB C r c η k ∧
      dualObdrsAlphaHat C r c η 1 k = dualBdrsA C r c η k ∧
      dualObdrsBetaHat C r c η 1 k = dualBdrsB C r c η k ∧
      dualObdrsBetaTilde C r c η 1 k = dualBdrsT C r c η k ∧
      dualObdrsPlan C r c η 1 k = dualBdrsPlan C r c η k := by
  obtain ⟨hb1, hb2⟩ := dualObdrsBetaHistory_one_eq C r c η k
  obtain ⟨ht, haH, hbH⟩ := dualObdrs_one_sweeps C r c η hb1 hb2
  have ha : dualObdrsAlpha C r c η 1 k = dualBdrsA C r c η k := by
    rw [dualObdrsAlpha_def, geomOverrelax_one, haH]
  have hb : dualObdrsBeta C r c η 1 k = dualBdrsB C r c η k := by
    rw [dualObdrsBeta_def, geomOverrelax_one, hbH]
  have hexp : (1 : ℝ) * ((k : ℝ) + 1) = ((k + 1 : ℕ) : ℝ) := by push_cast; ring
  refine ⟨ha, hb, haH, hbH, ht, ?_⟩
  ext i j; rw [dualObdrsPlan_apply, dualBdrsPlan_apply, ha, hb, hexp, hadamardRpow_natCast]

/-- Certificate normalization equations for Dual BDRS at temperature `invLinearTemp η k`. -/
theorem dualBdrs_cert_normalizations (C : Matrix ι κ ℝ) (r : ι → ℝ) (c : κ → ℝ) {η : ℝ}
    (hη : 0 < η) (k : ℕ) :
    (∀ i, dualBdrsA C r c η k i =
        r i / ∑ j, gibbsKernel C (invLinearTemp η k) i j * dualBdrsT C r c η k j) ∧
      (∀ j, dualBdrsB C r c η k j =
        c j / ∑ i, gibbsKernel C (invLinearTemp η k) i j * dualBdrsA C r c η k i) :=
  ⟨fun i ↦ by rw [dualBdrsA_apply, gibbsKernel_hadamardPow_succ_eq_invLinearTemp C hη k],
    fun j ↦ by rw [dualBdrsB_apply, gibbsKernel_hadamardPow_succ_eq_invLinearTemp C hη k]⟩

/-- Certificate normalization equations for Dual O-BDRS at temperature `overrelaxedTemp η lam k`. -/
theorem dualObdrs_cert_normalizations (C : Matrix ι κ ℝ) (r : ι → ℝ) (c : κ → ℝ) {η lam : ℝ}
    (hη : 0 < η) (hlam : 0 ≤ lam) (k : ℕ) :
    (∀ i, dualObdrsAlphaHat C r c η lam k i = r i / ∑ j,
        gibbsKernel C (overrelaxedTemp η lam k) i j * dualObdrsBetaTilde C r c η lam k j) ∧
      (∀ j, dualObdrsBetaHat C r c η lam k j = c j / ∑ i,
        gibbsKernel C (overrelaxedTemp η lam k) i j * dualObdrsAlphaHat C r c η lam k i) :=
  ⟨fun i ↦ by rw [dualObdrsAlphaHat_apply, obdrsKernel_eq_gibbsKernel_overrelaxedTemp C hη hlam k],
    fun j ↦ by rw [dualObdrsBetaHat_apply, obdrsKernel_eq_gibbsKernel_overrelaxedTemp C hη hlam k]⟩

end RecoveryAndNormalizations

section UnconditionalCertificates
variable {ι κ : Type*} [Fintype ι] [Fintype κ] [Nonempty ι] [Nonempty κ]

private theorem dualObdrsState_pos (C : Matrix ι κ ℝ) {r : ι → ℝ} {c : κ → ℝ}
    (hr : ∀ i, 0 < r i) (hc : ∀ j, 0 < c j) (η lam : ℝ) (k : ℕ) :
    (∀ i, 0 < dualObdrsAlphaPrev C r c η lam k i) ∧
      (∀ j, 0 < dualObdrsBetaPrev C r c η lam k j) ∧
      (∀ j, 0 < dualObdrsBetaPrev2 C r c η lam k j) := by
  induction k with
  | zero => simp
  | succ k ih =>
    obtain ⟨haP, hbP, hbP2⟩ := ih
    have hbT : ∀ j, 0 < dualObdrsBetaTilde C r c η lam k j := fun j ↦ by
      rw [dualObdrsBetaTilde_apply]; exact obdrsExtrap_pos lam hbP hbP2 j
    have haH : ∀ i, 0 < dualObdrsAlphaHat C r c η lam k i := fun i ↦ by
      rw [dualObdrsAlphaHat_apply]
      exact div_pos (hr i) (Finset.sum_pos
        (fun j _ ↦ mul_pos (obdrsKernel_pos C η lam k i j) (hbT j)) Finset.univ_nonempty)
    have hbH : ∀ j, 0 < dualObdrsBetaHat C r c η lam k j := fun j ↦ by
      rw [dualObdrsBetaHat_apply]
      exact div_pos (hc j) (Finset.sum_pos
        (fun i _ ↦ mul_pos (obdrsKernel_pos C η lam k i j) (haH i)) Finset.univ_nonempty)
    exact ⟨fun i ↦ by rw [dualObdrsAlphaPrev_succ, dualObdrsAlpha_apply]
                      exact geomOverrelax_pos lam haP haH i,
      fun j ↦ by rw [dualObdrsBetaPrev_succ, dualObdrsBeta_apply]
                 exact geomOverrelax_pos lam hbP hbH j,
      fun j ↦ by rw [dualObdrsBetaPrev2_succ]; exact hbP j⟩

/-- Entrywise strict positivity of the extrapolated Dual O-BDRS column vector. -/
theorem dualObdrsBetaTilde_pos (C : Matrix ι κ ℝ) {r : ι → ℝ} {c : κ → ℝ}
    (hr : ∀ i, 0 < r i) (hc : ∀ j, 0 < c j) (η lam : ℝ) (k : ℕ) (j : κ) :
    0 < dualObdrsBetaTilde C r c η lam k j := by
  obtain ⟨_, hbP, hbP2⟩ := dualObdrsState_pos C hr hc η lam k
  rw [dualObdrsBetaTilde_apply]; exact obdrsExtrap_pos lam hbP hbP2 j

/-- Entrywise strict positivity of the unrelaxed Dual O-BDRS row target `dualObdrsAlphaHat`. -/
theorem dualObdrsAlphaHat_pos (C : Matrix ι κ ℝ) {r : ι → ℝ} {c : κ → ℝ}
    (hr : ∀ i, 0 < r i) (hc : ∀ j, 0 < c j) (η lam : ℝ) (k : ℕ) (i : ι) :
    0 < dualObdrsAlphaHat C r c η lam k i := by
  rw [dualObdrsAlphaHat_apply]
  exact div_pos (hr i) (Finset.sum_pos (fun j _ ↦ mul_pos (obdrsKernel_pos C η lam k i j)
    (dualObdrsBetaTilde_pos C hr hc η lam k j)) Finset.univ_nonempty)

/-- Entrywise strict positivity of the unrelaxed Dual O-BDRS column target `dualObdrsBetaHat`. -/
theorem dualObdrsBetaHat_pos (C : Matrix ι κ ℝ) {r : ι → ℝ} {c : κ → ℝ}
    (hr : ∀ i, 0 < r i) (hc : ∀ j, 0 < c j) (η lam : ℝ) (k : ℕ) (j : κ) :
    0 < dualObdrsBetaHat C r c η lam k j := by
  rw [dualObdrsBetaHat_apply]
  exact div_pos (hc j) (Finset.sum_pos (fun i _ ↦ mul_pos (obdrsKernel_pos C η lam k i j)
    (dualObdrsAlphaHat_pos C hr hc η lam k i)) Finset.univ_nonempty)

/-- **Unconditional primal--dual certificate for Dual BDRS.** For strictly positive unit-mass
marginals `r, c`, `0 < η`, and `C.osc ≤ Ω`, the Dual BDRS scalings `(a^k, b^k, b̃^{k-1})` at
`invLinearTemp η k` unconditionally yield Kantorovich dual feasibility, a feasible repaired plan,
and certified primal--dual interval and gap bounds at every step `k`. -/
theorem dualBdrs_primalDualCertificate (C : Matrix ι κ ℝ) {r : ι → ℝ} {c : κ → ℝ} {η Ω : ℝ}
    (hr : ∀ i, 0 < r i) (hc : ∀ j, 0 < c j) (hr_mass : ∑ i, r i = 1) (hc_mass : ∑ j, c j = 1)
    (hη : 0 < η) (hΩ : C.osc ≤ Ω) (k : ℕ) :
    let a := dualBdrsA C r c η k; let b := dualBdrsB C r c η k
    let bTilde := dualBdrsT C r c η k; let ηk := invLinearTemp η k
    (∀ i j, certDualF a ηk i + certDualG c b ηk j ≤ C i j) ∧
      certRepairedPlan C c a bTilde ηk ∈ transportPolytope r c ∧
      certLowerBound r c a b ηk ≤ C.unregularizedTransportValue r c ∧
      C.unregularizedTransportValue r c ≤
        C.unregularizedTransportCost (certRepairedPlan C c a bTilde ηk) ∧
      C.unregularizedTransportCost (certRepairedPlan C c a bTilde ηk) ≤
        certUpperBound C c a b bTilde ηk Ω ∧
      0 ≤ C.unregularizedTransportCost (certRepairedPlan C c a bTilde ηk) -
        C.unregularizedTransportValue r c ∧
      C.unregularizedTransportCost (certRepairedPlan C c a bTilde ηk) -
        C.unregularizedTransportValue r c ≤
        certUpperBound C c a b bTilde ηk Ω - certLowerBound r c a b ηk := by
  obtain ⟨hA, hB⟩ := dualBdrs_cert_normalizations C r c hη k
  exact primalDualCertificate C hr hc hr_mass hc_mass (dualBdrsT_pos C hr hc η k)
    (invLinearTemp_pos hη k) hA hB hΩ

/-- **Unconditional primal--dual certificate for Dual O-BDRS.** For strictly positive unit-mass
marginals `r, c`, `0 < η`, `0 < lam`, and `C.osc ≤ Ω`, the unrelaxed and extrapolated Dual O-BDRS
scalings `(α̂^k, β̂^k, β̃^{k-1})` at `overrelaxedTemp η lam k` unconditionally yield Kantorovich
dual feasibility, a feasible repaired plan, and certified primal--dual bounds at every step `k`. -/
theorem dualObdrs_primalDualCertificate (C : Matrix ι κ ℝ) {r : ι → ℝ} {c : κ → ℝ}
    {η lam Ω : ℝ} (hr : ∀ i, 0 < r i) (hc : ∀ j, 0 < c j) (hr_mass : ∑ i, r i = 1)
    (hc_mass : ∑ j, c j = 1) (hη : 0 < η) (hlam : 0 < lam) (hΩ : C.osc ≤ Ω) (k : ℕ) :
    let αHat := dualObdrsAlphaHat C r c η lam k; let βHat := dualObdrsBetaHat C r c η lam k
    let βTilde := dualObdrsBetaTilde C r c η lam k; let ηk := overrelaxedTemp η lam k
    (∀ i j, certDualF αHat ηk i + certDualG c βHat ηk j ≤ C i j) ∧
      certRepairedPlan C c αHat βTilde ηk ∈ transportPolytope r c ∧
      certLowerBound r c αHat βHat ηk ≤ C.unregularizedTransportValue r c ∧
      C.unregularizedTransportValue r c ≤
        C.unregularizedTransportCost (certRepairedPlan C c αHat βTilde ηk) ∧
      C.unregularizedTransportCost (certRepairedPlan C c αHat βTilde ηk) ≤
        certUpperBound C c αHat βHat βTilde ηk Ω ∧
      0 ≤ C.unregularizedTransportCost (certRepairedPlan C c αHat βTilde ηk) -
        C.unregularizedTransportValue r c ∧
      C.unregularizedTransportCost (certRepairedPlan C c αHat βTilde ηk) -
        C.unregularizedTransportValue r c ≤
        certUpperBound C c αHat βHat βTilde ηk Ω - certLowerBound r c αHat βHat ηk := by
  obtain ⟨hA, hB⟩ := dualObdrs_cert_normalizations C r c hη hlam.le k
  exact primalDualCertificate C hr hc hr_mass hc_mass (dualObdrsBetaTilde_pos C hr hc η lam k)
    (overrelaxedTemp_pos hη hlam.le k) hA hB hΩ

/-- Specialization of `dualObdrs_primalDualCertificate` to `lam ∈ Set.Ico 1 2`. -/
theorem dualObdrs_primalDualCertificate_of_mem_Ico (C : Matrix ι κ ℝ) {r : ι → ℝ} {c : κ → ℝ}
    {η lam Ω : ℝ} (hr : ∀ i, 0 < r i) (hc : ∀ j, 0 < c j) (hr_mass : ∑ i, r i = 1)
    (hc_mass : ∑ j, c j = 1) (hη : 0 < η) (hlam : lam ∈ Ico (1 : ℝ) 2) (hΩ : C.osc ≤ Ω)
    (k : ℕ) :
    let AHat := dualObdrsAlphaHat C r c η lam k; let BHat := dualObdrsBetaHat C r c η lam k
    let BTilde := dualObdrsBetaTilde C r c η lam k; let eps := overrelaxedTemp η lam k
    (∀ i j, certDualF AHat eps i + certDualG c BHat eps j ≤ C i j) ∧
      certRepairedPlan C c AHat BTilde eps ∈ transportPolytope r c ∧
      certLowerBound r c AHat BHat eps ≤ C.unregularizedTransportValue r c ∧
      C.unregularizedTransportValue r c ≤
        C.unregularizedTransportCost (certRepairedPlan C c AHat BTilde eps) ∧
      C.unregularizedTransportCost (certRepairedPlan C c AHat BTilde eps) ≤
        certUpperBound C c AHat BHat BTilde eps Ω ∧
      0 ≤ C.unregularizedTransportCost (certRepairedPlan C c AHat BTilde eps) -
        C.unregularizedTransportValue r c ∧
      C.unregularizedTransportCost (certRepairedPlan C c AHat BTilde eps) -
        C.unregularizedTransportValue r c ≤
        certUpperBound C c AHat BHat BTilde eps Ω - certLowerBound r c AHat BHat eps :=
  dualObdrs_primalDualCertificate C hr hc hr_mass hc_mass hη (zero_lt_one.trans_le hlam.1) hΩ k

end UnconditionalCertificates
end RecoveryAndCertificates

/-! ### 2. Log-domain execution of Dual O-BDRS and certified stopping -/

section LogDomainExecution

/-- Rowwise log-sum-exp reduction `[LSE(M)]_p = log (∑_q exp(M_{pq}))` over the columns of `M`. -/
def matrixLse {ι κ : Type*} [Fintype κ] (M : Matrix ι κ ℝ) : ι → ℝ :=
  fun p ↦ Real.log (∑ q, Real.exp (M p q))
theorem matrixLse_def {ι κ : Type*} [Fintype κ] (M : Matrix ι κ ℝ) :
    matrixLse M = fun p ↦ Real.log (∑ q, Real.exp (M p q)) := by rfl
@[simp, grind =] theorem matrixLse_apply {ι κ : Type*} [Fintype κ] (M : Matrix ι κ ℝ) (p : ι) :
    matrixLse M p = Real.log (∑ q, Real.exp (M p q)) := by rfl

/-- Exponentiating `matrixLse M p` recovers the row sum `∑_q exp(M_{pq})` on nonempty columns. -/
theorem exp_matrixLse_apply {ι κ : Type*} [Fintype κ] [Nonempty κ] (M : Matrix ι κ ℝ) (p : ι) :
    Real.exp (matrixLse M p) = ∑ q, Real.exp (M p q) := by
  rw [matrixLse_apply,
    Real.exp_log (Finset.sum_pos (fun q _ ↦ Real.exp_pos (M p q)) Finset.univ_nonempty)]

/-- Subtracting `matrixLse` of a shifted log-kernel from `Real.log (r p)` agrees exactly with the
max-shift-stabilized half-step `Matrix.logSinkhornUpdate`. -/
theorem log_sub_matrixLse_eq_logSinkhornUpdate {ι κ : Type*} [Fintype κ] [Nonempty κ]
    (L : Matrix ι κ ℝ) (r : ι → ℝ) (logV : κ → ℝ) (p : ι) :
    Real.log (r p) - matrixLse (of fun i j ↦ L i j + logV j) p =
      L.logSinkhornUpdate r logV p := by simp

section LogObdrsIteration
variable {ι κ : Type*} [Fintype ι] [Fintype κ]
variable (C : Matrix ι κ ℝ) (r : ι → ℝ) (c : κ → ℝ) (η lam : ℝ)

/-- Log-domain Dual O-BDRS state `(log α^{k-1}, log β^{k-1}, log β^{k-2})` initialized at zeros. -/
def logObdrsState : ℕ → (ι → ℝ) × (κ → ℝ) × (κ → ℝ)
  | 0 => (fun _ ↦ 0, fun _ ↦ 0, fun _ ↦ 0)
  | k + 1 =>
    let st := logObdrsState k
    let ηk := overrelaxedTemp η lam k
    let logBetaTilde : κ → ℝ := fun j ↦ st.2.1 j + (1 / lam) * (st.2.1 j - st.2.2 j)
    let logAlphaHat : ι → ℝ :=
      fun i ↦ Real.log (r i) - matrixLse (of fun p q ↦ -C p q / ηk + logBetaTilde q) i
    let logAlpha : ι → ℝ := fun i ↦ (1 - lam) * st.1 i + lam * logAlphaHat i
    let logBetaHat : κ → ℝ :=
      fun j ↦ Real.log (c j) - matrixLse (of fun p q ↦ -Cᵀ p q / ηk + logAlphaHat q) j
    let logBeta : κ → ℝ := fun j ↦ (1 - lam) * st.2.1 j + lam * logBetaHat j
    (logAlpha, logBeta, st.2.1)
@[simp, grind =] theorem logObdrsState_zero :
    logObdrsState C r c η lam 0 = (fun _ ↦ 0, fun _ ↦ 0, fun _ ↦ 0) := by rfl

/-- Stored row log-scaling `log α^{k-1}` in log-domain Dual O-BDRS state `k`. -/
def logObdrsAlphaPrev (k : ℕ) : ι → ℝ := (logObdrsState C r c η lam k).1
theorem logObdrsAlphaPrev_def (k : ℕ) :
    logObdrsAlphaPrev C r c η lam k = (logObdrsState C r c η lam k).1 := by rfl
theorem logObdrsAlphaPrev_apply (k : ℕ) (i : ι) :
    logObdrsAlphaPrev C r c η lam k i = (logObdrsState C r c η lam k).1 i := by rfl
@[simp, grind =] theorem logObdrsAlphaPrev_zero :
    logObdrsAlphaPrev C r c η lam 0 = fun _ ↦ 0 := by rfl

/-- Stored column log-scaling `log β^{k-1}` in log-domain Dual O-BDRS state `k`. -/
def logObdrsBetaPrev (k : ℕ) : κ → ℝ := (logObdrsState C r c η lam k).2.1
theorem logObdrsBetaPrev_def (k : ℕ) :
    logObdrsBetaPrev C r c η lam k = (logObdrsState C r c η lam k).2.1 := by rfl
theorem logObdrsBetaPrev_apply (k : ℕ) (j : κ) :
    logObdrsBetaPrev C r c η lam k j = (logObdrsState C r c η lam k).2.1 j := by rfl
@[simp, grind =] theorem logObdrsBetaPrev_zero :
    logObdrsBetaPrev C r c η lam 0 = fun _ ↦ 0 := by rfl

/-- Stored twice-shifted column log-scaling `log β^{k-2}` in log-domain Dual O-BDRS state `k`. -/
def logObdrsBetaPrev2 (k : ℕ) : κ → ℝ := (logObdrsState C r c η lam k).2.2
theorem logObdrsBetaPrev2_def (k : ℕ) :
    logObdrsBetaPrev2 C r c η lam k = (logObdrsState C r c η lam k).2.2 := by rfl
theorem logObdrsBetaPrev2_apply (k : ℕ) (j : κ) :
    logObdrsBetaPrev2 C r c η lam k j = (logObdrsState C r c η lam k).2.2 j := by rfl
@[simp, grind =] theorem logObdrsBetaPrev2_zero :
    logObdrsBetaPrev2 C r c η lam 0 = fun _ ↦ 0 := by rfl

/-- Extrapolated column log-scaling `log β^{k-1} + (1 / lam) * (log β^{k-1} - log β^{k-2})`. -/
def logObdrsBetaTilde (k : ℕ) : κ → ℝ := fun j ↦ logObdrsBetaPrev C r c η lam k j +
  (1 / lam) * (logObdrsBetaPrev C r c η lam k j - logObdrsBetaPrev2 C r c η lam k j)
theorem logObdrsBetaTilde_def (k : ℕ) : logObdrsBetaTilde C r c η lam k = fun j ↦
    logObdrsBetaPrev C r c η lam k j +
      (1 / lam) * (logObdrsBetaPrev C r c η lam k j - logObdrsBetaPrev2 C r c η lam k j) := by rfl
@[simp, grind =] theorem logObdrsBetaTilde_apply (k : ℕ) (j : κ) :
    logObdrsBetaTilde C r c η lam k j = logObdrsBetaPrev C r c η lam k j +
      lam⁻¹ * (logObdrsBetaPrev C r c η lam k j - logObdrsBetaPrev2 C r c η lam k j) := by
  rw [logObdrsBetaTilde_def, one_div]

/-- Unrelaxed row log-scaling target evaluated via `matrixLse` at `overrelaxedTemp η lam k`. -/
def logObdrsAlphaHat (k : ℕ) : ι → ℝ := fun i ↦ Real.log (r i) -
  matrixLse (of fun p q ↦ -C p q / overrelaxedTemp η lam k + logObdrsBetaTilde C r c η lam k q) i
theorem logObdrsAlphaHat_def (k : ℕ) : logObdrsAlphaHat C r c η lam k = fun i ↦ Real.log (r i) -
    matrixLse (of fun p q ↦ -C p q / overrelaxedTemp η lam k +
      logObdrsBetaTilde C r c η lam k q) i := by rfl
theorem logObdrsAlphaHat_apply (k : ℕ) (i : ι) : logObdrsAlphaHat C r c η lam k i =
    Real.log (r i) - matrixLse (of fun p q ↦ -C p q / overrelaxedTemp η lam k +
      logObdrsBetaTilde C r c η lam k q) i := by rfl

/-- Overrelaxed row log-scaling `(1 - lam) * log α^{k-1} + lam * log α̂^k`. -/
def logObdrsAlpha (k : ℕ) : ι → ℝ := fun i ↦
  (1 - lam) * logObdrsAlphaPrev C r c η lam k i + lam * logObdrsAlphaHat C r c η lam k i
theorem logObdrsAlpha_def (k : ℕ) : logObdrsAlpha C r c η lam k = fun i ↦
    (1 - lam) * logObdrsAlphaPrev C r c η lam k i + lam * logObdrsAlphaHat C r c η lam k i := by
  rfl
@[simp, grind =] theorem logObdrsAlpha_apply (k : ℕ) (i : ι) : logObdrsAlpha C r c η lam k i =
    (1 - lam) * logObdrsAlphaPrev C r c η lam k i + lam * logObdrsAlphaHat C r c η lam k i := by
  rfl

/-- Unrelaxed column log-scaling target evaluated via `matrixLse` on `Cᵀ` at `η_k`. -/
def logObdrsBetaHat (k : ℕ) : κ → ℝ := fun j ↦ Real.log (c j) -
  matrixLse (of fun p q ↦ -Cᵀ p q / overrelaxedTemp η lam k + logObdrsAlphaHat C r c η lam k q) j
theorem logObdrsBetaHat_def (k : ℕ) : logObdrsBetaHat C r c η lam k = fun j ↦ Real.log (c j) -
    matrixLse (of fun p q ↦ -Cᵀ p q / overrelaxedTemp η lam k +
      logObdrsAlphaHat C r c η lam k q) j := by rfl
theorem logObdrsBetaHat_apply (k : ℕ) (j : κ) : logObdrsBetaHat C r c η lam k j =
    Real.log (c j) - matrixLse (of fun p q ↦ -Cᵀ p q / overrelaxedTemp η lam k +
      logObdrsAlphaHat C r c η lam k q) j := by rfl

/-- Overrelaxed column log-scaling `(1 - lam) * log β^{k-1} + lam * log β̂^k`. -/
def logObdrsBeta (k : ℕ) : κ → ℝ := fun j ↦
  (1 - lam) * logObdrsBetaPrev C r c η lam k j + lam * logObdrsBetaHat C r c η lam k j
theorem logObdrsBeta_def (k : ℕ) : logObdrsBeta C r c η lam k = fun j ↦
    (1 - lam) * logObdrsBetaPrev C r c η lam k j + lam * logObdrsBetaHat C r c η lam k j := by rfl
@[simp, grind =] theorem logObdrsBeta_apply (k : ℕ) (j : κ) : logObdrsBeta C r c η lam k j =
    (1 - lam) * logObdrsBetaPrev C r c η lam k j + lam * logObdrsBetaHat C r c η lam k j := by rfl

theorem logObdrsState_succ (k : ℕ) : logObdrsState C r c η lam (k + 1) =
    (logObdrsAlpha C r c η lam k, logObdrsBeta C r c η lam k, logObdrsBetaPrev C r c η lam k) := by
  rfl
@[simp, grind =] theorem logObdrsAlphaPrev_succ (k : ℕ) :
    logObdrsAlphaPrev C r c η lam (k + 1) = logObdrsAlpha C r c η lam k := by rfl
@[simp, grind =] theorem logObdrsBetaPrev_succ (k : ℕ) :
    logObdrsBetaPrev C r c η lam (k + 1) = logObdrsBeta C r c η lam k := by rfl
@[simp, grind =] theorem logObdrsBetaPrev2_succ (k : ℕ) :
    logObdrsBetaPrev2 C r c η lam (k + 1) = logObdrsBetaPrev C r c η lam k := by rfl

/-- Bridge expressing `logObdrsAlphaHat` via `Matrix.logSinkhornUpdate` on `-C / η_k`. -/
theorem logObdrsAlphaHat_eq_logSinkhornUpdate [Nonempty κ] (k : ℕ) :
    logObdrsAlphaHat C r c η lam k =
      (of fun p q ↦ -C p q / overrelaxedTemp η lam k).logSinkhornUpdate r
        (logObdrsBetaTilde C r c η lam k) := by
  ext i; rw [logObdrsAlphaHat_def]; exact log_sub_matrixLse_eq_logSinkhornUpdate _ r _ i

/-- Bridge expressing `logObdrsBetaHat` via `Matrix.logSinkhornUpdate` on `-Cᵀ / η_k`. -/
theorem logObdrsBetaHat_eq_logSinkhornUpdate [Nonempty ι] (k : ℕ) :
    logObdrsBetaHat C r c η lam k =
      (of fun p q ↦ -Cᵀ p q / overrelaxedTemp η lam k).logSinkhornUpdate c
        (logObdrsAlphaHat C r c η lam k) := by
  ext j; rw [logObdrsBetaHat_def]; exact log_sub_matrixLse_eq_logSinkhornUpdate _ c _ j

/-- Log-domain Kantorovich dual lower bound evaluated from `logObdrsAlphaHat` and
`logObdrsBetaHat` at effective temperature `overrelaxedTemp η lam k`. -/
def logObdrsLowerBound (k : ℕ) : ℝ :=
  ∑ i, r i * (overrelaxedTemp η lam k * logObdrsAlphaHat C r c η lam k i) +
    ∑ j, c j * (overrelaxedTemp η lam k * (logObdrsBetaHat C r c η lam k j - Real.log (c j)))
theorem logObdrsLowerBound_def (k : ℕ) : logObdrsLowerBound C r c η lam k =
    ∑ i, r i * (overrelaxedTemp η lam k * logObdrsAlphaHat C r c η lam k i) +
      ∑ j, c j * (overrelaxedTemp η lam k *
        (logObdrsBetaHat C r c η lam k j - Real.log (c j))) := by rfl

/-- Shift-stabilized log-domain primal upper bound evaluated via `stableUpperBound`. -/
def logObdrsUpperBound [Nonempty ι] (Ω : ℝ) (k : ℕ) : ℝ :=
  stableUpperBound C c (logObdrsAlphaHat C r c η lam k) (logObdrsBetaTilde C r c η lam k)
    (overrelaxedTemp η lam k) Ω
theorem logObdrsUpperBound_def [Nonempty ι] (Ω : ℝ) (k : ℕ) : logObdrsUpperBound C r c η lam Ω k =
    stableUpperBound C c (logObdrsAlphaHat C r c η lam k) (logObdrsBetaTilde C r c η lam k)
      (overrelaxedTemp η lam k) Ω := by rfl

end LogObdrsIteration

section LogObdrsEquivalenceAndStopping

private theorem exp_linear_overrelax_eq_geomOverrelax {α : Type*} (lam : ℝ)
    {logPrev logHat prev hat : α → ℝ} (hp : ∀ x, Real.exp (logPrev x) = prev x)
    (hh : ∀ x, Real.exp (logHat x) = hat x) (x : α) :
    Real.exp ((1 - lam) * logPrev x + lam * logHat x) = geomOverrelax lam prev hat x := by
  rw [geomOverrelax_apply, ← hp x, ← hh x, Real.rpow_def_of_pos (Real.exp_pos _) (1 - lam),
    Real.rpow_def_of_pos (Real.exp_pos _) lam, Real.log_exp, Real.log_exp, ← Real.exp_add]
  congr 1; ring

private theorem exp_logExtrap_eq_obdrsExtrap {κ : Type*} (lam : ℝ)
    {logB1 logB2 b1 b2 : κ → ℝ} (h1 : ∀ j, Real.exp (logB1 j) = b1 j)
    (h2 : ∀ j, Real.exp (logB2 j) = b2 j) (j : κ) :
    Real.exp (logB1 j + (1 / lam) * (logB1 j - logB2 j)) = obdrsExtrap lam b1 b2 j := by
  have hdiv : b1 j / b2 j = Real.exp (logB1 j - logB2 j) := by
    rw [← h1 j, ← h2 j, Real.exp_sub]
  rw [obdrsExtrap_apply, hdiv, ← h1 j, Real.rpow_def_of_pos (Real.exp_pos _) (1 / lam),
    Real.log_exp, ← Real.exp_add]
  congr 1; ring

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [Nonempty ι] [Nonempty κ]

private theorem exp_logObdrs_sweeps (C : Matrix ι κ ℝ) {r : ι → ℝ} {c : κ → ℝ} {η lam : ℝ}
    {k : ℕ} (hr : ∀ i, 0 < r i) (hc : ∀ j, 0 < c j) (hη : 0 < η) (hlam : 0 < lam)
    (hbP : Real.exp ∘ logObdrsBetaPrev C r c η lam k = dualObdrsBetaPrev C r c η lam k)
    (hbP2 : Real.exp ∘ logObdrsBetaPrev2 C r c η lam k = dualObdrsBetaPrev2 C r c η lam k) :
    Real.exp ∘ logObdrsBetaTilde C r c η lam k = dualObdrsBetaTilde C r c η lam k ∧
      Real.exp ∘ logObdrsAlphaHat C r c η lam k = dualObdrsAlphaHat C r c η lam k ∧
      Real.exp ∘ logObdrsBetaHat C r c η lam k = dualObdrsBetaHat C r c η lam k := by
  have hbT : Real.exp ∘ logObdrsBetaTilde C r c η lam k = dualObdrsBetaTilde C r c η lam k := by
    ext j; simp only [Function.comp_apply, logObdrsBetaTilde_def, dualObdrsBetaTilde_apply]
    exact exp_logExtrap_eq_obdrsExtrap lam (congrFun hbP) (congrFun hbP2) j
  have hmap1 : (of fun p q ↦ -C p q / overrelaxedTemp η lam k).map Real.exp =
      obdrsKernel C η lam k := by
    rw [obdrsKernel_eq_gibbsKernel_overrelaxedTemp C hη hlam.le k]; ext i j; simp
  have haH : Real.exp ∘ logObdrsAlphaHat C r c η lam k = dualObdrsAlphaHat C r c η lam k := by
    rw [logObdrsAlphaHat_eq_logSinkhornUpdate, exp_logSinkhornUpdate _ hr, hmap1, hbT,
      dualObdrsAlphaHat_eq_sinkhornUpdate]
  have hmap2 : (of fun p q ↦ -Cᵀ p q / overrelaxedTemp η lam k).map Real.exp =
      (obdrsKernel C η lam k)ᵀ := by
    rw [obdrsKernel_eq_gibbsKernel_overrelaxedTemp C hη hlam.le k, gibbsKernel_transpose]
    ext j i; simp
  have hbH : Real.exp ∘ logObdrsBetaHat C r c η lam k = dualObdrsBetaHat C r c η lam k := by
    rw [logObdrsBetaHat_eq_logSinkhornUpdate, exp_logSinkhornUpdate _ hc, hmap2, haH,
      dualObdrsBetaHat_eq_sinkhornUpdate]
  exact ⟨hbT, haH, hbH⟩

private theorem exp_logObdrsState_eq_dualObdrsState (C : Matrix ι κ ℝ) {r : ι → ℝ} {c : κ → ℝ}
    {η lam : ℝ} (hr : ∀ i, 0 < r i) (hc : ∀ j, 0 < c j) (hη : 0 < η) (hlam : 0 < lam) (k : ℕ) :
    Real.exp ∘ logObdrsAlphaPrev C r c η lam k = dualObdrsAlphaPrev C r c η lam k ∧
      Real.exp ∘ logObdrsBetaPrev C r c η lam k = dualObdrsBetaPrev C r c η lam k ∧
      Real.exp ∘ logObdrsBetaPrev2 C r c η lam k = dualObdrsBetaPrev2 C r c η lam k := by
  induction k with
  | zero => refine ⟨?_, ?_, ?_⟩ <;> (ext; simp)
  | succ k ih =>
    obtain ⟨_, haH, hbH⟩ := exp_logObdrs_sweeps C hr hc hη hlam ih.2.1 ih.2.2
    refine ⟨?_, ?_, by rw [logObdrsBetaPrev2_succ, dualObdrsBetaPrev2_succ]; exact ih.2.1⟩
    · ext i; simp only [Function.comp_apply, logObdrsAlphaPrev_succ, logObdrsAlpha_apply,
        dualObdrsAlphaPrev_succ, dualObdrsAlpha_apply]
      exact exp_linear_overrelax_eq_geomOverrelax lam (congrFun ih.1) (congrFun haH) i
    · ext j; simp only [Function.comp_apply, logObdrsBetaPrev_succ, logObdrsBeta_apply,
        dualObdrsBetaPrev_succ, dualObdrsBeta_apply]
      exact exp_linear_overrelax_eq_geomOverrelax lam (congrFun ih.2.1) (congrFun hbH) j

/-- **Exact log-domain equivalence for Dual O-BDRS.** Under `r > 0`, `c > 0`, `0 < η`, and
`0 < lam`, exponentiating the log-domain Dual O-BDRS iterates reproduces the multiplicative Dual
O-BDRS iterates `(α^k, β^k, α̂^k, β̂^k, β̃^{k-1})` exactly at every step `k`. -/
theorem exp_logObdrs_eq_dualObdrs (C : Matrix ι κ ℝ) {r : ι → ℝ} {c : κ → ℝ} {η lam : ℝ}
    (hr : ∀ i, 0 < r i) (hc : ∀ j, 0 < c j) (hη : 0 < η) (hlam : 0 < lam) (k : ℕ) :
    Real.exp ∘ logObdrsAlpha C r c η lam k = dualObdrsAlpha C r c η lam k ∧
      Real.exp ∘ logObdrsBeta C r c η lam k = dualObdrsBeta C r c η lam k ∧
      Real.exp ∘ logObdrsAlphaHat C r c η lam k = dualObdrsAlphaHat C r c η lam k ∧
      Real.exp ∘ logObdrsBetaHat C r c η lam k = dualObdrsBetaHat C r c η lam k ∧
      Real.exp ∘ logObdrsBetaTilde C r c η lam k = dualObdrsBetaTilde C r c η lam k := by
  obtain ⟨_, hbP, hbP2⟩ := exp_logObdrsState_eq_dualObdrsState C hr hc hη hlam k
  obtain ⟨haNext, hbNext, _⟩ := exp_logObdrsState_eq_dualObdrsState C hr hc hη hlam (k + 1)
  rw [logObdrsAlphaPrev_succ, dualObdrsAlphaPrev_succ] at haNext
  rw [logObdrsBetaPrev_succ, dualObdrsBetaPrev_succ] at hbNext
  obtain ⟨hbT, haH, hbH⟩ := exp_logObdrs_sweeps C hr hc hη hlam hbP hbP2
  exact ⟨haNext, hbNext, haH, hbH, hbT⟩

/-- At `lam = 1`, exponentiating the log-domain Dual O-BDRS iterates recovers Dual BDRS. -/
theorem exp_logObdrs_one_eq_dualBdrs (C : Matrix ι κ ℝ) {r : ι → ℝ} {c : κ → ℝ} {η : ℝ}
    (hr : ∀ i, 0 < r i) (hc : ∀ j, 0 < c j) (hη : 0 < η) (k : ℕ) :
    Real.exp ∘ logObdrsAlpha C r c η 1 k = dualBdrsA C r c η k ∧
      Real.exp ∘ logObdrsBeta C r c η 1 k = dualBdrsB C r c η k ∧
      Real.exp ∘ logObdrsAlphaHat C r c η 1 k = dualBdrsA C r c η k ∧
      Real.exp ∘ logObdrsBetaHat C r c η 1 k = dualBdrsB C r c η k ∧
      Real.exp ∘ logObdrsBetaTilde C r c η 1 k = dualBdrsT C r c η k := by
  obtain ⟨ha, hb, haH, hbH, hbT⟩ := exp_logObdrs_eq_dualObdrs C hr hc hη zero_lt_one k
  obtain ⟨ha1, hb1, haH1, hbH1, hbT1, _⟩ := dualObdrs_one_eq_dualBdrs C r c η k
  exact ⟨ha.trans ha1, hb.trans hb1, haH.trans haH1, hbH.trans hbH1, hbT.trans hbT1⟩

/-- Exact agreement between `logObdrsLowerBound` and `certLowerBound` on Dual O-BDRS. -/
theorem logObdrsLowerBound_eq_certLowerBound (C : Matrix ι κ ℝ) {r : ι → ℝ} {c : κ → ℝ}
    {η lam : ℝ} (hr : ∀ i, 0 < r i) (hc : ∀ j, 0 < c j) (hη : 0 < η) (hlam : 0 < lam) (k : ℕ) :
    logObdrsLowerBound C r c η lam k =
      certLowerBound r c (dualObdrsAlphaHat C r c η lam k) (dualObdrsBetaHat C r c η lam k)
        (overrelaxedTemp η lam k) := by
  obtain ⟨_, _, haH, hbH, _⟩ := exp_logObdrs_eq_dualObdrs C hr hc hη hlam k
  rw [logObdrsLowerBound_def, certLowerBound_def, unregularizedDualValue_def]
  congr 1
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hAi : Real.log (dualObdrsAlphaHat C r c η lam k i) = logObdrsAlphaHat C r c η lam k i := by
      rw [← congrFun haH i, Function.comp_apply, Real.log_exp]
    rw [certDualF_apply, hAi]
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hBj : dualObdrsBetaHat C r c η lam k j = Real.exp (logObdrsBetaHat C r c η lam k j) := by
      simpa [Function.comp_apply] using (congrFun hbH j).symm
    rw [certDualG_apply, hBj, Real.log_div (Real.exp_pos _).ne' (hc j).ne', Real.log_exp]

/-- Exact agreement between `logObdrsUpperBound` and `certUpperBound` on Dual O-BDRS. -/
theorem logObdrsUpperBound_eq_certUpperBound (C : Matrix ι κ ℝ) {r : ι → ℝ} {c : κ → ℝ}
    {η lam Ω : ℝ} (hr : ∀ i, 0 < r i) (hc : ∀ j, 0 < c j) (hη : 0 < η) (hlam : 0 < lam) (k : ℕ) :
    logObdrsUpperBound C r c η lam Ω k =
      certUpperBound C c (dualObdrsAlphaHat C r c η lam k) (dualObdrsBetaHat C r c η lam k)
        (dualObdrsBetaTilde C r c η lam k) (overrelaxedTemp η lam k) Ω := by
  obtain ⟨_, _, haH, _, hbT⟩ := exp_logObdrs_eq_dualObdrs C hr hc hη hlam k
  obtain ⟨_, hB⟩ := dualObdrs_cert_normalizations C r c hη hlam.le k
  rw [logObdrsUpperBound_def]
  exact stableUpperBound_eq_certUpperBound_of_exp C hc (congrFun haH) (congrFun hbT) hB

/-- **Exact agreement of log-domain and scaling-domain Dual O-BDRS certificate bounds.** -/
theorem logObdrsBounds_eq_certBounds (C : Matrix ι κ ℝ) {r : ι → ℝ} {c : κ → ℝ} {η lam Ω : ℝ}
    (hr : ∀ i, 0 < r i) (hc : ∀ j, 0 < c j) (hη : 0 < η) (hlam : 0 < lam) (k : ℕ) :
    logObdrsLowerBound C r c η lam k = certLowerBound r c (dualObdrsAlphaHat C r c η lam k)
        (dualObdrsBetaHat C r c η lam k) (overrelaxedTemp η lam k) ∧
      logObdrsUpperBound C r c η lam Ω k = certUpperBound C c (dualObdrsAlphaHat C r c η lam k)
        (dualObdrsBetaHat C r c η lam k) (dualObdrsBetaTilde C r c η lam k)
        (overrelaxedTemp η lam k) Ω :=
  ⟨logObdrsLowerBound_eq_certLowerBound C hr hc hη hlam k,
    logObdrsUpperBound_eq_certUpperBound C hr hc hη hlam k⟩

/-- Exponential log-domain representation of `certPlan` at Dual O-BDRS step `k`. -/
theorem certPlan_dualObdrs_eq_exp_logObdrs (C : Matrix ι κ ℝ) {r : ι → ℝ} {c : κ → ℝ}
    {η lam : ℝ} (hr : ∀ i, 0 < r i) (hc : ∀ j, 0 < c j) (hη : 0 < η) (hlam : 0 < lam) (k : ℕ) :
    certPlan C (dualObdrsAlphaHat C r c η lam k) (dualObdrsBetaTilde C r c η lam k)
        (overrelaxedTemp η lam k) =
      of fun i j ↦ Real.exp (logObdrsAlphaHat C r c η lam k i -
        C i j / overrelaxedTemp η lam k + logObdrsBetaTilde C r c η lam k j) := by
  obtain ⟨_, _, haH, _, hbT⟩ := exp_logObdrs_eq_dualObdrs C hr hc hη hlam k
  ext i j
  rw [certPlan_apply, of_apply, ← congrFun haH i, ← congrFun hbT j, Function.comp_apply,
    Function.comp_apply, gibbsKernel_apply, sub_eq_add_neg, Real.exp_add, Real.exp_add, neg_div]

/-- **Certified stopping soundness for log-domain Dual O-BDRS.** Whenever the log-domain duality
gap `logObdrsUpperBound C r c η lam Ω k - logObdrsLowerBound C r c η lam k` is at most `τ`, the
repaired plan `Zhat` belongs to `transportPolytope r c` and achieves suboptimality in `[0, τ]`. -/
theorem logObdrs_stopping_soundness (C : Matrix ι κ ℝ) {r : ι → ℝ} {c : κ → ℝ}
    {η lam Ω τ : ℝ} {k : ℕ} (hr : ∀ i, 0 < r i) (hc : ∀ j, 0 < c j) (hr_mass : ∑ i, r i = 1)
    (hc_mass : ∑ j, c j = 1) (hη : 0 < η) (hlam : 0 < lam) (hΩ : C.osc ≤ Ω)
    (hstop : logObdrsUpperBound C r c η lam Ω k - logObdrsLowerBound C r c η lam k ≤ τ) :
    let Zhat := certRepairedPlan C c (dualObdrsAlphaHat C r c η lam k)
      (dualObdrsBetaTilde C r c η lam k) (overrelaxedTemp η lam k)
    Zhat ∈ transportPolytope r c ∧
      0 ≤ C.unregularizedTransportCost Zhat - C.unregularizedTransportValue r c ∧
      C.unregularizedTransportCost Zhat - C.unregularizedTransportValue r c ≤ τ := by
  obtain ⟨hL_eq, hU_eq⟩ := logObdrsBounds_eq_certBounds C hr hc hη hlam (Ω := Ω) k
  obtain ⟨_, hmem, _, _, _, hgap0, hgap⟩ :=
    dualObdrs_primalDualCertificate C hr hc hr_mass hc_mass hη hlam hΩ k
  rw [hU_eq, hL_eq] at hstop
  exact ⟨hmem, hgap0, hgap.trans hstop⟩

/-- Specialization of `logObdrs_stopping_soundness` to `lam ∈ Set.Ico 1 2`. -/
theorem logObdrs_stopping_soundness_of_mem_Ico (C : Matrix ι κ ℝ) {r : ι → ℝ} {c : κ → ℝ}
    {η lam Ω τ : ℝ} {k : ℕ} (hr : ∀ i, 0 < r i) (hc : ∀ j, 0 < c j) (hr_mass : ∑ i, r i = 1)
    (hc_mass : ∑ j, c j = 1) (hη : 0 < η) (hlam : lam ∈ Ico (1 : ℝ) 2) (hΩ : C.osc ≤ Ω)
    (hstop : logObdrsUpperBound C r c η lam Ω k - logObdrsLowerBound C r c η lam k ≤ τ) :
    let αHat := dualObdrsAlphaHat C r c η lam k; let βTilde := dualObdrsBetaTilde C r c η lam k
    let Zhat := certRepairedPlan C c αHat βTilde (overrelaxedTemp η lam k)
    Zhat ∈ transportPolytope r c ∧
      0 ≤ C.unregularizedTransportCost Zhat - C.unregularizedTransportValue r c ∧
      C.unregularizedTransportCost Zhat - C.unregularizedTransportValue r c ≤ τ :=
  logObdrs_stopping_soundness C hr hc hr_mass hc_mass hη (zero_lt_one.trans_le hlam.1) hΩ hstop

end LogObdrsEquivalenceAndStopping
end LogDomainExecution

/-! ### 3. Concrete `2 × 2` intended-domain non-vacuity witness -/

section NonVacuityWitness

private def obdrsWitnessRow : Fin 2 → ℝ := fun i ↦ if i = 0 then (1 / 3 : ℝ) else 2 / 3
private def obdrsWitnessCol : Fin 2 → ℝ := fun j ↦ if j = 0 then (2 / 3 : ℝ) else 1 / 3
private def obdrsWitnessCost : Matrix (Fin 2) (Fin 2) ℝ :=
  of fun i j ↦ if i = j then (0 : ℝ) else 1

private theorem obdrsWitnessRow_pos (i : Fin 2) : 0 < obdrsWitnessRow i := by
  fin_cases i <;> norm_num [obdrsWitnessRow]
private theorem obdrsWitnessCol_pos (j : Fin 2) : 0 < obdrsWitnessCol j := by
  fin_cases j <;> norm_num [obdrsWitnessCol]
private theorem obdrsWitnessCost_mem_Icc (i j : Fin 2) :
    obdrsWitnessCost i j ∈ Icc (0 : ℝ) 1 := by
  fin_cases i <;> fin_cases j <;> simp [obdrsWitnessCost]

private theorem obdrsWitnessCost_osc : obdrsWitnessCost.osc = 1 := by
  apply le_antisymm (osc_le_one_of_mem_Icc obdrsWitnessCost_mem_Icc)
  have h01 := sub_le_osc obdrsWitnessCost 0 0 1 0
  norm_num [obdrsWitnessCost] at h01; exact h01

/-- **Concrete `2 × 2` non-degenerate Dual BDRS / Dual O-BDRS / log-domain witness.** Explicit
`[0, 1]` cost matrix `C` on `Fin 2 × Fin 2` with `C.osc = 1 > 0`, distinct positive unit-mass
marginals `r ≠ c`, `η = 1 > 0`, and `lam = 3 / 2 ∈ [1, 2)` on which the Dual BDRS certificate,
Dual O-BDRS certificate, and log-domain equivalence apply simultaneously at every step `k`. -/
theorem exists_nondegenerate_obdrs_certificate_witness :
    ∃ (C : Matrix (Fin 2) (Fin 2) ℝ) (r c : Fin 2 → ℝ) (η lam : ℝ),
      (∀ i, 0 < r i) ∧ (∀ j, 0 < c j) ∧ ∑ i, r i = 1 ∧ ∑ j, c j = 1 ∧ r ≠ c ∧
      (∀ i j, C i j ∈ Icc (0 : ℝ) 1) ∧ C.osc = 1 ∧ 0 < η ∧ lam ∈ Ico (1 : ℝ) 2 ∧ 1 < lam ∧
      (∀ k : ℕ,
        certRepairedPlan C c (dualBdrsA C r c η k) (dualBdrsT C r c η k)
            (invLinearTemp η k) ∈ transportPolytope r c ∧
        certLowerBound r c (dualBdrsA C r c η k) (dualBdrsB C r c η k)
            (invLinearTemp η k) ≤ C.unregularizedTransportValue r c ∧
        C.unregularizedTransportCost (certRepairedPlan C c (dualBdrsA C r c η k)
            (dualBdrsT C r c η k) (invLinearTemp η k)) ≤ certUpperBound C c (dualBdrsA C r c η k)
            (dualBdrsB C r c η k) (dualBdrsT C r c η k) (invLinearTemp η k) 1 ∧
        certRepairedPlan C c (dualObdrsAlphaHat C r c η lam k)
            (dualObdrsBetaTilde C r c η lam k) (overrelaxedTemp η lam k) ∈ transportPolytope r c ∧
        logObdrsLowerBound C r c η lam k ≤ C.unregularizedTransportValue r c ∧
        C.unregularizedTransportCost (certRepairedPlan C c (dualObdrsAlphaHat C r c η lam k)
            (dualObdrsBetaTilde C r c η lam k) (overrelaxedTemp η lam k)) ≤
          logObdrsUpperBound C r c η lam 1 k ∧
        Real.exp ∘ logObdrsAlpha C r c η lam k = dualObdrsAlpha C r c η lam k ∧
        Real.exp ∘ logObdrsBeta C r c η lam k = dualObdrsBeta C r c η lam k ∧
        Real.exp ∘ logObdrsAlphaHat C r c η lam k = dualObdrsAlphaHat C r c η lam k ∧
        Real.exp ∘ logObdrsBetaHat C r c η lam k = dualObdrsBetaHat C r c η lam k ∧
        Real.exp ∘ logObdrsBetaTilde C r c η lam k = dualObdrsBetaTilde C r c η lam k) := by
  have hr_mass : ∑ i : Fin 2, obdrsWitnessRow i = 1 := by
    norm_num [obdrsWitnessRow, Fin.sum_univ_two]
  have hc_mass : ∑ j : Fin 2, obdrsWitnessCol j = 1 := by
    norm_num [obdrsWitnessCol, Fin.sum_univ_two]
  have hrc_ne : obdrsWitnessRow ≠ obdrsWitnessCol := by
    intro h; have h0 := congrFun h 0; norm_num [obdrsWitnessRow, obdrsWitnessCol] at h0
  have hη : (0 : ℝ) < 1 := zero_lt_one
  have hlam_mem : (3 / 2 : ℝ) ∈ Ico (1 : ℝ) 2 := by constructor <;> norm_num
  have hlam_gt : (1 : ℝ) < 3 / 2 := by norm_num
  have hlam_pos : (0 : ℝ) < 3 / 2 := by norm_num
  have hΩ : obdrsWitnessCost.osc ≤ 1 := le_of_eq obdrsWitnessCost_osc
  refine ⟨obdrsWitnessCost, obdrsWitnessRow, obdrsWitnessCol, 1, 3 / 2,
    obdrsWitnessRow_pos, obdrsWitnessCol_pos, hr_mass, hc_mass, hrc_ne,
    obdrsWitnessCost_mem_Icc, obdrsWitnessCost_osc, hη, hlam_mem, hlam_gt, fun k ↦ ?_⟩
  obtain ⟨_, hmemB, hLB, _, hUB, _, _⟩ := dualBdrs_primalDualCertificate obdrsWitnessCost
    obdrsWitnessRow_pos obdrsWitnessCol_pos hr_mass hc_mass hη hΩ k
  obtain ⟨_, hmemO, hLO, _, hUO, _, _⟩ := dualObdrs_primalDualCertificate obdrsWitnessCost
    obdrsWitnessRow_pos obdrsWitnessCol_pos hr_mass hc_mass hη hlam_pos hΩ k
  obtain ⟨hL_eq, hU_eq⟩ := logObdrsBounds_eq_certBounds obdrsWitnessCost
    obdrsWitnessRow_pos obdrsWitnessCol_pos hη hlam_pos (Ω := 1) k
  obtain ⟨heA, heB, heAH, heBH, heBT⟩ := exp_logObdrs_eq_dualObdrs obdrsWitnessCost
    obdrsWitnessRow_pos obdrsWitnessCol_pos hη hlam_pos k
  rw [← hL_eq] at hLO; rw [← hU_eq] at hUO
  exact ⟨hmemB, hLB, hUB, hmemO, hLO, hUO, heA, heB, heAH, heBH, heBT⟩

end NonVacuityWitness

end Papers.arxiv_2609_33814
