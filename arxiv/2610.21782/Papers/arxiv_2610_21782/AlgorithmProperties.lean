module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andres Arcia-Lopez, Marek Gluza, Yudai
   Suzuki, Cyrus Mostajeran, "Quantum-compatible Riemannian conjugate gradient for ground-state
   preparation", arXiv:2610.21782 (v1), https://arxiv.org/abs/2610.21782. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_21782.Defs

/-!
# Algorithmic Properties of DB-QITE and QCGD (`arXiv:2610.21782v1`)

Algebraic, structural, and optimization properties of DB-QITE and QCGD:
1. **CGD direction expansion**: recursions for `qcgdCoeff` and `qcgdPhi`, Hermiticity of
   `qcgdPhi`, skew-Hermiticity of `cgdDir`, and `cgdDir H ρ₀ U γ k = -commutator H (qcgdPhi ...)`.
2. **Phase-coefficient relabeling**: equivalence of `qcgdTheta` and `qcgdThetaRaw` under
   `γ k ↦ γ k / √μ_k`, plus an explicit witness for the Eq. (30) (`main.tex`, line 290) `j = k`
   branch.
3. **Global-phase omission**: density, energy, fidelity, and vector-phase identities for leading
   and higher-order DB-QITE and QCGD.
4. **Reductions and energy dominance**: `k = 0` coincidence, `μ = 0` identity, `γ k = 0` fallback
   to DB-QITE, finite-grid energy dominance, and iterative argmin trajectories for Algorithm 1
   and Algorithm 2 (`dbqiteDefaultGrid`, `dbqiteGridIter`, `qcgdGridIter`).

## Source correspondence

`main.tex` (`arXiv:2610.21782v1`):
* Section 2.2 (Eqs. (12)--(13), `main.tex` lines 165--168; Algorithm 1, lines 177--191): leading
  DB-QITE global-phase omission and grid line-search iteration.
* Section 3.1 (Eqs. (24)--(25) and (29)--(31), `main.tex` lines 264--272, 285--297, 316;
  Algorithm 2, lines 299--314) and Section 3.2 (`main.tex` lines 333--337, 364, 393): CGD
  expansion, relabeling, leading QCGD phase omission, `k = 0`/`μ = 0`/`γ k = 0` reductions,
  20-point grid / 400-pair cardinality, monotonicity, and energy dominance.
* Appendix B.1 (`main.tex` lines 577--585) and Appendix B.2 (`main.tex` lines 602--610):
  higher-order DB-QITE and QCGD phase omission and `k = 0` reduction.
* Note: See `README.md#formalization-notes` for Eq. (30)'s `j = k` branch (`1` vs `√μ_k`).
-/

public section

namespace Papers.arxiv_2610_21782

open Matrix Complex

section CGDDirectionExpansion

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Momentum coefficients `qcgdCoeff γ k j` vanish whenever `k < j`. -/
theorem qcgdCoeff_eq_zero_of_lt (γ : ℕ → ℝ) {k j : ℕ} (hkj : k < j) : qcgdCoeff γ k j = 0 := by
  rw [qcgdCoeff_def]; split_ifs <;> [omega; rfl]

/-- Step relation `qcgdCoeff γ (k + 1) j = γ (k + 1) * qcgdCoeff γ k j` for `j ≤ k`. -/
theorem qcgdCoeff_succ_le (γ : ℕ → ℝ) {k j : ℕ} (hjk : j ≤ k) :
    qcgdCoeff γ (k + 1) j = γ (k + 1) * qcgdCoeff γ k j := by
  simp [qcgdCoeff_def, hjk, Nat.le_succ_of_le hjk, Finset.prod_Ioc_succ_top hjk, mul_comm]

/-- Base case `qcgdPhi ρ₀ U γ 0 = preparedDensity (U 0) ρ₀`. -/
@[simp]
theorem qcgdPhi_zero (ρ₀ : Matrix ι ι ℂ) (U : ℕ → Matrix.unitaryGroup ι ℂ) (γ : ℕ → ℝ) :
    qcgdPhi ρ₀ U γ 0 = preparedDensity (U 0) ρ₀ := by simp [qcgdPhi_def]

/-- Recursive step relation `qcgdPhi ... (k + 1) = ψ_{k+1} + γ_{k+1} • qcgdPhi ... k`. -/
@[simp]
theorem qcgdPhi_succ (ρ₀ : Matrix ι ι ℂ) (U : ℕ → Matrix.unitaryGroup ι ℂ) (γ : ℕ → ℝ)
    (k : ℕ) :
    qcgdPhi ρ₀ U γ (k + 1) =
      preparedDensity (U (k + 1)) ρ₀ + (γ (k + 1) : ℂ) • qcgdPhi ρ₀ U γ k := by
  rw [qcgdPhi_def, Finset.sum_range_succ, qcgdCoeff_self, Complex.ofReal_one, one_smul, add_comm]
  congr 1
  rw [qcgdPhi_def, Finset.smul_sum]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [qcgdCoeff_succ_le γ (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)), Complex.ofReal_mul,
    smul_smul]

/-- The effective generator `qcgdPhi ρ₀ U γ k` is Hermitian whenever `ρ₀` is Hermitian. -/
theorem qcgdPhi_isHermitian {ρ₀ : Matrix ι ι ℂ} (hρ : ρ₀.IsHermitian)
    (U : ℕ → Matrix.unitaryGroup ι ℂ) (γ : ℕ → ℝ) (k : ℕ) :
    (qcgdPhi ρ₀ U γ k).IsHermitian := by
  induction k with
  | zero => rw [qcgdPhi_zero]; exact preparedDensity_isHermitian hρ (U 0)
  | succ k ih =>
      rw [qcgdPhi_succ]
      refine (preparedDensity_isHermitian hρ (U (k + 1))).add ?_
      rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal,
        ih.eq]

omit [DecidableEq ι] in
private lemma neg_commutator_add_smul (H A B : Matrix ι ι ℂ) (r : ℝ) :
    -commutator H (A + (r : ℂ) • B) = -commutator H A + (r : ℂ) • (-commutator H B) := by
  simp only [commutator_def, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
    smul_neg, smul_sub]
  abel

/-- CGD search direction `cgdDir H ρ₀ U γ k` equals `-commutator H (qcgdPhi ρ₀ U γ k)`. -/
theorem cgdDir_eq_neg_commutator_qcgdPhi (H ρ₀ : Matrix ι ι ℂ)
    (U : ℕ → Matrix.unitaryGroup ι ℂ) (γ : ℕ → ℝ) (k : ℕ) :
    cgdDir H ρ₀ U γ k = -commutator H (qcgdPhi ρ₀ U γ k) := by
  induction k with
  | zero => rw [cgdDir_zero, qcgdPhi_zero]
  | succ k ih => rw [cgdDir_succ, qcgdPhi_succ, neg_commutator_add_smul, ih]

/-- Expanded form of the CGD search direction as a `qcgdCoeff`-weighted commutator sum. -/
theorem cgdDir_eq_neg_sum_commutator (H ρ₀ : Matrix ι ι ℂ)
    (U : ℕ → Matrix.unitaryGroup ι ℂ) (γ : ℕ → ℝ) (k : ℕ) :
    cgdDir H ρ₀ U γ k = -∑ j ∈ Finset.range (k + 1),
        (qcgdCoeff γ k j : ℂ) • commutator H (preparedDensity (U j) ρ₀) := by
  rw [cgdDir_eq_neg_commutator_qcgdPhi, qcgdPhi_def, commutator_def]
  simp only [Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul,
    ← Finset.sum_sub_distrib]
  congr 1; exact Finset.sum_congr rfl fun j _ ↦ by rw [commutator_def, ← smul_sub]

/-- `cgdDir H ρ₀ U γ k` is skew-Hermitian when `H` and `ρ₀` are Hermitian. -/
theorem isSkewHermitian_cgdDir {H ρ₀ : Matrix ι ι ℂ} (hH : H.IsHermitian)
    (hρ : ρ₀.IsHermitian) (U : ℕ → Matrix.unitaryGroup ι ℂ) (γ : ℕ → ℝ) (k : ℕ) :
    IsSkewHermitian (cgdDir H ρ₀ U γ k) := by
  rw [cgdDir_eq_neg_commutator_qcgdPhi, isSkewHermitian_def, commutator_def,
    Matrix.conjTranspose_neg, Matrix.conjTranspose_sub, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_mul, hH.eq, (qcgdPhi_isHermitian hρ U γ k).eq]
  abel

end CGDDirectionExpansion

section PhaseRelabeling

/-- At `μ_k = 0`, `qcgdTheta 0 γ k j = 0`. -/
@[simp]
theorem qcgdTheta_zero_left (γ : ℕ → ℝ) (k j : ℕ) : qcgdTheta 0 γ k j = 0 := by
  simp [qcgdTheta_def]

/-- At `μ_k = 0`, `qcgdThetaRaw 0 γ k j = 0`. -/
@[simp]
theorem qcgdThetaRaw_zero_left (γ : ℕ → ℝ) (k j : ℕ) : qcgdThetaRaw 0 γ k j = 0 := by
  simp [qcgdThetaRaw_def]

/-- At `j = k`, the unrelabelled phase angle `qcgdThetaRaw μ_k γ k k` equals `√μ_k`. -/
theorem qcgdThetaRaw_self (μ_k : ℝ) (γ : ℕ → ℝ) (k : ℕ) :
    qcgdThetaRaw μ_k γ k k = Real.sqrt μ_k := by simp [qcgdThetaRaw_def]

/-- At `j = k` and `μ_k ≠ 0`, `qcgdTheta μ_k γ k k = √μ_k`. -/
theorem qcgdTheta_self {μ_k : ℝ} (hμ : μ_k ≠ 0) (γ : ℕ → ℝ) (k : ℕ) :
    qcgdTheta μ_k γ k k = Real.sqrt μ_k := by simp [qcgdTheta_def, hμ]

/-- For `j < k` and `μ_k ≠ 0`, `qcgdTheta μ_k γ k j = ∏ i ∈ Finset.Ioc j k, γ i`. -/
theorem qcgdTheta_lt {μ_k : ℝ} (hμ : μ_k ≠ 0) (γ : ℕ → ℝ) {k j : ℕ} (hjk : j < k) :
    qcgdTheta μ_k γ k j = ∏ i ∈ Finset.Ioc j k, γ i := by simp [qcgdTheta_def, hμ, hjk]

/-- When `γ k = 0`, every memory phase angle `qcgdTheta μ_k γ k j` with `j < k` vanishes. -/
theorem qcgdTheta_eq_zero_of_gamma_zero {μ_k : ℝ} {γ : ℕ → ℝ} {k j : ℕ}
    (hγ : γ k = 0) (hjk : j < k) : qcgdTheta μ_k γ k j = 0 := by
  by_cases hμ : μ_k = 0
  · subst hμ; simp
  · rw [qcgdTheta_lt hμ γ hjk]
    exact Finset.prod_eq_zero (Finset.mem_Ioc.mpr ⟨hjk, le_rfl⟩) hγ

/-- For `0 < μ_k`, replacing `γ k` with `γ k / √μ_k` turns `qcgdThetaRaw` into `qcgdTheta`. -/
theorem qcgdTheta_relabel {μ_k : ℝ} (hμ : 0 < μ_k) (γ : ℕ → ℝ) (k j : ℕ) :
    qcgdTheta μ_k γ k j =
      qcgdThetaRaw μ_k (fun i ↦ if i = k then γ k / Real.sqrt μ_k else γ i) k j := by
  have hμne : μ_k ≠ 0 := hμ.ne'
  rcases lt_trichotomy j k with hjk | rfl | hkj
  · rw [qcgdTheta_lt hμne γ hjk, qcgdThetaRaw_def, qcgdCoeff_def]
    simp only [hjk.le, ↓reduceIte]
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_lt hjk
    have hm : j ≤ j + m := Nat.le_add_right j m
    have hprod : ∏ i ∈ Finset.Ioc j (j + m),
          (if i = j + m + 1 then γ (j + m + 1) / Real.sqrt μ_k else γ i) =
        ∏ i ∈ Finset.Ioc j (j + m), γ i := Finset.prod_congr rfl fun i hi ↦ by
      simp [Nat.ne_of_lt (Nat.lt_succ_of_le (Finset.mem_Ioc.mp hi).2)]
    rw [Finset.prod_Ioc_succ_top hm, Finset.prod_Ioc_succ_top hm, hprod]
    simp only [↓reduceIte]; field_simp [(Real.sqrt_pos.mpr hμ).ne']
  · rw [qcgdTheta_self hμne γ j, qcgdThetaRaw_self]
  · rw [qcgdTheta_def, qcgdThetaRaw_def, qcgdCoeff_eq_zero_of_lt _ hkj, mul_zero]
    simp [hμne, not_lt.mpr hkj.le, hkj.ne']

/-- At `μ_k = 0`, both `qcgdTheta` and `qcgdThetaRaw` vanish identically. -/
theorem qcgdTheta_relabel_zero (γ : ℕ → ℝ) (k j : ℕ) :
    qcgdTheta 0 γ k j = 0 ∧
      qcgdThetaRaw 0 (fun i ↦ if i = k then γ k / Real.sqrt 0 else γ i) k j = 0 := by simp

/-- For all `0 ≤ μ_k`, `qcgdTheta μ_k γ k j` equals `qcgdThetaRaw` under `γ k ↦ γ k / √μ_k`. -/
theorem qcgdTheta_relabel_nonneg {μ_k : ℝ} (hμ : 0 ≤ μ_k) (γ : ℕ → ℝ) (k j : ℕ) :
    qcgdTheta μ_k γ k j =
      qcgdThetaRaw μ_k (fun i ↦ if i = k then γ k / Real.sqrt μ_k else γ i) k j := by
  rcases eq_or_lt_of_le hμ with rfl | hpos
  · simp
  · exact qcgdTheta_relabel hpos γ k j

/-- Explicit witness at `μ_k = 4`, `k = 1`, `j = 1` showing `qcgdThetaRaw 4 γ 1 1 = 2 ≠ 1`. -/
theorem literal_eq290_branch_discrepancy (γ : ℕ → ℝ) :
    qcgdThetaRaw 4 γ 1 1 = 2 ∧ qcgdThetaRaw 4 γ 1 1 ≠ 1 := by
  rw [qcgdThetaRaw_self, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  exact ⟨rfl, by norm_num⟩

end PhaseRelabeling

section GlobalPhaseOmission

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Conjugating a Hermitian density `ρ₀` by `expHermitian t ρ₀ hρ` leaves `ρ₀` invariant. -/
theorem preparedDensity_expHermitian_self (t : ℝ) {ρ₀ : Matrix ι ι ℂ} (hρ : ρ₀.IsHermitian) :
    preparedDensity (expHermitian t ρ₀ hρ) ρ₀ = ρ₀ := by
  rw [preparedDensity_def, ← Matrix.UnitaryGroup.inv_val, ← expHermitian_neg,
    coe_expHermitian, coe_expHermitian]
  have hcomm : Commute (NormedSpace.exp (((t : ℂ) * Complex.I) • ρ₀)) ρ₀ :=
    Commute.exp_left ((Commute.refl ρ₀).smul_left _)
  rw [hcomm.eq, Matrix.mul_assoc, ← coe_expHermitian t ρ₀ hρ, ← coe_expHermitian (-t) ρ₀ hρ,
    ← Matrix.UnitaryGroup.mul_val, ← expHermitian_add, add_neg_cancel, expHermitian_zero,
    Matrix.UnitaryGroup.one_val, Matrix.mul_one]

/-- Right-multiplying `V` by `expHermitian t ρ₀ hρ` preserves `preparedDensity` of `ρ₀`. -/
theorem preparedDensity_mul_expHermitian_right (V : Matrix.unitaryGroup ι ℂ) (t : ℝ)
    {ρ₀ : Matrix ι ι ℂ} (hρ : ρ₀.IsHermitian) :
    preparedDensity (V * expHermitian t ρ₀ hρ) ρ₀ = preparedDensity V ρ₀ := by
  rw [preparedDensity_mul, preparedDensity_expHermitian_self t hρ]

/-- Density invariance under omitting a rightmost conjugated factor $U e^{it\rho_0} U^\dagger$. -/
theorem preparedDensity_mul_conj_expHermitian_right (V U : Matrix.unitaryGroup ι ℂ) (t : ℝ)
    {ρ₀ : Matrix ι ι ℂ} (hρ : ρ₀.IsHermitian) :
    preparedDensity (V * (U * expHermitian t ρ₀ hρ * U⁻¹) * U) ρ₀ =
      preparedDensity (V * U) ρ₀ := by
  rw [show V * (U * expHermitian t ρ₀ hρ * U⁻¹) * U = (V * U) * expHermitian t ρ₀ hρ by group,
    preparedDensity_mul_expHermitian_right]

/-- Energy invariance under omitting a rightmost conjugated factor $U e^{it\rho_0} U^\dagger$. -/
theorem energyCost_mul_conj_expHermitian_right (H : Matrix ι ι ℂ)
    (V U : Matrix.unitaryGroup ι ℂ) (t : ℝ) {ρ₀ : Matrix ι ι ℂ} (hρ : ρ₀.IsHermitian) :
    energyCost H ρ₀ (V * (U * expHermitian t ρ₀ hρ * U⁻¹) * U) = energyCost H ρ₀ (V * U) := by
  rw [energyCost_def, energyCost_def, preparedDensity_mul_conj_expHermitian_right]

private lemma pow_smul_pureDensity_succ (z : ℂ) {ψ₀ : ι → ℂ} (hψ : star ψ₀ ⬝ᵥ ψ₀ = 1)
    (n : ℕ) : (z • pureDensity ψ₀) ^ (n + 1) = z ^ (n + 1) • pureDensity ψ₀ := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [pow_succ, ih, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
        pureDensity_mul_pureDensity hψ, ← pow_succ]

/-- Projector formula $e^{i t |\psi_0\rangle\langle\psi_0|} = I + (e^{it} - 1)
|\psi_0\rangle\langle\psi_0|$ for unit-norm `ψ₀`. -/
theorem expHermitian_pureDensity_eq (t : ℝ) {ψ₀ : ι → ℂ} (hψ : star ψ₀ ⬝ᵥ ψ₀ = 1) :
    (expHermitian t (pureDensity ψ₀) (pureDensity_isHermitian ψ₀) : Matrix ι ι ℂ) =
      1 + (Complex.exp ((t : ℂ) * Complex.I) - 1) • pureDensity ψ₀ := by
  let z : ℂ := (t : ℂ) * Complex.I
  let P : Matrix ι ι ℂ := pureDensity ψ₀
  let f : ℕ → Matrix ι ι ℂ := fun n ↦ ((n.factorial : ℂ)⁻¹) • (z • P) ^ n
  rw [coe_expHermitian, NormedSpace.exp_eq_tsum (𝕂 := ℂ)]
  change (∑' n : ℕ, f n) = 1 + (Complex.exp z - 1) • P
  refine HasSum.tsum_eq (Pi.hasSum.mpr fun i ↦ Pi.hasSum.mpr fun j ↦ ?_)
  have hsumC : HasSum (fun n : ℕ ↦ (n.factorial : ℂ)⁻¹ * z ^ n) (Complex.exp z) := by
    have h0 := NormedSpace.expSeries_hasSum_exp (𝕂 := ℂ) z
    simp only [NormedSpace.expSeries_apply_eq, smul_eq_mul, ← Complex.exp_eq_exp_ℂ] at h0
    exact h0
  refine (hasSum_nat_add_iff' 1).mp ?_
  have htail' := (hasSum_nat_add_iff' 1).mpr (hsumC.mul_right (P i j))
  have hcongr : (fun n : ℕ ↦ ((n + 1).factorial : ℂ)⁻¹ * z ^ (n + 1) * P i j) =
      fun n : ℕ ↦ f (n + 1) i j := funext fun n ↦ by
    simp only [f, P, pow_smul_pureDensity_succ z hψ n, Matrix.smul_apply, smul_eq_mul, mul_assoc]
  have heq : Complex.exp z * P i j - ∑ x ∈ Finset.range 1, ((x.factorial : ℂ)⁻¹ * z ^ x) * P i j =
      (1 + (Complex.exp z - 1) • P) i j - ∑ x ∈ Finset.range 1, f x i j := by
    simp [f, Matrix.add_apply, Matrix.smul_apply]; ring
  rwa [hcongr, heq] at htail'

/-- Acting with `expHermitian t (pureDensity ψ₀)` on unit-norm `ψ₀` gives $e^{it} \psi_0$. -/
theorem expHermitian_pureDensity_mulVec_self (t : ℝ) {ψ₀ : ι → ℂ} (hψ : star ψ₀ ⬝ᵥ ψ₀ = 1) :
    (expHermitian t (pureDensity ψ₀) (pureDensity_isHermitian ψ₀) : Matrix ι ι ℂ) *ᵥ ψ₀ =
      Complex.exp ((t : ℂ) * Complex.I) • ψ₀ := by
  rw [expHermitian_pureDensity_eq t hψ, Matrix.add_mulVec, Matrix.one_mulVec,
    Matrix.smul_mulVec, pureDensity_mulVec_self hψ, sub_smul, one_smul, add_sub_cancel]

/-- Conjugated projector rotation $U e^{it\rho_0} U^\dagger$ acts on `preparedState U ψ₀` by
global phase $e^{it}$. -/
theorem conj_expHermitian_mulVec_preparedState (U : Matrix.unitaryGroup ι ℂ) (t : ℝ)
    {ψ₀ : ι → ℂ} (hψ : star ψ₀ ⬝ᵥ ψ₀ = 1) :
    ((U * expHermitian t (pureDensity ψ₀) (pureDensity_isHermitian ψ₀) * U⁻¹ :
        Matrix.unitaryGroup ι ℂ) : Matrix ι ι ℂ) *ᵥ preparedState U ψ₀ =
      Complex.exp ((t : ℂ) * Complex.I) • preparedState U ψ₀ := by
  have hmul : (U * expHermitian t (pureDensity ψ₀) (pureDensity_isHermitian ψ₀) * U⁻¹) * U =
      U * expHermitian t (pureDensity ψ₀) (pureDensity_isHermitian ψ₀) := by group
  rw [← preparedState_def (U * expHermitian t (pureDensity ψ₀)
      (pureDensity_isHermitian ψ₀) * U⁻¹), ← preparedState_mul, hmul, preparedState_mul,
    preparedState_def (expHermitian _ _ _), expHermitian_pureDensity_mulVec_self t hψ,
    preparedState_def, Matrix.mulVec_smul, ← preparedState_def]

/-- Vector-level global-phase equality when omitting a rightmost conjugated projector rotation. -/
theorem preparedState_mul_conj_expHermitian_right (V U : Matrix.unitaryGroup ι ℂ) (t : ℝ)
    {ψ₀ : ι → ℂ} (hψ : star ψ₀ ⬝ᵥ ψ₀ = 1) :
    preparedState (V * (U * expHermitian t (pureDensity ψ₀) (pureDensity_isHermitian ψ₀) *
        U⁻¹) * U) ψ₀ =
      Complex.exp ((t : ℂ) * Complex.I) • preparedState (V * U) ψ₀ := by
  rw [show V * (U * expHermitian t (pureDensity ψ₀) (pureDensity_isHermitian ψ₀) * U⁻¹) * U =
      (V * U) * expHermitian t (pureDensity ψ₀) (pureDensity_isHermitian ψ₀) by group,
    preparedState_mul, preparedState_def (expHermitian _ _ _),
    expHermitian_pureDensity_mulVec_self t hψ, preparedState_def, Matrix.mulVec_smul,
    ← preparedState_def]

/-- Fidelity invariance under omitting a rightmost conjugated phase factor on a pure state. -/
theorem stateFidelity_mul_conj_expHermitian_right (φ : ι → ℂ) (V U : Matrix.unitaryGroup ι ℂ)
    (t : ℝ) {ψ₀ : ι → ℂ} (hψ : star ψ₀ ⬝ᵥ ψ₀ = 1) :
    stateFidelity φ (preparedState (V * (U * expHermitian t (pureDensity ψ₀)
        (pureDensity_isHermitian ψ₀) * U⁻¹) * U) ψ₀) =
      stateFidelity φ (preparedState (V * U) ψ₀) := by
  rw [preparedState_mul_conj_expHermitian_right V U t hψ, stateFidelity_def, stateFidelity_def,
    dotProduct_smul, smul_eq_mul, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]

/-- Right-peeling step for `reflectionProdAsc` isolating the `Fin.last k` factor on the right. -/
theorem reflectionProdAsc_succ_right (ρ₀ : Matrix ι ι ℂ) (hρ : ρ₀.IsHermitian) (k : ℕ)
    (U : Fin (k + 1) → Matrix.unitaryGroup ι ℂ) (θ : Fin (k + 1) → ℝ) :
    reflectionProdAsc ρ₀ hρ (k + 1) U θ =
      reflectionProdAsc ρ₀ hρ k (fun j ↦ U j.castSucc) (fun j ↦ θ j.castSucc) *
        (U (Fin.last k) * expHermitian (-(θ (Fin.last k))) ρ₀ hρ * (U (Fin.last k))⁻¹) := by
  induction k with
  | zero => simp [reflectionProdAsc_succ, Fin.last_zero]
  | succ k ih =>
      rw [reflectionProdAsc_succ, ih (fun j ↦ U j.succ) (fun j ↦ θ j.succ), ← mul_assoc]
      congr 1; rw [reflectionProdAsc_succ]; rfl

section DensityEnergyPhase

variable (H ρ₀ : Matrix ι ι ℂ) (hH : H.IsHermitian) (hρ : ρ₀.IsHermitian)

/-- Leading DB-QITE factorization: `groupCommutatorUnitary` decomposes into `dbqiteStepUnitary`
followed by $U e^{-i\sqrt{\mu}\rho_0} U^\dagger$. -/
theorem groupCommutatorUnitary_eq_dbqiteStepUnitary_mul (μ : ℝ) (U : Matrix.unitaryGroup ι ℂ) :
    groupCommutatorUnitary μ hH (preparedDensity_isHermitian hρ U) =
      dbqiteStepUnitary H ρ₀ hH hρ μ U * (U * expHermitian (-Real.sqrt μ) ρ₀ hρ * U⁻¹) := by
  apply Subtype.ext
  simp only [coe_groupCommutatorUnitary, groupCommutator_def, dbqiteStepUnitary_def,
    Matrix.UnitaryGroup.mul_val, conj_expHermitian, coe_expHermitian, Complex.ofReal_neg, neg_mul]

/-- Leading DB-QITE density invariance under omitting the rightmost phase factor. -/
theorem preparedDensity_groupCommutatorUnitary_mul_eq_dbqiteStep (μ : ℝ)
    (U : Matrix.unitaryGroup ι ℂ) :
    preparedDensity (groupCommutatorUnitary μ hH (preparedDensity_isHermitian hρ U) * U) ρ₀ =
      preparedDensity (dbqiteStep H ρ₀ hH hρ μ U) ρ₀ := by
  rw [groupCommutatorUnitary_eq_dbqiteStepUnitary_mul, dbqiteStep_def]
  exact preparedDensity_mul_conj_expHermitian_right _ U (-Real.sqrt μ) hρ

/-- Leading DB-QITE energy invariance under omitting the rightmost phase factor. -/
theorem energyCost_groupCommutatorUnitary_mul_eq_dbqiteStep (μ : ℝ)
    (U : Matrix.unitaryGroup ι ℂ) :
    energyCost H ρ₀ (groupCommutatorUnitary μ hH (preparedDensity_isHermitian hρ U) * U) =
      energyCost H ρ₀ (dbqiteStep H ρ₀ hH hρ μ U) := by
  rw [energyCost_def, energyCost_def, preparedDensity_groupCommutatorUnitary_mul_eq_dbqiteStep]

/-- Higher-order DB-QITE factorization: `higherOrderCommutatorUnitary` decomposes into
`higherOrderDbqiteStepUnitary` followed by $U e^{i\sqrt{\mu}\rho_0} U^\dagger$. -/
theorem higherOrderCommutatorUnitary_eq_higherOrderDbqiteStepUnitary_mul (μ : ℝ)
    (U : Matrix.unitaryGroup ι ℂ) :
    higherOrderCommutatorUnitary μ hH (preparedDensity_isHermitian hρ U) =
      higherOrderDbqiteStepUnitary H ρ₀ hH hρ μ U *
        (U * expHermitian (Real.sqrt μ) ρ₀ hρ * U⁻¹) := by
  apply Subtype.ext
  simp only [coe_higherOrderCommutatorUnitary, higherOrderCommutator_def,
    higherOrderDbqiteStepUnitary_def, Matrix.UnitaryGroup.mul_val, conj_expHermitian,
    coe_expHermitian, neg_one_mul, one_mul]

/-- Higher-order DB-QITE density and energy invariance under omitting the rightmost phase
factor. -/
theorem higherOrderDbqite_phase_omission (μ : ℝ) (U : Matrix.unitaryGroup ι ℂ) :
    let uFull := higherOrderCommutatorUnitary μ hH (preparedDensity_isHermitian hρ U) * U
    let uRed := higherOrderDbqiteStepUnitary H ρ₀ hH hρ μ U * U
    preparedDensity uFull ρ₀ = preparedDensity uRed ρ₀ ∧
      energyCost H ρ₀ uFull = energyCost H ρ₀ uRed := by
  dsimp only; rw [higherOrderCommutatorUnitary_eq_higherOrderDbqiteStepUnitary_mul (hρ := hρ)]
  have hd := preparedDensity_mul_conj_expHermitian_right
    (higherOrderDbqiteStepUnitary H ρ₀ hH hρ μ U) U (Real.sqrt μ) hρ
  exact ⟨hd, by rw [energyCost_def, energyCost_def, hd]⟩

/-- Leading QCGD factorization: the `(k + 1)`-fold reflection product equals `qcgdStepUnitary`
followed by the rightmost conjugated phase factor at `U (Fin.last k)`. -/
theorem qcgdEq285_eq_qcgdStepUnitary_mul (k : ℕ) (U : Fin (k + 1) → Matrix.unitaryGroup ι ℂ)
    (μ : ℝ) (θ : Fin k → ℝ) :
    expHermitian (Real.sqrt μ) H hH *
        reflectionProdDesc ρ₀ hρ (k + 1) U (Fin.snoc θ (Real.sqrt μ)) *
        expHermitian (-Real.sqrt μ) H hH *
        reflectionProdAsc ρ₀ hρ (k + 1) U (Fin.snoc θ (Real.sqrt μ)) =
      qcgdStepUnitary H ρ₀ hH hρ k U μ θ *
        (U (Fin.last k) * expHermitian (-Real.sqrt μ) ρ₀ hρ * (U (Fin.last k))⁻¹) := by
  rw [reflectionProdDesc_succ, reflectionProdAsc_succ_right, qcgdStepUnitary_def]
  simp only [Fin.snoc_last, Fin.snoc_castSucc, mul_assoc]

/-- Leading QCGD density and energy invariance under omitting the rightmost phase factor. -/
theorem qcgd_phase_omission (k : ℕ) (U : Fin (k + 1) → Matrix.unitaryGroup ι ℂ) (μ : ℝ)
    (θ : Fin k → ℝ) :
    let fullStep := expHermitian (Real.sqrt μ) H hH *
      reflectionProdDesc ρ₀ hρ (k + 1) U (Fin.snoc θ (Real.sqrt μ)) *
      expHermitian (-Real.sqrt μ) H hH *
      reflectionProdAsc ρ₀ hρ (k + 1) U (Fin.snoc θ (Real.sqrt μ))
    let uRed := qcgdStepUnitary H ρ₀ hH hρ k U μ θ * U (Fin.last k)
    preparedDensity (fullStep * U (Fin.last k)) ρ₀ = preparedDensity uRed ρ₀ ∧
      energyCost H ρ₀ (fullStep * U (Fin.last k)) = energyCost H ρ₀ uRed := by
  dsimp only; rw [qcgdEq285_eq_qcgdStepUnitary_mul]
  have hd := preparedDensity_mul_conj_expHermitian_right
    (qcgdStepUnitary H ρ₀ hH hρ k U μ θ) (U (Fin.last k)) (-Real.sqrt μ) hρ
  exact ⟨hd, by rw [energyCost_def, energyCost_def, hd]⟩

/-- Higher-order QCGD factorization: `higherOrderQcgdFullStep` equals the `(k + 1)`-fold
golden-ratio reflection product. -/
theorem higherOrderQcgdFullStep_eq_prod (k : ℕ) (U : Fin (k + 1) → Matrix.unitaryGroup ι ℂ)
    (μ : ℝ) (θ : Fin k → ℝ) :
    higherOrderQcgdFullStep H ρ₀ hH hρ k U μ θ =
      expHermitian (goldenRatio * Real.sqrt μ) H hH *
        reflectionProdDesc ρ₀ hρ (k + 1) U
          (Fin.snoc (fun j ↦ goldenRatio * θ j) (goldenRatio * Real.sqrt μ)) *
        expHermitian (-Real.sqrt μ) H hH *
        reflectionProdAsc ρ₀ hρ (k + 1) U
          (Fin.snoc (fun j ↦ (1 + goldenRatio) * θ j) ((1 + goldenRatio) * Real.sqrt μ)) *
        expHermitian ((1 - goldenRatio) * Real.sqrt μ) H hH *
        reflectionProdAsc ρ₀ hρ (k + 1) U (Fin.snoc (fun j ↦ -(θ j)) (-Real.sqrt μ)) := by
  rw [higherOrderQcgdFullStep_def, higherOrderQcgdStepUnitary_def, reflectionProdDesc_succ,
    reflectionProdAsc_succ_right, reflectionProdAsc_succ_right]
  simp only [Fin.snoc_last, Fin.snoc_castSucc, neg_mul, neg_neg, mul_assoc]

/-- Higher-order QCGD density and energy invariance under omitting the rightmost phase factor. -/
theorem higherOrderQcgd_phase_omission (k : ℕ) (U : Fin (k + 1) → Matrix.unitaryGroup ι ℂ)
    (μ : ℝ) (θ : Fin k → ℝ) :
    let uFull := higherOrderQcgdFullStep H ρ₀ hH hρ k U μ θ * U (Fin.last k)
    let uRed := higherOrderQcgdStepUnitary H ρ₀ hH hρ k U μ θ * U (Fin.last k)
    preparedDensity uFull ρ₀ = preparedDensity uRed ρ₀ ∧
      energyCost H ρ₀ uFull = energyCost H ρ₀ uRed := by
  dsimp only; rw [higherOrderQcgdFullStep_def]
  have hd := preparedDensity_mul_conj_expHermitian_right
    (higherOrderQcgdStepUnitary H ρ₀ hH hρ k U μ θ) (U (Fin.last k)) (Real.sqrt μ) hρ
  exact ⟨hd, by rw [energyCost_def, energyCost_def, hd]⟩

end DensityEnergyPhase

section PureStatePhase

variable (H : Matrix ι ι ℂ) (hH : H.IsHermitian)

/-- Leading DB-QITE pure-state vector global phase and fidelity invariance. -/
theorem preparedState_groupCommutatorUnitary_mul_eq (μ : ℝ) (U : Matrix.unitaryGroup ι ℂ)
    {ψ₀ : ι → ℂ} (hψ : star ψ₀ ⬝ᵥ ψ₀ = 1) (φ : ι → ℂ) :
    let ψFull := preparedState (groupCommutatorUnitary μ hH
      (preparedDensity_isHermitian (pureDensity_isHermitian ψ₀) U) * U) ψ₀
    let ψRed := preparedState
      (dbqiteStep H (pureDensity ψ₀) hH (pureDensity_isHermitian ψ₀) μ U) ψ₀
    ψFull = Complex.exp ((-Real.sqrt μ : ℂ) * Complex.I) • ψRed ∧
      stateFidelity φ ψFull = stateFidelity φ ψRed := by
  dsimp only
  rw [groupCommutatorUnitary_eq_dbqiteStepUnitary_mul (hρ := pureDensity_isHermitian ψ₀),
    dbqiteStep_def]
  have hp := preparedState_mul_conj_expHermitian_right
    (dbqiteStepUnitary H (pureDensity ψ₀) hH (pureDensity_isHermitian ψ₀) μ U)
    U (-Real.sqrt μ) hψ
  rw [Complex.ofReal_neg] at hp
  exact ⟨hp, stateFidelity_mul_conj_expHermitian_right φ _ U (-Real.sqrt μ) hψ⟩

/-- Higher-order DB-QITE pure-state vector global phase and fidelity invariance. -/
theorem preparedState_higherOrderCommutatorUnitary_mul_eq (μ : ℝ) (U : Matrix.unitaryGroup ι ℂ)
    {ψ₀ : ι → ℂ} (hψ : star ψ₀ ⬝ᵥ ψ₀ = 1) (φ : ι → ℂ) :
    let ψFull := preparedState (higherOrderCommutatorUnitary μ hH
      (preparedDensity_isHermitian (pureDensity_isHermitian ψ₀) U) * U) ψ₀
    let ψRed := preparedState (higherOrderDbqiteStepUnitary H (pureDensity ψ₀) hH
      (pureDensity_isHermitian ψ₀) μ U * U) ψ₀
    ψFull = Complex.exp ((Real.sqrt μ : ℂ) * Complex.I) • ψRed ∧
      stateFidelity φ ψFull = stateFidelity φ ψRed := by
  dsimp only
  rw [higherOrderCommutatorUnitary_eq_higherOrderDbqiteStepUnitary_mul
    (hρ := pureDensity_isHermitian ψ₀)]
  exact ⟨preparedState_mul_conj_expHermitian_right _ U (Real.sqrt μ) hψ,
    stateFidelity_mul_conj_expHermitian_right φ _ U (Real.sqrt μ) hψ⟩

/-- Leading QCGD pure-state vector global phase and fidelity invariance under omitting the
rightmost phase factor. -/
theorem preparedState_qcgdEq285_mul_eq (k : ℕ) (U : Fin (k + 1) → Matrix.unitaryGroup ι ℂ)
    (μ : ℝ) (θ : Fin k → ℝ) {ψ₀ : ι → ℂ} (hψ : star ψ₀ ⬝ᵥ ψ₀ = 1) (φ : ι → ℂ) :
    let fullStep := expHermitian (Real.sqrt μ) H hH *
      reflectionProdDesc (pureDensity ψ₀) (pureDensity_isHermitian ψ₀) (k + 1) U
        (Fin.snoc θ (Real.sqrt μ)) *
      expHermitian (-Real.sqrt μ) H hH *
      reflectionProdAsc (pureDensity ψ₀) (pureDensity_isHermitian ψ₀) (k + 1) U
        (Fin.snoc θ (Real.sqrt μ))
    let ψRed := preparedState (qcgdStepUnitary H (pureDensity ψ₀) hH
      (pureDensity_isHermitian ψ₀) k U μ θ * U (Fin.last k)) ψ₀
    preparedState (fullStep * U (Fin.last k)) ψ₀ =
        Complex.exp ((-Real.sqrt μ : ℂ) * Complex.I) • ψRed ∧
      stateFidelity φ (preparedState (fullStep * U (Fin.last k)) ψ₀) = stateFidelity φ ψRed := by
  dsimp only; rw [qcgdEq285_eq_qcgdStepUnitary_mul]
  have hp := preparedState_mul_conj_expHermitian_right
    (qcgdStepUnitary H (pureDensity ψ₀) hH (pureDensity_isHermitian ψ₀) k U μ θ)
    (U (Fin.last k)) (-Real.sqrt μ) hψ
  rw [Complex.ofReal_neg] at hp
  exact ⟨hp, stateFidelity_mul_conj_expHermitian_right φ _ (U (Fin.last k)) (-Real.sqrt μ) hψ⟩

/-- Higher-order QCGD pure-state vector global phase and fidelity invariance. -/
theorem preparedState_higherOrderQcgdFullStep_mul_eq (k : ℕ)
    (U : Fin (k + 1) → Matrix.unitaryGroup ι ℂ) (μ : ℝ) (θ : Fin k → ℝ) {ψ₀ : ι → ℂ}
    (hψ : star ψ₀ ⬝ᵥ ψ₀ = 1) (φ : ι → ℂ) :
    let ψFull := preparedState (higherOrderQcgdFullStep H (pureDensity ψ₀) hH
      (pureDensity_isHermitian ψ₀) k U μ θ * U (Fin.last k)) ψ₀
    let ψRed := preparedState (higherOrderQcgdStepUnitary H (pureDensity ψ₀) hH
      (pureDensity_isHermitian ψ₀) k U μ θ * U (Fin.last k)) ψ₀
    ψFull = Complex.exp ((Real.sqrt μ : ℂ) * Complex.I) • ψRed ∧
      stateFidelity φ ψFull = stateFidelity φ ψRed := by
  dsimp only; rw [higherOrderQcgdFullStep_def]
  exact ⟨preparedState_mul_conj_expHermitian_right _ (U (Fin.last k)) (Real.sqrt μ) hψ,
    stateFidelity_mul_conj_expHermitian_right φ _ (U (Fin.last k)) (Real.sqrt μ) hψ⟩

end PureStatePhase

end GlobalPhaseOmission

section ReductionsAndEnergyDominance

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- When all angles vanish, `reflectionProdDesc` reduces to `1`. -/
theorem reflectionProdDesc_eq_one_of_eq_zero (ρ₀ : Matrix ι ι ℂ) (hρ : ρ₀.IsHermitian)
    {k : ℕ} (U : Fin k → Matrix.unitaryGroup ι ℂ) {θ : Fin k → ℝ} (hθ : ∀ j, θ j = 0) :
    reflectionProdDesc ρ₀ hρ k U θ = 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
      rw [reflectionProdDesc_succ, hθ (Fin.last k), expHermitian_zero, mul_one, mul_inv_cancel,
        one_mul]
      exact ih (fun j ↦ U j.castSucc) (fun j ↦ hθ j.castSucc)

/-- Zero-angle specialization of `reflectionProdDesc`. -/
@[simp]
theorem reflectionProdDesc_zero_angles (ρ₀ : Matrix ι ι ℂ) (hρ : ρ₀.IsHermitian) (k : ℕ)
    (U : Fin k → Matrix.unitaryGroup ι ℂ) : reflectionProdDesc ρ₀ hρ k U (fun _ ↦ 0) = 1 :=
  reflectionProdDesc_eq_one_of_eq_zero ρ₀ hρ U fun _ ↦ rfl

/-- When all angles vanish, `reflectionProdAsc` reduces to `1`. -/
theorem reflectionProdAsc_eq_one_of_eq_zero (ρ₀ : Matrix ι ι ℂ) (hρ : ρ₀.IsHermitian)
    {k : ℕ} (U : Fin k → Matrix.unitaryGroup ι ℂ) {θ : Fin k → ℝ} (hθ : ∀ j, θ j = 0) :
    reflectionProdAsc ρ₀ hρ k U θ = 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
      rw [reflectionProdAsc_succ, hθ 0, neg_zero, expHermitian_zero, mul_one, mul_inv_cancel,
        one_mul]
      exact ih (fun j ↦ U j.succ) (fun j ↦ hθ j.succ)

/-- Zero-angle specialization of `reflectionProdAsc`. -/
@[simp]
theorem reflectionProdAsc_zero_angles (ρ₀ : Matrix ι ι ℂ) (hρ : ρ₀.IsHermitian) (k : ℕ)
    (U : Fin k → Matrix.unitaryGroup ι ℂ) : reflectionProdAsc ρ₀ hρ k U (fun _ ↦ 0) = 1 :=
  reflectionProdAsc_eq_one_of_eq_zero ρ₀ hρ U fun _ ↦ rfl

section StepReductions

variable (H ρ₀ : Matrix ι ι ℂ) (hH : H.IsHermitian) (hρ : ρ₀.IsHermitian)

/-- For `0 ≤ μ`, `qcgdStepWithParams` equals `qcgdStepUnitary` at the relabeled `qcgdThetaRaw`
angles. -/
theorem qcgdStepWithParams_eq_qcgdStepUnitary_qcgdThetaRaw (k : ℕ)
    (U : Fin (k + 1) → Matrix.unitaryGroup ι ℂ) {μ : ℝ} (hμ : 0 ≤ μ) (γ : ℕ → ℝ) :
    qcgdStepWithParams H ρ₀ hH hρ k U μ γ =
      qcgdStepUnitary H ρ₀ hH hρ k U μ
        (fun j ↦ qcgdThetaRaw μ (fun i ↦ if i = k then γ k / Real.sqrt μ else γ i) k j.1) := by
  rw [qcgdStepWithParams_def]; congr 1; funext j; exact qcgdTheta_relabel_nonneg hμ γ k j.1

/-- At `k = 0`, `qcgdStepUnitary` coincides with `dbqiteStepUnitary`. -/
theorem qcgdStepUnitary_zero (U : Fin 1 → Matrix.unitaryGroup ι ℂ) (μ : ℝ) (θ : Fin 0 → ℝ) :
    qcgdStepUnitary H ρ₀ hH hρ 0 U μ θ = dbqiteStepUnitary H ρ₀ hH hρ μ (U 0) := by
  rw [qcgdStepUnitary_def, dbqiteStepUnitary_def, reflectionProdDesc_zero, reflectionProdAsc_zero,
    Fin.last_zero, mul_one, mul_one]

/-- At `k = 0`, `qcgdStepWithParams` coincides with `dbqiteStepUnitary`. -/
theorem qcgdStepWithParams_zero (U : Fin 1 → Matrix.unitaryGroup ι ℂ) (μ : ℝ) (γ : ℕ → ℝ) :
    qcgdStepWithParams H ρ₀ hH hρ 0 U μ γ = dbqiteStepUnitary H ρ₀ hH hρ μ (U 0) := by
  rw [qcgdStepWithParams_def, qcgdStepUnitary_zero]

/-- After one iteration (`k = 1`), `qcgdIter` and `dbqiteIter` produce the exact same unitary. -/
theorem qcgdIter_one_eq_dbqiteIter_one (U₀ : Matrix.unitaryGroup ι ℂ) (μ γ : ℕ → ℝ) :
    qcgdIter H ρ₀ hH hρ U₀ μ γ 1 = dbqiteIter H ρ₀ hH hρ U₀ μ 1 := by
  rw [qcgdIter_succ, qcgdStepWithParams_zero, Fin.val_zero, qcgdIter_zero, dbqiteIter_succ,
    dbqiteIter_zero, dbqiteStep_def]

/-- At `k = 0`, `higherOrderQcgdStepUnitary` coincides with `higherOrderDbqiteStepUnitary`. -/
theorem higherOrderQcgdStepUnitary_zero (U : Fin 1 → Matrix.unitaryGroup ι ℂ) (μ : ℝ)
    (θ : Fin 0 → ℝ) :
    higherOrderQcgdStepUnitary H ρ₀ hH hρ 0 U μ θ =
      higherOrderDbqiteStepUnitary H ρ₀ hH hρ μ (U 0) := by
  rw [higherOrderQcgdStepUnitary_def, higherOrderDbqiteStepUnitary_def, reflectionProdDesc_zero,
    reflectionProdAsc_zero, reflectionProdAsc_zero, Fin.last_zero, mul_one, mul_one, mul_one]

/-- At `k = 0`, `higherOrderQcgdStepWithParams` coincides with `higherOrderDbqiteStepUnitary`. -/
theorem higherOrderQcgdStepWithParams_zero (U : Fin 1 → Matrix.unitaryGroup ι ℂ) (μ : ℝ)
    (γ : ℕ → ℝ) :
    higherOrderQcgdStepWithParams H ρ₀ hH hρ 0 U μ γ =
      higherOrderDbqiteStepUnitary H ρ₀ hH hρ μ (U 0) := by
  rw [higherOrderQcgdStepWithParams_def, higherOrderQcgdStepUnitary_zero]

/-- After one iteration (`k = 1`), `higherOrderQcgdIter` and `higherOrderDbqiteIter` coincide. -/
theorem higherOrderQcgdIter_one_eq_higherOrderDbqiteIter_one (U₀ : Matrix.unitaryGroup ι ℂ)
    (μ γ : ℕ → ℝ) :
    higherOrderQcgdIter H ρ₀ hH hρ U₀ μ γ 1 = higherOrderDbqiteIter H ρ₀ hH hρ U₀ μ 1 := by
  rw [higherOrderQcgdIter_succ, higherOrderQcgdStepWithParams_zero, Fin.val_zero,
    higherOrderQcgdIter_zero, higherOrderDbqiteIter_succ, higherOrderDbqiteIter_zero]

/-- At zero step size `μ = 0`, `dbqiteStepUnitary` equals the identity `1`. -/
@[simp] theorem dbqiteStepUnitary_zero_step (U : Matrix.unitaryGroup ι ℂ) :
    dbqiteStepUnitary H ρ₀ hH hρ 0 U = 1 := by simp [dbqiteStepUnitary_def]

/-- At zero step size `μ = 0`, `higherOrderDbqiteStepUnitary` equals the identity `1`. -/
@[simp] theorem higherOrderDbqiteStepUnitary_zero_step (U : Matrix.unitaryGroup ι ℂ) :
    higherOrderDbqiteStepUnitary H ρ₀ hH hρ 0 U = 1 := by simp [higherOrderDbqiteStepUnitary_def]

/-- At zero step size `μ = 0`, `qcgdStepWithParams` equals the identity `1` for any `γ`. -/
@[simp] theorem qcgdStepWithParams_zero_step (k : ℕ)
    (U : Fin (k + 1) → Matrix.unitaryGroup ι ℂ) (γ : ℕ → ℝ) :
    qcgdStepWithParams H ρ₀ hH hρ k U 0 γ = 1 := by
  rw [qcgdStepWithParams_def, qcgdStepUnitary_def]
  simp [reflectionProdDesc_eq_one_of_eq_zero, reflectionProdAsc_eq_one_of_eq_zero]

/-- At zero step size `μ = 0`, `higherOrderQcgdStepWithParams` equals `1` for any `γ`. -/
@[simp] theorem higherOrderQcgdStepWithParams_zero_step (k : ℕ)
    (U : Fin (k + 1) → Matrix.unitaryGroup ι ℂ) (γ : ℕ → ℝ) :
    higherOrderQcgdStepWithParams H ρ₀ hH hρ k U 0 γ = 1 := by
  rw [higherOrderQcgdStepWithParams_def, higherOrderQcgdStepUnitary_def]
  simp [reflectionProdDesc_eq_one_of_eq_zero, reflectionProdAsc_eq_one_of_eq_zero]

/-- When `γ k = 0`, memory angles vanish and `qcgdStepWithParams` equals `dbqiteStepUnitary`. -/
theorem qcgdStepWithParams_gamma_zero (k : ℕ) (U : Fin (k + 1) → Matrix.unitaryGroup ι ℂ)
    (μ : ℝ) {γ : ℕ → ℝ} (hγ : γ k = 0) :
    qcgdStepWithParams H ρ₀ hH hρ k U μ γ = dbqiteStepUnitary H ρ₀ hH hρ μ (U (Fin.last k)) := by
  have hθ : ∀ j : Fin k, qcgdTheta μ γ k j.1 = 0 := fun j ↦ qcgdTheta_eq_zero_of_gamma_zero hγ j.2
  rw [qcgdStepWithParams_def, qcgdStepUnitary_def, dbqiteStepUnitary_def,
    reflectionProdDesc_eq_one_of_eq_zero _ _ _ hθ,
    reflectionProdAsc_eq_one_of_eq_zero _ _ _ hθ, mul_one, mul_one]

/-- When `γ k = 0`, `higherOrderQcgdStepWithParams` reduces to `higherOrderDbqiteStepUnitary`. -/
theorem higherOrderQcgdStepWithParams_gamma_zero (k : ℕ)
    (U : Fin (k + 1) → Matrix.unitaryGroup ι ℂ) (μ : ℝ) {γ : ℕ → ℝ} (hγ : γ k = 0) :
    higherOrderQcgdStepWithParams H ρ₀ hH hρ k U μ γ =
      higherOrderDbqiteStepUnitary H ρ₀ hH hρ μ (U (Fin.last k)) := by
  have hθ : ∀ j : Fin k, qcgdTheta μ γ k j.1 = 0 := fun j ↦ qcgdTheta_eq_zero_of_gamma_zero hγ j.2
  rw [higherOrderQcgdStepWithParams_def, higherOrderQcgdStepUnitary_def,
    higherOrderDbqiteStepUnitary_def,
    reflectionProdDesc_eq_one_of_eq_zero _ _ _ (fun j ↦ by simp [hθ]),
    reflectionProdAsc_eq_one_of_eq_zero _ _ _ (fun j ↦ by simp [hθ]),
    reflectionProdAsc_eq_one_of_eq_zero _ _ _ (fun j ↦ by simp [hθ]), mul_one, mul_one, mul_one]

section GridDominance

variable (k : ℕ) (U : Fin (k + 1) → Matrix.unitaryGroup ι ℂ) (γHist : ℕ → ℝ) (Gμ Gγ : Finset ℝ)

/-- Whenever `0 ∈ Gγ`, minimal QCGD energy over `Gμ ×ˢ Gγ` is `≤` minimal DB-QITE energy. -/
theorem qcgd_grid_energy_le_dbqite (hGμ : Gμ.Nonempty) (h0γ : (0 : ℝ) ∈ Gγ) :
    (Gμ ×ˢ Gγ).inf' (hGμ.product ⟨0, h0γ⟩) (fun p ↦ energyCost H ρ₀
        (qcgdStepWithParams H ρ₀ hH hρ k U p.1 (Function.update γHist k p.2) * U (Fin.last k))) ≤
      Gμ.inf' hGμ (fun μ ↦ energyCost H ρ₀ (dbqiteStep H ρ₀ hH hρ μ (U (Fin.last k)))) := by
  refine Finset.le_inf' hGμ _ fun μ hμ ↦
    (Finset.inf'_le (b := (μ, (0 : ℝ))) _ (Finset.mem_product.mpr ⟨hμ, h0γ⟩)).trans_eq ?_
  rw [qcgdStepWithParams_gamma_zero H ρ₀ hH hρ k U μ (Function.update_self k 0 γHist),
    dbqiteStep_def]

/-- Whenever `0 ∈ Gμ`, minimal QCGD energy over `Gμ ×ˢ Gγ` is `≤` `energyCost H ρ₀ (U_k)`. -/
theorem qcgd_grid_energy_le_init (h0μ : (0 : ℝ) ∈ Gμ) (hGγ : Gγ.Nonempty) :
    (Gμ ×ˢ Gγ).inf' (Finset.Nonempty.product ⟨0, h0μ⟩ hGγ) (fun p ↦ energyCost H ρ₀
        (qcgdStepWithParams H ρ₀ hH hρ k U p.1 (Function.update γHist k p.2) * U (Fin.last k))) ≤
      energyCost H ρ₀ (U (Fin.last k)) := by
  rcases hGγ with ⟨γ₀, hγ₀⟩
  refine (Finset.inf'_le (b := ((0 : ℝ), γ₀)) _ (Finset.mem_product.mpr ⟨h0μ, hγ₀⟩)).trans_eq ?_
  rw [qcgdStepWithParams_zero_step, one_mul]

/-- Whenever `0 ∈ Gγ`, minimal higher-order QCGD energy over `Gμ ×ˢ Gγ` is `≤` minimal
higher-order DB-QITE energy over `Gμ`. -/
theorem higherOrderQcgd_grid_energy_le_higherOrderDbqite (hGμ : Gμ.Nonempty)
    (h0γ : (0 : ℝ) ∈ Gγ) :
    (Gμ ×ˢ Gγ).inf' (hGμ.product ⟨0, h0γ⟩) (fun p ↦ energyCost H ρ₀
        (higherOrderQcgdStepWithParams H ρ₀ hH hρ k U p.1 (Function.update γHist k p.2) *
          U (Fin.last k))) ≤
      Gμ.inf' hGμ (fun μ ↦ energyCost H ρ₀
        (higherOrderDbqiteStepUnitary H ρ₀ hH hρ μ (U (Fin.last k)) * U (Fin.last k))) := by
  refine Finset.le_inf' hGμ _ fun μ hμ ↦
    (Finset.inf'_le (b := (μ, (0 : ℝ))) _ (Finset.mem_product.mpr ⟨hμ, h0γ⟩)).trans_eq ?_
  rw [higherOrderQcgdStepWithParams_gamma_zero H ρ₀ hH hρ k U μ (Function.update_self k 0 γHist)]

/-- Whenever `0 ∈ Gμ`, minimal higher-order QCGD energy over `Gμ ×ˢ Gγ` is `≤` current energy. -/
theorem higherOrderQcgd_grid_energy_le_init (h0μ : (0 : ℝ) ∈ Gμ) (hGγ : Gγ.Nonempty) :
    (Gμ ×ˢ Gγ).inf' (Finset.Nonempty.product ⟨0, h0μ⟩ hGγ) (fun p ↦ energyCost H ρ₀
        (higherOrderQcgdStepWithParams H ρ₀ hH hρ k U p.1 (Function.update γHist k p.2) *
          U (Fin.last k))) ≤
      energyCost H ρ₀ (U (Fin.last k)) := by
  rcases hGγ with ⟨γ₀, hγ₀⟩
  refine (Finset.inf'_le (b := ((0 : ℝ), γ₀)) _ (Finset.mem_product.mpr ⟨h0μ, hγ₀⟩)).trans_eq ?_
  rw [higherOrderQcgdStepWithParams_zero_step, one_mul]

end GridDominance

section IterativeGridAlgorithms

/-- Equally spaced 20-point parameter grid in `[0, 0.5]` used in Section 3.2 (lines 333--337):
$\{i / 38 : 0 \le i < 20\}$. -/
noncomputable def dbqiteDefaultGrid : Finset ℝ :=
  (Finset.range 20).image fun i : ℕ ↦ (i : ℝ) / 38

/-- `dbqiteDefaultGrid` has cardinality 20. -/
theorem dbqiteDefaultGrid_card : dbqiteDefaultGrid.card = 20 := by
  rw [dbqiteDefaultGrid, Finset.card_image_of_injective _ (fun a b hab ↦ by
    have : (a : ℝ) = (b : ℝ) := by linarith
    exact Nat.cast_injective this), Finset.card_range]

/-- The 2D QCGD search grid `dbqiteDefaultGrid ×ˢ dbqiteDefaultGrid` has 400 candidate pairs
(Section 3.2, line 337). -/
theorem qcgdDefaultGrid_card : (dbqiteDefaultGrid ×ˢ dbqiteDefaultGrid).card = 400 := by
  rw [Finset.card_product, dbqiteDefaultGrid_card]

/-- `0` belongs to `dbqiteDefaultGrid`. -/
theorem zero_mem_dbqiteDefaultGrid : (0 : ℝ) ∈ dbqiteDefaultGrid :=
  Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (by norm_num), by norm_num⟩

/-- Every element of `dbqiteDefaultGrid` lies in `[0, 1 / 2]`. -/
theorem mem_dbqiteDefaultGrid_bounds {x : ℝ} (hx : x ∈ dbqiteDefaultGrid) :
    0 ≤ x ∧ x ≤ 1 / 2 := by
  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
  have hi_lt : i < 20 := Finset.mem_range.mp hi
  have hi_le : (i : ℝ) ≤ 19 := by exact_mod_cast Nat.lt_succ_iff.mp hi_lt
  constructor <;> linarith

variable (H ρ₀ : Matrix ι ι ℂ) (hH : H.IsHermitian) (hρ : ρ₀.IsHermitian)

/-- Deterministic grid-argmin step size $\mu_k \in G_\mu$ minimizing
`energyCost H ρ₀ (dbqiteStep ... μ U)` (Algorithm 1, line 6). -/
noncomputable def dbqiteGridStep (Gμ : Finset ℝ) (hGμ : Gμ.Nonempty)
    (U : Matrix.unitaryGroup ι ℂ) : ℝ :=
  (Finset.exists_min_image Gμ (fun μ ↦ energyCost H ρ₀ (dbqiteStep H ρ₀ hH hρ μ U)) hGμ).choose

/-- `dbqiteGridStep` belongs to `Gμ`. -/
theorem dbqiteGridStep_mem (Gμ : Finset ℝ) (hGμ : Gμ.Nonempty) (U : Matrix.unitaryGroup ι ℂ) :
    dbqiteGridStep H ρ₀ hH hρ Gμ hGμ U ∈ Gμ :=
  (Finset.exists_min_image Gμ _ hGμ).choose_spec.1

/-- Optimality of `dbqiteGridStep` on `Gμ`. -/
theorem energyCost_dbqiteGridStep_le (Gμ : Finset ℝ) (hGμ : Gμ.Nonempty)
    (U : Matrix.unitaryGroup ι ℂ) {μ : ℝ} (hμ : μ ∈ Gμ) :
    energyCost H ρ₀ (dbqiteStep H ρ₀ hH hρ (dbqiteGridStep H ρ₀ hH hρ Gμ hGμ U) U) ≤
      energyCost H ρ₀ (dbqiteStep H ρ₀ hH hρ μ U) := by
  dsimp only [dbqiteGridStep]
  exact (Finset.exists_min_image Gμ
    (fun μ ↦ energyCost H ρ₀ (dbqiteStep H ρ₀ hH hρ μ U)) hGμ).choose_spec.2 μ hμ

/-- Full Algorithm 1 unitary trajectory generated by selecting `dbqiteGridStep` at each step. -/
noncomputable def dbqiteGridIter (Gμ : Finset ℝ) (hGμ : Gμ.Nonempty)
    (U₀ : Matrix.unitaryGroup ι ℂ) : ℕ → Matrix.unitaryGroup ι ℂ
  | 0 => U₀
  | k + 1 =>
      let Uk := dbqiteGridIter Gμ hGμ U₀ k
      dbqiteStep H ρ₀ hH hρ (dbqiteGridStep H ρ₀ hH hρ Gμ hGμ Uk) Uk

/-- Base case `dbqiteGridIter ... 0 = U₀`. -/
@[simp] theorem dbqiteGridIter_zero (Gμ : Finset ℝ) (hGμ : Gμ.Nonempty)
    (U₀ : Matrix.unitaryGroup ι ℂ) : dbqiteGridIter H ρ₀ hH hρ Gμ hGμ U₀ 0 = U₀ := by rfl

/-- Step case for `dbqiteGridIter`. -/
theorem dbqiteGridIter_succ (Gμ : Finset ℝ) (hGμ : Gμ.Nonempty)
    (U₀ : Matrix.unitaryGroup ι ℂ) (k : ℕ) :
    dbqiteGridIter H ρ₀ hH hρ Gμ hGμ U₀ (k + 1) =
      dbqiteStep H ρ₀ hH hρ
          (dbqiteGridStep H ρ₀ hH hρ Gμ hGμ (dbqiteGridIter H ρ₀ hH hρ Gμ hGμ U₀ k))
          (dbqiteGridIter H ρ₀ hH hρ Gμ hGμ U₀ k) := by rfl

/-- Monotonicity of Algorithm 1: when `0 ∈ Gμ`, each iteration does not increase energy. -/
theorem energyCost_dbqiteGridIter_succ_le (Gμ : Finset ℝ) (hGμ : Gμ.Nonempty)
    (h0μ : (0 : ℝ) ∈ Gμ) (U₀ : Matrix.unitaryGroup ι ℂ) (k : ℕ) :
    energyCost H ρ₀ (dbqiteGridIter H ρ₀ hH hρ Gμ hGμ U₀ (k + 1)) ≤
      energyCost H ρ₀ (dbqiteGridIter H ρ₀ hH hρ Gμ hGμ U₀ k) := by
  rw [dbqiteGridIter_succ]
  refine (energyCost_dbqiteGridStep_le H ρ₀ hH hρ Gμ hGμ _ h0μ).trans_eq ?_
  rw [dbqiteStep_def, dbqiteStepUnitary_zero_step, one_mul]

/-- Deterministic 2D grid-argmin pair `(μ_k, γ_k) ∈ Gμ ×ˢ Gγ` (Algorithm 2, line 6). -/
noncomputable def qcgdGridPair (Gμ Gγ : Finset ℝ) (hGμ : Gμ.Nonempty) (hGγ : Gγ.Nonempty)
    (k : ℕ) (U : Fin (k + 1) → Matrix.unitaryGroup ι ℂ) (γHist : ℕ → ℝ) : ℝ × ℝ :=
  (Finset.exists_min_image (Gμ ×ˢ Gγ)
    (fun p ↦ energyCost H ρ₀
      (qcgdStepWithParams H ρ₀ hH hρ k U p.1 (Function.update γHist k p.2) * U (Fin.last k)))
    (hGμ.product hGγ)).choose

/-- `qcgdGridPair` lies in `Gμ ×ˢ Gγ`. -/
theorem qcgdGridPair_mem (Gμ Gγ : Finset ℝ) (hGμ : Gμ.Nonempty) (hGγ : Gγ.Nonempty)
    (k : ℕ) (U : Fin (k + 1) → Matrix.unitaryGroup ι ℂ) (γHist : ℕ → ℝ) :
    qcgdGridPair H ρ₀ hH hρ Gμ Gγ hGμ hGγ k U γHist ∈ Gμ ×ˢ Gγ :=
  (Finset.exists_min_image (Gμ ×ˢ Gγ) _ (hGμ.product hGγ)).choose_spec.1

/-- Optimality of `qcgdGridPair` over all `(μ, γ) ∈ Gμ ×ˢ Gγ`. -/
theorem energyCost_qcgdGridPair_le (Gμ Gγ : Finset ℝ) (hGμ : Gμ.Nonempty) (hGγ : Gγ.Nonempty)
    (k : ℕ) (U : Fin (k + 1) → Matrix.unitaryGroup ι ℂ) (γHist : ℕ → ℝ) {μ γ : ℝ}
    (hμ : μ ∈ Gμ) (hγ : γ ∈ Gγ) :
    let p := qcgdGridPair H ρ₀ hH hρ Gμ Gγ hGμ hGγ k U γHist
    energyCost H ρ₀
        (qcgdStepWithParams H ρ₀ hH hρ k U p.1 (Function.update γHist k p.2) * U (Fin.last k)) ≤
      energyCost H ρ₀
        (qcgdStepWithParams H ρ₀ hH hρ k U μ (Function.update γHist k γ) * U (Fin.last k)) := by
  dsimp only [qcgdGridPair]
  exact (Finset.exists_min_image (Gμ ×ˢ Gγ)
    (fun p ↦ energyCost H ρ₀
      (qcgdStepWithParams H ρ₀ hH hρ k U p.1 (Function.update γHist k p.2) * U (Fin.last k)))
    (hGμ.product hGγ)).choose_spec.2 (μ, γ) (Finset.mem_product.mpr ⟨hμ, hγ⟩)

/-- One-step dominance of Algorithm 2 over Algorithm 1 when `0 ∈ Gγ`: for any history `U`,
the grid-optimal QCGD step achieves energy `≤` the grid-optimal DB-QITE step. -/
theorem energyCost_qcgdGridPair_le_dbqiteGridStep (Gμ Gγ : Finset ℝ) (hGμ : Gμ.Nonempty)
    (hGγ : Gγ.Nonempty) (h0γ : (0 : ℝ) ∈ Gγ) (k : ℕ)
    (U : Fin (k + 1) → Matrix.unitaryGroup ι ℂ) (γHist : ℕ → ℝ) :
    let p := qcgdGridPair H ρ₀ hH hρ Gμ Gγ hGμ hGγ k U γHist
    energyCost H ρ₀
        (qcgdStepWithParams H ρ₀ hH hρ k U p.1 (Function.update γHist k p.2) * U (Fin.last k)) ≤
      energyCost H ρ₀
        (dbqiteStep H ρ₀ hH hρ (dbqiteGridStep H ρ₀ hH hρ Gμ hGμ (U (Fin.last k)))
          (U (Fin.last k))) := by
  have hμ := dbqiteGridStep_mem H ρ₀ hH hρ Gμ hGμ (U (Fin.last k))
  refine (energyCost_qcgdGridPair_le H ρ₀ hH hρ Gμ Gγ hGμ hGγ k U γHist hμ h0γ).trans_eq ?_
  rw [qcgdStepWithParams_gamma_zero H ρ₀ hH hρ k U _ (Function.update_self k 0 γHist),
    dbqiteStep_def]

/-- Recursive state-and-parameter state for Algorithm 2 (`k ↦ (unitaries ≤ k, γHist)`). -/
noncomputable def qcgdGridState (Gμ Gγ : Finset ℝ) (hGμ : Gμ.Nonempty) (hGγ : Gγ.Nonempty)
    (U₀ : Matrix.unitaryGroup ι ℂ) :
    (k : ℕ) → (Fin (k + 1) → Matrix.unitaryGroup ι ℂ) × (ℕ → ℝ)
  | 0 => (fun _ ↦ U₀, fun _ ↦ 0)
  | k + 1 =>
      let prev := qcgdGridState Gμ Gγ hGμ hGγ U₀ k
      let p := qcgdGridPair H ρ₀ hH hρ Gμ Gγ hGμ hGγ k prev.1 prev.2
      let γ' := Function.update prev.2 k p.2
      let unext := qcgdStepWithParams H ρ₀ hH hρ k prev.1 p.1 γ' * prev.1 (Fin.last k)
      (Fin.snoc prev.1 unext, γ')

/-- Sequence of Algorithm 2 unitaries $U_k^{\mathrm{QCGD}}$ from grid argmin selection. -/
noncomputable def qcgdGridIter (Gμ Gγ : Finset ℝ) (hGμ : Gμ.Nonempty) (hGγ : Gγ.Nonempty)
    (U₀ : Matrix.unitaryGroup ι ℂ) (k : ℕ) : Matrix.unitaryGroup ι ℂ :=
  (qcgdGridState H ρ₀ hH hρ Gμ Gγ hGμ hGγ U₀ k).1 (Fin.last k)

/-- Base case `qcgdGridIter ... 0 = U₀`. -/
@[simp] theorem qcgdGridIter_zero (Gμ Gγ : Finset ℝ) (hGμ : Gμ.Nonempty) (hGγ : Gγ.Nonempty)
    (U₀ : Matrix.unitaryGroup ι ℂ) : qcgdGridIter H ρ₀ hH hρ Gμ Gγ hGμ hGγ U₀ 0 = U₀ := by
  rw [qcgdGridIter, qcgdGridState]

/-- Monotonicity of Algorithm 2: when `0 ∈ Gμ`, each iteration does not increase energy. -/
theorem energyCost_qcgdGridIter_succ_le (Gμ Gγ : Finset ℝ) (hGμ : Gμ.Nonempty)
    (h0μ : (0 : ℝ) ∈ Gμ) (hGγ : Gγ.Nonempty) (U₀ : Matrix.unitaryGroup ι ℂ) (k : ℕ) :
    energyCost H ρ₀ (qcgdGridIter H ρ₀ hH hρ Gμ Gγ hGμ hGγ U₀ (k + 1)) ≤
      energyCost H ρ₀ (qcgdGridIter H ρ₀ hH hρ Gμ Gγ hGμ hGγ U₀ k) := by
  dsimp only [qcgdGridIter, qcgdGridState]
  rw [Fin.snoc_last]
  have hγ := qcgdGridPair_mem H ρ₀ hH hρ Gμ Gγ hGμ hGγ k
    (qcgdGridState H ρ₀ hH hρ Gμ Gγ hGμ hGγ U₀ k).1
    (qcgdGridState H ρ₀ hH hρ Gμ Gγ hGμ hGγ U₀ k).2
  refine (energyCost_qcgdGridPair_le H ρ₀ hH hρ Gμ Gγ hGμ hGγ k _ _ h0μ
    (Finset.mem_product.mp hγ).2).trans_eq ?_
  rw [qcgdStepWithParams_zero_step, one_mul]

/-- First-step optimal energy equality between Algorithm 1 and Algorithm 2 (`main.tex:393`):
since the `k = 0` QCGD update is independent of `γ`, `E(U_1^{QCGD}) = E(U_1^{DB-QITE})`. -/
theorem energyCost_qcgdGridIter_one_eq_dbqiteGridIter_one (Gμ Gγ : Finset ℝ)
    (hGμ : Gμ.Nonempty) (hGγ : Gγ.Nonempty) (U₀ : Matrix.unitaryGroup ι ℂ) :
    energyCost H ρ₀ (qcgdGridIter H ρ₀ hH hρ Gμ Gγ hGμ hGγ U₀ 1) =
      energyCost H ρ₀ (dbqiteGridIter H ρ₀ hH hρ Gμ hGμ U₀ 1) := by
  dsimp only [qcgdGridIter, qcgdGridState, dbqiteGridIter]
  rw [Fin.snoc_last]
  set p := qcgdGridPair H ρ₀ hH hρ Gμ Gγ hGμ hGγ 0 (fun _ ↦ U₀) (fun _ ↦ 0)
  have hp_mem := Finset.mem_product.mp (qcgdGridPair_mem H ρ₀ hH hρ Gμ Gγ hGμ hGγ 0
    (fun _ ↦ U₀) (fun _ ↦ 0))
  refine le_antisymm ?_ ?_
  · obtain ⟨γ₀, hγ₀⟩ := id hGγ
    refine (energyCost_qcgdGridPair_le H ρ₀ hH hρ Gμ Gγ hGμ hGγ 0 (fun _ ↦ U₀) (fun _ ↦ 0)
      (dbqiteGridStep_mem H ρ₀ hH hρ Gμ hGμ U₀) hγ₀).trans_eq ?_
    rw [qcgdStepWithParams_zero, dbqiteStep_def]
  · refine (energyCost_dbqiteGridStep_le H ρ₀ hH hρ Gμ hGμ U₀ hp_mem.1).trans_eq ?_
    rw [qcgdStepWithParams_zero, dbqiteStep_def]

end IterativeGridAlgorithms

end StepReductions

end ReductionsAndEnergyDominance

end Papers.arxiv_2610_21782
