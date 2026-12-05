module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mathieu Gaudreault, "Approximate
   thermodynamics of the two-dimensional Ising model in an external magnetic field",
   arXiv:2607.16735 (v1), https://arxiv.org/abs/2607.16735v1, DOI:
   https://doi.org/10.1088/1751-8121/adcd32. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2607_16735.KaufmanBogoliubov
public import Papers.arxiv_2607_16735.KaufmanFockProjectors
public import Papers.arxiv_2607_16735.Approx2DFreeEnergy

/-!
# Exact Kaufman Spectrum and Thermodynamic Free-Energy Limit of `transfer2DApprox`

## Main declarations

* `kaufmanConfigEig`, `transfer2DApproxMaxEig`: exact Kaufman eigenvalues of `transfer2DApprox`
  indexed by parity sector `σ` and Fock occupation configuration `b : Fin n → Bool`, and the
  unique dominant eigenvalue in the even-parity (`σ = true`) vacuum.
* `sectorProj_mul_transfer2DApproxSym_pow_eq_sum`: exact spectral decomposition of
  `sectorProj n σ * (transfer2DApproxSym β J H n) ^ k` in the rotated Fock projector basis.
* `trace_sectorProj_mul_transfer2DApprox_pow_eq_sum`,
  `trace_sectorProj_mul_transfer2DApprox_pow_eq_cosh_sinh`,
  `trace_transfer2DApprox_pow_eq_sum_sectors`, `trace_transfer2DApprox_pow_re_pos`: exact
  finite-size Kaufman sector trace identities and positivity of `Tr(T_a^k).re`.
* `exists_eigenvector_transfer2DApproxSym_maxEig`, `exists_eigenvector_transfer2DApprox_maxEig`,
  `kaufmanConfigEig_le_transfer2DApproxMaxEig`,
  `kaufmanConfigEig_lt_transfer2DApproxMaxEig_of_false`,
  `kaufmanConfigEig_lt_transfer2DApproxMaxEig_of_true_ne`,
  `trace_transfer2DApprox_pow_re_bounds`: explicit dominant eigenvectors, strict spectral gap off
  the critical curve `κ(η) < 1`, and two-sided `Tr(T_a^k).re` bounds.
* `betaFreeEnergy2DApprox_eq_neg_half_log_sub_onsagerDoubleIntegral`,
  `log_transfer2DApproxMaxEig_bounds`, `tendsto_neg_inv_mul_log_transfer2DApproxMaxEig`,
  `log_trace_pow_transfer2DApprox_bounds`, `tendsto_neg_inv_sq_mul_log_trace_pow_transfer2DApprox`:
  exact equivalence between the Onsager double-integral and elliptic-integral representations of
  `betaFreeEnergy2DApprox`, uniform `O(1 / n)` finite-size bounds, and both thermodynamic limits
  `-(1 / n) log λ_max → β f_a` and `-(1 / n^2) log Tr(T_a^n) → β f_a`.

## Source correspondence

Formalizes Section III.B (`manuscript_v6.0.tex`, `arXiv:2607.16735v1`, lines 289–313, equations
`\label{eq:tranfer_2d_10}` through `\label{eq:free_energy_2d}`), under standard Lean axioms.

## Formalization Notes

None.
-/

public section
namespace Papers.arxiv_2607_16735
open Complex Matrix Filter
open scoped Matrix BigOperators Topology

/-! ### Part 1: Kaufman eigenvalues and dominant eigenvalue -/

/-- Exact Kaufman eigenvalue of `transfer2DApprox β J H n` in parity sector `σ` for Fock
occupation configuration `b : Fin n → Bool`. -/
noncomputable def kaufmanConfigEig (β J H : ℝ) (n : ℕ) (σ : Bool) (b : Fin n → Bool) : ℝ :=
  √(2 * Real.sinh (2 * eta2D β J H) * Real.cosh (2 * β * H) ^ 2) ^ n *
    Real.exp (∑ r : Fin n, (if b r then (1 : ℝ) else -1) * (kaufmanSignedGamma β J H n σ r / 2))

/-- Definitional formula for `kaufmanConfigEig`. -/
theorem kaufmanConfigEig_def (β J H : ℝ) (n : ℕ) (σ : Bool) (b : Fin n → Bool) :
    kaufmanConfigEig β J H n σ b =
      √(2 * Real.sinh (2 * eta2D β J H) * Real.cosh (2 * β * H) ^ 2) ^ n *
        Real.exp (∑ r : Fin n,
          (if b r then (1 : ℝ) else -1) * (kaufmanSignedGamma β J H n σ r / 2)) := by rfl

private lemma prefactor_radicand_pos {β J : ℝ} (hβJ : 0 < β * J) (H : ℝ) :
    0 < 2 * Real.sinh (2 * eta2D β J H) * Real.cosh (2 * β * H) ^ 2 := by
  have hsh : 0 < Real.sinh (2 * eta2D β J H) :=
    Real.sinh_pos_iff.mpr (by linarith [eta2D_pos_of_mul_pos hβJ H])
  have hch : 0 < Real.cosh (2 * β * H) := Real.cosh_pos _
  positivity

/-- Positivity of every Kaufman eigenvalue `kaufmanConfigEig` for `0 < β * J`. -/
theorem kaufmanConfigEig_pos {β J : ℝ} (hβJ : 0 < β * J) (H : ℝ) (n : ℕ) (σ : Bool)
    (b : Fin n → Bool) : 0 < kaufmanConfigEig β J H n σ b := by
  rw [kaufmanConfigEig_def]
  have hrad := prefactor_radicand_pos hβJ H
  positivity

/-- Dominant Kaufman eigenvalue `λ_max` of `transfer2DApprox β J H n` in the even-parity sector
(`σ = true`, `b = fun _ ↦ true`). -/
noncomputable def transfer2DApproxMaxEig (β J H : ℝ) (n : ℕ) : ℝ :=
  kaufmanConfigEig β J H n true (fun _ ↦ true)

/-- Definitional formula for `transfer2DApproxMaxEig`. -/
theorem transfer2DApproxMaxEig_def (β J H : ℝ) (n : ℕ) :
    transfer2DApproxMaxEig β J H n = kaufmanConfigEig β J H n true (fun _ ↦ true) := by rfl

/-- Explicit dispersion formula for `transfer2DApproxMaxEig` in terms of `kaufmanGamma`. -/
theorem transfer2DApproxMaxEig_eq (β J H : ℝ) (n : ℕ) :
    transfer2DApproxMaxEig β J H n =
      √(2 * Real.sinh (2 * eta2D β J H) * Real.cosh (2 * β * H) ^ 2) ^ n *
        Real.exp (∑ r : Fin n, kaufmanGamma β J H (kaufmanAngle n true r) / 2) := by
  rw [transfer2DApproxMaxEig_def, kaufmanConfigEig_def]
  simp

/-- Positivity of `transfer2DApproxMaxEig` for `0 < β * J`. -/
theorem transfer2DApproxMaxEig_pos {β J : ℝ} (hβJ : 0 < β * J) (H : ℝ) (n : ℕ) :
    0 < transfer2DApproxMaxEig β J H n :=
  kaufmanConfigEig_pos hβJ H n true _

/-! ### Part 2: Spectral decomposition and Kaufman sector trace formulas -/

private lemma sum_fockProj_filter_eq_sectorProj (n : ℕ) [NeZero n] (σ : Bool) :
    ∑ b ∈ Finset.univ.filter (fun b : Fin n → Bool ↦ fockConfigParity b = σ),
      fockProj n σ b = sectorProj n σ := by
  calc
    ∑ b ∈ Finset.univ.filter (fun b : Fin n → Bool ↦ fockConfigParity b = σ), fockProj n σ b
      = ∑ b : Fin n → Bool, if fockConfigParity b = σ then fockProj n σ b else 0 := by
          rw [Finset.sum_filter]
    _ = ∑ b : Fin n → Bool, sectorProj n σ * fockProj n σ b := by
          refine Finset.sum_congr rfl fun b _ ↦ (sectorProj_mul_fockProj n σ b).symm
    _ = sectorProj n σ * ∑ b : Fin n → Bool, fockProj n σ b := (Finset.mul_sum ..).symm
    _ = sectorProj n σ := by rw [sum_fockProj_eq_one, mul_one]

private lemma rotFockProj_mul (β J H : ℝ) (n : ℕ) [NeZero n] (σ : Bool) (b b' : Fin n → Bool) :
    (kaufmanSectorUnitary β J H n σ * fockProj n σ b * (kaufmanSectorUnitary β J H n σ)ᴴ) *
        (kaufmanSectorUnitary β J H n σ * fockProj n σ b' * (kaufmanSectorUnitary β J H n σ)ᴴ) =
      if b = b' then
        kaufmanSectorUnitary β J H n σ * fockProj n σ b * (kaufmanSectorUnitary β J H n σ)ᴴ
      else 0 := by
  set U := kaufmanSectorUnitary β J H n σ
  calc
    (U * fockProj n σ b * Uᴴ) * (U * fockProj n σ b' * Uᴴ)
      = U * (fockProj n σ b * ((Uᴴ * U) * fockProj n σ b')) * Uᴴ := by
          simp only [Matrix.mul_assoc]
    _ = U * (fockProj n σ b * fockProj n σ b') * Uᴴ := by
          rw [kaufmanSectorUnitary_conjTranspose_mul_self, one_mul]
    _ = if b = b' then U * fockProj n σ b * Uᴴ else 0 := by
          rw [fockProj_mul_fockProj]
          split_ifs <;> simp

private lemma sectorProj_mul_transfer2DApproxSym_eq_sum {β J : ℝ} (hβJ : 0 < β * J) (H : ℝ)
    (n : ℕ) [NeZero n] (σ : Bool) :
    sectorProj n σ * transfer2DApproxSym β J H n =
      ∑ b ∈ Finset.univ.filter (fun b : Fin n → Bool ↦ fockConfigParity b = σ),
        (kaufmanConfigEig β J H n σ b : ℂ) •
          (kaufmanSectorUnitary β J H n σ * fockProj n σ b *
            (kaufmanSectorUnitary β J H n σ)ᴴ) := by
  set U := kaufmanSectorUnitary β J H n σ
  set A := √(2 * Real.sinh (2 * eta2D β J H) * Real.cosh (2 * β * H) ^ 2)
  have hconj := kaufmanSectorUnitary_conj_transfer2DApproxSym hβJ H n σ
  have hT : sectorProj n σ * transfer2DApproxSym β J H n =
      U * (Uᴴ * (sectorProj n σ * transfer2DApproxSym β J H n) * U) * Uᴴ := by
    calc
      sectorProj n σ * transfer2DApproxSym β J H n
        = (U * Uᴴ) * (sectorProj n σ * transfer2DApproxSym β J H n) * (U * Uᴴ) := by
            rw [kaufmanSectorUnitary_mul_conjTranspose, one_mul, mul_one]
      _ = U * (Uᴴ * (sectorProj n σ * transfer2DApproxSym β J H n) * U) * Uᴴ := by
            simp only [Matrix.mul_assoc]
  rw [hT, hconj, sectorProj_mul_prod_exp_kaufmanNum n σ
    (fun r ↦ kaufmanSignedGamma β J H n σ r / 2)]
  rw [mul_smul_comm, smul_mul_assoc, Finset.mul_sum, Finset.sum_mul, Finset.smul_sum]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [mul_smul_comm, smul_mul_assoc, smul_smul, ← Complex.ofReal_mul, ← kaufmanConfigEig_def]

/-- Exact spectral decomposition of `sectorProj n σ * (transfer2DApproxSym β J H n) ^ k` in the
rotated Fock projector basis for `0 < β * J`. -/
theorem sectorProj_mul_transfer2DApproxSym_pow_eq_sum {β J : ℝ} (hβJ : 0 < β * J) (H : ℝ)
    (n : ℕ) [NeZero n] (σ : Bool) (k : ℕ) :
    sectorProj n σ * (transfer2DApproxSym β J H n) ^ k =
      ∑ b ∈ Finset.univ.filter (fun b : Fin n → Bool ↦ fockConfigParity b = σ),
        ((kaufmanConfigEig β J H n σ b) ^ k : ℂ) •
          (kaufmanSectorUnitary β J H n σ * fockProj n σ b *
            (kaufmanSectorUnitary β J H n σ)ᴴ) := by
  set U := kaufmanSectorUnitary β J H n σ
  set S := Finset.univ.filter (fun b : Fin n → Bool ↦ fockConfigParity b = σ)
  induction k with
  | zero =>
    simp only [pow_zero, mul_one, one_smul]
    rw [← Finset.sum_mul, ← Finset.mul_sum, sum_fockProj_filter_eq_sectorProj,
      ← (commute_sectorProj_kaufmanSectorUnitary β J H n σ).eq, Matrix.mul_assoc,
      kaufmanSectorUnitary_mul_conjTranspose, mul_one]
  | succ m ih =>
    have hsplit : sectorProj n σ * (transfer2DApproxSym β J H n) ^ (m + 1) =
        (sectorProj n σ * (transfer2DApproxSym β J H n) ^ m) *
          (sectorProj n σ * transfer2DApproxSym β J H n) := by
      have hc := ((commute_sectorProj_transfer2DApproxSym β J H n σ).pow_right m).eq
      calc
        sectorProj n σ * (transfer2DApproxSym β J H n) ^ (m + 1)
          = (sectorProj n σ * sectorProj n σ) *
              ((transfer2DApproxSym β J H n) ^ m * transfer2DApproxSym β J H n) := by
              rw [sectorProj_mul_self, pow_succ]
        _ = sectorProj n σ * (sectorProj n σ * (transfer2DApproxSym β J H n) ^ m) *
              transfer2DApproxSym β J H n := by simp only [Matrix.mul_assoc]
        _ = sectorProj n σ * ((transfer2DApproxSym β J H n) ^ m * sectorProj n σ) *
              transfer2DApproxSym β J H n := by rw [hc]
        _ = (sectorProj n σ * (transfer2DApproxSym β J H n) ^ m) *
              (sectorProj n σ * transfer2DApproxSym β J H n) := by simp only [Matrix.mul_assoc]
    rw [hsplit, ih, sectorProj_mul_transfer2DApproxSym_eq_sum hβJ H n σ, Finset.sum_mul]
    refine Finset.sum_congr rfl fun b hb ↦ ?_
    rw [Finset.mul_sum]
    have hterm : ∀ b' ∈ S,
        (((kaufmanConfigEig β J H n σ b) ^ m : ℂ) • (U * fockProj n σ b * Uᴴ)) *
          ((kaufmanConfigEig β J H n σ b' : ℂ) • (U * fockProj n σ b' * Uᴴ)) =
          if b = b' then
            (((kaufmanConfigEig β J H n σ b) ^ (m + 1) : ℂ) • (U * fockProj n σ b * Uᴴ))
          else 0 := fun b' _ ↦ by
      rw [smul_mul_assoc, mul_smul_comm, smul_smul, rotFockProj_mul]
      split_ifs with hbb'
      · subst hbb'; rw [pow_succ]
      · simp
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq S b]
    simp only [hb, ↓reduceIte]

/-- Exact Kaufman sector trace of `(transfer2DApprox β J H n) ^ k` as the parity-filtered sum of
`k`-th powers of Kaufman eigenvalues. -/
theorem trace_sectorProj_mul_transfer2DApprox_pow_eq_sum {β J : ℝ} (hβJ : 0 < β * J) (H : ℝ)
    (n : ℕ) [NeZero n] (σ : Bool) (k : ℕ) :
    (sectorProj n σ * (transfer2DApprox β J H n) ^ k).trace =
      ∑ b ∈ Finset.univ.filter (fun b : Fin n → Bool ↦ fockConfigParity b = σ),
        ((kaufmanConfigEig β J H n σ b : ℂ) ^ k) := by
  rw [trace_sectorProj_mul_transfer2DApprox_pow,
    sectorProj_mul_transfer2DApproxSym_pow_eq_sum hβJ H n σ k, Matrix.trace_sum]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [Matrix.trace_smul, Matrix.trace_mul_comm _ (kaufmanSectorUnitary β J H n σ)ᴴ,
    ← Matrix.mul_assoc, kaufmanSectorUnitary_conjTranspose_mul_self, one_mul, fockProj_trace,
    smul_eq_mul, mul_one]

/-- Exact Kaufman sector trace of `(transfer2DApprox β J H n) ^ k` in hyperbolic cosine/sine
product form. -/
theorem trace_sectorProj_mul_transfer2DApprox_pow_eq_cosh_sinh {β J : ℝ} (hβJ : 0 < β * J)
    (H : ℝ) (n : ℕ) [NeZero n] (σ : Bool) (k : ℕ) :
    (sectorProj n σ * (transfer2DApprox β J H n) ^ k).trace =
      (((√(2 * Real.sinh (2 * eta2D β J H) * Real.cosh (2 * β * H) ^ 2) ^ (n * k) *
        ((1 / 2 : ℝ) *
          ((∏ r : Fin n, 2 * Real.cosh ((k : ℝ) * (kaufmanSignedGamma β J H n σ r / 2))) +
            (if σ then (1 : ℝ) else -1) *
              (∏ r : Fin n,
                2 * Real.sinh ((k : ℝ) * (kaufmanSignedGamma β J H n σ r / 2)))))) : ℝ) : ℂ) := by
  set A := √(2 * Real.sinh (2 * eta2D β J H) * Real.cosh (2 * β * H) ^ 2)
  rw [trace_sectorProj_mul_transfer2DApprox_pow_eq_sum hβJ H n σ k]
  have hreal :
      ∑ b ∈ Finset.univ.filter (fun b : Fin n → Bool ↦ fockConfigParity b = σ),
          (kaufmanConfigEig β J H n σ b) ^ k =
        A ^ (n * k) * ((1 / 2 : ℝ) *
          ((∏ r : Fin n, 2 * Real.cosh ((k : ℝ) * (kaufmanSignedGamma β J H n σ r / 2))) +
            (if σ then (1 : ℝ) else -1) *
              (∏ r : Fin n,
                2 * Real.sinh ((k : ℝ) * (kaufmanSignedGamma β J H n σ r / 2))))) := by
    rw [← sum_exp_fockConfigParity_eq n σ (fun r ↦ (k : ℝ) * (kaufmanSignedGamma β J H n σ r / 2)),
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [kaufmanConfigEig_def, mul_pow, ← pow_mul, ← Real.exp_nat_mul, Finset.mul_sum]
    congr 2; refine Finset.sum_congr rfl fun r _ ↦ by ring
  rw [← hreal, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun b _ ↦ (Complex.ofReal_pow _ k).symm

/-- Decomposition of `Tr((transfer2DApprox β J H n) ^ k)` into even and odd parity sectors. -/
theorem trace_transfer2DApprox_pow_eq_sum_sectors (β J H : ℝ) (n : ℕ) [NeZero n] (k : ℕ) :
    ((transfer2DApprox β J H n) ^ k).trace =
      (sectorProj n true * (transfer2DApprox β J H n) ^ k).trace +
        (sectorProj n false * (transfer2DApprox β J H n) ^ k).trace := by
  rw [← Matrix.trace_add, ← add_mul, sectorProj_add, one_mul]

private lemma trace_transfer2DApprox_pow_re_eq_sum {β J : ℝ} (hβJ : 0 < β * J) (H : ℝ)
    (n : ℕ) [NeZero n] (k : ℕ) :
    ((transfer2DApprox β J H n) ^ k).trace.re =
      (∑ b ∈ Finset.univ.filter (fun b : Fin n → Bool ↦ fockConfigParity b = true),
          (kaufmanConfigEig β J H n true b) ^ k) +
        (∑ b ∈ Finset.univ.filter (fun b : Fin n → Bool ↦ fockConfigParity b = false),
          (kaufmanConfigEig β J H n false b) ^ k) := by
  rw [trace_transfer2DApprox_pow_eq_sum_sectors,
    trace_sectorProj_mul_transfer2DApprox_pow_eq_sum hβJ H n true k,
    trace_sectorProj_mul_transfer2DApprox_pow_eq_sum hβJ H n false k,
    Complex.add_re, Complex.re_sum, Complex.re_sum]
  congr 1 <;> refine Finset.sum_congr rfl fun b _ ↦ by rw [← Complex.ofReal_pow, Complex.ofReal_re]

/-- Strict positivity of `Tr((transfer2DApprox β J H n) ^ k).re` for `0 < β * J`. -/
theorem trace_transfer2DApprox_pow_re_pos {β J : ℝ} (hβJ : 0 < β * J) (H : ℝ) (n : ℕ) [NeZero n]
    (k : ℕ) : 0 < ((transfer2DApprox β J H n) ^ k).trace.re := by
  rw [trace_transfer2DApprox_pow_re_eq_sum hβJ H n k]
  have hmem : (fun _ : Fin n ↦ true) ∈
      Finset.univ.filter (fun b : Fin n → Bool ↦ fockConfigParity b = true) := by
    simp [fockConfigParity_const_true]
  have htrue : (transfer2DApproxMaxEig β J H n) ^ k ≤
      ∑ b ∈ Finset.univ.filter (fun b : Fin n → Bool ↦ fockConfigParity b = true),
        (kaufmanConfigEig β J H n true b) ^ k :=
    Finset.single_le_sum (fun b _ ↦ pow_nonneg (kaufmanConfigEig_pos hβJ H n true b).le k) hmem
  have hfalse : 0 ≤
      ∑ b ∈ Finset.univ.filter (fun b : Fin n → Bool ↦ fockConfigParity b = false),
        (kaufmanConfigEig β J H n false b) ^ k :=
    Finset.sum_nonneg fun b _ ↦ pow_nonneg (kaufmanConfigEig_pos hβJ H n false b).le k
  have hmax : 0 < (transfer2DApproxMaxEig β J H n) ^ k :=
    pow_pos (transfer2DApproxMaxEig_pos hβJ H n) k
  linarith

/-! ### Part 3: Explicit eigenvectors and strict eigenvalue dominance -/

/-- Existence of a nonzero eigenvector of `transfer2DApproxSym β J H n` with eigenvalue
`transfer2DApproxMaxEig β J H n` for `0 < β * J`. -/
theorem exists_eigenvector_transfer2DApproxSym_maxEig {β J : ℝ} (hβJ : 0 < β * J) (H : ℝ)
    (n : ℕ) [NeZero n] :
    ∃ v : (Fin n → Bool) → ℂ, v ≠ 0 ∧
      transfer2DApproxSym β J H n *ᵥ v = (transfer2DApproxMaxEig β J H n : ℂ) • v := by
  set U := kaufmanSectorUnitary β J H n true
  set b0 : Fin n → Bool := fun _ ↦ true
  obtain ⟨w, hw0, hw⟩ := exists_vec_fockProj_mulVec_eq n true b0
  refine ⟨U *ᵥ w, fun h0 ↦ hw0 ?_, ?_⟩
  · have h := congrArg (fun x ↦ Uᴴ *ᵥ x) h0
    simpa [Matrix.mulVec_mulVec, U, kaufmanSectorUnitary_conjTranspose_mul_self] using h
  · have hPw : sectorProj n true *ᵥ w = w := by
      calc
        sectorProj n true *ᵥ w = sectorProj n true *ᵥ (fockProj n true b0 *ᵥ w) := by rw [hw]
        _ = (sectorProj n true * fockProj n true b0) *ᵥ w := by rw [Matrix.mulVec_mulVec]
        _ = fockProj n true b0 *ᵥ w := by
            rw [sectorProj_mul_fockProj, fockConfigParity_const_true]
            simp only [↓reduceIte]
        _ = w := hw
    have hPv : sectorProj n true *ᵥ (U *ᵥ w) = U *ᵥ w := by
      rw [Matrix.mulVec_mulVec, (commute_sectorProj_kaufmanSectorUnitary β J H n true).eq,
        ← Matrix.mulVec_mulVec, hPw]
    have hmem : b0 ∈ Finset.univ.filter (fun b : Fin n → Bool ↦ fockConfigParity b = true) := by
      simp [b0, fockConfigParity_const_true]
    have hUU : Uᴴ * U = 1 := kaufmanSectorUnitary_conjTranspose_mul_self β J H n true
    calc
      transfer2DApproxSym β J H n *ᵥ (U *ᵥ w)
        = transfer2DApproxSym β J H n *ᵥ (sectorProj n true *ᵥ (U *ᵥ w)) := by rw [hPv]
      _ = (sectorProj n true * transfer2DApproxSym β J H n) *ᵥ (U *ᵥ w) := by
          rw [Matrix.mulVec_mulVec, (commute_sectorProj_transfer2DApproxSym β J H n true).eq]
      _ = ∑ b ∈ Finset.univ.filter (fun b : Fin n → Bool ↦ fockConfigParity b = true),
            ((kaufmanConfigEig β J H n true b : ℂ) • (U * fockProj n true b * Uᴴ)) *ᵥ (U *ᵥ w) := by
          rw [sectorProj_mul_transfer2DApproxSym_eq_sum hβJ H n true, Matrix.sum_mulVec]
      _ = ∑ b ∈ Finset.univ.filter (fun b : Fin n → Bool ↦ fockConfigParity b = true),
            if b = b0 then (kaufmanConfigEig β J H n true b : ℂ) • (U *ᵥ w) else 0 := by
          refine Finset.sum_congr rfl fun b _ ↦ ?_
          rw [Matrix.smul_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc, Matrix.mul_assoc,
            hUU, mul_one, ← Matrix.mulVec_mulVec]
          have hbf : fockProj n true b *ᵥ w = if b = b0 then w else 0 := by
            calc
              fockProj n true b *ᵥ w = (fockProj n true b * fockProj n true b0) *ᵥ w := by
                rw [← Matrix.mulVec_mulVec, hw]
              _ = if b = b0 then w else 0 := by
                rw [fockProj_mul_fockProj]; split_ifs with hbb <;> simp [hbb, hw]
          rw [hbf]; split_ifs <;> simp
      _ = (transfer2DApproxMaxEig β J H n : ℂ) • (U *ᵥ w) := by
          rw [Finset.sum_ite_eq', transfer2DApproxMaxEig_def]
          simp only [hmem, ↓reduceIte]; rfl

/-- Existence of a nonzero eigenvector of `transfer2DApprox β J H n` with eigenvalue
`transfer2DApproxMaxEig β J H n` for `0 < β * J`. -/
theorem exists_eigenvector_transfer2DApprox_maxEig {β J : ℝ} (hβJ : 0 < β * J) (H : ℝ)
    (n : ℕ) [NeZero n] :
    ∃ v : (Fin n → Bool) → ℂ, v ≠ 0 ∧
      transfer2DApprox β J H n *ᵥ v = (transfer2DApproxMaxEig β J H n : ℂ) • v := by
  obtain ⟨v, hv0, hv⟩ := exists_eigenvector_transfer2DApproxSym_maxEig hβJ H n
  set Vp := V1Half (omega2DApprox β J H) n
  set Vm := V1Half (-omega2DApprox β J H) n
  refine ⟨Vp *ᵥ v, fun h0 ↦ hv0 ?_, ?_⟩
  · have h := congrArg (fun x ↦ Vm *ᵥ x) h0
    simpa [Matrix.mulVec_mulVec, Vm, Vp, V1Half_neg_mul] using h
  · calc
      transfer2DApprox β J H n *ᵥ (Vp *ᵥ v)
        = (Vp * transfer2DApproxSym β J H n * Vm * Vp) *ᵥ v := by
            rw [Matrix.mulVec_mulVec, V1Half_mul_transfer2DApproxSym_mul_V1Half_neg]
      _ = (Vp * transfer2DApproxSym β J H n) *ᵥ v := by
            rw [Matrix.mul_assoc, V1Half_neg_mul, mul_one]
      _ = Vp *ᵥ (transfer2DApproxSym β J H n *ᵥ v) := by rw [Matrix.mulVec_mulVec]
      _ = (transfer2DApproxMaxEig β J H n : ℂ) • (Vp *ᵥ v) := by
            rw [hv, Matrix.mulVec_smul]

/-- Strict dominance of `transfer2DApproxMaxEig` over every eigenvalue in the odd-parity sector
(`σ = false`) when `0 < β * J` and `kappa2D (eta2D β J H) < 1`. -/
theorem kaufmanConfigEig_lt_transfer2DApproxMaxEig_of_false {β J : ℝ} (hβJ : 0 < β * J) {H : ℝ}
    (hκ : kappa2D (eta2D β J H) < 1) (n : ℕ) [NeZero n] (b : Fin n → Bool) :
    kaufmanConfigEig β J H n false b < transfer2DApproxMaxEig β J H n := by
  have hrad := prefactor_radicand_pos hβJ H
  have hκ0 : 0 < kappa2D (eta2D β J H) := kappa2D_pos_of_pos (eta2D_pos_of_mul_pos hβJ H)
  rw [kaufmanConfigEig_def, transfer2DApproxMaxEig_eq]
  refine mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr ?_) (by positivity)
  have hle : ∑ r : Fin n,
        (if b r then (1 : ℝ) else -1) * (kaufmanSignedGamma β J H n false r / 2) ≤
      ∑ r : Fin n, kaufmanGamma β J H (kaufmanAngle n false r) / 2 := by
    refine Finset.sum_le_sum fun r _ ↦ ?_
    rw [← abs_kaufmanSignedGamma_eq hβJ H n false r]
    split_ifs <;> linarith [le_abs_self (kaufmanSignedGamma β J H n false r),
      neg_le_abs (kaufmanSignedGamma β J H n false r)]
  have hlt : ∑ r : Fin n, kaufmanGamma β J H (kaufmanAngle n false r) / 2 <
      ∑ r : Fin n, kaufmanGamma β J H (kaufmanAngle n true r) / 2 := by
    simp only [← Finset.sum_div, kaufmanGamma_def, kaufmanAngle_def, Bool.false_eq_true, ↓reduceIte]
    exact div_lt_div_of_pos_right (sum_arcosh_even_lt_sum_arcosh_odd hκ0 hκ NeZero.one_le)
      (by norm_num)
  linarith

/-- Strict dominance of `transfer2DApproxMaxEig` over every non-vacuum eigenvalue in the
even-parity sector (`σ = true`, `b ≠ fun _ ↦ true`) when `0 < β * J` and
`kappa2D (eta2D β J H) < 1`. -/
theorem kaufmanConfigEig_lt_transfer2DApproxMaxEig_of_true_ne {β J : ℝ} (hβJ : 0 < β * J) {H : ℝ}
    (hκ : kappa2D (eta2D β J H) < 1) (n : ℕ) {b : Fin n → Bool} (hb : b ≠ fun _ ↦ true) :
    kaufmanConfigEig β J H n true b < transfer2DApproxMaxEig β J H n := by
  have hrad := prefactor_radicand_pos hβJ H
  obtain ⟨r0, hr0⟩ : ∃ r : Fin n, b r = false := by
    by_contra h
    push Not at h
    exact hb (funext fun r ↦ Bool.eq_true_of_not_eq_false (h r))
  rw [kaufmanConfigEig_def, transfer2DApproxMaxEig_eq]
  refine mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr ?_) (by positivity)
  refine Finset.sum_lt_sum (fun r _ ↦ ?_) ⟨r0, Finset.mem_univ r0, ?_⟩
  · rw [kaufmanSignedGamma_true]
    have hγ := (kaufmanGamma_pos_of_kappa_lt_one hβJ hκ (kaufmanAngle n true r)).le
    split_ifs <;> linarith
  · rw [kaufmanSignedGamma_true, hr0]
    have hγ := kaufmanGamma_pos_of_kappa_lt_one hβJ hκ (kaufmanAngle n true r0)
    simp only [Bool.false_eq_true, ↓reduceIte]
    linarith

/-- Every Kaufman eigenvalue is bounded above by `transfer2DApproxMaxEig` when `0 < β * J` and
`kappa2D (eta2D β J H) < 1`. -/
theorem kaufmanConfigEig_le_transfer2DApproxMaxEig {β J : ℝ} (hβJ : 0 < β * J) {H : ℝ}
    (hκ : kappa2D (eta2D β J H) < 1) (n : ℕ) [NeZero n] (σ : Bool) (b : Fin n → Bool) :
    kaufmanConfigEig β J H n σ b ≤ transfer2DApproxMaxEig β J H n := by
  cases σ
  · exact (kaufmanConfigEig_lt_transfer2DApproxMaxEig_of_false hβJ hκ n b).le
  · by_cases hb : b = fun _ ↦ true
    · subst hb; rfl
    · exact (kaufmanConfigEig_lt_transfer2DApproxMaxEig_of_true_ne hβJ hκ n hb).le

/-- Two-sided bounds on `Tr((transfer2DApprox β J H n) ^ k).re` in terms of
`transfer2DApproxMaxEig` when `0 < β * J` and `kappa2D (eta2D β J H) < 1`. -/
theorem trace_transfer2DApprox_pow_re_bounds {β J : ℝ} (hβJ : 0 < β * J) {H : ℝ}
    (hκ : kappa2D (eta2D β J H) < 1) (n : ℕ) [NeZero n] (k : ℕ) :
    (transfer2DApproxMaxEig β J H n) ^ k ≤ ((transfer2DApprox β J H n) ^ k).trace.re ∧
      ((transfer2DApprox β J H n) ^ k).trace.re ≤
        (2 : ℝ) ^ n * (transfer2DApproxMaxEig β J H n) ^ k := by
  rw [trace_transfer2DApprox_pow_re_eq_sum hβJ H n k]
  set M := (transfer2DApproxMaxEig β J H n) ^ k
  have hmem : (fun _ : Fin n ↦ true) ∈
      Finset.univ.filter (fun b : Fin n → Bool ↦ fockConfigParity b = true) := by
    simp [fockConfigParity_const_true]
  constructor
  · have htrue : M ≤
        ∑ b ∈ Finset.univ.filter (fun b : Fin n → Bool ↦ fockConfigParity b = true),
          (kaufmanConfigEig β J H n true b) ^ k :=
      Finset.single_le_sum (fun b _ ↦ pow_nonneg (kaufmanConfigEig_pos hβJ H n true b).le k) hmem
    have hfalse : 0 ≤
        ∑ b ∈ Finset.univ.filter (fun b : Fin n → Bool ↦ fockConfigParity b = false),
          (kaufmanConfigEig β J H n false b) ^ k :=
      Finset.sum_nonneg fun b _ ↦ pow_nonneg (kaufmanConfigEig_pos hβJ H n false b).le k
    linarith
  · have hle (σ : Bool) :
        ∑ b ∈ Finset.univ.filter (fun b : Fin n → Bool ↦ fockConfigParity b = σ),
            (kaufmanConfigEig β J H n σ b) ^ k ≤
          ((Finset.univ.filter (fun b : Fin n → Bool ↦ fockConfigParity b = σ)).card : ℝ) * M := by
      calc
        ∑ b ∈ Finset.univ.filter (fun b : Fin n → Bool ↦ fockConfigParity b = σ),
            (kaufmanConfigEig β J H n σ b) ^ k
          ≤ ∑ _b ∈ Finset.univ.filter (fun b : Fin n → Bool ↦ fockConfigParity b = σ), M :=
              Finset.sum_le_sum fun b _ ↦ pow_le_pow_left₀
                (kaufmanConfigEig_pos hβJ H n σ b).le
                (kaufmanConfigEig_le_transfer2DApproxMaxEig hβJ hκ n σ b) k
        _ = ((Finset.univ.filter (fun b : Fin n → Bool ↦ fockConfigParity b = σ)).card : ℝ) *
              M := by rw [Finset.sum_const, nsmul_eq_mul]
    have hcard :
        (Finset.univ.filter (fun b : Fin n → Bool ↦ fockConfigParity b = true)).card +
          (Finset.univ.filter (fun b : Fin n → Bool ↦ fockConfigParity b = false)).card =
          2 ^ n := by
      have hdisj : Disjoint
          (Finset.univ.filter (fun b : Fin n → Bool ↦ fockConfigParity b = true))
          (Finset.univ.filter (fun b : Fin n → Bool ↦ fockConfigParity b = false)) :=
        Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ by simp [h1] at h2
      have hunion :
          Finset.univ.filter (fun b : Fin n → Bool ↦ fockConfigParity b = true) ∪
            Finset.univ.filter (fun b : Fin n → Bool ↦ fockConfigParity b = false) =
            Finset.univ := by
        ext b; simp
      rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fun,
        Fintype.card_bool, Fintype.card_fin]
    have hcardR :
        ((Finset.univ.filter (fun b : Fin n → Bool ↦ fockConfigParity b = true)).card : ℝ) +
          ((Finset.univ.filter (fun b : Fin n → Bool ↦ fockConfigParity b = false)).card : ℝ) =
          (2 : ℝ) ^ n := by exact_mod_cast hcard
    calc
      (∑ b ∈ Finset.univ.filter (fun b : Fin n → Bool ↦ fockConfigParity b = true),
            (kaufmanConfigEig β J H n true b) ^ k) +
          (∑ b ∈ Finset.univ.filter (fun b : Fin n → Bool ↦ fockConfigParity b = false),
            (kaufmanConfigEig β J H n false b) ^ k)
        ≤ (((Finset.univ.filter (fun b : Fin n → Bool ↦ fockConfigParity b = true)).card : ℝ) +
            ((Finset.univ.filter (fun b : Fin n → Bool ↦ fockConfigParity b = false)).card : ℝ)) *
            M := by linarith [hle true, hle false]
      _ = (2 : ℝ) ^ n * M := by rw [hcardR]

/-! ### Part 4: Onsager double-integral representation and thermodynamic limits -/

/-- Exact equivalence between `betaFreeEnergy2DApprox` and the Onsager double-integral formula for
`0 < β * J` and `kappa2D (eta2D β J H) < 1`. -/
theorem betaFreeEnergy2DApprox_eq_neg_half_log_sub_onsagerDoubleIntegral {β J : ℝ}
    (hβJ : 0 < β * J) {H : ℝ} (hκ : kappa2D (eta2D β J H) < 1) :
    betaFreeEnergy2DApprox β J H =
      -(1 / 2) * Real.log (2 * Real.sinh (2 * eta2D β J H) * Real.cosh (2 * β * H) ^ 2) -
        onsagerDoubleIntegral
          (2 * Real.cosh (2 * omega2DApprox β J H) * Real.cosh (2 * eta2D β J H)) := by
  have hη : 0 < eta2D β J H := eta2D_pos_of_mul_pos hβJ H
  have hκ0 : 0 < kappa2D (eta2D β J H) := kappa2D_pos_of_pos hη
  rw [betaFreeEnergy2DApprox_eq_neg_half_log_sub_ellipticI hη, ellipticI_def,
    two_mul_cosh_two_omega2DApprox_mul_cosh_two_eta2D hβJ H,
    onsagerDoubleIntegral_four_div_eq hκ0 hκ]

/-- Uniform `O(1 / n)` bounds for `(1 / n) log λ_max + β f_a` when `0 < β * J` and
`kappa2D (eta2D β J H) < 1`. -/
theorem log_transfer2DApproxMaxEig_bounds {β J : ℝ} (hβJ : 0 < β * J) {H : ℝ}
    (hκ : kappa2D (eta2D β J H) < 1) (n : ℕ) [NeZero n] :
    0 ≤ (1 / (n : ℝ)) * Real.log (transfer2DApproxMaxEig β J H n) +
          betaFreeEnergy2DApprox β J H ∧
      (1 / (n : ℝ)) * Real.log (transfer2DApproxMaxEig β J H n) +
          betaFreeEnergy2DApprox β J H ≤ Real.log 2 / (n : ℝ) := by
  have hη : 0 < eta2D β J H := eta2D_pos_of_mul_pos hβJ H
  have hκ0 : 0 < kappa2D (eta2D β J H) := kappa2D_pos_of_pos hη
  have hrad := prefactor_radicand_pos hβJ H
  have hn0 : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
  have hdiff :
      (1 / (n : ℝ)) * Real.log (transfer2DApproxMaxEig β J H n) +
          betaFreeEnergy2DApprox β J H =
        (1 / (2 * (n : ℝ))) *
          (∑ r : Fin n, Real.arcosh (2 / kappa2D (eta2D β J H) -
            Real.cos ((2 * (r.val : ℝ) + 1) * Real.pi / (n : ℝ)))) -
          onsagerDoubleIntegral (4 / kappa2D (eta2D β J H)) := by
    rw [transfer2DApproxMaxEig_eq,
      Real.log_mul (by positivity) (Real.exp_pos _).ne',
      Real.log_pow, Real.log_sqrt hrad.le, Real.log_exp,
      betaFreeEnergy2DApprox_eq_neg_half_log_sub_onsagerDoubleIntegral hβJ hκ,
      two_mul_cosh_two_omega2DApprox_mul_cosh_two_eta2D hβJ H]
    simp only [kaufmanGamma_def, kaufmanAngle_def, ↓reduceIte, ← Finset.sum_div]
    generalize (∑ r : Fin n, Real.arcosh (2 / kappa2D (eta2D β J H) -
      Real.cos ((2 * (r.val : ℝ) + 1) * Real.pi / (n : ℝ)))) = S
    generalize onsagerDoubleIntegral (4 / kappa2D (eta2D β J H)) = I
    field_simp [hn0.ne']
    ring
  rw [hdiff]
  exact chebyshev_arcosh_sum_sub_onsagerDoubleIntegral_bounds hκ0 hκ NeZero.one_le

/-- Thermodynamic limit `-(1 / (n + 1)) log λ_max(n + 1) → betaFreeEnergy2DApprox β J H` as
`n → ∞` for `0 < β * J` and `kappa2D (eta2D β J H) < 1`. -/
theorem tendsto_neg_inv_mul_log_transfer2DApproxMaxEig {β J : ℝ} (hβJ : 0 < β * J) {H : ℝ}
    (hκ : kappa2D (eta2D β J H) < 1) :
    Filter.Tendsto
      (fun n : ℕ ↦ -(1 / ((n + 1 : ℕ) : ℝ)) * Real.log (transfer2DApproxMaxEig β J H (n + 1)))
      Filter.atTop (nhds (betaFreeEnergy2DApprox β J H)) := by
  have hcast : Tendsto (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)
  have hlo : Tendsto (fun n : ℕ ↦ betaFreeEnergy2DApprox β J H -
      Real.log 2 / ((n + 1 : ℕ) : ℝ)) atTop (nhds (betaFreeEnergy2DApprox β J H)) := by
    simpa using tendsto_const_nhds.sub
      ((tendsto_const_nhds (x := Real.log 2)).div_atTop hcast)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hlo tendsto_const_nhds (fun n ↦ ?_) (fun n ↦ ?_)
  · linarith [(log_transfer2DApproxMaxEig_bounds hβJ hκ (n + 1)).2]
  · linarith [(log_transfer2DApproxMaxEig_bounds hβJ hκ (n + 1)).1]

/-- Uniform `O(1 / n)` bounds for `(1 / n^2) log Tr(T_a^n).re + β f_a` when `0 < β * J` and
`kappa2D (eta2D β J H) < 1`. -/
theorem log_trace_pow_transfer2DApprox_bounds {β J : ℝ} (hβJ : 0 < β * J) {H : ℝ}
    (hκ : kappa2D (eta2D β J H) < 1) (n : ℕ) [NeZero n] :
    0 ≤ (1 / (n : ℝ) ^ 2) * Real.log (((transfer2DApprox β J H n) ^ n).trace.re) +
          betaFreeEnergy2DApprox β J H ∧
      (1 / (n : ℝ) ^ 2) * Real.log (((transfer2DApprox β J H n) ^ n).trace.re) +
          betaFreeEnergy2DApprox β J H ≤ 2 * Real.log 2 / (n : ℝ) := by
  have hn0 : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
  have hmax_pos : 0 < transfer2DApproxMaxEig β J H n := transfer2DApproxMaxEig_pos hβJ H n
  have hpow_pos : 0 < (transfer2DApproxMaxEig β J H n) ^ n := pow_pos hmax_pos n
  have htr_pos : 0 < ((transfer2DApprox β J H n) ^ n).trace.re :=
    trace_transfer2DApprox_pow_re_pos hβJ H n n
  have ⟨hlo, hhi⟩ := trace_transfer2DApprox_pow_re_bounds hβJ hκ n n
  have hlog_lo : (n : ℝ) * Real.log (transfer2DApproxMaxEig β J H n) ≤
      Real.log (((transfer2DApprox β J H n) ^ n).trace.re) := by
    rw [← Real.log_pow]
    exact Real.log_le_log hpow_pos hlo
  have hlog_hi : Real.log (((transfer2DApprox β J H n) ^ n).trace.re) ≤
      (n : ℝ) * Real.log 2 + (n : ℝ) * Real.log (transfer2DApproxMaxEig β J H n) := by
    calc
      Real.log (((transfer2DApprox β J H n) ^ n).trace.re)
        ≤ Real.log ((2 : ℝ) ^ n * (transfer2DApproxMaxEig β J H n) ^ n) :=
            Real.log_le_log htr_pos hhi
      _ = (n : ℝ) * Real.log 2 + (n : ℝ) * Real.log (transfer2DApproxMaxEig β J H n) := by
            rw [Real.log_mul (by positivity) hpow_pos.ne', Real.log_pow, Real.log_pow]
  have hdiv_lo : (1 / (n : ℝ)) * Real.log (transfer2DApproxMaxEig β J H n) ≤
      (1 / (n : ℝ) ^ 2) * Real.log (((transfer2DApprox β J H n) ^ n).trace.re) := by
    have h := mul_le_mul_of_nonneg_left hlog_lo (by positivity : 0 ≤ 1 / (n : ℝ) ^ 2)
    have heq : (1 / (n : ℝ) ^ 2) * ((n : ℝ) * Real.log (transfer2DApproxMaxEig β J H n)) =
        (1 / (n : ℝ)) * Real.log (transfer2DApproxMaxEig β J H n) := by
      field_simp [hn0.ne']
    linarith
  have hdiv_hi : (1 / (n : ℝ) ^ 2) * Real.log (((transfer2DApprox β J H n) ^ n).trace.re) ≤
      Real.log 2 / (n : ℝ) + (1 / (n : ℝ)) * Real.log (transfer2DApproxMaxEig β J H n) := by
    have h := mul_le_mul_of_nonneg_left hlog_hi (by positivity : 0 ≤ 1 / (n : ℝ) ^ 2)
    have heq : (1 / (n : ℝ) ^ 2) *
          ((n : ℝ) * Real.log 2 + (n : ℝ) * Real.log (transfer2DApproxMaxEig β J H n)) =
        Real.log 2 / (n : ℝ) + (1 / (n : ℝ)) * Real.log (transfer2DApproxMaxEig β J H n) := by
      field_simp [hn0.ne']
    linarith
  have ⟨hm_lo, hm_hi⟩ := log_transfer2DApproxMaxEig_bounds hβJ hκ n
  refine ⟨by linarith, ?_⟩
  have h2 : Real.log 2 / (n : ℝ) + Real.log 2 / (n : ℝ) = 2 * Real.log 2 / (n : ℝ) := by ring
  linarith

/-- Thermodynamic limit `-(1 / (n + 1)^2) log Tr(T_a(n + 1)^(n + 1)).re → betaFreeEnergy2DApprox`
as `n → ∞` for `0 < β * J` and `kappa2D (eta2D β J H) < 1`. -/
theorem tendsto_neg_inv_sq_mul_log_trace_pow_transfer2DApprox {β J : ℝ} (hβJ : 0 < β * J) {H : ℝ}
    (hκ : kappa2D (eta2D β J H) < 1) :
    Filter.Tendsto
      (fun n : ℕ ↦ -(1 / ((n + 1 : ℕ) : ℝ) ^ 2) *
        Real.log (((transfer2DApprox β J H (n + 1)) ^ (n + 1)).trace.re))
      Filter.atTop (nhds (betaFreeEnergy2DApprox β J H)) := by
  have hcast : Tendsto (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)
  have hlo : Tendsto (fun n : ℕ ↦ betaFreeEnergy2DApprox β J H -
      2 * Real.log 2 / ((n + 1 : ℕ) : ℝ)) atTop (nhds (betaFreeEnergy2DApprox β J H)) := by
    simpa using tendsto_const_nhds.sub
      ((tendsto_const_nhds (x := 2 * Real.log 2)).div_atTop hcast)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hlo tendsto_const_nhds (fun n ↦ ?_) (fun n ↦ ?_)
  · linarith [(log_trace_pow_transfer2DApprox_bounds hβJ hκ (n + 1)).2]
  · linarith [(log_trace_pow_transfer2DApprox_bounds hβJ hκ (n + 1)).1]

end Papers.arxiv_2607_16735
