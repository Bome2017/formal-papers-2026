module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Markus Frembs, Giovanni Natale, Christopher
   S. P. Wever, Philipp A. Hoehn, "An algebraically closed family of informational n-qubit
   purity invariants", arXiv:2607.24987 (v1), https://arxiv.org/abs/2607.24987. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_24987.PuritySet
public import PaperLib.InformationTheory.QuantumEntropy.Bipartite

import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import TauCeti.Analysis.Matrix.Spectrum

/-!
# Hermitian Pauli Basis, Bloch Representation, and General Pauli Subset Identity

Formalizes the Hilbert–Schmidt orthogonality of `hermPauli`, the Bloch representation of
Hermitian operators and density matrices, the Brukner–Zeilinger information measure `bzInfo` and
purity invariance `IsPurityInvariant`, and the general Pauli subset commutant identity for
pure states in `arXiv:2607.24987v1`.

## Main declarations
- `trace_hermPauli_mul`, `linearIndependent_hermPauli`, `span_hermPauli_eq_top`: Hilbert–Schmidt
  orthogonality and basis property of $\widetilde{\mathcal{P}}_n$.
- `blochCoeff`, `bloch_expansion_split`, `sum_blochCoeff_sq_density_le`,
  `sum_blochCoeff_sq_pure`: Bloch expansion and norm bound $\sum_{P \neq 1} \alpha_P^2 \le 2^n - 1$
  with equality on pure states.
- `bzInfo`, `IsPurityInvariant`, `isPurityInvariant_compl_iff`,
  `isPurityInvariant_unitary_conj_iff`: Brukner–Zeilinger quadratic information measure and
  unitary covariance.
- `bzInfo_eq_subsetCommutant_formula_of_idempotent`, `bzInfo_eq_subsetCommutant_formula`: general
  Pauli subset information identity in terms of subset commutant cardinalities.

## Source correspondence
- `Background.tex:5-28`, `ExplicitConstruction.tex:56`: `blochCoeff`, `bzInfo`,
  `IsPurityInvariant`, `isPurityInvariant_compl_iff`.
- `\label{lm: information in general Pauli subsets}` (`ExplicitConstruction.tex:134-140`,
  `App-ProofPauliIdentity.tex:3-29`): `bzInfo_eq_subsetCommutant_formula`.

## Formalization Notes
None.
-/

public section

namespace Papers.arxiv_2607_24987

open _root_.Matrix

private lemma card_pauliVec (n : ℕ) : Fintype.card (PauliVec n) = 2 ^ n := by
  rw [Fintype.card_fun, Fintype.card_fin, ZMod.card]

private lemma complex_two_pow_ne_zero (n : ℕ) : ((2 ^ n : ℕ) : ℂ) ≠ 0 :=
  Nat.cast_ne_zero.mpr (pow_ne_zero n (by norm_num))

private lemma real_two_pow_pos (n : ℕ) : (0 : ℝ) < (2 ^ n : ℝ) := by positivity

private lemma re_ofReal (r : ℝ) : RCLike.re (r : ℂ) = r := Complex.ofReal_re r

/-! ### 1. Trace orthogonality and Hermitian Pauli operator basis (`Background.tex:7`) -/

/-- Trace of a canonical Hermitian $n$-qubit Pauli operator: $\mathrm{tr}(P) = 2^n \delta_{P, 1}$.
-/
theorem trace_hermPauli {n : ℕ} (v : SympVec n) :
    (hermPauli v).trace = if v = 0 then ((2 ^ n : ℕ) : ℂ) else 0 := by
  rw [hermPauli_def, pauliHermOp_eq_smul_pauliOp, trace_smul, trace_pauliOp, Fintype.card_fin,
    smul_eq_mul]
  by_cases hv : v = 0
  · subst hv
    simp [Prod.fst_zero, Prod.snd_zero]
  · have hnot : ¬ (v.1 = 0 ∧ v.2 = 0) := fun ⟨h1, h2⟩ ↦ hv (Prod.ext h1 h2)
    simp [hv, hnot]

/-- Hilbert–Schmidt trace orthogonality of the Hermitian Pauli operators:
$\mathrm{tr}(P Q) = 2^n \delta_{P, Q}$. -/
theorem trace_hermPauli_mul {n : ℕ} (u v : SympVec n) :
    (hermPauli u * hermPauli v).trace = if u = v then ((2 ^ n : ℕ) : ℂ) else 0 := by
  by_cases huv : u = v
  · subst huv
    simp [hermPauli_mul_self, trace_one]
  · have hnot : ¬ (u.1 = v.1 ∧ u.2 = v.2) := fun ⟨h1, h2⟩ ↦ huv (Prod.ext h1 h2)
    have htr : ((pauliOp u.1 u.2)ᴴ * pauliOp v.1 v.2).trace = 0 := by
      rw [trace_conjTranspose_pauliOp_mul, Fintype.card_fin]
      simp [hnot]
    have hmul : hermPauli u * hermPauli v =
        (star (Complex.I ^ (∑ i : Fin n, (u.1 i * u.2 i).val)) *
          Complex.I ^ (∑ i : Fin n, (v.1 i * v.2 i).val)) •
          ((pauliOp u.1 u.2)ᴴ * pauliOp v.1 v.2) := by
      calc hermPauli u * hermPauli v
          = (hermPauli u)ᴴ * hermPauli v := by rw [(hermPauli_isHermitian u).eq]
        _ = ((Complex.I ^ (∑ i : Fin n, (u.1 i * u.2 i).val)) • pauliOp u.1 u.2)ᴴ *
              ((Complex.I ^ (∑ i : Fin n, (v.1 i * v.2 i).val)) • pauliOp v.1 v.2) := by
            simp only [hermPauli_def, pauliHermOp_eq_smul_pauliOp]
        _ = _ := by
            rw [conjTranspose_smul, smul_mul_smul_comm]
    rw [hmul, trace_smul, htr, smul_zero, ite_eq_right_iff.mpr fun h ↦ absurd h huv]

/-- The Hermitian $n$-qubit Pauli operators `hermPauli` are linearly independent over `ℂ`. -/
theorem linearIndependent_hermPauli (n : ℕ) : LinearIndependent ℂ (hermPauli (n := n)) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg v
  have htr : ((∑ u : SympVec n, g u • hermPauli u) * hermPauli v).trace = 0 := by
    rw [hg, zero_mul, trace_zero]
  rw [Finset.sum_mul, trace_sum] at htr
  simp only [smul_mul_assoc, trace_smul, trace_hermPauli_mul, smul_eq_mul, mul_ite, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at htr
  exact (mul_eq_zero.mp htr).resolve_right (complex_two_pow_ne_zero n)

/-- The Hermitian $n$-qubit Pauli operators `hermPauli` span `Matrix (PauliVec n) (PauliVec n) ℂ`
over `ℂ`. -/
theorem span_hermPauli_eq_top (n : ℕ) :
    Submodule.span ℂ (Set.range (hermPauli (n := n))) = ⊤ := by
  apply Submodule.eq_top_of_finrank_eq
  rw [finrank_span_eq_card (linearIndependent_hermPauli n), card_sympVec, Module.finrank_matrix,
    Module.finrank_self, mul_one, card_pauliVec, ← mul_pow]
  norm_num

/-- Every $2^n \times 2^n$ complex matrix expands in the Hermitian Pauli basis via its
Hilbert–Schmidt inner products `trace (M * hermPauli v)`. -/
theorem matrix_eq_sum_hermPauli {n : ℕ} (M : Matrix (PauliVec n) (PauliVec n) ℂ) :
    M = ((2 ^ n : ℂ)⁻¹) • ∑ v : SympVec n, (M * hermPauli v).trace • hermPauli v := by
  have hmem : M ∈ Submodule.span ℂ (Set.range (hermPauli (n := n))) := by
    rw [span_hermPauli_eq_top]
    trivial
  obtain ⟨c, hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hmem
  rw [Finsupp.sum_fintype c (fun i a ↦ a • hermPauli i)
    (fun i ↦ zero_smul ℂ (hermPauli i))] at hc
  have hc_val : ∀ v : SympVec n, (M * hermPauli v).trace = c v * (2 ^ n : ℂ) := by
    intro v
    rw [← hc, Finset.sum_mul, trace_sum]
    simp only [smul_mul_assoc, trace_smul, trace_hermPauli_mul, smul_eq_mul, mul_ite, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Nat.cast_pow, Nat.cast_ofNat]
  have h2 : (2 ^ n : ℂ) ≠ 0 := by simp
  conv_lhs => rw [← hc]
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  rw [hc_val v, smul_smul, mul_comm (c v) (2 ^ n : ℂ), ← mul_assoc, inv_mul_cancel₀ h2, one_mul]

/-! ### 2. Bloch representation and purity norm bound (`Background.tex:7`) -/

/-- Real Bloch component $\alpha_P = \mathrm{Re}\,\mathrm{tr}(M P)$ of a matrix `M` along
`hermPauli v`. -/
noncomputable def blochCoeff {n : ℕ} (M : Matrix (PauliVec n) (PauliVec n) ℂ)
    (v : SympVec n) : ℝ :=
  RCLike.re (M * hermPauli v).trace

/-- Definitional expansion of `blochCoeff` as a function of `v`. -/
theorem blochCoeff_def {n : ℕ} (M : Matrix (PauliVec n) (PauliVec n) ℂ) :
    blochCoeff M = fun v ↦ RCLike.re (M * hermPauli v).trace := by rfl

/-- Evaluation of `blochCoeff` at a Pauli index `v`. -/
@[simp]
theorem blochCoeff_apply {n : ℕ} (M : Matrix (PauliVec n) (PauliVec n) ℂ) (v : SympVec n) :
    blochCoeff M v = RCLike.re (M * hermPauli v).trace := by rfl

/-- For a Hermitian matrix `M`, the trace `(M * hermPauli v).trace` is real and equals
`(blochCoeff M v : ℂ)`. -/
theorem trace_mul_hermPauli_eq_ofReal {n : ℕ} {M : Matrix (PauliVec n) (PauliVec n) ℂ}
    (hM : M.IsHermitian) (v : SympVec n) :
    (M * hermPauli v).trace = (blochCoeff M v : ℂ) := by
  have hconj : star (M * hermPauli v).trace = (M * hermPauli v).trace := by
    rw [← trace_conjTranspose, conjTranspose_mul, (hermPauli_isHermitian v).eq, hM.eq,
      trace_mul_comm]
  exact (RCLike.conj_eq_iff_re.mp hconj).symm

/-- For any unit-trace matrix `ρ`, the identity Bloch component `blochCoeff ρ 0` equals `1`. -/
theorem blochCoeff_zero {n : ℕ} {ρ : Matrix (PauliVec n) (PauliVec n) ℂ} (hρ : ρ.trace = 1) :
    blochCoeff ρ 0 = 1 := by
  rw [blochCoeff_apply, hermPauli_zero, mul_one, hρ, RCLike.one_re]

/-- Bloch expansion of a Hermitian matrix `M` in the Hermitian Pauli basis. -/
theorem bloch_expansion {n : ℕ} {M : Matrix (PauliVec n) (PauliVec n) ℂ} (hM : M.IsHermitian) :
    M = ((2 ^ n : ℂ)⁻¹) • ∑ v : SympVec n, (blochCoeff M v : ℂ) • hermPauli v := by
  conv_lhs => rw [matrix_eq_sum_hermPauli M]
  congr 1
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  rw [trace_mul_hermPauli_eq_ofReal hM v]

/-- Bloch expansion of a unit-trace Hermitian matrix `M` with the identity term `v = 0` separated:
$M = \frac{1}{2^n}(\mathbf{1} + \sum_{\mathbf{1} \neq P} \alpha_P P)$. -/
theorem bloch_expansion_split {n : ℕ} {M : Matrix (PauliVec n) (PauliVec n) ℂ}
    (hM : M.IsHermitian) (htr : M.trace = 1) :
    M = ((2 ^ n : ℂ)⁻¹) •
      (1 + ∑ v ∈ Finset.univ.erase (0 : SympVec n), (blochCoeff M v : ℂ) • hermPauli v) := by
  conv_lhs => rw [bloch_expansion hM]
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : SympVec n)),
    blochCoeff_zero htr, Complex.ofReal_one, one_smul, hermPauli_zero]

/-- Uniqueness of real Bloch coefficients `α : SympVec n → ℝ`. -/
theorem bloch_expansion_unique {n : ℕ} {M : Matrix (PauliVec n) (PauliVec n) ℂ}
    {α : SympVec n → ℝ}
    (h : M = ((2 ^ n : ℂ)⁻¹) • ∑ v : SympVec n, (α v : ℂ) • hermPauli v) :
    ∀ v : SympVec n, α v = blochCoeff M v := by
  intro v
  have htr : (M * hermPauli v).trace = (α v : ℂ) := by
    rw [h, smul_mul_assoc, Finset.sum_mul, trace_smul, trace_sum, smul_eq_mul]
    simp only [smul_mul_assoc, trace_smul, trace_hermPauli_mul, smul_eq_mul, mul_ite, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Nat.cast_pow, Nat.cast_ofNat]
    have h2 : (2 ^ n : ℂ) ≠ 0 := by simp
    rw [mul_comm (α v : ℂ) (2 ^ n : ℂ), ← mul_assoc, inv_mul_cancel₀ h2, one_mul]
  rw [blochCoeff_apply, htr, re_ofReal]

/-- Purity of a Hermitian matrix `M` expressed via its Bloch coefficients:
$\mathrm{tr}(M^2) = \frac{1}{2^n} \sum_{P \in \widetilde{\mathcal{P}}_n} \alpha_P^2$. -/
theorem purity_eq_sum_blochCoeff_sq {n : ℕ} {M : Matrix (PauliVec n) (PauliVec n) ℂ}
    (hM : M.IsHermitian) :
    M.purity = ((2 ^ n : ℝ)⁻¹) * ∑ v : SympVec n, blochCoeff M v ^ 2 := by
  have htr : (M * M).trace =
      (((2 ^ n : ℝ)⁻¹ * ∑ v : SympVec n, blochCoeff M v ^ 2 : ℝ) : ℂ) := by
    conv_lhs => arg 1; arg 1; rw [bloch_expansion hM]
    rw [smul_mul_assoc, Finset.sum_mul, trace_smul, trace_sum, smul_eq_mul]
    have hsum : (∑ v : SympVec n, ((blochCoeff M v : ℂ) • hermPauli v * M).trace) =
        ((∑ v : SympVec n, blochCoeff M v ^ 2 : ℝ) : ℂ) := by
      rw [Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      rw [smul_mul_assoc, trace_smul, smul_eq_mul, trace_mul_comm,
        trace_mul_hermPauli_eq_ofReal hM v, ← Complex.ofReal_mul, sq]
    rw [hsum]
    push_cast
    rfl
  rw [purity_def, htr, re_ofReal]

/-- Bloch norm bound for any density matrix `ρ`:
$\sum_{\mathbf{1} \neq P} \alpha_P^2 \le 2^n - 1$. -/
theorem sum_blochCoeff_sq_density_le {n : ℕ} {ρ : Matrix (PauliVec n) (PauliVec n) ℂ}
    (hρ : ρ.IsDensityMatrix) :
    ∑ v ∈ Finset.univ.erase (0 : SympVec n), blochCoeff ρ v ^ 2 ≤ (2 ^ n : ℝ) - 1 := by
  have hp : ρ.purity ≤ 1 := hρ.purity_le_one
  rw [purity_eq_sum_blochCoeff_sq hρ.isHermitian,
    ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : SympVec n)),
    blochCoeff_zero hρ.trace, one_pow] at hp
  have h2pos : (0 : ℝ) < (2 ^ n : ℝ) := real_two_pow_pos n
  have hmul : 1 + ∑ v ∈ Finset.univ.erase (0 : SympVec n), blochCoeff ρ v ^ 2 ≤ (2 ^ n : ℝ) := by
    have h' := mul_le_mul_of_nonneg_left hp h2pos.le
    rw [← mul_assoc, mul_inv_cancel₀ h2pos.ne', one_mul, mul_one] at h'
    exact h'
  linarith

/-- For any pure idempotent Hermitian unit-trace matrix `ρ`,
$\sum_{\mathbf{1} \neq P} \alpha_P^2 = 2^n - 1$. -/
theorem sum_blochCoeff_sq_of_idempotent {n : ℕ} {ρ : Matrix (PauliVec n) (PauliVec n) ℂ}
    (hH : ρ.IsHermitian) (htr : ρ.trace = 1) (hidem : ρ * ρ = ρ) :
    ∑ v ∈ Finset.univ.erase (0 : SympVec n), blochCoeff ρ v ^ 2 = (2 ^ n : ℝ) - 1 := by
  have hp : ρ.purity = 1 := by
    rw [purity_def, hidem, htr, RCLike.one_re]
  rw [purity_eq_sum_blochCoeff_sq hH,
    ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : SympVec n)),
    blochCoeff_zero htr, one_pow] at hp
  have h2pos : (0 : ℝ) < (2 ^ n : ℝ) := real_two_pow_pos n
  have hmul : 1 + ∑ v ∈ Finset.univ.erase (0 : SympVec n), blochCoeff ρ v ^ 2 = (2 ^ n : ℝ) := by
    have h' := congrArg ((2 ^ n : ℝ) * ·) hp
    rw [← mul_assoc, mul_inv_cancel₀ h2pos.ne', one_mul, mul_one] at h'
    exact h'
  linarith

/-- For any unit state vector `ψ`, $\sum_{\mathbf{1} \neq P} \alpha_P^2 = 2^n - 1$. -/
theorem sum_blochCoeff_sq_pure {n : ℕ} {ψ : EuclideanSpace ℂ (PauliVec n)} (hψ : ‖ψ‖ = 1) :
    ∑ v ∈ Finset.univ.erase (0 : SympVec n), blochCoeff (pureStateDensity ψ) v ^ 2 =
      (2 ^ n : ℝ) - 1 :=
  sum_blochCoeff_sq_of_idempotent (pureStateDensity_isHermitian ψ)
    (isDensityMatrix_pureStateDensity hψ).trace (pureStateDensity_mul_self_of_norm_eq_one hψ)

/-! ### 3. Brukner–Zeilinger information measure and purity invariance (`Background.tex:16-25`) -/

/-- Brukner–Zeilinger information measure $I_\rho(S) = \sum_{Q \in S} \alpha_Q^2$ of a state `ρ`
in a Pauli subset `S : Finset (SympVec n)`. -/
noncomputable def bzInfo {n : ℕ} (ρ : Matrix (PauliVec n) (PauliVec n) ℂ)
    (S : Finset (SympVec n)) : ℝ :=
  ∑ q ∈ S, blochCoeff ρ q ^ 2

/-- Definitional expansion of `bzInfo` as a function of `S`. -/
theorem bzInfo_def {n : ℕ} (ρ : Matrix (PauliVec n) (PauliVec n) ℂ) :
    bzInfo ρ = fun S ↦ ∑ q ∈ S, blochCoeff ρ q ^ 2 := by rfl

/-- Evaluation of `bzInfo` on a subset `S`. -/
theorem bzInfo_apply {n : ℕ} (ρ : Matrix (PauliVec n) (PauliVec n) ℂ)
    (S : Finset (SympVec n)) :
    bzInfo ρ S = ∑ q ∈ S, blochCoeff ρ q ^ 2 := by rfl

/-- Information in the empty subset is zero. -/
@[simp]
theorem bzInfo_empty {n : ℕ} (ρ : Matrix (PauliVec n) (PauliVec n) ℂ) : bzInfo ρ ∅ = 0 := by
  simp [bzInfo_apply]

/-- Nonnegativity of `bzInfo`. -/
theorem bzInfo_nonneg {n : ℕ} (ρ : Matrix (PauliVec n) (PauliVec n) ℂ)
    (S : Finset (SympVec n)) : 0 ≤ bzInfo ρ S :=
  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- For a Hermitian matrix `ρ`, `bzInfo ρ S` equals $\sum_{Q \in S} (\mathrm{tr}(\rho Q))^2$. -/
theorem bzInfo_eq_trace_mul_sq {n : ℕ} {ρ : Matrix (PauliVec n) (PauliVec n) ℂ}
    (hρ : ρ.IsHermitian) (S : Finset (SympVec n)) :
    (bzInfo ρ S : ℂ) = ∑ q ∈ S, (ρ * hermPauli q).trace ^ 2 := by
  rw [bzInfo_apply]
  push_cast
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  rw [trace_mul_hermPauli_eq_ofReal hρ q]

private lemma trace_pureStateDensity_mul {n : ℕ} (ψ : EuclideanSpace ℂ (PauliVec n))
    (A : Matrix (PauliVec n) (PauliVec n) ℂ) :
    (pureStateDensity ψ * A).trace = star ψ.ofLp ⬝ᵥ (A *ᵥ ψ.ofLp) := by
  simp only [trace, diag_apply, Matrix.mul_apply, pureStateDensity_apply, dotProduct,
    Pi.star_apply, Matrix.mulVec]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by ring

private lemma trace_pureStateDensity_mul_sq {n : ℕ} (ψ : EuclideanSpace ℂ (PauliVec n))
    (A : Matrix (PauliVec n) (PauliVec n) ℂ) :
    ((pureStateDensity ψ * A) ^ 2).trace = (star ψ.ofLp ⬝ᵥ (A *ᵥ ψ.ofLp)) ^ 2 := by
  have hentry : ∀ i j, (pureStateDensity ψ * A) i j =
      ψ.ofLp i * ∑ k, star (ψ.ofLp k) * A k j := fun i j ↦ by
    simp [Matrix.mul_apply, pureStateDensity_apply, Finset.mul_sum, mul_assoc]
  rw [sq, trace]; simp only [diag_apply, Matrix.mul_apply, hentry]
  have hdot : (∑ x, (∑ k, star (ψ.ofLp k) * A k x) * ψ.ofLp x) =
      star ψ.ofLp ⬝ᵥ (A *ᵥ ψ.ofLp) := by
    simp only [dotProduct, Pi.star_apply, Matrix.mulVec, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  calc ∑ i, ∑ x, (ψ.ofLp i * ∑ k, star (ψ.ofLp k) * A k x) *
          (ψ.ofLp x * ∑ m, star (ψ.ofLp m) * A m i)
      = ∑ i, (ψ.ofLp i * ∑ m, star (ψ.ofLp m) * A m i) *
          ∑ x, (∑ k, star (ψ.ofLp k) * A k x) * ψ.ofLp x := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun x _ ↦ by ring
    _ = (∑ i, ψ.ofLp i * ∑ m, star (ψ.ofLp m) * A m i) * (star ψ.ofLp ⬝ᵥ (A *ᵥ ψ.ofLp)) := by
        rw [hdot, ← Finset.sum_mul]
    _ = (star ψ.ofLp ⬝ᵥ (A *ᵥ ψ.ofLp)) ^ 2 := by
        rw [← hdot, sq]; congr 1
        exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _

/-- Equivalence of `bzInfo (pureStateDensity ψ) S` with the squared expectation values
$\sum_{Q \in S} |\langle\psi|Q|\psi\rangle|^2$. -/
theorem bzInfo_pureStateDensity_eq_norm_sq {n : ℕ} (ψ : EuclideanSpace ℂ (PauliVec n))
    (S : Finset (SympVec n)) :
    bzInfo (pureStateDensity ψ) S =
      ∑ q ∈ S, ‖star ψ.ofLp ⬝ᵥ (hermPauli q *ᵥ ψ.ofLp)‖ ^ 2 := by
  rw [bzInfo_apply]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  have htr : (pureStateDensity ψ * hermPauli q).trace =
      (blochCoeff (pureStateDensity ψ) q : ℂ) :=
    trace_mul_hermPauli_eq_ofReal (pureStateDensity_isHermitian ψ) q
  rw [trace_pureStateDensity_mul] at htr
  rw [htr, Complex.norm_real, Real.norm_eq_abs, sq_abs]

/-- Equivalence of `bzInfo (pureStateDensity ψ) S` with
$\sum_{Q \in S} \mathrm{Re}\,\mathrm{tr}((\rho Q)^2)$. -/
theorem bzInfo_pureStateDensity_eq_trace_sq {n : ℕ} (ψ : EuclideanSpace ℂ (PauliVec n))
    (S : Finset (SympVec n)) :
    bzInfo (pureStateDensity ψ) S =
      ∑ q ∈ S, RCLike.re ((pureStateDensity ψ * hermPauli q) ^ 2).trace := by
  rw [bzInfo_apply]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  have htr : (pureStateDensity ψ * hermPauli q).trace =
      (blochCoeff (pureStateDensity ψ) q : ℂ) :=
    trace_mul_hermPauli_eq_ofReal (pureStateDensity_isHermitian ψ) q
  rw [trace_pureStateDensity_mul] at htr
  rw [trace_pureStateDensity_mul_sq, htr, ← Complex.ofReal_pow, re_ofReal]

/-- A Pauli subset `S : Finset (SympVec n)` is a *purity invariant* if
`bzInfo (pureStateDensity ψ) S` takes a constant value across all pure states `‖ψ‖ = 1`
(`Background.tex:21`). -/
def IsPurityInvariant {n : ℕ} (S : Finset (SympVec n)) : Prop :=
  ∃ c : ℝ, ∀ ψ : EuclideanSpace ℂ (PauliVec n), ‖ψ‖ = 1 → bzInfo (pureStateDensity ψ) S = c

/-- Definitional equivalence for `IsPurityInvariant`. -/
@[simp]
theorem isPurityInvariant_iff {n : ℕ} (S : Finset (SympVec n)) :
    IsPurityInvariant S ↔
      ∃ c : ℝ, ∀ ψ : EuclideanSpace ℂ (PauliVec n), ‖ψ‖ = 1 → bzInfo (pureStateDensity ψ) S = c :=
  Iff.rfl

/-- Total information in the full Pauli set $\widetilde{\mathcal{P}}_n$ equals `2 ^ n` for every
pure state (`ExplicitConstruction.tex:56`). -/
theorem bzInfo_univ_pure {n : ℕ} {ψ : EuclideanSpace ℂ (PauliVec n)} (hψ : ‖ψ‖ = 1) :
    bzInfo (pureStateDensity ψ) Finset.univ = (2 ^ n : ℝ) := by
  rw [bzInfo_apply, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : SympVec n)),
    blochCoeff_zero (isDensityMatrix_pureStateDensity hψ).trace, one_pow,
    sum_blochCoeff_sq_pure hψ]
  ring

/-- Partition identity for complementary subsets `S` and `Sᶜ`. -/
theorem bzInfo_add_compl {n : ℕ} (ρ : Matrix (PauliVec n) (PauliVec n) ℂ)
    (S : Finset (SympVec n)) :
    bzInfo ρ S + bzInfo ρ Sᶜ = bzInfo ρ Finset.univ := by
  simp only [bzInfo_apply]
  exact Finset.sum_add_sum_compl S _

/-- A subset `S` is a purity invariant if and only if its complement `Sᶜ` is
(`ExplicitConstruction.tex:56`). -/
theorem isPurityInvariant_compl_iff {n : ℕ} (S : Finset (SympVec n)) :
    IsPurityInvariant Sᶜ ↔ IsPurityInvariant S := by
  simp only [isPurityInvariant_iff]
  constructor
  · rintro ⟨c, hc⟩
    refine ⟨(2 ^ n : ℝ) - c, fun ψ hψ ↦ ?_⟩
    have hadd := bzInfo_add_compl (pureStateDensity ψ) S
    rw [bzInfo_univ_pure hψ, hc ψ hψ] at hadd
    linarith
  · rintro ⟨c, hc⟩
    refine ⟨(2 ^ n : ℝ) - c, fun ψ hψ ↦ ?_⟩
    have hadd := bzInfo_add_compl (pureStateDensity ψ) S
    rw [bzInfo_univ_pure hψ, hc ψ hψ] at hadd
    linarith

private lemma unitary_conj_hermPauli_coeff_sq {n : ℕ} (U : unitaryGroup (PauliVec n) ℂ)
    {u v : SympVec n} {c : ℂ} (hconj : U.1 * hermPauli u * U.1ᴴ = c • hermPauli v) :
    c = 1 ∨ c = -1 := by
  have hUU : U.1ᴴ * U.1 = 1 := by
    simpa [star_eq_conjTranspose] using mem_unitaryGroup_iff'.mp U.2
  have hsq : (c • hermPauli v) * (c • hermPauli v) = 1 := by
    rw [← hconj]
    calc (U.1 * hermPauli u * U.1ᴴ) * (U.1 * hermPauli u * U.1ᴴ)
        = U.1 * hermPauli u * (U.1ᴴ * U.1) * hermPauli u * U.1ᴴ := by
          simp only [Matrix.mul_assoc]
      _ = U.1 * (hermPauli u * hermPauli u) * U.1ᴴ := by
          rw [hUU, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = U.1 * U.1ᴴ := by rw [hermPauli_mul_self, Matrix.mul_one]
      _ = 1 := by simpa [star_eq_conjTranspose] using mem_unitaryGroup_iff.mp U.2
  rw [smul_mul_smul_comm, hermPauli_mul_self, ← sq] at hsq
  have hentry := congr_fun₂ hsq 0 0
  simp only [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one] at hentry
  exact sq_eq_one_iff.mp hentry

/-- Squared Bloch components transform invariantly under unitary Pauli conjugation. -/
theorem blochCoeff_conj_unitary_sq {n : ℕ} (U : unitaryGroup (PauliVec n) ℂ)
    (ρ : Matrix (PauliVec n) (PauliVec n) ℂ) {u v : SympVec n} {c : ℂ}
    (hconj : U.1 * hermPauli u * U.1ᴴ = c • hermPauli v) :
    blochCoeff (U.1ᴴ * ρ * U.1) u ^ 2 = blochCoeff ρ v ^ 2 := by
  have hc : c = 1 ∨ c = -1 := unitary_conj_hermPauli_coeff_sq U hconj
  have htr : (U.1ᴴ * ρ * U.1 * hermPauli u).trace = c * (ρ * hermPauli v).trace := by
    calc (U.1ᴴ * ρ * U.1 * hermPauli u).trace
        = (U.1ᴴ * (ρ * (U.1 * hermPauli u))).trace := by simp only [Matrix.mul_assoc]
      _ = (ρ * (U.1 * hermPauli u * U.1ᴴ)).trace := by
          rw [trace_mul_comm]; simp only [Matrix.mul_assoc]
      _ = (ρ * (c • hermPauli v)).trace := by rw [hconj]
      _ = c * (ρ * hermPauli v).trace := by rw [mul_smul_comm, trace_smul, smul_eq_mul]
  rw [blochCoeff_apply, blochCoeff_apply, htr]
  rcases hc with rfl | rfl <;> simp

/-- Conjugating a state by a unitary `U` mapping `hermPauli u` to `± hermPauli (f u)` preserves
`bzInfo` on `S`. -/
theorem bzInfo_unitary_conj {n : ℕ} (U : unitaryGroup (PauliVec n) ℂ)
    (ρ : Matrix (PauliVec n) (PauliVec n) ℂ) (S : Finset (SympVec n))
    (f : SympVec n → SympVec n) (hf : Set.InjOn f (S : Set (SympVec n)))
    (hconj : ∀ u ∈ S, ∃ c : ℂ, U.1 * hermPauli u * U.1ᴴ = c • hermPauli (f u)) :
    bzInfo (U.1ᴴ * ρ * U.1) S = bzInfo ρ (S.image f) := by
  rw [bzInfo_apply, bzInfo_apply, Finset.sum_image (fun x hx y hy hxy ↦ hf hx hy hxy)]
  refine Finset.sum_congr rfl fun u hu ↦ ?_
  obtain ⟨c, hc⟩ := hconj u hu
  exact blochCoeff_conj_unitary_sq U ρ hc

private noncomputable def unitaryAct {n : ℕ} (U : Matrix (PauliVec n) (PauliVec n) ℂ)
    (ψ : EuclideanSpace ℂ (PauliVec n)) : EuclideanSpace ℂ (PauliVec n) :=
  WithLp.toLp 2 (U *ᵥ ψ.ofLp)

private lemma norm_unitaryAct {n : ℕ} (U : unitaryGroup (PauliVec n) ℂ)
    (ψ : EuclideanSpace ℂ (PauliVec n)) :
    ‖unitaryAct U.1 ψ‖ = ‖ψ‖ := by
  have hUU : U.1ᴴ * U.1 = 1 := by
    simpa [star_eq_conjTranspose] using mem_unitaryGroup_iff'.mp U.2
  have hsq : ‖unitaryAct U.1 ψ‖ ^ 2 = ‖ψ‖ ^ 2 := by
    apply Complex.ofReal_injective
    simp only [EuclideanSpace.norm_sq_eq, unitaryAct, Complex.ofReal_sum, Complex.ofReal_pow]
    have hnorm : ∀ z : ℂ, (‖z‖ : ℂ) ^ 2 = star z * z := fun z ↦ by
      rw [← Complex.conj_mul', ← RCLike.star_def]
    simp_rw [hnorm]
    change star (U.1 *ᵥ ψ.ofLp) ⬝ᵥ (U.1 *ᵥ ψ.ofLp) = star ψ.ofLp ⬝ᵥ ψ.ofLp
    rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, hUU,
      Matrix.one_mulVec]
  nlinarith [norm_nonneg (unitaryAct U.1 ψ), norm_nonneg ψ]

private lemma pureStateDensity_unitaryAct {n : ℕ} (U : Matrix (PauliVec n) (PauliVec n) ℂ)
    (ψ : EuclideanSpace ℂ (PauliVec n)) :
    pureStateDensity (unitaryAct U ψ) = U * pureStateDensity ψ * Uᴴ := by
  ext i j
  simp only [pureStateDensity_apply, unitaryAct, Matrix.mul_apply, Matrix.mulVec,
    conjTranspose_apply, dotProduct, star_sum, star_mul]
  rw [Finset.sum_mul]
  simp_rw [Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
  ring

private lemma coe_inv_unitary {n : ℕ} (U : unitaryGroup (PauliVec n) ℂ) :
    (U⁻¹ : unitaryGroup (PauliVec n) ℂ).1 = U.1ᴴ := by
  have hU : U.1 * U.1ᴴ = 1 := by
    simpa [star_eq_conjTranspose] using mem_unitaryGroup_iff.mp U.2
  calc (U⁻¹ : unitaryGroup (PauliVec n) ℂ).1
      = (U⁻¹ : unitaryGroup (PauliVec n) ℂ).1 * (U.1 * U.1ᴴ) := by rw [hU, Matrix.mul_one]
    _ = (U⁻¹ * U : unitaryGroup (PauliVec n) ℂ).1 * U.1ᴴ := by
        rw [Submonoid.coe_mul, Matrix.mul_assoc]
    _ = U.1ᴴ := by simp

/-- Purity invariance is preserved under unitary conjugation of Pauli subsets. -/
theorem isPurityInvariant_unitary_conj_iff {n : ℕ} (U : unitaryGroup (PauliVec n) ℂ)
    (S : Finset (SympVec n)) (f : SympVec n → SympVec n)
    (hf : Set.InjOn f (S : Set (SympVec n)))
    (hconj : ∀ u ∈ S, ∃ c : ℂ, U.1 * hermPauli u * U.1ᴴ = c • hermPauli (f u)) :
    IsPurityInvariant (S.image f) ↔ IsPurityInvariant S := by
  have hU2 : U.1ᴴ * U.1 = 1 := by
    simpa [star_eq_conjTranspose] using mem_unitaryGroup_iff'.mp U.2
  simp only [isPurityInvariant_iff]
  constructor
  · rintro ⟨c, hc⟩
    refine ⟨c, fun ψ hψ ↦ ?_⟩
    let φ := unitaryAct U.1 ψ
    have hφ : ‖φ‖ = 1 := (norm_unitaryAct U ψ).trans hψ
    have hdens : U.1ᴴ * pureStateDensity φ * U.1 = pureStateDensity ψ := by
      rw [pureStateDensity_unitaryAct, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hU2,
        Matrix.one_mul, Matrix.mul_assoc, hU2, Matrix.mul_one]
    have hbz := bzInfo_unitary_conj U (pureStateDensity φ) S f hf hconj
    rw [hdens] at hbz
    exact hbz.trans (hc φ hφ)
  · rintro ⟨c, hc⟩
    refine ⟨c, fun ψ hψ ↦ ?_⟩
    let φ := unitaryAct (U⁻¹ : unitaryGroup (PauliVec n) ℂ).1 ψ
    have hφ : ‖φ‖ = 1 := (norm_unitaryAct U⁻¹ ψ).trans hψ
    have hdens : pureStateDensity φ = U.1ᴴ * pureStateDensity ψ * U.1 := by
      rw [pureStateDensity_unitaryAct, coe_inv_unitary, conjTranspose_conjTranspose]
    have hbz := bzInfo_unitary_conj U (pureStateDensity ψ) S f hf hconj
    rw [← hdens] at hbz
    exact hbz.symm.trans (hc φ hφ)

/-! ### 4. General Pauli subset identity (`lm: information in general Pauli subsets`) -/

/-- Every Hermitian unit-trace idempotent matrix `ρ` is a pure state `pureStateDensity ψ` with
`‖ψ‖ = 1`. -/
theorem exists_pureStateDensity_of_idempotent {n : ℕ}
    {ρ : Matrix (PauliVec n) (PauliVec n) ℂ}
    (hH : ρ.IsHermitian) (htr : ρ.trace = 1) (hidem : ρ * ρ = ρ) :
    ∃ ψ : EuclideanSpace ℂ (PauliVec n), ‖ψ‖ = 1 ∧ ρ = pureStateDensity ψ := by
  have heig01 : ∀ k : PauliVec n, hH.eigenvalues k = 0 ∨ hH.eigenvalues k = 1 := by
    intro k
    set μ : ℝ := hH.eigenvalues k
    set u : EuclideanSpace ℂ (PauliVec n) := hH.eigenvectorBasis k
    have hu : ρ *ᵥ ⇑u = (μ : ℂ) • ⇑u := by
      rw [Complex.coe_smul]; exact hH.mulVec_eigenvectorBasis k
    have hu2 : (ρ * ρ) *ᵥ ⇑u = ((μ * μ : ℝ) : ℂ) • ⇑u := by
      rw [← mulVec_mulVec, hu, mulVec_smul, hu, smul_smul, ← Complex.ofReal_mul]
    rw [hidem, hu] at hu2
    have hne : (⇑u : PauliVec n → ℂ) ≠ 0 := by
      intro h0
      have hnorm : ‖u‖ = 1 := hH.eigenvectorBasis.orthonormal.1 k
      have hu0 : u = 0 := PiLp.ext fun j ↦ congrFun h0 j
      rw [hu0] at hnorm
      simp at hnorm
    have hμ : μ * μ = μ := Complex.ofReal_injective (smul_left_injective ℂ hne hu2.symm)
    rcases eq_or_ne μ 0 with h0 | h0
    · exact Or.inl h0
    · exact Or.inr (mul_left_cancel₀ h0 (by simpa [mul_one] using hμ))
  have hsum : ∑ k : PauliVec n, hH.eigenvalues k = 1 := by
    have h := congrArg RCLike.re hH.trace_eq_sum_eigenvalues
    rw [htr, RCLike.one_re, map_sum] at h
    simpa using h.symm
  let s : Finset (PauliVec n) := Finset.univ.filter fun k ↦ hH.eigenvalues k = 1
  have hcard1 : s.card = 1 := by
    have hs : ∑ k : PauliVec n, hH.eigenvalues k = (s.card : ℝ) := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun k ↦ hH.eigenvalues k = 1)]
      have h1 : ∑ k ∈ Finset.univ.filter (fun k ↦ hH.eigenvalues k = 1), hH.eigenvalues k =
          (s.card : ℝ) := by
        rw [Finset.sum_congr rfl fun k hk ↦ (Finset.mem_filter.mp hk).2]
        simp [s]
      have h0 : ∑ k ∈ Finset.univ.filter (fun k ↦ ¬ hH.eigenvalues k = 1), hH.eigenvalues k = 0 :=
        Finset.sum_eq_zero fun k hk ↦ (heig01 k).resolve_right (Finset.mem_filter.mp hk).2
      rw [h1, h0, add_zero]
    rw [hs] at hsum
    exact Nat.cast_injective (R := ℝ) (by simpa using hsum)
  obtain ⟨k₀, hk₀⟩ := Finset.card_eq_one.mp hcard1
  have hk₀_eq : ∀ k : PauliVec n, hH.eigenvalues k = if k = k₀ then 1 else 0 := by
    intro k
    by_cases hk : k = k₀
    · subst hk
      have hmem : k ∈ s := by rw [hk₀]; exact Finset.mem_singleton_self k
      simp [(Finset.mem_filter.mp hmem).2]
    · have hnot : k ∉ s := by rw [hk₀]; simp [hk]
      have hne : hH.eigenvalues k ≠ 1 := fun heq ↦
        hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ k, heq⟩)
      simp [hk, (heig01 k).resolve_right hne]
  let U : Matrix (PauliVec n) (PauliVec n) ℂ := hH.eigenvectorUnitary
  let ψ : EuclideanSpace ℂ (PauliVec n) := WithLp.toLp 2 fun i ↦ U i k₀
  have hψ_norm : ‖ψ‖ = 1 := by
    have hUU : Uᴴ * U = 1 := by
      simpa [star_eq_conjTranspose] using mem_unitaryGroup_iff'.mp hH.eigenvectorUnitary.2
    have hkk := congr_fun₂ hUU k₀ k₀
    simp only [Matrix.mul_apply, conjTranspose_apply, Matrix.one_apply_eq] at hkk
    have hnorm : ‖ψ‖ ^ 2 = 1 := by
      apply Complex.ofReal_injective
      simp only [EuclideanSpace.norm_sq_eq, ψ, Complex.ofReal_sum, Complex.ofReal_pow,
        Complex.ofReal_one]
      have hterm : ∀ i : PauliVec n, (‖U i k₀‖ : ℂ) ^ 2 = star (U i k₀) * U i k₀ := fun i ↦ by
        rw [← Complex.conj_mul', ← RCLike.star_def]
      simp_rw [hterm]
      exact hkk
    nlinarith [norm_nonneg ψ]
  refine ⟨ψ, hψ_norm, ?_⟩
  ext i j
  rw [hH.apply_eq_sum_eigenvalues i j]
  simp only [hk₀_eq, apply_ite, RCLike.ofReal_one, RCLike.ofReal_zero]
  have hterm : ∀ k : PauliVec n,
      (if k = k₀ then (1 : ℂ) else 0) * hH.eigenvectorUnitary i k *
          star (hH.eigenvectorUnitary j k) =
        if k = k₀ then hH.eigenvectorUnitary i k * star (hH.eigenvectorUnitary j k) else 0 :=
    fun k ↦ by split_ifs <;> simp
  simp only [hterm, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  rfl

private lemma bzInfo_eq_trace_sq_of_idempotent {n : ℕ}
    {ρ : Matrix (PauliVec n) (PauliVec n) ℂ}
    (hH : ρ.IsHermitian) (htr : ρ.trace = 1) (hidem : ρ * ρ = ρ) (S : Finset (SympVec n)) :
    bzInfo ρ S = ∑ q ∈ S, RCLike.re ((ρ * hermPauli q) ^ 2).trace := by
  obtain ⟨ψ, _, rfl⟩ := exists_pureStateDensity_of_idempotent hH htr hidem
  exact bzInfo_pureStateDensity_eq_trace_sq ψ S

private lemma trace_hermPauli_mul_sandwich {n : ℕ} (p q p' : SympVec n) :
    (hermPauli p * hermPauli q * hermPauli p' * hermPauli q).trace =
      if p = p' then (if sympOmega p q = 0 then ((2 ^ n : ℕ) : ℂ) else -((2 ^ n : ℕ) : ℂ))
      else 0 := by
  by_cases hω : sympOmega p q = 0
  · have hc : hermPauli p * hermPauli q = hermPauli q * hermPauli p :=
      ((commute_hermPauli_iff p q).mpr hω).eq
    calc (hermPauli p * hermPauli q * hermPauli p' * hermPauli q).trace
        = (hermPauli q * (hermPauli p * hermPauli p' * hermPauli q)).trace := by
          rw [hc]; simp only [Matrix.mul_assoc]
      _ = ((hermPauli p * hermPauli p' * hermPauli q) * hermPauli q).trace := by
          rw [trace_mul_comm]
      _ = (hermPauli p * hermPauli p').trace := by
          rw [Matrix.mul_assoc (hermPauli p * hermPauli p'), hermPauli_mul_self, Matrix.mul_one]
      _ = _ := by rw [trace_hermPauli_mul p p']; simp [hω]
  · have hω1 : sympOmega p q = 1 := (zmod2_cases (sympOmega p q)).resolve_left hω
    have ha : hermPauli p * hermPauli q = -(hermPauli q * hermPauli p) :=
      (anticommute_hermPauli_iff p q).mpr hω1
    calc (hermPauli p * hermPauli q * hermPauli p' * hermPauli q).trace
        = -(hermPauli q * (hermPauli p * hermPauli p' * hermPauli q)).trace := by
          rw [ha, neg_mul, neg_mul, trace_neg]; simp only [Matrix.mul_assoc]
      _ = -((hermPauli p * hermPauli p' * hermPauli q) * hermPauli q).trace := by
          rw [trace_mul_comm]
      _ = -(hermPauli p * hermPauli p').trace := by
          rw [Matrix.mul_assoc (hermPauli p * hermPauli p'), hermPauli_mul_self, Matrix.mul_one]
      _ = _ := by
          rw [trace_hermPauli_mul p p']
          split_ifs <;> simp
where
  zmod2_cases (x : ZMod 2) : x = 0 ∨ x = 1 := by
    fin_cases x <;> [exact Or.inl rfl; exact Or.inr rfl]

/-- General Pauli subset identity (`lm: information in general Pauli subsets`,
`ExplicitConstruction.tex:134-140`, `App-ProofPauliIdentity.tex:3-29`) for any pure idempotent
`ρ`. -/
theorem bzInfo_eq_subsetCommutant_formula_of_idempotent {n : ℕ} (hn : 1 ≤ n)
    (S : Finset (SympVec n)) {ρ : Matrix (PauliVec n) (PauliVec n) ℂ}
    (hH : ρ.IsHermitian) (htr : ρ.trace = 1) (hidem : ρ * ρ = ρ) :
    bzInfo ρ S =
      ((1 - (2 ^ (n - 1) : ℝ)) / (2 ^ (n - 1) : ℝ)) * (S.card : ℝ) +
        ((2 ^ (n - 1) : ℝ)⁻¹) *
          ∑ P ∈ (Finset.univ.erase (0 : SympVec n)),
            ((subsetCommutant S P).card : ℝ) * blochCoeff ρ P ^ 2 := by
  set α : SympVec n → ℝ := blochCoeff ρ
  set E : Finset (SympVec n) := Finset.univ.erase 0
  set A : Matrix (PauliVec n) (PauliVec n) ℂ := ∑ p ∈ E, (α p : ℂ) • hermPauli p
  have htrA : A.trace = 0 := by
    rw [trace_sum]
    refine Finset.sum_eq_zero fun p hp ↦ ?_
    rw [trace_smul, trace_hermPauli,
      ite_eq_right_iff.mpr fun h ↦ absurd h (Finset.mem_erase.mp hp).1, smul_zero]
  have hQ_step : ∀ q : SympVec n,
      ((ρ * hermPauli q) ^ 2).trace =
        (((2 ^ n : ℂ)⁻¹) ^ 2) *
          (((2 ^ n : ℕ) : ℂ) +
            ∑ p ∈ E, (α p : ℂ) ^ 2 *
              (if sympOmega p q = 0 then ((2 ^ n : ℕ) : ℂ) else -((2 ^ n : ℕ) : ℂ))) := by
    intro q
    have hexp : ρ = ((2 ^ n : ℂ)⁻¹) • (1 + A) := bloch_expansion_split hH htr
    have hsqM : (ρ * hermPauli q) ^ 2 =
        (((2 ^ n : ℂ)⁻¹) ^ 2) •
          (1 + hermPauli q * A * hermPauli q + A + A * hermPauli q * A * hermPauli q) := by
      rw [sq, hexp, smul_mul_assoc, mul_smul_comm, smul_mul_assoc, smul_smul, ← sq]
      congr 1
      simp only [add_mul, mul_add, one_mul, mul_one, Matrix.mul_assoc, hermPauli_mul_self]
      abel
    have htrQAQ : (hermPauli q * A * hermPauli q).trace = 0 := by
      rw [Matrix.mul_assoc, trace_mul_comm, Matrix.mul_assoc, hermPauli_mul_self, Matrix.mul_one,
        htrA]
    have htrAQAQ : (A * hermPauli q * A * hermPauli q).trace =
        ∑ p ∈ E, (α p : ℂ) ^ 2 *
          (if sympOmega p q = 0 then ((2 ^ n : ℕ) : ℂ) else -((2 ^ n : ℕ) : ℂ)) := by
      calc (A * hermPauli q * A * hermPauli q).trace
          = ((∑ p ∈ E, (α p : ℂ) • (hermPauli p * hermPauli q)) *
              (∑ p' ∈ E, (α p' : ℂ) • (hermPauli p' * hermPauli q))).trace := by
            simp only [A, Finset.sum_mul, smul_mul_assoc, Matrix.mul_assoc]
        _ = ∑ p ∈ E, ∑ p' ∈ E, (α p : ℂ) * (α p' : ℂ) *
              (hermPauli p * hermPauli q * hermPauli p' * hermPauli q).trace := by
            rw [Finset.sum_mul]; simp_rw [Finset.mul_sum]
            simp only [trace_sum, smul_mul_assoc, mul_smul_comm, trace_smul, smul_eq_mul,
              Matrix.mul_assoc]
            refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun p' _ ↦ ?_
            ring
        _ = ∑ p ∈ E, (α p : ℂ) ^ 2 *
              (if sympOmega p q = 0 then ((2 ^ n : ℕ) : ℂ) else -((2 ^ n : ℕ) : ℂ)) := by
            refine Finset.sum_congr rfl fun p hp ↦ ?_
            simp_rw [trace_hermPauli_mul_sandwich]
            have hcond : ∀ p' ∈ E,
                (α p : ℂ) * (α p' : ℂ) * (if p = p' then
                  (if sympOmega p q = 0 then ((2 ^ n : ℕ) : ℂ) else -((2 ^ n : ℕ) : ℂ))
                  else 0) =
                if p' = p then (α p : ℂ) ^ 2 *
                  (if sympOmega p q = 0 then ((2 ^ n : ℕ) : ℂ) else -((2 ^ n : ℕ) : ℂ))
                  else 0 := by
              intro p' _
              by_cases heq : p' = p
              · subst heq; simp [sq]
              · simp [heq, Ne.symm heq]
            rw [Finset.sum_congr rfl hcond, Finset.sum_ite_eq']; simp [hp]
    rw [hsqM, trace_smul, trace_add, trace_add, trace_add, htrQAQ, htrA, add_zero, add_zero,
      trace_one, card_pauliVec, htrAQAQ, smul_eq_mul]
  have hQ_real : ∀ q : SympVec n,
      RCLike.re ((ρ * hermPauli q) ^ 2).trace =
        ((2 ^ n : ℝ)⁻¹) +
          ((2 ^ n : ℝ)⁻¹) *
            (2 * ∑ p ∈ E.filter (fun p ↦ sympOmega p q = 0), α p ^ 2 - ∑ p ∈ E, α p ^ 2) := by
    intro q
    have hsplit : (∑ p ∈ E, α p ^ 2 * (if sympOmega p q = 0 then (1 : ℝ) else -1)) =
        2 * ∑ p ∈ E.filter (fun p ↦ sympOmega p q = 0), α p ^ 2 - ∑ p ∈ E, α p ^ 2 := by
      have hif : ∀ p : SympVec n, α p ^ 2 * (if sympOmega p q = 0 then (1 : ℝ) else -1) =
          (if sympOmega p q = 0 then 2 * α p ^ 2 else 0) - α p ^ 2 := fun p ↦ by
        split_ifs <;> ring
      simp_rw [hif, Finset.sum_sub_distrib, ← Finset.sum_filter, ← Finset.mul_sum]
    have hC_val : (((2 ^ n : ℂ)⁻¹) ^ 2) *
        (((2 ^ n : ℕ) : ℂ) +
          ∑ p ∈ E, (α p : ℂ) ^ 2 *
            (if sympOmega p q = 0 then ((2 ^ n : ℕ) : ℂ) else -((2 ^ n : ℕ) : ℂ))) =
        ((((2 ^ n : ℝ)⁻¹) +
          ((2 ^ n : ℝ)⁻¹) *
            (2 * ∑ p ∈ E.filter (fun p ↦ sympOmega p q = 0), α p ^ 2 -
              ∑ p ∈ E, α p ^ 2) : ℝ) : ℂ) := by
      rw [← hsplit]
      have hterm : ∀ p ∈ E, (α p : ℂ) ^ 2 *
          (if sympOmega p q = 0 then ((2 ^ n : ℕ) : ℂ) else -((2 ^ n : ℕ) : ℂ)) =
          (2 ^ n : ℂ) * ((α p : ℂ) ^ 2 * (if sympOmega p q = 0 then (1 : ℂ) else -1)) := by
        intro p _; split_ifs <;> simp <;> ring
      rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
      have hc2 : (2 ^ n : ℂ) ≠ 0 := by simp
      rw [Nat.cast_pow, Nat.cast_ofNat, Complex.ofReal_add, Complex.ofReal_mul,
        Complex.ofReal_inv, Complex.ofReal_pow, Complex.ofReal_ofNat, Complex.ofReal_sum]
      have hcast : ∑ p ∈ E, ((α p ^ 2 * (if sympOmega p q = 0 then (1 : ℝ) else -1) : ℝ) : ℂ) =
          ∑ p ∈ E, (α p : ℂ) ^ 2 * (if sympOmega p q = 0 then (1 : ℂ) else -1) := by
        refine Finset.sum_congr rfl fun p _ ↦ ?_
        rw [Complex.ofReal_mul, Complex.ofReal_pow]
        split_ifs <;> simp
      rw [hcast]
      field_simp [hc2]
    rw [hQ_step q, hC_val, re_ofReal]
  have hsum_α : ∑ p ∈ E, α p ^ 2 = (2 ^ n : ℝ) - 1 :=
    sum_blochCoeff_sq_of_idempotent hH htr hidem
  rw [bzInfo_eq_trace_sq_of_idempotent hH htr hidem S]
  simp_rw [hQ_real, hsum_α]
  rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
  have hsum_sub : (∑ q ∈ S, (2 * ∑ p ∈ E.filter (fun p ↦ sympOmega p q = 0), α p ^ 2 -
      ((2 ^ n : ℝ) - 1))) =
      2 * (∑ q ∈ S, ∑ p ∈ E.filter (fun p ↦ sympOmega p q = 0), α p ^ 2) -
        (S.card : ℝ) * ((2 ^ n : ℝ) - 1) := by
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
  rw [hsum_sub]
  have hswap : (∑ q ∈ S, ∑ p ∈ E.filter (fun p ↦ sympOmega p q = 0), α p ^ 2) =
      ∑ p ∈ E, ((subsetCommutant S p).card : ℝ) * α p ^ 2 := by
    have h1 : ∀ q ∈ S, (∑ p ∈ E.filter (fun p ↦ sympOmega p q = 0), α p ^ 2) =
        ∑ p ∈ E, (if sympOmega p q = 0 then α p ^ 2 else 0) :=
      fun q _ ↦ Finset.sum_filter _ _
    rw [Finset.sum_congr rfl h1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    have hsub : subsetCommutant S p = S.filter (fun q ↦ sympOmega p q = 0) := by
      ext q; simp [mem_subsetCommutant_iff]
    rw [hsub, Finset.card_filter, Nat.cast_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    split_ifs <;> simp
  rw [hswap]
  have hpow : (2 ^ n : ℝ) = 2 * (2 ^ (n - 1) : ℝ) := by
    have hn' : n = (n - 1) + 1 := by omega
    conv_lhs => rw [hn', pow_succ']
  have h2m1 : (2 ^ (n - 1) : ℝ) ≠ 0 := (real_two_pow_pos (n - 1)).ne'
  rw [hpow]
  field_simp [h2m1]
  ring

/-- General Pauli subset identity (`lm: information in general Pauli subsets`,
`ExplicitConstruction.tex:134-140`, `App-ProofPauliIdentity.tex:3-29`) for pure states
`pureStateDensity ψ` (`‖ψ‖ = 1`). -/
theorem bzInfo_eq_subsetCommutant_formula {n : ℕ} (hn : 1 ≤ n)
    (S : Finset (SympVec n)) {ψ : EuclideanSpace ℂ (PauliVec n)} (hψ : ‖ψ‖ = 1) :
    bzInfo (pureStateDensity ψ) S =
      ((1 - (2 ^ (n - 1) : ℝ)) / (2 ^ (n - 1) : ℝ)) * (S.card : ℝ) +
        ((2 ^ (n - 1) : ℝ)⁻¹) *
          ∑ P ∈ (Finset.univ.erase (0 : SympVec n)),
            ((subsetCommutant S P).card : ℝ) * blochCoeff (pureStateDensity ψ) P ^ 2 :=
  bzInfo_eq_subsetCommutant_formula_of_idempotent hn S (pureStateDensity_isHermitian ψ)
    (isDensityMatrix_pureStateDensity hψ).trace (pureStateDensity_mul_self_of_norm_eq_one hψ)

end Papers.arxiv_2607_24987
