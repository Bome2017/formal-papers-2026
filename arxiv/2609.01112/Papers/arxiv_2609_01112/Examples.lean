module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shibsankar Das, "Generalized
   Tan-Arlery-Rabaste-Lehmann-Ovarlez Lower Bound on Ambiguity Function of a Set of Sequences
   With Mismatched Filters", arXiv:2609.01112 (v1), https://arxiv.org/abs/2609.01112. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_01112.Defs
import all Papers.arxiv_2609_01112.Defs
import Papers.arxiv_2609_01112.PhaseAndCirculant

/-!
# Intended-Domain Non-Vacuity Witness and Source Discrepancy Counterexamples

This module constructs a concrete non-degenerate sequence and mismatched-filter instance
($M = 2$, $L_x = 2$, $L_s = 1$, $L_y = 4$, $Z_x = 2$, $Z_y = 2$) witnessing joint satisfiability
of all hypotheses in the generalized Tan-Arlery-Rabaste-Lehmann-Ovarlez lower bound, together
with three compiling counterexamples documenting statement discrepancies in the source preprint.

## Main declarations

* `Papers.«arxiv-2609.01112».sampleUnimodularSeqs`,
  `Papers.«arxiv-2609.01112».sampleMismatchedFilters`: orthogonal length-$2$ unimodular sequences
  and zero-padded length-$4$ mismatched filters ($L_s = 1$).
* `Papers.«arxiv-2609.01112».sampleUnimodularSeqs_isUnimodular`,
  `Papers.«arxiv-2609.01112».sampleUnimodularSeqs_energy`: verification of unimodularity and unit
  $\ell^2$ energy.
* `Papers.«arxiv-2609.01112».sample_diag_eq_one`,
  `Papers.«arxiv-2609.01112».sample_zeroDelayMaxAFSq_eq_one`,
  `Papers.«arxiv-2609.01112».sample_lazRankBound_eq`,
  `Papers.«arxiv-2609.01112».sample_normalized_bound_value`: exact evaluation of the zero-delay
  peak, rank bound $l_{2,2}^{2,4} = 5$, and normalized bound $3/35 \le \boldsymbol{\phi}_{\max}^2$.
* `Papers.«arxiv-2609.01112».erratum_one_div_L_energy_ne_one`: counterexample showing that modulus
  $1/L$ in Section II-A yields total energy $1/L \neq 1$ for $L = 2$.
* `Papers.«arxiv-2609.01112».erratum_periodic_af_bound_counterexample`: counterexample showing that
  Section III-B's circulant product identity eq. (9) fails for the periodic mismatched CAF even
  when all cross-ambiguity sidelobes vanish and the normalized bound is strictly positive.
* `Papers.«arxiv-2609.01112».erratum_trivial_laz_single_seq_denom_zero`: counterexample showing
  that the denominator of eqs. (21), (23), and (24) vanishes at $(M, Z_x, Z_y) = (1, 1, 1)$.

## Source correspondence

* Section II-A (`\label{Sec:Preli}`): unit energy and $1/L$ vs. $1/\sqrt{L}$ normalization
  (`sampleUnimodularSeqs_isUnimodular`, `sampleUnimodularSeqs_energy`,
  `erratum_one_div_L_energy_ne_one`).
* Section III-B (`\label{Sec:Proposed:Lower:Bound}`), eqs. (4), (9), (21), (23), and (24)
  (`sample_diag_eq_one`, `sample_zeroDelayMaxAFSq_eq_one`, `sample_lazRankBound_eq`,
  `sample_normalized_bound_value`, `erratum_periodic_af_bound_counterexample`,
  `erratum_trivial_laz_single_seq_denom_zero`).
-/

public section

namespace Papers.arxiv_2609_01112

open scoped BigOperators Matrix

/-- Concrete set of `M = 2` orthogonal unimodular sequences of length `Lx = 2`:
`x^0 = (1/√2, 1/√2)` and `x^1 = (1/√2, -1/√2)`. -/
noncomputable def sampleUnimodularSeqs : Fin 2 → Fin 2 → ℂ
  | 0 => ![(1 / Real.sqrt 2 : ℂ), (1 / Real.sqrt 2 : ℂ)]
  | 1 => ![(1 / Real.sqrt 2 : ℂ), -((1 / Real.sqrt 2 : ℂ))]

lemma sampleUnimodularSeqs_zero :
    sampleUnimodularSeqs 0 = ![(1 / Real.sqrt 2 : ℂ), (1 / Real.sqrt 2 : ℂ)] := by
  delta sampleUnimodularSeqs; rfl

lemma sampleUnimodularSeqs_one :
    sampleUnimodularSeqs 1 = ![(1 / Real.sqrt 2 : ℂ), -((1 / Real.sqrt 2 : ℂ))] := by
  delta sampleUnimodularSeqs; rfl

/-- Concrete set of `M = 2` mismatched filters of length `Ly = 4` (`Ls = 1`) matched to the
interior support of `sampleUnimodularSeqs`. -/
noncomputable def sampleMismatchedFilters : Fin 2 → Fin 4 → ℂ
  | 0 => ![0, (1 / Real.sqrt 2 : ℂ), (1 / Real.sqrt 2 : ℂ), 0]
  | 1 => ![0, (1 / Real.sqrt 2 : ℂ), -((1 / Real.sqrt 2 : ℂ)), 0]

lemma sampleMismatchedFilters_zero :
    sampleMismatchedFilters 0 = ![0, (1 / Real.sqrt 2 : ℂ), (1 / Real.sqrt 2 : ℂ), 0] := by
  delta sampleMismatchedFilters; rfl

lemma sampleMismatchedFilters_one :
    sampleMismatchedFilters 1 = ![0, (1 / Real.sqrt 2 : ℂ), -((1 / Real.sqrt 2 : ℂ)), 0] := by
  delta sampleMismatchedFilters; rfl

private lemma norm_inv_sqrt_two :
    ‖(1 : ℂ) / (Real.sqrt 2 : ℝ)‖ = 1 / Real.sqrt 2 := by
  rw [norm_div, norm_one, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg 2)]

private lemma inv_sqrt_two_mul_self :
    ((Real.sqrt 2 : ℂ))⁻¹ * ((Real.sqrt 2 : ℂ))⁻¹ = (2 : ℂ)⁻¹ := by
  rw [← mul_inv, ← sq]
  have hsq : ((Real.sqrt 2 : ℂ)) ^ 2 = (2 : ℂ) := by
    exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  rw [hsq]

private lemma exp_quarter_two_pi_I :
    Complex.exp (2 * Real.pi * Complex.I * (1 : ℂ) * (1 : ℂ) / 4) = Complex.I := by
  have harg : 2 * Real.pi * Complex.I * (1 : ℂ) * (1 : ℂ) / 4 =
      (Real.pi / 2 : ℂ) * Complex.I := by ring
  rw [harg, Complex.exp_pi_div_two_mul_I]

private lemma exp_half_two_pi_I :
    Complex.exp (2 * Real.pi * Complex.I * (1 : ℂ) * (2 : ℂ) / 4) = -1 := by
  have harg : 2 * Real.pi * Complex.I * (1 : ℂ) * (2 : ℂ) / 4 =
      (Real.pi : ℂ) * Complex.I := by ring
  rw [harg, Complex.exp_pi_mul_I]

private lemma exp_neg_quarter_two_pi_I :
    Complex.exp (2 * Real.pi * Complex.I * (-1 : ℂ) * (1 : ℂ) / 4) = -Complex.I := by
  have harg : 2 * Real.pi * Complex.I * (-1 : ℂ) * (1 : ℂ) / 4 =
      -((Real.pi / 2 : ℂ) * Complex.I) := by ring
  rw [harg, Complex.exp_neg, Complex.exp_pi_div_two_mul_I, Complex.inv_I]

private lemma exp_neg_half_two_pi_I :
    Complex.exp (2 * Real.pi * Complex.I * (-1 : ℂ) * (2 : ℂ) / 4) = -1 := by
  have harg : 2 * Real.pi * Complex.I * (-1 : ℂ) * (2 : ℂ) / 4 =
      -((Real.pi : ℂ) * Complex.I) := by ring
  rw [harg, Complex.exp_neg, Complex.exp_pi_mul_I, inv_neg, inv_one]

private lemma norm_half_I_sub_half_sq :
    ‖(1 / 2 : ℂ) * Complex.I + (1 / 2 : ℂ) * (-1)‖ ^ 2 = 1 / 2 := by
  have hsplit : (1 / 2 : ℂ) * Complex.I + (1 / 2 : ℂ) * (-1) =
      ((-1 / 2 : ℝ) : ℂ) + ((1 / 2 : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [← Complex.normSq_eq_norm_sq, hsplit, Complex.normSq_add_mul_I]
  norm_num

private lemma norm_neg_half_I_sub_half_sq :
    ‖(1 / 2 : ℂ) * (-Complex.I) + (1 / 2 : ℂ) * (-1)‖ ^ 2 = 1 / 2 := by
  have hsplit : (1 / 2 : ℂ) * (-Complex.I) + (1 / 2 : ℂ) * (-1) =
      ((-1 / 2 : ℝ) : ℂ) + ((-1 / 2 : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [← Complex.normSq_eq_norm_sq, hsplit, Complex.normSq_add_mul_I]
  norm_num

/-- Both sequences in `sampleUnimodularSeqs` satisfy `IsUnimodularSeq` for `Lx = 2`. -/
theorem sampleUnimodularSeqs_isUnimodular :
    ∀ m : Fin 2, IsUnimodularSeq (sampleUnimodularSeqs m) := by
  intro m
  rw [isUnimodularSeq_iff]
  intro l
  fin_cases m <;> fin_cases l <;>
    simp [sampleUnimodularSeqs_zero, sampleUnimodularSeqs_one]

/-- Both sequences in `sampleUnimodularSeqs` have unit $\ell^2$ energy. -/
theorem sampleUnimodularSeqs_energy :
    ∀ m : Fin 2, ∑ l : Fin 2, ‖sampleUnimodularSeqs m l‖ ^ 2 = 1 :=
  fun m => sequenceEnergy_eq_one_of_unimodular (by decide : 0 < 2)
    (sampleUnimodularSeqs_isUnimodular m)

private lemma sample_aperiodicCAF_zero_delay (m : Fin 2) (ν : ℤ) :
    aperiodicMismatchedCAF 1 sampleUnimodularSeqs sampleMismatchedFilters m m 0 ν =
      (1 / 2 : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (ν : ℂ) * (1 : ℂ) / 4) +
        (1 / 2 : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (ν : ℂ) * (2 : ℂ) / 4) := by
  have ha00 : aperiodicExtend (sampleUnimodularSeqs 0) 0 = 1 / Real.sqrt 2 := rfl
  have ha01 : aperiodicExtend (sampleUnimodularSeqs 0) 1 = 1 / Real.sqrt 2 := rfl
  have ha10 : aperiodicExtend (sampleUnimodularSeqs 1) 0 = 1 / Real.sqrt 2 := rfl
  have ha11 : aperiodicExtend (sampleUnimodularSeqs 1) 1 = -(1 / Real.sqrt 2) := rfl
  have hf01 : sampleMismatchedFilters 0 1 = 1 / Real.sqrt 2 := rfl
  have hf02 : sampleMismatchedFilters 0 2 = 1 / Real.sqrt 2 := rfl
  have hf11 : sampleMismatchedFilters 1 1 = 1 / Real.sqrt 2 := rfl
  have hf12 : sampleMismatchedFilters 1 2 = -(1 / Real.sqrt 2) := rfl
  rw [aperiodicMismatchedCAF_def, Fin.sum_univ_four]
  fin_cases m
  · simp [aperiodicExtend_of_neg, aperiodicExtend_of_ge, ha00, ha01, hf01, hf02,
      inv_sqrt_two_mul_self]
  · simp [aperiodicExtend_of_neg, aperiodicExtend_of_ge, ha10, ha11, hf11, hf12,
      inv_sqrt_two_mul_self]

/-- At delay `τ = 0` and Doppler `ν = 0`, the aperiodic mismatched auto-ambiguity function of
`sampleUnimodularSeqs` and `sampleMismatchedFilters` equals `1` for every `m : Fin 2`. -/
theorem sample_diag_eq_one :
    ∀ m : Fin 2,
      aperiodicMismatchedCAF 1 sampleUnimodularSeqs sampleMismatchedFilters m m 0 0 = 1 := by
  intro m
  rw [sample_aperiodicCAF_zero_delay]
  norm_num

/-- For `Zy = 2`, the zero-delay maximum squared auto-ambiguity value `zeroDelayMaxAFSq` equals `1`
for each `m : Fin 2` (since `ν = ±1` gives `‖(±I - 1)/2‖^2 = 1/2 ≤ 1`, while `ν = 0` gives `1`). -/
theorem sample_zeroDelayMaxAFSq_eq_one :
    ∀ m : Fin 2,
      zeroDelayMaxAFSq 1 sampleUnimodularSeqs sampleMismatchedFilters 2 m = 1 := by
  intro m
  have hge :
      (1 : ℝ) ≤ zeroDelayMaxAFSq 1 sampleUnimodularSeqs sampleMismatchedFilters 2 m := by
    have h0 := norm_sq_le_zeroDelayMaxAFSq 1 sampleUnimodularSeqs sampleMismatchedFilters
      (Zy := 2) m (ν := 0) (by decide) (by decide)
    rw [sample_diag_eq_one m, norm_one, one_pow] at h0
    exact h0
  have hle_nn :
      ((Finset.Ioo (-(2 : ℤ)) (2 : ℤ)).sup fun ν =>
        ‖aperiodicMismatchedCAF 1 sampleUnimodularSeqs sampleMismatchedFilters m m 0 ν‖₊ ^ 2) ≤
      (1 : NNReal) := by
    refine Finset.sup_le fun ν hν => ?_
    rw [Finset.mem_Ioo] at hν
    have hcases : ν = -1 ∨ ν = 0 ∨ ν = 1 := by omega
    rw [← NNReal.coe_le_coe, NNReal.coe_pow, coe_nnNorm, NNReal.coe_one]
    rcases hcases with rfl | rfl | rfl
    · rw [sample_aperiodicCAF_zero_delay]
      simp only [Int.cast_neg, Int.cast_one]
      rw [exp_neg_quarter_two_pi_I, exp_neg_half_two_pi_I, norm_neg_half_I_sub_half_sq]
      norm_num
    · rw [sample_diag_eq_one m, norm_one, one_pow]
    · rw [sample_aperiodicCAF_zero_delay]
      simp only [Int.cast_one]
      rw [exp_quarter_two_pi_I, exp_half_two_pi_I, norm_half_I_sub_half_sq]
      norm_num
  exact le_antisymm (NNReal.coe_le_coe.mpr hle_nn) hge

/-- For `M = 2, Zx = 2, Zy = 2, Lx = 2, Ly = 4`, the rank bound equals `min(8, 5) = 5`. -/
theorem sample_lazRankBound_eq :
    lazRankBound 2 2 2 2 4 = 5 := by
  rw [lazRankBound_def]
  decide

private lemma sample_aperiodicCAF_zero_zero_one_zero :
    aperiodicMismatchedCAF 1 sampleUnimodularSeqs sampleMismatchedFilters 0 0 1 0 = 1 / 2 := by
  have ha00 : aperiodicExtend (sampleUnimodularSeqs 0) 0 = 1 / Real.sqrt 2 := rfl
  have hf02 : sampleMismatchedFilters 0 2 = 1 / Real.sqrt 2 := rfl
  have hf03 : sampleMismatchedFilters 0 3 = 0 := rfl
  rw [aperiodicMismatchedCAF_def, Fin.sum_univ_four]
  simp [aperiodicExtend_of_neg, ha00, hf02, hf03, inv_sqrt_two_mul_self]

/-- In the concrete witness `(M, Lx, Ls, Ly, Zx, Zy) = (2, 2, 1, 4, 2, 2)`, the normalized optimal
lower bound evaluates to `3 / 35` and is strictly satisfied by `mismatchedMaxAFSq` (indeed, the
`(0, 0)` auto-ambiguity sidelobe at `(τ, ν) = (1, 0)` has squared modulus `1 / 4 ≥ 3 / 35`). -/
theorem sample_normalized_bound_value :
    ((2 : ℝ) * 2 * 2 - (lazRankBound 2 2 2 2 4 : ℝ)) /
        ((lazRankBound 2 2 2 2 4 : ℝ) * ((2 : ℝ) * 2 * 2 - 1)) = 3 / 35 ∧
      3 / 35 ≤ mismatchedMaxAFSq 1 sampleUnimodularSeqs sampleMismatchedFilters 2 2 := by
  refine ⟨?_, ?_⟩
  · rw [sample_lazRankBound_eq]
    norm_num
  · have hside :
        ‖aperiodicMismatchedCAF 1 sampleUnimodularSeqs sampleMismatchedFilters 0 0 1 0‖ ^ 2 ≤
          mismatchedMaxAFSq 1 sampleUnimodularSeqs sampleMismatchedFilters 2 2 :=
      norm_sq_le_mismatchedMaxAFSq_of_ne_pair 1 sampleUnimodularSeqs sampleMismatchedFilters
        (by decide : ((1 : ℤ), (0 : ℤ)) ≠ (0, 0))
        (by decide) (by decide) (by decide) (by decide)
    rw [sample_aperiodicCAF_zero_zero_one_zero] at hside
    have hnorm : ‖(1 / 2 : ℂ)‖ ^ 2 = (1 / 4 : ℝ) := by norm_num
    linarith

/-- **Source erratum 1 (Section II-A)**: setting each entry modulus of a length-`L` sequence to
`1 / L` gives total $\ell^2$ energy `1 / L ≠ 1` for `L = 2` (unit energy requires `1 / √L`). -/
theorem erratum_one_div_L_energy_ne_one :
    let x : Fin 2 → ℂ := fun _ => (1 / 2 : ℂ)
    (∀ l : Fin 2, ‖x l‖ = 1 / (2 : ℝ)) ∧ ∑ l : Fin 2, ‖x l‖ ^ 2 ≠ 1 := by
  dsimp only
  refine ⟨fun _ => by norm_num, ?_⟩
  rw [Fin.sum_univ_two]
  norm_num

private lemma sample_periodicCAF_diag (m : Fin 2) :
    periodicMismatchedCAF 0 sampleUnimodularSeqs sampleUnimodularSeqs m m 0 0 = 1 := by
  have hp00 : periodicExtend (sampleUnimodularSeqs 0) 0 = 1 / Real.sqrt 2 := rfl
  have hp01 : periodicExtend (sampleUnimodularSeqs 0) 1 = 1 / Real.sqrt 2 := rfl
  have hp10 : periodicExtend (sampleUnimodularSeqs 1) 0 = 1 / Real.sqrt 2 := rfl
  have hp11 : periodicExtend (sampleUnimodularSeqs 1) 1 = -(1 / Real.sqrt 2) := rfl
  have hs00 : sampleUnimodularSeqs 0 0 = 1 / Real.sqrt 2 := rfl
  have hs01 : sampleUnimodularSeqs 0 1 = 1 / Real.sqrt 2 := rfl
  have hs10 : sampleUnimodularSeqs 1 0 = 1 / Real.sqrt 2 := rfl
  have hs11 : sampleUnimodularSeqs 1 1 = -(1 / Real.sqrt 2) := rfl
  rw [periodicMismatchedCAF_zero_shift_self, periodicCAF_def, Fin.sum_univ_two]
  fin_cases m
  · simp [hp00, hp01, hs00, hs01, inv_sqrt_two_mul_self]
    norm_num
  · simp [hp10, hp11, hs10, hs11, inv_sqrt_two_mul_self]
    norm_num

private lemma periodicExtend_sampleSeq_zero (k : ℤ) :
    periodicExtend (sampleUnimodularSeqs 0) k = 1 / Real.sqrt 2 := by
  rw [periodicExtend_def]
  simp only [Nat.ofNat_pos, ↓reduceDIte, Nat.cast_ofNat]
  have hlt : k.natMod 2 < 2 := Int.natMod_lt (by decide)
  have hcases : k.natMod 2 = 0 ∨ k.natMod 2 = 1 := by omega
  rcases hcases with h0 | h1
  · have hfin : (⟨k.natMod 2, hlt⟩ : Fin 2) = 0 := Fin.ext h0
    rw [hfin]
    rfl
  · have hfin : (⟨k.natMod 2, hlt⟩ : Fin 2) = 1 := Fin.ext h1
    rw [hfin]
    rfl

private lemma natMod_two_pair (τ : ℤ) :
    ((-τ).natMod 2 = 0 ∧ (1 - τ).natMod 2 = 1) ∨
      ((-τ).natMod 2 = 1 ∧ (1 - τ).natMod 2 = 0) := by
  change ((-τ % 2).toNat = 0 ∧ ((1 - τ) % 2).toNat = 1) ∨
    ((-τ % 2).toNat = 1 ∧ ((1 - τ) % 2).toNat = 0)
  omega

private lemma sample_periodicCAF_offDiag (m n : Fin 2) (hmn : m ≠ n) (τ : ℤ) :
    periodicMismatchedCAF 0 sampleUnimodularSeqs sampleUnimodularSeqs m n τ 0 = 0 := by
  have hs00 : sampleUnimodularSeqs 0 0 = 1 / Real.sqrt 2 := rfl
  have hs01 : sampleUnimodularSeqs 0 1 = 1 / Real.sqrt 2 := rfl
  have hs10 : sampleUnimodularSeqs 1 0 = 1 / Real.sqrt 2 := rfl
  have hs11 : sampleUnimodularSeqs 1 1 = -(1 / Real.sqrt 2) := rfl
  rw [periodicMismatchedCAF_zero_shift_self, periodicCAF_def, Fin.sum_univ_two]
  fin_cases m <;> fin_cases n
  · exact False.elim (hmn rfl)
  · simp [periodicExtend_sampleSeq_zero, hs10, hs11]
  · simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, Fin.coe_ofNat_eq_mod, Nat.zero_mod,
      Nat.one_mod, Nat.cast_zero, zero_sub, Int.cast_zero, mul_zero, zero_div, Complex.exp_zero,
      mul_one, Nat.cast_one, hs00, hs01]
    rw [← add_mul]
    have hlt0 : (-τ).natMod 2 < 2 := Int.natMod_lt (by decide)
    have hlt1 : (1 - τ).natMod 2 < 2 := Int.natMod_lt (by decide)
    have hsum_zero :
        periodicExtend (sampleUnimodularSeqs 1) (-τ) +
          periodicExtend (sampleUnimodularSeqs 1) (1 - τ) = 0 := by
      rw [periodicExtend_def, periodicExtend_def]
      simp only [Nat.ofNat_pos, ↓reduceDIte, Nat.cast_ofNat]
      rcases natMod_two_pair τ with ⟨h0, h1⟩ | ⟨h0, h1⟩
      · have hf0 : (⟨(-τ).natMod 2, hlt0⟩ : Fin 2) = 0 := Fin.ext h0
        have hf1 : (⟨(1 - τ).natMod 2, hlt1⟩ : Fin 2) = 1 := Fin.ext h1
        rw [hf0, hf1, hs10, hs11]
        ring
      · have hf0 : (⟨(-τ).natMod 2, hlt0⟩ : Fin 2) = 1 := Fin.ext h0
        have hf1 : (⟨(1 - τ).natMod 2, hlt1⟩ : Fin 2) = 0 := Fin.ext h1
        rw [hf0, hf1, hs10, hs11]
        ring
    rw [hsum_zero, zero_mul]
  · exact False.elim (hmn rfl)

private lemma sample_periodicCAF_zero_zero_one_zero :
    periodicMismatchedCAF 0 sampleUnimodularSeqs sampleUnimodularSeqs 0 0 1 0 = 1 := by
  have hs00 : sampleUnimodularSeqs 0 0 = 1 / Real.sqrt 2 := rfl
  have hs01 : sampleUnimodularSeqs 0 1 = 1 / Real.sqrt 2 := rfl
  rw [periodicMismatchedCAF_zero_shift_self, periodicCAF_def, Fin.sum_univ_two]
  simp [periodicExtend_sampleSeq_zero, hs00, hs01, inv_sqrt_two_mul_self]
  norm_num

private lemma sample_aperiodicCAF_matched_zero_zero_one_zero :
    aperiodicMismatchedCAF 0 sampleUnimodularSeqs sampleUnimodularSeqs 0 0 1 0 = 1 / 2 := by
  have ha00 : aperiodicExtend (sampleUnimodularSeqs 0) 0 = 1 / Real.sqrt 2 := rfl
  have hs01 : sampleUnimodularSeqs 0 1 = 1 / Real.sqrt 2 := rfl
  rw [aperiodicMismatchedCAF_zero_shift_self, aperiodicCAF_def, Fin.sum_univ_two]
  simp [aperiodicExtend_of_neg, ha00, hs01, inv_sqrt_two_mul_self]

/-- **Source erratum 2 (Section III-B)**: for `sampleUnimodularSeqs` (`M = 2, Lx = 2`) with
matched-length filters `Ls = 0, Ly = 2` and `Zx = 2, Zy = 1`, the diagonal periodic auto-ambiguity
values equal `1`, every periodic cross-ambiguity sidelobe (`m ≠ n`) in `lazZone 2 1` vanishes, and
the normalized bound evaluates to `1 / 9 > 0`, yet Section III-B's circulant product identity
eq. (9) fails in norm at `(p, q) = (1, 0)` (`τ = 1`): the circulant product entry has norm `1 / 2`
(matching `aperiodicMismatchedCAF`), whereas `‖periodicMismatchedCAF 0 x x 0 0 1 0‖ = 1`. -/
theorem erratum_periodic_af_bound_counterexample :
    (∀ m : Fin 2,
      periodicMismatchedCAF 0 sampleUnimodularSeqs sampleUnimodularSeqs m m 0 0 = 1) ∧
    maxCAFSq (periodicMismatchedCAF 0 sampleUnimodularSeqs sampleUnimodularSeqs) 2 1 = 0 ∧
    ‖((rightCirculant (dopplerSeq 2 0 (sampleUnimodularSeqs 0) 0)) *
      (rightCirculant (dopplerFilter 2 0 (Nat.zero_le 2) (sampleUnimodularSeqs 0) 0))ᴴ)
      ⟨1, by decide⟩ ⟨0, by decide⟩‖ ≠
      ‖periodicMismatchedCAF 0 sampleUnimodularSeqs sampleUnimodularSeqs 0 0 1 0‖ ∧
    0 < ((2 : ℝ) * 2 * 1 - (lazRankBound 2 2 1 2 2 : ℝ)) /
      ((lazRankBound 2 2 1 2 2 : ℝ) * ((2 : ℝ) * 2 * 1 - 1)) := by
  refine ⟨sample_periodicCAF_diag, ?_, ?_, ?_⟩
  · have hsup_zero :
        (((Finset.univ.offDiag : Finset (Fin 2 × Fin 2)) ×ˢ lazGrid 2 1).sup fun q =>
          ‖periodicMismatchedCAF 0 sampleUnimodularSeqs sampleUnimodularSeqs
            q.1.1 q.1.2 q.2.1 q.2.2‖₊ ^ 2) = (0 : NNReal) := by
      refine le_antisymm (Finset.sup_le fun q hq => ?_) bot_le
      rcases Finset.mem_product.mp hq with ⟨hoff, hgrid⟩
      have hmn : q.1.1 ≠ q.1.2 := (Finset.mem_offDiag.mp hoff).2.2
      have hν : q.2.2 = 0 := by
        have hmem := (mem_lazGrid_iff.mp hgrid).2.2
        omega
      rw [hν, sample_periodicCAF_offDiag q.1.1 q.1.2 hmn q.2.1]
      simp
    exact NNReal.coe_eq_zero.mpr hsup_zero
  · have hcirc := circulant_dopplerSeq_mul_conjTranspose_dopplerFilter
      (M := 2) (Lx := 2) (Ly := 2) 0 rfl (by decide : 0 < 2)
      sampleUnimodularSeqs sampleUnimodularSeqs 0 0 0 0
      ⟨1, by decide⟩ ⟨0, by decide⟩ (by decide)
    have hnorm_circ :
        ‖((rightCirculant (dopplerSeq 2 0 (sampleUnimodularSeqs 0) 0)) *
          (rightCirculant (dopplerFilter 2 0 (Nat.zero_le 2) (sampleUnimodularSeqs 0) 0))ᴴ)
          ⟨1, by decide⟩ ⟨0, by decide⟩‖ = 1 / 2 := by
      rw [hcirc]
      simp only [Nat.cast_one, Nat.cast_zero, sub_zero, mul_zero, zero_div, Complex.exp_zero,
        mul_one]
      rw [sample_aperiodicCAF_matched_zero_zero_one_zero]
      norm_num
    rw [hnorm_circ, sample_periodicCAF_zero_zero_one_zero, norm_one]
    norm_num
  · have hrk : lazRankBound 2 2 1 2 2 = 3 := by
      rw [lazRankBound_def]
      decide
    rw [hrk]
    norm_num

/-- **Source erratum 3 (Section III-B, eqs. (21), (23), (24))**: for a single sequence (`M = 1`)
and the trivial low-ambiguity zone `Zx = 1, Zy = 1` (permitted by `1 ≤ Zx ≤ Lx` and
`1 ≤ Zy ≤ Ly`), the denominator factor `M^2 - M * ∑ p, ∑ u, α_p^2 * β_u^2` vanishes. -/
theorem erratum_trivial_laz_single_seq_denom_zero :
    let α : Fin 1 → ℝ := uniformWeight 1
    let β : Fin 1 → ℝ := uniformWeight 1
    (1 : ℝ) ^ 2 - (1 : ℝ) * ∑ p : Fin 1, ∑ u : Fin 1, α p ^ 2 * β u ^ 2 = 0 := by
  dsimp only
  simp [uniformWeight_apply]

end Papers.arxiv_2609_01112
