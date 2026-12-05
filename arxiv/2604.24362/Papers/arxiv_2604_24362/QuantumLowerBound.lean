module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lennart Binkowski, "Practical lower bounds
   for hybrid quantum interior point methods in linear programming", arXiv:2604.24362,
   https://arxiv.org/abs/2604.24362. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_24362.SpectralConditioning
public import Mathlib.RingTheory.Polynomial.Chebyshev

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Quantum Preliminaries, Query Count Calculus, and Exclusion Pipeline (`arXiv:2604.24362`)

This module formalizes the quantum state preliminaries of Section 3.2, the Chebyshev QLSA query
count and quantum cycle cost monotonicity of Section 4.1–4.2 (`lemma:QueryCount`,
`equation:QuantumCost`, `figure:LowerBoundPipeline`), and the end-to-end practical quantum
advantage exclusion theorems of Sections 4–6 of `arXiv:2604.24362`:

## Main results

- `amplitudeState_norm_eq_one`, `flagSuccessState_condState_one`,
  `flagSuccessState_prob_eq_norm_sq`: normalization of amplitude encodings
  (`equation:AmplitudeEncoding`, `main.tex:294-296`) and flag-qubit success probability
  (`main.tex:383-385`) using `CslibFrontier.Foundations.Quantum.{Measurement,Bipartite}`.
- `chebyshevT_recurrence`, `chebyshevT_unique_of_eval_cos`: recurrence and trigonometric
  uniqueness characterization of Chebyshev polynomials of the first kind (Footnote 1,
  `main.tex:301-302`), reusing `Mathlib.RingTheory.Polynomial.Chebyshev` and
  `Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic`.
- `iterativeRefinement_exact_correction`, `iterativeRefinement_inexact_residual`: exact and
  inexact residual reduction identities for iterative refinement (`main.tex:398-401`).
- `sparseEntryOracle_involutive`, `sparseIndexOracle_bijective`: reversibility properties of the
  sparse matrix-access oracles `O_M` and `O_F` (`lemma:QueryCount`, `main.tex:430`).
- `quantumCycleLowerBound_eq_tomography_mul_qlsa`, `chebyshevInnerCeil_pos`,
  `chebyshevOuterCeil_ge_two`, `chebyshevQueryCount_mono_gamma`, `chebyshevQueryCount_mono_nQAA`,
  `chebyshevQueryCount_antitone_eps`, `quantumCycleLowerBound_mono_dim`,
  `quantumCycleLowerBound_mono_gamma`, `quantumCycleLowerBound_antitone_eps`: positivity and
  monotonicity calculus for Lemma 1 and Equation (10).
- `tomography_irreducible_floor`: spectral-independent tomography lower bound
  `8 (d - 1) / ε² ≤ quantumCycleLowerBound d γ ε` (`main.tex:586-588`).
- `benevolent_pipeline_cycle_lower_bound`, `practical_quantum_advantage_excluded`,
  `mnes_practical_advantage_excluded_of_le`, `mnes_practical_advantage_excluded_of_lt`,
  `oss_practical_advantage_excluded`: rigorous end-to-end exclusion theorems combining LP
  structure, MNES/OSS conditioning (and Hermitian dilation), Ritz/sampling lower bounds, and
  benevolent hardware/algorithmic assumptions (`figure:LowerBoundPipeline`, `main.tex:412`,
  `main.tex:551-552`, `main.tex:584`).
-/

public section

namespace Papers.arxiv_2604_24362

open Matrix

section QuantumPreliminaries

/-- Amplitude encoding `|v⟩ = ‖v‖⁻¹ ∑ᵢ vᵢ |i⟩` is a unit vector for every nonzero real vector `v`
(`equation:AmplitudeEncoding`, `main.tex:294-296`). -/
theorem amplitudeState_norm_eq_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    {v : EuclideanSpace ℝ ι} (hv : v ≠ 0) :
    ‖amplitudeState v‖ = 1 := by
  rw [amplitudeState_eq, norm_smul, Complex.norm_real,
    Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg v))]
  have hsum_norm : ‖∑ i : ι, (v.ofLp i : ℂ) • Cslib.Quantum.ket i‖ = ‖v‖ := by
    have hsq : ‖∑ i : ι, (v.ofLp i : ℂ) • Cslib.Quantum.ket i‖ ^ 2 = ‖v‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hcoord : (∑ i : ι, (v.ofLp i : ℂ) • Cslib.Quantum.ket i).ofLp j = (v.ofLp j : ℂ) := by
        simp [Cslib.Quantum.ket_apply]
      rw [hcoord, Complex.norm_real]
    nlinarith [norm_nonneg (∑ i : ι, (v.ofLp i : ℂ) • Cslib.Quantum.ket i), norm_nonneg v]
  rw [hsum_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)]

/-- Conditioning the flag-qubit heralded state `|η⟩ = |0⟩|ψ⟩ + |1⟩|φ⟩` on flag outcome `|1⟩`
recovers `|φ⟩` (`main.tex:383-385`). -/
theorem flagSuccessState_condState_one {ι : Type*} (ψ φ : EuclideanSpace ℂ ι) :
    Cslib.Quantum.condState (1 : Fin 2) (flagSuccessState ψ φ) = φ := by
  rw [flagSuccessState_eq, map_add, Cslib.Quantum.condState_prodState,
    Cslib.Quantum.condState_prodState]
  simp [Cslib.Quantum.ket_apply]

/-- The success probability `|(⟨1| ⊗ I_d) |η⟩|²` of observing the success flag `|1⟩` in
`|η⟩ = |0⟩|ψ⟩ + |1⟩|φ⟩` equals `‖φ‖²` (`main.tex:385`). -/
theorem flagSuccessState_prob_eq_norm_sq {ι : Type*} [Fintype ι] (ψ φ : EuclideanSpace ℂ ι) :
    Cslib.Quantum.measureProb (flagSuccessState ψ φ) (Finset.univ.filter fun p ↦ p.1 = 1) =
      ‖φ‖ ^ 2 := by
  rw [← Cslib.Quantum.norm_condState_sq, flagSuccessState_condState_one]

/-- Three-term recurrence defining Chebyshev polynomials of the first kind:
`T_0 = 1`, `T_1 = X`, and `T_{n+1} = 2 X T_n - T_{n-1}` (Footnote 1, `main.tex:301`). -/
theorem chebyshevT_recurrence :
    Polynomial.Chebyshev.T ℝ 0 = 1 ∧
      Polynomial.Chebyshev.T ℝ 1 = Polynomial.X ∧
      ∀ n : ℕ, Polynomial.Chebyshev.T ℝ ((n : ℤ) + 1) =
        2 * Polynomial.X * Polynomial.Chebyshev.T ℝ n -
          Polynomial.Chebyshev.T ℝ ((n : ℤ) - 1) :=
  ⟨Polynomial.Chebyshev.T_zero ℝ, Polynomial.Chebyshev.T_one ℝ,
    fun n ↦ Polynomial.Chebyshev.T_add_one ℝ (n : ℤ)⟩

/-- Uniqueness characterization of Chebyshev polynomials of the first kind (Footnote 1,
`main.tex:302`): `T_n` is the unique real polynomial satisfying `P(cos θ) = cos(n θ)` for all
`θ ∈ ℝ`. -/
theorem chebyshevT_unique_of_eval_cos (n : ℕ) (P : Polynomial ℝ)
    (hP : ∀ θ : ℝ, P.eval (Real.cos θ) = Real.cos ((n : ℝ) * θ)) :
    P = Polynomial.Chebyshev.T ℝ n := by
  have hdiff : ∀ x ∈ Set.Icc (-1 : ℝ) 1, (P - Polynomial.Chebyshev.T ℝ n).eval x = 0 := by
    intro x hx
    rw [Polynomial.eval_sub, ← Real.cos_arccos hx.1 hx.2, hP (Real.arccos x)]
    have hT := Polynomial.Chebyshev.T_real_cos (n := (n : ℤ)) (θ := Real.arccos x)
    rw [hT]
    simp
  have hinf : {x : ℝ | (P - Polynomial.Chebyshev.T ℝ n).IsRoot x}.Infinite := by
    refine (Set.Icc_infinite (by norm_num : (-1 : ℝ) < 1)).mono fun x hx ↦ ?_
    exact hdiff x hx
  exact sub_eq_zero.mp (Polynomial.eq_zero_of_infinite_isRoot _ hinf)

/-- Exact iterative refinement identity (`main.tex:398-401`): if `r = b - M x̃` and `M c = r`,
then `x̃ + c` solves `M x = b` exactly. -/
theorem iterativeRefinement_exact_correction {ι : Type*} [Fintype ι]
    (M : Matrix ι ι ℝ) (b xApprox corr : ι → ℝ)
    (hcorr : M *ᵥ corr = b - M *ᵥ xApprox) :
    M *ᵥ (xApprox + corr) = b := by
  rw [mulVec_add, hcorr]
  abel

/-- Inexact iterative refinement residual identity (`main.tex:398-401`): if the correction system
`M c = r` (`r = b - M x̃`) is solved inexactly by `c̃` with residual `r₂ = r - M c̃`, then the
updated iterate `x̃ + c̃` has residual `b - M (x̃ + c̃) = r₂`. -/
theorem iterativeRefinement_inexact_residual {ι : Type*} [Fintype ι]
    (M : Matrix ι ι ℝ) (b xApprox corrApprox : ι → ℝ) :
    b - M *ᵥ (xApprox + corrApprox) = (b - M *ᵥ xApprox) - M *ᵥ corrApprox := by
  rw [mulVec_add]
  abel

/-- The sparse matrix-entry oracle `O_M : |j, k, z⟩ ↦ |j, k, z ⊕ M_{jk}⟩` is an involution
(hence unitary on computational basis states) whenever the data register has characteristic `2`
(`z + z = 0`, `lemma:QueryCount`, `main.tex:430`). -/
theorem sparseEntryOracle_involutive {ι Z : Type*} [AddCommGroup Z]
    (hchar : ∀ z : Z, z + z = 0) (M : ι → ι → Z) :
    Function.Involutive (sparseEntryOracle M) := by
  intro ⟨j, k, z⟩
  simp only [sparseEntryOracle_apply, add_assoc, hchar, add_zero]

/-- The sparse row-index oracle `O_F : |j, l⟩ ↦ |j, ι(j, l)⟩` is bijective whenever each row
index map `ι(j, ·)` is bijective (`lemma:QueryCount`, `main.tex:430`). -/
theorem sparseIndexOracle_bijective {ι κ : Type*} {idx : ι → κ → κ}
    (hidx : ∀ j : ι, Function.Bijective (idx j)) :
    Function.Bijective (sparseIndexOracle idx) := by
  constructor
  · rintro ⟨j₁, l₁⟩ ⟨j₂, l₂⟩ h
    simp only [sparseIndexOracle_apply, Prod.mk.injEq] at h
    rcases h with ⟨rfl, hl⟩
    exact Prod.ext rfl ((hidx j₁).1 hl)
  · rintro ⟨j, l⟩
    obtain ⟨l', hl'⟩ := (hidx j).2 l
    exact ⟨(j, l'), by rw [sparseIndexOracle_apply, hl']⟩

end QuantumPreliminaries

section QueryAndCostCalculus

/-- Algebraic link between Equation (10) (`equation:QuantumCost`) and Lemma 1 (`lemma:QueryCount`)
at `n_QAA = 1`: multiplying the Chebyshev QLSA query count by the copy-access tomography factor
`(d - 1) / ε²` yields `quantumCycleLowerBound d (s * κ) ε` (`main.tex:442-446`). -/
theorem quantumCycleLowerBound_eq_tomography_mul_qlsa (d : ℕ) (s κ ε : ℝ) :
    quantumCycleLowerBound d (effectiveDifficulty s κ) ε =
      ((d : ℝ) - 1) / ε ^ 2 * chebyshevQueryCount s κ ε 1 := by
  rw [quantumCycleLowerBound_eq, chebyshevQueryCount_eq]
  ring

/-- Helper: `Real.logb 2 x > 0` whenever `1 < x`. -/
private lemma logb_two_pos {x : ℝ} (hx : 1 < x) : 0 < Real.logb 2 x :=
  Real.logb_pos (by norm_num : (1 : ℝ) < 2) hx

/-- For `0 < ε < γ`, the inner ceiling `chebyshevInnerCeil γ ε` is at least `1`. -/
theorem chebyshevInnerCeil_pos {γ ε : ℝ} (hε : 0 < ε) (hγε : ε < γ) :
    1 ≤ chebyshevInnerCeil γ ε := by
  rw [chebyshevInnerCeil_eq]
  have hγ : 0 < γ := lt_trans hε hγε
  have hdiv : 1 < γ / ε := (one_lt_div hε).mpr hγε
  have hlog : 0 < Real.logb 2 (γ / ε) := logb_two_pos hdiv
  have hprod : 0 < γ ^ 2 * Real.logb 2 (γ / ε) := mul_pos (sq_pos_of_pos hγ) hlog
  exact Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr hprod).ne'

/-- For `0 < ε ≤ 1` and `ε < γ`, the outer ceiling `chebyshevOuterCeil γ ε` is at least `2`. -/
theorem chebyshevOuterCeil_ge_two {γ ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) (hγε : ε < γ) :
    2 ≤ chebyshevOuterCeil γ ε := by
  rw [chebyshevOuterCeil_eq]
  have hK1 : (1 : ℝ) ≤ (chebyshevInnerCeil γ ε : ℝ) := by
    exact_mod_cast chebyshevInnerCeil_pos hε hγε
  have h4eps : (4 : ℝ) ≤ 4 / ε := by
    rw [le_div_iff₀ hε]
    linarith
  have h4K : (4 : ℝ) ≤ 4 / ε * (chebyshevInnerCeil γ ε : ℝ) := by nlinarith
  have hlog2 : (2 : ℝ) ≤ Real.logb 2 (4 / ε * (chebyshevInnerCeil γ ε : ℝ)) := by
    have h4 : Real.logb 2 (4 : ℝ) = 2 := by
      have : (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) := by norm_num
      rw [this, Real.logb_pow, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)]
      norm_num
    calc (2 : ℝ) = Real.logb 2 (4 : ℝ) := h4.symm
      _ ≤ Real.logb 2 (4 / ε * (chebyshevInnerCeil γ ε : ℝ)) :=
          (Real.logb_le_logb (by norm_num : (1 : ℝ) < 2) (by norm_num) (by linarith)).mpr h4K
  have hprod : (2 : ℝ) ≤ (chebyshevInnerCeil γ ε : ℝ) *
      Real.logb 2 (4 / ε * (chebyshevInnerCeil γ ε : ℝ)) := by nlinarith
  have hgt1 : (1 : ℝ) < Real.sqrt ((chebyshevInnerCeil γ ε : ℝ) *
      Real.logb 2 (4 / ε * (chebyshevInnerCeil γ ε : ℝ))) := by
    have hsq : (1 : ℝ) < (chebyshevInnerCeil γ ε : ℝ) *
        Real.logb 2 (4 / ε * (chebyshevInnerCeil γ ε : ℝ)) := by linarith
    calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
      _ < Real.sqrt _ := Real.sqrt_lt_sqrt (by norm_num) hsq
  have hnat : (1 : ℕ) < ⌈Real.sqrt ((chebyshevInnerCeil γ ε : ℝ) *
      Real.logb 2 (4 / ε * (chebyshevInnerCeil γ ε : ℝ)))⌉₊ :=
    Nat.lt_ceil.mpr (by simpa using hgt1)
  omega

/-- Monotonicity of `chebyshevInnerCeil` in effective difficulty `γ`. -/
theorem chebyshevInnerCeil_mono_gamma {γ₁ γ₂ ε : ℝ} (hε : 0 < ε) (hγε : ε < γ₁)
    (hγ : γ₁ ≤ γ₂) :
    chebyshevInnerCeil γ₁ ε ≤ chebyshevInnerCeil γ₂ ε := by
  rw [chebyshevInnerCeil_eq, chebyshevInnerCeil_eq]
  apply Nat.ceil_mono
  have hγ1 : 0 < γ₁ := lt_trans hε hγε
  have hdiv1 : 1 < γ₁ / ε := (one_lt_div hε).mpr hγε
  have hdiv_le : γ₁ / ε ≤ γ₂ / ε := div_le_div_of_nonneg_right hγ hε.le
  have hlog1 : 0 < Real.logb 2 (γ₁ / ε) := logb_two_pos hdiv1
  have hlog_le : Real.logb 2 (γ₁ / ε) ≤ Real.logb 2 (γ₂ / ε) :=
    (Real.logb_le_logb (by norm_num : (1 : ℝ) < 2) (by linarith) (by linarith)).mpr hdiv_le
  have hsq_le : γ₁ ^ 2 ≤ γ₂ ^ 2 := pow_le_pow_left₀ hγ1.le hγ 2
  exact mul_le_mul hsq_le hlog_le hlog1.le (sq_nonneg γ₂)

/-- Monotonicity of `chebyshevOuterCeil` in effective difficulty `γ`. -/
theorem chebyshevOuterCeil_mono_gamma {γ₁ γ₂ ε : ℝ} (hε : 0 < ε) (hε4 : ε < 4)
    (hγε : ε < γ₁) (hγ : γ₁ ≤ γ₂) :
    chebyshevOuterCeil γ₁ ε ≤ chebyshevOuterCeil γ₂ ε := by
  rw [chebyshevOuterCeil_eq, chebyshevOuterCeil_eq]
  apply Nat.ceil_mono
  apply Real.sqrt_le_sqrt
  have hK1 : (1 : ℝ) ≤ (chebyshevInnerCeil γ₁ ε : ℝ) := by
    exact_mod_cast chebyshevInnerCeil_pos hε hγε
  have hKle : (chebyshevInnerCeil γ₁ ε : ℝ) ≤ (chebyshevInnerCeil γ₂ ε : ℝ) := by
    exact_mod_cast chebyshevInnerCeil_mono_gamma hε hγε hγ
  have h4eps : 1 < 4 / ε := (one_lt_div hε).mpr hε4
  have harg1 : 1 < 4 / ε * (chebyshevInnerCeil γ₁ ε : ℝ) := by nlinarith
  have harg_le : 4 / ε * (chebyshevInnerCeil γ₁ ε : ℝ) ≤ 4 / ε * (chebyshevInnerCeil γ₂ ε : ℝ) :=
    mul_le_mul_of_nonneg_left hKle (by positivity)
  have hlog1 : 0 < Real.logb 2 (4 / ε * (chebyshevInnerCeil γ₁ ε : ℝ)) := logb_two_pos harg1
  have hlog_le : Real.logb 2 (4 / ε * (chebyshevInnerCeil γ₁ ε : ℝ)) ≤
      Real.logb 2 (4 / ε * (chebyshevInnerCeil γ₂ ε : ℝ)) :=
    (Real.logb_le_logb (by norm_num : (1 : ℝ) < 2) (by linarith) (by linarith)).mpr harg_le
  exact mul_le_mul hKle hlog_le hlog1.le (by linarith)

/-- Antitonicity of `chebyshevInnerCeil` in precision `ε` (tighter precision increases cost). -/
theorem chebyshevInnerCeil_antitone_eps {γ ε₁ ε₂ : ℝ} (hε1 : 0 < ε₁) (hε : ε₁ ≤ ε₂)
    (hγε2 : ε₂ < γ) :
    chebyshevInnerCeil γ ε₂ ≤ chebyshevInnerCeil γ ε₁ := by
  rw [chebyshevInnerCeil_eq, chebyshevInnerCeil_eq]
  apply Nat.ceil_mono
  have hε2 : 0 < ε₂ := lt_of_lt_of_le hε1 hε
  have hγ : 0 < γ := lt_trans hε2 hγε2
  have hdiv_le : γ / ε₂ ≤ γ / ε₁ := div_le_div_of_nonneg_left hγ.le hε1 hε
  have hlog_le : Real.logb 2 (γ / ε₂) ≤ Real.logb 2 (γ / ε₁) :=
    (Real.logb_le_logb (by norm_num : (1 : ℝ) < 2) (div_pos hγ hε2) (div_pos hγ hε1)).mpr hdiv_le
  exact mul_le_mul_of_nonneg_left hlog_le (sq_nonneg γ)

/-- Antitonicity of `chebyshevOuterCeil` in precision `ε`. -/
theorem chebyshevOuterCeil_antitone_eps {γ ε₁ ε₂ : ℝ} (hε1 : 0 < ε₁) (hε : ε₁ ≤ ε₂)
    (hε2_4 : ε₂ < 4) (hγε2 : ε₂ < γ) :
    chebyshevOuterCeil γ ε₂ ≤ chebyshevOuterCeil γ ε₁ := by
  rw [chebyshevOuterCeil_eq, chebyshevOuterCeil_eq]
  apply Nat.ceil_mono
  apply Real.sqrt_le_sqrt
  have hε2 : 0 < ε₂ := lt_of_lt_of_le hε1 hε
  have hK2 : (1 : ℝ) ≤ (chebyshevInnerCeil γ ε₂ : ℝ) := by
    exact_mod_cast chebyshevInnerCeil_pos hε2 hγε2
  have hKle : (chebyshevInnerCeil γ ε₂ : ℝ) ≤ (chebyshevInnerCeil γ ε₁ : ℝ) := by
    exact_mod_cast chebyshevInnerCeil_antitone_eps hε1 hε hγε2
  have h4_le : 4 / ε₂ ≤ 4 / ε₁ := div_le_div_of_nonneg_left (by norm_num) hε1 hε
  have h4_gt1 : 1 < 4 / ε₂ := (one_lt_div hε2).mpr hε2_4
  have harg2 : 1 < 4 / ε₂ * (chebyshevInnerCeil γ ε₂ : ℝ) := by nlinarith
  have harg_le : 4 / ε₂ * (chebyshevInnerCeil γ ε₂ : ℝ) ≤ 4 / ε₁ * (chebyshevInnerCeil γ ε₁ : ℝ) :=
    mul_le_mul h4_le hKle (by linarith) (by positivity)
  have hlog2 : 0 < Real.logb 2 (4 / ε₂ * (chebyshevInnerCeil γ ε₂ : ℝ)) := logb_two_pos harg2
  have hlog_le : Real.logb 2 (4 / ε₂ * (chebyshevInnerCeil γ ε₂ : ℝ)) ≤
      Real.logb 2 (4 / ε₁ * (chebyshevInnerCeil γ ε₁ : ℝ)) :=
    (Real.logb_le_logb (by norm_num : (1 : ℝ) < 2) (by linarith) (by linarith)).mpr harg_le
  exact mul_le_mul hKle hlog_le hlog2.le (by linarith)

/-- Monotonicity of `chebyshevQueryCount` in `n_QAA` (setting `n_QAA = 1` lower-bounds any
`n_QAA ≥ 1`, `main.tex:437`). -/
theorem chebyshevQueryCount_mono_nQAA (s κ ε : ℝ) {n₁ n₂ : ℝ} (hn : n₁ ≤ n₂) :
    chebyshevQueryCount s κ ε n₁ ≤ chebyshevQueryCount s κ ε n₂ := by
  rw [chebyshevQueryCount_eq, chebyshevQueryCount_eq]
  exact mul_le_mul_of_nonneg_left hn (by positivity)

/-- Monotonicity of `chebyshevQueryCount` in `κ` (and equivalently `γ = s · κ`). -/
theorem chebyshevQueryCount_mono_kappa {s κ₁ κ₂ ε nQAA : ℝ} (hs : 0 ≤ s) (hε : 0 < ε)
    (hε4 : ε < 4) (hγε : ε < s * κ₁) (hκ : κ₁ ≤ κ₂) (hn : 0 ≤ nQAA) :
    chebyshevQueryCount s κ₁ ε nQAA ≤ chebyshevQueryCount s κ₂ ε nQAA := by
  rw [chebyshevQueryCount_eq, chebyshevQueryCount_eq]
  have hγ : effectiveDifficulty s κ₁ ≤ effectiveDifficulty s κ₂ := by
    rw [effectiveDifficulty_eq_mul, effectiveDifficulty_eq_mul]
    exact mul_le_mul_of_nonneg_left hκ hs
  have hγε' : ε < effectiveDifficulty s κ₁ := by
    rwa [effectiveDifficulty_eq_mul]
  have hceil : (chebyshevOuterCeil (effectiveDifficulty s κ₁) ε : ℝ) ≤
      (chebyshevOuterCeil (effectiveDifficulty s κ₂) ε : ℝ) := by
    exact_mod_cast chebyshevOuterCeil_mono_gamma hε hε4 hγε' hγ
  have h8 : 8 * (chebyshevOuterCeil (effectiveDifficulty s κ₁) ε : ℝ) ≤
      8 * (chebyshevOuterCeil (effectiveDifficulty s κ₂) ε : ℝ) := by linarith
  exact mul_le_mul_of_nonneg_right h8 hn

/-- Antitonicity of `chebyshevQueryCount` in precision `ε`. -/
theorem chebyshevQueryCount_antitone_eps {s κ ε₁ ε₂ nQAA : ℝ} (hε1 : 0 < ε₁) (hε : ε₁ ≤ ε₂)
    (hε2_4 : ε₂ < 4) (hγε2 : ε₂ < s * κ) (hn : 0 ≤ nQAA) :
    chebyshevQueryCount s κ ε₂ nQAA ≤ chebyshevQueryCount s κ ε₁ nQAA := by
  rw [chebyshevQueryCount_eq, chebyshevQueryCount_eq]
  have hγε2' : ε₂ < effectiveDifficulty s κ := by
    rwa [effectiveDifficulty_eq_mul]
  have hceil : (chebyshevOuterCeil (effectiveDifficulty s κ) ε₂ : ℝ) ≤
      (chebyshevOuterCeil (effectiveDifficulty s κ) ε₁ : ℝ) := by
    exact_mod_cast chebyshevOuterCeil_antitone_eps hε1 hε hε2_4 hγε2'
  have h8 : 8 * (chebyshevOuterCeil (effectiveDifficulty s κ) ε₂ : ℝ) ≤
      8 * (chebyshevOuterCeil (effectiveDifficulty s κ) ε₁ : ℝ) := by linarith
  exact mul_le_mul_of_nonneg_right h8 hn

/-- Monotonicity of `quantumCycleLowerBound` in system dimension `d`. -/
theorem quantumCycleLowerBound_mono_dim {d₁ d₂ : ℕ} (hd : d₁ ≤ d₂) (γ ε : ℝ) :
    quantumCycleLowerBound d₁ γ ε ≤ quantumCycleLowerBound d₂ γ ε := by
  rw [quantumCycleLowerBound_eq, quantumCycleLowerBound_eq]
  have hd' : (d₁ : ℝ) ≤ (d₂ : ℝ) := by exact_mod_cast hd
  have hnum : 8 * ((d₁ : ℝ) - 1) / ε ^ 2 ≤ 8 * ((d₂ : ℝ) - 1) / ε ^ 2 :=
    div_le_div_of_nonneg_right (by linarith) (sq_nonneg ε)
  exact mul_le_mul_of_nonneg_right hnum (Nat.cast_nonneg _)

/-- Monotonicity of `quantumCycleLowerBound` in effective difficulty `γ` (`main.tex:533`). -/
theorem quantumCycleLowerBound_mono_gamma {d : ℕ} (hd : 1 ≤ d) {γ₁ γ₂ ε : ℝ}
    (hε : 0 < ε) (hε4 : ε < 4) (hγε : ε < γ₁) (hγ : γ₁ ≤ γ₂) :
    quantumCycleLowerBound d γ₁ ε ≤ quantumCycleLowerBound d γ₂ ε := by
  rw [quantumCycleLowerBound_eq, quantumCycleLowerBound_eq]
  have hd' : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hpref : 0 ≤ 8 * ((d : ℝ) - 1) / ε ^ 2 := by
    apply div_nonneg
    · linarith
    · exact sq_nonneg ε
  have hceil : (chebyshevOuterCeil γ₁ ε : ℝ) ≤ (chebyshevOuterCeil γ₂ ε : ℝ) := by
    exact_mod_cast chebyshevOuterCeil_mono_gamma hε hε4 hγε hγ
  exact mul_le_mul_of_nonneg_left hceil hpref

/-- Antitonicity of `quantumCycleLowerBound` in precision `ε` (inserting `ε = 10⁻¹` lower-bounds
any tighter precision `ε ≤ 10⁻¹`, `main.tex:448-451`). -/
theorem quantumCycleLowerBound_antitone_eps {d : ℕ} (hd : 1 ≤ d) {γ ε₁ ε₂ : ℝ}
    (hε1 : 0 < ε₁) (hε : ε₁ ≤ ε₂) (hε2_4 : ε₂ < 4) (hγε2 : ε₂ < γ) :
    quantumCycleLowerBound d γ ε₂ ≤ quantumCycleLowerBound d γ ε₁ := by
  rw [quantumCycleLowerBound_eq, quantumCycleLowerBound_eq]
  have hd' : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hpref_le : 8 * ((d : ℝ) - 1) / ε₂ ^ 2 ≤ 8 * ((d : ℝ) - 1) / ε₁ ^ 2 :=
    div_le_div_of_nonneg_left (by linarith) (sq_pos_of_pos hε1) (pow_le_pow_left₀ hε1.le hε 2)
  have hceil_le : (chebyshevOuterCeil γ ε₂ : ℝ) ≤ (chebyshevOuterCeil γ ε₁ : ℝ) := by
    exact_mod_cast chebyshevOuterCeil_antitone_eps hε1 hε hε2_4 hγε2
  have hpref2_nonneg : 0 ≤ 8 * ((d : ℝ) - 1) / ε₂ ^ 2 := by
    apply div_nonneg
    · linarith
    · exact sq_nonneg ε₂
  exact mul_le_mul hpref_le hceil_le (Nat.cast_nonneg _) (le_trans hpref2_nonneg hpref_le)

/-- Irreducible tomography floor (Conclusion, `main.tex:586-588`): regardless of spectral
conditioning (`κ ≥ 1`, `γ > ε`), for any `d ≥ 1` and `0 < ε ≤ 1`, the quantum cycle lower bound
is at least `8 (d - 1) / ε²` (in fact at least `16 (d - 1) / ε²`). -/
theorem tomography_irreducible_floor {d : ℕ} (hd : 1 ≤ d) {γ ε : ℝ}
    (hε : 0 < ε) (hε1 : ε ≤ 1) (hγε : ε < γ) :
    8 * ((d : ℝ) - 1) / ε ^ 2 ≤ quantumCycleLowerBound d γ ε ∧
      16 * ((d : ℝ) - 1) / ε ^ 2 ≤ quantumCycleLowerBound d γ ε := by
  rw [quantumCycleLowerBound_eq]
  have hd' : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hpref : 0 ≤ 8 * ((d : ℝ) - 1) / ε ^ 2 := by
    apply div_nonneg
    · linarith
    · exact sq_nonneg ε
  have hceil2 : (2 : ℝ) ≤ (chebyshevOuterCeil γ ε : ℝ) := by
    exact_mod_cast chebyshevOuterCeil_ge_two hε hε1 hγε
  have h16 : 16 * ((d : ℝ) - 1) / ε ^ 2 = 8 * ((d : ℝ) - 1) / ε ^ 2 * 2 := by ring
  refine ⟨?_, ?_⟩
  · calc 8 * ((d : ℝ) - 1) / ε ^ 2 = 8 * ((d : ℝ) - 1) / ε ^ 2 * 1 := (mul_one _).symm
      _ ≤ 8 * ((d : ℝ) - 1) / ε ^ 2 * (chebyshevOuterCeil γ ε : ℝ) :=
          mul_le_mul_of_nonneg_left (by linarith) hpref
  · rw [h16]
    exact mul_le_mul_of_nonneg_left hceil2 hpref

end QueryAndCostCalculus

section BenevolentExclusionPipeline

/-- Core benevolent-assumption cycle lower bound (`figure:LowerBoundPipeline`, Sections 4.1–4.3,
`main.tex:371-379`, `435-465`): combining any condition-number lower bound `κLo ≤ κ`, benevolent
precision `ε ≤ ε₀` (e.g. `ε₀ = 10⁻¹`), single QAA iteration `1 ≤ nQAA`, single IR step `1 ≤ nIR`,
single IPM iteration `1 ≤ nIPM`, single-cycle oracle `1 ≤ cOracle`, copy-access tomography bound
`(d - 1) / ε² ≤ Ttomo`, and Chebyshev QLSA query lower bound `Q(s, κ, ε, nQAA) ≤ Qactual` yields a
rigorous lower bound on total quantum processor cycles. -/
theorem benevolent_pipeline_cycle_lower_bound {d : ℕ} (hd : 1 ≤ d)
    {s κ κLo ε ε₀ nQAA nIR nIPM cOracle Ttomo Qactual : ℝ}
    (hs : 0 ≤ s) (hκ : κLo ≤ κ)
    (hε : 0 < ε) (hε_le : ε ≤ ε₀) (hε0_4 : ε₀ < 4) (hγLo : ε₀ < s * κLo)
    (hnQAA : 1 ≤ nQAA) (hnIR : 1 ≤ nIR) (hnIPM : 1 ≤ nIPM) (hcOracle : 1 ≤ cOracle)
    (hTtomo : ((d : ℝ) - 1) / ε ^ 2 ≤ Ttomo)
    (hQactual : chebyshevQueryCount s κ ε nQAA ≤ Qactual) :
    quantumCycleLowerBound d (effectiveDifficulty s κLo) ε₀ ≤
      nIPM * nIR * Ttomo * cOracle * Qactual := by
  have hγ_le : effectiveDifficulty s κLo ≤ effectiveDifficulty s κ := by
    rw [effectiveDifficulty_eq_mul, effectiveDifficulty_eq_mul]
    exact mul_le_mul_of_nonneg_left hκ hs
  have hγLo' : ε₀ < effectiveDifficulty s κLo := by
    rwa [effectiveDifficulty_eq_mul]
  have hε0 : 0 < ε₀ := lt_of_lt_of_le hε hε_le
  have hstep1 : quantumCycleLowerBound d (effectiveDifficulty s κLo) ε₀ ≤
      quantumCycleLowerBound d (effectiveDifficulty s κ) ε₀ :=
    quantumCycleLowerBound_mono_gamma hd hε0 hε0_4 hγLo' hγ_le
  have hγ_gt : ε₀ < effectiveDifficulty s κ := lt_of_lt_of_le hγLo' hγ_le
  have hstep2 : quantumCycleLowerBound d (effectiveDifficulty s κ) ε₀ ≤
      quantumCycleLowerBound d (effectiveDifficulty s κ) ε :=
    quantumCycleLowerBound_antitone_eps hd hε hε_le hε0_4 hγ_gt
  have hQ1_le : chebyshevQueryCount s κ ε 1 ≤ Qactual :=
    le_trans (chebyshevQueryCount_mono_nQAA s κ ε hnQAA) hQactual
  have hQ1_nonneg : 0 ≤ chebyshevQueryCount s κ ε 1 := by
    rw [chebyshevQueryCount_eq]
    positivity
  have htomo_nonneg : 0 ≤ ((d : ℝ) - 1) / ε ^ 2 := by
    have hd' : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    exact div_nonneg (by linarith) (sq_nonneg ε)
  have hstep3 : quantumCycleLowerBound d (effectiveDifficulty s κ) ε ≤ Ttomo * Qactual := by
    rw [quantumCycleLowerBound_eq_tomography_mul_qlsa]
    exact mul_le_mul hTtomo hQ1_le hQ1_nonneg (le_trans htomo_nonneg hTtomo)
  have hTQ_nonneg : 0 ≤ Ttomo * Qactual :=
    mul_nonneg (le_trans htomo_nonneg hTtomo) (le_trans hQ1_nonneg hQ1_le)
  have hmult : 1 ≤ nIPM * nIR * cOracle :=
    one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hnIPM hnIR) hcOracle
  have hstep4 : Ttomo * Qactual ≤ nIPM * nIR * Ttomo * cOracle * Qactual := by
    have hrearr : nIPM * nIR * Ttomo * cOracle * Qactual =
        (nIPM * nIR * cOracle) * (Ttomo * Qactual) := by ring
    rw [hrearr]
    exact le_mul_of_one_le_left hTQ_nonneg hmult
  exact le_trans hstep1 (le_trans hstep2 (le_trans hstep3 hstep4))

/-- Practical quantum advantage exclusion principle (Section 4 `main.tex:412`, Section 5
`main.tex:551-552`, Conclusion `main.tex:584`): if the benevolent quantum runtime lower bound
`τCycle · C(d, s · κLo, ε₀)` already exceeds the classical runtime `tClassical`, then no
realisation of the hybrid QIPM with cycle time `τActual ≥ τCycle` can beat `tClassical`. -/
theorem practical_quantum_advantage_excluded {d : ℕ} (hd : 1 ≤ d)
    {s κ κLo ε ε₀ nQAA nIR nIPM cOracle Ttomo Qactual τCycle τActual tClassical : ℝ}
    (hs : 0 ≤ s) (hκ : κLo ≤ κ)
    (hε : 0 < ε) (hε_le : ε ≤ ε₀) (hε0_4 : ε₀ < 4) (hγLo : ε₀ < s * κLo)
    (hnQAA : 1 ≤ nQAA) (hnIR : 1 ≤ nIR) (hnIPM : 1 ≤ nIPM) (hcOracle : 1 ≤ cOracle)
    (hTtomo : ((d : ℝ) - 1) / ε ^ 2 ≤ Ttomo)
    (hQactual : chebyshevQueryCount s κ ε nQAA ≤ Qactual)
    (hτPos : 0 < τCycle) (hτ : τCycle ≤ τActual)
    (hexcl : tClassical < τCycle * quantumCycleLowerBound d (effectiveDifficulty s κLo) ε₀) :
    tClassical < τActual * (nIPM * nIR * Ttomo * cOracle * Qactual) := by
  have hcyc := benevolent_pipeline_cycle_lower_bound hd hs hκ hε hε_le hε0_4 hγLo
    hnQAA hnIR hnIPM hcOracle hTtomo hQactual
  have hC_nonneg : 0 ≤ quantumCycleLowerBound d (effectiveDifficulty s κLo) ε₀ := by
    rw [quantumCycleLowerBound_eq]
    have hd' : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    apply mul_nonneg
    · exact div_nonneg (by linarith) (sq_nonneg ε₀)
    · exact Nat.cast_nonneg _
  have hmul : τCycle * quantumCycleLowerBound d (effectiveDifficulty s κLo) ε₀ ≤
      τActual * (nIPM * nIR * Ttomo * cOracle * Qactual) :=
    mul_le_mul hτ hcyc hC_nonneg (le_trans hτPos.le hτ)
  exact lt_of_lt_of_le hexcl hmul

/-- End-to-end MNES practical quantum advantage exclusion theorem for `n - m ≥ m`
(Sections 4.1–4.3 & 5, `figure:LowerBoundPipeline`): wires the standard-form LP basis split
`e : ι ⊕ ν ≃ κ`, canonical initial iterate `(1_n, 0_m, 1_n)`, exact MNES sparsity `s(M̂)`, and
Ritz/sampling singular-value bounds `sMaxLo ≤ σ_max(F̄)`, `σ_min(F̄) ≤ sMinHi` directly into
the quantum runtime exclusion guarantee. -/
theorem mnes_practical_advantage_excluded_of_le {ι ν κ : Type*}
    [Fintype ι] [Fintype ν] [Fintype κ] [DecidableEq ι] [DecidableEq ν] [DecidableEq κ]
    [Nonempty ι] {A : Matrix ι κ ℝ} {e : ι ⊕ ν ≃ κ}
    (hAB : IsUnit (basicBlock A e)) (hle : Fintype.card ι ≤ Fintype.card ν)
    {sMaxLo sMinHi ε ε₀ nQAA nIR nIPM cOracle Ttomo Qactual τCycle τActual tClassical : ℝ}
    (hsMaxLo_nonneg : 0 ≤ sMaxLo)
    (hsMaxLo : sMaxLo ≤ matrixSigmaMax (reducedNonbasic A e))
    (hsMinHi : matrixSigmaMin (reducedNonbasic A e) ≤ sMinHi)
    (hε : 0 < ε) (hε_le : ε ≤ ε₀) (hε0_4 : ε₀ < 4)
    (hγLo : ε₀ <
      (matrixSparsity (mnesMatrix A e (canonicalInitX κ) (canonicalInitS κ)) : ℝ) *
        ((1 + sMaxLo ^ 2) / (1 + sMinHi ^ 2)))
    (hnQAA : 1 ≤ nQAA) (hnIR : 1 ≤ nIR) (hnIPM : 1 ≤ nIPM) (hcOracle : 1 ≤ cOracle)
    (hTtomo : ((Fintype.card ι : ℝ) - 1) / ε ^ 2 ≤ Ttomo)
    (hQactual : chebyshevQueryCount
      (matrixSparsity (mnesMatrix A e (canonicalInitX κ) (canonicalInitS κ)) : ℝ)
      (matrixCondNumber (mnesMatrix A e (canonicalInitX κ) (canonicalInitS κ))) ε nQAA ≤ Qactual)
    (hτPos : 0 < τCycle) (hτ : τCycle ≤ τActual)
    (hexcl : tClassical < τCycle * quantumCycleLowerBound (Fintype.card ι)
      (effectiveDifficulty
        (matrixSparsity (mnesMatrix A e (canonicalInitX κ) (canonicalInitS κ)) : ℝ)
        ((1 + sMaxLo ^ 2) / (1 + sMinHi ^ 2))) ε₀) :
    tClassical < τActual * (nIPM * nIR * Ttomo * cOracle * Qactual) := by
  have hκ := mnesCanonical_condNumber_lower_bound hAB hle hsMaxLo_nonneg hsMaxLo hsMinHi
  exact practical_quantum_advantage_excluded Fintype.card_pos (Nat.cast_nonneg _) hκ
    hε hε_le hε0_4 hγLo hnQAA hnIR hnIPM hcOracle hTtomo hQactual hτPos hτ hexcl

/-- End-to-end MNES practical quantum advantage exclusion theorem for the rank-deficient case
`n - m < m` (`main.tex:528`), where `λ_min(M̂) = 1` and `κ(M̂) = 1 + σ_max(F̄)²` exactly. -/
theorem mnes_practical_advantage_excluded_of_lt {ι ν κ : Type*}
    [Fintype ι] [Fintype ν] [Fintype κ] [DecidableEq ι] [DecidableEq ν] [DecidableEq κ]
    [Nonempty ι] {A : Matrix ι κ ℝ} {e : ι ⊕ ν ≃ κ}
    (hAB : IsUnit (basicBlock A e)) (hlt : Fintype.card ν < Fintype.card ι)
    {sMaxLo ε ε₀ nQAA nIR nIPM cOracle Ttomo Qactual τCycle τActual tClassical : ℝ}
    (hsMaxLo_nonneg : 0 ≤ sMaxLo)
    (hsMaxLo : sMaxLo ≤ matrixSigmaMax (reducedNonbasic A e))
    (hε : 0 < ε) (hε_le : ε ≤ ε₀) (hε0_4 : ε₀ < 4)
    (hγLo : ε₀ <
      (matrixSparsity (mnesMatrix A e (canonicalInitX κ) (canonicalInitS κ)) : ℝ) *
        (1 + sMaxLo ^ 2))
    (hnQAA : 1 ≤ nQAA) (hnIR : 1 ≤ nIR) (hnIPM : 1 ≤ nIPM) (hcOracle : 1 ≤ cOracle)
    (hTtomo : ((Fintype.card ι : ℝ) - 1) / ε ^ 2 ≤ Ttomo)
    (hQactual : chebyshevQueryCount
      (matrixSparsity (mnesMatrix A e (canonicalInitX κ) (canonicalInitS κ)) : ℝ)
      (matrixCondNumber (mnesMatrix A e (canonicalInitX κ) (canonicalInitS κ))) ε nQAA ≤ Qactual)
    (hτPos : 0 < τCycle) (hτ : τCycle ≤ τActual)
    (hexcl : tClassical < τCycle * quantumCycleLowerBound (Fintype.card ι)
      (effectiveDifficulty
        (matrixSparsity (mnesMatrix A e (canonicalInitX κ) (canonicalInitS κ)) : ℝ)
        (1 + sMaxLo ^ 2)) ε₀) :
    tClassical < τActual * (nIPM * nIR * Ttomo * cOracle * Qactual) := by
  have hκ := mnesCanonical_condNumber_lower_bound_of_lt hAB hlt hsMaxLo_nonneg hsMaxLo
  exact practical_quantum_advantage_excluded Fintype.card_pos (Nat.cast_nonneg _) hκ
    hε hε_le hε0_4 hγLo hnQAA hnIR hnIPM hcOracle hTtomo hQactual hτPos hτ hexcl

/-- End-to-end OSS practical quantum advantage exclusion theorem (Sections 4.1–4.3 & 5,
Footnote 2, `figure:LowerBoundPipeline`): wires the non-Hermitian OSS matrix `O` via its
Hermitian dilation `Õ = [[0, O], [Oᴴ, 0]]` (which preserves exact sparsity `s(Õ) = s(O)` and
condition number `κ(Õ) = κ(O)`) and Ritz/sampling singular-value bounds `sMaxLo ≤ σ_max(O)`,
`σ_min(O) ≤ sMinHi` directly into the quantum runtime exclusion guarantee. -/
theorem oss_practical_advantage_excluded {ι ν κ : Type*}
    [Fintype ι] [Fintype ν] [Fintype κ] [DecidableEq ι] [DecidableEq ν] [DecidableEq κ]
    [Nonempty κ] {A : Matrix ι κ ℝ} {e : ι ⊕ ν ≃ κ}
    (hAB : IsUnit (basicBlock A e))
    {sMaxLo sMinHi ε ε₀ nQAA nIR nIPM cOracle Ttomo Qactual τCycle τActual tClassical : ℝ}
    (hsMaxLo : sMaxLo ≤ matrixSigmaMax (ossSquareMatrix A e (canonicalInitX κ) (canonicalInitS κ)))
    (hsMinHi : matrixSigmaMin (ossSquareMatrix A e (canonicalInitX κ) (canonicalInitS κ)) ≤ sMinHi)
    (hε : 0 < ε) (hε_le : ε ≤ ε₀) (hε0_4 : ε₀ < 4)
    (hγLo : ε₀ <
      (matrixSparsity (ossMatrix A e (canonicalInitX κ) (canonicalInitS κ)) : ℝ) *
        (sMaxLo / sMinHi))
    (hnQAA : 1 ≤ nQAA) (hnIR : 1 ≤ nIR) (hnIPM : 1 ≤ nIPM) (hcOracle : 1 ≤ cOracle)
    (hTtomo : ((Fintype.card κ : ℝ) - 1) / ε ^ 2 ≤ Ttomo)
    (hQactual : chebyshevQueryCount
      (matrixSparsity
        (hermitianDilation (ossSquareMatrix A e (canonicalInitX κ) (canonicalInitS κ))) : ℝ)
      (matrixCondNumber
        (hermitianDilation (ossSquareMatrix A e (canonicalInitX κ) (canonicalInitS κ))))
      ε nQAA ≤ Qactual)
    (hτPos : 0 < τCycle) (hτ : τCycle ≤ τActual)
    (hexcl : tClassical < τCycle * quantumCycleLowerBound (Fintype.card κ)
      (effectiveDifficulty
        (matrixSparsity (ossMatrix A e (canonicalInitX κ) (canonicalInitS κ)) : ℝ)
        (sMaxLo / sMinHi)) ε₀) :
    tClassical < τActual * (nIPM * nIR * Ttomo * cOracle * Qactual) := by
  let O := ossSquareMatrix A e (canonicalInitX κ) (canonicalInitS κ)
  have hO_unit : IsUnit O :=
    ossSquareMatrix_isUnit hAB
      (fun k ↦ by rw [canonicalInitX_apply]; exact zero_lt_one)
      (fun k ↦ by rw [canonicalInitS_apply]; exact zero_lt_one)
  have hκ_O : sMaxLo / sMinHi ≤ matrixCondNumber O :=
    condNumber_lower_bound_of_sigma_bounds hO_unit hsMaxLo hsMinHi
  have hsp_eq : matrixSparsity (hermitianDilation O) =
      matrixSparsity (ossMatrix A e (canonicalInitX κ) (canonicalInitS κ)) := by
    rw [hermitianDilation_sparsity_eq, ossSquareMatrix_sparsity_eq_ossMatrix]
  have hκ_eq : matrixCondNumber (hermitianDilation O) = matrixCondNumber O :=
    hermitianDilation_condNumber_eq O
  rw [hsp_eq, hκ_eq] at hQactual
  exact practical_quantum_advantage_excluded Fintype.card_pos (Nat.cast_nonneg _) hκ_O
    hε hε_le hε0_4 hγLo hnQAA hnIR hnIPM hcOracle hTtomo hQactual hτPos hτ hexcl

end BenevolentExclusionPipeline

end Papers.arxiv_2604_24362

end
