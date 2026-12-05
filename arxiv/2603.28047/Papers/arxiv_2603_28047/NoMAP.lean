module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oscar Peralta, "Rational arrival processes
   with strictly positive densities need not be Markovian", arXiv:2603.28047 (v1),
   https://arxiv.org/abs/2603.28047. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.NumberTheory.Real.Irrational
public import Papers.arxiv_2603_28047.Defs
public import Papers.arxiv_2603_28047.DensityAndNormalisation
public import Papers.arxiv_2603_28047.PositivityAndSpectrum
public import Papers.arxiv_2603_28047.BoundaryGeneratingFunction
public import Papers.arxiv_2603_28047.MatrixObstruction

import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# Non-Existence of an Equivalent MAP and Refutation of Telek's Conjecture

Formalizes Theorem 9 and the refutation of Telek's Conjecture of Oscar Peralta
(`arXiv:2603.28047v1`, Sections 1 and 5):

* `Papers.arxiv_2603_28047.no_equivalent_MAP`: for every `φ ∈ (0, π)` with `φ / π ∉ ℚ`
  and `0 < ε < (M(φ) + 1)⁻¹`, the order-3 RAP `counterexampleRep φ ε` admits no equivalent
  finite-dimensional MAP representation.
* `Papers.arxiv_2603_28047.witnessAngle`, `Papers.arxiv_2603_28047.witnessEpsilon`,
  `Papers.arxiv_2603_28047.telekCounterexampleRep`: concrete parameter choices
  `φ = π / √2` and `ε = 1 / (2 (M(φ) + 1))` witnessing joint satisfiability of all hypotheses.
* `Papers.arxiv_2603_28047.not_telekConjecture`,
  `Papers.arxiv_2603_28047.not_telekConjectureSubprobability`,
  `Papers.arxiv_2603_28047.not_telekConjecture_conservative`,
  `Papers.arxiv_2603_28047.not_telekConjecture_conservative_lebesgue`: explicit refutations of
  `TelekConjecture` and `TelekConjectureSubprobability`, even with a simple
  strictly dominant real eigenvalue for `G₀`, exact conservation of mass
  `IsConservativeArrival`, and unit iterated and `k`-dimensional Lebesgue
  product integrals.

## Source correspondence

Corresponds to `RAPnotMAP_Final.tex` (`arXiv:2603.28047v1`):
* Section 1:
  `not_telekConjecture`, `not_telekConjectureSubprobability`, `not_telekConjecture_conservative`,
  `not_telekConjecture_conservative_lebesgue`.
* Section 5, Theorem 9:
  `no_equivalent_MAP_of_ne_zero`, `no_equivalent_MAP`.

## Formalization Notes

None in this module (the reachable-submatrix formulation `matrixObstruction_reachable_submatrix`
avoids the missing reachability hypothesis in `\label{prop:matrix-obstruction}`).
-/

namespace Papers.arxiv_2603_28047

open scoped Matrix Topology
open Filter MeasureTheory

public section

/-! ### 1. Non-existence of an equivalent MAP -/

/-- Core spectral-obstruction theorem for **Theorem 9** of
`arXiv:2603.28047v1`: for any `φ ∈ (0, π)` with `φ / π ∉ ℚ` and any `ε ≠ 0`,
`counterexampleRep φ ε` admits no equivalent finite-dimensional MAP representation. -/
theorem no_equivalent_MAP_of_ne_zero {φ ε : ℝ} (hφ0 : 0 < φ) (hφπ : φ < Real.pi)
    (hφ_irr : Irrational (φ / Real.pi)) (hε : ε ≠ 0)
    {κ : Type*} [Fintype κ] [DecidableEq κ]
    (mapRep : ArrivalRepresentation κ) (hmap : IsMarkovianArrival mapRep) :
    ¬ AreEquivalentArrivals (counterexampleRep φ ε) mapRep := by
  intro heq
  obtain ⟨hα, hC, _, _⟩ := (isMarkovianArrival_iff mapRep).mp hmap
  have hmom_eq : ∀ k : ℕ, 1 ≤ k →
      Matrix.momentSeq mapRep.init mapRep.arrivalRate k = originSeq φ ε k := by
    intro k hk
    have hjd : jointDensity (counterexampleRep φ ε) (0 : Fin k → ℝ) =
        jointDensity mapRep (0 : Fin k → ℝ) :=
      heq.jointDensity_eq_of_nonneg hk (t := (0 : Fin k → ℝ)) (fun _ ↦ le_rfl)
    rw [Matrix.momentSeq_def, ← jointDensity_zero_time mapRep k, ← hjd,
      originSeq_eq_jointDensity_zero]
  let S : Set ℂ :=
    {(1 : ℂ), Complex.exp ((φ : ℂ) * Complex.I), Complex.exp (-(φ : ℂ) * Complex.I)}
  let U : Set ℂ := Sᶜ
  have hU_conn : IsPreconnected U := by
    have hrank : 1 < Module.rank ℝ ℂ := by
      rw [Complex.rank_real_complex]
      norm_num
    have hfin : S.Finite := (Set.finite_singleton _).insert _ |>.insert _
    exact (hfin.countable.isPathConnected_compl_of_one_lt_rank hrank).isConnected.isPreconnected
  have h0 : (0 : ℂ) ∈ U := by
    simp only [U, S, Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
    exact ⟨zero_ne_one, (Complex.exp_ne_zero _).symm, (Complex.exp_ne_zero _).symm⟩
  have hbdd : ∃ M : ℝ, ∀ k : ℕ, 1 ≤ k →
      |Matrix.momentSeq mapRep.init mapRep.arrivalRate k| ≤ M := by
    refine ⟨1 + |ε| * (Real.sqrt 2 / Real.sin (φ / 2)), fun k hk ↦ ?_⟩
    rw [hmom_eq k hk]
    exact originSeq_bounded hφ0 hφπ ε hk
  have hB_series : ∃ r : ℝ, 0 < r ∧ ∀ z : ℂ, ‖z‖ < r →
      HasSum (fun k : ℕ ↦
        (Matrix.momentSeq mapRep.init mapRep.arrivalRate (k + 1) : ℂ) * z ^ (k + 1))
        (originGfRational φ ε z) := by
    refine ⟨1, one_pos, fun z hz ↦ ?_⟩
    have hfn :
        (fun k : ℕ ↦
          (Matrix.momentSeq mapRep.init mapRep.arrivalRate (k + 1) : ℂ) * z ^ (k + 1)) =
          fun k : ℕ ↦ (originSeq φ ε (k + 1) : ℂ) * z ^ (k + 1) := by
      ext k
      rw [hmom_eq (k + 1) (Nat.succ_pos k)]
    rw [hfn]
    exact hasSum_originSeq_eq_originGfRational hφ0 hφπ ε hz
  let z₀ : ℂ := Complex.exp ((φ : ℂ) * Complex.I)
  have hz₀_norm : ‖z₀‖ = 1 := Complex.norm_exp_ofReal_mul_I φ
  have hz₀_ne1 : z₀ ≠ 1 := by
    intro h
    have him := congrArg Complex.im h
    simp only [z₀, Complex.exp_ofReal_mul_I_im, Complex.one_im] at him
    have hsin : 0 < Real.sin φ := Real.sin_pos_of_pos_of_lt_pi hφ0 hφπ
    linarith
  have hz₀_nem : z₀ ≠ Complex.exp (-(φ : ℂ) * Complex.I) := exp_mul_I_ne_exp_neg_mul_I hφ0 hφπ
  have hz₀_punct : ∃ δ : ℝ, 0 < δ ∧ Metric.ball z₀ δ \ {z₀} ⊆ U := by
    let δ : ℝ := min (dist z₀ (1 : ℂ)) (dist z₀ (Complex.exp (-(φ : ℂ) * Complex.I)))
    have hδ0 : 0 < δ := lt_min (dist_pos.mpr hz₀_ne1) (dist_pos.mpr hz₀_nem)
    refine ⟨δ, hδ0, fun z ⟨hzb, hzne⟩ ↦ ?_⟩
    simp only [U, S, Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
    have hd : dist z z₀ < δ := Metric.mem_ball.mp hzb
    refine ⟨?_, hzne, ?_⟩
    · intro hz1
      rw [hz1, dist_comm] at hd
      exact (not_lt_of_ge (min_le_left _ _)) hd
    · intro hzm
      rw [hzm, dist_comm] at hd
      exact (not_lt_of_ge (min_le_right _ _)) hd
  have hz₀_pole : Tendsto (fun z : ℂ ↦ ‖originGfRational φ ε z‖) (𝓝[≠] z₀) atTop :=
    originGfRational_tendsto_top_exp_mul_I hφ0 hφπ hε
  obtain ⟨_, _, _, N, hN1, hroot⟩ :=
    matrixObstruction_reachable_submatrix hC hα hbdd hU_conn h0
      (originGfRational_analyticOnNhd φ ε) hB_series hz₀_norm hz₀_punct hz₀_pole
  have hzpow : z₀ ^ N = 1 := by
    have hinv : (z₀ ^ N)⁻¹ = 1 := by
      rw [← inv_pow]
      exact hroot
    exact inv_eq_one.mp hinv
  have hexp : Complex.exp (((N : ℂ) * (φ : ℂ)) * Complex.I) = 1 := by
    have h : Complex.exp (((N : ℂ) * (φ : ℂ)) * Complex.I) = z₀ ^ N := by
      rw [show z₀ = Complex.exp ((φ : ℂ) * Complex.I) from rfl, ← Complex.exp_nat_mul]
      congr 1
      ring
    rw [h, hzpow]
  obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.mp hexp
  have hk_mul : (N : ℂ) * (φ : ℂ) = (k : ℂ) * (2 * (Real.pi : ℂ)) := by
    have hI : Complex.I ≠ 0 := Complex.I_ne_zero
    have h' : ((N : ℂ) * (φ : ℂ)) * Complex.I = ((k : ℂ) * (2 * (Real.pi : ℂ))) * Complex.I := by
      calc ((N : ℂ) * (φ : ℂ)) * Complex.I = (k : ℤ) * (2 * Real.pi * Complex.I) := hk
        _ = ((k : ℂ) * (2 * (Real.pi : ℂ))) * Complex.I := by ring
    exact mul_right_cancel₀ hI h'
  have hk_real : (N : ℝ) * φ = 2 * (k : ℝ) * Real.pi :=
    Complex.ofReal_injective (by push_cast; rw [hk_mul]; ring)
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hrat : φ / Real.pi = (((2 * k : ℤ) / (N : ℤ) : ℚ) : ℝ) := by
    push_cast
    rw [div_eq_div_iff Real.pi_ne_zero hN_ne]
    linarith
  exact hφ_irr.ne_rat ((2 * k : ℤ) / (N : ℤ) : ℚ) hrat

/-- **Theorem 9** of `arXiv:2603.28047v1`: whenever `φ ∈ (0, π)`,
`φ / π ∉ ℚ`, and `0 < ε < (M(φ) + 1)⁻¹`, the order-3 representation `counterexampleRep φ ε` is
a strictly positive RAP with no equivalent finite-dimensional MAP representation. -/
theorem no_equivalent_MAP {φ ε : ℝ} (hφ0 : 0 < φ) (hφπ : φ < Real.pi)
    (hφ_irr : Irrational (φ / Real.pi))
    (hε0 : 0 < ε) (hε_hi : ε < 1 / (positivityBound φ + 1)) :
    IsRationalArrival (counterexampleRep φ ε) ∧
      HasStrictlyPositiveDensities (counterexampleRep φ ε) ∧
      ∀ {κ : Type*} [Fintype κ] [DecidableEq κ]
        (mapRep : ArrivalRepresentation κ), IsMarkovianArrival mapRep →
        ¬ AreEquivalentArrivals (counterexampleRep φ ε) mapRep :=
  ⟨counterexampleRep_isRationalArrival hφ0 hφπ hε0 hε_hi,
    counterexampleRep_hasStrictlyPositiveDensities hφ0 hφπ hε0 hε_hi,
    fun mapRep hmap ↦ no_equivalent_MAP_of_ne_zero hφ0 hφπ hφ_irr hε0.ne' mapRep hmap⟩

/-! ### 2. Concrete witness and refutation of Telek's conjecture -/

/-- Concrete irrational-ratio rotation angle `φ₀ = π / √2 ∈ (0, π)`. -/
noncomputable def witnessAngle : ℝ := Real.pi / Real.sqrt 2

theorem witnessAngle_pos : 0 < witnessAngle :=
  div_pos Real.pi_pos (Real.sqrt_pos.mpr (by norm_num))

theorem witnessAngle_lt_pi : witnessAngle < Real.pi :=
  div_lt_self Real.pi_pos ((Real.lt_sqrt zero_le_one).mpr (by norm_num))

theorem witnessAngle_div_pi_irrational : Irrational (witnessAngle / Real.pi) := by
  have hdiv : witnessAngle / Real.pi = (Real.sqrt 2)⁻¹ := by
    rw [witnessAngle, div_div, mul_comm, ← div_div, div_self Real.pi_ne_zero, one_div]
  rw [hdiv]
  exact irrational_sqrt_two.inv

/-- Concrete admissible perturbation parameter `ε₀ = 1 / (2 (M(φ₀) + 1))`. -/
noncomputable def witnessEpsilon : ℝ := 1 / (2 * (positivityBound witnessAngle + 1))

theorem witnessEpsilon_pos : 0 < witnessEpsilon := by
  have hM := positivityBound_pos witnessAngle_pos witnessAngle_lt_pi
  unfold witnessEpsilon
  positivity

theorem witnessEpsilon_lt_bound : witnessEpsilon < 1 / (positivityBound witnessAngle + 1) := by
  have hM := positivityBound_pos witnessAngle_pos witnessAngle_lt_pi
  unfold witnessEpsilon
  exact one_div_lt_one_div_of_lt (by linarith) (by linarith)

/-- Concrete order-3 counterexample RAP `(ν_{ε₀}, G₀, G₁(φ₀))`. -/
noncomputable def telekCounterexampleRep : ArrivalRepresentation (Fin 3) :=
  counterexampleRep witnessAngle witnessEpsilon

theorem telekCounterexampleRep_isRationalArrival :
    IsRationalArrival telekCounterexampleRep :=
  counterexampleRep_isRationalArrival witnessAngle_pos witnessAngle_lt_pi
    witnessEpsilon_pos witnessEpsilon_lt_bound

theorem telekCounterexampleRep_hasStrictlyPositiveDensities :
    HasStrictlyPositiveDensities telekCounterexampleRep :=
  counterexampleRep_hasStrictlyPositiveDensities witnessAngle_pos witnessAngle_lt_pi
    witnessEpsilon_pos witnessEpsilon_lt_bound

theorem telekCounterexampleRep_isConservative :
    IsConservativeArrival telekCounterexampleRep :=
  counterexampleRep_isConservative witnessAngle witnessEpsilon

theorem telekCounterexampleRep_hasSimpleDominantRealEigenvalue :
    HasSimpleDominantRealEigenvalue telekCounterexampleRep.hiddenRate :=
  counterexampleG0_hasSimpleDominantRealEigenvalue

theorem telekCounterexampleRep_hasUniqueDominantRealEigenvalue :
    HasUniqueDominantRealEigenvalue telekCounterexampleRep.hiddenRate :=
  counterexampleG0_hasUniqueDominantRealEigenvalue

theorem telekCounterexampleRep_hasUniqueRealMaxEigenvalue :
    HasUniqueRealMaxEigenvalue telekCounterexampleRep.hiddenRate :=
  counterexampleG0_hasUniqueRealMaxEigenvalue

theorem telekCounterexampleRep_no_MAP {κ : Type*} [Fintype κ] [DecidableEq κ]
    (mapRep : ArrivalRepresentation κ) (hmap : IsMarkovianArrival mapRep) :
    ¬ AreEquivalentArrivals telekCounterexampleRep mapRep :=
  no_equivalent_MAP_of_ne_zero witnessAngle_pos witnessAngle_lt_pi
    witnessAngle_div_pi_irrational witnessEpsilon_pos.ne' mapRep hmap

/-- Refutation of **Telek's Conjecture** in `arXiv:2603.28047v1`. -/
theorem not_telekConjecture : ¬ TelekConjecture := by
  rw [telekConjecture_def]
  intro hconj
  obtain ⟨m, mapRep, hmap, heq⟩ :=
    hconj 3 telekCounterexampleRep
      telekCounterexampleRep_isRationalArrival
      telekCounterexampleRep_hasStrictlyPositiveDensities
      telekCounterexampleRep_hasUniqueRealMaxEigenvalue
  exact telekCounterexampleRep_no_MAP mapRep hmap heq

/-- Refutation of the subprobability variant `TelekConjectureSubprobability` of **Telek's
Conjecture** in `arXiv:2603.28047v1`. -/
theorem not_telekConjectureSubprobability : ¬ TelekConjectureSubprobability := by
  rw [telekConjectureSubprobability_def]
  intro hconj
  obtain ⟨m, mapRep, hmap, heq⟩ :=
    hconj 3 telekCounterexampleRep
      telekCounterexampleRep_isRationalArrival
      telekCounterexampleRep_hasStrictlyPositiveDensities
      telekCounterexampleRep_hasUniqueRealMaxEigenvalue
      (fun _ hk ↦ (full_normalisation witnessAngle witnessEpsilon hk).le)
  exact telekCounterexampleRep_no_MAP mapRep hmap heq

/-- Strengthened refutation of Telek's conjecture (`arXiv:2603.28047v1`, Section 1): there exists
a finite-dimensional RAP that is strictly positive, has a unique dominant real eigenvalue for `G₀`,
and satisfies exact conservation of mass `IsConservativeArrival`
(`\label{eq:marginal-consistency-intro}`, hence unit integral `\label{eq:full-normalisation}`),
yet admits no equivalent finite-dimensional MAP representation. -/
theorem not_telekConjecture_conservative :
    ∃ (n : ℕ) (rep : ArrivalRepresentation (Fin n)),
      IsRationalArrival rep ∧
        HasStrictlyPositiveDensities rep ∧
        HasUniqueDominantRealEigenvalue rep.hiddenRate ∧
        IsConservativeArrival rep ∧
        (∀ (k : ℕ), 1 ≤ k →
          iteratedPositiveIntegral k (fun t ↦ jointDensity rep t) = 1) ∧
        ∀ (m : ℕ) (mapRep : ArrivalRepresentation (Fin m)),
          IsMarkovianArrival mapRep → ¬ AreEquivalentArrivals rep mapRep := by
  refine ⟨3, telekCounterexampleRep,
    telekCounterexampleRep_isRationalArrival,
    telekCounterexampleRep_hasStrictlyPositiveDensities,
    telekCounterexampleRep_hasUniqueDominantRealEigenvalue,
    telekCounterexampleRep_isConservative,
    fun _ hk ↦ full_normalisation witnessAngle witnessEpsilon hk,
    fun _ mapRep hmap ↦ telekCounterexampleRep_no_MAP mapRep hmap⟩

/-- Full strengthened refutation of Telek's conjecture (`arXiv:2603.28047v1`, Section 1):
there exists a finite-dimensional RAP with strictly positive joint densities, a simple strictly
dominant real eigenvalue for `G₀`, exact conservation of mass `IsConservativeArrival`, unit
iterated improper integral `iteratedPositiveIntegral`, and unit `k`-dimensional Lebesgue product
integral over `(0, ∞)^k`, yet admitting no equivalent
finite-dimensional MAP representation. -/
theorem not_telekConjecture_conservative_lebesgue :
    ∃ (n : ℕ) (rep : ArrivalRepresentation (Fin n)),
      IsRationalArrival rep ∧
        HasStrictlyPositiveDensities rep ∧
        HasSimpleDominantRealEigenvalue rep.hiddenRate ∧
        HasUniqueDominantRealEigenvalue rep.hiddenRate ∧
        HasUniqueRealMaxEigenvalue rep.hiddenRate ∧
        IsConservativeArrival rep ∧
        (∀ (k : ℕ), 1 ≤ k → iteratedPositiveIntegral k (jointDensity rep) = 1) ∧
        (∀ (k : ℕ), 1 ≤ k →
          ∫ t : Fin k → ℝ in Set.pi Set.univ (fun _ ↦ Set.Ioi (0 : ℝ)),
            jointDensity rep t = 1) ∧
        ∀ (m : ℕ) (mapRep : ArrivalRepresentation (Fin m)),
          IsMarkovianArrival mapRep → ¬ AreEquivalentArrivals rep mapRep := by
  refine ⟨3, telekCounterexampleRep,
    telekCounterexampleRep_isRationalArrival,
    telekCounterexampleRep_hasStrictlyPositiveDensities,
    telekCounterexampleRep_hasSimpleDominantRealEigenvalue,
    telekCounterexampleRep_hasUniqueDominantRealEigenvalue,
    telekCounterexampleRep_hasUniqueRealMaxEigenvalue,
    telekCounterexampleRep_isConservative,
    fun _ hk ↦ full_normalisation witnessAngle witnessEpsilon hk,
    fun _ hk ↦ full_normalisation_volume_pi witnessAngle witnessEpsilon hk,
    fun _ mapRep hmap ↦ telekCounterexampleRep_no_MAP mapRep hmap⟩

end

end Papers.arxiv_2603_28047
